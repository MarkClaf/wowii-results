"""Fail-closed Lean coverage, exact-type and trusted axioms gate."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tempfile

NAME = re.compile(r"[A-Za-z][A-Za-z0-9_]*(?:\.[A-Za-z][A-Za-z0-9_]*)*\Z")
BANNED = re.compile(r"\b(?:sorry|admit|sorryAx|native_decide|ofReduceBool|axiom|axioms|unsafe|implemented_by|run_elab|run_cmd|run_meta|elab|macro|extern|set_option)\b")
TRUSTED = {"propext", "Classical.choice", "Quot.sound"}

def fail(msg):
    raise SystemExit(msg)

def read_targets():
    config=json.loads(Path("verification/targets.json").read_text())
    if config.get("schema")!=1 or not config.get("targets"):
        fail("no target manifest")
    targets=config["targets"]
    proof_modules=set()
    specs=set()
    names=set()
    ids=set()
    for t in targets:
        for k in ("module","theorem","spec_module","statement"):
            if not NAME.fullmatch(t[k]):
                fail(f"invalid Lean identifier: {t[k]}")
        if t["id"] in ids or t["theorem"] in names:
            fail(f"duplicate target: {t['id']}")
        ids.add(t["id"])
        names.add(t["theorem"])
        if not t["module"].startswith("Wowii.Proofs.") or not t["spec_module"].startswith("Wowii.Spec."):
            fail("target or reference statement outside its required module tree")
        path=Path(*t["spec_module"].split(".")).with_suffix(".lean")
        if hashlib.sha256(path.read_bytes()).hexdigest()!=t["spec_sha256"]:
            fail(f"reference statement changed: {path}")
        if t["kind"]!="smoke":
            evidence=t.get("source_review")
            if (not isinstance(evidence,str) or not evidence.startswith("verification/source/")
                or not Path(evidence).is_file()):
                fail(f"missing original-statement review: {t['id']}")
        proof_modules.add(t["module"])
        specs.add(t["spec_module"])
    # Ignore only dependency/build directories, not arbitrary unregistered project files.
    sources=[p for p in Path(".").rglob("*.lean") if not {".git",".lake"} & set(p.parts)]
    actual={".".join(p.with_suffix("").parts) for p in sources}
    expected=proof_modules|specs|{"Wowii"}
    if expected!=actual:
        fail(f"untracked or missing Lean modules: {sorted(expected^actual)}")
    for p in sources:
        if p.is_symlink():
            fail(f"symlink Lean source: {p}")
        match=BANNED.search(p.read_text())
        if match:
            fail(f"disallowed token {match.group(0)} in {p}")
    imports=Path("Wowii.lean").read_text().splitlines()
    wanted={"import "+m for m in proof_modules|specs}
    if {line.strip() for line in imports if line.strip()}!=wanted:
        fail("Wowii.lean must import every registered proof and specification")
    print("Coverage and locked reference fingerprints:", ", ".join(sorted(ids)),flush=True)
    return targets

def audit(targets):
    lines=["import Wowii", "import Lean", "open Lean Elab Command"]
    for t in targets:
        th,st=t["theorem"],t["statement"]
        # Compare the declared theorem's type, not a proposition inferred from its use.
        lines += [f"example : {st} := @{th}", "run_cmd do",
                  f"  let actual ← getConstInfo `{th}",
                  f"  let reference ← getConstInfo `{st}",
                  f'  unless actual.levelParams.length == reference.levelParams.length do throwError "Universe arity drift: {th}"',
                  f"  let rigidLevels := actual.levelParams.map Level.param",
                  f"  let equal ← liftTermElabM do Meta.isDefEq actual.type (mkConst `{st} rigidLevels)",
                  f'  unless equal do throwError "Statement type drift: {th}"',
                  f"#print axioms {th}"]
    with tempfile.TemporaryDirectory() as tmp:
        p=Path(tmp)/"Audit.lean"
        p.write_text("\n".join(lines)+"\n")
        run=subprocess.run(["lake","env","lean",str(p)],text=True,capture_output=True)
    print(run.stdout,end="")
    print(run.stderr,end="")
    if run.returncode:
        fail("Lean declaration audit failed")
    audits={}
    pattern=re.compile(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])")
    for name,items in pattern.findall(run.stdout):
        if name in audits: fail(f"duplicate axiom report: {name}")
        deps={s.strip() for s in items.split(",") if s.strip()}
        if deps-TRUSTED: fail(f"untrusted dependencies for {name}: {sorted(deps-TRUSTED)}")
        audits[name]=sorted(deps)
    if audits.keys()!={t["theorem"] for t in targets}:
        fail("missing or unexpected dependency report")
    print(json.dumps({"exact_statement_types":True,"axioms":audits},sort_keys=True))

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--preflight",action="store_true")
    targets=read_targets()
    if not p.parse_args().preflight:
        audit(targets)
