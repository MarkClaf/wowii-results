#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Render the published-results classification in the root README."""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
README = ROOT / "README.md"
CATALOG = ROOT / "catalog" / "published-results.json"
START = "<!-- research-progress:start -->"
END = "<!-- research-progress:end -->"
ID = re.compile(r"([1-9][0-9]*)([a-z]?)\Z")

GROUPS = {
    "no_other_complete_proof_located": (
        "No other complete proof located",
        "No other complete proof of the exact statement was found in the sources checked. "
        "Some submissions remain pending review. This is not a claim of priority.",
    ),
    "later_registered_external_proof": (
        "Additional complete external proofs registered after v1.1.1",
        "The external registry now contains independently checkable formal proofs of these same targets. "
        "Registration dates do not establish when the arguments were first discovered; "
        "the archive\'s original contributions remain unchanged.",
    ),
    "known_proof_or_prior_bound": (
        "Known proofs or results from prior bounds",
        "Includes independent Lean verification, new formalizations, and extensions of previously known results.",
    ),
    "no_other_complete_counterexample_located": (
        "No other complete counterexample located",
        "A reproducible refutation is included here; no earlier complete matching counterexample "
        "was found in the sources checked. This is not a claim of priority.",
    ),
    "known_counterexample": (
        "Previously published counterexamples",
        "Includes independent checks, alternate witnesses, or further information about known refutations.",
    ),
    "defined_scope": (
        "Scope and convention analyses",
        "Results that depend on how a boundary case or a special convention is handled.",
    ),
}


def unique_object(pairs):
    counts = Counter(key for key, _ in pairs)
    duplicates = sorted(key for key, n in counts.items() if n != 1)
    if duplicates:
        raise ValueError(f"Duplicate JSON keys: {duplicates}")
    return dict(pairs)


def order(value):
    match = ID.fullmatch(value)
    assert match is not None
    return int(match[1]), match[2]


def read_catalog(readme):
    data = json.loads(CATALOG.read_text(encoding="utf-8"), object_pairs_hook=unique_object)
    if set(data) != {"schema", "results"} or data["schema"] != 1:
        raise ValueError("Expected published-results schema 1")
    rows = data["results"]
    if not isinstance(rows, dict) or not rows:
        raise ValueError("Expected a non-empty map of published conjecture IDs")
    for value, group in rows.items():
        if ID.fullmatch(value) is None or not isinstance(group, str) or group not in GROUPS:
            raise ValueError(f"Invalid ID or category: {value!r}: {group!r}")
        for leaf in ("en.md", "zh.md", "VERIFICATION.md"):
            if not (ROOT / value / leaf).is_file():
                raise ValueError(f"Missing published file: {value}/{leaf}")
    papers = {p.parent.name for lang in ("en.md", "zh.md") for p in ROOT.glob(f"*/{lang}")
              if ID.fullmatch(p.parent.name)}
    if papers != rows.keys():
        raise ValueError(f"Paper/catalog mismatch: missing {sorted(papers - rows.keys())}, "
                         f"extra {sorted(rows.keys() - papers)}")
    table = re.findall(r"^\|\s*([1-9][0-9]*[a-z]?)\s*\|", readme, re.MULTILINE)
    if len(table) != len(set(table)) or set(table) != rows.keys():
        raise ValueError("README results table must list each catalog ID exactly once")
    return rows


def render(rows):
    out = [START, "## Research progress", "",
           f"**{len(rows)} published conjecture entries.** "
           "These counts describe the results in this archive, not the status of the entire WOWII catalogue.", "",
           "Expand a category to find a conjecture by number. Each number opens its English write-up.", ""]
    for key, (label, description) in GROUPS.items():
        ids = sorted((value for value, group in rows.items() if group == key), key=order)
        out += ["<details>", f"<summary><strong>{label}</strong> ({len(ids)})</summary>", "",
                description, "",
                " · ".join(f"[#{value}]({value}/en.md)" for value in ids) or "No entries yet.",
                "", "</details>", ""]
    out += ["[Full results table](#results) · [Prior-work and official-status audit](PRIOR-WORK-INDEX.md) "
            "· [Public Lean verification](#public-lean-verification)", "", END]
    return "\n".join(out)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="fail if README progress is out of date")
    args = parser.parse_args()
    text = README.read_text(encoding="utf-8")
    if text.count(START) != 1 or text.count(END) != 1 or text.index(START) >= text.index(END):
        raise ValueError("Expected one ordered pair of progress markers in README.md")
    rows = read_catalog(text)
    updated = text[:text.index(START)] + render(rows) + text[text.index(END) + len(END):]
    if updated != text:
        if args.check:
            raise ValueError("README progress is stale: run python3 tools/update_progress.py")
        README.write_text(updated, encoding="utf-8")
    print(f"README progress covers {len(rows)} entries in {len(GROUPS)} categories.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, TypeError) as error:
        sys.exit(str(error))
