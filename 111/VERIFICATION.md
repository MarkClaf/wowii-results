# Verification record / 验证记录 — WOWII 111

The final official GitHub Actions run completed successfully on 3 December 2026 UTC, after the exact mathematical proof bytes and frozen declarations passed strict preliminary AXLE verification. GitHub Actions is the final authority.

| Item | Value |
| --- | --- |
| Audited commit | `214dc5a333d4589b479d69888ba9ec957be8a370` |
| Official Actions run / job | `47219075702` / `144656197122` |
| Official prover toolchain | Lean v4.24.0; Lake 5.0.0-src+797c613 |
| Mathlib | `f897ebcf72cd16f89ab4577d0c826cd14afaafc7` |
| Full Lake build | Passed, 7356 jobs |
| Frozen spec SHA-256 | `2ea3c196500cbe43340f8c8c35947d51f4d01264b7441fa5888e23d720f7e098` |
| Proof SHA-256 | `0caf7df3ac9f526e21e7e35493cead57b075175369c80dea46a38a269bc76e7c` |
| Strict AXLE proof check | Passed; request `30fc2eb9-3943-4d14-b741-485d835e611d`; bundled Mathlib revision not disclosed |
| Exact declaration types and module coverage | Passed for all three targets; no omitted modules |
| Transitive axiom dependencies | Only `propext`, `Classical.choice`, `Quot.sound` for each theorem |

| Formal proof declaration | Frozen statement |
| --- | --- |
| `Wowii.Proofs.C111.verified` | `Wowii.Spec.C111.statement` (exact official ceiling bound) |
| `Wowii.Proofs.C111.verified_strong` | `Wowii.Spec.C111.strongStatement` (unrounded bound for independence number at least 2) |
| `Wowii.Proofs.C111.sharpness` | `Wowii.Spec.C111.sharpStatement` (equality examples for every integer independence number at least 2) |

The separate run's infrastructure smoke test is not part of the public replay package. The proof and specification source files are copied byte for byte. The checker instantiates the universe-polymorphic reference with the theorem's own rigid level parameters and rejects different universe arities. The earlier checker failure was not treated as a pass; after testing the comparator on altered statements, a new full run passed on the commit above.

To replay from this directory:

```sh
cd lean
lake exe cache get
python3 tools/lean_audit.py --preflight
lake build
python3 tools/lean_audit.py
```

The public package contains the theorem sources, exact dependency locks, and replay script, not private job logs.
