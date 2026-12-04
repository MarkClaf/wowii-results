# Verification record / 验证记录: WOWII 235

The final research GitHub Actions audit passed on 4 December 2026 UTC, after the matching preliminary AXLE check. This directory contains the exact audited proof and specification bytes. Public replay is a separate check; see the [public workflow](../.github/workflows/public-lean.yml) and its [run history](https://github.com/MarkClaf/wowii-results/actions/workflows/public-lean.yml).

| Item | Verified result |
| --- | --- |
| Research source commit | `522776d114b392a35e3be6638ea6d5627e683cb4` |
| Full Lake build | Passed, 7356 jobs |
| Locked module coverage and exact statement type | Passed for `Wowii.Proofs.C235.verified : Wowii.Spec.C235.statement` |
| Transitive axioms | `Classical.choice`, `Quot.sound`, `propext` only |
| Lean / Lake | Lean 4.24.0 / Lake 5.0.0-src+797c613 |
| Mathlib | `f897ebcf72cd16f89ab4577d0c826cd14afaafc7` |
| Proof SHA-256 | `b1617244309cc5b233e3cd2a230471cd84336f91c0755fae2455ef7f34a0d53c` |
| Frozen specification SHA-256 | `f1682f6a3e18667b9803007254e839e7cd81ee1292efc5ca7780c409cf167a29` |
| Preliminary AXLE | Passed without warnings; bundled Mathlib revision was not disclosed |
| Public replay | [Run 47327209478, 235 job](https://github.com/MarkClaf/wowii-results/actions/runs/47327209478/job/145021430224) passed on public proof commit `4f1b14f46721201ef2367adbc921600bc9cf79fd`: 7354 build jobs, exact statement type and the same trusted axioms |

The verification uses the [source correspondence](lean/verification/source/235.md). No infrastructure smoke declaration is shipped. To replay locally with elan and Python 3:

~~~sh
cd lean
lake exe cache get
python3 tools/lean_audit.py --preflight
lake build
python3 tools/lean_audit.py
~~~
