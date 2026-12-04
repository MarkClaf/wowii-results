# Verification record / 验证记录: WOWII 392b

The final research GitHub Actions audit passed on 4 December 2026 UTC, after the complete preliminary AXLE check. The two Lean source files below are exported byte for byte. Public replay is a separate check; see the [public workflow](../.github/workflows/public-lean.yml) and its [run history](https://github.com/MarkClaf/wowii-results/actions/workflows/public-lean.yml).

| Item | Result |
| --- | --- |
| Research source commit | `4bcbeb3f2e8899506097f3e2498640399c1f441d` |
| Full Lake build | Passed, 7356 jobs |
| Locked module coverage and exact statement type | Passed for `Wowii.Proofs.C392b.verified : Wowii.Spec.C392b.statement` |
| Transitive axioms | `Classical.choice`, `Quot.sound`, `propext` only |
| Lean / Mathlib | Lean 4.24.0; Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7` |
| Proof SHA-256 | `be527fc38f93e385f02aeda62828ede0df69acf7fa043a8e7d88bc4ac1dfe777` |
| Frozen specification SHA-256 | `10513fda10033399d762c87d73372b1475145a4146371e1311fe868620907c26` |
| Preliminary AXLE | Passed without errors or warnings; the exact bundled Mathlib revision was not disclosed |
| Public replay | [Run 47372434183, 392b job](https://github.com/MarkClaf/wowii-results/actions/runs/47372434183/job/145178722280) passed on public proof commit `78fe3702fad16fdc4a2920c05ce6409ea36e46af`: 7354 build jobs, exact statement type and the same trusted axioms |

See the [source correspondence](lean/verification/source/392b.md). No infrastructure smoke declaration is included. To replay with elan and Python 3:

~~~sh
cd lean
lake exe cache get
python3 tools/lean_audit.py --preflight
lake build
python3 tools/lean_audit.py
~~~
