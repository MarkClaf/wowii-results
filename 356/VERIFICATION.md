# Verification record / 验证记录 — WOWII 356

## Public replay / 公开复跑

[Public job 145028332383](https://github.com/MarkClaf/wowii-results/actions/runs/47329233961/job/145028332383) passed the full Lean build, statement coverage, exact theorem-type comparison, and transitive axiom audit for this package on public commit `52176f86f504803c9c0674a4eb4a6a96d2ca3fda`. This is the public replay of the exported Lean sources, separate from the original research audit.

[公开任务 145028332383](https://github.com/MarkClaf/wowii-results/actions/runs/47329233961/job/145028332383) 已通过完整编译、目标覆盖、命题类型和公理审计。

**Final verification passed** on 3 December 2026 UTC, on the post-AXLE GitHub Actions run with the official lean-action v1.7.1. The checked commit was **aa1bdfe8449f474d70c9c9a4d9617981437963b1**. The full Lake build completed with 3,113 jobs. The unrelated infrastructure smoke theorem is omitted from this clean package.

| Item | Result |
| --- | --- |
| Final checked theorem | Wowii.Proofs.C356.verified |
| Exact locked proposition | Wowii.Spec.C356.statement |
| Scope | All finite simple trees of order greater than two |
| Lean / Lake | Lean v4.24.0; Lake 5.0.0-src+797c613 |
| Mathlib | f897ebcf72cd16f89ab4577d0c826cd14afaafc7 |
| Statement file SHA-256 | 9f59b53e5b9e5f44c24217e7feb3d4ad6ff9c1d666c8242c7217a7ec618643f6 |
| Proof file SHA-256 | adfeb7a58b2c789dca3088a7adc8f55bcb01982dbd0e859b1d752cedb25d7dae |
| Exact type and module coverage | Passed |
| Transitive axiom dependencies | propext, Classical.choice, Quot.sound only |
| Preliminary AXLE | Strict verify_proof passed on Lean 4.24.0, with no failed declarations, errors or warnings. The bundled Mathlib revision was not disclosed. AXLE is not the final authority. |

[Source correspondence](lean/verification/source/356.md) covers the original hypothesis, denominator, and translation. The exported specification and proof match the verified bytes; private research history and raw job logs are not included. The infinite sharpness family is proved in the papers.

## Reproduce / 复现

With [elan](https://github.com/leanprover/elan) and Python 3 installed, run from this directory:

~~~sh
cd lean
lake exe cache get
lake build
python3 tools/lean_audit.py
sha256sum Wowii/Spec/C356.lean Wowii/Proofs/C356.lean
python3 tools/crosscheck356.py
~~~

The final command is a separate finite cross-check, not part of the Lean proof.
