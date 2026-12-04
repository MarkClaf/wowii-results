# Verification record / 验证记录 — WOWII 323

## Public replay / 公开复跑

[Public job 145028332342](https://github.com/MarkClaf/wowii-results/actions/runs/47329233961/job/145028332342) passed the full Lean build, statement coverage, exact theorem-type comparison, and transitive axiom audit for this package on public commit `52176f86f504803c9c0674a4eb4a6a96d2ca3fda`. This is the public replay of the exported Lean sources, separate from the original research audit.

[公开任务 145028332342](https://github.com/MarkClaf/wowii-results/actions/runs/47329233961/job/145028332342) 已通过完整编译、目标覆盖、命题类型和公理审计。

- Research GitHub Actions **passed** at exact source commit `33cd7ae05f35c06bebcf4d07839de0d934b3e8ee`, 3 December 2026 UTC, run **47192817820**, job **144562678155**. The full Lake build completed all **3,111 jobs**. Coverage and exact declaration types matched the locked statements.
- `Wowii.Proofs.C323.verified : Wowii.Spec.C323.statement` and `Wowii.Proofs.C323.verified_strong : Wowii.Spec.C323.strongStatement` each depend only on `propext`, `Classical.choice`, and `Quot.sound`.
- Lean **4.24.0**, Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`; official lean-action commit `ba3fdfe5c4476c925da13bf11a005ddb47e47aee`.
- The same source and declarations passed strict preliminary AXLE with Lean 4.24.0; its exact bundled Mathlib pin was not exposed. The subsequent GitHub audit is final authority.
- Spec SHA-256 `1f46aa826e648d57265d203b07f8f976610d5134efd241617b2375cdc9851b20`; proof SHA-256 `ed332603d7efb5a74d21f82a4c8a4da4f8cee36c9358867863b9083c63955021`.
- [Source correspondence](lean/verification/source/323.md).

With elan and Python 3:

~~~sh
cd 323/lean
lake exe cache get
lake build
python3 tools/lean_audit.py
sha256sum Wowii/Spec/C323.lean Wowii/Proofs/C323.lean
~~~
