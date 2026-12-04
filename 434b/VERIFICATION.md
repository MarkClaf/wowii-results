# Shared verification / 联合验证 — WOWII 434a, 434b

## Public replay / 公开复跑

[Public job 145028334730](https://github.com/MarkClaf/wowii-results/actions/runs/47329233961/job/145028334730) passed the full Lean build, statement coverage, exact theorem-type comparison, and transitive axiom audit for this package on public commit `52176f86f504803c9c0674a4eb4a6a96d2ca3fda`. This is the public replay of the exported Lean sources, separate from the original research audit.

[公开任务 145028334730](https://github.com/MarkClaf/wowii-results/actions/runs/47329233961/job/145028334730) 已通过完整编译、目标覆盖、命题类型和公理审计。

- Research GitHub Actions **passed** at exact source commit `fd725e920b333554c1f3b7fa612d184cc7881ae8`, 3 December 2026 UTC, run **47198417136**, job **144582934712**. The complete Lake build passed all **3,113 jobs**. Coverage, frozen fingerprints and exact theorem types matched all six project targets.
- `Wowii.Proofs.C434b.verified` checks the conjunction of the two exact official clauses. `verified_strong` checks the unified bound on graphs with an edge. Both depend only on `propext`, `Classical.choice`, `Quot.sound`. The four unchanged 434a targets were reaudited in the same job and use only those dependencies.
- Lean **4.24.0**, Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`; official lean-action `ba3fdfe5c4476c925da13bf11a005ddb47e47aee`.
- Strict preliminary AXLE checked the exact 434b declarations with unchanged 434a sources. AXLE used Lean 4.24.0; its exact bundled Mathlib revision was not exposed. The subsequent GitHub audit is authoritative.
- 434b spec SHA-256 `4b355f508d7536c3b32169a0d1aad11762d4061b6799802939a7c9835a4c8fb8`; proof SHA-256 `f9f1d46ffb8ec376e10a09f5e6659a1a24ed4b6d0230804e2b1b6212b07d3f2a`.
- [434a source review](lean/verification/source/434a.md), [434b source review](lean/verification/source/434b.md).

~~~sh
cd 434b/lean
lake exe cache get
lake build
python3 tools/lean_audit.py
~~~
