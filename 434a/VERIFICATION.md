# Verification record / 验证记录 — WOWII 434a

## Public replay / 公开复跑

[Public job 145028334827](https://github.com/MarkClaf/wowii-results/actions/runs/47329233961/job/145028334827) passed the full Lean build, statement coverage, exact theorem-type comparison, and transitive axiom audit for this package on public commit `52176f86f504803c9c0674a4eb4a6a96d2ca3fda`. This is the public replay of the exported Lean sources, separate from the original research audit.

[公开任务 145028334827](https://github.com/MarkClaf/wowii-results/actions/runs/47329233961/job/145028334827) 已通过完整编译、目标覆盖、命题类型和公理审计。

- Research GitHub Actions **passed** at exact source commit `acb4a83554de8586238a58dd7f8b1342d9c2b6bb`, 3 December 2026 UTC, run **47196527884**, job **144576090734**. The full Lake build completed all **3,110 jobs**; coverage, frozen statement fingerprints and exact declaration types all passed.
- Four audited targets in `Wowii.Proofs.C434a`: `verified`, `verified_independent_max`, `verified_pure_two_low`, `verified_all_graphs`. Each depends only on `propext`, `Classical.choice`, and `Quot.sound`.
- Lean **4.24.0**, Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`; official lean-action `ba3fdfe5c4476c925da13bf11a005ddb47e47aee`.
- The same source passed strict preliminary AXLE with Lean 4.24.0; its exact bundled Mathlib pin was not exposed. The later GitHub audit is authoritative.
- Spec SHA-256 `7f1d18d4633d4c0b8104b1c8d8c444ea246537f659a81061bf8bd506a6f13f26`; proof SHA-256 `cef334fbfaa894c80bc57f23ec9a5dd679aca8cf894be57c05e1a27907e98b44`.
- [Source correspondence](lean/verification/source/434a.md).

With elan and Python 3:

~~~sh
cd 434a/lean
lake exe cache get
lake build
python3 tools/lean_audit.py
sha256sum Wowii/Spec/C434a.lean Wowii/Proofs/C434a.lean
~~~
