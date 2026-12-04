# Verification record / 验证记录 — WOWII 401b

## Public replay / 公开复跑

[Public job 145028332413](https://github.com/MarkClaf/wowii-results/actions/runs/47329233961/job/145028332413) passed the full Lean build, statement coverage, exact theorem-type comparison, and transitive axiom audit for this package on public commit `52176f86f504803c9c0674a4eb4a6a96d2ca3fda`. This is the public replay of the exported Lean sources, separate from the original research audit.

[公开任务 145028332413](https://github.com/MarkClaf/wowii-results/actions/runs/47329233961/job/145028332413) 已通过完整编译、目标覆盖、命题类型和公理审计。

- Final official Actions audit (3 December 2026 UTC): **passed** at exact checked source commit `7ce5a8dbb30a42fdf900451cadb17a29d770a5cc`. Run **47188626557**, job **144547553408**. Full Lake build completed all **3,111 jobs**. Coverage, locked source predicate, and exact theorem type passed.
- `Wowii.Proofs.C401b.counterexample : Wowii.Spec.C401b.refutation` (the refutation is the logical negation of the universal official claim). Transitive dependencies: `propext`, `Classical.choice`, `Quot.sound`. The module also checks the exact maximum transmission and 2-domination value of the witness.
- Lean **4.24.0**, Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. Official lean-action commit `ba3fdfe5c4476c925da13bf11a005ddb47e47aee`.
- Strict preliminary AXLE passed against the same proof and reference bytes. AXLE used Lean 4.24.0; its exact preloaded Mathlib pin was not exposed. The later official Actions result is authoritative.
- Spec SHA-256: `24aaef11931242337d00f9bb2f7a3f5ccc43778bc12ddc4f21d807e222c483eb`.
- Proof SHA-256: `bcd4cd9cce9f97d40bfc070345452baa1b79112d28dac43ed2a90d8a986b9874`.
- [Source comparison](lean/verification/source/401b.md). This clean public package omits private worklogs and internal logs.

With elan and Python 3:

~~~sh
cd 401b/lean
lake exe cache get
lake build
python3 tools/lean_audit.py
sha256sum Wowii/Spec/C401b.lean Wowii/Proofs/C401b.lean
~~~
