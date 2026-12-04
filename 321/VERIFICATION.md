# Verification record / 验证记录 — WOWII 321

## Public replay / 公开复跑

[Public job 145028332228](https://github.com/MarkClaf/wowii-results/actions/runs/47329233961/job/145028332228) passed the full Lean build, statement coverage, exact theorem-type comparison, and transitive axiom audit for this package on public commit `52176f86f504803c9c0674a4eb4a6a96d2ca3fda`. This is the public replay of the exported Lean sources, separate from the original research audit.

[公开任务 145028332228](https://github.com/MarkClaf/wowii-results/actions/runs/47329233961/job/145028332228) 已通过完整编译、目标覆盖、命题类型和公理审计。

**Final verification passed** on 3 December 2026 UTC using the official `leanprover/lean-action` v1.7.1. The post-AXLE GitHub Actions build and audit checked original commit `1815353c9b8f71fb0af97df5a5e126e8dfe4a7d9`. The full build completed with 3,111 jobs. The scope of the checked statement is all finite simple connected graphs of order greater than one, with the original premise and conclusion. One unrelated infrastructure smoke target also built; it is not included in this clean stand-alone package.

| Item | Value |
| --- | --- |
| Theorem | `Wowii.Proofs.C321.verified` |
| Frozen proposition | `Wowii.Spec.C321.statement` |
| Lean / Lake | Lean `v4.24.0`, Lake `5.0.0-src+797c613` |
| Mathlib revision | `f897ebcf72cd16f89ab4577d0c826cd14afaafc7` |
| Statement file SHA-256 | `5beb406b658b5b2ba201a73b8ab467cb5329eae1fb80003f09ccaf027caf3c26` |
| Proof file SHA-256 | `7f2d949c6f946c2f986e5b2e0c6a341d22a4121364d3a6b35d84689348a4ce92` |
| Transitive axioms | `propext`, `Classical.choice`, `Quot.sound` only |
| Preliminary AXLE | Strict `verify_proof` passed with zero failed declarations, errors, or warnings on Lean 4.24.0. The AXLE preloaded Mathlib revision was not exposed. AXLE is preliminary, not the authority for the final result. |

The [source comparison](lean/verification/source/321.md) links the official statement and explains the integer formulation. This export contains the exact proof and statement bytes checked, with no private research history or raw job logs.

## Replay / 复现

With [elan](https://github.com/leanprover/elan) and Python 3 installed, from this directory:

```sh
cd lean
lake exe cache get
lake build
python3 tools/lean_audit.py
sha256sum Wowii/Spec/C321.lean Wowii/Proofs/C321.lean
python3 tools/verify321.py
```

The audit confirms module coverage, the locked statement fingerprint, exact declaration type, and allowed transitive dependencies. The separate Python checker reproduces the exhaustive proof of the cases after the mathematical order bound.
