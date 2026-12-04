# Verification record / 验证记录 — WOWII 157

## Public replay / 公开复跑

[Public job 145028332355](https://github.com/MarkClaf/wowii-results/actions/runs/47329233961/job/145028332355) passed the full Lean build, statement coverage, exact theorem-type comparison, and transitive axiom audit for this package on public commit `52176f86f504803c9c0674a4eb4a6a96d2ca3fda`. This is the public replay of the exported Lean sources, separate from the original research audit.

[公开任务 145028332355](https://github.com/MarkClaf/wowii-results/actions/runs/47329233961/job/145028332355) 已通过完整编译、目标覆盖、命题类型和公理审计。

**Final verification passed** on 3 December 2026 UTC using the official lean-action v1.7.1. The post-AXLE GitHub Actions run built all 3,113 jobs and audited the exact theorem at checked commit **1cae7bfb87e1c56d65940870aae985d1b6cb648d**. One unrelated infrastructure smoke theorem was checked in the research run and is omitted from this clean export.

| Item | Value |
| --- | --- |
| Verified theorem | Wowii.Proofs.C157.verified |
| Frozen original proposition | Wowii.Spec.C157.statement |
| Scope | All finite simple connected graphs, including the singleton |
| Lean / Lake | Lean v4.24.0; Lake 5.0.0-src+797c613 |
| Mathlib pin | f897ebcf72cd16f89ab4577d0c826cd14afaafc7 |
| Statement SHA-256 | b9ae685f263bfa9542157f3c02b94e65cc35beed355f32fb5121bd3a17197b44 |
| Proof SHA-256 | 2a0a65adf05ff51c49dab8b086194b1cbdfbab744baecc49e5b187c52e616eea |
| Exact type / coverage | Passed; no omitted proof or specification files |
| Transitive axiom audit | propext, Classical.choice, Quot.sound only |
| Preliminary AXLE | Strict verify_proof passed, no failed declarations, errors or warnings; Lean 4.24.0. Its preloaded Mathlib revision was not exposed. This is not the final authority. |

See the [source correspondence](lean/verification/source/157.md) for the exact scope and definitions. This package exports the identical specification and proof bytes without private research notes or job logs. The scope of the final audit does not include the paper-only sharpness family; the common Lean proof includes the stronger binomial lemma.

## Reproduce / 复现

With [elan](https://github.com/leanprover/elan) and Python 3 installed, from this directory run:

~~~sh
cd lean
lake exe cache get
lake build
python3 tools/lean_audit.py
sha256sum Wowii/Spec/C157.lean Wowii/Proofs/C157.lean
python3 tools/crosscheck157.py
~~~

The last command is an optional computational cross-check; it is not part of the Lean proof.
