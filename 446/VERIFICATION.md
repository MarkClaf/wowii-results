# Verification record / 验证记录 — WOWII 446

## Public replay / 公开复跑

[Public job 145028335033](https://github.com/MarkClaf/wowii-results/actions/runs/47329233961/job/145028335033) passed the full Lean build, statement coverage, exact theorem-type comparison, and transitive axiom audit for this package on public commit `52176f86f504803c9c0674a4eb4a6a96d2ca3fda`. This is the public replay of the exported Lean sources, separate from the original research audit.

[公开任务 145028335033](https://github.com/MarkClaf/wowii-results/actions/runs/47329233961/job/145028335033) 已通过完整编译、目标覆盖、命题类型和公理审计。

**Final verification passed** on 3 December 2026 UTC. The official post-AXLE GitHub Actions run at checked commit **f3acd84bf5a694f87b22e7f82c6cabb2fdaf4269** used lean-action v1.7.1 and completed all 3,111 Lake jobs. The smoke infrastructure theorem was also checked and is omitted from this clean export.

| Item | Result |
| --- | --- |
| Original theorem | Wowii.Proofs.C446.verified : Wowii.Spec.C446.statement |
| Positive-k bound on original domain | Wowii.Proofs.C446.verified_strong : Wowii.Spec.C446.strongStatement |
| Bound for k≥2 on all finite simple graphs | Wowii.Proofs.C446.verified_unrestricted : Wowii.Spec.C446.unrestrictedStatement |
| Exact type and module coverage | Passed for all three |
| Axiom audit for each | propext, Classical.choice, Quot.sound only |
| Lean / Lake | v4.24.0 / 5.0.0-src+797c613 |
| Mathlib pin | f897ebcf72cd16f89ab4577d0c826cd14afaafc7 |
| Frozen spec SHA-256 | 0636612cd863c9fcea6bd18a383b107305945b59d46b9f0bcf1ea9d00d76980e |
| Proof SHA-256 | 17d487cdcfbb046bfde1ac646fee2b34e125acd52f0e71cdba084f7206cf2941 |
| Preliminary AXLE | Three strict checks against identical source bytes with no failed declarations, errors or warnings. Lean 4.24.0; its preloaded Mathlib revision was not exposed. The final authority is the subsequent GitHub audit. |

The [source review](lean/verification/source/446.md) records the precise glossary interpretation and the prior proof. This clean export does not include private research history or raw logs.

## Replay / 复现

With [elan](https://github.com/leanprover/elan) and Python 3 installed, from this directory:

~~~sh
cd lean
lake exe cache get
lake build
python3 tools/lean_audit.py
sha256sum Wowii/Spec/C446.lean Wowii/Proofs/C446.lean
python3 tools/crosscheck446.py
~~~

The last, optional check uses all 33,867 labeled graphs of orders one to six for the unrestricted bound, and all 27,470 labeled connected graphs in the original scope through order six for the original bound. It is not a premise of the proof.
