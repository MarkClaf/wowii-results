# Verification / 验证：WOWII 324

Both the original implication and the complement-component theorem passed the official Lean Action on research commit `8dc0eb7593a04072cf5645b08d79d7620eb9f1f5`, run **47432369490**, job **145388686289**. The independent final run completed **7,356 jobs** and passed module coverage, locked reference fingerprints, exact theorem types and the transitive axiom audit.

原猜想及补图分量结构定理通过正式验证：完整 Lake 构建、覆盖审计、冻结命题指纹、精确类型检查及传递公理依赖。

| Target / 目标 | Declaration / 声明 | Transitive axioms / 传递公理 |
| --- | --- | --- |
| Original / 原猜想 | `Wowii.Proofs.C324.verified` | `Classical.choice`, `Quot.sound`, `propext` |
| Structure / 结构定理 | `Wowii.Proofs.C324.verified_structure` | Same / 同上 |

- Lean `4.24.0`; Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`; official lean-action `ba3fdfe5c4476c925da13bf11a005ddb47e47aee`.
- Spec SHA-256: `52482a9f19f582f9b3e59057078b8b55113c7edea8e3a2eab9bcc9d19128bd96`.
- Proof SHA-256: `675e84dd14bbba4ae037ec158e43ecc5b1823319cdc7af68ad2a72ca508e1e11`.
- The preliminary AXLE check passed in Lean 4.24.0; its bundled Mathlib revision was not reported. The subsequent GitHub Actions verification is authoritative.
- [Source correspondence / 原题对应](lean/verification/source/324.md) · [Licenses / 许可范围](../LICENSES.md).

## Public replay / 公开复跑

Pending for the first public proof commit. This is separate from the completed research audit above.

首个公开证明提交的公开复跑待完成；上方的正式研究审计已经通过。
