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

The [repository-wide public replay](https://github.com/MarkClaf/wowii-results/actions/runs/47437178698) passed for 27 entries across 25 Lean packages. The [324 package job](https://github.com/MarkClaf/wowii-results/actions/runs/47437178698/job/145405372365) ran on exact public proof commit `a084636ac169c17f558c7b436a73f65f22dbb5fc`, completed the full Lake build (7,354 jobs) and verified coverage, locked fingerprints, exact theorem types and transitive axioms for both published declarations. Only the three allowed axioms listed above were found.

公开复跑通过。该题的专属任务在上述固定公开证明提交上完成完整编译，并对原题和结构定理通过覆盖、命题及公理检查。随后仅调整了中英文稿的公式排版，Lean 文件未改。
