# Verification / 验证：WOWII 259 and 260

## Research audit / 原始审计

The official private Lean Action on commit `1976aa303f41a211e836fe955d583c2ad3719a37` passed the full Lake build (7,356 jobs), schema and source coverage, exact theorem types, and the transitive dependency audit. GitHub run **47400397017**, job **145276954813**, on 4 December 2026 UTC. An earlier audit invocation omitted the universe parameters of the reference constants; the successful run compared at matching rigid universes without changing proof, statements, or permitted dependencies.

原始 GitHub Actions 在上述固定提交上通过了完整构建、目标覆盖、精确命题以及公理依赖审计。先前的审计调用遗漏了参考声明的宇宙参数，修复只调整比较时使用的参数，没有改动定理、证明或公理白名单。

| Target | Exact Lean declaration | Transitive axioms |
| --- | --- | --- |
| 259 | `Wowii.Proofs.C259C260.verified_259` | `Classical.choice`, `Quot.sound`, `propext` |
| 260 | `Wowii.Proofs.C259C260.verified_260` | same |
| Arbitrary-set bound | `Wowii.Proofs.C259C260.verified_arbitrary_set` | same |

- Lean `4.24.0`, Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`, official lean-action `ba3fdfe5c4476c925da13bf11a005ddb47e47aee`.
- Spec SHA-256: `cd7ada25e8b9f5c23fb007da82511d71507930abc96ecd84ef9de8d2b1200373`.
- Proof SHA-256: `7c67c7854cb8a40dd384cf3994bbcd5f87753cb30daf05bdfdc0eaccaca17517`.
- Required preliminary AXLE check passed against the independently frozen declarations, using Lean 4.24.0. AXLE does not expose the repository pin for its bundled Mathlib. The independent official GitHub build is the final authority.
- [Statement correspondence / 原题对应](lean/verification/source/259-260.md) · [License scope / 许可范围](../LICENSES.md).

## Public replay / 公开复跑

The [public package job](https://github.com/MarkClaf/wowii-results/actions/runs/47401365680/job/145280425711) passed on public commit `ccf6029c5591c0ea4173434271bef8c7ffbb6da8`: full Lake build (7,354 jobs), all three exact theorem types, module and statement coverage, and only the three transitive axioms listed above.

公开仓库在上述固定提交上独立复跑通过：两个原命题及加强命题均完成完整构建、类型一致性检查和公理依赖审计。

## Reproduction / 复现

```sh
cd 259-260/lean
lake build
python3 tools/lean_audit.py
```

The audited Lean code is [Apache-2.0](lean/LICENSE); the original manuscript text is covered by the repository's CC BY 4.0 statement.
