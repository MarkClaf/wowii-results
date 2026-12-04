# Verification / 验证：WOWII 434d

## Research audit / 原始审计

The original conjecture and two stronger statements passed the official Lean Action on research commit `4e9050c0b08ac364a5186e2dd2958c25cd308392`, run **47396902909**, job **145264736143**, on 4 December 2026 UTC. The full Lake build completed **7,356 jobs**. Coverage, source fingerprints and exact theorem types all passed.

原命题及两条加强命题均通过原始研究审计。完整 Lake 构建、目标覆盖、冻结文件指纹和精确命题类型检查均已通过。正式验证依据是上述 GitHub Actions 运行，而非初验。

| Target | Exact declaration | Allow-listed transitive axioms |
| --- | --- | --- |
| 434d | `Wowii.Proofs.C434d.verified` | `Classical.choice`, `Quot.sound`, `propext` |
| Distance-four packing | `Wowii.Proofs.C434d.verified_packing` | same |
| Closed-neighborhood components | `Wowii.Proofs.C434d.verified_closedNbr` | same |

- Lean `4.24.0`; Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`; official lean-action `ba3fdfe5c4476c925da13bf11a005ddb47e47aee`.
- Spec SHA-256: `417fbfd67601d12fa84f0ae663b185fb8177d7f322f711214e6b57b6b9f669a1`.
- Proof SHA-256: `cc74656388ba6fd5a373ec013030f4343b33bbfedd01b53426a82dd882e6f6db`.
- Required preliminary AXLE check: the same three declarations passed under Lean 4.24.0 without errors or warnings. AXLE's bundled Mathlib revision is not exposed. The final authority is the independent official GitHub run above.
- [Statement correspondence / 原题对应说明](lean/verification/source/434d.md) · [License scope / 许可范围](../LICENSES.md).

## Public replay / 公开复跑

The [public workflow](https://github.com/MarkClaf/wowii-results/actions/runs/47397978603) passed on public commit `95d1ded280e981a36f0640089068564fbea4cc6b`. The [434d job](https://github.com/MarkClaf/wowii-results/actions/runs/47397978603/job/145268665654) completed the full Lake build (7,354 jobs) and checked the exact types and transitive axioms of all three declarations; only the three allow-listed axioms above were found.

公开仓库在上述固定提交上独立复跑通过。434d 的原题及两条加强命题均完成完整构建、精确命题一致性检查和公理依赖审计。

## Reproduction / 复现

From this package, using the pinned toolchain:

```sh
cd 434d/lean
lake build
python3 tools/lean_audit.py
```

The audit checks source locks, module coverage, exact theorem types, and transitive axioms. The Lean package carries its [Apache-2.0 license](lean/LICENSE), and the original manuscript text is covered by the repository's CC BY 4.0 statement.
