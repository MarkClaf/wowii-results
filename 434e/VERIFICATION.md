# Verification / 验证：WOWII 434e

## Research audit / 原始审计

The original conjecture and both auxiliary results passed the independent official Lean Action on research commit `a7e130a8de6b42922c7b5502eb19edad6c1a89ee`, run **47411397767**, job **145315563210**. The full Lake build on 4 December 2026 UTC completed **7,356 jobs**. Source coverage, locked reference fingerprints, exact theorem types, and transitive axiom audit all passed.

原题及两条辅助定理通过了上述固定提交上的独立 GitHub Actions 验证，包括完整 Lake 构建、目标覆盖、冻结命题、精确类型与传递公理依赖审计。

| Target | Exact Lean declaration | Transitive axioms |
| --- | --- | --- |
| 434e | `Wowii.Proofs.C434e.verified` | `Classical.choice`, `Quot.sound`, `propext` |
| Local slack bound | `Wowii.Proofs.C434e.verified_slack` | same |
| Extremal radius-two case | `Wowii.Proofs.C434e.verified_extreme` | same |

- Lean `4.24.0`; Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`; official lean-action `ba3fdfe5c4476c925da13bf11a005ddb47e47aee`.
- Spec SHA-256: `938a302e7dd5f76597d0c0aac54eb4b3443c18e834f48e5b997fe6967c96db25`.
- Proof SHA-256: `b2a316bded0d0fb65eaf1b08802395b676dc797c014041e2a733ef417fc66916`.
- Required preliminary AXLE passed against the independently frozen statements with no errors or warnings, under Lean 4.24.0. AXLE's bundled Mathlib revision is not exposed. The final authority is the subsequent official GitHub Actions audit.
- [Original statement correspondence / 原题对应](lean/verification/source/434e.md) · [License scope / 许可范围](../LICENSES.md).

## Public replay / 公开复跑

The [public workflow](https://github.com/MarkClaf/wowii-results/actions/runs/47412450586) passed on public proof commit `bbad28c36f7b821d7e821bf7377f6b531bafdf8d`. The [434e package job](https://github.com/MarkClaf/wowii-results/actions/runs/47412450586/job/145319424994) completed the full Lake build (7,354 jobs), locked coverage, exact theorem types, and the transitive axiom audit for the original conjecture and both auxiliary results. Only the three allow-listed axioms above were found.

公开仓库在上述固定证明提交上独立复跑通过：原猜想及两条辅助结论均通过完整构建、覆盖、精确命题类型比对和公理依赖审计。

## Reproduction / 复现

```sh
cd 434e/lean
lake build
python3 tools/lean_audit.py
```

The package carries its [Apache-2.0 license](lean/LICENSE). The original manuscript text is covered by the repository’s CC BY 4.0 statement.
