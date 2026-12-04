# Verification / 验证：WOWII 186

## Research audit / 原始审计

The official private Lean Action on the frozen research commit `630693b876dcb571a1f99adf8d698d8b22aaa80b` passed the full Lake build (7,356 jobs), locked module and statement coverage, exact theorem type, and transitive dependency audit. GitHub run **47401160278**, job **145279644397**, on 4 December 2026 UTC.

原始 GitHub Actions 在上述固定提交上通过了完整构建、模块与命题覆盖、精确命题类型以及公理依赖审计。反例核验了生成树最大叶数 4、最大诱导二分图阶数 6，以及猜想右端 11；没有把有限穷举得到的小阶结论列为 Lean 定理。

- Refutation: `Wowii.Proofs.C186.verified : Wowii.Spec.C186.refutation`. The reference negates the exact finite graph claim at universe zero, where the explicit eight-vertex witness lives.
- Transitive axioms: `Classical.choice`, `Quot.sound`, `propext` only.
- Spec SHA-256: `e44a9cbf288b328bf9cd3dc1a02b176d3e1a8eb5346403cfbe1051ed40fa1814`.
- Proof SHA-256: `023e450f3e774919513cd6c6788b5685f7a989d45bba93f7b790efca165ad81d`.
- Lean `4.24.0`, Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`, official lean-action `ba3fdfe5c4476c925da13bf11a005ddb47e47aee`.
- The earlier AXLE check passed the complete refutation against the frozen reference without errors or warnings under Lean 4.24.0. The bundled Mathlib revision exposed by AXLE was not independently confirmed. The independent official GitHub Actions build above is the final verification authority.
- [Official statement correspondence / 原题对应](lean/verification/source/186.md) · [License scope / 许可范围](../LICENSES.md).

## Public replay / 公开复跑

The [public 186 package job](https://github.com/MarkClaf/wowii-results/actions/runs/47402162602/job/145283260703) passed on public proof commit `85bbb15672df7f4803da162b316633f59750cfeb`. The full Lake build completed 7,354 jobs. Locked coverage, exact theorem type and transitive axiom checks all passed; only the three allow-listed axioms above were found. Later documentation-only rendering fixes did not change the verified Lean files.

公开包已在上述固定证明提交上完成独立复跑。完整构建、命题一致性与公理依赖审计均通过。后续排版修正没有改动 Lean 源码。

## Reproduction / 复现

```sh
cd 186/lean
lake build
python3 tools/lean_audit.py
```

Optional small-order computation, independent of the Lean theorem:

```sh
c++ -O3 -std=c++17 experiments/small-order.cpp -o /tmp/wowii-186-scan
/tmp/wowii-186-scan
```

The [reference output](lean/experiments/small-order.txt) records labeled counts. The code package is [Apache-2.0](lean/LICENSE); the original manuscript text falls under the repository's CC BY 4.0 notice.
