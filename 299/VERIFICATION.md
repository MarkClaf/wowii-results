# Verification / 验证：WOWII 299

## Research audit / 原始审计

The exact original result and the degree-two-free strengthening passed the official Lean Action on research commit `48899d2a716f204fe7fcc611c49c2d2f2a222dc3`, run **47423037125**, job **145356271791**. The independent final run completed **7,356 jobs** and passed module coverage, locked reference fingerprints, exact theorem types, and the transitive axiom audit.

上述固定提交上的独立 GitHub Actions 验证包括完整 Lake 构建、目标覆盖、冻结命题、精确类型比对和传递公理依赖审计。原题与加强定理均通过。

| Target | Declaration | Transitive axioms |
| --- | --- | --- |
| Original / 原题 | `Wowii.Proofs.C299.verified` | `Classical.choice`, `Quot.sound`, `propext` |
| No degree-two vertices / 无二度顶点 | `Wowii.Proofs.C299.verified_no_degree_two` | Same / 同上 |

- Lean `4.24.0`; Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`; official lean-action `ba3fdfe5c4476c925da13bf11a005ddb47e47aee`.
- Spec SHA-256: `78ee2a165fc3b4322216f12a44dea66168a8fe2b5be143d01234eb4624a1daaa`.
- Proof SHA-256: `4de13ff910156854c6a5e0ca67b8be6c6ba26d4f2f1ca690ebb95c31b9439806`.
- The required preliminary AXLE comparison to the frozen targets also passed in Lean 4.24.0, with no errors or warnings. The AXLE Mathlib revision was not exposed; the subsequent official GitHub Actions run is the final research verification.
- [Original statement correspondence / 原题对应](lean/verification/source/299.md) · [License scope / 许可范围](../LICENSES.md).

## Public replay / 公开复跑

The public workflow reruns the full verification on the checked-in package. Its exact commit and package job will be added once the run completes.

公开 CI 将复跑整个验证过程。运行结束后，在此记录对应的公开提交及任务链接。

## Reproduction / 复现

```sh
cd 299/lean
lake build
python3 tools/lean_audit.py
```
