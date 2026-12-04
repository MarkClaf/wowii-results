# Verification record / 验证记录: WOWII 182

## Public replay / 公开复跑

[Public job 145028332298](https://github.com/MarkClaf/wowii-results/actions/runs/47329233961/job/145028332298) passed the full Lean build, statement coverage, exact theorem-type comparison, and transitive axiom audit for this package on public commit `52176f86f504803c9c0674a4eb4a6a96d2ca3fda`. This is the public replay of the exported Lean sources, separate from the original research audit.

[公开任务 145028332298](https://github.com/MarkClaf/wowii-results/actions/runs/47329233961/job/145028332298) 已通过完整编译、目标覆盖、命题类型和公理审计。

The authoritative GitHub Actions audit passed on 4 December 2026 UTC, following strict zero-warning preliminary AXLE verification of the matching source. The proof and specification in this directory are copied byte for byte from the audited commit.

| Item | Verified result |
| --- | --- |
| Audited source commit | `ada863d126b212cc95a6e449702d5754abedc3e0` |
| GitHub Actions run / job (private audit) | `47268182594` / `144823949764` |
| Full Lake build | Passed, 7356 jobs |
| Exact theorem types and locked module coverage | Passed for all three statements; no omitted modules |
| Transitive axiom dependencies on each target | `Classical.choice`, `Quot.sound`, `propext` only |
| Lean / Lake | `v4.24.0` / `5.0.0-src+797c613` |
| Mathlib | `f897ebcf72cd16f89ab4577d0c826cd14afaafc7` |
| Proof SHA-256 | `ce498330fad151f39fad14af89e24fcea32125258815dd730f822404ea9667a5` |
| Frozen specification SHA-256 | `2d18775362de74f64661764ad041e6896557ea53371ca9030d1c1f0e976eceb3` |
| Preliminary AXLE request | `4287a121-cee9-4608-b2f0-f9e31dc50bbe` (bundled Mathlib revision undisclosed) |

| Lean declaration | Statement |
| --- | --- |
| `Wowii.Proofs.C182.verified` | `Wowii.Spec.C182.statement`: official inequality |
| `Wowii.Proofs.C182.verified_ambient` | `Wowii.Spec.C182.ambientStatement`: stronger ambient degree |
| `Wowii.Proofs.C182.verified_equality` | `Wowii.Spec.C182.equalityStatement`: both directions of the equality structure theorem |

The preliminary result is not the final authority. The official audit verified that the theorem types match the frozen declarations with rigid universe arguments, then checked the transitive dependencies. The internal smoke test is not part of this public replay package. Replay from this directory:

```sh
cd lean
lake exe cache get
python3 tools/lean_audit.py --preflight
lake build
python3 tools/lean_audit.py
```

This export includes only final reviewed files, not private job logs or intermediate material.
