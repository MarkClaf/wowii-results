# Verification record / 验证记录 — WOWII 241

## Public replay / 公开复跑

[Public job 145028332209](https://github.com/MarkClaf/wowii-results/actions/runs/47329233961/job/145028332209) passed the full Lean build, statement coverage, exact theorem-type comparison, and transitive axiom audit for this package on public commit `52176f86f504803c9c0674a4eb4a6a96d2ca3fda`. This is the public replay of the exported Lean sources, separate from the original research audit.

[公开任务 145028332209](https://github.com/MarkClaf/wowii-results/actions/runs/47329233961/job/145028332209) 已通过完整编译、目标覆盖、命题类型和公理审计。

- Official final GitHub Actions: **passed**, 3 December 2026 UTC, exact source `dc2fe80cb0d1cf550a022c4bf81691743b1e05a0`, run **47189872477**, job **144552075496**. The complete Lake build passed all **3,113 jobs**.
- Exact targets: `Wowii.Proofs.C241.verified : Wowii.Spec.C241.statement`, `Wowii.Proofs.C241.verified_strong : Wowii.Spec.C241.strongStatement`, and `Wowii.Proofs.C241.verified_rational : Wowii.Spec.C241.rationalStatement`. All three passed file coverage, locked reference fingerprint, exact declaration type, and transitive dependency checks. Each depends only on `propext`, `Classical.choice`, and `Quot.sound`.
- Lean **4.24.0**, Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`; official lean-action commit `ba3fdfe5c4476c925da13bf11a005ddb47e47aee`.
- Strict preliminary AXLE passed the same three targets, proof and spec bytes. AXLE used Lean 4.24.0; the exact bundled Mathlib pin was not exposed. The later GitHub Actions result is authoritative.
- Spec SHA-256: `ea127ad1b059cdba7ff1c26ec52d19b39be26a72099768fc38aaf82dae86186f`.
- Proof SHA-256: `9e59a0e2cd984fadfb6541715e5f171ff8cfe7f41836c5a9749cdef8edf06815`.
- [Source correspondence and conventions](lean/verification/source/241.md).

With elan and Python 3 installed:

~~~sh
cd 241/lean
lake exe cache get
lake build
python3 tools/lean_audit.py
sha256sum Wowii/Spec/C241.lean Wowii/Proofs/C241.lean
~~~
