# Verification record / 验证记录 — WOWII 305

- Official GitHub Actions **passed** at exact source commit `4197b198bbad3618bb0e9737e3ed5d388ed61910`, 3 December 2026 UTC, run **47194742186**, job **144569600396**. The full Lake build completed all **3,113 jobs**. Coverage and exact declaration types matched the locked statements.
- Four audited theorems: `Wowii.Proofs.C305.verified : Wowii.Spec.C305.meaningfulStatement`, `verified_strong : strongStatement`, `verified_classic : classicStatement`, and `verified_zero_refutation : zeroConventionRefutation`. Each depends only on `propext`, `Classical.choice`, and `Quot.sound`.
- Lean **4.24.0**, Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`; official lean-action `ba3fdfe5c4476c925da13bf11a005ddb47e47aee`.
- The same source and declarations passed strict preliminary AXLE with Lean 4.24.0; its exact bundled Mathlib pin was not exposed. The later GitHub audit is authoritative.
- Spec SHA-256 `9dc57eb84ce7c6811cdada954f8d8f458f1f51744795a22c1ddf733da5dd7257`; proof SHA-256 `411adfc6e0d27c9887c7bd110a8f4b705cc607ef2ad4cbdf2c110dd0be615c8b`.
- [Source correspondence](lean/verification/source/305.md).

With elan and Python 3:

~~~sh
cd 305/lean
lake exe cache get
lake build
python3 tools/lean_audit.py
sha256sum Wowii/Spec/C305.lean Wowii/Proofs/C305.lean
~~~
