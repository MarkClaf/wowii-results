# Verification record / 验证记录 — WOWII 369

- Official GitHub Actions **passed** at exact source commit `b1a5a3dd7ced051095c5071f572e5c11998f7c37`, 3 December 2026 UTC, run **47197435436**, job **144579359726**. Full Lake build: **3,112 jobs**. Frozen specification, file coverage and exact declaration types passed.
- `Wowii.Proofs.C369.verified_refutation`, `verified_certificate31`, `verified_certificate29` establish the exact negation of the conjecture and both witness data sets. Each depends only on `propext`, `Classical.choice`, and `Quot.sound`.
- Lean **4.24.0**, Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`, official lean-action `ba3fdfe5c4476c925da13bf11a005ddb47e47aee`. Strict preliminary AXLE passed the same source with Lean 4.24.0; its exact bundled Mathlib pin is not exposed. The subsequent GitHub build is authoritative.
- Spec SHA-256 `64142e5bcbd7140079b8fb2856844fa34eb204c507715dfff8932eb0acbba9d0`; proof SHA-256 `191e00d2350d3f6244cf6420c3a5718b004a5c6012bc326ce688485d23d11a53`.
- [Source correspondence](lean/verification/source/369.md). Global minimality is independently proved by the degree-sequence certificate, **not** part of these Lean targets.

~~~sh
cd 369/lean
lake exe cache get
lake build
python3 tools/lean_audit.py
python3 tools/minimality369.py
python3 tools/check369.py
~~~
