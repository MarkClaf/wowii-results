# Verification record / 验证记录 — WOWII 304

- Official GitHub Actions **passed** at exact source commit `d9b76cb3a54c21a0ff6b15ff8507cfff472cf796`, 3 December 2026 UTC, run **47200692065**, job **144591173129**. The full Lake build completed all **3,115 jobs**. Coverage, statement fingerprints and exact declaration types passed.
- `Wowii.Proofs.C304.verified` verifies the bound with a nonempty complement-edge set, `verified_short` verifies the $M<n$ branch independently, and `verified_zero_refutation` refutes the broad zero-empty reading. Each depends only on `propext`, `Classical.choice`, `Quot.sound`. Four unchanged 305 targets were audited again and passed.
- Lean **4.24.0**, Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`, official lean-action `ba3fdfe5c4476c925da13bf11a005ddb47e47aee`. Strict preliminary AXLE checked identical proof bytes with Lean 4.24.0; the bundled Mathlib revision was not exposed. The subsequent GitHub build is authoritative.
- Spec SHA-256 `c6a6eac075674898af0defc3bf4aefea74aad4a8768862ddfe06e5f0cf466d5d`; repaired proof SHA-256 `e25d394c6b0cc43cb9a12878217b43a10b8dd3c1e4eb997fc074faa8b300ca35`.
- [Source correspondence](lean/verification/source/304.md).

~~~sh
cd 304/lean
lake exe cache get
lake build
python3 tools/lean_audit.py
~~~
