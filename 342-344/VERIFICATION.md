# Verification record / 验证记录 — WOWII 342 and 344

**Both original statements passed final verification** on 3 December 2026 UTC. The official post-AXLE GitHub Actions run at checked commit **1e262cae0e3e40dd5948635ef681f3db279c2c40** used lean-action v1.7.1 and completed all 3,113 Lake jobs. Each theorem was independently compared with its own locked declaration type. The infrastructure smoke theorem was not exported.

| Item | Value |
| --- | --- |
| WOWII 342 exact theorem | Wowii.Proofs.C342344.verified342 : Wowii.Spec.C342344.statement342 |
| WOWII 344 exact theorem | Wowii.Proofs.C342344.verified344 : Wowii.Spec.C342344.statement344 |
| Scope | All finite simple trees with n > 2, both using the complement's annihilation number |
| Lean / Lake | v4.24.0 / 5.0.0-src+797c613 |
| Mathlib revision | f897ebcf72cd16f89ab4577d0c826cd14afaafc7 |
| Frozen spec SHA-256 | 93cd0fbe6e7ba4b2a37f77b59e05881ecb41011f0cfa0917e88f43d5d7ac2f20 |
| Proof SHA-256 | 65dd6e8305f86254eddbded457f2020c403245edf8b02d5736ae0199297c7873 |
| Transitive axiom audit for each | propext, Classical.choice, Quot.sound only |
| Preliminary verification | Two separate strict AXLE passes against the identical candidate bytes, Lean 4.24.0, zero failed declarations, errors or warnings; bundled Mathlib revision undisclosed. Final authority is the later GitHub Actions audit. |

Compare the exact source interpretations for [#342](lean/verification/source/342.md) and [#344](lean/verification/source/344.md). The shared proof certifies the earlier bound by an alternate constructive depth-color argument. Recognition of the earlier theorem and separate mathematical explanations appear in [#342](../342/en.md) and [#344](../344/en.md). This export contains no private research history or raw job logs.

## Reproduce / 复现

With [elan](https://github.com/leanprover/elan) and Python 3 installed, from this directory:

~~~sh
cd lean
lake exe cache get
lake build
python3 tools/lean_audit.py
sha256sum Wowii/Spec/C342344.lean Wowii/Proofs/C342344.lean
python3 tools/crosscheck342344.py
~~~

The last step is an optional exact numerical check using 18,247 labeled trees of orders three to seven. It is not a premise of the Lean proof.
