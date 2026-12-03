# Verification record / 验证记录 — WOWII 432b

**Both statements passed final verification** on 3 December 2026 UTC. The post-AXLE run used the official lean-action v1.7.1 at **57b3671653c9356ed9261512ed45d5d291317132**; the full Lake build completed with 3,120 jobs. The unrelated infrastructure smoke theorem is omitted from the public replay package.

| Item | Value |
| --- | --- |
| Original | Wowii.Proofs.C432b.verified : Wowii.Spec.C432b.statement |
| Companion bound | Wowii.Proofs.C432b.verified_matching : Wowii.Spec.C432b.matchingStatement |
| Domain | Finite simple connected graphs of order greater than three |
| Lean / Lake | v4.24.0 / 5.0.0-src+797c613 |
| Mathlib pin | f897ebcf72cd16f89ab4577d0c826cd14afaafc7 |
| Spec SHA-256 | 6929bf7cb7a41d1486c53d89843054861e64a9c3714351594a00126bbfb59ffd |
| Proof SHA-256 | c917007b84f876f63d51aae3f79067f1979602b8f9d5bb2801abca00db8c6d1d |
| Exact declaration types and coverage | Passed for both statements |
| Transitive axiom audit | propext, Classical.choice, Quot.sound only for each theorem |
| Preliminary AXLE | Two strict verify_proof passes against the same candidate, Lean 4.24.0; zero failed declarations, errors, or warnings. Bundled Mathlib revision undisclosed. Not the final authority. |

The [source review](lean/verification/source/432b.md) explains the original definitions and the separately frozen matching statement. The exact proof and specification bytes are exported without private research history or logs.

## Reproduce / 复现

With [elan](https://github.com/leanprover/elan) and Python 3 available, run from this directory:

~~~sh
cd lean
lake exe cache get
lake build
python3 tools/lean_audit.py
sha256sum Wowii/Spec/C432b.lean Wowii/Proofs/C432b.lean
python3 tools/crosscheck432b.py
~~~

The last command is a separate finite cross-check, not a premise of the proof.
