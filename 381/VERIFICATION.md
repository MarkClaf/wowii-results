# Verification record — WOWII 381

**Final result:** passed official GitHub Actions verification on 2026-12-03 UTC, using the pinned `leanprover/lean-action` v1.7.1, including full `lake build` (3,112 jobs in the research run), locked theorem-type comparison, module coverage and transitive axiom audit. The original checked commit was `d29dd5767f115fd9535d3fa3c52858be5e14b87d`. This is a clean export of the checked proof and statement, without research repository history or logs. The GitHub Actions run also checked an infrastructure-only smoke theorem; that unrelated test is not included in this package.

| Item | Value |
| --- | --- |
| Final theorem | `Wowii.Proofs.C381.verified` |
| Locked proposition | `Wowii.Spec.C381.statement` |
| Scope | Every finite simple tree with more than two vertices; denominator positive and the original inequality over the rationals |
| Lean | `v4.24.0` |
| Mathlib | `f897ebcf72cd16f89ab4577d0c826cd14afaafc7` |
| Statement file SHA-256 | `7717a901c4f471e049d49feab7b7bad685ada56ead34ff13f5a7869fadcb7737` |
| Proof file SHA-256 | `402f0ab4e09057a957f183ff519bcf1c5b5dbc617b770753b2c1c6891aa0e7eb` |
| Axioms | `propext`, `Classical.choice`, `Quot.sound` only |
| Earlier AXLE check | `verify_proof` passed, no failed declarations, errors or warnings; Lean 4.24.0. Its bundled Mathlib revision was not exposed. This was a preliminary check, not the final authority. |

## Reproduce

With [elan](https://github.com/leanprover/elan) and Python 3 installed, run from the repository root:

```sh
cd 381/lean
lake exe cache get
lake build
python3 tools/lean_audit.py
sha256sum Wowii/Spec/C381.lean Wowii/Proofs/C381.lean
```

The audit compares the elaborated theorem's declared type with the frozen proposition, verifies the import list and statement fingerprint, and prints its transitive axiom dependencies. See the [source correspondence](lean/verification/source/381.md). The official catalogue still listed the conjecture as open when checked before release; this is a proof report, not an assertion that the catalogue has accepted it.
