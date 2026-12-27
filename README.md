# Written on the Wall II — Verified Results

This public archive collects Lean-checked proofs, counterexamples, and scope analyses for graph-theory conjectures from [Written on the Wall II](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html). It is not the official catalogue. Lean verification is not a claim of external peer review.

See the [prior-work and overlap audit](PRIOR-WORK-INDEX.md) for earlier proofs, repeated witnesses, and shared Lean dependencies. An indexed result is not a priority claim.

<!-- research-progress:start -->
## Research progress

**27 published conjecture entries.** These counts describe the results in this archive, not the status of the entire WOWII catalogue.

Expand a category to find a conjecture by number. Each number opens its English write-up.

<details>
<summary><strong>No other complete proof located</strong> (9)</summary>

No other complete proof of the exact statement was found in the sources checked, including the 27 December 2026 UTC catalogue and registry follow-up. Some submissions remain pending review. This is not a claim of priority.

[#182](182/en.md) · [#259](259/en.md) · [#260](260/en.md) · [#299](299/en.md) · [#321](321/en.md) · [#323](323/en.md) · [#324](324/en.md) · [#434a](434a/en.md) · [#434b](434b/en.md)

</details>

<details>
<summary><strong>Additional complete external proofs registered after v1.1.1</strong> (4)</summary>

The external registry now contains independently checkable formal proofs of these same targets. Registration dates do not establish when the arguments were first discovered; the archive's original contributions remain unchanged.

[#111](111/en.md) · [#356](356/en.md) · [#434d](434d/en.md) · [#434e](434e/en.md)

</details>

<details>
<summary><strong>Known proofs or results from prior bounds</strong> (9)</summary>

Includes independent Lean verification, new formalizations, and extensions of previously known results.

[#157](157/en.md) · [#235](235/en.md) · [#241](241/en.md) · [#342](342/en.md) · [#344](344/en.md) · [#381](381/en.md) · [#392b](392b/en.md) · [#432b](432b/en.md) · [#446](446/en.md)

</details>

<details>
<summary><strong>No other complete counterexample located</strong> (1)</summary>

A reproducible refutation is included here; no earlier complete matching counterexample was found in the sources checked. This is not a claim of priority.

[#186](186/en.md)

</details>

<details>
<summary><strong>Previously published counterexamples</strong> (2)</summary>

Includes independent checks, alternate witnesses, or further information about known refutations.

[#369](369/en.md) · [#401b](401b/en.md)

</details>

<details>
<summary><strong>Scope and convention analyses</strong> (2)</summary>

Results that depend on how a boundary case or a special convention is handled.

[#304](304/en.md) · [#305](305/en.md)

</details>

[Full results table](#results) · [Prior-work and official-status audit](PRIOR-WORK-INDEX.md) · [Public Lean verification](#public-lean-verification)

Official catalogue snapshot (23 December 2026, checked 27 December UTC): two of these 27 entries are closed as counterexamples, 23 are open pending review, and two are open without a pending-review flag. These statuses are separate from the archive's Lean checks.

<!-- research-progress:end -->

## Results

| Conjecture | Result | Papers | Lean and verification |
| --- | --- | --- | --- |
| 111 | Proved: sharp local-independence bound, with equality for every independence number ≥ 2 | [English](111/en.md) · [中文](111/zh.md) | [Lean](111/lean/Wowii/Proofs/C111.lean) · [Audit](111/VERIFICATION.md) |
| 157 | Lean verification of [Afrasyab’s earlier result](157/PRIOR-WORK.md); sharpness constructions for every positive radial edge count are in the write-up, outside the Lean audit | [English](157/en.md) · [中文](157/zh.md) | [Lean source](157/lean/Wowii/Proofs/C157.lean) · [Verification record](157/VERIFICATION.md) |
| 182 | Proved: spanning-tree leaves and square-graph periphery, with an ambient-degree strengthening and odd-cycle equality classification | [English](182/en.md) · [中文](182/zh.md) | [Lean](182/lean/Wowii/Proofs/C182.lean) · [Audit](182/VERIFICATION.md) |
| 186 | Refuted and formalized: an eight-vertex graph gives 10 < 11 under the original-graph neighborhood and set-distance convention | [English](186/en.md) · [中文](186/zh.md) | [Lean](186/lean/Wowii/Proofs/C186.lean) · [Audit](186/VERIFICATION.md) |
| 235 | Proved and formalized: prior triameter bound with bipartite refinement; direct proof via a small connected core and distance packing | [English](235/en.md) · [中文](235/zh.md) | [Lean](235/lean/Wowii/Proofs/C235.lean) · [Audit](235/VERIFICATION.md) |
| 241 | Known for trees; verified general closed-neighborhood bound and an unfloored result | [English](241/en.md) · [中文](241/zh.md) | [Lean](241/lean/Wowii/Proofs/C241.lean) · [Audit](241/VERIFICATION.md) |
| 259 | Proved and formalized: external neighborhood of the maximum-degree vertices | [English](259/en.md) · [中文](259/zh.md) | [Lean](259-260/lean/Wowii/Proofs/C259C260.lean) · [Audit](259/VERIFICATION.md) |
| 260 | Proved and formalized: external neighborhood of the peripheral vertices | [English](260/en.md) · [中文](260/zh.md) | [Lean](259-260/lean/Wowii/Proofs/C259C260.lean) · [Audit](260/VERIFICATION.md) |
| 299 | Independent proof and Lean verification: total domination, annihilation, and the degree-two penalty | [English](299/en.md) · [中文](299/zh.md) | [Lean](299/lean/Wowii/Proofs/C299.lean) · [Audit](299/VERIFICATION.md) |
| 304 | Defined-domain proof and triangle refutation under zero-empty convention | [English](304/en.md) · [中文](304/zh.md) | [Lean](304/lean/Wowii/Proofs/C304.lean) · [Audit](304/VERIFICATION.md) |
| 305 | True on defined domain; triangle refutes zero-empty convention; stronger at diameter two | [English](305/en.md) · [中文](305/zh.md) | [Lean](305/lean/Wowii/Proofs/C305.lean) · [Audit](305/VERIFICATION.md) |
| 321 | Proved: average eccentricity, maximum transmission, and well-total-domination | [English](321/en.md) · [中文](321/zh.md) | [Lean source](321/lean/Wowii/Proofs/C321.lean) · [Verification record](321/VERIFICATION.md) |
| 323 | Proved and formalized: every total dominating set contains a pair | [English](323/en.md) · [中文](323/zh.md) | [Lean](323/lean/Wowii/Proofs/C323.lean) · [Audit](323/VERIFICATION.md) |
| 324 | Proved and formalized: universal vertices in complement components | [English](324/en.md) · [中文](324/zh.md) | [Lean](324/lean/Wowii/Proofs/C324.lean) · [Audit](324/VERIFICATION.md) |
| 342 | Known result, independently verified: isolated supports and annihilation number | [English](342/en.md) · [中文](342/zh.md) | [Lean](342-344/lean/Wowii/Proofs/C342344.lean) · [Audit](342/VERIFICATION.md) |
| 344 | Known result, independently verified: support-and-leaf components | [English](344/en.md) · [中文](344/zh.md) | [Lean](342-344/lean/Wowii/Proofs/C342344.lean) · [Audit](344/VERIFICATION.md) |
| 356 | Proved: sharp coefficient 2 between total domination and average leaf distance | [English](356/en.md) · [中文](356/zh.md) | [Lean source](356/lean/Wowii/Proofs/C356.lean) · [Verification record](356/VERIFICATION.md) |
| 369 | Refuted in Lean with 31- and 29-vertex witnesses; a separate computational certificate establishes minimum order (not a Lean target) | [English](369/en.md) · [中文](369/zh.md) | [Lean](369/lean/Wowii/Proofs/C369.lean) · [Audit](369/VERIFICATION.md) |
| 381 | Independent Lean verification of an [earlier proved result](381/PRIOR-WORK.md); complete original tree domain | [English](381/en.md) · [中文](381/zh.md) | [Lean source](381/lean/Wowii/Proofs/C381.lean) · [Verification record](381/VERIFICATION.md) |
| 392b | Alternative Lean-verified proof of [an earlier result](https://github.com/Toolbloxindex/solved-problems/releases/tag/v1.2.0): 2-domination via a constrained cut | [English](392b/en.md) · [中文](392b/zh.md) | [Lean](392b/lean/Wowii/Proofs/C392b.lean) · [Audit](392b/VERIFICATION.md) |
| 401b | Earlier star-of-triangles counterexample, independently verified in Lean | [English](401b/en.md) · [中文](401b/zh.md) | [Lean](401b/lean/Wowii/Proofs/C401b.lean) · [Audit](401b/VERIFICATION.md) |
| 432b | Independent Lean verification of a previously proved result, with a companion matching bound | [English](432b/en.md) · [中文](432b/zh.md) | [Lean source](432b/lean/Wowii/Proofs/C432b.lean) · [Verification record](432b/VERIFICATION.md) |
| 434a | Proved and generalized: independent domination via complement degeneracy | [English](434a/en.md) · [中文](434a/zh.md) | [Lean](434a/lean/Wowii/Proofs/C434a.lean) · [Audit](434a/VERIFICATION.md) |
| 434b | Both clauses proved; unified 434a–434b independent-domination bound | [English](434b/en.md) · [中文](434b/zh.md) | [Lean](434b/lean/Wowii/Proofs/C434b.lean) · [Joint audit](434b/VERIFICATION.md) |
| 434d | Proved: distance-four packing and independent domination | [English](434d/en.md) · [中文](434d/zh.md) | [Lean](434d/lean/Wowii/Proofs/C434d.lean) · [Audit](434d/VERIFICATION.md) |
| 434e | Proved: independent domination and center-set eccentricity, via a spanning-tree bound and the radius-two extremal case | [English](434e/en.md) · [中文](434e/zh.md) | [Lean](434e/lean/Wowii/Proofs/C434e.lean) · [Audit](434e/VERIFICATION.md) |
| 446 | Independent Lean verification of Dubey’s earlier proof, with a general k-independence bound | [English](446/en.md) · [中文](446/zh.md) | [Lean](446/lean/Wowii/Proofs/C446.lean) · [Audit](446/VERIFICATION.md) |

Each entry links to the English and Chinese write-ups, the Lean sources, and a verification record identifying the exact statements checked. The write-ups credit prior work and disclose AI assistance.

## Public Lean verification

The [public Lean workflow](https://github.com/MarkClaf/wowii-results/actions/workflows/public-lean.yml) independently replays published Lean packages on standard GitHub-hosted runners. It checks package and statement coverage, builds with the package’s pinned toolchain and dependencies, and audits exact theorem types and transitive axioms. When new or changed Lean proof packages are published, their verification records identify the corresponding public commit and replay outcome. A pending, skipped, or failed result is not a pass.

Release baseline: the [27-entry public replay](https://github.com/MarkClaf/wowii-results/actions/runs/47684369678) passed all 25 Lean packages at commit `bdb3a8c`. The v1.1.0 and v1.1.1 snapshots use identical proof, dependency, and workflow files; v1.1.1 does not report a new Lean replay. The homepage reports repository-wide status; per-result details stay in the verification records.

## Versions and citation

[v1.1.1](https://github.com/MarkClaf/wowii-results/releases/tag/v1.1.1) is the latest citable snapshot of 27 entries. This documentation patch expands the intermediate reasoning in the English and Simplified Chinese write-ups and fixes formula rendering in #324 and #434e. It does not change theorem statements, result classifications, attribution, or Lean sources. Use the [v1.1.1 citation metadata](https://github.com/MarkClaf/wowii-results/blob/v1.1.1/CITATION.cff) for this snapshot. When citing an individual result, give the write-up's version or commit and credit the prior work cited there.

[v1.1.0](https://github.com/MarkClaf/wowii-results/releases/tag/v1.1.0) added eight entries to v1.0.1: 186, 259, 260, 299, 324, 392b, 434d, and 434e. [v1.0.1](https://github.com/MarkClaf/wowii-results/releases/tag/v1.0.1) and [v1.0.0](https://github.com/MarkClaf/wowii-results/releases/tag/v1.0.0) remain available as fixed snapshots of 19 and 18 entries, respectively. The default branch may include changes after the latest tag.

Published corrections are recorded in [Corrections](CORRECTIONS.md). Fixed citation snapshots are not rewritten.

## Licenses

Original manuscript text is licensed under CC BY 4.0; original Lean code and verification tools are licensed under Apache 2.0. See [license scope and third-party exclusions](LICENSES.md).
