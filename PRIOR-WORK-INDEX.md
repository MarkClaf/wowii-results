# Prior-work and overlap audit / 先行工作与重复审查

Checked 3 December 2026 UTC. The 17 catalogue entries are not 16 priority claims or 16 independent proof techniques. This audit distinguishes the original statement from the proof, witness, strengthening, and reproducible Lean work.

| WOWII | Other public work | What this repository retains |
| --- | --- | --- |
| [111](111/en.md) | No earlier complete matching proof located in the public sources checked. | Exact statement, sharp stronger bound, and equality construction for each independence number. |
| [157](157/PRIOR-WORK.md) | Afrasyab proved the exact result with the same BFS last-layer argument and integer bound. | Later Lean verification and sharp examples for every positive radial edge count. |
| [241](241/en.md) | Gebendorfer's stronger tree bound implies the original; [Argon Lab](https://extremal-combinatorics-lab-650ebf.gitlab.io/) also gives the same tree component argument. | Separate arbitrary-graph lower bound and Lean verification. |
| [304](304/en.md) | [Argon Lab](https://extremal-combinatorics-lab-650ebf.gitlab.io/) claims the bound and describes a related clique decomposition; the inspected overview does not supply the full case analysis. | Proof on the defined domain, diameter-two case, and refutation under the zero convention for the empty maximum. |
| [305](305/en.md) | [Argon Lab](https://extremal-combinatorics-lab-650ebf.gitlab.io/) claims the original; the [classical order bound](https://doi.org/10.1002/net.3230100304) covers the large-diameter branch. | Proof on the defined domain, diameter-two strengthening and explicit treatment of the empty-maximum convention. |
| [321](321/en.md) | [Argon Lab](https://extremal-combinatorics-lab-650ebf.gitlab.io/) gives a finite-order reduction, not a complete matching implication in the material inspected. | Complete exact proof, including the finite classification. |
| [323](323/en.md) | [Argon Lab](https://extremal-combinatorics-lab-650ebf.gitlab.io/) lists a grouped resolution claim; no complete matching derivation located in the inspected material. | Exact proof and the dominating-pair strengthening. |
| [342](342/en.md) | The [2010 theorem](https://math1um.github.io/Research/r08.pdf) implies this statement. | Its own exact statement audit, with the shared construction and package. |
| [344](344/en.md) | The [same 2010 theorem](https://math1um.github.io/Research/r08.pdf) implies this statement. | A separate exact target, not a second independent main proof. |
| [356](356/en.md) | [Argon Lab](https://extremal-combinatorics-lab-650ebf.gitlab.io/) announces the result, but its displayed layer-monotonicity step is false; the classical diameter lower bound is credited separately. | Exact proof via the average-leaf-distance bound and a sharp coefficient. |
| [369](369/en.md) | [Argon Lab](https://extremal-combinatorics-lab-650ebf.gitlab.io/) already reports a different 29-vertex counterexample and the same minimum order. | Two explicit audited witnesses on a different skeleton, plus an independent computational certificate for the minimum. |
| [381](381/PRIOR-WORK.md) | Gebendorfer proves the exact statement and a stronger general-graph version. | Later independent counting proof and Lean verification. |
| [401b](401b/en.md) | [Argon Lab](https://extremal-combinatorics-lab-650ebf.gitlab.io/) gives the same 15-vertex graph and family; other public counterexamples also exist. | Independent Lean verification, not a new counterexample or a new family. |
| [432b](432b/en.md#literature-check-update) | [Argon Lab](https://extremal-combinatorics-lab-650ebf.gitlab.io/) gives a complete proof covering both graph cases. | Lean verification and the distinct matching-bound statement. |
| [434a](434a/en.md) | [Argon Lab](https://extremal-combinatorics-lab-650ebf.gitlab.io/) claims the result; its displayed inference about all minimum-degree vertices and r-trees fails. | Independent deletion lemma, exact proof and extensions. |
| [434b](434b/en.md) | [Argon Lab](https://extremal-combinatorics-lab-650ebf.gitlab.io/) proves the first clause, but the second uses the invalid inference also described for 434a. | Both exact clauses and the common 434a–434b strengthening. Count the unified theorem once as a contribution. |
| [446](446/en.md) | [Dubey's worklog](https://gist.github.com/siddhantdubey/22f22a7a23db5174ee59e32eaa8724aa/fdb1276794056c8af4a3ba730383f7e9629bb87c#file-gistfile1-txt-L915) has the same injection for the original case. | Independent Lean verification and general-`k` variants, not priority for the original. |

- **Result-level overlap:** seven affirmative originals have a complete other proof or are already consequences of a stronger result (157, 241, 342, 344, 381, 432b, 446). Both original refutations were previously known (369, 401b). For 369 the minimum-order result overlaps but the audited witness does not; for 401b even the cited witness and family overlap.
- **No complete matching proof located:** 111, 321, 323, 356, 434a, 434b, based on the sources checked. Several have an external claim or relevant partial argument. None is asserted to be a first proof. The two scope audits, 304 and 305, are counted separately from this list.
- **Internal source reuse:** 342 and 344 share one package and CI run but use separately audited propositions. The 304 replay package contains byte-identical copies of the 305 specification and proof; 434b likewise includes unchanged 434a files. These are dependencies, not additional results. The same $K_3$ witnesses the zero-empty issue for 304 and 305, but against different inequalities. No duplicate catalogue row was found.
- **Scope of this review:** public papers, official entries, known repository notes, and targeted searches. A missing source is not proof of originality.

中文速览：16 个发布题号中，7 个原结论已有完整证明或可由已知更强定理推出，2 个已有公开反例，5 个在本次范围内未见另一份完整可核查的原题证明，另 2 个是定义域与空最大值的分情形结果。结果重复不等于全部工作重复；逐条保留形式化、加强界和不同反例的独立贡献，且不把共用源码或统一定理重复计为新成果。
