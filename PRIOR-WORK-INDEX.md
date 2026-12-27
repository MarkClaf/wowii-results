# Prior-work and overlap audit / 先行工作与重复审查

Checked 4 December 2026 UTC. The 27 catalogue entries do not represent priority claims or necessarily independent proof techniques. This audit distinguishes the original statement from the proof, witness, strengthening, and reproducible Lean work.

| WOWII | Other public work | What this repository retains |
| --- | --- | --- |
| [111](111/en.md) | No earlier complete matching proof located in the public sources checked. | Exact statement, sharp stronger bound, and equality construction for each independence number. |
| [157](157/PRIOR-WORK.md) | Afrasyab proved the exact result with the same BFS last-layer argument and integer bound. | Later Lean verification and sharp examples for every positive radial edge count. |
| [182](182/en.md) | [DeLaViña–Waller](https://doi.org/10.37236/757) gives the two base bounds. [Argon Lab](https://extremal-combinatorics-lab-650ebf.gitlab.io/) gives a related geodesic observation for a differently stated right-hand side; no complete matching proof located. | Exact official inequality, stronger ambient-degree bound, and a complete equality characterization. |
| [186](186/en.md) | An [earlier co-Petersen candidate](https://github.com/Kuberwastaken/c5-k4/blob/main/results/expansion/wowii_186_status_audit.md) was abandoned after a parameter-reading correction. No earlier complete matching counterexample was located. | Eight-vertex Lean-certified counterexample for the original-graph outer parameters, plus a separate small-order scan. |
| [235](235/en.md) | [Henning–Yeo (2014)](https://doi.org/10.1016/j.dam.2014.03.013) gives the general perimeter bound and the lower bound that yields 235 after handling the two-member bipartite case. [Argon Lab](https://extremal-combinatorics-lab-650ebf.gitlab.io/) also claims the exact inequality. | Exact unconditional Lean proof, via a connected-core construction, separation packing, and the small parity case; no priority claim. |
| [241](241/en.md) | Gebendorfer's stronger tree bound implies the original; [Argon Lab](https://extremal-combinatorics-lab-650ebf.gitlab.io/) also gives the same tree component argument. | Separate arbitrary-graph lower bound and Lean verification. |
| [259](259/en.md) | [Argon Lab](https://extremal-combinatorics-lab-650ebf.gitlab.io/) reports a resolution claim; no complete proof matching the statement was located in the sources checked. | Exact Lean proof, using the shared arbitrary-set bound and the specific path/cycle case. |
| [260](260/en.md) | [Argon Lab](https://extremal-combinatorics-lab-650ebf.gitlab.io/) reports a resolution claim; no complete proof matching the statement was located in the sources checked. | Exact Lean proof, using the shared arbitrary-set bound and the specific path/cycle case. |
| [299](299/en.md) | [Jakovac](https://arxiv.org/abs/2609.10795) and earlier minimum-degree bounds cover the minimum-degree-at-least-two case; the [Formal Conjectures draft](https://github.com/google-deepmind/formal-conjectures/pull/8788) states the general case without a complete proof. | Independent proof adding the unrestricted leaf cases, the degree-two-free strengthening, and exact Lean verification. |
| [304](304/en.md) | [Argon Lab](https://extremal-combinatorics-lab-650ebf.gitlab.io/) claims the bound and describes a related clique decomposition; the inspected overview does not supply the full case analysis. | Proof on the defined domain, diameter-two case, and refutation under the zero convention for the empty maximum. |
| [305](305/en.md) | [Argon Lab](https://extremal-combinatorics-lab-650ebf.gitlab.io/) claims the original; the [classical order bound](https://doi.org/10.1002/net.3230100304) covers the large-diameter branch. | Proof on the defined domain, diameter-two strengthening and explicit treatment of the empty-maximum convention. |
| [321](321/en.md) | [Argon Lab](https://extremal-combinatorics-lab-650ebf.gitlab.io/) gives a finite-order reduction, not a complete matching implication in the material inspected. | Complete exact proof, including the finite classification. |
| [323](323/en.md) | [Argon Lab](https://extremal-combinatorics-lab-650ebf.gitlab.io/) lists a grouped resolution claim; no complete matching derivation located in the inspected material. | Exact proof and the dominating-pair strengthening. |
| [324](324/en.md) | [Argon Lab](https://extremal-combinatorics-lab-650ebf.gitlab.io/) lists an earlier grouped resolution claim; no complete matching derivation located in the inspected material. | Exact implication, universal-vertex structure for complement components and the two-vertex total domination corollary. |
| [342](342/en.md) | The [2010 theorem](https://math1um.github.io/Research/r08.pdf) implies this statement. | Its own exact statement audit, with the shared construction and package. |
| [344](344/en.md) | The [same 2010 theorem](https://math1um.github.io/Research/r08.pdf) implies this statement. | A separate exact target, not a second independent main proof. |
| [356](356/en.md) | [Argon Lab](https://extremal-combinatorics-lab-650ebf.gitlab.io/) announces the result, but its displayed layer-monotonicity step is false; the classical diameter lower bound is credited separately. | Exact proof via the average-leaf-distance bound and a sharp coefficient. |
| [369](369/en.md) | [Argon Lab](https://extremal-combinatorics-lab-650ebf.gitlab.io/) already reports a different 29-vertex counterexample and the same minimum order. | Two explicit audited witnesses on a different skeleton, plus an independent computational certificate for the minimum. |
| [381](381/PRIOR-WORK.md) | Gebendorfer proves the exact statement and a stronger general-graph version. | Later independent counting proof and Lean verification. |
| [392b](392b/en.md) | [Tomás Correia, 26 Nov 2026](https://github.com/Toolbloxindex/solved-problems/releases/tag/v1.2.0) proved and formalized the exact statement, including graphs with leaves. [DeLaViña et al. (2011)](https://doi.org/10.1016/j.aml.2011.01.013) give the earlier cut-and-matching bound covering the case without leaves. | An alternative proof and independent Lean verification; prescribed path colors and endpoint charges handle deficits rather than preselecting all exceptional vertices. |
| [401b](401b/en.md) | [Argon Lab](https://extremal-combinatorics-lab-650ebf.gitlab.io/) gives the same 15-vertex graph and family; other public counterexamples also exist. | Independent Lean verification, not a new counterexample or a new family. |
| [432b](432b/en.md#literature-check-update) | [Argon Lab](https://extremal-combinatorics-lab-650ebf.gitlab.io/) gives a complete proof covering both graph cases. | Lean verification and the distinct matching-bound statement. |
| [434a](434a/en.md) | [Argon Lab](https://extremal-combinatorics-lab-650ebf.gitlab.io/) claims the result; its displayed inference about all minimum-degree vertices and r-trees fails. | Independent deletion lemma, exact proof and extensions. |
| [434b](434b/en.md) | [Argon Lab](https://extremal-combinatorics-lab-650ebf.gitlab.io/) proves the first clause, but the second uses the invalid inference also described for 434a. | Both exact clauses and the common 434a–434b strengthening. Count the unified theorem once as a contribution. |
| [434d](434d/en.md) | [Argon Lab](https://extremal-combinatorics-lab-650ebf.gitlab.io/) lists a resolution claim; no complete matching earlier proof was located in the sources checked. | Independent distance-four packing proof, closed-neighborhood strengthening, and exact Lean verification. |
| [434e](434e/en.md) | [Argon Lab](https://extremal-combinatorics-lab-650ebf.gitlab.io/) reported a resolution claim; its available outline does not establish the key layer bound. | Full Lean verification, local star-spanning-tree slack bound, and the radius-two extremal theorem. |
| [446](446/en.md) | [Dubey's worklog](https://gist.github.com/siddhantdubey/22f22a7a23db5174ee59e32eaa8724aa/fdb1276794056c8af4a3ba730383f7e9629bb87c#file-gistfile1-txt-L915) has the same injection for the original case. | Independent Lean verification and general-`k` variants, not priority for the original. |

- **Result-level overlap:** nine affirmative originals have a complete other proof or follow from prior bounds with an elementary adjustment (157, 235, 241, 342, 344, 381, 392b, 432b, 446). Two original refutations were previously known (369, 401b). The sources checked did not yield a complete earlier matching counterexample for 186. For 369 the minimum-order result overlaps but the audited witness does not; for 401b even the cited witness and family overlap.
- **No complete matching proof located:** 111, 182, 259, 260, 299, 321, 323, 324, 356, 434a, 434b, 434d, 434e, based on the sources checked. Several have an external claim or relevant partial argument. None is asserted to be a first proof. The two scope audits, 304 and 305, are counted separately from this list.
- **Internal source reuse:** 342 and 344 share one package and CI run but use separately audited propositions. The 304 replay package contains byte-identical copies of the 305 specification and proof; 434b likewise includes unchanged 434a files. These are dependencies, not additional results. The same $`K_3`$ witnesses the zero-empty issue for 304 and 305, but against different inequalities. No duplicate catalogue row was found.
- **Scope of this review:** public papers, official entries, known repository notes, and targeted searches. A missing source is not proof of originality.

中文速览：27 个发布题号中，9 个原结论已有完整证明或可由已知界加简单补充推出，2 个已有其他公开反例，1 个未检得其他完整反例，13 个在本次范围内未见另一份完整可核查的原题证明，另 2 个是定义域与空最大值的分情形结果。结果重复不等于全部工作重复；逐条保留形式化、加强界和不同反例的独立贡献，且不把共用源码或统一定理重复计为新成果。

## Catalogue and external-proof follow-up (27 December 2026 UTC) / 官方状态及外部证明复核

The [official catalogue](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html), dated 23 December 2026, lists 526 entries: 126 open, 186 proven, 214 false. For this archive's 27 entries, the catalogue has two closed counterexamples, 23 open with pending review, and two open without that flag. Pending review records receipt, not acceptance; the catalogue maintainer explicitly distinguishes her review from journal peer review. This snapshot does not change the archive's theorem statements or independent Lean receipts.

官方网站日期为 2026 年 12 月 23 日，共 526 条：126 条开放、186 条证明关闭、214 条反例关闭。本库 27 条中，2 条以反例关闭、23 条开放待审、2 条开放且无待审标记。待审表示收到稿件，不代表验收；官网审核亦非期刊同行评审。本次同步不改变原命题及独立 Lean 回执。

| WOWII | Official status / 官方状态 | Catalogue note / 官方记录（2026） |
| --- | --- | --- |
| [111](111/en.md) | Open, pending review / 开放待审 | Ji Qa, Dec 2; no linked candidate text |
| [157](157/en.md) | Open, pending review / 开放待审 | Koyar Afrasyab, Nov 25 |
| [182](182/en.md) | Open, pending review / 开放待审 | Mark Claf, Dec 4 |
| [186](186/en.md) | Closed, counterexample / 反例关闭 | Mark Claf's Dec 4 counterexample, catalogue Dec 12 |
| [235](235/en.md) | Open, pending review / 开放待审 | Jinyuan Ma, Dec 1 |
| [241](241/en.md) | Open, pending review / 开放待审 | Mark Claf, Dec 4 |
| [259](259/en.md) | Open, pending review / 开放待审 | Jinyuan Ma, Dec 1; no linked candidate text |
| [260](260/en.md) | Open, pending review / 开放待审 | Jinyuan Ma, Dec 1; no linked candidate text |
| [299](299/en.md) | Open, pending review / 开放待审 | Mark Claf, Dec 5; comment Dec 13 |
| [304](304/en.md) | Open, pending review / 开放待审 | Ji Qa, Dec 2; non-complete graph scope; no linked candidate text |
| [305](305/en.md) | Open, pending review / 开放待审 | Mark Claf, Dec 4; non-complete graph scope |
| [321](321/en.md) | Open, pending review / 开放待审 | Mark Claf, Dec 4 |
| [323](323/en.md) | Open, pending review / 开放待审 | Mark Claf, Dec 4 |
| [324](324/en.md) | Open, pending review / 开放待审 | Mark Claf, Dec 5; comment Dec 13 |
| [342](342/en.md) | Open, pending review / 开放待审 | Mark Claf, Dec 4 |
| [344](344/en.md) | Open, pending review / 开放待审 | Jes Antler, Dec 3 |
| [356](356/en.md) | Open, pending review / 开放待审 | Mark Claf, Dec 4 |
| [369](369/en.md) | Closed, counterexample / 反例关闭 | Jiaxiang Du's 29-vertex tree, catalogue Dec 12; Dec 23 note credits Mark Claf's independent minimum-order corroboration of Argon |
| [381](381/en.md) | Open, pending review / 开放待审 | Mark Claf, Dec 4 |
| [392b](392b/en.md) | Open / 开放 | No new submission note in catalogue |
| [401b](401b/en.md) | Open / 开放 | No new submission note in catalogue |
| [432b](432b/en.md) | Open, pending review / 开放待审 | Shlok Bendkule, Dec 3 |
| [434a](434a/en.md) | Open, pending review / 开放待审 | Mark Claf, Dec 4 |
| [434b](434b/en.md) | Open, pending review / 开放待审 | Mark Claf, Dec 4 |
| [434d](434d/en.md) | Open, pending review / 开放待审 | Mark Claf, Dec 5; comment Dec 13 |
| [434e](434e/en.md) | Open, pending review / 开放待审 | Mark Claf, Dec 5; comment Dec 13 |
| [446](446/en.md) | Open, pending review / 开放待审 | Mark Claf, Dec 4; prior Dubey proof and general-k contribution noted |

### Later registered external proofs / 后续登记的外部证明

The following records were opened in the [Palomar Registry](https://palomar-registry.org/) and report successful comparator and three-kernel checks for the recorded targets. Their pinned challenge statements were examined for the four newly overlapping conjectures. They establish additional complete registered proofs, not a finding that the present archive's proofs depended on them, nor a determination of priority. The registration date is distinct from a proof's first public appearance.

以下登记页已实际打开，记载了对所列题述的比较器及三个内核验证成功；新增重复的四道题亦核对了固定版本题述。它们是其他已登记完整证明，并不说明本库证明依赖这些成果，也不决定优先权；登记日期不等同于首次公开日期。

| WOWII | External record (registration date) / 外部登记日期及来源 |
| --- | --- |
| 111 | Luke Ivers, [15 Dec](https://palomar-registry.org/entry?id=PALOMAR-2026-12-15-000041&version=1); Raidh Shaaz Waleed, [25 Dec](https://palomar-registry.org/entry?id=PALOMAR-2026-12-25-000189&version=1) |
| 157 | Isabella Yin, Amelia Geng, Youming Liu, [20 Dec](https://palomar-registry.org/entry?id=PALOMAR-2026-12-20-000163&version=1); Raidh Shaaz Waleed, [25 Dec](https://palomar-registry.org/entry?id=PALOMAR-2026-12-25-000189&version=1). Earlier Afrasyab proof remains credited. |
| 356 | Ryan Bethencourt, [15 Dec](https://palomar-registry.org/entry?id=PALOMAR-2026-12-15-000039&version=1); Raidh Shaaz Waleed, [25 Dec](https://palomar-registry.org/entry?id=PALOMAR-2026-12-25-000189&version=1) |
| 434d | Ryan Bethencourt, [14 Dec](https://palomar-registry.org/entry?id=PALOMAR-2026-12-14-000066&version=1); Luke Ivers, [15 Dec](https://palomar-registry.org/entry?id=PALOMAR-2026-12-15-000041&version=1); Yahya Baher Al-Askary, [16 Dec](https://palomar-registry.org/entry?id=PALOMAR-2026-12-16-000038&version=1) |
| 434e | Ryan Bethencourt, [15 Dec](https://palomar-registry.org/entry?id=PALOMAR-2026-12-15-000024&version=1); Luke Ivers, [15 Dec](https://palomar-registry.org/entry?id=PALOMAR-2026-12-15-000041&version=1) |
| 446 | johnny-emp, [10 Dec](https://palomar-registry.org/entry?id=PALOMAR-2026-12-10-000059&version=1); earlier Dubey proof remains credited. |

Current archive summary: 9 without another complete proof located in the inspected sources (182, 259, 260, 299, 321, 323, 324, 434a, 434b); 4 with additional complete external proofs registered after v1.1.1 (111, 356, 434d, 434e); 9 with earlier complete proofs or known bounds; 1 without another complete matching counterexample; 2 with previously reported counterexamples; 2 scope analyses. The 4 December review above remains a dated historical record. Catalogue-only candidate claims without an accessible full proof do not justify changing the result-level classification. This targeted follow-up is not an exhaustive literature survey.

当前统计：9 道题在所核来源内仍未找到其他完整证明；4 道题在 v1.1.1 后有其他完整形式化登记；9 道已有证明或已知界；1 道未检得其他完整对应反例；2 道已有其他反例；2 道定义域分析。保留上文 12 月 4 日历史审查记录。仅有待审声明、而无可核查完整文本的，不改变成果分类。本次为定向复查，非穷尽所有文献。
