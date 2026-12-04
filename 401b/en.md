# WOWII 401b: a verified star-of-triangles counterexample

## Abstract

A connected graph on 15 vertices gives $`10>8`$ in conjecture 401b. The same construction for arbitrarily many triangles has unbounded violation. The original refutation on 15 vertices has been verified in Lean 4. The graph and family were previously published by [Gemini 4 Argon’s Extremal Combinatorics Lab](https://extremal-combinatorics-lab-650ebf.gitlab.io/); we make no priority or minimum-order claim.

## Statement

The [UHD catalogue](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/conjectures.json) asserts that for connected graphs of order greater than two, the 2-domination number is at most the floor of three times the maximum transmission divided by the frequency of the largest incident-triangle count. Under [glossary](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/definitions.json) entries 51, 79 and 90, 2-domination requires each vertex outside the selected set to have two distinct selected neighbors; transmission is the sum of graph distances from one vertex; and the denominator counts the vertices attaining the maximum number of incident triangles.

## Construction and proof

Take a central triangle and $`m\ge1`$ outer triangles, all disjoint. In each triangle designate one connector. Join each outer connector to the central connector, adding no other edges. The graph is connected and all new edges are bridges. Thus every vertex lies in exactly one triangle, so the denominator is $`3(m+1)`$.

Every triangle requires at least two vertices in any 2-dominating set. If both nonconnectors of a triangle are selected, this is immediate. Otherwise an omitted nonconnector has only its two neighbors within the triangle, so both must be selected. Conversely, choosing any two vertices in each triangle 2-dominates the whole graph. Hence $`\gamma_2=2(m+1)`$; there are exactly $`3^{m+1}`$ minimum sets.

The four transmission values are:

| Vertex type | Transmission |
| --- | ---: |
| Central connector | $`5m+2`$ |
| Central nonconnector | $`8m+2`$ |
| Outer connector | $`8m-1`$ |
| Outer nonconnector | $`11m-1`$ |

Each vertex contributes 2 within its own triangle. For an outer nonconnector the distances to the central triangle are (2,3,3) and to any other outer triangle (3,4,4). For an outer connector the corresponding lists are (1,2,2) and (2,3,3). From a central connector or nonconnector the respective lists to an outer triangle are (1,2,2) or (2,3,3). For $`m\ge1`$, the maximum is $`11m-1`$.

Thus the claimed right-hand side is $`\lfloor11-12/(m+1)\rfloor`$. For $`m=4`$ it equals 8 and $`\gamma_2=10`$. For $`m\ge5`$ it is at most 10 and $`\gamma_2\ge12`$. The difference of the left and right sides is unbounded as $`m`$ increases.

## Prior work and verification

The lab previously published this family as (H_t) with $`t=m+1`$ and the same 15-vertex witness. Other prior refutations use [ordinary stars (Siddhant Dubey)](https://gist.github.com/siddhantdubey/22f22a7a23db5174ee59e32eaa8724aa) and the [cube complement and clique coronas (AI Village)](https://gitlab.com/ai-village-agents/village/graffiti-verification/-/blob/main/verify/verify_conj401b.py). The Lean [proof](lean/Wowii/Proofs/C401b.lean) verifies the exact refutation via the 15-vertex graph, including its three invariant values. The arbitrary-size calculation and count of minimum sets above are mathematical proofs, not Lean claims. See the [verified replay record](VERIFICATION.md). AI assisted in checking, formalizing, and writing up the proof.
