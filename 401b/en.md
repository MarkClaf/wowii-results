# WOWII 401b: a verified star-of-triangles counterexample

## Abstract

A connected graph on 15 vertices gives $`10>8`$ in conjecture 401b. The same construction for arbitrarily many triangles has unbounded violation. The original refutation on 15 vertices has been verified in Lean 4. The graph and family were previously published by [Gemini 4 Argon’s Extremal Combinatorics Lab](https://extremal-combinatorics-lab-650ebf.gitlab.io/); we make no priority or minimum-order claim.

## Statement

The [UHD catalogue](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/conjectures.json) asserts that for connected graphs of order greater than two, the 2-domination number is at most the floor of three times the maximum transmission divided by the frequency of the largest incident-triangle count. Under [glossary](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/definitions.json) entries 51, 79 and 90, 2-domination requires each vertex outside the selected set to have two distinct selected neighbors; transmission is the sum of graph distances from one vertex; and the denominator counts the vertices attaining the maximum number of incident triangles.

## Construction and proof

Take a central triangle and $`m\ge1`$ outer triangles, all disjoint. In each triangle designate one connector. Join each outer connector to the central connector, adding no other edges. The graph is connected and all new edges are bridges. Thus every vertex lies in exactly one triangle, so the denominator is $`3(m+1)`$.

Every triangle requires at least two selected vertices. If a nonconnector is omitted, its only two neighbors are in the same triangle and both must be selected. If neither nonconnector is omitted, we already have two. Conversely, choosing any two vertices in each triangle gives the remaining vertex its two required neighbors. Thus $`\gamma_2=2(m+1)`$. A minimum set must use exactly two vertices per triangle, so it is specified by independently choosing the omitted vertex in each triangle. There are $`3^{m+1}`$ such sets.

Each vertex contributes 2 to its transmission within its own triangle. To reach another triangle a shortest path must enter through its connector. If that connector is at distance $`j`$, the distances to the three vertices are $`j,j+1,j+1`$ and sum to $`3j+2`$. From an outer triangle there are $`m-1`$ other outer triangles; the route to each passes through the central connector. This gives the following sums.

| Vertex type | Contributions from the triangles | Transmission |
| --- | ---: | ---: |
| Central connector | $`2+5m`$ | $`5m+2`$ |
| Central nonconnector | $`2+8m`$ | $`8m+2`$ |
| Outer connector | $`2+5+8(m-1)`$ | $`8m-1`$ |
| Outer nonconnector | $`2+8+11(m-1)`$ | $`11m-1`$ |

The last value is maximal for $`m\ge1`$: its difference from $`8m+2`$ is $`3(m-1)`$, and the other two values are at most $`8m+2`$. Thus the conjectured upper bound equals

```math
\left\lfloor\frac{3(11m-1)}{3(m+1)}\right\rfloor
=\left\lfloor11-\frac{12}{m+1}\right\rfloor.
```

For $`m=4`$ the graph has 15 vertices and maximum transmission 43. The bound is $`\lfloor43/5\rfloor=8`$, while $`\gamma_2=10`$. For $`m\ge5`$ the bound is at most 10, since the expression inside the floor is strictly less than 11, whereas $`\gamma_2=2(m+1)\ge12`$. The difference is unbounded as $`m`$ increases.

## Prior work and verification

The lab previously published this family as (H_t) with $`t=m+1`$ and the same 15-vertex witness. Other prior refutations use [ordinary stars (Siddhant Dubey)](https://gist.github.com/siddhantdubey/22f22a7a23db5174ee59e32eaa8724aa) and the [cube complement and clique coronas (AI Village)](https://gitlab.com/ai-village-agents/village/graffiti-verification/-/blob/main/verify/verify_conj401b.py). The Lean [proof](lean/Wowii/Proofs/C401b.lean) verifies the exact refutation via the 15-vertex graph, including its three invariant values. The arbitrary-size calculation and count of minimum sets above are mathematical proofs, not Lean claims. See the [verified replay record](VERIFICATION.md). AI assisted in checking, formalizing, and writing up the proof.
