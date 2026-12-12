# WOWII 432b: independent domination, pendants, and parity

## Statement

Let $`G`$ be a finite simple connected graph of order $`n>3`$. Let $`L`$ be the set of degree-one vertices and $`S=N(L)`$ the set of support vertices, using the open neighborhood. Write $`i(G)`$ for the minimum size of a maximal independent set, equivalently a minimum independent dominating set. For each vertex $`v`$, let $`e(v)`$ and $`o(v)`$ count the vertices at even and odd distance from $`v`$, respectively. Distance zero is even. Set $`\chi_{\mathrm{bip}}(G)=1`$ when $`G`$ is bipartite and 0 otherwise. The [official entry 432b](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/conjectures.json) asks for

```math
i(G)\le n-|S|+\chi_{\mathrm{bip}}(G)\min_v\{e(v)-o(v)\}.
```

See the [official definitions](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/definitions.json), in particular entries 7, 10, 101 and 84. The catalogue listed the conjecture as Open with no submitted solution in its current comments. A focused search, including related work by [DeLaViña, Pepper and Waller on independent domination](https://www.uhd.edu/documents/academics/sciences/dpw-cn2011.pdf), did not locate an earlier exact result at the time of the initial write-up. A later search found another complete proof; see the [literature-check update](#literature-check-update).

## The pendant argument and a matching refinement

The leaves are independent and disjoint from $`S`$: two adjacent degree-one vertices would form an entire component of order two. Starting with $`L`$, add outside vertices having no neighbor in the current set until no more can be added. The resulting independent set $`I`$ dominates, since an undominated outside vertex could still be added. Every support has a neighbor in $`L\subseteq I`$ and therefore lies outside $`I`$. Thus $`i(G)\le |I|\le n-|S|`$. For a nonbipartite graph the correction term is zero, so this proves the conjecture in that case.

In fact, set $`H=G[V(G)\setminus S]`$ and denote its maximum matching size by $`\mu(H)`$. The independent set $`I`$ omits at least one endpoint of every edge of a maximum matching in $`H`$. These omitted vertices are distinct, giving the companion bound

```math
i(G)\le |I|\le n-|S|-\mu(H).
```

Every leaf has its sole neighbor in $`S`$ and is therefore isolated in $`H`$. Deleting $`L`$ from $`H`$ does not change the matching number. Put $`H_0=G[V(G)\setminus(S\cup L)]`$. The minimum size of an independent dominating set **required to contain** $`L`$ is exactly $`|L|+i(H_0)`$.

Indeed, such a set contains no supports, and the leaves have no neighbors in $`H_0`$. Its part in $`H_0`$ must therefore dominate $`H_0`$ independently. Conversely, adding $`L`$ to an independent dominating set of $`H_0`$ preserves independence and covers all supports, while the leaves themselves are selected. This includes $`H_0`$ empty, with $`i(H_0)=0`$.

## The bipartite correction

If $`G`$ is bipartite, write $`a\le b`$ for the sizes of its sides. Either side is an independent dominating set, since there are no isolated vertices. In particular, $`i(G)\le a`$.

For each support choose one of its leaf neighbors. The chosen edges form a matching: distinct supports cannot share a leaf, and supports and leaves are disjoint. Each edge uses one vertex of each side, so $`|S|\le a`$.

Every path alternates sides. For a root on the side of size $`a`$, the even-distance vertices, including the root, are precisely that side, giving $`e(v)-o(v)=a-b`$. For a root on the other side the value is $`b-a`$. Connectedness makes all distances finite, and both sides are nonempty. Since $`a\le b`$, the minimum is $`a-b`$. The original right-hand side is therefore

```math
(a+b)-|S|+(a-b)=2a-|S|\ge a\ge i(G).
```

In the bipartite case one can retain the better of $`a`$ and $`n-|S|-\mu(H)`$. The matching bound is not uniformly stronger than the bipartite bound: on a star with $`r\ge3`$ leaves, the original right-hand side is 1 and the matching right-hand side is $`r`$. The order hypothesis matters when extrapolating: on $`K_2`$, outside the official scope, both vertices lie in $`S`$, the parity imbalance is zero, and the proposed right-hand side is 0 although $`i(K_2)=1`$.

## Verification and contributions

The original statement and the matching inequality passed separate exact-type and axiom checks in the final [GitHub Actions verification record](VERIFICATION.md). A [supplementary checker](lean/tools/crosscheck432b.py) enumerates the 27,470 connected labeled graphs of orders four to six and checks both inequalities exactly; it is not part of either proof.

Mark Claf supplied the original proof sketch and matching refinement. OpenAI models assisted in optimizing the support argument, independent checking, Lean formalization and preparation of the bilingual notes.

## Literature-check update

[Argon Lab’s public write-up](https://extremal-combinatorics-lab-650ebf.gitlab.io/) also contains a complete proof covering the official domain: it counts supports and leaves in the nonbipartite case and uses the bipartition sizes and distance parity in the bipartite case. We therefore do not count the original statement as lacking another complete public proof. This note changes neither the matching refinement nor the Lean audit.
