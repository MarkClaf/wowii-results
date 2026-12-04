# WOWII 432b: independent domination, pendants, and parity

## Statement

Let $`G`$ be a finite simple connected graph of order $`n>3`$. Let $`L`$ be the set of degree-one vertices and $`S=N(L)`$ the set of support vertices, using the open neighborhood. Write $`i(G)`$ for the minimum size of a maximal independent set, equivalently a minimum independent dominating set. For each vertex $`v`$, let $`e(v)`$ and $`o(v)`$ count the vertices at even and odd distance from $`v`$, respectively. Distance zero is even. Set $`\chi_{\mathrm{bip}}(G)=1`$ when $`G`$ is bipartite and 0 otherwise. The [official entry 432b](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/conjectures.json) asks for

```math
i(G)\le n-|S|+\chi_{\mathrm{bip}}(G)\min_v\{e(v)-o(v)\}.
```

See the [official definitions](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/definitions.json), in particular entries 7, 10, 101 and 84. The catalogue listed the conjecture as Open with no submitted solution in its current comments. A focused search, including related work by [DeLaViña, Pepper and Waller on independent domination](https://www.uhd.edu/documents/academics/sciences/dpw-cn2011.pdf), did not locate an earlier exact result at the time of the initial write-up. A later search found another complete proof; see the [literature-check update](#literature-check-update).

## The pendant argument and a matching refinement

The leaves are independent and disjoint from $`S`$: two adjacent degree-one vertices form a connected component of order two, excluded here. Extend $`L`$ to a maximal independent set $`I`$. Maximality implies domination, and $`I`$ avoids $`S`$ because every member of $`S`$ has a neighbor in $`L\subseteq I`$. Thus $`i(G)\le |I|\le n-|S|`$. This proves the original conjecture whenever $`G`$ is not bipartite.

In fact, set $`H=G[V(G)\setminus S]`$ and denote its maximum matching size by $`\mu(H)`$. The independent set $`I`$ omits at least one endpoint of every edge of a maximum matching in $`H`$. These omitted vertices are distinct, giving the companion bound

```math
i(G)\le |I|\le n-|S|-\mu(H).
```

Every vertex of $`L`$ is isolated in $`H`$, so deleting $`L`$ as well does not change the matching number. More precisely, if $`H_0=G[V(G)\setminus(S\cup L)]`$, the smallest independent dominating set constrained to contain $`L`$ has size $`|L|+i(H_0)`$: the part outside $`L`$ must independently dominate $`H_0`$, and conversely joining $`L`$ to any independent dominating set of $`H_0`$ covers the whole graph. For the empty residual graph take $`i(H_0)=0`$.

## The bipartite correction

If $`G`$ is bipartite, write $`a\le b`$ for the sizes of its sides. Either side is an independent dominating set, since there are no isolated vertices. In particular, $`i(G)\le a`$.

For each support choose one of its leaf neighbors. The chosen edges form a matching: distinct supports cannot share a leaf, and supports and leaves are disjoint. Each edge uses one vertex of each side, so $`|S|\le a`$. In a connected bipartite graph the even-distance vertices are precisely those on the root's side and the odd-distance vertices are those on the other side. Both sides are nonempty, so the minimum imbalance is $`a-b`$. The original right-hand side is therefore

```math
(a+b)-|S|+(a-b)=2a-|S|\ge a\ge i(G).
```

In the bipartite case one can retain the better of $`a`$ and $`n-|S|-\mu(H)`$. The matching bound is not uniformly stronger than the bipartite bound: on a star with $`r\ge3`$ leaves, the original right-hand side is 1 and the matching right-hand side is $`r`$. The order hypothesis matters when extrapolating: on $`K_2`$, outside the official scope, both vertices lie in $`S`$, the parity imbalance is zero, and the proposed right-hand side is 0 although $`i(K_2)=1`$.

## Verification and contributions

The original statement and the matching inequality passed separate exact-type and axiom checks in the final [GitHub Actions verification record](VERIFICATION.md). A [supplementary checker](lean/tools/crosscheck432b.py) enumerates the 27,470 connected labeled graphs of orders four to six and checks both inequalities exactly; it is not part of either proof.

Mark Claf supplied the original proof sketch and matching refinement. OpenAI models assisted in optimizing the support argument, independent checking, Lean formalization and preparation of the bilingual notes.

## Literature-check update

[Argon Lab’s public write-up](https://extremal-combinatorics-lab-650ebf.gitlab.io/) also contains a complete proof covering the official domain: it counts supports and leaves in the nonbipartite case and uses the bipartition sizes and distance parity in the bipartite case. We therefore do not count the original statement as lacking another complete public proof. This note changes neither the matching refinement nor the Lean audit.
