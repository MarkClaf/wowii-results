# WOWII 434a and 434b: a unified maximum-degree bound

**Theorem.** Every finite simple graph $`G`$ with at least one edge satisfies

```math
i(G)\le SW(\overline G)+\min\{1,\delta(G[M])\},
```

where $`M`$ is the set of vertices of maximum ambient degree. Neither connectedness, diameter, order nor parity is needed.

## Proof

Write $`H=\overline G`$ and $`r=SW(H)`$, the maximum minimum degree over nonempty subgraphs. Let $`i(G)`$ denote the least size of an independent dominating set. An independent set dominates precisely when no further vertex can be added to it, so these sets correspond to inclusion-maximal cliques of $`H`$. Every clique of order $`j`$ has minimum degree $`j-1\le r`$. Thus $`i(G)\le r+1`$, as required when $`\delta(G[M])\ge1`$.

Suppose $`\delta(G[M])=0`$ and, for a contradiction, $`i(G)>r`$. The smallest maximal clique in $`H`$ has size at least $`r+1`$, and no clique is larger. Hence every maximal clique has exactly $`r+1`$ vertices. Every vertex belongs to one, so $`\delta(H)\ge r`$. Conversely $`\delta(H)\le r`$ by the definition of $`SW`$ applied to $`H`$ itself. Thus $`\delta(H)=r`$, and $`d_H(u)=|V(G)|-1-d_G(u)`$ identifies $`M`$ with the degree-$`r`$ vertices of $`H`$.

Pick $`v`$ isolated in $`G[M]`$. It is adjacent in $`H`$ to every other member of $`M`$. A maximal clique through $`v`$ uses all $`r`$ neighbors of $`v`$, so $`N_H[v]`$ is a clique containing $`M`$. However, $`G`$ has an edge, so $`H`$ is noncomplete. The [434a deletion lemma](../434a/en.md#structural-lemma) applies to this $`r`$-degenerate graph and gives two nonadjacent degree-$`r`$ vertices, both in $`M`$. This contradicts the clique containment. Hence $`i(G)\le r`$.

## Consequences and scope

[Official 434b](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/conjectures.json) asks for $`i(G)\le\delta(G[M])+1+r`$ in connected graphs of order greater than three, and for $`i(G)\le\delta(G[M])+r`$ when their diameter exceeds two. Since $`\min\{1,\delta(G[M])\}\le\delta(G[M])`$, the theorem gives the second inequality without any diameter assumption. Adding one to that upper bound gives the first. For official 434a, $`i(G)\le r+1`$ suffices if $`r`$ is even or $`|M|\ge2`$. Otherwise $`M`$ is a singleton, its induced minimum degree is zero, and the theorem gives $`i(G)\le r`$. The edgeless case of 434a was treated in [the original note](../434a/en.md).

The condition $`\delta(G[M])=0`$ only requires one isolated maximum-degree vertex, not that all maxima are independent. For example the connected graph with edges $`01,03,04,15,16,23,24,25`$ has $`M=\{0,1,2\}`$, including edge $`01`$ and isolated vertex 2 in $`G[M]`$. The unified bound is attained with $`\delta(G[M])=1`$ on $`P_4`$ ($`i=2,r=1`$) and with $`\delta(G[M])=0`$ on the paw, a triangle with one leaf attached ($`i=r=1`$). The edge hypothesis is necessary for this unified formulation: a nonempty edgeless graph has $`i(G)=n`$, $`SW(\overline G)=n-1`$, and $`\delta(G[M])=0`$.

## Prior work, scope of audit and credit

[Argon Lab's earlier overview](https://extremal-combinatorics-lab-650ebf.gitlab.io/) proves the first clause by the $`r+1`$ bound and claims the second using an $`r`$-tree inference. The [434a note](../434a/en.md#prior-work-and-verification) explains why that inference fails. This joint proof uses the deletion lemma instead and makes no priority claim. Mark Claf supplied the unifying argument; AI assisted with checking, formalization and exposition. The [audit record](VERIFICATION.md) retains both official statements and the unified theorem, and rechecks the unchanged 434a source.
