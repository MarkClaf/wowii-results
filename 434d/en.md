# A distance-four packing bound for independent domination (WOWII 434d)

## Abstract and statement

Let $`G`$ be a finite simple connected graph on at least two vertices. The independent domination number $`i(G)`$ is the minimum size of an independent dominating set. Let $`H=\overline G`$, let $`k=SW(H)`$ be its degeneracy (the maximum minimum degree over nonempty subgraphs), and let $`\rho_4(G)`$ be the maximum size of a vertex set whose distinct members have distance at least four. We prove

```math
i(G)+\rho_4(G)\le k+2.
```

Consequently, for every nonempty vertex set $`X`$, with closed neighborhood $`N_G[X]`$ and component count $`c(G[N_G[X]])`$, we obtain

```math
i(G)+c(G[N_G[X]])\le k+2.
```

Taking $`X=B`$, the set of maximum-eccentricity vertices, on graphs with more than three vertices yields [Conjecture 434d](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/conjectures.json) with the [official definitions](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/definitions.json).

## Packing bound

Take a nonempty distance-four packing $`P=\{b_1,\dots,b_c\}`$. Choose one neighbor $`x_i`$ of each $`b_i`$, and write $`E_i=\{b_i,x_i\}`$. No two of these edges share a vertex or have a cross-edge: either would give a walk of length at most three between their packing vertices.

Repeatedly delete a minimum-degree vertex of the remaining induced subgraph of $`H`$. In the resulting order, every vertex has at most $`k`$ later neighbors in $`H`$. Let $`t`$ be the earliest endpoint among all $`E_i`$, and renumber so that $`t\in E_1`$. Choose $`t`$ from $`E_1`$ and $`x_i`$ from each other edge. The chosen endpoints form an independent set in $`G`$; extend it to a maximal independent set $`D`$, which is dominating by maximality. Write $`v`$ for the earliest vertex of $`D`$, so $`v`$ is no later than $`t`$.

The unchosen endpoints are the packing vertices except that $`b_1`$ is replaced by $`x_1`$ if $`t=b_1`$. At most one endpoint has thus moved, by just one edge, so the unchosen endpoints remain pairwise at distance at least three. In particular, no vertex is adjacent to two of them.

If $`v=t`$, both endpoints of each edge other than $`E_1`$ are later than $`v`$ and nonadjacent to it in $`G`$. If $`v`$ precedes $`t`$, all endpoints are later than $`v`$, no chosen endpoint is adjacent to it because the chosen endpoints are in $`D`$, and at most one unchosen endpoint is adjacent to it. In both cases there are at least $`c-1`$ edges whose endpoints are both later neighbors of $`v`$ in $`H`$. Each such edge supplies an endpoint outside $`D`$ because its endpoints are adjacent in $`G`$. These extra neighbors are distinct because the edges are disjoint. Every vertex of $`D\setminus\{v\}`$ is also a later neighbor in $`H`$, giving

```math
k\ge (|D|-1)+(c-1)\ge i(G)+c-2.
```

Maximizing $`c`$ proves the result.

## Closed-neighborhood components

Every component of $`G[N_G[X]]`$ meets $`X`$, since each vertex of the closed neighborhood outside $`X`$ has a neighbor in $`X`$. Choose one representative in $`X`$ from each component. If two representatives had distance at most three, the internal vertices of a shortest path would be adjacent to at least one of its endpoints. This would place the entire path in $`N_G[X]`$, contradicting the separation of the components. The representatives thus form a distance-four packing.

The first bound is sharp on the path $`P_5`$. Its two endpoints form a maximum packing of size two; its independent domination number is two (vertices 2 and 4 suffice, and it has no universal vertex). The complement has degeneracy two: it contains a triangle, and after deleting the degree-two vertices 2, 3 and 4 only the edge between 1 and 5 remains.

## Prior work and verification

[Argon Lab](https://extremal-combinatorics-lab-650ebf.gitlab.io/) previously listed this conjecture as resolved. Its reported route restricts an independent dominating set to individual closed-neighborhood components; such a restriction need not dominate the component. The proof here instead counts endpoints in a degeneracy order. We found no other complete proof in the sources checked and do not assert priority.

Mark Claf supplied the packing argument. AI assistance was used for review, Lean formalization, and the bilingual write-up. The [Lean source](lean/Wowii/Proofs/C434d.lean) and [verification record](VERIFICATION.md) cover the exact conjecture and both strengthened statements.
