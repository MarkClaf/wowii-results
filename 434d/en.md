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

Repeatedly delete a vertex of minimum degree from the remaining induced subgraph of $`H`$. Its degree at deletion is at most $`k`$ by the definition of degeneracy. The remaining vertices are exactly those later in the deletion order, so every vertex has at most $`k`$ later neighbors in $`H`$.

Let $`t`$ be the earliest endpoint among all $`E_i`$, and renumber so that $`t\in E_1`$. Select $`t`$ from $`E_1`$ and $`x_i`$ from each other edge. These endpoints form an independent set in $`G`$ because there are no cross-edges. Extend it to a maximal independent set $`D`$. Every outside vertex has a neighbor in $`D`$, since otherwise it could be added. Let $`v`$ be the earliest vertex of $`D`$. We have $`v`$ no later than $`t`$, but $`v`$ might be a vertex added during the extension.

The unchosen endpoints are the packing vertices, except that $`b_1`$ is replaced by $`x_1`$ if $`t=b_1`$. Only this one endpoint can move, by one edge. Thus for $`i>1`$ we still have $`d_G(x_1,b_i)\ge d_G(b_1,b_i)-1\ge3`$, while pairs of unchanged endpoints remain at distance at least four. No vertex can be adjacent to two unchosen endpoints, as that would give a path of length two between them.

We now count later neighbors of $`v`$ in $`H`$ that are **outside** $`D`$.

- If $`v=t`$, both endpoints of every edge other than $`E_1`$ are later than $`v`$ and nonadjacent to it in $`G`$, by the absence of cross-edges.
- If $`v`$ precedes $`t`$, every endpoint is later. All chosen endpoints belong to $`D`$, so none is adjacent to $`v`$ in $`G`$. Among the unchosen endpoints at most one is adjacent to $`v`$. Thus at most one edge fails the same test.

In either case at least $`c-1`$ edges have both endpoints among the later neighbors of $`v`$ in $`H`$. On each such edge the chosen endpoint lies in $`D`$ and the other cannot, since the edge is present in $`G`$. The edges are disjoint, so this gives $`c-1`$ distinct additional neighbors. All $`|D|-1`$ members of $`D\setminus\{v\}`$ are already later neighbors of $`v`$ in $`H`$, by the choice of $`v`$ and the independence of $`D`$ in $`G`$. Hence

```math
k\ge (|D|-1)+(c-1)\ge i(G)+c-2.
```

Maximizing $`c`$ proves the result.

## Closed-neighborhood components

Every component of $`G[N_G[X]]`$ meets $`X`$, since each vertex of the closed neighborhood outside $`X`$ has a neighbor in $`X`$. Choose one representative in $`X`$ from each component. If two representatives had distance at most three, the internal vertices of a shortest path would be adjacent to at least one of its endpoints. This would place the entire path in $`N_G[X]`$, contradicting the separation of the components. The representatives thus form a distance-four packing.

The first bound is sharp on the path $`P_5`$, numbered in path order. Only its two endpoints are at distance four, so $`\rho_4=2`$. Vertices 2 and 4 form an independent dominating set and no vertex is universal, so $`i=2`$. The complement contains the triangle on $`1,3,5`$, giving $`k\ge2`$. Conversely, vertices 2, 3 and 4 have degree two in the complement. Deleting them in that order removes a vertex of current degree at most two each time, leaving only the edge $`15`$. This order gives $`k\le2`$, hence $`i+\rho_4=4=k+2`$.

## Prior work and verification

[Argon Lab](https://extremal-combinatorics-lab-650ebf.gitlab.io/) previously listed this conjecture as resolved. Its reported route restricts an independent dominating set to individual closed-neighborhood components; such a restriction need not dominate the component. The proof here instead counts endpoints in a degeneracy order. At the initial literature check we found no other complete proof and do not assert priority.

Mark Claf supplied the packing argument. AI assistance was used for review, Lean formalization, and the bilingual write-up. The [Lean source](lean/Wowii/Proofs/C434d.lean) and [verification record](VERIFICATION.md) cover the exact conjecture and both strengthened statements.

## Catalogue and literature update (27 December 2026 UTC)

[Ryan Bethencourt (14 December 2026)](https://palomar-registry.org/entry?id=PALOMAR-2026-12-14-000066&version=1), [Luke Ivers (15 December 2026)](https://palomar-registry.org/entry?id=PALOMAR-2026-12-15-000041&version=1), and [Yahya Baher Al-Askary (16 December 2026)](https://palomar-registry.org/entry?id=PALOMAR-2026-12-16-000038&version=1) registered complete Lean proofs of the original independent-domination bound. Ivers's registry description also identifies a stronger four-distance packing result. We record the overlap without assuming identical proofs or a priority relation.
