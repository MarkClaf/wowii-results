# WOWII 342: isolated supports and the annihilation number

## Statement and attribution

Let $`T`$ be a finite simple tree on $`n>2`$ vertices. Write $`S`$ for the support vertices (vertices adjacent to a leaf), $`s_0`$ for the number of isolated vertices of $`T[S]`$, and $`A(F)`$ for the annihilation number of a graph $`F`$: the largest $`k`$ for which the $`k`$ smallest degrees sum to at most $`|E(F)|`$. The original conjecture asks for

```math
\gamma_t(T)\le A(\overline T)+\lceil s_0/2\rceil.
```

Here $`\gamma_t`$ is the minimum size of a set that contains a neighbor of every vertex, including its members. The bar on $`T`$ matters: the annihilation number is that of the **complement**. See the [official record, entry 342](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/conjectures.json) and the [official definitions](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/definitions.json).

DeLaViña, Larson, Pepper and Waller already proved the stronger bound $`\gamma_t(T)\le(n+s_0)/2`$ in Theorem 4 of [*On total domination and support vertices of a tree*](https://math1um.github.io/Research/r08.pdf), *AKCE International Journal of Graphs and Combinatorics* 7(1), 85–95 (2010). This note verifies an alternative depth-color proof of that bound and derives #342 from it. It does not claim a first proof. [Earlier Lean statement work](https://github.com/google-deepmind/formal-conjectures/issues/8787) is also recorded.

## A depth-color construction

Let $`L_1`$ be the leaves adjacent to nonisolated support vertices, and let $`U=V(T)\setminus(S\cup L_1)`$. Because $`n>2`$, no two leaves are adjacent, so $`S`$ and $`L_1`$ are disjoint. Each nonisolated support has its own leaf neighbor in $`L_1`$; distinct supports cannot share a leaf. Thus $`|L_1|\ge |S|-s_0`$.

Root $`T`$ at a leaf and give each vertex of $`U`$ the color $`\lfloor d/2\rfloor\bmod 2`$, where $`d`$ is its depth. Begin the total dominating set with all of $`S`$. Every leaf, including the root, is already dominated. Any vertex $`x`$ not yet dominated is therefore nonroot and nonleaf. It has a parent and at least one child. Neither is in $`S`$, by the choice of $`x`$. Neither is in $`L_1`$ either: if $`x`$ were adjacent to a leaf in $`L_1`$, it would be a nonisolated support and would already have a neighbor in $`S`$. Hence its parent and the chosen child are both in $`U`$. Their depths are $`d(x)-1`$ and $`d(x)+1`$. Increasing the depth by two increases its half rounded down by one, so the two neighbors have opposite colors.

Every vertex still needing a neighbor, including any isolated support in $`S`$, therefore has one neighbor of each color. Thus $`S`$ together with **either** color class is a total dominating set. The smaller class has at most $`\lfloor |U|/2\rfloor`$ vertices, and $`|U|=n-|S|-|L_1|\le n-2|S|+s_0`$. Consequently

```math
\gamma_t(T)\le |S|+\lfloor |U|/2\rfloor
\le \lfloor(n+s_0)/2\rfloor.
```

There is also an auxiliary-graph interpretation. For each vertex $`x`$ with no neighbor in $`S`$, choose any two distinct neighbors in $`U`$ and join them by an auxiliary edge. Two different vertices cannot select the same pair, since the pair and its two selectors would form a four-cycle in $`T`$.

Suppose the auxiliary graph contains a simple cycle $`v_1,\ldots,v_t,v_1`$. Let $`x_i`$ select the edge $`v_iv_{i+1}`$, with $`v_{t+1}=v_1`$. All $`v_i`$ lie in the same bipartition class of $`T`$: each consecutive pair has the common neighbor $`x_i`$. Thus all $`x_i`$ lie in the opposite class, and they are distinct because each selector chooses only one edge. Replacing each auxiliary edge by $`v_i x_i v_{i+1}`$ now gives a simple cycle of length $`2t`$ in $`T`$, a contradiction. The auxiliary graph is therefore a forest. In a proper two-coloring of this forest, each auxiliary edge has one endpoint of each color; either class therefore supplies a neighbor for every selecting vertex. The depth colors above give such a coloring for the parent–child choice.

## Deduction of #342

For every $`n`$-vertex graph $`F`$, $`A(F)\ge\lfloor n/2\rfloor`$: choose two disjoint sets of size $`\lfloor n/2\rfloor`$. Their combined degree sum is at most $`2|E(F)|`$, so at least one degree sum is at most $`|E(F)|`$; the same is true of the smallest degrees of that size. Apply this to $`F=\overline T`$. Replacing $`s_0/2`$ by its ceiling before rounding the sum down can only increase the bound. Since the ceiling is an integer,

```math
\lfloor(n+s_0)/2\rfloor\le \lfloor n/2\rfloor+\lceil s_0/2\rceil.
```

This gives the original bound.

## Verification and contributions

The [shared verification record](../342-344/VERIFICATION.md) gives the research GitHub Actions audit and reproduction commands. It checks the two original statements separately in one Lean package. Mark Claf supplied the auxiliary-graph proof sketch and identified the prior stronger bound. OpenAI models assisted with the explicit depth coloring, independent review, formalization and the bilingual notes.
