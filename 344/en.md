# WOWII 344: leaf attachments and support components

## Statement and attribution

Let $`T`$ be a finite simple tree on $`n>2`$ vertices, $`L`$ its leaves, and $`S=N(L)`$ its support vertices. Let $`c`$ be the number of components of $`T[S\cup L]`$, and let $`s_0`$ be the number of isolates of $`T[S]`$. Write $`\gamma_t`$ for the minimum size of a total dominating set and $`A(F)`$ for the largest $`k`$ for which the $`k`$ smallest degrees of $`F`$ sum to at most $`|E(F)|`$. The [official conjecture, entry 344](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/conjectures.json), asks for

```math
\gamma_t(T)\le A(\overline T)+c-1.
```

This is a consequence of the stronger bound already proved by DeLaViña, Larson, Pepper and Waller, [*On total domination and support vertices of a tree*](https://math1um.github.io/Research/r08.pdf), Theorem 4, *AKCE International Journal of Graphs and Combinatorics* 7(1), 85–95 (2010). We give an alternate construction and verify this particular consequence. Neither the result nor its Lean statement is presented as new; see [earlier statement work](https://github.com/google-deepmind/formal-conjectures/issues/8787).

## An auxiliary bound

Let $`L_1`$ be the leaves whose support vertex is not isolated in $`T[S]`$, and let $`U=V(T)\setminus(S\cup L_1)`$. The sets removed are disjoint because adjacent leaves in a connected tree would force order two. Each nonisolated support contributes a distinct leaf to $`L_1`$, so $`|L_1|\ge |S|-s_0`$.

Root the tree at a leaf and color $`U`$ by $`\lfloor d/2\rfloor\bmod2`$, with $`d`$ the depth. Every leaf is dominated by $`S`$. A vertex not yet dominated by $`S`$ has a parent and a child because neither the leaf root nor any other leaf is undominated. Its parent and child are outside $`S`$; neither belongs to $`L_1`$, because the neighbor of a leaf in $`L_1`$ is already dominated by another support. Their depths differ by two, so the two values of $`\lfloor d/2\rfloor`$ differ by one. Each vertex lacking a neighbor in $`S`$, even if it belongs to $`S`$, therefore has a neighbor in each color class. Adding the smaller class to $`S`$ gives a total dominating set. Since $`|U|=n-|S|-|L_1|\le n-2|S|+s_0`$, we obtain

```math
\gamma_t(T)\le |S|+\lfloor |U|/2\rfloor\le \lfloor(n+s_0)/2\rfloor.
```

For any graph $`F`$ on $`n`$ vertices, take two disjoint sets of $`\lfloor n/2\rfloor`$ vertices. At least one has degree sum at most half the total degree sum, which is $`|E(F)|`$. The sum of the $`\lfloor n/2\rfloor`$ smallest degrees is no larger, so $`A(F)\ge\lfloor n/2\rfloor`$. Apply this with $`F=\overline T`$ and use $`\lfloor(n+s_0)/2\rfloor\le\lfloor n/2\rfloor+\lceil s_0/2\rceil`$ to obtain

```math
\gamma_t(T)\le A(\overline T)+\lceil s_0/2\rceil.
```

## The component term and the star exception

For $`n>2`$, each leaf lies outside $`S`$ and has exactly one neighbor, which lies in $`S`$. Attaching the leaves cannot join two components of $`T[S]`$, and adds no new component. Consequently $`c`$ is also the component count of $`T[S]`$ and $`s_0\le c`$.

If $`c\ge2`$, then $`\lceil s_0/2\rceil\le\lceil c/2\rceil\le c-1`$, as required. If $`c=1`$ and there is no isolate in $`T[S]`$, then $`s_0=0`$ and the auxiliary inequality already proves the result.

Suppose finally that $`c=1`$ and $`T[S]`$ has an isolate. A connected graph with an isolate is a singleton, so $`T`$ has just one support vertex. If its diameter were at least three, the two ends of a diametral path would be leaves with distinct supports. Hence its diameter is two, and the middle vertex of a diametral path is adjacent to every other vertex: any more distant vertex would be at distance at least three from one of the two ends.

Thus $`T`$ is a star. Its center and one leaf totally dominate it, and a singleton cannot dominate its own member. The complement is $`K_1\cup K_{n-1}`$, with one vertex of degree zero and all others of degree $`n-2`$. The sum of its two smallest degrees satisfies

```math
0+(n-2)\le\frac{(n-1)(n-2)}2=\binom{n-1}{2}=|E(\overline T)|.
```

Equality holds at $`n=3`$. Hence $`A(\overline T)\ge2=\gamma_t(T)`$ even though $`c-1=0`$.

## Verification and contributions

The [shared verification record](../342-344/VERIFICATION.md) gives the research GitHub Actions audit for the two distinct original statements and the reproducible Lean package. The formal proof uses a closed region around each isolated support to show the needed component inequality and singleton case. Mark Claf supplied the original sketch and identified the earlier theorem; OpenAI models assisted with the independent review, alternate construction, formalization and bilingual explanation.
