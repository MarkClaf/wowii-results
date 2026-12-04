# A Lean-verified proof of WOWII Conjecture 235

## Abstract

We prove the lower bound on total domination in Conjecture 235 of *Written on the Wall II*. The proof combines the size of a connected subgraph containing three prescribed vertices with a distance-packing argument and a small bipartite parity case. The original statement is verified in Lean 4 without assuming a previously published graph-theoretic bound.

## 1. Statement and prior work

Let $`G`$ be a finite simple connected graph on at least two vertices. Write $`d`$ for graph distance, $`D`$ for the diameter, and $`B`$ for the set of vertices of eccentricity $`D`$. Set

```math
r=\max_{x\in V(G)} d(x,B),\qquad d(x,B)=\min_{b\in B}d(x,b).
```

The maximum agrees with the catalogue's maximum over vertices outside $`B`$, with value zero when there are no such vertices. A total dominating set $`S`$ gives every vertex a neighbor in $`S`$, including vertices of $`S`$ itself. Let $`\gamma_t(G)`$ be the minimum size of such a set, and let $`\chi_{\mathrm{bip}}(G)`$ be 1 for bipartite graphs and 0 otherwise. We prove

```math
\gamma_t(G)\ge \frac{2}{3}r+\chi_{\mathrm{bip}}(G).
```

The order restriction makes $`\gamma_t`$ defined; the one-vertex graph has no total dominating set.

Henning and Yeo [2] proved both the three-distance bound used below and a sharper equality criterion. They derived $`\gamma_t\ge (3r+2)/4`$, which gives Conjecture 235 without the bipartite term and, by rounding, with that term for bipartite $`r\ne 2`$. The small parity argument below supplies $`r=2`$. Argon Lab [3] also lists the exact inequality and uses a cluster-cover argument based on components of a total dominating set; its overview does not detail the final bipartite case. We claim no priority. Our Lean proof obtains the needed three-distance bound and closes the cases directly.

## 2. A connected subgraph through three vertices

Fix a total dominating set $`S`$ of size $`m`$. Let $`k`$ be the number of connected components of $`G[S]`$. Every vertex of $`S`$ has a neighbor in $`S`$, so $`2k\le m`$. Assign each vertex of $`S`$ to itself and every other vertex to a chosen neighbor in $`S`$. Label each vertex by the component of its assigned vertex. The graph on these labels, with an edge for each pair of distinct labels joined by an original edge, is connected: a walk in $`G`$ projects to a walk after consecutive repeated labels are removed.

Take a spanning tree of this graph. For each of its $`k-1`$ edges, keep the two endpoints of one original edge witnessing it. Together with $`S`$ these vertices induce a connected subgraph: each chosen endpoint is in $`S`$ or is joined to its assigned vertex, and paths within components of $`G[S]`$ connect successive witnesses. Add three prescribed vertices $`a,b,c`$; any one not already kept is adjacent to its assigned vertex in $`S`$. The resulting connected induced subgraph has at most

```math
m+2(k-1)+3\le 2m+1
```

vertices.

In any connected graph on $`N`$ vertices, take an $`a`$–$`b`$ shortest path $`P`$, and choose a vertex $`z`$ of $`P`$ closest to $`c`$. A shortest path from $`c`$ to $`z`$ meets $`P`$ only at $`z`$, since an earlier intersection would be closer to $`c`$. If their lengths are $`p,q`$, then $`p+q+1\le  N`$. The triangle inequalities through $`z`$ give $`d(a,b)+d(a,c)+d(b,c)\le 2(p+q)`$. Applying this in the subgraph just constructed, and noting that distances cannot increase when returning to $`G`$, yields

```math
d(a,b)+d(a,c)+d(b,c)\le 4m. \tag{1}
```

## 3. The inequality and its two exceptional cases

If $`r>0`$, choose $`x`$ with $`d(x,B)=r`$ and diameter endpoints $`a,b`$. Since $`x\notin B`$, we have $`r+1\le  D`$, while both $`d(x,a)`$ and $`d(x,b)`$ are at least $`r`$. Thus (1) gives $`3r+1\le 4m`$. When $`r=0`$, the desired inequality follows from $`m\ge 2`$. When $`G`$ is not bipartite, $`3r+1\le 4m`$ implies $`2r\le 3m`$.

In the bipartite case, failure of $`2r+3\le 3m`$ requires $`3m\le 2r+2`$. Combining this with $`3r+1\le 4m`$ gives $`r\le 5`$. For $`m=2`$, the only possibility is $`r=2`$. For $`m\ge 3`$, the failure condition gives $`r\ge 4`$; $`r=4`$ would require $`m\le 3`$ and $`m\ge 4`$ at once, leaving $`r=5,m=4`$.

- **$`r=2,m=2`$.** The two members of $`S`$ are adjacent. Every vertex has a neighbor in $`S`$, so $`D\le 3`$. As $`D\ge  r+1`$, it equals 3. The two distances from $`x`$ to $`a,b`$ are exactly 2, since $`x`$ is not peripheral. Bipartiteness puts $`a,b`$ in the same part, contradicting $`d(a,b)=3`$.
- **$`r=5,m=4`$.** The vertices $`x,a,b`$ are pairwise at distance at least 5. For each of these vertices $`v`$, take a neighbor $`u\in S`$, then a neighbor $`w\in S`$ of $`u`$. These are distinct and both within distance 2 of $`v`$. The three radius-two balls are disjoint, so $`S`$ has at least six vertices, contradicting $`m=4`$.

This proves the bound for every total dominating set, hence also for a minimum one.

## 4. Lean and contribution disclosure

The [Lean package](lean/) proves the exact statement after clearing denominators and quantifying over every total dominating set. The [verification record](VERIFICATION.md) gives reproducibility steps, dependency locks and audit results. Mark Claf supplied the literature-based proof outline and small bipartite parity case. OpenAI tools assisted with the direct connected-subgraph and distance-packing argument, formalization, checking, and drafting.

## References

1. University of Houston–Downtown, [*Written on the Wall II*, Conjecture 235](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html).
2. M. A. Henning and A. Yeo, *A new lower bound for the total domination number in graphs proving a Graffiti.pc Conjecture*, Discrete Applied Mathematics 173 (2014), 45–52. [DOI](https://doi.org/10.1016/j.dam.2014.03.013).
3. [Argon Lab, total-domination lower bounds, entries 232–271](https://extremal-combinatorics-lab-650ebf.gitlab.io/).
