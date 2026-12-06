# Total domination and degree-two vertices: a proof of WOWII 299

**Independent proof.** This describes an independently developed argument, not a claim of priority. Mark Claf supplied the proof strategy. OpenAI's assistant helped check the mathematics, formalize it in Lean, and prepare this exposition.

## Abstract

For every finite simple connected graph of order greater than two, the total domination number is at most the annihilation number plus the number of degree-two vertices. For graphs without degree-two vertices we show that both numbers are separated by a single explicit integer depending only on the order and the number of leaves. Attaching a leaf at each degree-two vertex then yields the original inequality.

## Statement and related work

Let $`G`$ be a finite simple connected graph on $`n>2`$ vertices, let $`m=|E(G)|`$, and let $`n_j(G)`$ count the vertices of degree $`j`$. A total dominating set meets the open neighborhood of every vertex, including each vertex in the set. Write $`\gamma_t(G)`$ for the minimum size of such a set. The annihilation number $`a(G)`$ is the largest $`k`$ for which the sum of the $`k`$ lowest degrees is at most $`m`$. Equivalently, it is the largest cardinality of any vertex subset with degree sum at most $`m`$: the $`k`$ lowest degrees minimize the sum among $`k`$-element subsets.

[WOWII Conjecture 299][wow] asks whether $`\gamma_t(G)\le a(G)+n_2(G)`$. We prove it, and when $`n_2(G)=0`$ prove the sharper sandwich

```math
\gamma_t(G)\le \left\lfloor\frac n2+\frac{n_1(G)}3\right\rfloor\le a(G).
```

The related conjecture with additive term $`1`$ has been studied by Desormeaux, Haynes and Henning [1] and others. Jakovac [2] proved the bound with additive term $`1`$ for minimum degree two and discusses the earlier results for minimum degree at least three. These overlap part of the domain of 299 but do not by themselves establish the assertion for graphs with leaves. A [Formal Conjectures draft](https://github.com/google-deepmind/formal-conjectures/pull/8788) records the same partial coverage and formalizes the statement, with an unfinished proof. Our argument uses the classical transversal theorem of Chvátal–McDiarmid and Tuza; it does not settle the additive-$`1`$ conjecture.

## 1. Annihilation bound without degree-two vertices

Assume $`n_2(G)=0`$. Put $`l=n_1(G)`$, $`r=n-l`$, and let $`M`$ be the sum of the degrees of the nonleaves. There is a nonleaf since a connected graph with maximum degree one has at most two vertices. Hence $`M\ge 3r>0`$ and $`2m=M+l`$. The leaves have total degree $`l\le m`$ since their incident edges are distinct.

If $`l\ge 3r`$, then $`n/2+l/3\le l`$, so the leaves suffice. Otherwise put $`k=\lfloor(3r-l)/6\rfloor`$ and take the $`k`$ lowest-degree nonleaves together with all leaves. The sum of the selected nonleaf degrees is at most $`kM/r`$, since the mean of a lowest-degree prefix is no greater than the mean of all the nonleaf degrees (and for $`k=0`$ the sum is zero). Now

```math
\frac{kM}{r}\le\left(\frac12-\frac l{6r}\right)M\le\frac{M-l}{2}.
```

The selected degrees thus sum to at most $`m`$. Their number is $`l+k=\lfloor n/2+l/3\rfloor`$.

## 2. The transversal bound

For a hypergraph with $`p`$ vertices and nonempty edges, put $`w(e)=\max(1,4-|e|)`$. It has a transversal of size at most $`(p+\sum_e w(e))/4`$. To see this, pad each edge of size one or two with private new vertices until it has size three. Trim every larger edge to an arbitrary triple. The 3-uniform transversal theorem [3] gives a set of at most one quarter of the new number of vertices plus edges. Repeated triples can be collapsed, which only helps the bound. Every selected private vertex can be replaced by an original vertex of its edge, without increasing the size.

For completeness, the 3-uniform bound has a short induction [3]. In the following reductions a removed hyperedge must be hit by a selected vertex, and remaining hyperedges retain all their vertices. Remove unused vertices. If a vertex belongs to at least three edges, choose it and delete it with its incident edges; the sum of vertex and edge counts drops by at least four. If all incidence degrees are at most two and an edge contains both a degree-one and a degree-two vertex, select the degree-two vertex and delete both vertices and the two edges through the selected vertex; the sum again drops by four. An edge consisting entirely of degree-one vertices can be handled by selecting one and deleting the three vertices and the edge. Otherwise every vertex has incidence degree two. The dual multigraph has a vertex for each hyperedge and an edge for each original vertex, and is cubic without loops. Take a shortest cycle, allowing length two for parallel edges. For a cycle of even length $`j`$, delete its $`j`$ dual vertices and $`j`$ cycle edges, and select alternate cycle edges. This covers the removed hyperedges at cost $`j/2`$ in the primal hypergraph. For odd $`j`$, a shortest cycle has no chord or parallel edge, so the unused edge at the last cycle vertex goes to a vertex off the cycle. Delete the $`j`$ cycle edges and that extra edge in the dual, together with the $`j`$ cycle vertices and its outside endpoint. Alternate edges cover the first $`j-1`$ cycle vertices, and the extra edge covers the last vertex and its outside endpoint. The cost $`(j+1)/2`$ is again one quarter of the combined count removed. In primal terms the deleted vertices are exactly the indicated dual edges and all the hyperedges incident to a deleted vertex have been removed. Induction proves the bound.

## 3. Total domination bound without degree-two vertices

A star has total domination number two and satisfies the desired bound. Otherwise let $`L`$ be the leaves, $`S`$ their neighbors, $`R=V(G)\setminus(L\cup S)`$ and $`T=R\cap N_G(S)`$, where $`N_G(S)`$ is the union of open neighborhoods. Set $`l=|L|`$, $`s=|S|`$, $`q=|R|`$, $`t=|T|`$. The sets $`L,S`$ are disjoint, $`n=l+s+q`$, and $`s\le l`$. At most $`l-s`$ supports have more than one leaf neighbor.

**Construction A.** Select $`S`$. Every leaf and each member of $`T`$ already has a selected neighbor. For a vertex in $`R\setminus T`$, its entire neighborhood lies in $`R`$ and has size at least three. For each still-undominated support $`x`$, require the set to meet $`N_G(x)\cap R`$. A support with just one leaf neighbor contributes weight at most two, since its degree is at least three and it has no neighbor in $`S`$. A support with more leaf neighbors contributes weight at most three: its neighborhood in $`R`$ is nonempty, for otherwise all its neighbors would be leaves and connectedness would make $`G`$ a star. The total edge weight of the resulting hypergraph on $`R`$ is at most

```math
(q-t)+2s+(l-s)=q-t+s+l.
```

Adding a transversal gives a total dominating set of size at most $`s+q/2+(s+l-t)/4`$.

**Construction B.** Select $`S\cup T`$. Every support has a neighbor in $`S\cup T`$ (otherwise it and its leaves form a star component). Leaves and members of $`T`$ are also dominated. Each still-undominated vertex is in $`R\setminus T`$ and has its entire neighborhood there, of size at least three. Its neighborhood contributes one hyperedge to a hypergraph with at most $`q-t`$ vertices and $`q-t`$ edges. Its transversal increases the selected set by at most $`(q-t)/2`$, giving size at most $`s+q/2+t/2`$.

Taking the smaller bound and using

```math
\min\{t/2,(s+l-t)/4\}\le (s+l)/6
```

(the two affine expressions meet at $`t=(s+l)/3`$), we obtain

```math
\gamma_t(G)\le s+q/2+(s+l)/6
= n/2+(2s-l)/3\le n/2+l/3.
```

Since $`\gamma_t(G)`$ is integral, this and Section 1 prove the sandwich.

## 4. Transfer to arbitrary connected graphs

Let $`b=n_2(G)`$ and form $`G'`$ by attaching a distinct leaf to each original degree-two vertex. It has no degree-two vertices. From a total dominating set of $`G'`$, replace each selected new leaf by any original neighbor of its support. An original vertex dominated in $`G'`$ by a new leaf is exactly that leaf's support, and the replacement dominates it. All other original vertices keep their selected original neighbors. Hence $`\gamma_t(G)\le\gamma_t(G')`$.

In any single leaf attachment from $`H`$ to $`H'`$, an optimal annihilation subset can be chosen to contain the new vertex: its degree is one, smallest among all vertices since the graphs are connected. Removing this vertex subtracts one from the $`H'`$ degree sum, leaving a subset of original vertices of $`H'`$ degree sum at most $`|E(H')|-1=|E(H)|`$. Their degrees in $`H`$ are no higher, so the subset is feasible for $`a(H)`$. Thus $`a(H')\le a(H)+1`$. Repeat through all $`b`$ attachments to get $`a(G')\le a(G)+b`$. Consequently

```math
\gamma_t(G)\le\gamma_t(G')\le a(G')\le a(G)+n_2(G).
```

This proves Conjecture 299.

## Lean and reproducibility

The included Lean package proves the exact conjecture and the two inequalities in the strengthened statement over graphs on $`\mathrm{Fin}\,n`$. The transversal argument is also proved, not assumed as an additional axiom. See [verification and reproduction instructions](VERIFICATION.md), the [Lean source](lean/Wowii/Proofs/C299.lean), and the repository's [license scope](../LICENSES.md).

## References

1. W. J. Desormeaux, T. W. Haynes and M. A. Henning, [*Relating the annihilation number and the total domination number of a tree*](https://www.sciencedirect.com/science/article/pii/S0166218X12003551), Discrete Applied Mathematics 161 (2013).
2. M. Jakovac, [*Settling the total domination-annihilation conjecture for graphs with minimum degree two*](https://arxiv.org/abs/2609.10795), arXiv:2609.10795 (2026).
3. S. Thomassé and A. Yeo, [*Total domination of graphs and small transversals of hypergraphs*](https://perso.ens-lyon.fr/stephan.thomasse/liste/strondom.pdf), Combinatorica 27 (2007), Theorem 1 and its citations to Chvátal–McDiarmid and Tuza.

[wow]: https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html
