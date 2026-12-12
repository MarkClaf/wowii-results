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

The target cardinality can be written as $`n/2+l/3=l+(3r-l)/6`$. If $`l\ge3r`$, the leaves alone suffice. Otherwise let $`k=\lfloor(3r-l)/6\rfloor`$, so $`0\le k\le r/2`$. Select the leaves and the $`k`$ lowest-degree nonleaves. The latter have degree sum at most $`kM/r`$: for $`k>0`$ their mean cannot exceed the mean of all nonleaves, and for $`k=0`$ the sum is zero. Since $`M\ge3r`$ implies $`lM/(6r)\ge l/2`$,

```math
\frac{kM}{r}\le\left(\frac12-\frac l{6r}\right)M\le\frac{M-l}{2}.
```

Adding the leaf degrees gives a total of at most $`l+(M-l)/2=(M+l)/2=m`$. The number selected is $`l+k=\lfloor n/2+l/3\rfloor`$.

## 2. The transversal bound

A transversal is a set of vertices meeting every hyperedge. For a hypergraph with $`p`$ vertices and nonempty edges, put $`w(e)=\max(1,4-|e|)`$. We use the bound $`(p+\sum_e w(e))/4`$ on the minimum size of a transversal.

To reduce to triples, pad each edge of size one or two with private new vertices, and trim each edge of size greater than three to any three of its vertices. Each original edge contributes one triple and $`\max(0,3-|e|)`$ new vertices, a combined contribution of $`w(e)`$. Thus the new vertex count plus the triple count is at most $`p+\sum_e w(e)`$, even if repeated triples are merged. The 3-uniform transversal theorem [3] gives a transversal of size at most one quarter of this sum. Hitting a trimmed triple hits the original edge. A selected private vertex can be replaced by any original vertex of its own edge, since it occurs in no other edge.

**Proof for triples.** We include the induction from [3]. Induct on the sum of the numbers of vertices and hyperedges. With no edges the empty set suffices. At each step we select vertices hitting all the hyperedges we remove, and delete only vertices that occur in no surviving hyperedge. Thus the remaining hypergraph is still 3-uniform. If the sum drops by at least four per selected vertex, adjoining the selections to an inductively obtained transversal proves the bound.

Discard isolated vertices. Here degree counts incident hyperedges.

- If a vertex has degree at least three, select and delete it together with all its incident edges. The sum drops by at least four.
- Otherwise, if an edge contains a degree-one and a degree-two vertex, select the latter. Delete these two vertices and the two edges containing the selected vertex. This removes the only edge of the degree-one vertex as well.
- If an edge consists entirely of degree-one vertices, select any one and delete the three vertices and their common edge.

In the last two cases the sum drops by four. If no case applies, every vertex has degree two. Form the dual multigraph: each hyperedge becomes a dual vertex, and each original vertex becomes a dual edge joining the two hyperedges containing it. This is a loopless cubic multigraph. Selecting an original vertex hits the two hyperedges at the ends of its dual edge.

Take a shortest cycle of length $`j`$, allowing a parallel pair to form a cycle of length two. In the following reductions a listed dual edge specifies a vertex to delete in the original hypergraph, and a listed dual vertex specifies a hyperedge to delete. Other original vertices are retained, even if one of their incident hyperedges is deleted.

- For even $`j`$, delete the $`j`$ cycle edges and $`j`$ cycle vertices in this sense. Select alternate cycle edges, which cover every cycle vertex. The cost is $`j/2`$ and the count drops by $`2j`$.
- For odd $`j`$, the cycle has neither a chord nor a parallel pair, since either would give a shorter cycle. The third edge at the last cycle vertex therefore has an endpoint off the cycle. In addition to the cycle edges and vertices, delete that edge and its outside endpoint. Pair the first $`j-1`$ cycle vertices by alternate edges, then select the extra edge to cover both remaining vertices. The cost is $`(j+1)/2`$ and the count drops by $`2(j+1)`$.

In both cases every deleted dual edge has both endpoints among the deleted dual vertices. No surviving hyperedge loses a vertex, so induction applies.

## 3. Total domination bound without degree-two vertices

Continue to assume $`n_2(G)=0`$. For a star the center and any leaf form a minimum total dominating set, and $`n\ge4`$ under this assumption, so $`2\le n/2`$. Otherwise let $`L`$ be the leaves, $`S`$ their neighbors, $`R=V(G)\setminus(L\cup S)`$ and $`T=R\cap N_G(S)`$, where $`N_G(S)`$ is the union of open neighborhoods. Put $`l=|L|`$, $`s=|S|`$, $`q=|R|`$ and $`t=|T|`$. Since adjacent leaves would form a component of order two, $`L`$ and $`S`$ are disjoint and $`n=l+s+q`$. Assign one leaf to each support. Distinct supports cannot share a leaf, so $`s\le l`$, and at most $`l-s`$ supports have an additional leaf.

**Construction A.** Select $`S`$. Every leaf and every member of $`T`$ already has a selected neighbor. To dominate all remaining vertices, form a hypergraph on $`R`$ as follows.

- For each $`v\in R\setminus T`$ use the edge $`N_G(v)`$. It lies in $`R`$: a leaf neighbor would put $`v`$ in $`S`$, and a support neighbor would put it in $`T`$. It has size at least three and weight one.
- For each support $`x`$ with no neighbor in $`S`$, use $`N_G(x)\cap R`$. If $`x`$ has just one leaf neighbor, at least two neighbors lie in $`R`$, so the weight is at most two. If it has several leaf neighbors, it still has a neighbor in $`R`$, since otherwise $`x`$ and its leaves form a star component. The weight is then at most three.

Thus the first group contributes at most $`q-t`$, and the second at most two per support plus one for each support with multiple leaves. The total weight is at most

```math
(q-t)+2s+(l-s)=q-t+s+l.
```

A transversal meets the neighborhood of every vertex not already dominated by $`S`$, including any such vertex that belongs to the transversal itself. Adjoining it to $`S`$ therefore gives a total dominating set of size at most

```math
s+\frac{q+(q-t+s+l)}4=s+\frac q2+\frac{s+l-t}4.
```

**Construction B.** Select $`S\cup T`$. Every support has a neighbor in $`S\cup T`$ (otherwise it and its leaves form a star component). Leaves and members of $`T`$ are also dominated. Each still-undominated vertex is in $`R\setminus T`$ and has its entire neighborhood there, of size at least three. Its neighborhood contributes one hyperedge to a hypergraph with at most $`q-t`$ vertices and $`q-t`$ edges. Its transversal increases the selected set by at most $`(q-t)/2`$, giving size at most $`s+q/2+t/2`$.

The two constructions have the common term $`s+q/2`$. For the additional terms we have

```math
\min\{t/2,(s+l-t)/4\}\le (s+l)/6.
```

Indeed, when $`t\le(s+l)/3`$ the first expression is at most $`(s+l)/6`$, and when $`t\ge(s+l)/3`$ the second is. Using $`n=l+s+q`$ and $`s\le l`$ now gives

```math
\gamma_t(G)\le s+q/2+(s+l)/6
= n/2+(2s-l)/3\le n/2+l/3.
```

Since $`\gamma_t(G)`$ is integral, this and Section 1 prove the sandwich.

## 4. Transfer to arbitrary connected graphs

Let $`b=n_2(G)`$. Attach a distinct new leaf to each original degree-two vertex. These vertices now have degree three, the new leaves have degree one, and no other degree changes. Thus the resulting graph $`G'`$ has no degree-two vertices.

Given a total dominating set of $`G'`$, keep all its original vertices. Replace each selected new leaf by any original neighbor of its support. This cannot increase the size, even if replacements coincide. The only original vertex a new leaf could dominate is its support, which still has a selected neighbor after the replacement. Every other original vertex retains a selected original neighbor. This applies to the replacement vertices themselves as well, so $`\gamma_t(G)\le\gamma_t(G')`$.

In any single leaf attachment from $`H`$ to $`H'`$, an optimal annihilation subset can be chosen to contain the new vertex: if it is absent, exchange any selected vertex for it. Its degree is one, the minimum in a connected graph of this order, so the sum cannot increase. Removing this vertex subtracts one from the $`H'`$ degree sum, leaving a subset of original vertices of $`H'`$ degree sum at most $`|E(H')|-1=|E(H)|`$. Their degrees in $`H`$ are no higher, so the subset is feasible for $`a(H)`$. Thus $`a(H')\le a(H)+1`$. Repeat through all $`b`$ attachments to get $`a(G')\le a(G)+b`$. Consequently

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
