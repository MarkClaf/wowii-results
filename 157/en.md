# Radial edges and spanning-tree leaves: a proof of Written on the Wall II 157

## Abstract

Edges in the outer distance sphere of a center force extra leaves in a suitable spanning tree. We prove Conjecture 157 by two spanning-tree constructions, give a stronger binomial bound, and show that its inverse is sharp at every positive radial edge count, even when the number of original pendant vertices is prescribed. The original conjecture and the binomial lemma are formalized in Lean 4.

## Statement and background

Let $`G`$ be a finite simple connected graph. Let $`L_s(G)`$ be the greatest number of degree-one vertices among all spanning trees of $`G`$, and let $`f_1(G)`$ count the degree-one vertices of $`G`$ itself. If $`r`$ is a center, its eccentricity is the radius $`\rho`$ of $`G`$. Put $`R(r)=\{v:d_G(r,v)=\rho\}`$ and let $`m=\max_{r\ {\rm a\ center}}|E(G[R(r)])|`$. Conjecture 157 [1] states that

```math
L_s(G)\ \ge\ f_1(G)+\sqrt{2m}.
```

Maximum-leaf spanning trees are a classical subject; see Kleitman and West [2] for a different type of lower bound. The [live UHD commentary](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/comments.json) records that Koyar Afrasyab submitted [a complete proof](https://github.com/KAVentures/Graffiti.pc.c179/blob/main/conjectures/c157/paper/paper.tex) on 25 November 2026; the 27 November note says it was awaiting review. The manuscript already gives the same BFS argument, the binomial bound, and its inverse integer bound, with sharp examples at triangular edge counts. Our later work independently formalizes the original result in Lean and gives a construction attaining the integer bound at every positive edge count, as described below. The first version of this note missed the earlier manuscript. We make no priority or official-acceptance claim. See [the correction](PRIOR-WORK.md).

## Proof 1: a BFS spanning tree

Take a center $`r`$ attaining $`m`$. The singleton case is immediate: there are no radial edges or degree-one vertices. Otherwise, choose for each vertex $`v\ne r`$ one neighbor at distance $`d_G(r,v)-1`$ from $`r`$. The chosen edges form a spanning tree: they connect every vertex to the root by strictly decreasing distance, and give exactly one distinct edge per nonroot vertex. This is a BFS spanning tree, whether or not it is obtained by running a queue algorithm.

Every vertex in $`R(r)`$ is a leaf, because it has its own parent but cannot be the parent of anyone farther from the root. Every ambient degree-one vertex is also a leaf in any spanning tree: its sole incident edge must be retained.

Let $`S`$ consist of the endpoints of the edges in $`G[R(r)]`$, and put $`k=|S|`$. Every vertex in $`S`$ has a neighbor in its own layer and a neighbor one layer inward; these are distinct. Thus $`S`$ is disjoint from the ambient degree-one vertices. It follows that $`L_s(G)\ge f_1(G)+k`$. All $`m`$ induced edges are pairs of distinct members of $`S`$, so $`m\le\binom{k}{2}`$.

## Proof 2: remove the outer layer and reattach it

For a graph with at least two vertices, remove $`R(r)`$ temporarily. Each remaining vertex still has a shortest path to $`r`$ entirely among the remaining vertices. The remaining induced graph is therefore connected and contains $`r`$. Take any spanning tree of this smaller graph, and for every vertex in $`R(r)`$ add just one edge to an inward neighbor. Each added vertex has degree one in the resulting spanning tree; no condition is imposed on the shape or distances of the inner spanning tree. The same disjoint leaf counts as in Proof 1 give $`L_s(G)\ge f_1(G)+k`$ and $`m\le\binom{k}{2}`$. For a singleton, the bound is again immediate.

## Stronger bound and sharpness

In both constructions,

```math
m\le \binom{L_s(G)-f_1(G)}{2}.
```

In particular $`2m\le k(k-1)\le k^2`$, which proves the original square-root bound. For $`m>0`$, inverting the binomial inequality gives the stronger integer lower bound

```math
L_s(G)\ge f_1(G)+\left\lceil\frac{1+\sqrt{1+8m}}{2}\right\rceil.
```

For $`m=0`$ the conclusion used here is simply $`L_s(G)\ge f_1(G)`$.

To achieve equality in the stronger integer bound, prescribe $`m\ge1`$ and $`t\ge0`$, and let $`k`$ be the least integer with $`\binom{k}{2}\ge m`$. Start with a clique of order $`k-1`$ and join a new vertex to exactly $`m-\binom{k-1}{2}`$ vertices of the clique, so there are $`m`$ edges on $`k`$ vertices and no isolated vertices. Add a vertex $`r`$ adjacent to all $`k`$ vertices, and then add $`t`$ pendant vertices adjacent only to $`r`$. The ambient degree-one count is $`t`$. The radius is one. If $`t>0`$, $`r`$ is the unique center: every other vertex misses at least one neighbor. If $`t=0`$, every center is universal, so in each case the radial edge count is the total edge count minus $`k`$, namely $`m`$. The star rooted at $`r`$ has $`k+t`$ leaves, the largest possible for a tree on $`k+t+1\ge3`$ vertices. Thus the stronger integer bound is sharp for every $`m>0`$ and every prescribed $`t`$.

## Lean verification and reproducibility

The Lean source proves the tree lemma with a switch between the two retained-edge constructions. With the switch off, the retained edges are the chosen BFS parent edges. With it on, the retained graph additionally contains all inner-ball edges, and any spanning tree of it has the required outer leaves. The source proves the binomial bound and derives the exact original real-valued inequality from it. The sharpness family is proved above, separately from the formal theorem.

The [verification record](VERIFICATION.md) gives the final GitHub Actions audit, checked source hashes, and reproduction commands. An optional standard-library [cross-check](lean/tools/crosscheck157.py) enumerates spanning trees on every labeled connected graph through order five (772 graphs) and checks 480 instances of the sharpness construction. These tests are corroboration, not a premise of either proof.

**Contributions.** Mark Claf supplied a BFS proof sketch and directed the verification and release. OpenAI models assisted with developing and independently reviewing the proofs, constructing the sharp examples, formalization, computational cross-checking, and preparation of the English and Chinese notes.

## References

1. E. DeLaVina, [*Written on the Wall II: Conjectures of Graffiti.pc*, conjecture 157](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html), University of Houston–Downtown.
2. D. J. Kleitman and D. B. West, [“Spanning Trees with Many Leaves,”](https://doi.org/10.1137/0404010) *SIAM Journal on Discrete Mathematics* 4 (1991), 99–106.
