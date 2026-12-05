# Written on the Wall II 186: an eight-vertex counterexample

**Mark Claf.** Mark Claf supplied the graph and the counterexample argument. OpenAI's AI assistant independently checked the witness, prepared the bilingual write-up, and formalized and verified it in Lean.

## Abstract

We refute the 8 August 2005 conjecture numbered 186 in the batch of lower bounds for $`L_s(G)+b(G)`$. An eight-vertex graph has maximum spanning-tree leaf count 4 and maximum induced bipartite order 6, but the proposed lower bound is 11. The center set is taken in the square; its neighborhood and set eccentricity are measured in the original graph.

## Statement and interpretation

For a finite simple connected graph $`G`$ of order at least two, write $`S=C(G^2)`$ for the set of vertices of minimum eccentricity in its square. Let $`N_G(S)`$ be the union of the open neighborhoods of members of $`S`$, which may include members of $`S`$. The distance to $`S`$ is the minimum distance to any of its members, and $`\mathrm{ecc}_G(S)`$ is the maximum of these distances. The [official entry](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html), announced on 8 August 2005 and identified by its formula, asks whether

```math
L_s(G)+b(G)\ge |N_G(S)|+2\mathrm{ecc}_G(S).
```

Here $`L_s(G)`$ maximizes the number of leaves over spanning trees, and $`b(G)`$ maximizes the order of an induced bipartite subgraph. The graph below does not refute the different statement in which both right-hand quantities are measured in $`G^2`$.

## Witness and right-hand side

Use vertices $`0,\ldots,7`$ and the following undirected edges. The graph6 encoding is GDpdS_.

```text
03 04 06 07 14 15 23 25 26 37 46
```

The graph is connected. From the edge list, its vertex eccentricities in order are $`(3,3,2,3,2,3,2,3)`$. In a graph square a distance $`d`$ becomes $`\lceil d/2\rceil`$: skip alternate vertices on a shortest original path, and conversely expand each square edge to at most two original edges. Hence $`S=\{2,4,6\}`$. The open neighborhood union is $`\{0,1,2,3,4,5,6\}`$. Vertex 7 is the only vertex outside this union and the center set, and reaches the center set in two steps, for instance along $`7,0,4`$. Thus the right-hand side is $`7+2\cdot2=11`$.

## The induced bipartite number is six

The odd cycles $`(0,4,6,0)`$, $`(0,3,7,0)`$, and $`(1,4,6,2,5,1)`$ have no common vertex. Deleting any one vertex leaves at least one of the cycles intact, so no induced subgraph on seven vertices can be bipartite. On the other hand, deleting 0 and 4 leaves a bipartite graph with parts $`\{1,2,7\}`$ and $`\{3,5,6\}`$. Therefore $`b(G)=6`$.

## The maximum spanning-tree leaf count is four

The edges $`03,04,06,07,14,25,26`$ form a spanning tree with leaves $`1,3,5,7`$. To rule out more leaves, note that in a spanning tree on at least three vertices the nonleaf vertices induce a connected set that dominates the original graph. In our graph no connected dominating triple exists:

1. If a connected dominating triple contains 1 or 5, it must also meet $`\{0,3,7\}`$ to dominate 7. The only paths of at most two edges from 1 or 5 into that set are $`1,4,0`$ and $`5,2,3`$, respectively. The first triple misses vertex 2 and its neighborhood; the second misses vertex 4 and its neighborhood.
2. If it contains neither 1 nor 5, domination of these vertices forces 4 and 2, respectively, into the triple. Those two are nonadjacent and have just one common neighbor, 6. The third vertex must instead belong to $`\{0,3,7\}`$ to dominate 7. Thus the triple is disconnected.

A smaller connected dominating set would extend to one of size three by repeatedly adding an adjacent vertex, so none exists. A spanning tree with at least five leaves would have at most three nonleaf vertices, a contradiction. Hence $`L_s(G)=4`$. The conjectured inequality fails as $`10<11`$.

## Verification, prior work, and reproducibility

The [Lean package](lean/) verifies the exact distances and center using bounded searches justified by walk lemmas, the bipartite number via the odd-cycle and coloring certificates, and the leaf number via the displayed tree and the exclusion of connected dominating sets of size at most three. The [verification record](VERIFICATION.md) gives the exact original target, full build, transitive axiom audit, and reproduction commands.

A separate [small-order scan](lean/experiments/small-order.cpp) found no counterexample among 1,893,731 labeled connected graphs of orders 2 through 7 under the same convention. This computational observation is not part of the Lean theorem. An earlier [co-Petersen audit](https://github.com/Kuberwastaken/c5-k4/blob/main/results/expansion/wowii_186_status_audit.md) rejected its candidate after correcting the meaning of set eccentricity. We found no matching complete earlier refutation in the sources checked; no priority or official endorsement is claimed.

[中文](zh.md) · [Official catalogue and definitions](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html) · [License scope](../LICENSES.md)
