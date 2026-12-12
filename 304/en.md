# WOWII 304: total domination, local cliques, and complement-edge neighborhoods

## Abstract

The proposed bound is valid on the domain where the complement-edge maximum is defined. If the empty maximum is set to zero without restricting the domain, a triangle refutes the printed statement. Lean verifies both readings and separately the diameter-two branch.

## Statement and scope

For the simple connected graph $`G`$ of order $`n>2`$ in [UHD entry 304](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html), write $`H=\overline G`$. Let $`M`$ be the maximum size of an edge's open-neighborhood union in $`H`$, $`q=\lambda_{\max}(H)`$ its largest local independence number, and $`f`$ the number of vertices attaining $`q`$. Equivalently, $`q`$ is the largest size of a clique of $`G`$ lying among the nonneighbors of some vertex (excluding the vertex itself). We prove $`\gamma_t(G)\le(f+M)/2`$ whenever $`H`$ has an edge. The printed domain also includes complete graphs, for which the maximum over complement edges is undefined. If it is assigned zero, then on $`K_3`$ we have $`q=0`$, $`f=3`$, $`M=0`$, and $`\gamma_t=2>3/2`$.

## The case $`M=n`$

Select a clique $`Q`$ of size $`q`$ among the nonneighbors of a maximizing vertex. Put $`A=N_G(Q)\setminus Q`$ and $`X=V(G)\setminus(Q\cup A)`$. Both $`A`$ and $`X`$ are nonempty: $`X`$ contains the maximizing vertex and connectedness forces $`A`$ to be nonempty. Every member of $`X`$ attains $`q`$, since it misses all of $`Q`$, giving $`|X|\le f`$.

If $`q=1`$, any edge of $`G`$ totally dominates: a vertex missed by both endpoints would have a nonneighbor clique of size two. Also $`f\ge2`$ since each endpoint of a complement edge attains $`q=1`$. Thus the bound holds.

Suppose $`q\ge2`$ and $`q+|A|\ge4`$. Choose one neighbor in $`Q`$ for each vertex of $`A`$, or take all of $`Q`$ if that is smaller. If this selects only one vertex, add a second from $`Q`$. Each vertex of $`A`$ now has a selected neighbor. Since $`Q`$ is a clique with at least two selected vertices, every vertex of $`Q`$ also has one, including the selected vertices themselves. Both $`2`$ and $`\min(q,|A|)`$ are at most $`(q+|A|)/2`$, so this step costs at most that amount.

Next include every non-isolated vertex of $`G[X]`$. Any neighbor it has in $`X`$ is itself non-isolated and is therefore selected. For each isolated vertex of $`G[X]`$, add one neighbor in $`A`$: it has none in $`X`$ or $`Q`$, and connectedness guarantees a neighbor in $`G`$. These added vertices in $`A`$ were already dominated by the selection in $`Q`$. Thus we obtain total domination at additional cost at most $`|X|`$. Using $`n=q+|A|+|X|`$ gives

```math
\gamma_t(G)\le\frac{q+|A|}{2}+|X|=\frac{n+|X|}{2}\le\frac{n+f}{2}.
```

Finally, if $`q=2`$ and $`A=\{a\}`$, choose $`a`$ and one of its $`Q`$-neighbors. Choose $`z\in X`$ farthest from $`a`$ in $`G`$ and add $`X\setminus\{z\}`$. For every vertex of $`X`$, a predecessor on a shortest path toward $`a`$ lies outside $`Q`$ (there are no $`Q`$–$`X`$ edges) and cannot be $`z`$ (it is strictly closer to $`a`$). Thus it belongs to the chosen set. The pair covers $`Q\cup A`$, giving a total cost at most $`1+|X|\le(n+f)/2`$.

## The case $`M<n`$

Put $`c=n-M>0`$. The [305 common-neighbor construction](../305/en.md#proof-on-the-defined-domain) shows that for any nonuniversal $`v`$ of degree $`d`$ with $`b=n-1-d`$ nonneighbors,

```math
\gamma_t(G)\le1+\min(d-c+1,b)\le1+\lfloor M/2\rfloor.
```

Indeed, for a nonedge $`vx`$ of $`G`$ the complement-neighborhood union omits exactly the common neighbors of $`v,x`$ in $`G`$. Thus every such pair has at least $`c`$ common neighbors, as required in the construction. The two entries in the minimum sum to $`d-c+1+b=n-c=M`$.

If $`f\ge2`$, then $`1+\lfloor M/2\rfloor\le(f+M)/2`$. If $`M`$ is odd, the left side equals $`(M+1)/2`$, which also suffices since $`f\ge1`$. It remains to treat $`f=1`$ and even $`M`$. Take the unique maximizing vertex $`v`$ and put $`B=V(G)\setminus N_G[v]`$, $`b=|B|`$. Because $`H`$ has an edge, $`q\ge1`$, so $`v`$ is nonuniversal. If $`b\ne M/2`$, the two integer entries in the minimum are unequal and the smaller is at most $`M/2-1`$. Thus $`\gamma_t(G)\le M/2`$.

Suppose then that $`b=M/2`$. We have $`q\le b`$, and $`q=1`$ is excluded because both endpoints of a complement edge would attain the maximum.

- If $`q\ge3`$, choose a clique $`Q\subseteq B`$ of order $`q`$, a vertex $`x\in Q`$ and a common neighbor $`a`$ of $`v,x`$. Select $`v,a,x`$ and one common neighbor with $`v`$ for each vertex of $`B\setminus Q`$. The vertex $`v`$ dominates $`N_G(v)`$, including the selected common neighbors. The vertex $`a`$ dominates $`v,x`$, and $`x`$ dominates $`Q\setminus\{x\}`$. The remaining vertices of $`B`$ have their chosen neighbors. The cost is at most $`3+b-q\le M/2`$.
- If $`q=2`$, every vertex of $`B`$ is adjacent to all of $`N_G(v)`$. Otherwise a vertex of $`B`$ nonadjacent to some $`a\in N_G(v)`$ would have the clique $`\{v,a\}`$ among its nonneighbors and would also attain $`q`$, contradicting uniqueness. Thus $`v`$ and any one of its neighbors totally dominate $`G`$. Here $`2=q\le b=M/2`$.

## Prior work and verification

[Argon Lab's earlier overview](https://extremal-combinatorics-lab-650ebf.gitlab.io/) reports 304 and describes a non-neighborhood clique decomposition; its associated script gives finite checks. We do not claim priority. Mark Claf supplied the revised proof outline; AI assisted with independent review, the farthest-vertex simplification, formalization and exposition. The [audit record](VERIFICATION.md) distinguishes the three checked assertions and the unchanged 305 dependency.
