# WOWII 434a: independent domination and two nonadjacent minimum-degree vertices

## Abstract

We verify the original independent-domination bound, and obtain two extensions: the same inequality holds without the order or connectedness requirements, and the stronger bound $`i(G)\le SW(\overline G)`$ holds whenever $`G`$ has an edge and its maximum-degree vertices are independent.

## Definitions and statement

[UHD entry 434a](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/conjectures.json) assumes $`G`$ is connected and has $`n>3`$ vertices. Let $`M`$ be its maximum-degree vertex set. The requested bound is $`i(G)\le |M|+2\lfloor SW(\overline G)/2\rfloor`$. Here $`i(G)`$ is the smallest size of an independent dominating set. The Szekeres–Wilf invariant is the maximum minimum degree over nonempty subgraphs, equivalently over nonempty induced subgraphs: adding the missing edges on the same vertex set cannot reduce minimum degree. Write $`H=\overline G`$ and $`r=SW(H)`$.

## Structural lemma

**Lemma.** If a noncomplete $`r`$-degenerate graph has all its inclusion-maximal cliques of size $`r+1`$, it has two nonadjacent vertices of degree $`r`$.

We argue by induction on the order of $`H`$. Here $`r`$-degenerate means that every nonempty induced subgraph has a vertex of degree at most $`r`$. Every vertex of $`H`$ lies in some maximal clique, so its degree is at least $`r`$. Applying degeneracy to $`H`$ shows that the set $`S`$ of vertices of degree exactly $`r`$ is nonempty. For each $`s\in S`$ a maximal clique through $`s`$ already uses all $`r`$ of its neighbors. Thus $`N_H[s]`$ is that clique.

Suppose for a contradiction that $`S`$ is a clique. Fix $`s\in S`$ and put $`Q=N_H[s]`$. Every other vertex of $`S`$ belongs to $`Q`$ and has all its $`r`$ neighbors there as well. Hence all vertices of $`S`$ have the same closed neighborhood $`Q`$.

Delete $`S`$ to form $`H'`$. Since $`H`$ is not complete, the clique $`Q`$ omits at least one vertex. Every vertex outside $`Q`$ has no neighbor in $`S`$, so its degree stays unchanged and is strictly greater than $`r`$. By degeneracy the nonempty graph $`H'`$ has a vertex $`u`$ of degree at most $`r`$. It must belong to $`Q\setminus S`$. In $`H`$ it had degree greater than $`r`$, but only $`r`$ other vertices lie in $`Q`$, so it has a neighbor $`w\notin Q`$.

Extend $`uw`$ to a maximal clique of $`H`$. Since $`w`$ has no neighbor in $`S`$, the entire clique survives in $`H'`$. Its $`r`$ vertices other than $`u`$ exhaust the possible neighbors of $`u`$ in $`H'`$, so the clique equals $`N_{H'}[u]`$. It contains $`Q\setminus S`$ because $`Q`$ is a clique, and contains the additional vertex $`w`$. In particular **no subset** of $`Q\setminus S`$ is a maximal clique of $`H'`$.

Now extend a maximal clique $`K`$ of $`H'`$ to a maximal clique of $`H`$. If the extension contained $`s\in S`$, then $`K\subseteq N_H[s]\setminus S=Q\setminus S`$, which we have just ruled out. Thus the extension stays in $`H'`$ and equals $`K`$ by maximality. Every maximal clique of $`H'`$ consequently has size $`r+1`$.

If $`H'`$ is complete, every vertex there has degree $`r`$, contrary to the unchanged degree of $`w`$. Otherwise apply induction on order: $`H'`$ is still $`r`$-degenerate, so it has two nonadjacent vertices of degree $`r`$. At least one lies outside the clique $`Q\setminus S`$ and has unchanged degree in $`H`$, again a contradiction. This proves the lemma.

## Application

An independent set in $`G`$ is a clique in $`H`$. It dominates $`G`$ exactly when it is inclusion-maximal, since an undominated outside vertex is precisely one that can be added while preserving independence. Thus $`i(G)`$ is the minimum size of a maximal clique of $`H`$. A clique of size $`j`$ has minimum degree $`j-1`$, so $`j-1\le r`$ and $`i(G)\le r+1`$.

If $`G`$ has an edge and $`i(G)=r+1`$, the graph $`H`$ is noncomplete and all its maximal cliques have size $`r+1`$. The lemma supplies two nonadjacent vertices of degree $`r`$, which is the minimum degree in $`H`$. Since $`d_G(v)=n-1-d_H(v)`$, these vertices are adjacent maximum-degree vertices in $`G`$. Thus if $`M`$ is independent and $`G`$ has an edge, equality is impossible and $`i(G)\le r`$.

For a graph with an edge, the requested right-hand side is $`|M|+r`$ for even $`r`$ and $`|M|+r-1`$ for odd $`r`$. This is at least $`r+1`$ unless $`r`$ is odd and $`|M|=1`$. In that case it equals $`r`$, and the singleton $`M`$ is independent, so the stronger bound applies. For an edgeless graph every vertex must be selected and every vertex has maximum degree, giving $`i(G)=|M|=|V(G)|`$. The empty graph is also immediate. This proves the all-graphs version.

## Prior work and verification

[Argon Lab's public overview](https://extremal-combinatorics-lab-650ebf.gitlab.io/) lists the conjecture as proved. Its stated intermediate claim that $`H`$ must be an $`r`$-tree with independent minimum-degree vertices does not follow. For example, take $`H`$ to be the union of triangles $`012`$, $`234`$, and $`456`$. Its degeneracy is two and all maximal cliques have size three; vertices 0 and 1 are adjacent degree-two vertices, and $`H`$ has a cut vertex, unlike a 2-tree. Its complement is connected, so the example is in scope. The deletion lemma above requires only the existence of one nonadjacent pair. This is not a claim of priority.

Mark Claf supplied the deletion proof outline. AI assisted in review, formalization, and exposition. See the [Lean package](lean) and [four-target audit](VERIFICATION.md).

## Joint extension

[The unified 434a–434b theorem](../434b/en.md) strengthens the independent-maximum condition to the existence of one isolated vertex of $`G[M]`$, and was audited with this unchanged module.
