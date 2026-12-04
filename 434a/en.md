# WOWII 434a: independent domination and two nonadjacent minimum-degree vertices

## Abstract

We verify the original independent-domination bound, and obtain two extensions: the same inequality holds without the order or connectedness requirements, and the stronger bound $`i(G)\le SW(\overline G)`$ holds whenever $`G`$ has an edge and its maximum-degree vertices are independent.

## Definitions and statement

[UHD entry 434a](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/conjectures.json) assumes $`G`$ is connected and has $`n>3`$ vertices. Let $`M`$ be its maximum-degree vertex set. The requested bound is $`i(G)\le |M|+2\lfloor SW(\overline G)/2\rfloor`$. Here $`i(G)`$ is the smallest size of an independent dominating set. The Szekeres–Wilf invariant is the maximum minimum degree over nonempty subgraphs, equivalently over nonempty induced subgraphs: adding the missing edges on the same vertex set cannot reduce minimum degree. Write $`H=\overline G`$ and $`r=SW(H)`$.

## Structural lemma

**Lemma.** If a noncomplete $`r`$-degenerate graph has all its inclusion-maximal cliques of size $`r+1`$, it has two nonadjacent vertices of degree $`r`$.

Every vertex belongs to a maximal clique, so its degree is at least $`r`$, and degeneracy guarantees some vertex of degree $`r`$. Each degree-$`r`$ vertex has closed neighborhood a clique of size $`r+1`$. Assume their set $`S`$ is a clique. Two adjacent degree-$`r`$ vertices have the same closed neighborhood: both lie in the first one's $`(r+1)`$-clique and already have all $`r`$ neighbors there. Write $`Q`$ for this common closed neighborhood and remove $`S`$, forming $`H'`$. Because $`H`$ is not complete, there is a vertex outside $`Q`$. Every such vertex keeps its degree, strictly greater than $`r`$. A vertex $`u`$ of degree at most $`r`$ in the nonempty $`H'`$ must therefore be in $`Q\setminus S`$. It had degree greater than $`r`$ in $`H`$, so it has some neighbor $`w\notin Q`$.

Extend $`uw`$ to a maximal clique of $`H`$. It uses no vertex of $`S`$, since $`w`$ has no neighbor there, and thus gives an $`(r+1)`$-clique of $`H'`$ containing $`u,w`$. As $`u`$ has at most $`r`$ neighbors in $`H'`$, this clique is precisely its closed neighborhood in $`H'`$, and strictly contains $`Q\setminus S`$. Now extend any maximal clique of $`H'`$ to one in $`H`$. If that extension met $`S`$, the original clique would lie inside $`Q\setminus S`$, which is not maximal. Otherwise the extension is inside $`H'`$ and is the given clique. Thus every maximal clique of $`H'`$ also has size $`r+1`$.

If $`H'`$ is complete, every vertex there has degree $`r`$, contrary to the unchanged degree of $`w`$. Otherwise apply induction on order: $`H'`$ is still $`r`$-degenerate, so it has two nonadjacent vertices of degree $`r`$. At least one lies outside the clique $`Q\setminus S`$ and has unchanged degree in $`H`$, again a contradiction. This proves the lemma.

## Application

Maximal cliques of $`H`$ correspond to independent dominating sets of $`G`$. All cliques in $`H`$ have size at most $`r+1`$, so $`i(G)\le r+1`$. If $`G`$ has an edge and $`i(G)=r+1`$, then all maximal cliques of the noncomplete graph $`H`$ have size $`r+1`$. The lemma gives two nonadjacent minimum-degree vertices in $`H`$, which are adjacent maximum-degree vertices in $`G`$. This proves $`i(G)\le r`$ when $`M`$ is independent.

The requested inequality follows immediately from $`i(G)\le r+1`$ if $`r`$ is even or $`|M|\ge2`$. In the only remaining nonempty case $`r`$ is odd and $`|M|=1`$, so $`M`$ is independent and the stronger bound gives the result. For an edgeless graph, $`i(G)=|M|=|V(G)|`$; the empty graph is also immediate. This proves the all-graphs version.

## Prior work and verification

[Argon Lab's public overview](https://extremal-combinatorics-lab-650ebf.gitlab.io/) lists the conjecture as proved. Its stated intermediate claim that $`H`$ must be an $`r`$-tree with independent minimum-degree vertices does not follow. For example, take $`H`$ to be the union of triangles $`012`$, $`234`$, and $`456`$. Its degeneracy is two and all maximal cliques have size three; vertices 0 and 1 are adjacent degree-two vertices, and $`H`$ has a cut vertex, unlike a 2-tree. Its complement is connected, so the example is in scope. The deletion lemma above requires only the existence of one nonadjacent pair. This is not a claim of priority.

Mark Claf supplied the deletion proof outline. AI assisted in review, formalization, and exposition. See the [Lean package](lean) and [four-target audit](VERIFICATION.md).

## Joint extension

[The unified 434a–434b theorem](../434b/en.md) strengthens the independent-maximum condition to the existence of one isolated vertex of $`G[M]`$, and was audited with this unchanged module.
