# Written on the Wall II 434e: independent domination and distance to the center

**Mark Claf.** Mark Claf supplied the proof. OpenAI’s AI assistant independently checked the argument, prepared the bilingual write-up, and formalized and verified it in Lean.

## Abstract

We prove Conjecture 434e. In every finite connected simple graph of order greater than three, the independent domination number plus the eccentricity of the center set is at most two more than the degeneracy of the complement. The argument combines a shortest-path estimate from a spanning tree with a separate obstruction in the extremal radius-two case.

## Statement and notation

Let $`C`$ be the set of vertices of minimum eccentricity of $`G`$, and put $`q=\max_x d_G(x,C)`$, where distance to a set is the minimum distance to a member. Let $`i(G)`$ be the minimum size of an independent dominating set. Set $`H=G^c`$ and let $`k=SW(H)`$, the maximum of the minimum degrees of nonempty induced subgraphs of $`H`$. This is degeneracy; allowing arbitrary subgraphs gives the same maximum. The [official conjecture](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html) is

```math
i(G)+q\le k+2.
```

## 1. A local slack bound

Fix a vertex $`v`$. Let $`R=V(G)\setminus N_G[v]`$, choose a minimum independent dominating set $`D`$ in $`G[R]`$, and let $`U=R\setminus D`$ and $`s=|U|`$. We prove that $`q\le s+1`$ if $`s>0`$, and that the radius of $`G`$ is at most two if $`s=0`$.

For zero slack, $`R=D`$ is independent. Every vertex in $`R`$ has a neighbor by connectedness, except in the trivial one-vertex graph, where the result holds directly. Such a neighbor belongs to $`N_G(v)`$, so every vertex is within distance two of $`v`$.

For positive slack, extend the star at $`v`$ with vertex set $`N_G[v]`$ to a spanning tree $`T`$. A path of $`T`$ meets this star in at most three consecutive vertices, since the unique path between any two star vertices lies in the star. Thus the part of the path in $`R`$ has at most two intervals. Each interval has at most one more vertex of $`D`$ than of $`U`$, since consecutive vertices cannot both be in $`D`$. Every path therefore has at most $`3+s+(s+2)=2s+5`$ vertices.

If a path has exactly that many vertices, both outside intervals alternate between $`D`$ and $`U`$ and start and end in $`D`$. The path contains all of $`U`$. Orient each interval in path order and match each $`U`$ vertex to its successor in $`D`$. Since $`s>0`$, some interval contains a $`U`$ vertex. Let $`u`$ be its first such vertex and $`d`$ be the preceding, unmatched vertex of $`D`$. Extend $`\{u\}`$ to a maximal independent set $`I`$ in $`G[U]`$. The matched successors and the extra vertex $`d`$ give at least $`|I|+1`$ neighbors in $`D`$. Replacing all these neighbors, meaning all of $`D\cap N_G(I)`$, by $`I`$ preserves independence and domination of $`R`$: $`I`$ dominates $`U`$ by maximality, and each removed vertex has a neighbor in $`I`$. This contradicts minimality of $`D`$. Hence the diameter of $`T`$ is at most $`2s+3`$.

Consequently the radius of $`G`$ is at most $`s+2`$, since distances cannot increase when passing from $`T`$ to $`G`$. If it is at most $`s+1`$, then so is $`q`$. Otherwise the radius is exactly $`s+2`$ and the tree diameter is $`2s+3`$. The two middle vertices of a diameter path are tree centers and every vertex is within tree distance $`s+1`$ of their pair. Each midpoint is also a center of $`G`$, since its eccentricity cannot increase and the radius is already $`s+2`$. This proves the local slack bound. The tree midpoint geometry in Lean reuses the independently audited development for [356](../356/en.md).

## 2. The extremal radius-two case

Suppose the radius of $`G`$ is two and $`i(G)=k+1`$. Each maximal clique of $`H`$ is a maximal independent set of $`G`$, hence an independent dominating set. Its size is at least $`k+1`$ and at most $`k+1`$, the latter because a clique of size $`t`$ has minimum degree $`t-1`$. Thus every maximal clique of $`H`$ has size $`k+1`$.

Assume $`C`$ does not dominate. Among vertices outside $`N_G[C]`$ choose $`x`$ of least degree. Set $`A=N_G(x)`$, $`P=N_H[A]`$, and $`W=V(G)\setminus P`$. No vertex in $`A`$ is central, $`x`$ belongs to $`W`$, and every member of $`W`$ is adjacent in $`G`$ to all of $`A`$. Choose $`a\in A`$ and a vertex $`z`$ at distance at least three from $`a`$. Then $`z\in P`$, and $`z`$ is adjacent in $`H`$ to every member of $`W`$: a $`G`$-edge to one of them would give a two-step route from $`a`$.

Suppose there is $`y\in N_G(z)\setminus A`$. Necessarily $`y\ne x`$, so $`xy`$ is an edge of $`H`$. Extend it to a maximal clique $`Q`$ of $`H`$. Since $`yz`$ is a $`G`$-edge, $`z\notin Q`$. We claim that every vertex of $`H[P\cup Q]`$ has degree at least $`k+1`$:

1. A vertex $`u\in P\setminus A`$ has an $`H`$-neighbor in $`A`$. Extend that edge to a maximal clique, which is contained in $`P`$. This gives $`k`$ neighbors and $`x\notin P`$ gives one more.
2. A vertex $`u\in A`$ belongs to a maximal clique inside $`P`$. Since $`u`$ is not central, choose $`b`$ at distance at least three from $`u`$ in $`G`$ and a $`G`$-neighbor $`t`$ of $`b`$. Both $`b,t`$ are $`H`$-neighbors of $`u`$ in $`P`$, and they cannot both be in that clique, since $`bt`$ is a $`G`$-edge.
3. A vertex in $`Q\setminus P`$ has its $`k`$ clique neighbors and the additional neighbor $`z`$.

This contradicts degeneracy. Therefore $`N_G(z)\subseteq A`$. The vertex $`z`$ is not central and has no central neighbor, but its degree is smaller than that of $`x`$ because $`a\notin N_G(z)`$. This contradicts the choice of $`x`$. Thus $`C`$ dominates and $`q\le1`$.

## 3. The conjecture

Choose a vertex $`v`$ of complement degree at most $`k`$, which exists by degeneracy. With the local notation above, adjoining $`v`$ to $`D`$ gives an independent dominating set of $`G`$, so $`i(G)+s\le |R|+1\le k+1`$. If $`s>0`$, combine this with $`q\le s+1`$. If $`s=0`$, then $`q\le2`$ because the radius is at most two. This gives the result unless $`i(G)=k+1`$ and $`q=2`$. In that case the radius is two, and Section 2 excludes $`q=2`$. Hence the inequality holds in all cases.

## Prior work and verification

[Argon Lab](https://extremal-combinatorics-lab-650ebf.gitlab.io/) lists an earlier resolution claim. Its displayed outline does not establish the key geodesic-layer bound used there. We did not locate a complete earlier matching proof in the sources checked and make no priority claim. The [official definitions](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/definitions.json), [Lean source](lean/Wowii/Proofs/C434e.lean), and [verification and reproduction record](VERIFICATION.md) specify the exact meanings and checks.

[中文](zh.md) · [License scope](../LICENSES.md)
