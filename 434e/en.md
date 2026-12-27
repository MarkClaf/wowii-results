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

For $`s>0`$, start with the star consisting of $`v`$ and its incident edges. Extend it to a spanning tree $`T`$ by repeatedly joining one new vertex to the current tree. A path of $`T`$ meets the star in a single interval, possibly empty: the unique tree path between any two star vertices is already in the star. This interval has at most three vertices. Hence the part of the path in $`R`$ has at most two intervals.

Within each outside interval, consecutive vertices cannot both lie in $`D`$. An interval with $`j`$ vertices in $`U`$ thus has at most $`j+1`$ vertices in $`D`$, one in each gap before, between or after those $`j`$ vertices. In total a path has at most three star vertices, $`s`$ vertices of $`U`$ and $`s+2`$ vertices of $`D`$, for at most $`2s+5`$ vertices.

Suppose equality holds. Both outside intervals must occur, all of $`U`$ must be on the path, and every gap just counted must be occupied. Each interval therefore alternates between $`D`$ and $`U`$ and begins and ends in $`D`$. In path order match each $`U`$ vertex to its successor in $`D`$. These successors are distinct, and the first vertex of each interval is unmatched.

Since $`s>0`$, some interval contains a vertex of $`U`$. Denote its first such vertex by $`u`$ and its predecessor by $`d`$. Then $`d`$ is the unmatched initial vertex of the interval. Extend $`\{u\}`$ to a maximal independent set $`I`$ in $`G[U]`$. Each member of $`I`$ has its matched successor in $`D`$, and $`u`$ has the additional neighbor $`d`$. Hence $`|D\cap N_G(I)|\ge |I|+1`$.

Consider the replacement

```math
D'=(D\setminus N_G(I))\cup I.
```

Both parts are independent and all edges between them have been excluded. The set $`I`$ dominates $`U`$ by maximality, and every removed member of $`D`$ has a neighbor in $`I`$. Thus $`D'`$ independently dominates $`G[R]`$ with $`|D'|\le |D|-1`$, contrary to minimality. Every tree path therefore has at most $`2s+4`$ vertices, or $`2s+3`$ edges.

Returning from the spanning tree to $`G`$ cannot increase distances. The midpoint formula for the radius of a tree gives

```math
q\le\mathrm{rad}(G)\le\mathrm{rad}(T)
=\left\lceil\frac{\mathrm{diam}(T)}2\right\rceil\le s+2.
```

The first inequality follows by measuring all distances to any one center rather than to the closest center. If $`\mathrm{rad}(G)\le s+1`$, we are done. Otherwise $`\mathrm{rad}(G)=s+2`$, forcing $`\mathrm{diam}(T)=2s+3`$: a smaller diameter would give tree radius at most $`s+1`$.

The two middle vertices of a tree diameter path then have eccentricity $`s+2`$ in $`T`$ and at most $`s+2`$ in $`G`$. As this is the radius of $`G`$, both belong to $`C`$. Every vertex is within tree distance $`s+1`$ of the nearer midpoint, so $`q\le s+1`$ here as well. The tree midpoint geometry in Lean reuses the independently audited development for [356](../356/en.md).

## 2. The extremal radius-two case

Suppose the radius of $`G`$ is two and $`i(G)=k+1`$. Each maximal clique of $`H`$ is a maximal independent set of $`G`$, hence an independent dominating set. Its size is at least $`k+1`$ and at most $`k+1`$, the latter because a clique of size $`t`$ has minimum degree $`t-1`$. Thus every maximal clique of $`H`$ has size $`k+1`$.

Assume $`C`$ does not dominate. Among vertices outside $`N_G[C]`$ choose $`x`$ of least degree in $`G`$. Put $`A=N_G(x)`$, $`P=N_H[A]`$ and $`W=V(G)\setminus P`$. No vertex of $`A`$ is central. A vertex belongs to $`W`$ exactly when it is outside $`A`$ and adjacent in $`G`$ to every vertex of $`A`$. In particular $`x\in W`$.

Choose $`a\in A`$. Since $`a`$ is not central and the radius is two, some $`z`$ satisfies $`d_G(a,z)\ge3`$. Then $`az`$ is an edge of $`H`$, so $`z\in P`$. Moreover $`z`$ is adjacent in $`H`$ to every member of $`W`$: a $`G`$-edge from $`z`$ to $`w\in W`$ would give the two-step path $`a,w,z`$.

Suppose there is $`y\in N_G(z)\setminus A`$. Because $`x\in W`$, we know $`xz`$ is not a $`G`$-edge, so $`y\ne x`$. Also $`y\notin A=N_G(x)`$, making $`xy`$ an edge of $`H`$. Extend this edge to a maximal clique $`Q`$ of $`H`$. Since $`yz`$ is a $`G`$-edge, $`z\notin Q`$.

We show that the induced subgraph $`H[P\cup Q]`$ has minimum degree at least $`k+1`$. Any clique of $`H`$ meeting $`A`$ lies entirely in $`P=N_H[A]`$, since all its vertices are in the closed neighborhood of a member of $`A`$.

1. If $`u\in P\setminus A`$, extend an $`H`$-edge from $`u`$ to $`A`$ to a maximal clique. This gives $`k`$ neighbors inside $`P`$. Since $`u\notin A`$ and $`x\notin P`$, the vertex $`x\in Q`$ is an additional $`H`$-neighbor.
2. If $`u\in A`$, take a maximal clique through $`u`$, again inside $`P`$. Since $`u`$ is not central, take $`b`$ with $`d_G(u,b)\ge3`$ and a $`G`$-neighbor $`t`$ of $`b`$. Then $`d_G(u,t)\ge2`$. Thus both $`b,t`$ are $`H`$-neighbors of $`u`$ in $`P`$. They cannot both lie in the clique, since $`bt`$ is a $`G`$-edge. At least one augments its $`k`$ clique neighbors.
3. If $`u\in Q\setminus P`$, then $`u\in W`$. Besides its $`k`$ neighbors in $`Q`$ it sees $`z\in P\setminus Q`$ in $`H`$.

This contradicts degeneracy. Therefore $`N_G(z)\subseteq A`$. The vertex $`z`$ is not central and has no central neighbor, but its degree is smaller than that of $`x`$ because $`a\notin N_G(z)`$. This contradicts the choice of $`x`$. Thus $`C`$ dominates and $`q\le1`$.

## 3. The conjecture

Choose $`v`$ of complement degree at most $`k`$, which exists by degeneracy. In the notation of Section 1, $`R=N_H(v)`$. Since $`v`$ has no neighbor in $`R`$ in the original graph, $`D\cup\{v\}`$ is independent. It dominates $`G`$ because $`D`$ dominates $`R`$ and $`v`$ covers $`N_G[v]`$. Therefore

```math
i(G)+s\le |D|+1+|U|=|R|+1=d_H(v)+1\le k+1.
```

For $`s>0`$ we have $`q\le s+1`$, giving $`i(G)+q\le k+2`$. For $`s=0`$ we have $`q\le\mathrm{rad}(G)\le2`$ and $`i(G)\le k+1`$. The only possible violation is $`i(G)=k+1`$ and $`q=2`$. This forces radius two, where Section 2 gives $`q\le1`$. Hence all cases satisfy the conjecture.

## Prior work and verification

[Argon Lab](https://extremal-combinatorics-lab-650ebf.gitlab.io/) lists an earlier resolution claim. Its displayed outline does not establish the key geodesic-layer bound used there. We did not locate a complete earlier matching proof in the sources checked and make no priority claim. The [official definitions](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/definitions.json), [Lean source](lean/Wowii/Proofs/C434e.lean), and [verification and reproduction record](VERIFICATION.md) specify the exact meanings and checks.

## Catalogue and literature update (27 December 2026 UTC)

[Ryan Bethencourt (15 December 2026)](https://palomar-registry.org/entry?id=PALOMAR-2026-12-15-000024&version=1) and [Luke Ivers (15 December 2026)](https://palomar-registry.org/entry?id=PALOMAR-2026-12-15-000041&version=1) registered complete Lean proofs of the same original bound, with different descriptions of the proof strategies. The exact compared statements match the original domain and center-set eccentricity convention; the archive's theorem and prior release remain unchanged. No priority relation is inferred.

[中文](zh.md) · [License scope](../LICENSES.md)
