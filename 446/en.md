# WOWII 446: a support bound for k-independent sets

## Original statement and prior work

Let $`G`$ be a finite simple connected graph of order $`n>3`$. Let $`L`$ denote its degree-one vertices, $`S=N(L)`$ its support vertices, and $`A`$ its minimum-degree vertices. Write $`pN(A)`$ for the number of vertices in the full graph having exactly one neighbor in $`A`$. Membership in $`A`$ does not itself exclude a vertex from this count. A set is $`k`$-independent if its induced subgraph has maximum degree at most $`k-1`$; $`\alpha_k(G)`$ is the largest size of such a set. This is an induced-degree condition, not a distance-packing convention. The [official entry 446](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/conjectures.json) asks for

```math
\alpha_2(G)\le pN(A)+|V(G)\setminus S|.
```

The [official glossary](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/definitions.json) uses definitions 107, 118 and 122 here.

**Prior proof.** [Siddhant Dubey's public worklog](https://gist.github.com/siddhantdubey/22f22a7a23db5174ee59e32eaa8724aa/fdb1276794056c8af4a3ba730383f7e9629bb87c#file-gistfile1-txt-L915), dated 23 July 2026, already gives the same omitted-vertex injection for #446. We present a later Lean verification and the general-$`k`$ version of the argument, not a first proof or a priority claim. The official catalogue still marked the original statement Open at the source check.

## General bound: one omitted vertex per large support

For $`k\ge2`$ and any finite simple graph, let $`S_{\ge k}`$ be the vertices with at least $`k`$ leaf neighbors. Then

```math
\alpha_k(G)\le n-|S_{\ge k}|.
```

For each $`s\in S_{\ge k}`$ choose $`k`$ adjacent leaves. The resulting stars on $`k+1`$ vertices are vertex-disjoint: a leaf has only one neighbor, and none of their centers can itself be a leaf because its degree is at least two. A $`k`$-independent set cannot contain the whole vertex set of any such star, since it would then give its center at least $`k`$ neighbors inside the set. Thus at least $`|S_{\ge k}|`$ vertices must be omitted.

The Lean proof expresses this count as an injection. Fix a $`k`$-independent set $`I`$. Map each $`s\in S_{\ge k}\setminus I`$ to itself. For $`s\in S_{\ge k}\cap I`$, at most $`k-1`$ of its leaf neighbors lie in $`I`$, so map $`s`$ to one of its leaves outside $`I`$. Two images of the first type are distinct by construction. Two of the second type cannot coincide because a leaf has a unique neighbor. An image of the first type cannot equal one of the second because the former is a support of degree at least two. Thus $`|S_{\ge k}|\le |V(G)\setminus I|`$.

For $`k=1`$ the last disjointness argument still holds on the original connected domain: a leaf that was also a support would form a component of order two with its own leaf neighbor. For $`k\ge2`$ neither connectedness nor an order restriction is needed.

## Deduction of #446

If $`G`$ has no leaves, then $`S=\varnothing`$ and $`\alpha_2(G)\le n\le n+pN(A)`$. Otherwise connectedness excludes isolated vertices, so the minimum degree is one and $`A=L`$. Every support has at least one leaf neighbor. Those with exactly one are counted by $`pN(A)`$, and those with at least two form $`S_{\ge2}`$. These two classes partition $`S`$. Substituting $`|S_{\ge2}|=|S|-pN(A)`$ in the general bound gives

```math
\alpha_2(G)\le n-|S_{\ge2}|=n-|S|+pN(A)
=|V(G)\setminus S|+pN(A).
```

## Sharpness

For every positive $`k`$, take a star $`K_{1,r}`$ with $`r\ge\max(k,3)`$. Its center is the sole vertex in $`S_{\ge k}`$, and all $`r=n-1`$ leaves form an independent set. Thus equality holds in the general bound for infinitely many orders (for $`k=2`$, also in the original bound). For examples with many counted supports, take a path of $`t\ge2`$ base vertices and attach exactly $`k`$ private leaves to every base vertex. The $`t`$ base vertices are precisely the counted supports and the $`kt`$ leaves achieve $`n-t`$. These tree shapes are special cases of established extremal families studied by [Blidia, Chellali, Favaron and Meddah (2007)](https://doi.org/10.1016/j.disc.2006.11.007); the examples are not claimed as new.

## Verification and contributions

The [verification record](VERIFICATION.md) gives the final GitHub Actions build and audit for the exact original statement and both general-domain formulations. An optional [checker](lean/tools/crosscheck446.py) verifies small graphs independently; it is not part of the proofs above. Mark Claf provided the disjoint-star sketch and general-$`k`$ extension. OpenAI models assisted with source comparison, independent mathematical review, formalization and preparation of the English and Chinese notes.

## Catalogue and literature update (27 December 2026 UTC)

[johnny-emp (10 December 2026)](https://palomar-registry.org/entry?id=PALOMAR-2026-12-10-000059&version=1) registered an additional Lean proof of #446 in Palomar using disjoint support-leaf groups. The earlier Dubey result remains credited; the general-$`k`$ extensions in this note are separate statements.
