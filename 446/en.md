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

Equivalently, and without making all the stars in advance, for every large support choose it as the omitted vertex when it is outside the set; otherwise choose one adjacent leaf outside the set, which must exist. This is an injection into the omitted vertices for the same disjointness reason. This is the proof used by the Lean package. It also works for $`k=1`$ on the original connected domain: in any connected graph of order greater than two, a leaf is not a support. No connectedness or order restriction is needed for $`k\ge2`$.

## Deduction of #446

If $`G`$ has no leaves, then $`S=\varnothing`$ and $`\alpha_2(G)\le n\le n+pN(A)`$. Otherwise connectedness and the presence of a leaf imply minimum degree one, so $`A=L`$. A vertex is counted by $`pN(L)`$ exactly when it is a support with exactly one leaf neighbor. Consequently $`|S_{\ge2}|=|S|-pN(A)`$, and the general bound for $`k=2`$ gives the conjecture.

## Sharpness

For every positive $`k`$, take a star $`K_{1,r}`$ with $`r\ge\max(k,3)`$. Its center is the sole vertex in $`S_{\ge k}`$, and all $`r=n-1`$ leaves form an independent set. Thus equality holds in the general bound for infinitely many orders (for $`k=2`$, also in the original bound). For examples with many counted supports, take a path of $`t\ge2`$ base vertices and attach exactly $`k`$ private leaves to every base vertex. The $`t`$ base vertices are precisely the counted supports and the $`kt`$ leaves achieve $`n-t`$. These tree shapes are special cases of established extremal families studied by [Blidia, Chellali, Favaron and Meddah (2007)](https://doi.org/10.1016/j.disc.2006.11.007); the examples are not claimed as new.

## Verification and contributions

The [verification record](VERIFICATION.md) gives the final GitHub Actions build and audit for the exact original statement and both general-domain formulations. An optional [checker](lean/tools/crosscheck446.py) verifies small graphs independently; it is not part of the proofs above. Mark Claf provided the disjoint-star sketch and general-$`k`$ extension. OpenAI models assisted with source comparison, independent mathematical review, formalization and preparation of the English and Chinese notes.
