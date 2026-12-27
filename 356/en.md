# Total domination and distance to leaves: a proof of WOWII 356

## Abstract

For a tree of diameter $`D`$ on at least three vertices, the average distance from a nonleaf to the nearest leaf is at most $`(\lfloor D/2\rfloor+1)/2`$. Combining this with the diameter lower bound on total domination proves Written on the Wall II 356 and establishes the sharp universal coefficient 2. The full conjecture and the coefficient-2 inequality are checked in Lean 4.

## Statement and prior work

Let $`T`$ be a finite simple tree on at least three vertices. Let $`C`$ be its set of centers and $`L`$ its set of degree-one vertices. Write $`d(v,L)=\min_{\ell\in L}d(v,\ell)`$ and let $`\mu`$ be the mean of these distances over $`v\notin L`$. In the notation of the original catalogue entry [1], $`\mu=\mathop{\mathrm{dist}}_{\mathrm{avg}}(L)`$: glossary definition 109 averages only the strictly positive distances to the set. It does not average over pairs with a leaf. The total domination number $`\gamma_t(T)`$ is the minimum size of a vertex set that contains a neighbor of every vertex, including each of its own members.

**Theorem.** If $`D`$ is the diameter and $`h=\lfloor D/2\rfloor`$, then

```math
|C|\mu\ \le\ 2\mu\ \le\ h+1\ \le\ \gamma_t(T).
```

The first and last expressions are those of WOWII 356. The total-domination bound on the right is known: the earlier bound of DeLaViña, Liu, Pepper, Waller and West in terms of the eccentricity of the center set gives $`h+1`$ on trees [2, 3]. We give a direct argument for it below. The live official comment on entry 356 listed no proof at our initial check; targeted literature and formalization searches did not locate an earlier exact proof of the full statement. This does not establish priority or official acceptance.

## Diameter lower bound

A longest path has $`D+1`$ vertices. A vertex on this path has at most two neighbors on it, since a chord would create a cycle. A vertex outside the path has at most one neighbor on it, since two would also create a cycle. Consequently any total dominating set of size $`s`$ covers at most $`2s`$ vertices on this path. Thus $`\gamma_t(T)\ge\lceil(D+1)/2\rceil=h+1`$.

## Upper bound on the average leaf distance

Fix a diametral path from $`a`$ to $`b`$. For a vertex $`x`$, let $`w`$ be the first point of that path encountered on the unique path from $`x`$ to $`a`$. If $`x`$ is on the diametral path, take $`w=x`$. By uniqueness of paths in a tree, the path from $`x`$ to any point of the diametral path passes through $`w`$. Set $`t=d(a,w)`$ and $`q=d(x,w)`$. Both endpoint distances are bounded by the diameter:

```math
q+t=d(x,a)\le D,\qquad q+D-t=d(x,b)\le D.
```

These two inequalities give $`q\le\min(t,D-t)`$.

For another vertex $`y`$, denote its corresponding coordinates by $`t',q'`$. If $`t\le t'`$, the walk through the two projection points gives

```math
d(x,y)\le q+(t'-t)+q'\le q+(t'-t)+(D-t')=d(x,b).
```

If $`t\ge t'`$, use $`q'\le t'`$ to get $`d(x,y)\le q+(t-t')+q'\le d(x,a)`$. Thus one of $`a,b`$ is farthest from $`x`$, and its eccentricity is $`q+\max(t,D-t)`$.

This expression is minimized precisely when $`q=0`$ and $`t`$ is a midpoint coordinate. The center set therefore consists of the single position $`h`$ when $`D=2h`$, or the adjacent positions $`h,h+1`$ when $`D=2h+1`$. Every vertex lies within distance $`h`$ of the nearer center: for $`t\le h`$ use $`q+h-t\le h`$, and for $`t\ge D-h`$ use $`q+t-(D-h)\le h`$. There is no integer position strictly between $`h`$ and $`D-h`$.

Root at the center in the one-center case. In the two-center case delete the central edge and root its two components at the corresponding endpoints. In either case the root components have depth at most $`h`$. Every original nonleaf has a child: a nonroot nonleaf has only one parent, and each midpoint root has at least one outward neighbor on the diametral path because the tree has at least three vertices.

Choose one child of every nonleaf. These chosen edges are disjoint downward chains, since each vertex has at most one incoming chosen edge, and each nonleaf has exactly one outgoing chosen edge. Each chain ends in an original leaf. A chain with $`k`$ nonleaves has $`k`$ edges, hence $`k\le h`$. Using its terminal leaf as a candidate nearest leaf, the contribution of those nonleaves to the sum of $`d(v,L)`$ is at most

```math
1+2+\cdots+k=\frac{k(k+1)}2\le\frac{k(h+1)}2.
```

Let $`u=|V(T)\setminus L|`$. Every nonleaf occurs in exactly one chain, so the numbers $`k`$ sum to $`u`$. Summing the bounds and dividing by $`u>0`$ gives

```math
2\mu=\frac{2}{u}\sum_{v\notin L}d(v,L)\le\frac{u(h+1)}{u}=h+1.
```

Since $`|C|\le2`$ and $`\mu\ge0`$, this completes the theorem.

## Equivalent telescoping argument and sharpness

An equivalent calculation, used in the Lean proof, sets $`k(v)`$ to the number of chosen-child steps from $`v`$ to its chain's terminal leaf. Thus $`0\le k(v)\le h`$, and for a nonleaf $`v`$, $`k(\mathrm{child}(v))=k(v)-1`$. With $`f(k)=k(k-h)`$, the identity $`f(k)-f(k-1)=2k-(h+1)`$ telescopes on each chain to $`f(k_{\rm start})-f(0)\le0`$. Since $`d(v,L)\le k(v)`$, the same upper bound follows. The chain rank is not assumed to be the nearest-leaf distance.

Let $`T=P_{4k}`$ with $`k\ge1`$. Then $`D=4k-1`$ and $`h=2k-1`$, so the diameter bound gives $`\gamma_t(T)\ge2k`$. Partition the path into $`k`$ successive blocks of four vertices. The two middle vertices in each block dominate one another and both ends of the block. Hence $`\gamma_t(T)=2k`$. Each distance $`1,\ldots,2k-1`$ to the nearest leaf occurs twice among the $`4k-2`$ nonleaves. Therefore

```math
\mu=\frac{2\sum_{j=1}^{2k-1}j}{4k-2}=k.
```

The diameter is odd, so $`|C|=2`$. Thus $`|C|\mu=2\mu=\gamma_t(T)`$, proving sharpness of the coefficient and equality in the original conjecture.

## Verification and contributions

The [verification record](VERIFICATION.md) records the final GitHub Actions audit and reproduction commands. The factor-2 theorem and original proposition are in Lean; the equality family above is a separate mathematical proof. An optional [cross-check](lean/tools/crosscheck356.py) enumerates all 18,247 labeled trees of orders 3–7 by Prüfer sequences and checks all total dominating subsets using integer arithmetic; it is corroboration, not a premise.

Mark Claf supplied the diameter-and-chain proof sketch and directed verification and release. OpenAI models assisted with developing the complete argument, independent mathematical review, formalization, and preparation of both notes.

## References

1. E. DeLaViña, [*Written on the Wall II: Conjectures of Graffiti.pc*, entry 356](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/conjectures.json), and [official glossary, definition 109](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/definitions.json), University of Houston–Downtown.
2. E. DeLaViña, Q. Liu, R. Pepper, B. Waller and D. B. West, [*Some conjectures of Graffiti.pc on total domination*](https://www.uhd.edu/documents/academics/sciences/total-dom-2007.pdf).
3. E. DeLaViña, C. E. Larson, R. Pepper and B. Waller, [*Graffiti.pc on the total domination number of a tree*, Theorem 3](https://www.uhd.edu/documents/academics/sciences/boca2009-dlpw.pdf#page=5), *Congressus Numerantium* 195 (2009), 5–18.

## Literature-check update

[Argon Lab](https://extremal-combinatorics-lab-650ebf.gitlab.io/) lists the same target under definition 109. Its displayed layer monotonicity is false: form a tree from three paths of edge lengths 1, 4 and 4 joined at one endpoint. There are three vertices at distance one from the nearest leaf and four at distance two. This does not refute the conjecture; the proof here does not rely on that step.

## Catalogue and literature update (27 December 2026 UTC)

[Ryan Bethencourt (15 December 2026)](https://palomar-registry.org/entry?id=PALOMAR-2026-12-15-000039&version=1) registered a complete Lean proof of the original conjecture with the coefficient-two diameter bound described in the registry; [Raidh Shaaz Waleed (25 December 2026)](https://palomar-registry.org/entry?id=PALOMAR-2026-12-25-000189&version=1) also registered a proof of the original statement. The external compared statements match the original tree domain and positive-distance average. The [official catalogue](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html) still lists Mark Claf's December 4 submission as pending review. These registration dates are not a priority determination.
