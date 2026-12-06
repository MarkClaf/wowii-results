# Total domination and distance to leaves: a proof of WOWII 356

## Abstract

For a tree of diameter $`D`$ on at least three vertices, the average distance from a nonleaf to the nearest leaf is at most $`(\lfloor D/2\rfloor+1)/2`$. Combining this with the diameter lower bound on total domination proves Written on the Wall II 356 and establishes the sharp universal coefficient 2. The full conjecture and the coefficient-2 inequality are checked in Lean 4.

## Statement and prior work

Let $`T`$ be a finite simple tree on at least three vertices. Let $`C`$ be its set of centers and $`L`$ its set of degree-one vertices. Write $`d(v,L)=\min_{\ell\in L}d(v,\ell)`$ and let $`\mu`$ be the mean of these distances over $`v\notin L`$. In the notation of the original catalogue entry [1], $`\mu=\mathop{\mathrm{dist}}_{\mathrm{avg}}(L)`$: glossary definition 109 averages only the strictly positive distances to the set. It does not average over pairs with a leaf. The total domination number $`\gamma_t(T)`$ is the minimum size of a vertex set that contains a neighbor of every vertex, including each of its own members.

**Theorem.** If $`D`$ is the diameter and $`h=\lfloor D/2\rfloor`$, then

```math
|C|\mu\ \le\ 2\mu\ \le\ h+1\ \le\ \gamma_t(T).
```

The first and last expressions are those of WOWII 356. The total-domination bound on the right is known: the earlier bound of DeLaViña, Liu, Pepper, Waller and West in terms of the eccentricity of the center set gives $`h+1`$ on trees [2, 3]. We give a direct argument for it below. The live official comment on entry 356 listed no proof at our last check; targeted literature and formalization searches did not locate an earlier exact proof of the full statement. This does not establish priority or official acceptance.

## Diameter lower bound

A longest path has $`D+1`$ vertices. A vertex on this path has at most two neighbors on it, since a chord would create a cycle. A vertex outside the path has at most one neighbor on it, since two would also create a cycle. Consequently any total dominating set of size $`s`$ covers at most $`2s`$ vertices on this path. Thus $`\gamma_t(T)\ge\lceil(D+1)/2\rceil=h+1`$.

## Upper bound on the average leaf distance

Fix a diametral path from $`a`$ to $`b`$. For any vertex $`x`$, let the unique path from it to a first meet the diametral path at $`w`$. The distance from $`x`$ to any point of the path is the sum of the distances via $`w`$, by uniqueness of paths in a tree. If $`t=d(a,w)`$ and $`q=d(x,w)`$, maximality of $`D`$ gives $`q\le\min(t,D-t)`$.

This also gives the center and depth facts used below. For two vertices whose projections have coordinates $`t\le t'`$, a walk through their projections has length at most the sum of their offsets plus $`t'-t`$. The second offset is at most $`D-t'`$, so that length is at most the first vertex's distance to $`b`$. For $`t\ge t'`$ the symmetric bound is its distance to $`a`$. Hence the eccentricity of any $`x`$ is $`\max(d(x,a),d(x,b))`$. In particular the center is exactly the one midpoint at coordinate $`h`$ when $`D=2h`$, or the two adjacent midpoints at coordinates $`h,h+1`$ when $`D=2h+1`$. Indeed, attaining the minimum of $`\max(q+t,q+D-t)`$ requires $`q=0`$ and a midpoint coordinate. The distance to the closer midpoint is at most $`h`$: for $`t\le h`$ use $`q+h-t\le h`$; for $`t\ge D-h`$ use $`q+t-(D-h)\le h`$. There is no integer coordinate between $`h`$ and $`D-h`$.

Root at the center in the one-center case. In the two-center case delete the central edge and root its two components at the corresponding endpoints. In either case the root components have depth at most $`h`$. Every original nonleaf has a child: a nonroot nonleaf has only one parent, and each midpoint root has at least one outward neighbor on the diametral path because the tree has at least three vertices.

Choose one child of every nonleaf. These chosen edges are disjoint downward chains, since each vertex has at most one incoming chosen edge, and each nonleaf has exactly one outgoing chosen edge. Each chain ends in an original leaf. A chain with $`k`$ nonleaves has $`k`$ edges, hence $`k\le h`$. Using its terminal leaf as a candidate nearest leaf, the contribution of those nonleaves to the sum of $`d(v,L)`$ is at most

```math
1+2+\cdots+k=\frac{k(k+1)}2\le\frac{k(h+1)}2.
```

Summing over the chains gives $`2\mu\le h+1`$. Since $`|C|\le2`$ and $`\mu\ge0`$, this completes the theorem.

## Equivalent telescoping argument and sharpness

An equivalent calculation, used in the Lean proof, sets $`k(v)`$ to the number of chosen-child steps from $`v`$ to its chain's terminal leaf. Thus $`0\le k(v)\le h`$, and for a nonleaf $`v`$, $`k(\mathrm{child}(v))=k(v)-1`$. With $`f(k)=k(k-h)`$, the identity $`f(k)-f(k-1)=2k-(h+1)`$ telescopes on each chain to $`f(k_{\rm start})-f(0)\le0`$. Since $`d(v,L)\le k(v)`$, the same upper bound follows. The chain rank is not assumed to be the nearest-leaf distance.

Let $`T=P_{4k}`$ for $`k\ge1`$. The diameter bound gives $`\gamma_t(T)\ge2k`$. In each consecutive block of four vertices, take the two middle vertices; together they totally dominate $`T`$, giving $`\gamma_t(T)=2k`$. The nonleaf distances to the nearest leaf take each value $`1,\ldots,2k-1`$ twice, so $`\mu=k`$. Also $`|C|=2`$. Thus the coefficient 2 cannot be increased, and this family attains equality in the original conjecture as well.

## Verification and contributions

The [verification record](VERIFICATION.md) records the final GitHub Actions audit and reproduction commands. The factor-2 theorem and original proposition are in Lean; the equality family above is a separate mathematical proof. An optional [cross-check](lean/tools/crosscheck356.py) enumerates all 18,247 labeled trees of orders 3–7 by Prüfer sequences and checks all total dominating subsets using integer arithmetic; it is corroboration, not a premise.

Mark Claf supplied the diameter-and-chain proof sketch and directed verification and release. OpenAI models assisted with developing the complete argument, independent mathematical review, formalization, and preparation of both notes.

## References

1. E. DeLaViña, [*Written on the Wall II: Conjectures of Graffiti.pc*, entry 356](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/conjectures.json), and [official glossary, definition 109](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/definitions.json), University of Houston–Downtown.
2. E. DeLaViña, Q. Liu, R. Pepper, B. Waller and D. B. West, [*Some conjectures of Graffiti.pc on total domination*](https://www.uhd.edu/documents/academics/sciences/total-dom-2007.pdf).
3. E. DeLaViña, C. E. Larson, R. Pepper and B. Waller, [*Graffiti.pc on the total domination number of a tree*, Theorem 3](https://www.uhd.edu/documents/academics/sciences/boca2009-dlpw.pdf#page=5), *Congressus Numerantium* 195 (2009), 5–18.

## Literature-check update

[Argon Lab](https://extremal-combinatorics-lab-650ebf.gitlab.io/) lists the same target under definition 109. Its displayed layer monotonicity is false: form a tree from three paths of edge lengths 1, 4 and 4 joined at one endpoint. There are three vertices at distance one from the nearest leaf and four at distance two. This does not refute the conjecture; the proof here does not rely on that step.
