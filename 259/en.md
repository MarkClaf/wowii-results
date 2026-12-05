# Written on the Wall II 259: a total-domination and maximum-leaf bound

**Mark Claf.** The argument was supplied by Mark Claf. OpenAI's AI assistant independently checked it, prepared the bilingual exposition, and performed the Lean formalization and verification work.

## Abstract

We prove Written on the Wall II Conjecture 259: the product of the total domination number and the maximum leaf count of a spanning tree is at least twice the size of the external neighborhood of the maximum-degree vertices. For graphs admitting a spanning tree with at least three leaves, the same bound holds for every vertex set.

## Statement and notation

Let $`G`$ be a finite simple connected graph on $`n\ge2`$ vertices. Let $`k=\gamma_t(G)`$ be the least size of a set such that every vertex, including the selected vertices, has a neighbor in the set. Write $`L=L_s(G)`$ for the maximum leaf count over spanning trees. Let $`M`$ contain all vertices of maximum degree. The [official statement of Conjecture 259](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html) is equivalent to
     
```math
2\lvert N(M)\setminus M\rvert\le kL.
```

Here $`N(X)`$ is the union of open vertex neighborhoods; the set difference removes all of $`X`$. The official fractional form is equivalent because $`L\ge2`$.

## Proof

A star at a maximum-degree vertex extends to a spanning tree by adding one new vertex at a time through an edge of the connected graph. At each step one new leaf is gained and at most one leaf is lost, so $`\Delta(G)\le L`$. The two-vertex case also satisfies this bound.

Choose a minimum total dominating set $`D`$, and let $`c`$ count the components of $`G[D]`$. No component is a singleton, so $`2c\le k`$. Take a spanning tree in each such component and attach every vertex outside $`D`$ by a single edge to one of its neighbors in $`D`$. The resulting spanning forest has $`c`$ components and at least $`n-k`$ leaves. Repeatedly join two of its components with an edge of $`G`$. After $`c-1`$ joins it is a spanning tree, and each join has destroyed at most two of the original leaves. Hence

```math
n\le L+k+2(c-1),\qquad n+2\le L+2k.
```

Assume $`L\ge3`$. For any vertex set $`X`$, put $`x=|X|`$ and $`Y=N(X)\setminus X`$. If $`x\le c`$, then $`|Y|\le x\Delta(G)\le cL\le kL/2`$. Otherwise $`x\ge c+1`$, and

```math
|Y|\le n-x\le L+k+c-3\le L+3k/2-3\le kL/2.
```

The final inequality follows because the difference is $`(k/2-1)(L-3)\ge0`$, as $`k\ge2`$. This proves the strengthening; in particular, take $`X=M`$.

If $`L=2`$, the maximum-degree bound implies that $`G`$ is a path or a cycle. In a cycle, $`M=V(G)`$ and its external neighborhood is empty. In a path, the only possible vertices outside the maximum-degree set are the two endpoints when the path has at least three vertices; for a two-vertex path the maximum-degree set is all vertices. Consequently $`|N(M)\setminus M|\le2`$ in either case. Since $`kL\ge4`$, this proves the remaining case.

## Verification and prior work

The joint [Lean source and verification record](VERIFICATION.md) contain three separate, exact declarations: 259, 260 and the arbitrary-set strengthening. Lean derives the forest estimate through the equivalent connected-dominating-set construction: a tree on the component quotient uses at most two endpoints per joining edge; the resulting connected dominating set is then converted into a spanning tree. This proof reuses the audited leaf-attachment construction from [182](../182/en.md).

An earlier resolution claim is listed by [Argon Lab](https://extremal-combinatorics-lab-650ebf.gitlab.io/). We did not locate a complete earlier proof matching this statement in the sources checked. This write-up makes no priority claim. See the [official catalogue](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html) and the [joint verification record](VERIFICATION.md) for the source statement and reproducible build.

[中文](zh.md) · [License scope](../LICENSES.md)
