# Written on the Wall II 260: a total-domination and maximum-leaf bound

**Mark Claf.** The argument was supplied by Mark Claf. OpenAI's AI assistant independently checked it, prepared the bilingual exposition, and performed the Lean formalization and verification work.

## Abstract

We prove Written on the Wall II Conjecture 260: the product of the total domination number and the maximum leaf count of a spanning tree is at least twice the size of the external neighborhood of the maximum-eccentricity vertices. For graphs admitting a spanning tree with at least three leaves, the same bound holds for every vertex set.

## Statement and notation

Let $`G`$ be a finite simple connected graph on $`n\ge2`$ vertices. Let $`k=\gamma_t(G)`$ be the least size of a set such that every vertex, including the selected vertices, has a neighbor in the set. Write $`L=L_s(G)`$ for the maximum leaf count over spanning trees. Let $`B`$ contain all vertices of maximum eccentricity (the peripheral vertices). The [official statement of Conjecture 260](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html) is equivalent to

```math
2\lvert N(B)\setminus B\rvert\le kL.
```

Here $`N(X)`$ is the union of open vertex neighborhoods; the set difference removes all of $`X`$. The official fractional form is equivalent because $`L\ge2`$.

## Proof

A star at a maximum-degree vertex extends to a spanning tree by adding one new vertex at a time through an edge of the connected graph. At each step one new leaf is gained and at most one leaf is lost, so $`\Delta(G)\le L`$. The two-vertex case also satisfies this bound.

Choose a minimum total dominating set $`D`$, and let $`c`$ count the components of $`G[D]`$. No component is a singleton, so $`2c\le k`$. Take a spanning tree in each such component and attach every vertex outside $`D`$ by a single edge to one of its neighbors in $`D`$. Each attachment adds a leaf to just one tree, so the resulting spanning forest still has $`c`$ components and all $`n-k`$ vertices outside $`D`$ are leaves.

As long as two or more components remain, connectivity of $`G`$ supplies an edge between distinct components. Adding it creates no cycle and reduces the component count by one. Only its two endpoints change degree, so at most two of the original $`n-k`$ leaves cease to be leaves. After $`c-1`$ such joins, the resulting spanning tree has at least $`n-k-2(c-1)`$ leaves. By maximality of $`L`$ this number is at most $`L`$. Rearranging and then using $`2c\le k`$ gives

```math
n\le L+k+2(c-1),\qquad n+2\le L+2k.
```

Assume $`L\ge3`$. For any vertex set $`X`$, put $`x=|X|`$ and $`Y=N(X)\setminus X`$. If $`x\le c`$, count edges from $`X`$ to $`Y`$. Every vertex of $`Y`$ occurs on at least one such edge, and each vertex of $`X`$ occurs on at most $`\Delta(G)`$. Thus $`|Y|\le x\Delta(G)\le cL\le kL/2`$.

If $`x\ge c+1`$, use instead that $`Y`$ is disjoint from $`X`$. Subtracting at least $`c+1`$ from the first bound on $`n`$ and using $`c\le k/2`$ gives

```math
|Y|\le n-x\le L+k+c-3\le L+3k/2-3\le kL/2.
```

The final inequality follows because the difference is $`(k/2-1)(L-3)\ge0`$, as $`k\ge2`$. This proves the strengthening; in particular, take $`X=B`$.

If $`L=2`$, then $`\Delta(G)\le2`$. A cycle, if present, uses both incident edges at each of its vertices and hence exhausts the connected graph. In the absence of a cycle, $`G`$ is a tree of maximum degree at most two, hence a path. In a cycle, $`B=V(G)`$ and its external neighborhood is empty. On a path, only the two endpoints attain distance $`n-1`$ from another vertex. Each has one neighbor; the neighbors coincide when $`n=3`$ and belong to $`B`$ itself when $`n=2`$. Consequently $`|N(B)\setminus B|\le2`$ in either case. Since $`kL\ge4`$, this proves the remaining case.

## Verification and prior work

The joint [Lean source and verification record](VERIFICATION.md) contain three separate, exact declarations: 259, 260 and the arbitrary-set strengthening. Lean derives the forest estimate through the equivalent connected-dominating-set construction: a tree on the component quotient uses at most two endpoints per joining edge; the resulting connected dominating set is then converted into a spanning tree. This proof reuses the audited leaf-attachment construction from [182](../182/en.md).

An earlier resolution claim is listed by [Argon Lab](https://extremal-combinatorics-lab-650ebf.gitlab.io/). We did not locate a complete earlier proof matching this statement in the sources checked. This write-up makes no priority claim. See the [official catalogue](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html) and the [joint verification record](VERIFICATION.md) for the source statement and reproducible build.

[中文](zh.md) · [License scope](../LICENSES.md)
