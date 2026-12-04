# WOWII 305: a complement-neighborhood bound with two scope conventions

## Abstract

The inequality holds for all connected noncomplete graphs of order greater than two, which is the domain on which the stated maximum is defined. If the maximum over an empty set is instead assigned zero, the printed unrestricted statement is false on $`K_3`$. For diameter two we prove a stronger bound. All of these conclusions, including the classical lemma used in the proof, have been checked in Lean.

## Statement and domain

[UHD conjecture 305](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html) asks whether $`\gamma_t(G)\le\lceil2M/3\rceil`$, where $`M`$ is the maximum of $`|N_{\overline G}(x)\cup N_{\overline G}(y)|`$ over edges $`xy`$ of the complement. The printed hypothesis is connected and $`n>2`$; it does not explicitly exclude complete graphs. On a complete graph the indexing set is empty. The usual maximum is undefined; under the value-zero convention the claim would require a total dominating set of size zero, but $`\gamma_t(K_3)=2`$.

## Proof on the defined domain

For any nonedge $`xy`$, the complement-neighborhood union has size $`n-|N_G(x)\cap N_G(y)|`$. Thus $`c=n-M`$ is the minimum common-neighbor count among nonedges. When $`c=0`$, $`M=n`$, and the classical upper bound of [Cockayne, Dawes and Hedetniemi (1980)](https://doi.org/10.1002/net.3230100304), $`\gamma_t(G)\le\lfloor2n/3\rfloor`$, suffices.

When $`c\ge1`$, fix any nonuniversal vertex $`v`$ of degree $`d`$, and write $`B=V(G)\setminus N_G[v]`$. Remove any $`c-1`$ vertices from $`N_G(v)`$, leaving $`R`$. Each $`x\in B`$ still has a common neighbor with $`v`$ in $`R`$. Choose one for each $`x`$ and call their image $`A`$. It is nonempty and satisfies

```math
|A|\le\min(d-c+1,n-1-d)\le\left\lfloor M/2\right\rfloor.
```

The set $`A\cup\{v\}`$ is total dominating: $`v`$ covers $`N_G(v)`$, and $`A`$ covers $`v`$ and $`B`$. Since $`M\ge2`$, $`1+\lfloor M/2\rfloor\le\lceil2M/3\rceil`$. The case $`c\ge1`$ is exactly diameter two among the connected noncomplete graphs, proving the stronger bound there.

### The classical lemma used here

The Lean proof also derives the classical bound, adapting [Bickle's proof (Theorem 7.52)](https://www.ams.org/bookstore/pspdf/amstext-43-prev.pdf#page=49). Take a spanning tree and root it at a leaf. Keep two distance classes modulo three, omitting a largest one. Every nonleaf has a parent and a child in distinct other classes. Replace a kept leaf by its support if that support is omitted. This does not increase the size and ensures every leaf is covered. A kept nonleaf has a kept neighbor before the replacements, and none of its own leaf neighbors is removed. An omitted nonleaf has a nonleaf neighbor, unless the tree is a star: if every neighbor were a leaf, connectedness would make it a star. That nonleaf neighbor lies in a different class and remains kept. A star is covered by its center and one leaf. The resulting set has at most $`\lfloor2n/3\rfloor`$ vertices and remains total dominating in the ambient graph.

## Sharpness, scope and prior work

For the overall defined domain the coefficient $`2/3`$ is sharp: attach a path of length two to each vertex of a connected graph of order $`k\ge2`$. Each outer leaf forces its support, and each support requires a neighbor in a separate original-vertex/leaf pair. Thus the total domination number is exactly $`2k`$ (choose all original vertices and all supports). Two distinct outer leaves have no common neighbor, so $`M=n=3k`$. This family does not have diameter two. The stronger bound does attain equality in diameter two, for example on $`P_3`$ and $`C_5`$; we make no asymptotic sharpness claim within that class.

[Argon Lab's public overview](https://extremal-combinatorics-lab-650ebf.gitlab.io/) already lists the original as proved and provides finite checks. We do not claim priority. Mark Claf provided the proof outline; AI assisted with source checks, formalization, and exposition. The [verification record](VERIFICATION.md) distinguishes the four formal targets and the sharpness arguments given only in prose.
