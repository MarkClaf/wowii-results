# WOWII 305: a complement-neighborhood bound with two scope conventions

## Abstract

The inequality holds for all connected noncomplete graphs of order greater than two, which is the domain on which the stated maximum is defined. If the maximum over an empty set is instead assigned zero, the printed unrestricted statement is false on $`K_3`$. For diameter two we prove a stronger bound. All of these conclusions, including the classical lemma used in the proof, have been checked in Lean.

## Statement and domain

[UHD conjecture 305](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html) asks whether $`\gamma_t(G)\le\lceil2M/3\rceil`$, where $`M`$ is the maximum of $`|N_{\overline G}(x)\cup N_{\overline G}(y)|`$ over edges $`xy`$ of the complement. The printed hypothesis is connected and $`n>2`$; it does not explicitly exclude complete graphs. On a complete graph the indexing set is empty. The usual maximum is undefined; under the value-zero convention the claim would require a total dominating set of size zero, but $`\gamma_t(K_3)=2`$.

## Proof on the defined domain

For any nonedge $`xy`$ of $`G`$, the vertices $`x,y`$ belong to one another's open neighborhoods in the complement. A third vertex lies outside the union exactly when it is adjacent to both $`x`$ and $`y`$ in $`G`$. Hence the union has size $`n-|N_G(x)\cap N_G(y)|`$. Thus $`c=n-M`$ is the minimum common-neighbor count among nonedges. When $`c=0`$, $`M=n`$, and the classical upper bound of [Cockayne, Dawes and Hedetniemi (1980)](https://doi.org/10.1002/net.3230100304), $`\gamma_t(G)\le\lfloor2n/3\rfloor`$, suffices.

For the rest of the proof take $`c\ge1`$. This is precisely the diameter-two case: every nonadjacent pair has a common neighbor, and at least one such pair exists. Fix any nonuniversal vertex $`v`$ of degree $`d`$, and put $`B=V(G)\setminus N_G[v]`$. The set $`B`$ is nonempty. For every $`x\in B`$ there are at least $`c`$ common neighbors of $`v,x`$, all in $`N_G(v)`$, so $`d\ge c`$.

Delete any $`c-1`$ vertices from $`N_G(v)`$ to obtain a set $`R`$ of size $`d-c+1`$. Every $`x\in B`$ still has a neighbor in $`R`$. Choose one for each $`x`$ and let $`A`$ be the set of chosen vertices. Then $`A`$ is nonempty, $`|A|\le |R|`$ and $`|A|\le |B|=n-1-d`$. As the two upper bounds sum to $`n-c=M`$, their minimum is at most half this sum, rounded down:

```math
|A|\le\min(d-c+1,n-1-d)\le\left\lfloor M/2\right\rfloor.
```

The set $`A\cup\{v\}`$ totally dominates: $`v`$ covers $`N_G(v)`$, including $`A`$, and $`A`$ covers $`v`$ and $`B`$. This proves the stronger bound $`\gamma_t(G)\le1+\lfloor M/2\rfloor`$. Each complement edge contributes both endpoints to its neighborhood union, so $`M\ge2`$. Since $`\lfloor M/2\rfloor<2M/3`$, the next integer $`1+\lfloor M/2\rfloor`$ is at most $`\lceil2M/3\rceil`$.

### The classical lemma used here

The Lean proof also derives the classical bound, adapting [Bickle's proof (Theorem 7.52)](https://www.ams.org/bookstore/pspdf/amstext-43-prev.pdf#page=49). It suffices to totally dominate a spanning tree, since its edges remain in the original graph. If the tree is a star, the center and a leaf suffice, and $`2\le\lfloor2n/3\rfloor`$ for $`n\ge3`$.

Otherwise root the tree at a leaf. Partition the vertices by their depths modulo three and omit a largest class. This leaves at most $`n-\lceil n/3\rceil=\lfloor2n/3\rfloor`$ vertices. For each retained leaf whose support was omitted, replace the leaf by its support. Coincident replacements only decrease the size. We verify total domination in three cases.

- Every leaf has a selected support. If the support was originally omitted, the leaf was retained because adjacent depths differ by one, so the replacement selects the support.
- A retained nonleaf has both a parent and a child because the root is a leaf. Their depths represent the two other residue classes, so at least one neighbor was retained. A nonleaf neighbor remains selected, and a leaf neighbor is not replaced because its support was retained.
- An originally omitted nonleaf has a nonleaf neighbor; otherwise it and its leaf neighbors would be the whole tree, a star. That neighbor lies in another residue class and cannot be removed by a leaf replacement.

These cases also cover supports added during the replacements.

## Sharpness, scope and prior work

For the overall defined domain the coefficient $`2/3`$ is sharp: attach a path of length two to each vertex of a connected graph of order $`k\ge2`$. Each outer leaf forces its support, and each support requires a neighbor in a separate original-vertex/leaf pair. Thus the total domination number is exactly $`2k`$ (choose all original vertices and all supports). Two distinct outer leaves have no common neighbor, so $`M=n=3k`$. This family does not have diameter two.

The diameter-two bound is attained on $`P_3`$ and $`C_5`$. In each graph every nonedge has one common neighbor, so $`M=n-1`$. An edge totally dominates $`P_3`$. In $`C_5`$ two selected vertices would have to be adjacent to dominate one another, and their open neighborhoods would miss the fifth vertex. Three consecutive vertices suffice. Thus the two total domination numbers are 2 and 3, respectively, both equal to $`1+\lfloor M/2\rfloor`$. We make no asymptotic sharpness claim within this class.

[Argon Lab's public overview](https://extremal-combinatorics-lab-650ebf.gitlab.io/) already lists the original as proved and provides finite checks. We do not claim priority. Mark Claf provided the proof outline; AI assisted with source checks, formalization, and exposition. The [verification record](VERIFICATION.md) distinguishes the four formal targets and the sharpness arguments given only in prose.
