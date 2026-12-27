# WOWII 369: two formal counterexamples and an independent minimum-order certificate

## Abstract

Two trees of orders 31 and 29 refute the conjecture: both have total domination number 6 and predicted lower bound 7. Lean verifies both witnesses. A separate degree-sequence certificate excludes every smaller order, independently corroborating the previously reported minimum order of 29.

## Statement

[UHD entry 369](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/conjectures.json) conjectures that a tree of order $`n>2`$ has $`\gamma_t(T)\ge dd_{\rm mode}(T)+(n\bmod2)k`$. Under [definitions 45, 94, and 110](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/definitions.json), $`dd_{\rm mode}`$ counts the distinct degrees that attain maximum frequency; every vertex, even a selected one, must have a neighbor in a total dominating set; and $`k`$ counts Havel–Hakimi reductions through the first resulting degree list containing zero.

## Two witnesses on one skeleton

Begin with the path $`x_1x_2x_3`$. Attach the path $`x_i-y_i-z_i`$ to each $`x_i`$. For the 31-vertex witness attach three leaves to each $`y_i`$, four to each $`z_i`$, and one extra to $`z_1`$. For the 29-vertex witness delete one of the leaves at $`y_1`$ and one at $`z_1`$. In each tree the leaves force the six vertices $`y_i,z_i`$ into every total dominating set. These six vertices totally dominate the tree by themselves: each $`y_i,z_i`$ pair dominates its members, every $`x_i`$ sees $`y_i`$, and every leaf sees its support. Hence $`\gamma_t=6`$ in both trees.

There are nine vertices before the leaves are attached. In the larger tree the number of leaves is $`3\cdot3+3\cdot4+1=22`$. The degrees of $`x_1,x_2,x_3`$ are $`2,3,2`$; each $`y_i`$ has degree five, as do $`z_2,z_3`$, while $`z_1`$ has degree six. Removing the two specified leaves changes only the support degrees $`d(y_1):5\to4`$ and $`d(z_1):6\to5`$ among the remaining vertices.

The following lists use exponents for multiplicity. Each step deletes the largest degree, subtracts one from that many remaining largest entries, and sorts again. For example, the first reduction on the larger tree deletes the 6, decreases the five 5s to 4s and decreases the 3 to a 2.

| Step | 31 vertices | 29 vertices |
| --- | --- | --- |
| 0 | $`6,5^5,3,2^2,1^{22}`$ | $`5^5,4,3,2^2,1^{20}`$ |
| 1 | $`4^5,2^3,1^{22}`$ | $`4^4,3^2,2^2,1^{20}`$ |
| 2 | $`3^4,2^3,1^{22}`$ | $`3^4,2^3,1^{20}`$ |
| 3 | $`2^6,1^{22}`$ | $`2^6,1^{20}`$ |
| 4 | $`2^3,1^{24}`$ | $`2^3,1^{22}`$ |
| 5 | $`1^{26}`$ | $`1^{24}`$ |
| 6 | $`1^{24},0`$ | $`1^{22},0`$ |

In each case degree 1 is the unique mode; the first zero occurs in step 6. Both orders are odd, so the conjecture would require $`6\ge1+6=7`$.

## Independent minimum-order certificate

In an $`n`$-vertex tree all degrees are positive, and their sum is $`2(n-1)`$. Subtract one from each degree. The resulting entries are nonnegative and sum to $`2(n-1)-n=n-2`$. Dropping zeros therefore gives a partition of $`n-2`$. Conversely, adding one to each part and appending ones to reach $`n`$ entries recovers the list. This enumeration covers every tree degree list, and both $`dd_{\rm mode}`$ and $`k`$ depend only on that list.

Let $`s=dd_{\rm mode}+(n\bmod 2)k-1`$. A counterexample must admit a total dominating set $`D`$ with $`|D|\le s`$, since the conjectured lower bound is integral. A singleton cannot totally dominate, so $`s\ge2`$. Counting incidences of the open neighborhoods of $`D`$ yields the second necessary condition

```math
n\le \sum_{v\in D}\deg(v)\le\text{sum of the }s\text{ largest degrees}.
```

The [standalone Python certificate](lean/tools/minimality369.py) generates all 11,731 partitions for $`3\le n\le28`$. After these necessary tests only the following remain:

| $`n`$ | Degree list | $`s`$ | Sum of $`s`$ largest |
| ---: | --- | ---: | ---: |
| 7 | $`3,2^3,1^3`$ | 3 | 7 |
| 13 | $`3^3,2^5,1^5`$ | 5 | 13 |

For both lists the last column equals $`n`$. Since every degree is positive, using fewer than $`s`$ vertices would give a degree sum strictly below $`n`$. Thus $`|D|=s`$. Equality in the cover count also gives

```math
n=\sum_{v\in D}\deg(v)=\sum_{u\in V(T)}|N_T(u)\cap D|.
```

The last sum has $`n`$ positive integer terms, so each is one. In particular every vertex in $`D`$ has exactly one neighbor in $`D`$. The induced graph $`T[D]`$ is a disjoint union of edges, forcing $`|D|`$ to be even. Both surviving values of $`s`$ are odd, a contradiction. Together with the 29-vertex witness, this proves the minimum order computationally. This finite-exhaustion argument is not a Lean verification claim.

## Prior work and credit

[Argon Lab](https://extremal-combinatorics-lab-650ebf.gitlab.io/) publicly reported a different 29-vertex caterpillar and the same minimum-order conclusion. Its tree has 19 leaves; the reduced tree above has 20. We give an independent degree-sequence certificate, not a priority claim. Mark Claf proposed the 31-vertex construction, inspired by Pepper and Waller's counterexample to the related #368. AI assisted in checking the proofs, finding the reduction, constructing the certificate, and formalizing and preparing this note. The [audit record](VERIFICATION.md) describes exactly which claims Lean checked.

## Catalogue and literature update (27 December 2026 UTC)

The [official catalogue](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html) closed #369 as a counterexample on 12 December 2026, recording Jiaxiang Du's 29-vertex tree. Its 23 December update also credits Mark Claf's independent computer-assisted minimum-order corroboration of Gemini 4 Argon's previously reported result, citing this write-up. The minimum-order argument remains a separate computational certificate, not a Lean target or a claim of priority.
