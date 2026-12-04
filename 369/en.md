# WOWII 369: two formal counterexamples and an independent minimum-order certificate

## Abstract

Two trees of orders 31 and 29 refute the conjecture: both have total domination number 6 and predicted lower bound 7. Lean verifies both witnesses. A separate degree-sequence certificate excludes every smaller order, independently corroborating the previously reported minimum order of 29.

## Statement

[UHD entry 369](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/conjectures.json) conjectures that a tree of order $`n>2`$ has $`\gamma_t(T)\ge dd_{\rm mode}(T)+(n\bmod2)k`$. Under [definitions 45, 94, and 110](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/definitions.json), $`dd_{\rm mode}`$ counts the distinct degrees that attain maximum frequency; every vertex, even a selected one, must have a neighbor in a total dominating set; and $`k`$ counts Havel–Hakimi reductions through the first resulting degree list containing zero.

## Two witnesses on one skeleton

Begin with the path $`x_1x_2x_3`$. Attach the path $`x_i-y_i-z_i`$ to each $`x_i`$. For the 31-vertex witness attach three leaves to each $`y_i`$, four to each $`z_i`$, and one extra to $`z_1`$. For the 29-vertex witness delete one of the leaves at $`y_1`$ and one at $`z_1`$. In each tree the leaves force the six vertices $`y_i,z_i`$ into every total dominating set. These six vertices totally dominate the tree by themselves: each $`y_i,z_i`$ pair dominates its members, every $`x_i`$ sees $`y_i`$, and every leaf sees its support. Hence $`\gamma_t=6`$ in both trees.

The following lists use exponents for multiplicity. Each step deletes the largest degree, subtracts one from that many remaining largest entries, and sorts again.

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

In an $`n`$-vertex tree, the degrees are positive, and their sum is $`2(n-1)`$. Its sorted degree list therefore appears when one partitions $`n-2`$ into positive parts, adds one to each part and appends enough ones to produce $`n`$ entries. Let $`s=dd_{\rm mode}+(n\bmod 2)k-1`$. A counterexample would have a total dominating set $`D`$ of size at most $`s`$, so $`s\ge2`$. Since the open neighborhoods of $`D`$ cover all vertices,

```math
n\le \sum_{v\in D}\deg(v)\le\text{sum of the }s\text{ largest degrees}.
```

The [standalone Python certificate](lean/tools/minimality369.py) generates all 11,731 partitions for $`3\le n\le28`$. After these necessary tests only the following remain:

| $`n`$ | Degree list | $`s`$ | Sum of $`s`$ largest |
| ---: | --- | ---: | ---: |
| 7 | $`3,2^3,1^3`$ | 3 | 7 |
| 13 | $`3^3,2^5,1^5`$ | 5 | 13 |

All degrees are positive and the sum in the last column equals $`n`$, so in either case $`|D|=s`$. Equality in the neighborhood-cover count means every vertex has exactly one neighbor in $`D`$. In particular $`T[D]`$ is 1-regular, forcing $`|D|`$ even, contradiction. Together with the 29-vertex witness, this proves the minimum order computationally. This finite-exhaustion argument is not a Lean verification claim.

## Prior work and credit

[Argon Lab](https://extremal-combinatorics-lab-650ebf.gitlab.io/) publicly reported a different 29-vertex caterpillar and the same minimum-order conclusion. Its tree has 19 leaves; the reduced tree above has 20. We give an independent degree-sequence certificate, not a priority claim. Mark Claf proposed the 31-vertex construction, inspired by Pepper and Waller's counterexample to the related #368. AI assisted in checking the proofs, finding the reduction, constructing the certificate, and formalizing and preparing this note. The [audit record](VERIFICATION.md) describes exactly which claims Lean checked.
