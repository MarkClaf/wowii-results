# Average eccentricity, maximum transmission, and well-total-domination: a proof of Written on the Wall II 321

## Abstract

A finite connected graph whose maximum transmission is at most three times its mean eccentricity has at most six vertices. We prove that every graph satisfying the hypothesis is well totally dominated. We give a structural proof, an alternative derivation of the order bound, and an exhaustive computational proof after that bound. The full original statement is verified in Lean 4.

## 1. Statement and context

Let $`G`$ be a finite simple connected graph of order $`n>1`$, with graph distance $`d`$. Write $`e(v)=\max_w d(v,w)`$, $`\bar e=n^{-1}\sum_v e(v)`$, and $`M=\max_v \sum_w d(v,w)`$. The maximum of the eccentricities is the diameter $`D`$. A set $`S`$ **totally dominates** $`G`$ if each vertex, including each member of $`S`$, has a neighbor in $`S`$. The graph is **well totally dominated** if every inclusion-minimal total dominating set has minimum cardinality.

**Theorem (WOWII 321).** If $`M\leq 3\bar e`$, then $`G`$ is well totally dominated.

DeLaVina's catalogue records the conjecture on 4 March 2007 [1]. For the background on total domination see [2]. On 3 December 2026 UTC, the official entry was still marked Open and listed no submitted solution. Targeted searches by identifier and statement, including Formal Conjectures issues and pull requests, did not locate a matching public result. This is not a claim of priority or catalogue acceptance.

## 2. Two reductions to at most six vertices

Choose vertices $`a,b`$ at distance $`D`$. For every $`x`$, the triangle inequality gives $`d(a,x)+d(b,x)\geq D`$. Summing over $`x`$ gives $`2M\geq nD`$. The premise gives $`M\leq3\bar e\leq3D`$. As $`D>0`$, we obtain $`n\leq6`$.

Alternatively, for each $`v`$ take a farthest vertex $`w`$. The same triangle inequality, summed over all vertices, gives $`n e(v)\leq 2M`$. Averaging gives $`n\bar e\leq2M\leq6\bar e`$, and $`\bar e>0`$.

## 3. Structural proof

A total dominating set $`S`$ is inclusion-minimal exactly when for each $`s\in S`$ there is a vertex $`x`$ whose open neighborhood intersects $`S`$ in exactly $`\{s\}`$. Indeed, deleting $`s`$ leaves precisely such a vertex undominated if and only if one exists. Distinct members of $`S`$ require distinct witnesses.

**Orders two through four.** A total dominating set has at least two vertices. An inclusion-minimal set of size three would induce a triangle or a three-vertex path, since its induced graph has no isolated vertex. The triangle needs three witnesses outside the set. In the path both ends need witnesses outside the set, since their common middle neighbor cannot witness either end. There are not enough outside vertices in either case. For order four the whole vertex set is not minimal: the center and a leaf of a spanning star, or the middle pair of a spanning four-vertex path, totally dominate that tree and thus also the graph. Every spanning tree of order four is of one of these forms.

**Order five.** Diameter one gives $`M=4>3\bar e=3`$. At diameter four a shortest path spans the graph and no chord is possible, so the graph is $`P_5`$, with $`M=10>48/5=3\bar e`$. At diameter three take a geodesic $`a-b-c-d`$ and write $`x`$ for the remaining vertex. If $`d(b,x)>2`$, then $`x`$ cannot be adjacent to $`a,b,c`$, and connectedness forces its only neighbor to be $`d`$. This implies $`d(a,x)=4`$, a contradiction. The symmetric argument applies to $`c`$. Thus $`\sum_v e(v)\leq13`$, whereas the diameter-pair bound gives $`M\geq8`$, contradicting $`M\leq 39/5`$.

Hence the diameter is two. For each vertex the transmission is $`8-\deg(v)`$, so $`M=8-\delta`$, where $`\delta`$ is the minimum degree. The hypothesis yields $`\delta\geq2`$. If there is a universal vertex, its eccentricity is one and $`\bar e<2`$, so the integer $`M\leq5`$ and $`\delta\geq3`$.

A minimal total dominating triple cannot induce a triangle: there are only two outside witnesses. If it induces a path, its two end witnesses must be the two outside vertices. Each outside vertex is adjacent to just its corresponding end inside the set; minimum degree two forces the outside vertices to be adjacent to each other. The resulting graph is exactly $`C_5`$. A minimal set of four would require four distinct witnesses. By minimum degree two, each witness must have a neighbor outside the set. The only outside vertex cannot witness itself by having such a neighbor; it must therefore be adjacent to all four witnesses. This makes it universal, implying minimum degree three. But a witness has one neighbor inside the set and at most one outside, a contradiction. The whole five-vertex set cannot be minimal either, since degree is at least two. Finally, $`C_5`$ has no total dominating pair: two open neighborhoods have union of size at most four. Thus all its minimal sets have size three; in every other qualifying graph of order five they have size two.

**Order six.** Equality throughout the order bound forces $`M=3D`$ and $`e(v)=D`$ for all $`v`$. Taking any vertex and a farthest vertex as a diametral pair also forces both transmissions to equal $`M`$, and forces $`d(a,x)+d(x,b)=D`$ for every $`x`$ for that pair $`a,b`$.

Partition the graph into distance layers from $`a`$ for one such pair. If the interior layer $`i\in\{1,\ldots,D-1\}`$ consisted of a single vertex $`x`$, every geodesic from $`a`$ to $`b`$ would pass through $`x`$. Every vertex $`y`$ lies on some such geodesic, so $`d(x,y)=|i-d(a,y)|`$. This would give $`e(x)=\max(i,D-i)<D`$, impossible. Hence the interior layers each have at least two vertices, and $`6\geq2D`$. Diameter one is excluded by $`M=3D`$, since $`K_6`$ has $`M=5`$. For diameter three, applying the same argument with each vertex as the root gives layer sizes $`1,2,2,1`$; every vertex has degree two, and connectedness gives $`C_6`$. For diameter two the row sum is $`10-\deg(v)=M=6`$, so every vertex has degree four. The complement is a perfect matching, yielding $`K_{2,2,2}`$.

In $`K_{2,2,2}`$, every edge is a total dominating set and every total dominating set contains an edge, so the minimal size is always two. In $`C_6`$, a pair covers at most four vertices; a total dominating triple would induce a three-vertex path, whose middle vertex's antipode would be undominated. Four consecutive vertices totally dominate, and every set of at least five vertices contains four consecutive vertices. Thus all minimal sets have size four. This completes the proof.

## 4. Exhaustive proof of the finite part

After either reduction in §2, the graph is isomorphic to one with vertex labels $`0,\ldots,n-1`$ for $`2\leq n\leq6`$. Enumerate all masks on unordered pairs of distinct labels. For each connected graph, compute shortest path distances by both BFS and Floyd–Warshall and compare the results. Test the premise as the integer inequality $`nM\leq3\sum_v e(v)`$. For each qualifying graph, test all vertex subsets for total domination and check minimality in two ways: by one-vertex deletion and by the open-neighbor witness criterion. Single deletions suffice because total domination is preserved under taking supersets. Each qualifying graph has exactly one size of minimal total dominating set.

| Order | Connected labeled graphs | Qualifying graphs | Minimal sizes among the qualifying graphs |
| ---: | ---: | ---: | --- |
| 2 | 1 | 1 | 2 |
| 3 | 4 | 4 | 2 |
| 4 | 38 | 38 | 2 |
| 5 | 728 | 127 | 115 of size 2; 12 of size 3 |
| 6 | 26,704 | 75 | 15 of size 2; 60 of size 4 |

The checker is [included](lean/tools/verify321.py), uses Python 3 with no third-party dependencies, and can be run as `python3 lean/tools/verify321.py` from this directory. This is an exhaustive proof after a proved reduction, not a search up to an arbitrary cutoff. The Python checker is independent of the Lean audit.

## 5. Lean verification, conclusion, and contributions

The pinned Lean proof uses the diameter bound, kernel evaluation of the cases through order four, the private-neighbor argument for order five, and equal transmission plus layer counts for order six. At order six it proves the needed total-domination facts directly from connected degree-two or degree-four regularity, rather than assuming a graph classification. The final GitHub Actions run compiled the complete proof and passed the exact-statement, module-coverage, and transitive axiom audit. See the [verification record](VERIFICATION.md) for the checked revision and replay commands. Thus the original inequality is sufficient for well-total-domination for its full stated domain.

**Contributions.** Mark Claf supplied a diameter-endpoint proof sketch and directed the investigation and release. OpenAI models assisted with proof development, independent checking, enumeration, Lean formalization, and preparation of the English and Chinese notes. The release does not claim sole authorship or priority.

## References

1. E. DeLaVina, [*Written on the Wall II: Conjectures of Graffiti.pc*, conjecture 321](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html), University of Houston–Downtown.
2. E. J. Cockayne, R. M. Dawes, and S. T. Hedetniemi, [“Total domination in graphs,”](https://doi.org/10.1002/net.3230100304) *Networks* 10 (1980), 211–219.

## Literature-check update

[Argon Lab](https://extremal-combinatorics-lab-650ebf.gitlab.io/) also reports a finite-order reduction for 321 (to at most seven vertices). The material inspected did not include a completed verification of the well-total-domination conclusion after that reduction. This note does not claim priority.
