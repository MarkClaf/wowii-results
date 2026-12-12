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

**Order five.** Diameter one gives $`M=4>3\bar e=3`$. At diameter four a geodesic spans the graph, and any chord would shorten it. Thus the graph is $`P_5`$, with eccentricities $`4,3,2,3,4`$ and maximum transmission $`1+2+3+4=10>48/5=3\bar e`$.

At diameter three take a geodesic $`a-b-c-d`$ and write $`x`$ for the remaining vertex. If $`d(b,x)>2`$, then $`x`$ cannot be adjacent to any of $`a,b,c`$. Connectedness forces its only neighbor to be $`d`$, so $`d(a,x)=4`$, a contradiction. The symmetric argument applies to $`c`$. Hence $`b,c`$ have eccentricity at most two, and the other three vertices have eccentricity at most three. Thus

```math
\sum_v e(v)\le 2\cdot2+3\cdot3=13,\qquad
M\le 39/5<8.
```

But $`2M\ge nD=15`$ forces the integer $`M`$ to be at least eight.

The diameter must therefore be two. Each vertex $`v`$ has $`\deg(v)`$ vertices at distance one and $`4-\deg(v)`$ at distance two, giving transmission $`\deg(v)+2(4-\deg(v))=8-\deg(v)`$. Thus $`M=8-\delta`$, where $`\delta`$ is the minimum degree. Since $`M\le3\bar e\le6`$, we have $`\delta\ge2`$. If there is a universal vertex, its eccentricity is one, so $`\bar e<2`$. Integrality then gives $`M\le5`$ and $`\delta\ge3`$.

Consider an inclusion-minimal total dominating set $`S`$.

- If $`|S|=3`$, a triangle would need three outside witnesses but only two are available. In a three-vertex path the two ends require distinct outside witnesses. Each witness is adjacent to just its corresponding end in $`S`$, so minimum degree two forces the witnesses to be adjacent to each other. These are all the possible edges, giving exactly $`C_5`$.
- If $`|S|=4`$, write $`z`$ for the only outside vertex. Every witness has just one neighbor in $`S`$, so it must also be adjacent to $`z`$ by the minimum-degree bound. Since $`z`$ cannot be adjacent to itself, the four distinct witnesses are precisely the four vertices of $`S`$. Thus $`z`$ is universal, forcing $`\delta\ge3`$. Yet each witness has degree at most two, a contradiction.
- If $`|S|=5`$, no vertex can be a witness because every vertex has at least two neighbors in $`S`$.

In $`C_5`$ a pair of open neighborhoods covers at most four vertices, and three consecutive vertices totally dominate. Thus all minimal sets there have size three. In every other qualifying graph of order five, all minimal sets have size two.

**Order six.** Write $`T(v)=\sum_x d(v,x)`$. For any diametral pair $`a,b`$ the order bound becomes

```math
6D\le T(a)+T(b)\le2M\le6\bar e\le6D.
```

Equality throughout gives $`M=3D`$ and $`\bar e=D`$. Since no eccentricity exceeds $`D`$, each equals $`D`$. Thus every vertex can serve as $`a`$ with a farthest vertex as $`b`$, and $`T(a)=T(b)=M`$. Moreover, each summand $`d(a,x)+d(x,b)-D`$ is nonnegative and their sum is zero. Every summand vanishes, so every $`x`$ lies on a shortest $`a`$–$`b`$ path.

Partition the vertices into layers by distance from $`a`$. If the interior layer $`i\in\{1,\ldots,D-1\}`$ consisted of a single vertex $`x`$, every shortest path from $`a`$ to $`b`$ would contain $`x`$. For each vertex $`y`$ choose such a path through $`y`$. Its segment between $`x`$ and $`y`$ is shortest, so $`d(x,y)=|i-d(a,y)|`$. The largest value occurs at an endpoint, giving $`e(x)=\max(i,D-i)<D`$, impossible.

Each interior layer therefore has at least two vertices, so $`6\ge1+2(D-1)+1=2D`$. Diameter one is impossible since $`K_6`$ has $`M=5\ne3D`$. For diameter three the layer counts must be $`1,2,2,1`$ for every choice of root. In particular each vertex has degree two, and connectedness gives $`C_6`$. For diameter two every row sum is $`10-\deg(v)=M=6`$. Each vertex has degree four, so the complement is a perfect matching. Its three matched pairs form the three parts of $`K_{2,2,2}`$ in the original graph.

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
