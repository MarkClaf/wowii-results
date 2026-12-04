# WOWII 323: a complete join forces a total dominating pair

## Abstract

The hypothesis of WOWII 323 implies that every total dominating set contains a total dominating pair. Consequently the total domination number is two and the graph is well total dominated. The proof uses a common-neighbor bound and avoids a case split on small induced graphs.

## Statement and conventions

For a connected simple graph $`G`$ of order $`n>1`$, put $`M=\max_{xy\in E(\overline G)}|N_{\overline G}(x)\cup N_{\overline G}(y)|`$. For $`v\in V(G)`$, let $`o(v)`$ count vertices at odd graph distance from $`v`$, and $`h(v)`$ count edges whose endpoints have the same odd graph distance from $`v`$. The [original statement](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html) assumes $`M\le 1+\max_v(o(v)-h(v))`$ and concludes that all inclusion-minimal total dominating sets are minimum. The left side belongs to the complement; the right-side distances are in $`G`$. For an empty complement edge set we use $`M=0`$; complete graphs satisfy the conclusion irrespective of this convention.

## Proof

For a nonedge $`xy`$ of $`G`$, the complement of its open-neighborhood union in $`\overline G`$ is exactly $`N_G(x)\cap N_G(y)`$, so the union has size $`n-|N_G(x)\cap N_G(y)|`$. Fix a maximizing vertex $`v`$. If some pair has distance at least three, it has no common neighbor and $`M=n`$. The hypothesis then forces $`o(v)=n-1`$. A connected graph with no vertex at distance two from $`v`$ has $`v`$ universal: a shortest path from $`v`$ to a nonneighbor would have a vertex at distance two. This contradicts the existence of a pair at distance at least three. Thus the graph has diameter at most two.

Write $`A=N_G(v)`$, $`B=V(G)\setminus N_G[v]`$, $`X=\{v\}\cup B`$, $`b=|B|`$, and $`t=|E(G[A])|`$. At this diameter, $`o(v)=|A|`$ and $`h(v)=t`$. Therefore every nonedge has at least $`b+t`$ common neighbors. If $`a\in A`$ and $`z\in B`$ are nonadjacent, they have at most $`b-1`$ common neighbors in $`B`$, at most $`t`$ in $`A`$ (each gives a distinct edge incident to $`a`$ in $`G[A]`$), and none at $`v`$. This contradicts the lower bound. Hence every vertex of $`A`$ is adjacent to every vertex of $`X`$.

Now let $`D`$ be a total dominating set. It meets $`A`$ to dominate $`v`$. If it meets $`X`$, a pair with one member on each side totally dominates $`G`$. Otherwise $`D\subseteq A`$ and contains an edge $`xy`$. The pair $`x,y`$ dominates $`X`$. If it fails to dominate $`w\in A`$, then $`w`$ is distinct from and nonadjacent to both endpoints. Let $`c`$ be the number of common neighbors of $`w`$ and $`x`$ in $`A`$. Since there are at most $`b+1`$ common neighbors outside $`A`$, we have $`c\ge t-1`$. But the sets of edges of $`G[A]`$ incident to $`w`$ and to $`x`$ are disjoint. The former contains at least one edge since $`D\subseteq A`$ dominates $`w`$; the latter contains the $`c`$ common-neighbor edges and $`xy`$. Thus $`t\ge c+2`$, a contradiction.

So every total dominating set contains a pair, and a singleton cannot totally dominate a nonempty simple graph. This gives both the claimed strengthening and the original conclusion.

## Prior work and verification

[Gemini 4 Argon’s Extremal Combinatorics Lab](https://extremal-combinatorics-lab-650ebf.gitlab.io/) lists 323 as proved together with 324 and 325. Its checked public overview gives a brief grouped claim; we did not locate a complete 323 proof in the linked materials. This is not a claim of priority. Mark Claf supplied the proof outline; AI assisted in simplifying, checking, formalizing and writing it up. The [Lean source](lean/Wowii/Proofs/C323.lean) and [verification record](VERIFICATION.md) cover the original proposition and the dominating-pair statement.
