# WOWII 323: a complete join forces a total dominating pair

## Abstract

The hypothesis of WOWII 323 implies that every total dominating set contains a total dominating pair. Consequently the total domination number is two and the graph is well total dominated. The proof uses a common-neighbor bound and avoids a case split on small induced graphs.

## Statement and conventions

For a connected simple graph $`G`$ of order $`n>1`$, put $`M=\max_{xy\in E(\overline G)}|N_{\overline G}(x)\cup N_{\overline G}(y)|`$. For $`v\in V(G)`$, let $`o(v)`$ count vertices at odd graph distance from $`v`$, and $`h(v)`$ count edges whose endpoints have the same odd graph distance from $`v`$. The [original statement](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html) assumes $`M\le 1+\max_v(o(v)-h(v))`$ and concludes that all inclusion-minimal total dominating sets are minimum. The left side belongs to the complement; the right-side distances are in $`G`$. For an empty complement edge set we use $`M=0`$; complete graphs satisfy the conclusion irrespective of this convention.

## Proof

For a nonedge $`xy`$ of $`G`$, the endpoints belong to one another's open neighborhoods in $`\overline G`$. Every other vertex lies outside the union precisely when it is adjacent to both $`x`$ and $`y`$ in $`G`$. The union therefore has size $`n-|N_G(x)\cap N_G(y)|`$.

Choose $`v`$ maximizing $`o(v)-h(v)`$. If some pair has distance at least three, it has no common neighbor, giving $`M=n`$. Then

```math
n=M\le1+o(v)-h(v)\le1+o(v)\le n.
```

Thus $`o(v)=n-1`$ and no vertex is at distance two from $`v`$. A shortest path from $`v`$ to any nonneighbor would contain a vertex at distance two, so $`v`$ must be universal. Every pair could then be joined in at most two steps, a contradiction. Hence the diameter is at most two.

Put $`A=N_G(v)`$, $`B=V(G)\setminus N_G[v]`$, $`X=\{v\}\cup B`$, $`b=|B|`$ and $`t=|E(G[A])|`$. The only possible odd distance is now one, so $`o(v)=|A|`$ and $`h(v)=t`$. For every nonedge $`xy`$ we obtain

```math
|N_G(x)\cap N_G(y)|\ge n-M\ge n-1-|A|+t=b+t.
```

Suppose $`a\in A`$ and $`z\in B`$ were nonadjacent. At most $`b-1`$ common neighbors can lie in $`B`$, since $`z`$ itself is excluded. At most $`t`$ lie in $`A`$, each giving a distinct edge incident to $`a`$ in $`G[A]`$. The remaining vertex $`v`$ is not adjacent to $`z`$. This gives at most $`b+t-1`$ common neighbors, a contradiction. Since every vertex of $`A`$ also sees $`v`$, all edges between $`A`$ and $`X`$ are present.

Let $`D`$ be a total dominating set. It meets $`A`$ in order to dominate $`v`$. If $`D`$ also meets $`X`$, choose one member from each side. Each dominates the entire opposite side, including the other chosen member.

Otherwise $`D\subseteq A`$. Every member of $`D`$ has a neighbor in $`D`$, so choose an edge $`xy`$ there. Its endpoints dominate $`X`$ and each other. Suppose they fail to dominate some $`w\in A`$. Then $`w`$ is distinct from and nonadjacent to both. Let $`c`$ count the common neighbors of $`w,x`$ in $`A`$. The lower bound for the nonedge $`wx`$ gives $`c\ge b+t-|X|=t-1`$.

On the other hand, the edges of $`G[A]`$ incident to $`w`$ and those incident to $`x`$ are disjoint because $`wx`$ is absent. At least one edge is incident to $`w`$ since $`D\subseteq A`$ dominates it. The $`c`$ common neighbors give $`c`$ edges incident to $`x`$, and $`xy`$ is an additional edge, since $`y`$ is not adjacent to $`w`$. Hence $`t\ge 1+c+1\ge t+1`$, a contradiction.

Every total dominating set therefore contains a total dominating pair. A singleton cannot dominate itself, so the minimum size is two. An inclusion-minimal set must equal the pair it contains.

## Prior work and verification

[Gemini 4 Argon’s Extremal Combinatorics Lab](https://extremal-combinatorics-lab-650ebf.gitlab.io/) lists 323 as proved together with 324 and 325. Its checked public overview gives a brief grouped claim; we did not locate a complete 323 proof in the linked materials. This is not a claim of priority. Mark Claf supplied the proof outline; AI assisted in simplifying, checking, formalizing and writing it up. The [Lean source](lean/Wowii/Proofs/C323.lean) and [verification record](VERIFICATION.md) cover the original proposition and the dominating-pair statement.
