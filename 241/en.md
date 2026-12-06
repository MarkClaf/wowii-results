# WOWII 241: a component bound for total domination

## Abstract

The stated floor is unnecessary. Every total dominating set of a nonempty finite graph has at least one more vertex than the number of components induced by the closed neighborhood of any given subset. We give a short proof, equality examples, and an audited Lean verification of the graph bound, the original conjecture, and its unfloored form. For the degree-two subset in trees, Jonas J. Gebendorfer had previously proved the stronger coefficient-two bound; this note does not claim the first solution.

## Statement and conventions

[UHD entry 241](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/conjectures.json) says that a tree $`T`$ satisfies

```math
\gamma_t(T)\ge \left\lfloor c(T[N[S]])+\mathop{\mathrm{dist}}_{\mathrm{avg}}(C)\right\rfloor,
```

where $`S`$ is the set of degree-two vertices, $`N[S]`$ is its closed neighborhood, and $`C`$ is the set of vertices of minimum eccentricity. [Glossary](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/definitions.json) §61 averages the nonzero ambient distances between pairs of centers, not distances from all vertices to the center. We explicitly set the average to zero when there are no such pairs. The numerical total domination number is defined for nontrivial trees, since a singleton has no total dominating set.

## A closed-neighborhood bound

Let $`G`$ be a nonempty finite simple graph, $`S\subseteq V(G)`$, and $`D`$ a total dominating set. Every component of $`G[N[S]]`$ contains some $`s\in S`$: each vertex of $`N[S]\setminus S`$ has a neighbor in $`S`$. In each component choose one such $`s`$ and one of its neighbors in $`D`$. That neighbor is in the same component. The chosen vertices are distinct and independent, since two different induced components have no edge between them. But $`D`$ is nonempty and every member of $`D`$ has a neighbor in $`D`$, so $`D`$ contains an edge. The chosen independent subset is therefore proper. This proves

```math
\gamma_t(G)\ge c(G[N[S]])+1
```

for all nonempty isolate-free graphs; the bound on the size of every total dominating set applies whenever such a set exists.

For each integer $`k\ge1`$, subdivide each edge of the star $`K_{1,k}`$ once and let $`S`$ be the $`k`$ original outer leaves. The induced closed neighborhood consists of $`k`$ disjoint edges. The hub and all $`k`$ subdivision vertices form a total dominating set, proving equality. This example is for an arbitrary subset, not the degree-two restriction in a tree.

## Applying the bound to trees

The distance between two centers of a tree is at most one. Indeed, let $`x,y`$ be centers of eccentricity $`r`$ and suppose $`d(x,y)\ge2`$. Let $`z`$ be the first neighbor of $`x`$ toward $`y`$. Deleting $`xz`$ separates the tree into two sides. For a vertex $`w`$ on the $`z`$ side, $`d(z,w)=d(x,w)-1\le r-1`$. For a vertex $`w`$ on the $`x`$ side, $`d(y,w)=d(y,x)+d(x,w)`$, and therefore $`d(z,w)=d(x,w)+1\le r-1`$. This would give $`z`$ smaller eccentricity, a contradiction. Thus the mean in the conjecture is at most one. Applying the closed-neighborhood bound with the degree-two subset proves the inequality even without its floor.

[Gebendorfer, *Closed-Neighborhood Components, Open Packings, and Total Domination in Trees*](https://www.researchgate.net/publication/410896645_Closed-Neighborhood_Components_Open_Packings_and_Total_Domination_in_Trees), July 2026, Theorem 1.1, proves $`\gamma_t(T)\ge2c(T[N[A]])`$ whenever $`A`$ consists of vertices of degree at least two. This already implies the original conjecture: $`2c\ge c+1`$ for $`c\ge1`$, and $`c=0`$ is immediate from the nonemptiness and total domination of the tree. Our argument instead extends the additive bound to any vertex subset of any nonempty isolate-free graph.

## Formal verification

See [Lean source](lean/Wowii/Proofs/C241.lean) and the [verification record](VERIFICATION.md) for all three audited declarations. The sharpness example above is a mathematical argument, not an additional Lean target. AI assisted with review, formalization and writing.

## Additional prior-work note

[Gemini 4 Argon’s public notebook](https://extremal-combinatorics-lab-650ebf.gitlab.io/) gives the same component argument for the tree case of 241: one chosen vertex in each closed-neighborhood component would form an independent set, which cannot be total dominating. This note separately states the arbitrary-graph version, its equality example and the Lean audit. We do not claim priority for the tree argument.
