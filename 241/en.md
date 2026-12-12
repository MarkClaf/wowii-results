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

Let $`G`$ be a nonempty finite simple graph, $`S\subseteq V(G)`$, and $`D`$ a total dominating set. Write $`c(H)`$ for the number of components of $`H`$. For each component $`Q`$ of $`G[N[S]]`$, choose $`s_Q\in S\cap V(Q)`$. This is possible because every vertex of $`N[S]\setminus S`$ has a neighbor in $`S`$, and that edge lies in the induced subgraph.

Total domination supplies a neighbor $`u_Q\in D`$ of $`s_Q`$, even when $`s_Q\in D`$. This neighbor lies in $`N[S]`$ and is joined to $`s_Q`$ there, so it belongs to $`Q`$. The chosen $`u_Q`$ are distinct and pairwise nonadjacent in $`G`$: any edge between them would also belong to $`G[N[S]]`$ and join two components.

Thus $`D`$ contains an independent subset of size $`c(G[N[S]])`$. This subset is proper: $`D`$ is nonempty, and each member of $`D`$ must have a neighbor in $`D`$. Hence $`|D|\ge c(G[N[S]])+1`$, including when $`S=\varnothing`$ and no representatives are chosen. Taking a minimum total dominating set in any nonempty isolate-free graph yields

```math
\gamma_t(G)\ge c(G[N[S]])+1.
```

For each integer $`k\ge1`$, subdivide each edge of the star $`K_{1,k}`$ once and let $`S`$ be the $`k`$ original outer leaves. The induced closed neighborhood consists of $`k`$ disjoint edges. The hub and all $`k`$ subdivision vertices form a total dominating set, proving equality. This example is for an arbitrary subset, not the degree-two restriction in a tree.

## Applying the bound to trees

Suppose two centers $`x,y`$ of eccentricity $`r`$ satisfy $`d(x,y)\ge2`$. Let $`z`$ be the first neighbor of $`x`$ on the path to $`y`$. Removing $`xz`$ splits the tree into two components.

- On the $`z`$ side, the path from $`x`$ to any vertex $`w`$ begins with $`xz`$, so $`d(z,w)=d(x,w)-1\le r-1`$.
- On the $`x`$ side, the path from $`y`$ to $`w`$ passes through $`x`$. Hence $`d(x,w)=d(y,w)-d(y,x)\le r-2`$, and $`d(z,w)=1+d(x,w)\le r-1`$.

This contradicts the minimality of $`r`$, since the eccentricity of $`z`$ would be at most $`r-1`$. Every nonzero distance between centers is therefore one. Its average is one if such a pair exists and zero otherwise. For the set $`S`$ of degree-two vertices we conclude

```math
\gamma_t(T)\ge c(T[N[S]])+1\ge c(T[N[S]])+\mathop{\mathrm{dist}}_{\mathrm{avg}}(C),
```

which proves the claim before taking the floor.

[Gebendorfer, *Closed-Neighborhood Components, Open Packings, and Total Domination in Trees*](https://www.researchgate.net/publication/410896645_Closed-Neighborhood_Components_Open_Packings_and_Total_Domination_in_Trees), July 2026, Theorem 1.1, proves $`\gamma_t(T)\ge2c(T[N[A]])`$ whenever $`A`$ consists of vertices of degree at least two. This already implies the original conjecture: $`2c\ge c+1`$ for $`c\ge1`$, and $`c=0`$ is immediate from the nonemptiness and total domination of the tree. Our argument instead extends the additive bound to any vertex subset of any nonempty isolate-free graph.

## Formal verification

See [Lean source](lean/Wowii/Proofs/C241.lean) and the [verification record](VERIFICATION.md) for all three audited declarations. The sharpness example above is a mathematical argument, not an additional Lean target. AI assisted with review, formalization and writing.

## Additional prior-work note

[Gemini 4 Argon’s public notebook](https://extremal-combinatorics-lab-650ebf.gitlab.io/) gives the same component argument for the tree case of 241: one chosen vertex in each closed-neighborhood component would form an independent set, which cannot be total dominating. This note separately states the arbitrary-graph version, its equality example and the Lean audit. We do not claim priority for the tree argument.
