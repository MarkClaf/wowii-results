# A constrained cut proof of Written on the Wall II 392b

## Abstract

We prove a matching upper bound on the 2-domination number of a finite connected graph. A cut of the graph after deleting its minimum-degree vertices supplies a vertex cover of size at most the matching number of the remaining graph. For graphs with leaves, we first fix the colors along the components induced by degree-two vertices. Each path has at most one monochromatic internal edge; its two endpoints account for the possible deficits. We then maximize the cut over the remaining free vertices.

## Statement

All graphs are finite and simple. For a connected graph $`G`$ on more than two vertices, let $`A=\{v:d_G(v)=\delta(G)\}`$, $`Q=\{v:d_G(v)=2\}`$, and $`P=\{v:|N_G(v)\cap Q|=1\}`$. In particular, $`P`$ is counted over all vertices, not just those outside $`Q`$. Write $`\mu(H)`$ for the matching number of $`H`$ and $`\gamma_2(G)`$ for the minimum size of a set giving each vertex outside it at least two distinct neighbors in the set. The [official conjecture](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html) is

```math
\gamma_2(G)\le \mu(G-A)+|A|+|P|.
```

Here $`G-A`$ denotes vertex deletion, not graph complementation.

## Completing a 2-dominating set from a cut

Fix a seed set $`F`$ and two-color $`H=G-F`$. Let $`B`$ be the spanning bipartite subgraph of crossing edges, and take a vertex cover $`C`$ of $`B`$ with $`|C|=\mu(B)\le\mu(H)`$ by König's theorem. Set

```math
J=\{v\in V(H): |N_G(v)\cap F|+d_B(v)<2\}.
```

If $`v`$ lies outside $`F\cup C\cup J`$, all its crossing neighbors in $`H`$ belong to $`C`$. Together with its neighbors in $`F`$, these give at least two neighbors in $`F\cup C\cup J`$. Consequently,

```math
\gamma_2(G)\le |F|+\mu(G-F)+|J|.
```

The Lean proof obtains the cover bound by two applications of Hall's theorem. In a bipartite graph with sides $`X,Y`$, choose $`U\subseteq X`$ maximizing $`|U|-|N_B(U)|`$. Then $`(X\setminus U)\cup N_B(U)`$ is a cover. For each subset $`S\subseteq X\setminus U`$, maximality applied to $`U\cup S`$ gives $`|N_B(S)\setminus N_B(U)|\ge |S|`$. For each $`T\subseteq N_B(U)`$, removing from $`U`$ its neighbors of $`T`$ shows that $`|N_B(T)\cap U|\ge |T|`$: otherwise the remaining set has strictly greater deficiency. The resulting matchings saturate the two parts of the cover and have disjoint endpoints, so their union witnesses the bound.

At a cut maximizing the number of crossing edges subject to prescribed colors, any vertex free to change its color has at least half its neighbors in $`H`$ across the cut. If such a vertex has degree at least three in $`G`$, it cannot be in $`J`$. Indeed, with $`f=|N_G(v)\cap F|`$ and $`d=d_G(v)`$, it has at least $`f+\lceil(d-f)/2\rceil\ge 2`$ neighbors counted in the definition of $`J`$.

## Graphs without leaves

If $`\delta(G)\ge 2`$, take $`F=A`$ and maximize the cut without imposing colors. Every vertex outside $`A`$ has degree at least three. Thus $`J=\varnothing`$, and the bound holds even without $`|P|`$. This also covers the case $`G-A`$ is empty.

## Graphs with leaves

Now $`F=A=L`$ is the leaf set. Call a vertex high if its degree is at least three. Fix the color red on each high vertex adjacent to $`Q`$. Every component of $`G[Q]`$ is a path or a singleton: its maximum degree is at most two, and any cycle component would use both original incident edges at every vertex on it. It would therefore be all of the connected graph $`G`$, contradicting the presence of a leaf.

Color each singleton blue. For a nonsingleton path, prescribe blue at each endpoint with a high neighbor. There is a coloring respecting these prescriptions with at most one monochromatic internal edge. With at most one prescribed endpoint, simply alternate along the path. With two prescribed endpoints, alternate if the parity fits. Otherwise alternate from one endpoint and flip the colors on the far side of one internal edge. This preserves all the other crossing edges and satisfies both prescriptions. Hence every high-to-$`Q`$ edge crosses. Finally, maximize the cut over the still uncolored vertices while keeping the prescribed colors and the path colorings fixed.

A singleton of $`G[Q]`$ is not in $`J`$: each of its two neighbors is either a leaf in $`F`$ or a high vertex across the cut. In a nonsingleton path, only the endpoints of its possible monochromatic edge can belong to $`J`$. Charge these at most two vertices injectively to the two endpoints of the path. Both endpoints are in $`P`$, since each has exactly one neighbor in $`Q`$. These charges are distinct across components.

A high vertex with no neighbor in $`Q`$ was free to change color and is not in $`J`$ by the cut argument. A high vertex with at least two neighbors in $`Q`$ already has two crossing neighbors. Every remaining high vertex in $`J`$ therefore has exactly one neighbor in $`Q`$ and can be charged to itself in $`P`$. These high-vertex charges do not collide with the path charges. Thus $`|J|\le|P|`$, and the completion bound with $`F=A`$ proves the conjecture. ∎

## Prior work, formal verification, and attribution

DeLaViña, Goddard, Henning, Pepper, and Vaughan proved a related cut-and-matching bound in *Bounds on the k-domination number of a graph*, Applied Mathematics Letters **24** (2011), 996–998, [DOI](https://doi.org/10.1016/j.aml.2011.01.013). Their Theorem 3 gives the minimum-degree-two case, and Corollary 4 gives the higher-minimum-degree case after discarding at most $`|A|`$ matching edges. The constrained coloring above addresses the additional leaf case. We make no priority or official-acceptance claim.

Tomás Correia published [a complete proof and Lean formalization](https://github.com/Toolbloxindex/solved-problems/releases/tag/v1.2.0) of this same conjecture on 26 November 2026. His [proof](https://github.com/Toolbloxindex/solved-problems/blob/v1.2.0/results/graffiti-pc-392b-two-domination/README.md) puts the vertices counted by the exception term in the seed at the outset. The independently developed route above instead colors each degree-two path with at most one monochromatic edge and charges deficits to its endpoints. This release records an alternative proof and verification, not a first solution.

The [Lean package](lean/) contains the exact original statement and the proof. The [verification record](VERIFICATION.md) gives the toolchain, source fingerprints, and verification scope. Mark Claf directed and authorized the research and public release; an AI assistant developed the proof, carried out the formalization and checks, and prepared the write-ups.
