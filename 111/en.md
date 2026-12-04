# A sharp local-independence bound for the independence number
## Written on the Wall II, Conjecture 111

## Abstract

For a finite connected simple graph $`G`$, let $`a=\alpha(G)`$ and let $`m`$ be the cardinality of the union of the open neighborhoods of all maximum-degree vertices in $`\overline G`$. If $`a\ge2`$, then $`m(\bar\lambda-1)\ge(a-1)^2/a`$, where $`\bar\lambda`$ is average local independence in $`G`$. This proves Conjecture 111. An edge and $`a-1`$ triangles sharing a common hub attain the stronger bound for every $`a\ge2`$.

## Statement and conventions

Write $`n=|V(G)|\ge1`$. For $`v\in V(G)`$, set $`\lambda(v)=\alpha(G[N_G(v)])`$. Let $`S`$ be the set of maximum-degree vertices of $`\overline G`$, and put $`m=|N_{\overline G}(S)|`$, using the union of the individual open neighborhoods without removing $`S`$. The [official statement and definitions](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html) ask whether

```math
\alpha(G)\le\left\lceil 1+m(\bar\lambda-1)\right\rceil .
```

Neither $`\lambda(v)`$ nor $`\alpha(G)`$ is taken in the complement. The catalogue listed the conjecture as open at the time of our check. We did not locate an earlier complete proof of the matching statement in the public sources searched; we make no priority claim.

## Proof of the stronger bound

If $`a=1`$, $`G`$ is complete; the complement has no edges, $`m=0`$, and the conjecture holds, including the one-vertex graph. Now suppose $`a\ge2`$, set $`t=\sum_v(\lambda(v)-1)`$, and take a maximum independent set $`I`$ of size $`a`$.

**Component count.** Starting with $`G[I]`$, add the other vertices one at a time, taking the induced graph at each step. If a new vertex meets $`k`$ components, the number of components decreases by $`k-1`$. Choosing one neighbor in each such component gives an independent set in the new vertex's neighborhood. Hence its contribution $`\lambda(v)-1`$ is at least $`k-1`$. This also holds for $`k=0`$. The number of components falls from $`a`$ to 1, and the vertices of $`I`$ have nonnegative contributions, since the connected graph has at least two vertices. Thus $`t\ge a-1`$.

**Degree count.** A maximum independent set is dominating, and $`N_G(v)\cap I`$ is independent for every $`v\notin I`$. Counting edges between $`I`$ and $`V(G)\setminus I`$ gives

```math
t\ge \sum_{u\in I}d_G(u)-(n-a).
```

Put $`c=n-m`$, and let $`\delta`$ denote the minimum degree in $`G`$. The set $`S`$ is the minimum-degree set in $`G`$, and the vertices outside the complement-neighborhood union form $`\bigcap_{s\in S}N_G[s]`$, of size $`c\le\delta+1`$. If $`c\le\delta`$, the degree sum over $`I`$ is at least $`ac`$. Otherwise $`c=\delta+1`$, so all vertices of $`S`$ have the same closed neighborhood and $`S`$ is a clique. At most one vertex of $`I`$ is in $`S`$; the degree sum is at least $`a\delta+(a-1)=ac-1`$. Thus in either case $`ac\le n+t-a+1`$.

**Final estimate.** The complement has a clique of order $`a`$, so its maximum degree is at least $`a-1`$. Therefore $`m\ge a-1`$. If $`t\ge n`$, then $`mt/n\ge a-1\ge(a-1)^2/a`$. For $`t<n`$, using $`t-a+1\ge0`$,

```math
\begin{aligned}
\frac{mt}{n}
  &\ge \frac{(a-1)t}{a}-\frac{t}{n}\frac{t-a+1}{a}\\
  &\ge \frac{(a-2)t+a-1}{a}
   \ge \frac{(a-1)^2}{a}.
\end{aligned}
```

Since $`mt/n=m(\bar\lambda-1)`$ and $`(a-1)^2/a=a-2+1/a>a-2`$, taking the original ceiling proves the conjecture.

## Sharpness for each independence number

For any integer $`a\ge2`$, take an edge and $`a-1`$ triangles sharing only one vertex $`h`$, with no other edges. The graph has $`2a`$ vertices. Removing $`h`$ leaves $`a`$ disjoint cliques, so its independence number is $`a`$. The hub has local independence $`a`$, and every other vertex has local independence 1. Thus $`t=a-1`$. The unique minimum-degree vertex is the pendant vertex; its closed neighborhood has order 2, so $`m=2a-2`$. Consequently the product is exactly $`(a-1)^2/a`$.

## Formal verification and attribution

The [Lean replay package](lean/) checks the official ceiling bound, the stronger bound, and the equality construction as three separate declarations. See the [verification record](VERIFICATION.md) for the exact source fingerprints and final compiler audit.

Mark Claf supplied the main paper argument. OpenAI assistants helped independently review it, find the equality construction, implement and audit the Lean formalization, and prepare this write-up. No claim of official acceptance or priority is made.
