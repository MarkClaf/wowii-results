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

**Component count.** Starting with the $`a`$ isolated vertices of $`G[I]`$, add the remaining vertices one at a time, always taking the induced subgraph. If $`v`$ meets $`k`$ current components, those $`k`$ components and $`v`$ form one new component. The decrease in the component count is $`k-1`$, including a decrease of $`-1`$ when $`k=0`$. Choose one neighbor of $`v`$ in each component it meets. No two chosen neighbors are adjacent in $`G`$: such an edge would already be present in the induced subgraph and would join their components. Thus $`\lambda(v)\ge k`$.

Summing $`\lambda(v)-1\ge k-1`$ over the added vertices gives at least the net decrease $`a-1`$. Each vertex of $`I`$ also has nonnegative contribution, since a connected graph of order at least two has no isolated vertices. Hence $`t\ge a-1`$.

**Degree count.** Every $`v\notin I`$ has a neighbor in $`I`$, since otherwise $`I\cup\{v\}`$ would be a larger independent set. Moreover, $`N_G(v)\cap I`$ is independent, so $`\lambda(v)\ge|N_G(v)\cap I|`$. Discarding the nonnegative contributions from $`I`$ gives

```math
\begin{aligned}
t&\ge \sum_{v\notin I}\bigl(|N_G(v)\cap I|-1\bigr)\\
 &=\sum_{u\in I}d_G(u)-(n-a).
\end{aligned}
```

The equality counts every edge leaving $`I`$ once at each end; no edge has both ends in $`I`$.

Put $`c=n-m`$ and let $`\delta`$ be the minimum degree of $`G`$. Since $`d_{\overline G}(s)=n-1-d_G(s)`$, the members of $`S`$ are precisely the vertices of degree $`\delta`$ in $`G`$. A vertex is not adjacent to $`s`$ in $`\overline G`$ exactly when it equals $`s`$ or is adjacent to $`s`$ in $`G`$. Therefore

```math
V(G)\setminus N_{\overline G}(S)=\bigcap_{s\in S}N_G[s],\qquad c\le\delta+1.
```

If $`c\le\delta`$, then $`\sum_{u\in I}d_G(u)\ge ac`$. If $`c=\delta+1`$, the intersection has the same size as each closed neighborhood, so all the closed neighborhoods coincide. Each contains every member of $`S`$, making $`S`$ a clique. At most one vertex of $`I`$ can belong to $`S`$, and all remaining vertices have degree at least $`\delta+1`$. Thus the degree sum is at least $`a\delta+(a-1)=ac-1`$. In both cases the degree count gives $`ac-1\le t+n-a`$.

**Final estimate.** The set $`I`$ forms a clique of order $`a`$ in the complement, so a single maximum-degree vertex there already contributes at least $`a-1`$ neighbors to the union defining $`m`$. If $`t\ge n`$, then $`mt/n\ge a-1\ge(a-1)^2/a`$. Otherwise substitute $`c=n-m`$ in $`ac-1\le t+n-a`$ to obtain

```math
am\ge (a-1)n-(t-a+1).
```

Multiply by $`t/(an)`$. Since $`0\le t/n<1`$ and $`t-a+1\ge0`$, replacing $`t/n`$ by one in the subtracted term cannot increase the expression. Finally use $`t\ge a-1`$ and $`a-2\ge0`$:

```math
\begin{aligned}
\frac{mt}{n}
  &\ge \frac{(a-1)t}{a}-\frac{t}{n}\frac{t-a+1}{a}\\
  &\ge \frac{(a-2)t+a-1}{a}
   \ge \frac{(a-1)^2}{a}.
\end{aligned}
```

By definition, $`t/n=\bar\lambda-1`$. Since $`(a-1)^2/a=a-2+1/a`$, we have $`1+m(\bar\lambda-1)>a-1`$. Its ceiling is therefore at least the integer $`a`$, as required.

## Sharpness for each independence number

For any integer $`a\ge2`$, take an edge and $`a-1`$ triangles sharing only one vertex $`h`$, with no other edges. The graph has $`2a`$ vertices. Deleting $`h`$ leaves one isolated vertex and $`a-1`$ disjoint edges. An independent set avoiding $`h`$ can take one vertex from each of these $`a`$ components and no more; one containing $`h`$ has size one. This proves $`\alpha(G)=a`$ and, since $`h`$ is universal, $`\lambda(h)=a`$ as well. The neighborhood of every other vertex is a singleton or an edge, so $`t=a-1`$. The pendant vertex is the unique minimum-degree vertex. Its closed neighborhood has size two, giving $`m=2a-2`$. Thus $`mt/n=(2a-2)(a-1)/(2a)=(a-1)^2/a`$.

## Formal verification and attribution

The [Lean replay package](lean/) checks the official ceiling bound, the stronger bound, and the equality construction as three separate declarations. See the [verification record](VERIFICATION.md) for the exact source fingerprints and final compiler audit.

Mark Claf supplied the main paper argument. OpenAI assistants helped independently review it, find the equality construction, implement and audit the Lean formalization, and prepare this write-up. No claim of official acceptance or priority is made.

## Catalogue and literature update (27 December 2026 UTC)

[Luke Ivers (15 December 2026)](https://palomar-registry.org/entry?id=PALOMAR-2026-12-15-000041&version=1) and [Raidh Shaaz Waleed (25 December 2026)](https://palomar-registry.org/entry?id=PALOMAR-2026-12-25-000189&version=1) subsequently registered complete Lean proofs of the original ceiling inequality in Palomar. Both pinned targets agree with the original statement; this updates the earlier literature search without changing the stronger bound and equality construction here or determining priority. The [official catalogue](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html) remains open pending review and records Ji Qa's December 2 candidate (no linked full proof).
