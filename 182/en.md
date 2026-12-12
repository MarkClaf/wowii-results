# Spanning-tree leaves and square-graph periphery: WOWII Conjecture 182

## Abstract

We prove the conjectured lower bound for the maximum number of spanning-tree leaves plus the maximum order of an induced bipartite subgraph. The proof also works with the ambient square-graph degree at a peripheral vertex. Its main structural result is that, for diameter at least four, equality in the classical order bound occurs exactly for clique blow-ups of odd cycles of length at least nine.

## 1. Statements and prior work

All graphs below are finite and simple. Let $`G`$ be connected of order $`n\ge2`$, let $`D`$ be its diameter, and let $`G^2`$ join distinct vertices at distance at most two in $`G`$. Write $`B(H)`$ for the vertices of a connected graph $`H`$ whose eccentricity equals its diameter. Let $`L_s`$ be the maximum number of leaves in a spanning tree, and $`b`$ the maximum order of an induced bipartite subgraph, which need not be connected. [WOWII 182](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html) asks for

```math
L_s(G)+b(G)\ge \Delta(G^2[B(G^2)])+D.
```

We prove the stronger inequality with right side $`D+\max_{v\in B(G^2)}\deg_{G^2}(v)`$. We also prove: for $`D\ge4`$, $`L_s+b=n+1`$ if and only if $`G`$ is a clique blow-up of an odd cycle of order $`m\ge9`$. In a clique blow-up each cycle point is replaced by a nonempty clique, consecutive cliques are completely joined, and nonconsecutive cliques are anticomplete.

[DeLaViña and Waller, Theorems 4–5](https://doi.org/10.37236/757) give $`L_s+b\ge n+1`$ and $`L_s+b\ge n+\lceil\mu/2\rceil`$, where $`\mu=\max_v\alpha(G[N(v)])`$. These bounds are prior work; the Lean package proves the needed lower bounds internally rather than postulating them. [Argon Lab](https://extremal-combinatorics-lab-650ebf.gitlab.io/) lists a result under #182 involving an average square-graph degree and the diameter of the square, not the exact maximum-degree and original-diameter statement above. Its geodesic observation overlaps with the reduction in Section 4. The official record was open when checked on 4 December 2026; the public sources checked yielded no complete matching proof. This is not a priority claim.

## 2. A connected-domination extension lemma

For $`n\ge3`$, let $`\gamma_c`$ be the minimum order of a connected dominating set. The nonleaves of any spanning tree form such a set: paths between nonleaves contain no leaves, and every leaf has a nonleaf neighbor. A tree with $`\ell`$ leaves therefore gives $`\gamma_c\le n-\ell`$. Conversely, take a spanning tree on a minimum connected dominating set and attach each outside vertex by one edge to the set. This supplies at least $`n-\gamma_c`$ leaves, so $`L_s=n-\gamma_c`$.

**Extension lemma.** Let $`U`$ induce a bipartite subgraph and let $`S`$ be a nonempty connected set. Say that $`S`$ covers a set if that set is contained in the closed neighborhood $`N[S]`$. We claim that

```math
N[U]\subseteq N[S],\qquad |S|+t\le |U|\quad\Longrightarrow\quad \gamma_c\le b-t.
```

We enlarge $`U`$ and $`S`$ while maintaining both hypotheses. If $`U`$ is empty, start it with any one vertex of $`S`$; its closed neighborhood is covered by $`S`$. If $`R=V(G)\setminus N[U]`$ is nonempty, take an edge $`cx`$ across the cut from $`N[U]`$ to $`R`$. Such an edge exists by connectedness. Since $`x`$ has no neighbor in $`U`$, we have $`c\in N[U]\setminus U`$, and $`c`$ is already covered by $`S`$.

In $`G[R]`$ choose an inclusion-maximal set $`W`$ containing $`x`$ that induces a connected bipartite graph. Add all of $`W`$ to $`U`$. There are no edges from $`W`$ to the old $`U`$, so the enlarged set is still bipartite. The only new vertices requiring coverage are in $`W`$ or are neighbors of $`W`$ in $`R\setminus W`$.

- If $`W=\{x\}`$, then $`x`$ has no neighbor in $`R`$, since an edge would extend $`W`$. Add just $`c`$ to $`S`$ to cover $`x`$.
- If $`|W|\ge2`$, take a spanning tree of $`G[W]`$ rooted at $`x`$ and choose a leaf $`z\ne x`$. Add $`c`$ and $`W\setminus\{z\}`$ to $`S`$. The tree minus $`z`$ is connected, contains $`x`$ and covers $`z`$. Each vertex of $`R\setminus W`$ adjacent to $`W`$ has neighbors in both color classes of $`G[W]`$: if all its neighbors there had one color, giving it the opposite color would extend $`W`$. Thus removing just $`z`$ from the set added to $`S`$ cannot remove all its neighbors.

In both cases $`c`$ belongs to or is adjacent to the old $`S`$, and $`cx`$ connects the retained tree when one is added. Thus $`S`$ remains connected and covers the enlarged closed neighborhood. Its size increases by at most $`|W|`$, exactly the increase in $`|U|`$. Since $`U`$ grows strictly, the process ends with $`N[U]=V(G)`$. At that point $`S`$ dominates $`G`$ and $`\gamma_c+t\le |S|+t\le |U|\le b`$.

## 3. Equality in the order bound

Suppose $`D\ge4`$ and $`L_s+b=n+1`$, so $`\gamma_c=b-1`$. An induced claw would give three independent neighbors at its center, hence $`\mu\ge3`$ and $`L_s+b\ge n+2`$ by Section 1. Thus $`G`$ is claw-free.

Choose $`p,q`$ at distance $`D`$. A shortest path between them is induced, so there exists a longest induced path $`P`$ among those containing both. The interior $`S`$ of $`P`$ is connected and covers $`P`$. If it also covered $`N[P]`$, the extension lemma with $`U=V(P)`$ and $`t=2`$ would give $`\gamma_c\le b-2`$. Hence some vertex outside $`P`$ is adjacent to an endpoint and to no interior vertex. If it met only one endpoint, it would extend $`P`$ without creating a chord. It therefore meets both and closes $`P`$ into an induced cycle $`C=(c_0,\ldots,c_{m-1})`$. Both arcs between $`p`$ and $`q`$ have length at least $`D`$, so $`m\ge2D\ge8`$.

**Domination and size.** Call the set of neighbors on $`C`$ of a vertex outside $`C`$ its *attachment*. Every nonempty attachment contains two nonadjacent vertices. Indeed, a single cycle neighbor would be the center of a claw with the outside vertex and its two cycle neighbors as leaves. If the attachment consisted of two consecutive vertices, at least one of them would be different from both $`p`$ and $`q`$, since $`p,q`$ are not adjacent. Delete that vertex from $`C`$. Its partner is now an endpoint of the remaining path, to which we can append the outside vertex. This gives an induced path through $`p,q`$ on $`m`$ vertices, whereas $`P`$ had only $`m-1`$. A larger clique on the induced cycle is impossible.

If $`C`$ did not dominate, a shortest path from $`C`$ to an uncovered vertex would start with an outside vertex meeting $`C`$ followed by one not meeting $`C`$. The former would be the center of a claw with the latter and two nonadjacent vertices of its attachment as leaves. Thus $`C`$ dominates.

Delete two consecutive cycle vertices. Each deleted vertex has a neighbor on the remaining path, and no attachment can be contained in the deleted pair. The path is therefore a connected dominating set, so $`b-1=\gamma_c\le m-2`$. If $`C`$ were even, its vertices would induce a bipartite graph of order $`m`$, contradicting $`b\le m-1`$. For odd $`C`$ deletion of one vertex gives a bipartite path of order $`m-1`$. Consequently

```math
m\ge9,\qquad b=m-1,\qquad \gamma_c=m-2.
```

**Possible attachments.** An attachment has no isolated vertex in the subgraph it induces on the cycle: an isolated position, its two immediate cycle neighbors and the outside vertex would form a claw. Nor can it contain three pairwise nonadjacent positions, since the outside vertex would then be the center of a claw. In particular, it cannot occupy the entire cycle.

Cut the cyclic order at an unoccupied position. The first occupied position $`a`$ forces $`a+1`$ to be occupied. Since the attachment contains a nonadjacent pair, there is a first occupied position $`b_0`$ after $`a+1`$.

- If $`b_0=a+2`$, any occupied position beyond $`a+3`$ would form an independent triple with $`a,a+2`$. Only $`a+3`$ can still be added.
- If $`b_0\ge a+3`$, its predecessor is unoccupied, so $`b_0+1`$ is forced. Any position beyond $`b_0+1`$ would form an independent triple with $`a,b_0`$.

Thus an attachment consists of three consecutive positions, four consecutive positions, or two separated consecutive pairs.

**Excluding four consecutive positions.** Suppose $`x`$ attaches exactly to $`c_{m-1},c_0,c_1,c_2`$. Replace $`c_0,c_1`$ by $`x`$. In the remaining cycle $`C'`$ the only neighbors of $`x`$ are $`c_{m-1},c_2`$, so $`C'`$ is induced and has even order $`m-1`$.

Fix an edge of $`C'`$ and delete its two ends. The remaining path covers all of $`C'`$. If it covered $`N[C']`$ as well, the extension lemma with $`U=V(C')`$, this path as $`S`$ and $`t=2`$ would give $`\gamma_c\le b-2`$. Hence some vertex outside $`C'`$ meets $`C'`$ only among the two deleted ends. It meets both: a single neighbor would give a claw at that neighbor. Call such a vertex a witness for the edge.

Choose a witness for each edge of the remote path $`c_3,\ldots,c_{m-2}`$. Neither $`c_0`$ nor $`c_1`$ can be such a witness, as both see $`x`$ and no remote edge contains $`x`$. So each witness is outside $`C`$. Its only possible neighbors on $`C`$ besides the two remote endpoints are $`c_0,c_1`$. At least one is needed for a nonadjacent pair, and either one alone would be isolated in the attachment: the remote endpoints are neither $`c_{m-1}`$ nor $`c_2`$. Both are therefore present.

The witnesses form a clique. Indeed, none sees $`c_{m-1}`$, so two nonadjacent witnesses and $`c_{m-1}`$ would be the leaves of a claw at $`c_0`$. Every remote vertex sees a witness. Two remote vertices are thus joined in at most three steps through this clique. Each of $`c_0,c_1`$ reaches every remote vertex in at most two steps through one witness; $`c_2,c_{m-1}`$ reach it in at most three via $`c_1,c_0`$ respectively. The four near vertices are pairwise at distance at most two through $`x`$. This bounds all distances between vertices of $`C`$ by three in $`G`$, contradicting $`d_G(p,q)\ge4`$.

**Excluding separated pairs.** Rotate the two pairs to $`c_0,c_1`$ and $`c_j,c_{j+1}`$, where $`3\le j\le m-3`$, and let $`x`$ be the corresponding outside vertex. Remove $`c_{m-1},c_0,c_1,c_2`$ and add $`x`$. The retained path $`c_3,\ldots,c_{m-2}`$ meets $`x`$ through the second pair. Its endpoints cover $`c_2,c_{m-1}`$, while $`x`$ covers $`c_0,c_1`$.

Any outside vertex $`y`$ missing the retained path has its attachment among the four deleted positions. Two separated pairs cannot fit in four consecutive positions, and an attachment of size four has just been excluded. The two possible triples both force $`xy`$ to be an edge:

- For $`\{c_{m-1},c_0,c_1\}`$, a missing edge $`xy`$ would give a claw at $`c_1`$ with leaves $`x,y,c_2`$.
- For $`\{c_0,c_1,c_2\}`$, it would give a claw at $`c_0`$ with leaves $`x,y,c_{m-1}`$.

Hence $`y`$ is also covered. The new connected dominating set has $`m-4+1=m-3`$ vertices, contradicting $`\gamma_c=m-2`$.

**Fibers.** Every attachment now consists of three consecutive positions. Put $`c_i`$ and the outside vertices with attachment $`\{c_{i-1},c_i,c_{i+1}\}`$ in fiber $`i`$, using indices modulo $`m`$. The middle position of each triple is unique, so these fibers partition the graph.

Suppose two distinct vertices $`x,y`$ in equal or consecutive fibers are nonadjacent. Neither can be a cycle representative, by the definition of an attachment. Rotate and orient the indices so that $`x`$ belongs to fiber 0 and $`y`$ to fiber 0 or 1. Delete $`c_0,c_1`$ from the cycle and add $`x,y`$. Each added vertex has just one neighbor on the retained path: $`c_{m-1}`$ for fiber 0 and $`c_2`$ for fiber 1. Since $`xy`$ is absent, the induced graph is a path with two leaves attached, hence bipartite. Its order $`m`$ contradicts $`b=m-1`$. Each fiber is thus a clique, and consecutive fibers are completely joined.

It remains to exclude edges $`xy`$ between nonconsecutive fibers. Neither endpoint can be a representative. If their cyclic distance is at least three and $`x`$ belongs to fiber $`i`$, then $`y`$ sees neither $`c_{i-1}`$ nor $`c_{i+1}`$. These two nonadjacent vertices and $`y`$ give a claw at $`x`$.

If the distance is two, orient the cycle so that $`x,y`$ belong to fibers $`i,i+2`$ respectively. Delete the five representatives $`c_{i-2},\ldots,c_{i+2}`$ and add $`x,y`$. The remaining path is joined to $`y`$ through $`c_{i+3}`$, and $`y`$ is adjacent to $`x`$. The deleted vertex $`c_{i-2}`$ is covered by $`c_{i-3}`$, the next three by $`x`$, and $`c_{i+2}`$ by $`y`$. Any outside vertex missing the retained path has its entire triple among the five deleted positions. Its middle position must be $`i-1,i`$ or $`i+1`$, so it is covered by $`x`$ by the completeness just proved. This is a connected dominating set of order $`m-5+2=m-3`$, again impossible. The fibers therefore give precisely a clique blow-up.

**Converse.** Consider a clique blow-up of an odd cycle of order $`m\ge9`$. Project each vertex onto its cycle position. The image of a connected dominating set is connected because an edge projects either to a single position or to a cycle edge. It dominates the cycle because any unoccupied fiber can be dominated only from an adjacent fiber. A proper connected subset of a cycle is an interval in cyclic order. Its missing interval has length at most two, since otherwise an interior point of the gap would have no occupied neighbor. Conversely, one vertex from each of $`m-2`$ consecutive fibers suffices. Thus $`\gamma_c=m-2`$.

An induced bipartite set uses at most two vertices per fiber. Let $`A`$ be the positions used twice and $`Z`$ the positions left empty. Each neighbor of a doubled position must be empty to avoid a triangle. Hence $`A+1,A-1\subseteq Z`$.

- If $`A\ne\varnothing`$, the two translates each have size $`|A|`$. If they were equal, translating by one would give $`A+2=A`$. Since $`m`$ is odd, repeated shifts by two visit all positions. This would force every position to be doubled, contrary to the empty-neighbor condition. Thus $`|Z|\ge |A|+1`$.
- If $`A=\varnothing`$, at least one position is empty, since one vertex from every fiber induces the odd cycle.

The number of chosen vertices is therefore

```math
2|A|+(m-|A|-|Z|)=m+|A|-|Z|\le m-1.
```

Choosing one vertex from every fiber except one gives an induced path, so $`b=m-1`$. Substitution gives $`L_s+b=n-(m-2)+(m-1)=n+1`$.

Between distinct fibers the graph distance is the cyclic distance: a cycle path lifts to a path in the blow-up, and each step in the blow-up moves at most one cycle position. Distinct vertices within a fiber have distance one. Thus every vertex has eccentricity $`\lfloor m/2\rfloor`$. In particular, for $`D\ge4`$, a graph that is not self-centered (some eccentricity is less than $`D`$) cannot attain equality. By integrality and the order bound, it satisfies $`L_s+b\ge n+2`$.

## 4. The square-graph inequality

Every shortest path in $`G`$ can be traversed two edges at a time in $`G^2`$, and every square edge lifts to a walk of length at most two in $`G`$. Thus $`d_{G^2}(u,v)=\lceil d_G(u,v)/2\rceil`$. For $`v\in B(G^2)`$ with original eccentricity $`e`$, taking maxima gives

```math
\left\lceil e/2\right\rceil=\left\lceil D/2\right\rceil,\qquad e\le D.
```

When $`D`$ is odd this forces $`e=D`$; when $`D`$ is even, $`e=D-1`$ is also possible. If $`D\le2`$, then $`\deg_{G^2}(v)+D\le n-1+2=n+1`$. Otherwise $`e\ge2`$. On a shortest path of length $`e`$ starting at $`v`$, the vertices in positions $`3,\ldots,e`$ are distinct non-neighbors of $`v`$ in the square. Consequently

```math
\deg_{G^2}(v)+D\le n-1-(e-2)+D=n+1+(D-e).
```

For $`e=D`$ the order bound suffices. For $`e=D-1`$ we have even $`D\ge4`$ and a vertex of eccentricity less than $`D`$, so Section 3 gives the required $`L_s+b\ge n+2`$. Maximizing over $`v`$ proves the ambient bound. Restricting the neighbors to $`B(G^2)`$ cannot increase the degree.

For example, number $`P_5`$ in path order from 1 to 5. Then $`D=4`$ and $`B(G^2)=\{1,2,4,5\}`$. In the square these four vertices induce a path, of maximum degree two, whereas vertex 2 also sees vertex 3 and has ambient degree three. The original and strengthened right sides are thus 6 and 7.

## 5. Reproducibility and attribution

The [Lean package](lean/) checks the official statement, the ambient strengthening and both directions of the equality theorem. The [verification record](VERIFICATION.md) gives exact commit, toolchain, module coverage and transitive axiom details. Mark Claf supplied the mathematical proof outline and extended structural argument; OpenAI tools assisted with independent review, the converse argument, formalization, verification and drafting. See the repository's [licenses](../LICENSES.md).

**References.** E. DeLaViña and B. Waller, *Spanning Trees with Many Leaves and Average Distance*, Electronic Journal of Combinatorics 15(1), R33 (2008), [doi:10.37236/757](https://doi.org/10.37236/757). University of Houston–Downtown, [Written on the Wall II](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html), #182. [Argon Lab overview](https://extremal-combinatorics-lab-650ebf.gitlab.io/), comparison in Section 1.
