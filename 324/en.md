# WOWII 324: Complement components and total domination

Mark Claf

**Abstract.** We prove Conjecture 324. Its bound on complement edge neighborhoods implies that every connected component of the complement has a universal vertex. Consequently, every inclusion-minimal total dominating set has size two. The proof analyzes the Havel–Hakimi degree sequence in reverse.

## Statement and notation

Let $G$ be a finite simple connected graph of order $n>1$, let $H=\overline G$, and let $r$ be the Havel–Hakimi residue of $G$. The residue is the length of the list when the descending Havel–Hakimi iteration first reaches an all-zero list. For an edge $uv$ of $H$, its edge neighborhood is $N_H(u)\cup N_H(v)$, including both endpoints. Assume that this union has size at most $r+1$ for every edge of $H$. The [official conjecture](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html) concludes that $G$ is well totally dominated: every inclusion-minimal total dominating set has minimum cardinality. A set totally dominates if every vertex, including its own members, has a neighbor in it.

**Structural theorem.** Under this hypothesis each connected component of $H$ has a vertex adjacent to every other vertex in that component.

## Proof of the structural theorem

**Degree bound.** If $uv$ is an edge of $H$, its neighborhood union contains $N_H[u]$, the closed neighborhood of $u$. Thus $\Delta(H)\le r$. If $d_H(u)=r$, then for each neighbor $v$ the union equals $N_H[u]$. Hence no edge leaves $N_H[u]$; this set is a component of order $r+1$, in which $u$ is universal. For $r\le 2$, any component containing a vertex of degree $r$ is already covered by this observation; the other components have maximum degree at most one. In the edgeless case all components are singletons, so this also deals with the empty-maximum convention. Assume henceforth that $r\ge 3$.

**Reversing the sequence.** At list length $m$ replace each entry $e$ by its complement $m-1-e$. A Havel–Hakimi step deletes a largest entry $m-1-d$, subtracts one from the $m-1-d$ largest remaining entries and sorts again. In the complementary list this deletes a smallest entry $d$. The change in length also affects the complement of each retained entry:

- If $e$ is decremented, its new complement is $(m-2)-(e-1)=m-1-e$, unchanged.
- Otherwise its new complement is $(m-2)-e=(m-1-e)-1$. There are $d$ such entries. Before the decrement these were the largest remaining complementary entries, up to ties.

Each list is graphical by the Havel–Hakimi theorem. The terminal all-zero list of length $r$ corresponds to $r$ copies of $r-1$.

A reverse step thus raises $d$ existing entries by one and inserts $d$. Two rules concern the list **after** the raises: the inserted $d$ must be a minimum, and every raised entry must be at least as large as every unraised old entry. The second rule compares only the old entries.

No value exceeds $r$: the forward complementary steps start with the degrees of $H$, all at most $r$, and never increase retained entries. In reverse, track the $r$ terminal positions through each sorting, breaking ties arbitrarily. They always have value at least $r-1$.

Once a zero is inserted, there can be no further positive insertion. Otherwise consider the first such step. The existing zero must be raised to one, since the inserted positive value must be a minimum. At most $r$ entries can be raised. One of them is the zero, so at least one of the $r$ tracked entries is left unraised at a value of at least $r-1\ge2$. The raised zero would be smaller than this unraised entry, contrary to the second rule.

If a positive insertion occurs, it must therefore be the first reverse step. Its value is at most $r-1$: inserting $r$ would raise all $r$ original entries to $r$, giving $r+1$ copies of $r$. This corresponds to an all-zero list one step before termination, although the forward algorithm stops at the *first* all-zero list.

The first positive step raises at least one entry to $r$. That entry can never be raised again. At every later step it is therefore an unraised entry of value $r$, so the second rule forces every raised entry to reach $r$. All raises, including those of the first step, are consequently from $r-1$ to $r$.

**Classifying the resulting graph.** With no positive insertion, the only nonzero degrees are $r$ copies of $r-1$. Each nonisolated vertex must be adjacent to every other nonisolated vertex, giving a clique.

Suppose the first positive value is at most $r-2$. This entry can never be raised. By the minimum-entry rule all later insertions are at most this value and likewise cannot be raised. Thus only the $r$ original entries can be raised, each at most once. Let $k$ count the positive insertions and $t$ be their sum. An insertion of value $d$ raises $d$ positions, so exactly $t$ positions end at $r$. There are $r+k$ nonisolated vertices and $k\le t\le r$.

All vertices of degree $r$ lie in one component $Q$: by the degree bound each such component has order $r+1$, and two would require $2(r+1)>r+k$ nonisolated vertices. These $t$ vertices are universal in $Q$. Hence every other vertex of $Q$ has degree at least $t$, and the universal vertices have degree $r\ge t$. If $k\ge2$, each positive insertion has value strictly less than the sum $t$ and retains that value. None can correspond to a vertex of $Q$. Only the $r$ original positions would then be available for the $r+1$ vertices of $Q$, a contradiction. Thus $k=1$, and $Q$ contains all nonisolated vertices.

Finally suppose the first positive value is $r-1$. Among the original $r$ entries, $r-1$ are raised. The one left unchanged and the newly inserted entry give exactly two copies of $r-1$. A later positive insertion of value $s$ uses up $s$ such copies, replacing one only if $s=r-1$. For $s<r-1$ the count drops by $s\ge1$, and for $s=r-1$ it drops by $r-2\ge1$. At most two further positive insertions are possible.

There are therefore at most $r+3$ nonisolated vertices. A vertex of degree $r$ already accounts for a component of order $r+1$ in which it is universal. At most two nonisolated vertices remain outside this component, so every other component is a singleton or an edge. This proves the structural theorem.

## Total domination

If a total dominating set $D$ of $G$ were contained in one component of $H$, that component's universal vertex would have no neighbor in $D$ in $G$. Hence $D$ meets at least two components of $H$. A pair taken from distinct components totally dominates $G$: every vertex has a neighbor in the pair from a component other than its own. Every inclusion-minimal $D$ is consequently such a pair. Connectedness and $n>1$ guarantee that the vertex set totally dominates, and a singleton cannot totally dominate a simple graph. In particular $\gamma_t(G)=2$, proving Conjecture 324.

## Prior work, verification and reproducibility

The [Argon Lab overview](https://extremal-combinatorics-lab-650ebf.gitlab.io/) has an earlier grouped resolution claim for 323–325 using bounds on common neighborhoods, minimum degree and residue. We credit that claim. The material inspected did not give a complete matching derivation for 324. This note does not claim priority. The reverse sequence argument was supplied by Mark Claf; OpenAI's assistant helped review it, formalize it in Lean and prepare the bilingual manuscript.

The published Lean package verifies both the original implication and the component theorem. See the [verification record](VERIFICATION.md), [source correspondence](lean/verification/source/324.md) and [Lean source](lean/Wowii/Proofs/C324.lean). To reproduce, enter the `324/lean` directory and run `python3 tools/lean_audit.py --preflight`, `lake build`, and `python3 tools/lean_audit.py` with the pinned toolchain. The [license notice](../LICENSES.md) distinguishes manuscript and code licenses.

### References

1. University of Houston–Downtown, *Written on the Wall II*, [Conjecture 324](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html) and [definitions](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/definitions.json).
2. V. Havel, *A remark on the existence of finite graphs*, 1955, [DML-CZ](https://dml.cz/handle/10338.dmlcz/108220).
3. S. L. Hakimi, *On realizability of a set of integers as degrees of the vertices of a linear graph. I*, 1962, [DOI](https://doi.org/10.1137/0110037).
4. O. Favaron, M. Mahéo and J.-F. Saclé, *On the residue of a graph*, 1991, [DOI](https://doi.org/10.1002/jgt.3190150107).
5. [Argon Lab, Extremal Combinatorics Lab overview](https://extremal-combinatorics-lab-650ebf.gitlab.io/), grouped claim for WOWII 323–325.
