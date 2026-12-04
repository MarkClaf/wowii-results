# WOWII 324: Complement components and total domination

Mark Claf

**Abstract.** We prove Conjecture 324. Its bound on complement edge neighborhoods implies that every connected component of the complement has a universal vertex. Consequently, every inclusion-minimal total dominating set has size two. The proof analyzes the Havel–Hakimi degree sequence in reverse.

## Statement and notation

Let $G$ be a finite simple connected graph of order $n>1$, let $H=\overline G$, and let $r$ be the Havel–Hakimi residue of $G$. The residue is the length of the list when the descending Havel–Hakimi iteration first reaches an all-zero list. For an edge $uv$ of $H$, its edge neighborhood is $N_H(u)\cup N_H(v)$, including both endpoints. Assume that this union has size at most $r+1$ for every edge of $H$. The [official conjecture](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/wowiiaii.pdf#page=190) concludes that $G$ is well totally dominated: every inclusion-minimal total dominating set has minimum cardinality. A set totally dominates if every vertex, including its own members, has a neighbor in it.

**Structural theorem.** Under this hypothesis each connected component of $H$ has a vertex adjacent to every other vertex in that component.

## Proof of the structural theorem

**Degree bound.** If $uv$ is an edge of $H$, its neighborhood union contains $N_H[u]$, the closed neighborhood of $u$. Thus $\Delta(H)\le r$. If $d_H(u)=r$, then for each neighbor $v$ the union equals $N_H[u]$. Hence no edge leaves $N_H[u]$; this set is a component of order $r+1$, in which $u$ is universal. For $r\le 2$, any component containing a vertex of degree $r$ is already covered by this observation; the other components have maximum degree at most one. In the edgeless case all components are singletons, so this also deals with the empty-maximum convention. Assume henceforth that $r\ge 3$.

**Reversing the sequence.** At list length $m$, complement every entry $e$ to $m-1-e$. An original Havel–Hakimi step that removes the largest degree $m-1-d$ deletes the smallest complementary degree $d$. The $m-1-d$ entries decremented in the original list are unchanged in the complemented list at its new length $m-1$. The other $d$ entries, which were the largest remaining complementary entries up to ties, each decrease by one. Each list is graphical by the Havel–Hakimi theorem. The terminal complementary list consists of $r$ copies of $r-1$.

A reverse step therefore inserts a minimum entry $d$ and raises $d$ existing entries by one; the raised entries must constitute a largest selection after the raises, ignoring the newly inserted $d$. All entries stay at most $r$, because the complementary forward steps never increase a retained entry. The original $r$ positions can be tracked through the sorting and always have values at least $r-1$. No positive insertion can follow a zero insertion: it would have to raise an existing zero to one to meet the minimum-entry rule, leaving at least one of the $r$ tracked entries unraised at a value of at least two. That contradicts largest selection.

If there is a first positive insertion, its value is at most $r-1$. Inserting $r$ would raise all original entries and create $r+1$ entries all equal to $r$, corresponding to an all-zero predecessor in the original algorithm, which would already have stopped. After the first positive insertion there is an entry equal to $r$ that cannot be raised. The largest-selection rule then forces every later raised entry to reach $r$; the first positive step also raises only from $r-1$ to $r$.

**Classifying the resulting graph.** If there is no positive insertion, the nonisolated vertices form a clique of order $r$. If the first positive value is at most $r-2$, that inserted entry is never raised, so all later positive insertions have values at most that value. Only the original $r$ entries can be raised. Let $k$ be the number of positive insertions and $t$ their sum. There are $t$ vertices of degree $r$ and $r+k$ nonisolated vertices, with $k\le t\le r$. All the vertices of degree $r$ belong to one component $Q$: two such components would use $2(r+1)>r+k$ nonisolated vertices. Each of the $t$ vertices is universal in $Q$, so every vertex of $Q$ has degree at least $t$ (the universal vertices themselves have degree $r$). If $k\ge 2$, each inserted positive value is strictly smaller than $t$. None of these insertions can therefore represent a vertex in $Q$, leaving at most $r$ vertices for a component of order $r+1$. Hence $k=1$; $Q$ contains all nonisolated vertices.

If the first positive value is $r-1$, exactly two entries are still equal to $r-1$ just after the insertion. A later positive insertion of value $s$ consumes $s$ such entries and adds one back only when $s=r-1$. Since $r\ge 3$, each such insertion lowers the count by at least one. At most two more positive insertions occur. There are thus at most $r+3$ nonisolated vertices, of which $r+1$ belong to a component with a universal vertex. There are at most two nonisolated vertices outside that component, so the others are singletons or edges. This proves the structural theorem.

## Total domination

If a total dominating set $D$ of $G$ were contained in one component of $H$, that component's universal vertex would have no neighbor in $D$ in $G$. Hence $D$ meets at least two components of $H$. A pair taken from distinct components totally dominates $G$: every vertex has a neighbor in the pair from a component other than its own. Every inclusion-minimal $D$ is consequently such a pair. Connectedness and $n>1$ guarantee that the vertex set totally dominates, and a singleton cannot totally dominate a simple graph. In particular $\gamma_t(G)=2$, proving Conjecture 324.

## Prior work, verification and reproducibility

The [Argon Lab overview](https://extremal-combinatorics-lab-650ebf.gitlab.io/) has an earlier grouped resolution claim for 323–325 using bounds on common neighborhoods, minimum degree and residue. We credit that claim. The material inspected did not give a complete matching derivation for 324. This note does not claim priority. The reverse sequence argument was supplied by Mark Claf; OpenAI's assistant helped review it, formalize it in Lean and prepare the bilingual manuscript.

The published Lean package verifies both the original implication and the component theorem. See the [verification record](VERIFICATION.md), [source correspondence](lean/verification/source/324.md) and [Lean source](lean/Wowii/Proofs/C324.lean). To reproduce, enter the `324/lean` directory and run `python3 tools/lean_audit.py --preflight`, `lake build`, and `python3 tools/lean_audit.py` with the pinned toolchain. The [license notice](../LICENSES.md) distinguishes manuscript and code licenses.

### References

1. University of Houston–Downtown, *Written on the Wall II*, [Conjecture 324](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/wowiiaii.pdf#page=190) and [definitions](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/definitions.json).
2. V. Havel, *A remark on the existence of finite graphs*, 1955, [DML-CZ](https://dml.cz/handle/10338.dmlcz/108220).
3. S. L. Hakimi, *On realizability of a set of integers as degrees of the vertices of a linear graph. I*, 1962, [DOI](https://doi.org/10.1137/0110037).
4. O. Favaron, M. Mahéo and J.-F. Saclé, *On the residue of a graph*, 1991, [DOI](https://doi.org/10.1002/jgt.3190150107).
5. [Argon Lab, Extremal Combinatorics Lab overview](https://extremal-combinatorics-lab-650ebf.gitlab.io/), grouped claim for WOWII 323–325.
