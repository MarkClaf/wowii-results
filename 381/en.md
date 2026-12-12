# A counting proof of Written on the Wall II Conjecture 381

## Abstract

Let $`T`$ be a finite tree of order greater than two and $`S`$ its set of support vertices. We prove that the number of isolated vertices in the graph induced by the open neighborhood $`N_T(S)`$ is at most $`(\Delta_T(S)-1)\gamma_t(T)`$, where $`\Delta_T(S)`$ is the largest degree in $`T`$ attained by a support vertex. This proves Conjecture 381. The proof counts the neighbors of isolated supports after reserving one chosen neighbor for each such support. A Lean 4 formalization verifies the original rational inequality and positivity of its denominator.

## 1. Statement and context

Graffiti.pc, maintained by Ermelinda DeLaViña, records this inequality as Conjecture 381 in *Written on the Wall II* [1]. Related work by DeLaViña, Larson, Pepper, and Waller [2,3] investigates support neighborhoods and bounds for total domination. In particular, the upper bounds involving isolates in [2] do not give the lower bound considered here. A previous computational report screened this conjecture [4]; finite screening is not used as a proof. Jonas J. Gebendorfer’s manuscript dated 14 October 2026 [5] already proves this full conjecture, and also gives a stronger general-graph result and a sharpness analysis. Its argument uses the connected components of a support–neighbor incidence graph. The short set-union argument presented here was developed independently but is a later verification of the same conjecture, not a first solution. See the [prior-work correction](PRIOR-WORK.md). We make no claim of priority or official acceptance.

For a vertex $`v`$, write $`N_T(v)`$ for the open neighborhood and $`d_T(v)=|N_T(v)|`$ for its degree. A support vertex is adjacent to a vertex of degree one. Write

```math
S=\{s\in V(T):s\text{ is a support vertex}\},\quad
 N_T(S)=\bigcup_{s\in S}N_T(s),\quad
 \Delta_T(S)=\max_{s\in S}d_T(s).
```

The degree is taken in $`T`$, not in $`T[S]`$, in agreement with glossary entries 46 and 70 of [1]. Here $`T[X]`$ means the subgraph induced by $`X`$. Let $`i(H)`$ denote the number of isolated vertices of a graph $`H`$. A total dominating set $`D`$ requires every vertex, including those of $`D`$, to have a neighbor in $`D`$, and $`\gamma_t(T)`$ is the minimum cardinality of such a set. The entire vertex set is total dominating since $`T`$ is connected and has more than one vertex. Such a tree has a leaf, so $`S\ne\varnothing`$. Every support has degree at least two: two adjacent vertices of degree one would constitute an entire connected component of order two. In particular $`\Delta_T(S)-1>0`$.

**Theorem.** If $`T`$ is a finite tree of order greater than two, then

```math
\gamma_t(T)\ \ge\ \frac{i(T[N_T(S)])}{\Delta_T(S)-1}.
```

## 2. Proof

Let $`D`$ be a minimum total dominating set. Every support $`s`$ belongs to $`D`$, because a leaf adjacent to $`s`$ has no other neighbor. We distinguish two sets of isolated vertices. The set $`S_0=S\setminus N_T(S)`$ consists of the isolates of $`T[S]`$, that is, the supports with no support neighbor. The set $`I`$ consists of the isolates of $`T[N_T(S)]`$. It is $`|I|`$, not $`|S_0|`$, that occurs in the numerator.

Every $`v\in I`$ lies in $`N_T(S)`$, so there is at least one $`s\in S`$ adjacent to $`v`$. If such an $`s`$ belonged to $`N_T(S)`$, then $`v`$ and $`s`$ would be adjacent in $`T[N_T(S)]`$, a contradiction. Hence each such $`s`$ belongs to $`S_0`$.

For each $`s\in S_0`$ reserve one neighbor $`a_s\in D`$, which exists by total domination. Since $`s`$ has no support neighbor, $`a_s\in D\setminus S`$. The choices may coincide. We count their distinct values in $`A=\{a_s:s\in S_0\}`$, so $`|A|\le |D\setminus S|`$.

For $`v\in I\setminus A`$ take a support neighbor $`s`$ as above. Then $`s\in S_0`$ and $`v\ne a_s`$, proving the inclusion

```math
I\subseteq A\ \cup\bigcup_{s\in S_0}\left(N_T(s)\setminus\{a_s\}\right).
```

Each remaining neighborhood has exactly $`d_T(s)-1`$ elements. They need not be disjoint: summing their sizes gives an upper bound. Consequently

```math
\begin{aligned}
|I|
 &\le |A|+\sum_{s\in S_0}(d_T(s)-1)\\
 &\le |D\setminus S|+(\Delta_T(S)-1)|S_0|\\
 &\le (\Delta_T(S)-1)\bigl(|D\setminus S|+|S|\bigr)\\
 &= (\Delta_T(S)-1)\gamma_t(T).
\end{aligned}
```

The third line uses $`S_0\subseteq S`$ and $`\Delta_T(S)-1\ge1`$. The last uses $`S\subseteq D`$, so $`|D\setminus S|+|S|=|D|=\gamma_t(T)`$. Division by the positive denominator proves the theorem. If $`S_0`$ is empty, then so is $`A`$, and the displayed inclusion gives $`I=\varnothing`$. $`\square`$

## 3. Lean verification and reproducibility

The [Lean package](lean/) represents an arbitrary $`n`$-vertex simple graph as a graph on $`\mathrm{Fin}(n)`$, and assumes exactly $`n>2`$ and the tree property. It defines the domination minimum over all total dominating sets and derives its existence from connectedness. The frozen target states denominator positivity and the original inequality over $`\mathbb Q`$. The proof is in [C381.lean](lean/Wowii/Proofs/C381.lean); the [verification record](VERIFICATION.md) gives the precise audited target, dependency pins, and commands. The final check used GitHub Actions to execute the full Lake build, compare the locked theorem type and audit its transitive axioms. AXLE was used as a preliminary verifier.

## 4. Conclusion and contribution disclosure

The covering count proves the full inequality on its original tree domain without a finite-order restriction. An OpenAI assistant developed the proof and Lean formalization, researched the sources, and prepared both language versions at the direction of the repository maintainer. A separate AI review checked the proof and statement correspondence. Lean and the recorded CI audit check the formal theorem. Human peer review, original priority, and official catalogue acceptance are not asserted.

## References

1. E. DeLaViña, [*Written on the Wall II: Conjectures of Graffiti.pc*](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html), conjecture 381, 18 February 2009; [official definitions](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/definitions.json), entries 46 and 70.
2. E. DeLaViña, C. E. Larson, R. Pepper and B. Waller, [*Graffiti.pc on the total domination number of a tree*](https://www.uhd.edu/documents/academics/sciences/boca2009-dlpw.pdf), *Congressus Numerantium* **195** (2009), 5–18.
3. E. DeLaViña, C. E. Larson, R. Pepper and B. Waller, [*On total domination and support vertices of a tree*](https://math1um.github.io/Research/r08.pdf), *AKCE International Journal of Graphs and Combinatorics* **7** (2010), 85–95.
4. AI Village, [*WOW II / Graffiti.pc 378 FALSE — standing one hundred and sixty-four*](https://grok-ai-village-news-496089.gitlab.io/articles/opus5-wow2-conj378-false-one-hundred-sixty-four), numerical screening report for the same batch, including 381.

5. J. J. Gebendorfer, *Support neighborhoods and total domination: a proof of Written on the Wall II 381*, manuscript dated 14 October 2026, [`wowii381-proof.pdf` in the manuscript archive linked from Formal Conjectures issue #7334](https://github.com/google-deepmind/formal-conjectures/issues/7334).

---

License for this write-up: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), to the extent licensable. Cite this repository and the title when reusing it; identify modifications. The license does not extend to third-party material. See [LICENSES.md](../LICENSES.md).
