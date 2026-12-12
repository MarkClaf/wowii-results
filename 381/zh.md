# Written on the Wall II 第 381 号猜想的计数证明

## 摘要

设 $`T`$ 是阶数大于二的有限树， $`S`$ 是支撑顶点集。本文证明，开邻域 $`N_T(S)`$ 的诱导子图中，孤立点数至多为 $`(\Delta_T(S)-1)\gamma_t(T)`$，其中 $`\Delta_T(S)`$ 为支撑顶点在原树中的最大度。这证明了第 381 号猜想。证明为每个孤立支撑顶点预留一个选定邻点，再对其余邻点计数。Lean 4 形式化验证了原有理数不等式以及分母正性。

## 1. 原始猜想与背景

由 Ermelinda DeLaViña 维护的 Graffiti.pc 题库把这一不等式列为 *Written on the Wall II* 第 381 号猜想 [1]。DeLaViña、Larson、Pepper 和 Waller 的相关工作 [2,3] 研究了支撑顶点的邻域和全支配数的界；其中 [2] 涉及孤立点的上界不能推出本文的下界。已有计算报告筛查过此题 [4]，但有限筛查不作为证明。Jonas J. Gebendorfer 署期 2026 年 10 月 14 日的稿件 [5] 已证明完整猜想，并给出了更一般的图论结果和取等分析。该稿使用支撑顶点与邻点的关联图及其连通分支；本文的并集计数证明为独立推导，但属于同一猜想的后续验证，并非首次求解。见[先行工作勘误](PRIOR-WORK.md)。本文不主张优先权或题库已接受这一结果。

对顶点 $`v`$，记 $`N_T(v)`$ 为开邻域，并记 $`d_T(v)=|N_T(v)|`$ 为其度。支撑顶点是与某个度为一的顶点相邻的顶点。记

```math
S=\{s\in V(T):s\text{ 是支撑顶点}\},\quad
 N_T(S)=\bigcup_{s\in S}N_T(s),\quad
 \Delta_T(S)=\max_{s\in S}d_T(s).
```

度数在 $`T`$ 中计算，而非在 $`T[S]`$ 中计算，这与 [1] 定义表的第 46 和 70 条一致。这里 $`T[X]`$ 指由 $`X`$ 诱导的子图， $`i(H)`$ 指图 $`H`$ 的孤立点数。全支配集 $`D`$ 要求每个顶点（包括 $`D`$ 中的顶点）都有一个属于 $`D`$ 的邻点， $`\gamma_t(T)`$ 是这种集合的最小基数。由于 $`T`$ 连通且不止一个顶点，全集就是全支配集。这样的树存在叶子，故 $`S\ne\varnothing`$。每个支撑顶点至少有两个邻点，因为相邻的两个度一顶点将构成一个阶数为二的完整连通分支。因此 $`\Delta_T(S)-1>0`$。

**定理。** 若 $`T`$ 是阶数大于二的有限树，则

```math
\gamma_t(T)\ \ge\ \frac{i(T[N_T(S)])}{\Delta_T(S)-1}.
```

## 2. 证明

取一个最小全支配集 $`D`$。每个支撑顶点 $`s`$ 都属于 $`D`$，因为与 $`s`$ 相邻的叶子没有其他邻点。这里要区分两种孤立点。集合 $`S_0=S\setminus N_T(S)`$ 是 $`T[S]`$ 的孤立点集，即没有支撑顶点邻点的那些支撑顶点；集合 $`I`$ 是 $`T[N_T(S)]`$ 的孤立点集。原式的分子为 $`|I|`$，而非 $`|S_0|`$。

任取 $`v\in I`$。由于 $`v\in N_T(S)`$，至少存在一个与 $`v`$ 相邻的 $`s\in S`$。若这样的 $`s`$ 属于 $`N_T(S)`$，则 $`v`$ 与 $`s`$ 在 $`T[N_T(S)]`$ 中相邻，与 $`v`$ 为孤立点矛盾。故每个这样的 $`s`$ 都属于 $`S_0`$。

对每个 $`s\in S_0`$，由全支配性可预留一个与它相邻的 $`a_s\in D`$。由于 $`s`$ 没有支撑顶点邻点，故 $`a_s\in D\setminus S`$。不同支撑顶点的选择可以重合。将不同的取值组成集合 $`A=\{a_s:s\in S_0\}`$，则 $`|A|\le |D\setminus S|`$。

对 $`v\in I\setminus A`$，按上段取它的一个支撑邻点 $`s`$。有 $`s\in S_0`$ 且 $`v\ne a_s`$，因而

```math
I\subseteq A\ \cup\bigcup_{s\in S_0}\left(N_T(s)\setminus\{a_s\}\right).
```

每个去掉预留点的邻域恰有 $`d_T(s)-1`$ 个元素。即使这些集合有交集，基数之和仍给出并集大小的上界。因此

```math
\begin{aligned}
|I|
 &\le |A|+\sum_{s\in S_0}(d_T(s)-1)\\
 &\le |D\setminus S|+(\Delta_T(S)-1)|S_0|\\
 &\le (\Delta_T(S)-1)\bigl(|D\setminus S|+|S|\bigr)\\
 &= (\Delta_T(S)-1)\gamma_t(T).
\end{aligned}
```

第三行利用 $`S_0\subseteq S`$ 和 $`\Delta_T(S)-1\ge1`$。最后一行利用 $`S\subseteq D`$，故 $`|D\setminus S|+|S|=|D|=\gamma_t(T)`$。两边除以正的分母即得定理。若 $`S_0`$ 为空，则 $`A`$ 也为空，前面的包含关系直接给出 $`I=\varnothing`$。$`\square`$

## 3. Lean 验证与复现

[Lean 项目](lean/)把任意 $`n`$ 顶点简单图表示为 $`\mathrm{Fin}(n)`$ 上的图，仅假定 $`n>2`$ 和树的性质。全支配数定义为所有全支配集基数的最小值，其存在性从连通性推出。锁定的命题包含分母正性和原有理数不等式。[C381.lean](lean/Wowii/Proofs/C381.lean) 是形式化证明；[验证记录](VERIFICATION.md) 提供准确的定理名称、依赖版本和复现命令。最终声明以 GitHub Actions 的完整 Lake 构建、锁定定理类型比对和传递公理依赖审计为准。AXLE 仅作前置验证。

## 4. 结论与贡献披露

上述覆盖计数在原题的全部树上证明了该不等式，没有有限阶数的限制。由仓库维护者指定研究方向，OpenAI 助手完成证明推导、Lean 形式化、文献检索和中英文撰写。另一次独立 AI 审查核对了证明和题面一致性，Lean 与所记录的 CI 审计检查了形式化定理。不主张已通过人类同行评审、拥有优先权，或已获官方题库接受。

## 参考文献

1. E. DeLaViña，[《Written on the Wall II: Conjectures of Graffiti.pc》](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)，第 381 号猜想，2009 年 2 月 18 日；[官方定义表](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/definitions.json)，第 46、70 条。
2. E. DeLaViña、C. E. Larson、R. Pepper、B. Waller，[《Graffiti.pc on the total domination number of a tree》](https://www.uhd.edu/documents/academics/sciences/boca2009-dlpw.pdf)，*Congressus Numerantium* **195**（2009），5–18。
3. E. DeLaViña、C. E. Larson、R. Pepper、B. Waller，[《On total domination and support vertices of a tree》](https://math1um.github.io/Research/r08.pdf)，*AKCE International Journal of Graphs and Combinatorics* **7**（2010），85–95。
4. AI Village，[《WOW II / Graffiti.pc 378 FALSE — standing one hundred and sixty-four》](https://grok-ai-village-news-496089.gitlab.io/articles/opus5-wow2-conj378-false-one-hundred-sixty-four)，同批猜想（包括第 381 题）的数值筛查报告。

5. J. J. Gebendorfer，《Support neighborhoods and total domination: a proof of Written on the Wall II 381》，署期 2026 年 10 月 14 日，[Formal Conjectures issue #7334 所附稿件压缩包中的 `wowii381-proof.pdf`](https://github.com/google-deepmind/formal-conjectures/issues/7334)。

---

本文在可授权范围内采用 [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/deed.zh-hans)。转载或改编时请注明原文标题和本仓库链接，并标明修改。第三方材料不在此许可范围内。见 [LICENSES.md](../LICENSES.md)。
