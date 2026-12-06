# WOWII 第 241 号：全支配数的闭邻域分量下界

## 摘要

原不等式可以去掉向下取整。对于非空有限图的任意顶点子集，其闭邻域诱导子图的连通分量数至少比全支配集的大小少一。本文给出简短证明、取等构造和 Lean 审计。Jonas J. Gebendorfer 已在树的度二情形证明更强的两倍分量数下界，本文不主张首次解决原题。

## 原命题与约定

[UHD 题库第 241 号](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/conjectures.json)断言，树 $`T`$ 满足

```math
\gamma_t(T)\ge\left\lfloor c(T[N[S]])+\mathop{\mathrm{dist}}_{\mathrm{avg}}(C)\right\rfloor,
```

其中 $`S`$ 是度恰好为二的顶点集， $`N[S]`$ 是闭邻域， $`C`$ 是离心率最小的顶点集。[官方定义](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/definitions.json)第 61 条是中心顶点之间的非零距离的平均值，不是各顶点到中心的距离的平均值。若没有非零距离可取平均，本文明确约定该值为零。单顶点树没有全支配集，数值形式讨论非平凡树。

## 一般图的证明

设 $`G`$ 是非空有限简单图， $`S\subseteq V(G)`$， $`D`$ 是全支配集。 $`G[N[S]]`$ 的每个连通分量都含有某个 $`s\in S`$，因为闭邻域里不在 $`S`$ 中的顶点都有一个 $`S`$ 中的邻点。在每个分量内取一个这样的 $`s`$，再选它在 $`D`$ 中的一个邻点。这个邻点仍在同一分量内。不同分量之间没有边，因此选出的点互不相同，并组成独立集。但 $`D`$ 非空，且其中每个点都要有一个 $`D`$ 中的邻点，所以 $`D`$ 至少含一条边。选出的独立集必是 $`D`$ 的真子集。于是对任意非空无孤立点的图，

```math
\gamma_t(G)\ge c(G[N[S]])+1.
```

对任意整数 $`k\ge1`$，将星图 $`K_{1,k}`$ 的每条边细分一次，令 $`S`$ 为原来的 $`k`$ 个外围叶子。闭邻域诱导子图恰有 $`k`$ 条互不相接的边。星图的中心加上全部 $`k`$ 个细分点构成全支配集，因此取到等号。这是任意子集版本的紧例，不是树的度二子集版本的紧例。

## 回到树的原命题

树的任意两个中心顶点距离至多为一。若中心 $`x,y`$ 的离心率为 $`r`$ 且 $`d(x,y)\ge2`$，取 $`x`$ 通向 $`y`$ 的第一个邻点 $`z`$。删去边 $`xz`$ 后，若顶点 $`w`$ 在 $`z`$ 一侧，则 $`d(z,w)=d(x,w)-1\le r-1`$；若在 $`x`$ 一侧，则 $`d(y,w)=d(y,x)+d(x,w)`$，所以 $`d(z,w)=d(x,w)+1\le r-1`$。这样 $`z`$ 的离心率更小，矛盾。因此中心距离的平均值至多为一，将一般图下界用于度二集合即可证明原不等式，甚至不必取整。

[Gebendorfer，《Closed-Neighborhood Components, Open Packings, and Total Domination in Trees》](https://www.researchgate.net/publication/410896645_Closed-Neighborhood_Components_Open_Packings_and_Total_Domination_in_Trees)（2026 年 7 月）定理 1.1 已证明：非平凡树 $`T`$ 中，若 $`A`$ 只含度至少为二的顶点，则 $`\gamma_t(T)\ge2c(T[N[A]])`$。对 $`c\ge1`$，有 $`2c\ge c+1`$； $`c=0`$ 时结论显然。因此树的原题已可从先行工作推出。这里的短证还给出了适用于任意非空无孤立点图及任意顶点子集的加一界。

## 形式化验证

[Lean 源码](lean/Wowii/Proofs/C241.lean)与[审计记录](VERIFICATION.md)包含原题、去掉取整的版本及一般图加一界。上面的取等构造为数学证明，并非额外的 Lean 审计目标。AI 参与了复核、形式化和整理。

## 先行工作补记

[Gemini 4 Argon 的公开笔记](https://extremal-combinatorics-lab-650ebf.gitlab.io/)在第 241 号的树情形也给出了同一个分量论证：每个闭邻域分量至少取一个支配点，若恰好各取一个，则它们构成独立集，不可能是全支配集。这里另明确写出任意图版本、取等例和 Lean 审计，不主张首次给出树情形的这一证法。
