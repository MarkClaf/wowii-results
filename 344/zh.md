# WOWII 第 344 号：叶子附着与支撑分量

## 原命题与出处

设 $`T`$ 是 $`n>2`$ 阶有限简单树， $`L`$ 为叶子集合， $`S=N(L)`$ 为支撑顶点集合。令 $`c`$ 为 $`T[S\cup L]`$ 的连通分量数， $`s_0`$ 为 $`T[S]`$ 中的孤立顶点数。记 $`\gamma_t`$ 为全支配集的最小大小， $`A(F)`$ 为使图 $`F`$ 中最小的 $`k`$ 个度数之和不超过 $`|E(F)|`$ 的最大 $`k`$。[官方第 344 条](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/conjectures.json)要求证明

```math
\gamma_t(T)\le A(\overline T)+c-1
```

这是 DeLaViña、Larson、Pepper 与 Waller 在 [《On total domination and support vertices of a tree》](https://math1um.github.io/Research/r08.pdf) 定理 4 中已证明的更强上界的推论。该文载于 *AKCE International Journal of Graphs and Combinatorics* 7(1)，85–95（2010）。这里给出另一种构造，并验证第 344 号这一推论。不宣称结论或 Lean 命题翻译首次出现；已有[先行命题翻译](https://github.com/google-deepmind/formal-conjectures/issues/8787)。

## 先得到一个辅助上界

令 $`L_1`$ 为与非孤立支撑顶点相邻的叶子，设 $`U=V(T)\setminus(S\cup L_1)`$。因为相邻的两个叶子在连通树中只能构成二阶树， $`S`$ 与 $`L_1`$ 不相交。每个非孤立支撑点对 $`L_1`$ 贡献一片不同的叶子，故 $`|L_1|\ge |S|-s_0`$。

以一片叶子为根，将 $`U`$ 按深度 $`d`$ 的 $`\lfloor d/2\rfloor\bmod2`$ 染色。所有叶子都已被 $`S`$ 支配，未被支配的顶点既不是根也不是叶子，因而有父顶点和孩子。它们不在 $`S`$，也不在 $`L_1`$，因为 $`L_1`$ 中任一叶子的邻居已经被另一支撑顶点支配。父顶点与孩子的深度相差二，颜色相反。所以把 $`S`$ 与任一颜色类合并都可以全支配；选较小的颜色类，得到

```math
\gamma_t(T)\le |S|+\lfloor |U|/2\rfloor\le\lfloor(n+s_0)/2\rfloor
```

任意 $`n`$ 阶图 $`F`$ 中，取两个互不相交、各有 $`\lfloor n/2\rfloor`$ 个顶点的集合。两组的度数和至少有一组不超过总度数的一半，也就是 $`|E(F)|`$。所以 $`A(F)\ge\lfloor n/2\rfloor`$。再比较取整，可得

```math
\gamma_t(T)\le A(\overline T)+\lceil s_0/2\rceil
```

## 分量数与星图例外

当 $`n>2`$ 时，每片叶子都不在 $`S`$ 中，且有唯一的邻居，邻居位于 $`S`$。把叶子接回，既不会把 $`T[S]`$ 的两个分量连在一起，也不会新增分量。因此 $`c`$ 也是 $`T[S]`$ 的分量数，故 $`s_0\le c`$。

若 $`c\ge2`$，则 $`\lceil s_0/2\rceil\le\lceil c/2\rceil\le c-1`$，代入辅助上界即得原式。若 $`c=1`$ 且支撑子图没有孤点，则 $`s_0=0`$，原式也直接成立。只剩 $`c=1`$ 且有孤立支撑点的情形。一个连通图有孤点，只能是单顶点图，所以原树只有一个支撑点，必是星图：若直径至少为三，直径路径两端的叶子就会有不同的支撑点。星图的全支配数为 2，选中心和任意一片叶子即可，而单点集合不能全支配。其补图为 $`K_1\cup K_{n-1}`$，最小两个度数之和为 $`n-2`$，对于 $`n\ge3`$ 不超过边数 $`\binom{n-1}{2}`$。因此 $`A(\overline T)\ge2`$，三阶也不例外。这时 $`c-1=0`$，原式仍成立。

## 验证与贡献

[共用验证记录](../342-344/VERIFICATION.md)给出分别核验两个原命题的最终 GitHub Actions 审计与 Lean 包。形式化利用每个孤立支撑点及其邻接叶子所成的封闭区域，证明所需的分量数不等式，并处理单支撑点情形。Mark Claf 提供证明思路并指出先行定理；OpenAI 模型协助独立复核、构造、形式化及中英文说明。
