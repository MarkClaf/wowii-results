# WOWII 第 342 号：孤立支撑点与湮灭数

## 原命题与出处

设 $`T`$ 是 $`n>2`$ 阶有限简单树， $`S`$ 是支撑顶点集合（与叶子相邻的顶点）， $`s_0`$ 是 $`T[S]`$ 的孤立顶点数。图 $`F`$ 的湮灭数 $`A(F)`$ 是使最小的 $`k`$ 个度数之和不超过 $`|E(F)|`$ 的最大 $`k`$。原题要求证明

```math
\gamma_t(T)\le A(\overline T)+\lceil s_0/2\rceil.
```

这里 $`\gamma_t`$ 是全支配数：每个顶点，包括全支配集自身的成员，都必须有邻居在集合内。原式取的是**补图**的湮灭数。见[官方第 342 条](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/conjectures.json)及[官方定义](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/definitions.json)。

DeLaViña、Larson、Pepper 与 Waller 已在 [《On total domination and support vertices of a tree》](https://math1um.github.io/Research/r08.pdf) 定理 4 中证明更强的上界 $`\gamma_t(T)\le(n+s_0)/2`$，载于 *AKCE International Journal of Graphs and Combinatorics* 7(1)，85–95（2010）。本文用另一条按深度染色的路线证明该已知上界，再推出第 342 号，不宣称首证。此前也已有[该猜想的 Lean 命题翻译](https://github.com/google-deepmind/formal-conjectures/issues/8787)。

## 按深度染色构造全支配集

令 $`L_1`$ 为与非孤立支撑顶点相邻的叶子，设 $`U=V(T)\setminus(S\cup L_1)`$。由于 $`n>2`$，两个叶子不能相邻，故 $`S`$ 与 $`L_1`$ 不相交。每个非孤立支撑点在 $`L_1`$ 中都有一个叶邻居，不同支撑点不能共享叶子。因此 $`|L_1|\ge |S|-s_0`$。

取一片叶子为根，将 $`U`$ 中深度为 $`d`$ 的顶点染为 $`\lfloor d/2\rfloor\bmod 2`$。先把全部 $`S`$ 放进全支配集。所有叶子（包括根）都已被支配。任取一个尚未被支配的顶点 $`x`$，它既不是根，也不是叶子，因此有父顶点和至少一个孩子。两者都不在 $`S`$，否则 $`x`$ 已被支配；两者也不在 $`L_1`$，因为如果 $`x`$ 邻接 $`L_1`$ 中的叶子，它本身就是非孤立支撑点，在 $`S`$ 内已有邻居。故父顶点和所选孩子均在 $`U`$。它们的深度分别为 $`d(x)-1`$ 和 $`d(x)+1`$，恰为不同颜色。因此把 $`S`$ 与**任一**颜色类合并，都是全支配集。取较小的颜色类，得到

```math
\gamma_t(T)\le |S|+\lfloor |U|/2\rfloor
\le \lfloor(n+s_0)/2\rfloor.
```

也可以在辅助图中，为每个未被支配的顶点连起其父顶点与所选孩子。更一般地，任选两个合格邻居也行：每条辅助边的两个端点位于原树二分的同一侧，负责选择这条边的顶点位于另一侧。不同顶点不会选出同一对端点，否则原树出现四环。于是辅助图的环会提升成原树中的简单环，不可能出现。深度法直接给出了选父子时的二染色。

## 单独推出第 342 号

任意 $`n`$ 阶图 $`F`$ 都满足 $`A(F)\ge\lfloor n/2\rfloor`$：取两个互不相交、大小都为 $`\lfloor n/2\rfloor`$ 的顶点集。它们的度数和合计至多为 $`2|E(F)|`$，至少一组的度数和不超过 $`|E(F)|`$；同样个数的最小度数之和不会更大。对 $`F=\overline T`$ 应用这个事实，再用

```math
\lfloor(n+s_0)/2\rfloor\le\lfloor n/2\rfloor+\lceil s_0/2\rceil
```

便得到原式。

## 验证与贡献

[共用验证记录](../342-344/VERIFICATION.md)收录最终 GitHub Actions 审计和复现命令；两个原命题在同一 Lean 包中分别核验。Mark Claf 提供了辅助图证明思路并指出已知上界的出处。OpenAI 模型协助发展按深度染色的证明、独立复核、形式化和编写中英文说明。
