# 全支配数与平均叶距离：WOWII 第 356 号猜想的证明

## 摘要

对一棵至少有三个顶点、直径为 $`D`$ 的树，非叶顶点到最近叶子的平均距离至多为 $`(\lfloor D/2\rfloor+1)/2`$。将它与全支配数的直径下界结合，可以证明 Written on the Wall II 第 356 号猜想，并得到最优的普适系数 2。原猜想和系数 2 的加强版均已在 Lean 4 中验证。

## 原命题与先行工作

设 $`T`$ 是至少有三个顶点的有限简单树， $`C`$ 为中心集合， $`L`$ 为度一顶点集合。令 $`d(v,L)=\min_{\ell\in L}d(v,\ell)`$，并用 $`\mu`$ 表示对所有 $`v\notin L`$ 取平均得到的距离。按原题 [1] 的记号， $`\mu=\mathop{\mathrm{dist}}_{\mathrm{avg}}(L)`$：官方定义 109 只平均到集合的正距离，不是对所有含叶子的点对取平均。全支配数 $`\gamma_t(T)`$ 是全支配集的最小大小；全支配要求每个顶点（包括集合自己的成员）都有一个邻居在集合内。

**定理。** 若 $`D`$ 是直径，且 $`h=\lfloor D/2\rfloor`$，则

```math
|C|\mu\ \le\ 2\mu\ \le\ h+1\ \le\ \gamma_t(T).
```

比较最左与最右两项即得第 356 号猜想。右侧全支配数下界已有先行工作：DeLaViña、Liu、Pepper、Waller 与 West 给出了以中心集合离心率表述的下界 [2, 3]，用于树时恰为 $`h+1`$。本文也给出该下界的直接证明。最后一次核对时，官方第 356 条评论未列出证明；定向文献及形式化检索未找到同一完整结论的先行证明，但这不确立首证或官方采纳。

## 全支配数的直径下界

一条最长路径有 $`D+1`$ 个顶点。路径上的顶点在路径里最多有两个邻居，否则会有弦而产生环；路径外的顶点在路径里最多有一个邻居，否则同样会产生环。因此，一个大小为 $`s`$ 的全支配集最多覆盖这条路径上的 $`2s`$ 个顶点。故 $`\gamma_t(T)\ge\lceil(D+1)/2\rceil=h+1`$。

## 平均叶距离的上界

固定端点为 $`a,b`$ 的直径路径。对任意顶点 $`x`$，沿它到 a 的唯一道路前进，设与直径路径的首个交点为 $`w`$。由树中路径唯一， $`x`$ 到路径上任一点的距离都可沿 $`w`$ 相加。若 $`t=d(a,w)`$、 $`q=d(x,w)`$，直径的最大性给出 $`q\le\min(t,D-t)`$。

由此也能得到下面要用的中心和深度性质。若两个顶点的投影坐标为 $`t\le t'`$，经两个投影连接的路线长度至多是两个偏移距离之和再加 $`t'-t`$；第二个偏移距离至多为 $`D-t'`$，所以路线长度至多为第一个顶点到 $`b`$ 的距离。若 $`t\ge t'`$，对称地用它到 $`a`$ 的距离作上界。于是任意 $`x`$ 的离心率是 $`\max(d(x,a),d(x,b))`$。特别地，当 $`D=2h`$，中心恰是坐标为 $`h`$ 的中点；当 $`D=2h+1`$，中心恰是坐标为 $`h,h+1`$ 的两个相邻中点。因为要使 $`\max(q+t,q+D-t)`$ 最小，必须 $`q=0`$ 且 $`t`$ 是中点坐标。到较近中点的距离至多为 $`h`$：若 $`t\le h`$，用 $`q+h-t\le h`$；若 $`t\ge D-h`$，用 $`q+t-(D-h)\le h`$。 $`h`$ 和 $`D-h`$ 之间没有其他整数坐标。

单中心时以中心为根；双中心时删掉中心边，以两端为根。两种情况下，各根所在的分量深度都至多是 $`h`$。每个原树非叶都至少有一个孩子：非根非叶只有一个父顶点；由树至少有三个顶点，每个中点根都至少有一个沿直径路径向外的邻居。

为每个非叶任选一个孩子。选中的边构成顶点互不相交的向下链：每个顶点至多有一条选中的入边，每个非叶恰有一条选中的出边。每条链都终止于原树的一片叶子。若一条链有 $`k`$ 个非叶，就有 $`k`$ 条边，所以 $`k\le h`$。用链末叶子作为最近叶子的一个备选，该链的非叶对 $`d(v,L)`$ 总和的贡献至多是

```math
1+2+\cdots+k=\frac{k(k+1)}2\le\frac{k(h+1)}2.
```

对全部链求和，得到 $`2\mu\le h+1`$。再用 $`|C|\le2`$ 和 $`\mu\ge0`$，整个定理得证。

## 等价的望远镜求和与紧例

Lean 证明使用等价的计算：令 $`k(v)`$ 为从 $`v`$ 沿选定孩子走到链末叶子的步数。于是 $`0\le k(v)\le h`$，非叶 $`v`$ 的孩子满足 $`k(\mathrm{child}(v))=k(v)-1`$。设 $`f(k)=k(k-h)`$，则 $`f(k)-f(k-1)=2k-(h+1)`$；沿各链作望远镜求和，得到 $`f(k_{\rm start})-f(0)\le0`$。由 $`d(v,L)\le k(v)`$，得到同一个平均上界。这里的链步数并未被当作最近叶距离。

取 $`T=P_{4k}`$， $`k\ge1`$。直径下界给出 $`\gamma_t(T)\ge2k`$；每连续四个顶点选中间两个，便得到大小为 $`2k`$ 的全支配集。因此 $`\gamma_t(T)=2k`$。非叶顶点的最近叶距离中， $`1,\ldots,2k-1`$ 各出现两次，平均值为 $`k`$。此外 $`|C|=2`$。所以普适系数 2 不能提高，这个无穷族在原猜想中也取到等号。

## 验证与贡献

[验证记录](VERIFICATION.md)给出 GitHub Actions 最终审计和复现命令。Lean 包含系数 2 的定理和原命题；上面的等号族以独立数学论证给出。另有可选的[核对脚本](lean/tools/crosscheck356.py)，用 Prüfer 序列枚举 3 至 7 阶全部 18,247 张带标号树，再用整数运算检查全部全支配子集；它只是交叉核对，不是证明前提。

Mark Claf 提供了直径与路径分解的证明提纲，并确定验证和发布方向。OpenAI 模型协助完善论证、独立数学复核、Lean 形式化和整理两份稿件。

## 参考文献

1. E. DeLaViña，[《Written on the Wall II: Conjectures of Graffiti.pc》第 356 条](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/conjectures.json)及[官方定义 109](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/definitions.json)，休斯敦大学市中心分校。
2. E. DeLaViña、Q. Liu、R. Pepper、B. Waller 与 D. B. West，[《Some conjectures of Graffiti.pc on total domination》](https://www.uhd.edu/documents/academics/sciences/total-dom-2007.pdf)。
3. E. DeLaViña、C. E. Larson、R. Pepper 与 B. Waller，[《Graffiti.pc on the total domination number of a tree》定理 3](https://www.uhd.edu/documents/academics/sciences/boca2009-dlpw.pdf#page=5)，*Congressus Numerantium* 195（2009），5–18。

## 查重补记

[Argon Lab](https://extremal-combinatorics-lab-650ebf.gitlab.io/)按定义 109 也列出了该结论，但所写的距叶分层单调性不成立：把长度为 1、4、4 的三条路径接在同一个端点，到最近叶子距离为 1 的有三个顶点、距离为 2 的反有四个。这不是原猜想的反例，本文证明也不依赖这一步。
