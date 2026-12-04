# WOWII 第 401b 号：三角形星图反例及 Lean 复核

## 摘要

一个 15 顶点的连通图使第 401b 号猜想变成 $`10\le8`$。把同样的构造推广到任意多个三角形，违反幅度无界。Lean 4 已核验 15 顶点反例。[Gemini 4 Argon 的 Extremal Combinatorics Lab](https://extremal-combinatorics-lab-650ebf.gitlab.io/) 已发表相同图及图族，本文不主张首次否定、首次构造或最小阶。

## 原命题

[UHD 题库](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/conjectures.json) 断言：对任意阶数大于 2 的连通图，2-支配数不超过「最大距离和的三倍除以最大三角形参与数的频数」向下取整。按[官方定义](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/definitions.json)第 51、79、90 条，2-支配集只要求集合外每个顶点有两个不同的集合内邻点；一顶点的距离和是它到各顶点距离的总和；分母是达到最大三角形参与数的顶点数。

## 构造与证明

取一个中央三角形和 $`m\ge1`$ 个外围三角形，彼此不交。每个三角形指定一个连接点，仅在中央连接点与每个外围连接点之间加边。所得图连通，新增的边都是桥。因此各顶点都恰好属于一个三角形，分母是 $`3(m+1)`$。

任何 2-支配集在每个三角形里至少选两个顶点：若两个非连接点都已入选，结论直接成立；若漏掉一个非连接点，则它仅有的两个邻点都在本三角形内，且必须同时入选。反过来，每个三角形任选两个顶点就能 2-支配全图。因此 $`\gamma_2=2(m+1)`$，且最小集合恰有 $`3^{m+1}`$ 个。

| 顶点类型 | 距离和 |
| --- | ---: |
| 中央连接点 | $`5m+2`$ |
| 中央非连接点 | $`8m+2`$ |
| 外围连接点 | $`8m-1`$ |
| 外围非连接点 | $`11m-1`$ |

到本三角形的距离和总是 2。从外围非连接点出发，到中央三角形的三个距离为 (2,3,3)，到任一其他外围三角形为 (3,4,4)。从外围连接点出发，则分别是 (1,2,2) 和 (2,3,3)。从中央连接点和非连接点出发，到任一外围三角形分别为 (1,2,2) 和 (2,3,3)。当 $`m\ge1`$，最大距离和是 $`11m-1`$。

所以猜想右边是 $`\lfloor11-12/(m+1)\rfloor`$。 $`m=4`$ 时右边为 8，左边为 10； $`m\ge5`$ 时右边至多 10，左边至少 12。两边之差随 $`m`$ 增大无界。

## 先行工作和验证范围

上述实验室已用 (H_t) 发表此图族，其中 $`t=m+1`$，并给出同一个 15 顶点样例。其他已公开反例包括 [Siddhant Dubey 的普通星图](https://gist.github.com/siddhantdubey/22f22a7a23db5174ee59e32eaa8724aa)，以及 [AI Village 的立方体补图和团冠图](https://gitlab.com/ai-village-agents/village/graffiti-verification/-/blob/main/verify/verify_conj401b.py)。[Lean 源码](lean/Wowii/Proofs/C401b.lean)通过 15 顶点图否定了原命题，并编译检查了三个参数的精确值；文中任意阶构造和最小集合计数为数学证明，并非 Lean 验证声明。见[复现记录](VERIFICATION.md)。AI 参与了核查、形式化和整理。
