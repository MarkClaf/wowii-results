# Prior-work correction / 先行工作勘误

The first release missed [Koyar Afrasyab's complete November 2026 manuscript](https://github.com/KAVentures/Graffiti.pc.c179/blob/main/conjectures/c157/paper/paper.tex). The [official UHD commentary for entry 157](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/comments.json) records it as submitted on 25 November 2026 and not yet reviewed in the note dated 27 November. We read the manuscript and verified that it addresses the same original statement, uses the same BFS last-layer argument, and proves the binomial and inverse integer refinements. Its stated sharp examples use triangular edge counts.

初版漏查了 Koyar Afrasyab 的 2026 年 11 月原稿。UHD 实时评论记载其于 11 月 25 日提交，11 月 27 日的评论注明尚待审阅。我们已读原稿，确认它证明了同一原命题、采用同一 BFS 最外层论证，并给出二项式界及整数反解。原稿给出的紧例对应三角数。

This repository contains a later independent Lean verification of the original result and a paper construction realizing the stronger integer bound for every positive radial edge count. No claim of priority or official acceptance is made; the checked Lean proof and its audit are unchanged.

本仓库保留后来独立完成的 Lean 验证，以及文中对每个正径向边数达到加强版整数界的构造。不宣称首证或官方采纳；Lean 证明和审计未改动。
