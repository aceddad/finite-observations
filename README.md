# 有限观测 · Finite Observations

[English](README.en.md) · [326 个研究主题](ROADMAP.md) · [论文与先行工作](REFERENCES.md) · [证据与勘误](EVIDENCE.md)

**只保留部分观测，能把目标恢复到多准？要达到给定精度，至少需要保留什么？**

**新结果 · 一百张候选图比两张难多少？** 已知候选表，固定同一份参考，每轮在三个比例下各读一组三点内积。撤去“真图在给定两张中”的提示，最坏轮数比是 $\Theta(\log M)$。若允许图集在 $d$ 维仿射空间里含有相对开集，则最坏比为 **$\Theta(\min(\log M,d))$**。这里 $M$ 是候选数， $d$ 指图能独立变化的方向数。两项均要求逐候选成功率至少为 $2/3$。

[百图构造与对数界](mathematics/pair-to-list.md) · [给定候选表怎样估算](mathematics/pair-profile.md) · [维数上限与下界](mathematics/dimension.md) · [问题定义与进度](NEXT.md)

**原图间距固定，也能这么难吗？** 可以。构造中 100 张图的 4,950 对积分绝对距离都恰为 1/2，全表所需轮数仍可超过最难配对的 2.18 倍。结论允许明暗变化越来越快。[连续条纹构造与证明](mathematics/fixed-separation.md) · [闭路核对](checks/fixed_separation.py)

**同为 100 张图，最难一对同为 $k$ 轮。** 对每个充分大的整数 $k$，有两套原图两两相距 1/2 的表。全表轮数除以 $k$，当 $k$ 增长时分别趋向约 **5.040** 和 **23.711**。两套表的观测端分别接近等间距直线和正单纯形。[逐候选证明与弱信号锐界](mathematics/gaussian-100.md) · [可复算的数值区间](checks/gaussian_100.py)

[稀有球冠构造](mathematics/rare-caps.md) 说明单轮信息趋零时仍可能发生非正态极限。[分层能量界](mathematics/visible-energy.md) 解释哪些高频变化很难被内积记录看见。

**进一步的书面论证，待独立复核。** 每一对的最低轮数都相同，仍可能有一套表超过弱信号下的正态锐界。这里证明的是严格差距，未给出实际效应大小。[中文导读](mathematics/beyond-zh.md) · [英文证明与审查重点](mathematics/beyond-gaussian.md)

## 恢复前十层球谐，最少要亮起几层参考？

在固定的三比例实验中，即使未知分布含任意高频，要求前十层系数的最坏均方误差达到 $O(1/n)$，也只需 **9 层**参考。第 11–19 层能达到，8 层不够。这里 $n$ 是轮数，常数依赖选定的参考。层数与样本数分别计算。

[一般公式与条件](mathematics/anchor-zh.md) · [英文证明](mathematics/reference-layers.md) · [参考系数表](checks/anchor10.json) · [用分数解一个例子](checks/anchor_cartesian.py)

**噪声代价。** 若未知密度在 $[1/2,3/2]$，参考偏离均匀值至多 $0<a\le1/2$ 且只占目标以上的频率，恢复前 $D$ 层的最优最坏总均方误差为 $\Theta(\min(1,D^5/(na^4)))$。允许参考任意选频时，已知 $n\ge D^5/a^6$ 足够取得同阶界。[中文导读](mathematics/noise-zh.md) · [能量与统计界](mathematics/reference-noise.md) · [全样本量证明](mathematics/equal-shell-packing.md) · [两份九层设计的精确比较](checks/anchor_trace.py)

## 由切面控制高维覆盖数

如果一个集合在欧氏单位球中，几乎所有余维不超过 $n$ 的仿射切面至多留下 $K$ 个路径连通分支，更高余维的切面几乎都落空，需要多少个半径为 $\varepsilon$ 的球才能把它覆盖？我们给出了**与环境维数无关**的上界。书面证明讨论 Zhang 与 Kileel 预印本中猜想 2.8 在固定参数下的读法。Lean 核验了独立仿射方程和固定平面随机刚体运动两种表述，常数较宽。

[中文导读](mathematics/slices-zh.md) · [英文证明与量词](mathematics/affine-slices.md) · [Lean 定理](lean/AffineSlices/AffineSlices.lean) · [复验范围](lean/AffineSlices/README.md)

## 独立观测能积累多少辨别力？

考虑两种假设。在每种假设下，各次观测相互独立，但可以有不同的分布。记第 $i$ 次观测在两种假设下的总变差距离为 $\delta_i$，所有观测合在一起的总变差距离为 $D$。对任意有限次观测，

```math
D \ge \underbrace{(2\Phi(1)-1)}_{\approx\,0.68268949}
\min\left\lbrace 1,\sqrt{\sum_i\delta_i^2}\right\rbrace.
```

$\Phi$ 是标准正态分布函数。**这个系数无法统一提高。** 例如，当各次距离的平方和为 1、两种假设等可能时，最佳判断的平均正确率至少为 **84.13%**。即使每次观测只有两种取值，也能构造出任意接近这个下限的例子。

[定理与证明路线](lean/SharpTV/README.md) · [Lean 4 主定理](lean/SharpTV/SharpTV.lean#L57) · [最优性反例](lean/SharpTV/SharpTV.lean#L42) · [核验记录](lean/SharpTV/VERIFICATION.md)

## 三个可独立复核的结果

| 问题 | 在给定条件下的答案 | 证明与复算 |
|---|---|---|
| 从球面观测恢复误差放大倍数，最少读到几阶？ | 在凸球面多边形上均匀取样，使用次数至多 $d$ 的球面多项式空间的再生核，每个环长只留一个均值。确定最坏均方根放大倍数恰需前 **$(d+1)^2$ 阶**， $d\ge 1$。二次时为 9 阶。 | [上下界证明](mathematics/S9.md) |
| 任意两名候选都同样好分，猜奇偶也一样准吗？ | 两台仪器面对任意一对候选都等价。换成八个等可能的三位编号，猜固定一位时，一台一次就有 **3/4** 的正确率，另一台两次也只有 **85/128**。 | [实验定义与推导](mathematics/Y76.md) · [精确枚举](checks/eight.py) |
| 比较两个整数，弯曲打分路径能多区分多少个号码？ | 两人各自给 $m$ 个选项打分，只报唯一最高分的编号，看到双方首报后再各答一位。 $m\ge2$ 时，双方都用仿射打分的容量为 **$3m-1$**，允许二次打分后为 **$4m-3$**。三种首报时从 8 增至 9。 | [证明与构造](mathematics/score-curves.md) · [逐格判决表](checks/curve.json) · [检查脚本](checks/curve_comparison_326.py) |

## 先复算一个例子

在仓库根目录用 Python 3.11 或更高版本运行，无需安装额外依赖。

~~~sh
python -IB checks/eight.py
~~~

查看前三行。仪器每次从三位编号的八种位置组合中等概率选一种，允许一个位置也不选。它报告选了哪些位，以及选中的位里有奇数个还是偶数个 1。要猜中预先指定的一位，最佳正确率随询问次数变化如下。

~~~text
Eight worlds, questions 1 success 9/16
Eight worlds, questions 2 success 85/128
Eight worlds, questions 3 success 813/1024
~~~

两次离 $2/3$ 还差 $1/384$，第三次才过线。[脚本](checks/eight.py) 同时用枚举和秩递推核对结果。运行 `python -IB check.py` 可检查全库链接、数学依赖、指定算例和 Lean 源码哈希。重新编译证明请按 [SharpTV 复验步骤](lean/SharpTV/README.md) 操作。

## 按问题查找

[总目录](ROADMAP.md) 收录六个方向的 326 个主题，含定理、实验、反例、历史判断和待解问题。**题卡上的原核验状态与本版随附材料分开标注。** 只有索引的条目可用于追踪线索，引用结论前请回查原证明。

| 研究方向 | 从这里读起 |
|---|---|
| 几何与可达性 | [哪些文档能一起进榜？](topics/G1.md) · [月牙的临界胜率](topics/G8.md) |
| 表示与压缩 | [追加文档后，旧的注意力输出够用吗？](topics/A4.md) · [有限记忆的代价](topics/M2.md) |
| 对称与反演 | [从留存率认回形状](topics/I2.md) · [三点分布与三次不变量](topics/Y41.md) |
| 概率与恢复精度 | [分批加总后的信息损失](topics/X12.md) · [三点记录几乎相同的两张图](topics/Y50.md) |
| 询问与通信 | [随机提问](topics/Y76.md) · [两轮比较的一般协议](topics/R-D20c.md) |
| 局部与整体 | [什么时候能恢复整张球面图？](topics/Y55.md) · [局部有解，整体无解](topics/R-B1.md) |

**离线浏览**　下载并解压仓库，双击 `index.html`。可按题号、关键词、方向或作者查找。查看外部原文需要联网。

**命令行检索**　第二条命令会沿数学前提从恢复精度追溯到环读数，返回 `Y8 → Y5 → S9`。

~~~sh
python -IB find.py 三点 --limit 5
python -IB find.py Y8 --to S9
python -IB find.py --refs Kontorovich
python -IB find.py Y41 --json
~~~

## 引用与协作

引用时请提供[版本和项目名](CITATION.cff)、题号、文件与定理名，例如 `P2 · lean/SharpTV/SharpTV.lean · SharpTV.bestConstant`。若使用前人的结果，请直接引用[原作及相应版本](REFERENCES.md)。

欢迎提交反例、勘误、复算记录或文献定位。项目使用 AI 辅助推导与核验，尚未逐项经过独立同行评议。

**开源许可**　代码与 Lean 形式化证明采用 [MIT](LICENSES/MIT.txt)。研究笔记、书面证明和索引数据采用 [CC BY 4.0](LICENSES/CC-BY-4.0.txt)。复用时可参考[适用范围与署名示例](LICENSE)。外部作品沿用原许可。

[贡献指南](CONTRIBUTING.md) · [开放问题](OPEN_PROBLEMS.md) · [研究背景与后续方向](RESEARCH.md) · [机器可读索引](INDEX.json)
