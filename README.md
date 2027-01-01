# 有限观测 · Finite Observations

[English](README.en.md) · [研究路线与复验](GUIDE.md) · [后续研究](RESULTS.md) · [原 326 题](ROADMAP.md) · [文献](REFERENCES.md) · [证据与勘误](EVIDENCE.md)

**只保留部分观测，能把目标恢复到多准？要达到给定精度，至少需要保留什么？**

## 从一个问题开始

| 问题 | 主要结果 | 查证入口 |
|---|---|---|
| 听完第一条提示再选第二问，比预先选好最多多赢多少？ | 两个真值等可能，第二问给出新的独立观测。最佳平均正确率最多提高 **8.58 个百分点**。整条上界曲线都能达到。 | [两扇门](mathematics/two-queries-zh.md) · [接近最优时](mathematics/two-stability-zh.md) · [证明](mathematics/two-queries.md) · [Lean 与核验](lean/TwoQueries/README.md) |
| 只给二选一所需的整数轮数，什么时候能重建整台仪器？ | 固定候选数、各对所需轮数都趋于无穷时，四次方检验给出可以用正态模型替代的充要条件。反过来，在几何条件有余量时，还能逐对实现给定整数。 | [四点例子](mathematics/inverse-zh.md) · [有限部分 Lean](lean/ObservationBounds/README.md) · [待复核的判据](mathematics/inverse-table.md) · [球面实现](mathematics/inverse-sphere.md) |
| 认回一百张图中的一张，比最难的二选一费多少数据？ | 同一份固定参考，三种比例，每个候选都要至少 2/3 正确。若图能在 $d$ 维仿射空间的开集里变化，最坏轮数比与 $\min(\log M,d)$ 同阶， $M$ 为候选数。 | [对数代价](mathematics/pair-to-list.md) · [维数界](mathematics/dimension.md) |
| 两套百图表，所有原图距离都恰为 1/2，最难配对恰好需要同样的整数轮数，整表难度会相同吗？ | 两个构造的全表轮数比在大样本极限分别约为 **5.040** 和 **23.711**。单轮信息很弱时，稀有事件仍可能影响最坏界。 | [极限与证明](mathematics/gaussian-100.md) · [区间证书](checks/gaussian_100.py) · [待复核的反例](mathematics/beyond-zh.md) |
| 两套仪器在每个二选一上都能互相模拟，交前几名会怎样？ | 百人例子里首名命中率相差 **81 个百分点**，平均名次却完全相同。交前十名时另一方领先。一般情形可以精确求出差距上限。 | [中文例子](mathematics/top-r-zh.md) · [完整证明](mathematics/top-r.md) · [有理数求解器](checks/top_r.py) |
| 拿掉任意一个候选，两套实验都接近等价，全体放回去呢？ | 三个候选就能出现差距。有限奇偶清单恒等式已过 Lean。球面实现与全表轮数差是待复核的极限论证。 | [先看四行小表](mathematics/proper-zh.md) · [英文推导](mathematics/proper-subsets.md) · [Lean](lean/ParityMarks/README.md) |
| 看上一轮的回答再选问题，会把两台仪器的细微差距放大多少？ | 用每对候选还剩多少混淆来控制累计误差。弱证据、逐对距离相对接近时，上界不随轮数增加。 | [四问例子](mathematics/adaptive-zh.md) · [待复核的比较定理](mathematics/adaptive-comparison.md) · [逐轮模拟](mathematics/causal-zh.md) |
| 能否以很少的已知频率，稳定读回前十层球谐？ | 任意未知分布、三个预定参考比例，要求 $n$ 轮后的最坏均方误差为 $O(1/n)$。**9 层**足够且必要，11–19 层能达到。 | [一般公式](mathematics/anchor-zh.md) · [英文证明](mathematics/reference-layers.md) · [精确证书](checks/anchor10.json) |
| 满秩以后还差多少精度？ | 两套九层参考的能量几乎相同，指定估计器的放大指标却相差约 **40.398 倍**。实际均方误差的保证单独计算。 | [指标和误差](mathematics/noise-zh.md) · [新参考](checks/balanced10.json) · [复算](checks/anchor_trace.py) |
| 切面能否限制一个物体在高维空间中的复杂度？ | 在单位球内，逐层控制几乎所有仿射切面的路径连通分支数，覆盖数就有**与环境维数无关的界**。 | [中文导读](mathematics/slices-zh.md) · [英文证明](mathematics/affine-slices.md) · [Lean 与核验范围](lean/AffineSlices/README.md) |

**可以直接试用**　给定一份检查菜单，能否在听提示前就选好抽签方案？[两项抽签的中文例子](mathematics/query-lottery-zh.md) 给出输入格式。运行 `python -IB checks/query_lottery.py --example`，程序会选出两项并核对整个先验区间。一般构造为书面证明，代数估计已过 Lean。

[全部后续成果](RESULTS.md) 列出书面论证、有限检查、Lean 核验和未决边界。[候选表的原始问题](NEXT.md) 保留观测协议。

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

两次离 $2/3$ 还差 $1/384$，第三次才过线。[脚本](checks/eight.py) 同时用枚举和秩递推核对结果。运行 `python -IB check.py` 可检查全库链接、数学依赖、指定算例和 Lean 源码哈希。重新编译证明请按[各项目的复验步骤](GUIDE.md#如何复验)操作。

## 按问题查找

离线地图和检索程序合并展示 **350 个主题**。[原目录](ROADMAP.md) 的 326 项和[后续研究](RESULTS.md)的 24 项保留各自来源，覆盖定理、实验、反例、历史判断和待解问题。**题卡上的原核验状态与本版随附材料分开标注。** 只有索引的条目可用于追踪线索，引用结论前请回查原证明。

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
python -IB find.py FO12 --to FO10
python -IB find.py FO20 --to FO16
python -IB find.py --ideas FO24
python -IB find.py --refs Kontorovich
python -IB find.py Y41 --json
~~~

## 引用与协作

引用时请提供[版本和项目名](CITATION.cff)、题号、文件与定理名，例如 `P2 · lean/SharpTV/SharpTV.lean · SharpTV.bestConstant`。若使用前人的结果，请直接引用[原作及相应版本](REFERENCES.md)。

欢迎提交反例、勘误、复算记录或文献定位。项目使用 AI 辅助推导与核验，尚未逐项经过独立同行评议。

**开源许可**　代码与 Lean 形式化证明采用 [MIT](LICENSES/MIT.txt)。研究笔记、书面证明和索引数据采用 [CC BY 4.0](LICENSES/CC-BY-4.0.txt)。复用时可参考[适用范围与署名示例](LICENSE)。外部作品沿用原许可。

[贡献指南](CONTRIBUTING.md) · [开放问题](OPEN_PROBLEMS.md) · [研究背景与后续方向](RESEARCH.md) · [机器可读索引](INDEX.json)
