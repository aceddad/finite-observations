# 有限观测的研究路线 · 0.2.0

[首页](README.md) · [24 个后续主题](RESULTS.md) · [326 个原始主题](ROADMAP.md) · [证据边界](EVIDENCE.md) · [文献](REFERENCES.md) · [灵感](IDEAS.md)

**母题是给定观测以后，还能把指定目标恢复到多准。** 反过来，若想达到某种精度，至少要留下什么信息？下面五个入口对应不同目标和不同的已知条件。

| 我想问 | 先看 | 可以带走什么 |
|---|---|---|
| 临场选第二问到底值多少？ | [两扇门](mathematics/two-queries-zh.md) → [两项抽签](mathematics/query-lottery-zh.md) | 先验相等时的完整收益曲线。所有先验下，用同一套抽签规则控制最坏差距。 |
| 知道所有两两判断，能预测整张榜吗？ | [百人名单](mathematics/top-r-zh.md) → [四行报告](mathematics/proper-zh.md) | 同一个平均名次可以对应相反的前几名表现。要说清比较的是首名、名单还是某个属性。 |
| 只给每对的最少观测轮数呢？ | [配对轮数表](mathematics/pair-profile.md) → [能否还原整台实验](mathematics/inverse-zh.md) | 一般球面表能估量级。想重建整个弱信号实验，须额外检查证据集中程度。 |
| 要设计一张已知参考，让未知图更容易恢复呢？ | [最少层数](mathematics/anchor-zh.md) → [噪声代价](mathematics/noise-zh.md) | 先判断可辨识性，再比较误差。十阶的两张九层参考可以直接复算。 |
| 高维里看少数切面，能限制整体复杂度吗？ | [切面定理](mathematics/slices-zh.md) | 与环境维数无关的覆盖界。使用时需核查切面上的分支假设和“几乎处处”的含义。 |

## 三组看似矛盾的结论

**二选一相同，为什么全表还能不同？** [FO15](topics/FO15.md) 要求每个小候选集上的整套报告能互相模拟。它允许稀有而强的证据。[FO19](topics/FO19.md) 只需要一张整数轮数表来构造正态模型，却要求每一对都单独通过弱反差检验，且最短有限轮数也趋于无穷。只有整数表时不能判断检验是否合格。

**两种回答够了，第三种为什么又有用？** [FO21](topics/FO21.md) 中两种真值等可能，两种回答已经足以达到最优增益。[FO23](topics/FO23.md) 把初始概率改为不等，第三种回答可能突破只适用于两种回答的更紧公式。[FO24](topics/FO24.md) 在另一处计数，限制的是抽签要用到几项后续检查，第一份提示的回答数可以任意。

**原图等距，观测里为什么有直线和单纯形之分？** [FO05](topics/FO05.md) 固定的是原始密度的积分绝对距离。[FO06](topics/FO06.md) 和 [FO20](topics/FO20.md) 的另一套几何来自实际报告。观测会抹掉某些方向上的差别，原图距离不能直接代替可见距离。

## 从结论追到前提

下面的箭头从使用者指向证明用到的前提。每行只给一条入口，完整依赖与背景请看题卡。可运行 `python -IB find.py FO20 --to FO16` 复现第一行。

| 入口 | 依赖关系 |
|---|---|
| [FO20](topics/FO20.md) → [FO19](topics/FO19.md) → [FO17](topics/FO17.md) → [FO16](topics/FO16.md) | 反向实现指定轮数，通过二元校准得到替代模型，逐轮模拟调用不随树深增长的比较界。球面实现还用到可见得分、等距提升和二元严格性。 |
| [FO14](topics/FO14.md) → [FO13](topics/FO13.md) | 将有限奇偶清单写到稀有的角距窗口里。球面实现、极限交换和同时校准仍需独立审查。 |
| [FO09](topics/FO09.md) → [FO08](topics/FO08.md) | 稀有强证据揭示正态比较的适用边界。另查 [FO07](topics/FO07.md) 的分层能量与 [FO06](topics/FO06.md) 的弱信号界。 |
| [FO12](topics/FO12.md) → [FO11](topics/FO11.md) → [FO10](topics/FO10.md) | 区分最少参考层、误差放大量和所有样本量的风险。 |
| [FO22](topics/FO22.md) → [FO21](topics/FO21.md) ← [FO24](topics/FO24.md) | 近取等的反推复用上界证明。通用抽签用同一个例子证明常数和最坏支持项数不可降低。 |

[FO01](topics/FO01.md) 至 [FO03](topics/FO03.md) 给出全表识别与配对的倍率及维数截断。[FO04](topics/FO04.md) 是独立的切面结果。[FO18](topics/FO18.md) 对擦除源的精确计算独立于弱信号估计。对读关系不会被计为证明前提。

## 如何复验

以下命令从仓库根目录运行，只需要 Python 3.11 或更新版本的标准库。

~~~sh
python -IB checks/query_lottery.py --example
python -IB checks/two_queries.py 1/3
python -IB checks/two_prior.py
python -IB checks/top_r.py 100 2 1
python -IB checks/inverse_table.py --cycle
python -IB find.py --ideas FO24
python -IB find.py --refs FO24
python -IB check.py
~~~

第一条应得到甲、乙各一半，最坏差距为 3/35。第二条应给出 5/6、11/12 和 1/12。名单例子的差距是 81/100，四点相对改动是 1/3。

`check.py` 会复算有限例子、对照生成文件、检查相对链接与数学依赖，并核对 Lean 源文件和审计记录的哈希。要重新编译 Lean，请进入对应项目，使用该目录下的工具链和复验说明。

| 项目 | 随附核验覆盖什么 | 需要另读的书面步骤 |
|---|---|---|
| [SharpTV](lean/SharpTV/README.md) | 早期的独立观测最佳统一常数及最优性 | 本次沿用其原核验记录。 |
| [AffineSlices](lean/AffineSlices/README.md) | 独立随机方程与固定平面的共同随机刚体运动版本 | 不变测度之间的转换和进一步改善的常数。 |
| [ParityMarks](lean/ParityMarks/README.md) | 有限清单上的抵消和加权最大值 | 真实球面图、泊松近似与极限轮数。 |
| [ObservationBounds](lean/ObservationBounds/README.md) | 有限四次方差、四点反例、有限树的混淆累计 | 连续分布、平滑、模拟和球面实现。 |
| [TwoQueries](lean/TwoQueries/README.md) | 等先验曲线与取等例、近取等残差、不等先验两类上界及反例、抽签的代数界 | 一般取等结构、两向近似、最小最大推论、抽签的几何归约与组合。 |

0.2.0 的四个后续 Lean 项目都从空的本地编译目录构建，复用已固定版本的 Mathlib，随后重放本地内核声明。合计 21 个模块、57 个公理审计入口和 239 条本地声明。声明数包含定义和辅助结果。原有 SharpTV 的数据单列。全库共 350 个题卡、560 条数学前提、670 条背景关系。题卡包括问题、反例和实验，数量不能换算为独立定理数。

## 下一步最值得核查什么？

**建议先独立检查 [FO24 的第 3–7 节](mathematics/query-lottery.md)。** 取四种边界配置的小菜单，逐项检查原始顶点的选取、交替更新的单调性、折点的顺序和权重的可行性。若发现一份反例，保留两行概率和一条精确分数的不等式。程序的输入格式见[中文示例](mathematics/query-lottery-zh.md)。

随后可问，如果同一菜单在两轮都能完整使用，临场选择最多多赢多少。已知上界仍然成立，当前取等例用到了先后两轮的不同选项。球面路线的待核事项与原始问题见 [NEXT.md](NEXT.md)。
