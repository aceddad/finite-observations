# 如何读证据

[首页](README.md) · [题目目录](ROADMAP.md) · [研究问题](OPEN_PROBLEMS.md)

快照 2746 将较早的 256 项与后续 70 项合并。相同题号跨版本延续。总数按研究主题计，一个主题可以含多个定理，也可能只是一次实验。532 条数学前提中有 139 条跨方向。598 条背景参考中有 243 条跨方向。九组对读补充了假设和用途，图上不额外加九条前提。

## 快照之外的后续研究

- [最难二选一与全表认图](mathematics/pair-to-list.md) 给出了固定参考、三个比例和逐候选保证下的对数阶界。书面证明附有[常数与低次积分核对](checks/pair_list.py)，未做整条定理的 Lean 核验。未将随候选数变化的构造推到固定分辨率。

- [配对轮数表](mathematics/pair-profile.md) 附[精确有限检查](checks/pair_profile.py)。在球面模型中比较完整编号的预算。离散反例展示去掉统一约束的后果，不作为球面下界。
- [候选图的自由维数](mathematics/dimension.md) 附[有限矩阵及符号码检查](checks/dimension.py)。上界逐表成立，下界是任意允许开参数球中的最坏表。两篇均为书面推导。

- [切面控制覆盖数](mathematics/affine-slices.md) 的随机方程和刚体运动两个版本已用 [Lean 核验](lean/AffineSlices/README.md)。六个模块，含定义和辅助结果在内共 98 条本地声明通过内核重放。仿射 Grassmann 空间的不变测度转换和更强的常数沿用书面证明。

- [固定距离](mathematics/fixed-separation.md) 的书面证明区分了观测分布变化与真实图像变化。运行 `python -IB checks/fixed_separation.py --hundred` 可验证单格中 100 个坐标的符号闭路与全部配对。它没有采集渐近见证所需的整批球面数据。

- [同一整数预算](mathematics/gaussian-100.md) 有书面推导及[正态积分区间检查](checks/gaussian_100.py)。三角阵列上的锐界另有弱信号条件。数值检查计算的是极限公式，未测指定表的有限轮数，未与历史的 M4 Lean 结论混算。

- [微小球冠](mathematics/rare-caps.md) 的随机符号用来证明存在确定候选。对数似然不再有正态极限。面积和符号矩的有限检查未验证极限结论。[分层能量界](mathematics/visible-energy.md) 为书面证明。

- [共享稀有信号](mathematics/beyond-gaussian.md) 是书面研究结果，附[有限代数检查](checks/beyond_gaussian.py)。请优先核对英文稿第 4–7 节，尤其是乘积似然的极限、三阶替换余项、最低正确率与所有配对的同时校准。未形式化整条证明，未取得外部同行评议。

- [参考层数定理](mathematics/reference-layers.md) 是书面证明。有限行列式和坐标积分由[证书](checks/anchor10.json)与[实坐标检验](checks/anchor_cartesian.py)复算。Y48 早先的 Lean 核验未覆盖新的必要性、一般位置或最小层数公式。

- [噪声代价](mathematics/reference-noise.md) 的两份具体表由精确有理数残差包围逆矩阵代价。全阶统计界和[随机有界构造](mathematics/bounded-design.md) 是书面推导。估计器的均方误差和逆矩阵的迹分别报告。

- [等能量构造](mathematics/equal-shell-packing.md) 加强了样本量范围。纸面论证使用 Šidák 与 Brascamp–Lieb 不等式。有限程序只复核分离余量和一个三项积分的消去机制。

- [所有真子集的模拟](mathematics/proper-zh.md) 的 [Lean 文件](lean/ParityMarks/ParityMarks.lean) 核验了有限名单上的抵消、加权最大值公式和严格差距条件，24 条本地声明通过内核重放。真实球面实现、稀有标记近似、逐候选正确率、共同零点和渐近轮数比较为书面论证。

- [名单长度与精度](mathematics/top-r.md) 有书面证明和[有理数双向证书](checks/top_r.py)。脚本覆盖所有不超过 10 人的参数及两份百人算例。首名的二元匹配上界已有先行结果。完整曲线的定理未过 Lean，最后的球面推论另依赖 FO13、FO14。

- [自适应提问比较](mathematics/adaptive-comparison.md) 是书面论证。树上的[有理数检查](checks/adaptive_queries.py) 复算四轮最优分数与逐对消去的混淆量。[Lean](lean/ObservationBounds/ObservationBounds/Tree.lean) 核验了一对候选在有限树的累计恒等式和从局部假设推出的界。平滑、截断和一般树比较待独立复核。

- [逐轮模拟](mathematics/causal-simulation.md) 依赖自适应比较中的估计，混合检验者、无限树与量化为书面论证。[擦除公式](mathematics/causal-erasure.md) 独立于该估计。两轮例子的 4 种确定问法与 2 个真值有[有理数检查](checks/causal.py)。

- [整数表重建](mathematics/inverse-table.md) 的四次方判据、二元校准、统一模拟和[球面实现](mathematics/inverse-sphere.md) 为书面推导。[分数检查](checks/inverse_table.py) 覆盖四点反例、奇异和多尺度表、分数形式的对比量，无法核验渐近推论。[ObservationBounds](lean/ObservationBounds/README.md) 另用 Lean 核验有限四次方公式、三条反差不等式和四点反例的尖锐常数。含有限树共 11 个审计入口，4 个模块，21 条本地声明通过内核重放。

- [两问收益](mathematics/two-queries.md) 的有限上界、每点达到、最大优势与峰值构造经 [Lean 核验](lean/TwoQueries/README.md)。计入后面的稳定性、非均匀先验、三类反例与抽签的代数界后，共 10 个模块、96 条本地声明通过内核重放，32 个审计入口。声明数包含定义与辅助引理。所有取等情形的分类及擦除推论另有书面论证。4 套[有理数网格](checks/two_queries.py) 共 714,825 组，含 283 组非端点取等，不用枚举代替上界证明。

- [近取等稳定性](mathematics/two-stability.md) 的公式 (1) 由 `TwoQueries.menu_stability` 核验。上面的 96 条声明已经计入这一模块。第一份报告的归一化、选择两项检查、双向模拟和线性阶仍为书面证明。[复算](checks/two_stability.py) 包含 320 份菜单、16 个扰动算例和两处反例。

- [不等先验](mathematics/two-prior.md) 的两类提示上界、取等参数、统一上界与三类反例的严格差值计入同一组 [Lean 核验](lean/TwoQueries/README.md)。判断规则合并与最小最大推论是书面论证。另用分数[枚举全部 27 种临场计划](checks/two_prior.py)，以及 43,560 个两项二元检查的算例。

- [预先抽签的几何证明](mathematics/query-lottery.md) 里，不截断、单侧截断、两侧截断的代数界由 [Lean](lean/TwoQueries/TwoQueries/Lottery.lean) 核验。选点、几何归约和统计应用仍需书面核对。[精确程序](checks/query_lottery.py) 在 910 份有限菜单上检查了每个可能换决策的概率位置和两端。

## 分清两个问题

1. **原题曾经核验到哪一步？** “书面”指有文字推导。“计算”或“枚举”只覆盖给定实例或说明的参数范围。“局部 Lean”覆盖被形式化的片段。“Lean 主命题核验”需看声明和所列假设。混合状态按卡片原文解读。
2. **本版本能亲自检查什么？** 按卡片开头的随附材料查找。只有索引时，本版只支持追踪命题摘要与引用关系。未登记数学前提也可能有未录入的假设。

| 文件 | 可复核范围 | 限制 |
|---|---|---|
| [八个数](mathematics/Y76.md) | 八个候选上穷举一至四问，递推核对维度 1 至 40 | 一般维度结论依赖书面论证，按属性选问会改变问题。 |
| [环读数](mathematics/S9.md) | 球面空间、条件放大倍数、指定核的上下界 | 每阶只有一个标量。未处理所有混合矩，也没有无限谱的噪声保证。 |
| [SharpTV](lean/SharpTV/README.md) | 主命题、证明模块、原核验记录与复验入口 | 本版打包检查比对 23 份 Lean 源文件及审计程序的 LF 哈希。未重新编译，不包含第三方库。 |
| [打分路径](mathematics/score-curves.md) | 两轮规则下的书面上下界、可执行构造和有限穷举 | 关联 E11 与 R-D20c。一般协议的 Lean 范围与这里的推论分别记录。 |

## 哪些早期结论需要回看

- [G7](topics/G7.md) 只保留历史区间。当前月牙临界点查 [G8](topics/G8.md)，局部变化查 [G9](topics/G9.md)。
- 带宽 10 的 [Y31](topics/Y31.md)、[Y32](topics/Y32.md) 是中间工作。旋转版本查 [Y33](topics/Y33.md)，双向分界另看 [Y38](topics/Y38.md)。
- [Y121](topics/Y121.md) 的早期端点公式有适用区间。使用时需要核实参数范围。
- [R-D15a](topics/R-D15a.md) 的二次特例与 [Y64](topics/Y64.md) 有重合。[R-D15e](topics/R-D15e.md) 的二次包络与 [Y63](topics/Y63.md) 有重合。计数时不要当成独立发现。
- [R-A5](topics/R-A5.md) 的有限取等与算术实现要分别检查。三角形原命题已记录先行工作。本项目不主张这些题目均属首创。
- [F11](topics/F11.md)、[F12](topics/F12.md) 仍按待复核处理。

## 来源与复验

索引节选自 LayerWeave Math 研究库快照 2746。合并时将工作簿的内部链接换成稳定题号，补入检索同义词与边界提醒。复核版本号见 [引用元数据](CITATION.cff)。原工作簿、私有备份、查询语料、聊天记录以及第三方手稿均不在本版。

Y76、S9、P2 与曲线比较稿来自该研究项目。编辑时移除了本机指令和缺失的导航链接，摘出与 Y76 有关的枚举，并为比较稿补入原 R-D20c 的判据说明。P2 的 Lean 源码保留原文。外部论文的引用线索见 [P2 文献定位](lean/SharpTV/README.md)。引用外部结论请查作者原稿。

自动检查覆盖文件与图结构、哈希和指定算例。数学论证是否充分、定义是否对应目标，以及其他工作有无先例，都需要另外核对。
