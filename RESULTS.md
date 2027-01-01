# 后续研究 · 从问题到证据

[首页](README.md) · [研究路线与复验](GUIDE.md) · [原 326 题](ROADMAP.md) · [数据](results.json) · [未决问题](NEXT.md)

后续研究共 24 个主题。原始工作簿快照 2746 独立保存。直接前提共 28 条，背景关系共 72 条。书面论证和 Lean 核验分开标明。

[全表识别](#全表识别) · [切面与覆盖](#切面与覆盖) · [固定距离和正态实验](#固定距离和正态实验) · [稀有证据](#稀有证据) · [参考图与噪声](#参考图与噪声) · [名单与精度](#名单与精度) · [自适应观测](#自适应观测) · [从轮数到几何](#从轮数到几何)

## 全表识别

### [FO01　一百张图比最难的两张多看多少次？](topics/FO01.md)

固定同一份参考和三种混合比例，最坏全表轮数比按候选数的对数增长。百图构造给出严格大于 2.18 的有限下界。

**书面推导与有理数检查**　这个界比较最坏候选表。开题时举的 30 轮没有固定下来。

[研究正文](mathematics/pair-to-list.md) · [复核脚本](checks/pair_list.py)

### [FO02　一整张二选一轮数表能预测什么？](topics/FO02.md)

将每行按从难到易排序，第 k 个位置的轮数乘 log k，取最大即可在绝对常数倍内估计全表预算。两个全支撑离散实验展示了该结论的边界。

**书面推导与精确枚举**　k 计入中心本身。离散反例没有球面实验的统一似然比约束。

[研究正文](mathematics/pair-profile.md) · [复核脚本](checks/pair_profile.py)

直接前提　[FO01](topics/FO01.md)

### [FO03　固定自由维数后，对数代价何时停止增长？](topics/FO03.md)

对在 d 维仿射空间里含有相对开集的图族，最坏轮数比由 d 与 log M 的较小者控制，且有同阶下界。

**书面推导与有限矩阵检查**　维数指自由参数。下界在开集内取最坏表，允许候选间距趋零。

[研究正文](mathematics/dimension.md) · [复核脚本](checks/dimension.py)

直接前提　[FO01](topics/FO01.md)

## 切面与覆盖

### [FO04　切面条件能否消去环境维数？](topics/FO04.md)

在欧氏单位球里，逐层限制一般仿射切面的路径连通分支，覆盖数有不含环境维数的界。另有符号计数证明。

**Lean 两种入口与内核重放，另有书面加强**　Lean 核验了独立仿射方程和随机刚体运动版，使用较宽常数。原论文测度转换及锐化是书面步骤。

[中文导读](mathematics/slices-zh.md) · [English proof](mathematics/affine-slices.md) · [Lean 刚体运动与方程版](lean/AffineSlices/AffineSlices.lean) · [核验与重放](lean/AffineSlices/README.md)

## 固定距离和正态实验

### [FO05　所有原图距离都相同，整表还会很难吗？](topics/FO05.md)

把奇偶符号表变成一条连续闭路，逐格保留亮度均值。每对积分绝对距离固定为 1/2 后，最坏轮数比仍按对数增长。

**书面推导与闭路精确复算**　可以使用越来越细的格子。未固定共同带宽和统一平滑度。

[研究正文](mathematics/fixed-separation.md) · [复核脚本](checks/fixed_separation.py)

直接前提　[FO01](topics/FO01.md)

### [FO06　同为百图，同一最难预算，5.040 与 23.711 从哪里来？](topics/FO06.md)

原图等距、最难配对同为 k 轮。方向排成直线和正单纯形时，整表轮数除以 k 的极限不同。弱信号条件下正单纯形给出锐界。

**书面推导与正态积分区间证书**　两套构造没有匹配所有配对的轮数。数字是先固定 M 后增加轮数的极限。

[研究正文](mathematics/gaussian-100.md) · [复核脚本](checks/gaussian_100.py)

直接前提　[FO01](topics/FO01.md) · [FO03](topics/FO03.md) · [FO05](topics/FO05.md)

### [FO07　不同球谐层的能量如何影响可见性？](topics/FO07.md)

每层平方能量除以该层维数，再取最大，给出共同旋转平均的算子范数平方。二维分格允许原图具有不同轴。

**书面推导**　由原图到记录的上界不能直接当成逆向稳定性界。

[研究正文](mathematics/visible-energy.md)

直接前提　[FO05](topics/FO05.md)

## 稀有证据

### [FO08　单轮信息趋零时，一次读数仍能很强吗？](topics/FO08.md)

微小球冠能让两点偶然很接近的事件保留非消失的信息，达到二元门槛时对数似然和可以没有高斯极限子列。

**书面推导与有限矩检查**　随机符号用于证明候选存在。正态近似失效本身不改变常数。

[研究正文](mathematics/rare-caps.md) · [复核脚本](checks/rare_caps.py)

直接前提　[FO01](topics/FO01.md)

### [FO09　所有配对轮数完全相同，还能超过正态基准吗？](topics/FO09.md)

对固定 M 至少为 3，书面论证用一整组共享的稀有信号和同时校准，提出严格超过弱信号正态基准的表。

**待独立复核 · 书面论证与局部代数检查**　优先复核英文稿第 4–7 节。只匹配同一个正确率门槛，未给实用差距大小或全域最佳常数。

[中文导读](mathematics/beyond-zh.md) · [英文证明](mathematics/beyond-gaussian.md) · [复核脚本](checks/beyond_gaussian.py)

直接前提　[FO01](topics/FO01.md) · [FO06](topics/FO06.md) · [FO07](topics/FO07.md) · [FO08](topics/FO08.md)

### [FO13　小角距窗口能否写入不同的统计消息？](topics/FO13.md)

用径向协方差的频谱余量放入分离的小窗，再从随机场中选定连续图。在轮数与尺度同阶的区间内，将三点记录近似分成独立的平滑部分和稀有标记。

**书面论证 · 待独立复核**　固定有限标签和窗口。需要核对两种模拟方向与三点密度平均的余项，不能只看两点边缘。

[英文实现证明](mathematics/annular-signals.md) · [中文导读](mathematics/proper-zh.md)

### [FO14　拿掉任意一个候选，差异就藏起来了](topics/FO14.md)

在同一台球面仪器上，每对的最低轮数完全相同。每个真子实验都能双向模拟到误差趋零，仍可出现严格不同的全表轮数极限。

**有限奇偶恒等式 Lean 与内核重放 · 球面部分待独立复核**　有限尺度下不声称真子实验精确等价。证明没有给出随候选数增长的一致正差距。

[中文四行例子](mathematics/proper-zh.md) · [完整英文论证](mathematics/proper-subsets.md) · [有限 Lean 证明](lean/ParityMarks/ParityMarks.lean) · [重放范围](lean/ParityMarks/README.md) · [精确检查](checks/proper_subsets.py)

直接前提　[FO13](topics/FO13.md) · [FO01](topics/FO01.md) · [FO06](topics/FO06.md) · [FO07](topics/FO07.md) · [FO09](topics/FO09.md)

## 参考图与噪声

### [FO10　稳定读回前 D 层，参考图最少用几层？](topics/FO10.md)

三种比例、任意未知概率、总均方误差要求达到 C/n。前十层的最优答案是九层，第 11 到 19 层能同时达到层数和最高频率下界。

**书面推导、精确秩证书和实坐标复算**　数的是非零频率层，未固定实数个数和误差常数。

[中文导读](mathematics/anchor-zh.md) · [英文证明](mathematics/reference-layers.md) · [第十阶证书](checks/anchor10.json) · [独立坐标核对](checks/anchor_cartesian.py) · [复核脚本](checks/anchor_layers.py)

### [FO11　最少层数与最小噪声代价能否分开计算？](topics/FO11.md)

分配参考总能量得到噪声下界。前十层的两套九层参考在同样多配对下，逆矩阵迹指标相差 40.398 倍左右。

**书面分析与有理数残差证书**　40.398 是指定估计器的放大指标比。对所有输入的均方误差保证采用更保守的界。

[中文导读](mathematics/noise-zh.md) · [英文统计证明](mathematics/reference-noise.md) · [有界滤波构造](mathematics/bounded-design.md) · [九层新参考](checks/balanced10.json) · [可选搜索程序](tools/search_reference.py) · [复核脚本](checks/anchor_trace.py)

直接前提　[FO10](topics/FO10.md)

### [FO12　用相同的层能量，能藏下多少张不同的图？](topics/FO12.md)

未知亮度在 1/2 到 3/2 之间，参考最大偏离 a 至多 1/2。参考非零频率全高于 D 时，全轮数范围的优化风险与 1 和 D⁵/(na⁴) 的较小者同阶。

**书面推导与有限积分检查**　下界还能处理部分重叠频率。无选频限制时中间区间仍可能有缺口。

[研究正文](mathematics/equal-shell-packing.md) · [中文导读](mathematics/noise-zh.md) · [复核脚本](checks/shell_packing.py)

直接前提　[FO11](topics/FO11.md) · [FO10](topics/FO10.md)

## 名单与精度

### [FO15　两两等价，交前几名时谁会领先？](topics/FO15.md)

任意观测的前几名命中曲线可以同时化为一个整数分布。子实验等价给出矩约束，所有允许的差距都能由随机清单达到。只差最后一人时，优势随名额奇偶交替。

**书面证明与有理数求解器 · 首名特例有先行结果**　整条曲线用同一先验。各名额单独最坏的差距一般无法同时达到。百人例子只含一个真值。

[中文例子](mathematics/top-r-zh.md) · [英文证明](mathematics/top-r.md) · [精确求解器](checks/top_r.py)

## 自适应观测

### [FO16　能否一边看一边问，又不让误差随轮数叠加？](topics/FO16.md)

同一棵有限查询树上，用每问的成对 Hellinger 距离误差和反差集中程度，界定两边最优成绩之差。消掉的混淆量能逐轮累加，上界不含轮数。

**有限树累计公式 Lean 与重放 · 整体比较待复核**　固定有限真值，奖励归一。可按各自仪器择优。常数较松，不保证同一个策略读懂两边的报告。

[四问例子](mathematics/adaptive-zh.md) · [英文比较证明](mathematics/adaptive-comparison.md) · [精确计算](checks/adaptive_queries.py) · [有限 Lean 证明](lean/ObservationBounds/ObservationBounds/Tree.lean) · [核验边界](lean/ObservationBounds/README.md)

### [FO17　同一台模拟器能否应付所有临场追问？](topics/FO17.md)

把检验者随机挑选的问题和打分规则写成一个博弈。弱信号估计可以沿用，模拟器在每一步都必须先回答，外面的人再选下一问。

**书面论证 · 待独立复核**　源仪器照问一次。只能看到给定的当前问题与私有历史。量化近似允许任意小松弛，未给出通用的低成本实现。

[英文证明](mathematics/causal-simulation.md) · [中文两轮例子](mathematics/causal-zh.md)

直接前提　[FO16](topics/FO16.md)

### [FO18　为什么预告第二问时误差为零，临场问却差十二分之一？](topics/FO18.md)

源仪器只提前给一张真名或空白纸条。两个真值时，最佳逐轮模拟误差恰为擦除率超过共同质量的正差的一半。更多真值化为有限线性规划。

**书面推导与两轮精确枚举**　二分之一系数只对两个真值。十二分之一是该例的精确误差。

[中文例子](mathematics/causal-zh.md) · [精确公式](mathematics/causal-erasure.md) · [有理数核查](checks/causal.py)

### [FO21　看到第一条提示再决定第二问，最多多猜对多少？](topics/FO21.md)

两种真值等可能时，预排最优错误率乘二记为 R。临场选择最多提升 R(1−R)/(2(1+R))，峰值为 (3−2√2)/2。每一处都能由两个二元检查达到。

**有限主定理与取等例 Lean 和内核重放 · 等号分类与模拟应用为书面推导**　第一份信号固定，第二问按所选项目独立采样。若两轮被要求共用同一菜单，给出的取等构造不保证可用。

[中文两扇门](mathematics/two-queries-zh.md) · [英文主定理和取等条件](mathematics/two-queries.md) · [Lean 上界](lean/TwoQueries/TwoQueries/Model.lean) · [Lean 峰值与达到](lean/TwoQueries/TwoQueries/Sharp.lean) · [核验入口](lean/TwoQueries/README.md) · [有理数复算](checks/two_queries.py)

### [FO22　临场成绩几乎达到上限，能反推出提示与检查吗？](topics/FO22.md)

预排最佳成绩固定在两个端点之间。偏离最优成绩很少时，第一份报告可压为两个方向，菜单里每一侧都存在能近似做单独确认的检查。误差按成绩损失线性变化。

**关键有限不等式 Lean 与内核重放 · 两向模拟及线性阶为书面证明**　系数依赖预排水平。不能据此限定所有未使用的菜单项。

[中文导读](mathematics/two-stability-zh.md) · [英文证明](mathematics/two-stability.md) · [Lean 关键不等式](lean/TwoQueries/TwoQueries/Stability.lean) · [核验边界](lean/TwoQueries/README.md) · [分数检查与失败的估计](checks/two_stability.py)

直接前提　[FO21](topics/FO21.md)

### [FO23　先验不等时，第三种提示有什么用？](topics/FO23.md)

两类第一回答的最优增益由三个数的倒数之和决定。第三类回答和第三项二元检查能让增益严格多出 9/28820。两类第一回答时，按最差真值考核仍有同一条对称上界。

**代数上界、取等参数和反例 Lean 与重放 · 分组与逐名推论为书面推导**　这里错误率按先验加权，等先验时为 FO21 的 R 的一半。反例超过依赖先验的较紧界，没有超过 8.58 个百分点。

[11 张纸条](mathematics/two-prior-zh.md) · [完整英文证明](mathematics/two-prior.md) · [Lean 两类上界](lean/TwoQueries/TwoQueries/Prior.lean) · [Lean 三类反例](lean/TwoQueries/TwoQueries/Three.lean) · [核验范围](lean/TwoQueries/README.md) · [精确枚举](checks/two_prior.py)

### [FO24　先验还没给，能预先选两项检查应付所有提示吗？](topics/FO24.md)

二状态、有限菜单。只看第二轮菜单就能挑两项和固定概率，每次做一项。相对看完提示再选的最优方案，所有先验下损失都不超过约 8.58 个百分点。常数与通用抽签所需的最坏项数都是锐的。

**三种情况的代数估计 Lean 与重放 · 总体几何论证待复核**　固定的是检查项目的抽签。最后的判断允许使用后验。统一的绝对界不把两类提示的先验公式推到任意回答数。

[中文例子与输入格式](mathematics/query-lottery-zh.md) · [完整英文证明](mathematics/query-lottery.md) · [任意分数菜单](checks/query_lottery.py) · [Lean 代数估计](lean/TwoQueries/TwoQueries/Lottery.lean) · [核验范围](lean/TwoQueries/README.md)

直接前提　[FO21](topics/FO21.md)

## 从轮数到几何

### [FO19　什么时候整张二选一轮数表足以重建实验？](topics/FO19.md)

开四次方后的差的四次方和，与平方根差的平方和之比趋零，恰好判断能否用表中轮数重建正态替代模型。可有多种时间尺度、可随回答换问题。

**有限反差公式 Lean 与重放 · 极限和统一模拟待复核**　固定有限真值数，最短有限轮数也发散。检验需要报告规律，不能仅从轮数推断合格。模拟器的存在不提供原始读数的解码器。

[中文导读](mathematics/inverse-zh.md) · [英文判据](mathematics/inverse-table.md) · [精确检查](checks/inverse_table.py) · [稀有例子](checks/adaptive_queries.py) · [有限 Lean 证明](lean/ObservationBounds/ObservationBounds/Contrast.lean) · [核验边界](lean/ObservationBounds/README.md)

直接前提　[FO17](topics/FO17.md)

### [FO20　能否在同一球面仪器上逐对指定所需的整数轮数？](topics/FO20.md)

在小反差范围内，距离平方能以渐近相对精度嵌入欧氏空间，恰好刻画了能相对实现的轮数表。几何上有独立调整余量时可逐对命中所有整数，原图仍然等距。

**四点最优常数 Lean 与重放 · 球面实现待复核**　固定候选数与合格参考，目标轮数全部发散。精确实现有额外余量条件，尚未覆盖所有退化布局。

[四点例子](mathematics/inverse-zh.md) · [实现与证书](mathematics/inverse-sphere.md) · [精确验算](checks/inverse_table.py) · [有限 Lean 证明](lean/ObservationBounds/ObservationBounds/Cycle.lean) · [核验边界](lean/ObservationBounds/README.md)

直接前提　[FO19](topics/FO19.md) · [FO01](topics/FO01.md) · [FO05](topics/FO05.md) · [FO06](topics/FO06.md)
