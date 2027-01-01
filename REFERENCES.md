# 前人的工作，我们借了哪一步？

[首页](README.md) · [历史线索目录](references/README.md) · [按笔记查原链接](references/sources.json) · [下一题](NEXT.md)

这里区分三种关系。**先行结果**会影响如何表述贡献。**方法来源**提供具体的工具或证明步骤。**对读**帮助提出问题，只有核实假设和推导后才可能成为数学前提。引用原作时，请保留作者或项目、标题、具体版本与定理、页码或行号。下列对照不会改变研究索引中的依赖关系。

## 1　先把三角形的来路说清

**问题出处。** OpenAI 的 *Synthetic arithmetic cohomology I* 在下列版本讨论三角形常数。这是旧稿的出发点，今天的进展需另查。[原稿导论，第 859–866 行](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L859-L866) · [当时的阅读线索](references/refs-101.md#l106)

**后来找到的先行工作。** 项目最初的三角形常数推导已有公开先例。引用公式时先看 yyxxddjj 的[图上 Riemann–Roch 稿](https://github.com/yyxxddjj/math-preprints/blob/4a5547c7dc731de16b7586e55fea2e05d7266e31/2026-12-sac-graph-riemann-roch/sections/01-introduction.tex#L3-L35)，另可核对 jacobalansussman 的[独立 Lean 声明](https://github.com/jacobalansussman/arithmetic-triangle/blob/560cf559af0fa15aac9987709c09c5e8272128f9/full/FullSolution.lean#L15-L56)。两个链接分别指向外部工作，不能据此推定 OpenAI 主仓库已收录或本文覆盖相同假设。

**我们继续问什么。** [R-A](topics/R-A.md) 与 [R-A5](topics/R-A5.md) 关心有限宽度模型里的损失和修复。逐项检查换边需要的宽度条件，以及有限模型的取等例能否实际进入算术系统。三角形原公式不列作本项目首创。[复核记录的外部来源](references/refs-101.md#l110) · [早期推导中用过的材料](references/refs-101.md#l111)

## 2　从环读数到恢复精度

| 原作与定位 | 对应题目 | 可以借用什么，何处需要停下来 |
|---|---|---|
| OpenAI，*The arithmetic tensor curve* [IV §19](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/IV/paper.tex#L12673-L12739) | [S9](mathematics/S9.md) · 对读 | 环上的乘积可整理成幂迹。IV 的精确恢复读法不能直接给出有限噪声下的精度，S9 的有限维正半定条件也不能默认移植。 |
| OpenAI，牛顿多体潮汐观测 [III §2](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Tidal-observation-and-steering-in-the-Newtonian-N-body-problem-December-29-2026/build/main.tex#L408-L533) | [谱窗问题](OPEN_PROBLEMS.md) · 方法线索 | 从二阶开始，用连续幂和分离节点和权重。先检查已知节点数、互异、非零等前提，不能直接丢弃无限谱尾。 |
| Céline Aubel、Helmut Bölcskei，[确定性噪声分析，定理 1](https://arxiv.org/pdf/1604.07196#page=3) | [Y8](topics/Y8.md) · 对读 | 查节点估计的有限误差界时，先看矩阵条件数及噪声假设。谱窗内的总重数是另一个目标。 |
| OpenAI，*The arithmetic tensor curve* [XX 三阶矩引理](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/XX/paper.tex#L6811-L6867) | [Y41](topics/Y41.md) · 对读 | 在行独立、权重为正等条件下，由包含共轭的混合矩恢复各行。三阶混合矩、三点完整联合律、三个环均值三者要分别核对。 |
| Animashree Anandkumar、Daniel Hsu、Sham M. Kakade，[A Method of Moments for Mixture Models and Hidden Markov Models，2012](https://proceedings.mlr.press/v23/anandkumar12.html) | XX 的方法背景 | 用低阶矩形成可观测算子的思路已有先例。追溯技术时可直接读[引理 1–2 附近](https://proceedings.mlr.press/v23/anandkumar12/anandkumar12.pdf#page=6)。 |

[这轮对读的完整外链清单](references/refs-081.md#l090) 保留了发布记录、原文行号和相关篇章。早期完成的 S9 与 Y41 不以这次后来读到的材料作证明前提。

## 3　球面反演与下一题

- **一般位置和有限候选。** Zhou Fan、Roy R. Lederman、Yi Sun、Tianhao Wang、Sheng Xu 讨论高噪声群轨道估计。对照 [Y26](topics/Y26.md) 时检查推论 4.2(a) 和注 4.3 所用的带宽、一般位置与有限轨道表述。只剩有限个候选与只剩一个轨道是不同结论。[论文定位](https://arxiv.org/pdf/2107.01305#page=14)
- **球壳数量。** Tamir Bendory、Dan Edidin、Josh Katz、Shay Kreymer 的 *Orbit recovery for spherical functions* 提供了三阶恢复的参照。先对照球壳数与群作用，再判断能否用于 [Y41](topics/Y41.md) 的单球面实验。[定理 2.2](https://arxiv.org/pdf/2508.02674#page=3) · [原笔记线索](references/refs-081.md#l091)
- **两个候选与全表。** [三点实验的文献入口](references/refs-081.md#l087) 和 [Gill、Grünwald 的有限粗化模型](https://arxiv.org/pdf/0811.0683#page=4) 分别对应两条历史路线。后者可对读 [Y73](topics/Y73.md) 与 [Y76](topics/Y76.md)，有助于检查提问机制。它没有自动提供 [下一题](NEXT.md) 要求的真实球面构造。[本轮检验资料](references/refs-261.md#l263)列出配对组合、卡方下界和球谐加法的出处。[球面构造](mathematics/pair-to-list.md)再核对观测端的秩和实际采样约束。

[二元轮数与局部密度](references/refs-261.md#l264)列出相对熵下界和局部熵估计的相关文献。[参数维数与局部打包](references/refs-261.md#l265)区分近单位阵的秩、低次多项式核的秩与一般集合的覆盖数。共同的工具不能替代各自的可实现性证明。

[等距图构造的文献](references/refs-261.md#l267) 涉及 Funk–Hecke 公式与二进制码的 Plotkin 界。将顶点统计实现成连续图、保住指定的局部均值并控制三点记录变化，是本版另外核对的条件。

[同一整数预算的高斯比较](references/refs-261.md#l268) 接回 M4 的先行材料。已有静态高斯比较和极值分布排序不自动包含本课题的球面实现与逐候选整数门槛。本文单独写出了高斯比较推导。

[稀有球冠与分层能量](references/refs-261.md#l269) 指向有界差分和球谐归一化的来源。稀有观测出现在哪里、是否会在三点联合律里保留下来，需要另行构造和核对。

[共享信号的替换法](references/refs-261.md#l270) 参考了逐项交换独立变量的经典方法。这里按一轮共同乘子匹配前两阶，保留第三阶。静态的正态比较不直接适用于这个构造。

[稳定参考层的先行工作](references/refs-261.md#l271) 包括 Liu 与 Moitra 的频率递推、Bendory 等的球面轨道恢复。本文重新检查了由高频参考读低频目标、多个配对共用同一层时的独立性，以及重叠频率为何会破坏统一误差速度。原文的假设与[当前三比例问题](mathematics/reference-layers.md)分别记录。

[能量与噪声代价](references/refs-261.md#l272) 单独记录三线性归一化、球面滤波和条件数的来源。[有界设计](mathematics/bounded-design.md) 使用的滤波范数和截断后的同时控制另附推导。

[等能量球壳的打包](references/refs-261.md#l273) 使用高斯矩形概率下界以及条件高斯的 Poincaré 方差界。独立均匀方向用于原始高斯在固定半径上的条件律，不能把额外约束后的方向当成独立。

[小角距标记的材料](references/refs-261.md#l274) 包括从欧氏空间限制到球面的协方差，以及计数的泊松近似。二者没有单独保证确定的连续球面图能生成指定的多候选实验。见[完整实现](mathematics/annular-signals.md)的第 3–5 节。

[前几名的文献位置](references/refs-261.md#l275) 区分两个来源。给定成对总变差之和时，首名正确率的上下界可由 Pinelis 的定理得到。Wu 与 Yang 等使用的矩匹配对偶把标量差距写成一致逼近误差。[本稿](mathematics/top-r.md) 的关键步骤是把任意观测的全部前几名命中率化为同一个整数分布，再把符合矩条件的两个分布做成真正能逐个子集互相模拟的实验。

[自适应观测的文献](references/refs-261.md#l276) 包括实验随机化判据、弱信号、分批设计与连续时间研究。[这里的估计](mathematics/adaptive-comparison.md) 直接比较两台仪器在有限决策树上的最优值。它来自平滑后的最优后续收益，以及两个候选之间的混淆量逐轮减少的恒等式。

[逐轮模拟](references/refs-261.md#l277) 借鉴分时信号的比较和擦除通道的经典判据。二次使用经典通道时，临场改问比预先定好更准确，已有公开例子。[我们的计算](mathematics/causal-erasure.md) 另外要求第一份回复按时交出，并衡量同一个模拟器服务所有询问者的最坏误差。

[轮数表的逆问题](references/refs-261.md#l278) 使用 Hellinger 变换、Berry–Esseen 界与欧氏距离矩阵。对读 Jacod 的过程收敛工作时应留意假设差异。这里对两个假设的独立重复直接计算三个幂次的重叠量，用[整数门槛](mathematics/inverse-table.md) 将不同难度的配对放到各自的尺度上。

[两轮与多轮反馈的先例](references/refs-261.md#l279) 讨论既有的临场优势以及大规模检测的不同目标。Harrow 等的两轮例子允许重复使用同一个菜单。[本页的有限曲线](mathematics/two-queries.md) 固定第一份信号，允许另设一份补问菜单。上界也限制同菜单的情形，取等构造不直接适用于该附加限制。

[二状态实验的几何](references/refs-261.md#l280) 可与 Bertschinger、Rauh 对二元 Blackwell 序的讨论对读。[两项抽签的证明](mathematics/query-lottery.md) 直接使用所有判断方式给出的平面凸包。原文的序结构不直接给出本项目的统一损失常数和支持项数。

### 切面问题

[Zhang 与 Kileel 的预印本 v4](https://arxiv.org/html/2311.05116v4)给出切面条件和覆盖数问题。这里按固定正精度、固定复杂度、单位球和增长的环境维数解释猜想 2.8。[英文证明](mathematics/affine-slices.md)还列出了允许精度或复杂度改变时会发生什么。关于随机超平面和打包方法参见[该笔记的来源](references/refs-261.md#l266)。正式引用时请标出所读版本，避免把对特定量词的结论扩张到所有读法。

## 4　常数与两轮比较

- **独立乘积的总变差。** Aryeh Kontorovich 的 *On the tensorization of the variational distance* 给出常数级下界与二值约化。引用 [P2](lean/SharpTV/README.md) 时，先注明这些先行结果，再单独指明最佳系数的 Lean 声明。另有 [Long 的固定总间隔研究](https://hexagonmath.org/2611.00708v1)，比较时要看约束按哪种尺度累积。[定理 1](https://arxiv.org/pdf/2409.10368v2#page=2) · [引理 2](https://arxiv.org/pdf/2409.10368v2#page=4) · [其他来源](references/refs-181.md#l189)
- **两轮比较。** Kowshik 与 Kumar 关于整数和阈值的工作可用于核对总位数界。需另查发言顺序、轮宽和打分路径的限制。[预印本定理 1](https://arxiv.org/pdf/1004.5570#page=2) · [交替序列相关来源](references/refs-001.md#l018) · [先行工作核查](references/refs-021.md#l022) · [本项目打分推论](mathematics/score-curves.md)

## 怎样查历史资料

~~~sh
python -IB find.py --refs P2
python -IB find.py --refs "三阶矩引理"
python -IB find.py --refs 2409.10368
python -IB find.py --refs "openai/math" --limit 5
python -IB find.py --refs L111 --json
~~~

首批从数学研究输出目录的 **262 份 Markdown 记录** 摘取有标题的外部链接。按笔记内部的相同 URL 去重后有 **1,460 处定位**，跨笔记合计 **1,084 个不同 URL**，其中 290 个指向 GitHub 的 `openai/math` 仓库。页码、提交、行号和版本不同的链接各自保留。同一篇论文会出现多次，清单也包括数据、项目、代码和讨论。L263 起按后续研究补入，不计入上述快照数。

L 编号标识一份来源笔记中的外链集合。**原题稿中出现**指该笔记恰好是研究题目的来源文件。**编辑选取的对读**是关联阅读建议。两种标记都针对整份笔记，引用具体条目前仍需查看章节。没有关联题号的条目也保留在线索目录里。原工作簿中的数学前提关系单独维护。

清单未收录所有纯文本书目、裸网址或项目之外的资料。历史链接保留了摘录时的标签，其中有些仅写“原文”或“定理”。未逐一在线核验这些网址、作者、版本和优先权。正式引用时应回到原作。外部手稿、代码和数据的权利归各自权利人。
