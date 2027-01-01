# 给接手研究的 AI

[研究路线和复验范围](GUIDE.md) 按任务列出五个入口。[原题与新进度](NEXT.md) 记录了有限表、等距图、稀有事件和参考设计。先看 [本轮成果](RESULTS.md)，再查[先行工作与来源](REFERENCES.md)。按实际使用区分数学前提、借鉴的方法和研究动机。

先分清要恢复一个答案、一个连续读数，还是整个对象。写明可见读数、允许的操作、误差和成功概率。固定预算时问最小误差，固定精度时反问必要的观测与预算。按需读一张卡和直接前提，通常无需把整份索引或网页载入上下文。

切面问题先读[中文导读](mathematics/slices-zh.md)。[英文证明](mathematics/affine-slices.md)给出固定参数下的界，引用 Lean 时应区分[独立方程与刚体运动版](lean/AffineSlices/README.md)和仿射平面上的不变测度。后续研究在原快照外记录。

## 本轮成果编号

[FO 系列](RESULTS.md) 单列于 `results.json`，与原 `INDEX.json` 在打开地图和执行查询时合并。`python -IB find.py FO09 --to FO05` 只走实际证明前提。`python -IB find.py Y48` 还能显示哪些后续研究把旧题当作背景。`--refs` 和 `--ideas` 也可直接用 FO 题号。

继续登记时保留原题号。后续材料使用未占用的 FO 号，列明日期、主张、检验范围、正文、脚本和具体依赖。`sourceIds` 与 `ideas` 对应 L 和 H 编号。运行 `python -IB build.py` 后再用 `python -IB check.py` 验证。不要把新结论写成原快照已核验的条目。

## 最短查询

想找回早先的直觉和反例，先读 [灵感手记](IDEAS.md)，或运行 `python -IB find.py --ideas 折纸`。H 编号是探索记录，不是定理或数学依赖。想接着研究时，先按题号复查当前结论。新灵感在 `ideas.json` 里追加未用的 H 编号，保留起意者、最初设想、后来证据、可检验的追问和题号。只知道想法时可在记录中注明待核。后续修正保留最初猜想及其失效条件。运行 `python -IB build.py` 更新手记、题卡和离线页。

- 有编号就读 `topics/<编号>.md`，或运行 `python -IB find.py Y41 --json`。
- 查前人工作可运行 `python -IB find.py --refs S9 --limit 4` 或 `python -IB find.py --refs 2409.10368 --json`。L 编号是笔记来源，不能代替论文引用。用 `references/sources.json` 维护线索，重跑 `build.py` 更新来源页和卡片。
- 没有编号时运行 `python -IB find.py 三点 --limit 5`。空格分词取交集。英文关键词仅覆盖精选入口。可用 `--limit 500` 扩大返回条数。
- 找依赖链用 `python -IB find.py Y8 --to S9`。无路径只表示当前快照未登记，不能推出两个题目互不相关。
- 题面里说“几次”时，先判定指抽样点数、环长、矩的次数还是交互轮数。

| 提问 | 先看 | 最容易越过的条件 |
|---|---|---|
| 八个数、随机提问 | [Y76](topics/Y76.md) → 对读 [R-D10f](topics/R-D10f.md) | 猜一项属性和模拟整个实验的要求不同。 |
| 月牙、胜区 | [G8](topics/G8.md)、[G9](topics/G9.md) | G7 是历史区间。 |
| 谱与恢复精度 | [S9](topics/S9.md)、[Y5](topics/Y5.md)、[Y8](topics/Y8.md) | 精确识别不能保证有限噪声下有统一精度。 |
| 三点、球谐、方向 | [Y41](topics/Y41.md)、[Y50](topics/Y50.md) | 三点联合律包含的统计量远多于三个数。 |
| 从观测恢复指定量或整张图 | [Y52](topics/Y52.md)、[Y55](topics/Y55.md) | 给定参考、候选类和精度。区分统一存在有限预算与给出最优样本量。 |
| 独立、固定预算、自由预算 | [P2](topics/P2.md)、[P4](topics/P4.md)、[P5](topics/P5.md) | 逐轮条件独立和按历史选问不能直接互换。 |
| 两轮比较 | [R-D20c](topics/R-D20c.md)、[打分推论](mathematics/score-curves.md) | 原协议的核验不自动覆盖曲线限制下的推论。 |

## 读证据

`INDEX.json` 中 `topics` 以题号为键。`requires` 由本题指向数学前提，`background` 指向背景材料，映射的值是关系说明。`bridges` 只供对读。反向依赖 `used_by` 由查询程序计算。空说明保持为空。

`status` 记录原研究的核验范围。只在 `attachment` 存在且文件内容覆盖所引命题时，才能说本仓库提供该证明。核查 `caution` 与[证据说明](EVIDENCE.md)。把已知结果、文献、猜想、反例和本次新推导分开。回答中给出题号、相应前提及具体文件，避免对首创性作无来源的推断。

## 写入和复核

归档题卡的材料来自 `INDEX.json`。在原始快照之外追加研究时修改 `results.json`，保持编号永久稳定。`topics/`、`ROADMAP.md` 和 `index.html` 由 `python -IB build.py` 生成。网页源文件为 `tools/reader.template.html`。涉及勘误时在 [EVIDENCE.md](EVIDENCE.md) 保留旧适用域。小范围复核用 `python -IB check.py`，需要重编译 Lean 时进入[对应的证明项目](GUIDE.md#如何复验)。
