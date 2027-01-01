# 有限观测 · Finite Observations

**面对同一份有限信息，我们能做出哪些判断，又有哪些差异仍然分不出来？**

把八个数排成两行四列。问“在左半边吗”“在上排吗”“是偶数吗”，三次就能定位。现在把提问权交给随机仪器，只希望猜对奇偶。仪器每次都会告诉你它问了什么。两次之后，离三分之二的正确率还差多少？

在 [Y76 的规则](mathematics/Y76.md) 下，答案是 **1/384**。两种仪器可以在任意一对候选上表现完全相同，一旦要同时考虑八个数，它们的价值就分开了。这个例子也是整套研究的起点之一。

[从目录查题](ROADMAP.md) · [待研究问题](OPEN_PROBLEMS.md) · [证据与勘误](EVIDENCE.md) · [给 AI 的导航](AGENTS.md) · [如何贡献](CONTRIBUTING.md)

> **v0.1.0**　研究快照 2746，2026-12-30。六个方向，326 个主题。这里收录了研究索引和四条路线的精选材料。题号同时覆盖定理、实验、历史判断和问题。项目使用 AI 辅助探索、撰写与核验，尚未对全部记录逐条做独立同行评议。

## 四条可以直接检查的路线

| 想弄清的事 | 先读哪里 | 可以检查什么 |
|---|---|---|
| 每两种情况都能分清，合起来也行吗？ | [Y76 · 八个数](mathematics/Y76.md) | [枚举](checks/eight.py)与秩递推在八个候选上给出相同结果。区分自己选问与随机提问。 |
| 每个环长只准保留一个平均数，会损失多少信息？ | [S9 · 环读数](mathematics/S9.md) | 对指定凸球面多边形观测族与次数至多 $D$ 的空间，$D\ge1$ 时最坏放大倍数恰需前 $(D+1)^2$ 阶。书面证明同时给出上界和下界。 |
| 每次只获得一点独立信号，联合起来至少能分清多少？ | [P2 · 最佳统一常数](lean/SharpTV/README.md) | 条件独立时，总变差下界中的最佳系数是 $2\Phi(1)-1$。[Lean 主命题](lean/SharpTV/SharpTV.lean)与[复验记录](lean/SharpTV/VERIFICATION.md)均随附。 |
| 同样首报三种消息，换一条打分曲线能多比较几个数？ | [从 E11 到 R-D20c 的书面推论](mathematics/score-curves.md) | 两人各报唯一第一名，再各答一位。仿射为 8，二次为 9。[整数表](checks/curve.json)可复算。这里的任务是比较整数大小。 |

## 找到下一条有用的前提

**浏览器**　下载并解压整份仓库，双击 [index.html](index.html)。页面自带索引，离线可按编号、中文词或主方向过滤。地址结尾加 `#Y41` 可定位单题。代码托管站的文件预览里可直接读 [Markdown 总目录](ROADMAP.md)。

**Python 3.11+**　以下查询只用标准库，命令从仓库根目录运行。

~~~sh
python -IB find.py 环读数
python -IB find.py Y8 --to S9
python -IB find.py Y41 --json
~~~

第二条打印 `Y8 → Y5 → S9`。从恢复误差回查，需要先看如何把完整观测转为有限标签，再看单个环均值能保留什么。箭头从使用者指向前提。[Y41 的三点联合律](topics/Y41.md)属于另一种观测，不能直接替换 S9 的输入。

**快速复核**　运行 `python -IB check.py` 检查索引、链接、Lean 源码摘要和小型枚举。完整的 Lean 构建命令见 [P2](lean/SharpTV/README.md)。

## 引用和贡献

以题号、版本、文件路径、具体段落或定理名定位。示例为 *Finite Observations*, v0.1.0, P2, `lean/SharpTV/SharpTV.lean`, `SharpTV.bestConstant`。能取得发布提交号时请一并注明。[引用元数据](CITATION.cff)使用项目名。若卡片仅作索引，请将其作为线索，另查原证明。

欢迎补充文献、反例、适用条件及可复算的例子。[贡献指南](CONTRIBUTING.md)包含最小示范。当前版本尚未指定再分发或改编许可。

*English entry.* This Chinese-language catalogue maps finite observations to identifiable quantities, ambiguity and error. Start with [SharpTV](lean/SharpTV/SharpTV.lean) for a formal result or run `python -IB find.py "cycle moments"`. A topic's recorded verification status and the files actually distributed with it are separate fields.
