# 原文定位

[线索目录](README.md) · [引用说明](../REFERENCES.md)

以下是旧稿保留的外部链接。标题沿用当时的笔记，页码和行号按原链接保留。尚未逐条复核版本或可访问性。

## L181

**从猜一个到留前几名，多元高斯比较的 Lean 证明**

原题稿中出现　[M4](../topics/M4.md)

### 接下来值得回看的联系

- [2023 年关于 ROC 与累计排名的论文](https://ris.utwente.nl/ws/portalfiles/portal/444645695/On_the_Relation_Between_ROC_and_CMC.pdf#page=6)　ris.utwente.nl

- [直接先例](https://arxiv.org/pdf/2607.14087#page=8)　arXiv 2607.14087

## L182

**一阶矩能辨认整套有编号的前 k 名胜区**

### 胜区和分差的区别

- [Chow 原文](https://doi.org/10.1109/FOCS.1961.24)　doi.org

- [De 等关于 Chow 参数与重建的论文](https://arxiv.org/abs/1206.0985)　arXiv 1206.0985

## L183

**同一张换榜图，为什么一套点走 90°，另一套得走 1200° 以上？**

原题稿中出现　[I4](../topics/I4.md)

### 三个问题的共同结构

- [Claverol 等的定理 4](https://arxiv.org/pdf/2207.13788)　arXiv 2207.13788

### 如何复核，以及还缺什么

- [阈值函数的一阶观测](https://arxiv.org/abs/1206.0985)　arXiv 1206.0985

- [方位刚性](https://arxiv.org/abs/1408.6552)　arXiv 1408.6552

## L184

**入选编号与两次方向的内积，能否找回原始点的位置？**

### 三、一个直接的变分表述

- [Zhao 与 Zelazo，方位刚性](https://arxiv.org/abs/1408.6552)　arXiv 1408.6552

- [凸多面体的不可分解性](https://doi.org/10.1007/s00454-008-9051-4)　doi.org

## L185

**一条榜单路径能积累多少转角？二维与三维的固定 k 结论**

### 3. 单位二球面上的组合计数完成最后一步

- [原论文定理 4 和式 (5)](https://arxiv.org/pdf/2207.13788)　arXiv 2207.13788

## L186

**SharpTV · 独立乘积总变差的最佳统一常数**

原题稿中出现　[P2](../topics/P2.md)

### 复验

- [Mathlib 提交 c44e0c8](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b)　leanprover-community/mathlib4

### 文献定位

- [Kontorovich 的定理 1 和引理 2](https://arxiv.org/pdf/2409.10368v2)　arXiv 2409.10368v2

- [Long 的固定总间隔研究](https://hexagonmath.org/2611.00708v1)　hexagonmath.org

## L187

**复验记录 · 2026-12-14**

### 读结果时应注意的三个区别

- [Environment.replay](https://github.com/leanprover/lean4/blob/v4.19.0/src/Lean/Replay.lean)　leanprover/lean4

## L188

**独立、分布可不同的乘积总变差下界，最佳常数**

### 1. 二值约化与权重

- [Kontorovich，引理 2](https://arxiv.org/pdf/2409.10368v2#page=4)　arXiv 2409.10368v2

## L189

**独立乘积的总变差下界，文献与本课题推导的对应**

编辑选取的对读　[P2](../topics/P2.md)

### 一、同一个下界的已有版本

- [Aryeh Kontorovich，On the tensorization of the variational distance，定理 1](https://arxiv.org/pdf/2409.10368v2#page=2)　arXiv 2409.10368v2

- [引理 2](https://arxiv.org/pdf/2409.10368v2#page=4)　arXiv 2409.10368v2

- [式 (13) 和随后证明](https://arxiv.org/pdf/2409.10368v2#page=6)　arXiv 2409.10368v2

- [Avital、Kontorovich、Vershynin、Zou，Total Variation Distance between Product Distributions: an Analytic Proxy，定理 1.1](https://arxiv.org/pdf/2609.21049#page=2)　arXiv 2609.21049

- [推论 3.1 及注 3.2](https://arxiv.org/pdf/2609.21049#page=4)　arXiv 2609.21049

- [Gleb Smirnov，TV between Bernoulli products, up to constants，定理 1.1](https://arxiv.org/pdf/2609.19222v2#page=1)　arXiv 2609.19222v2

- [定理 3.1](https://arxiv.org/pdf/2609.19222v2#page=5)　arXiv 2609.19222v2

### 二、已经找到的中央门槛定理

- [Christopher D. Long 的 The exact Poisson–binomial comparison in every dimension](https://hexagonmath.org/2611.00708v1)　hexagonmath.org

- [Kontorovich 的 MathOverflow 问题](https://mathoverflow.net/questions/476847/minimizing-total-variation-under-constraint)　mathoverflow.net

- [Long 的定理 1.1 及式 (1.1)](https://hexagonmath.org/pdf/2611.00708v1#page=1)　hexagonmath.org

- [Lean 主定理声明，第 20 至 42 行](https://github.com/long-mathematics/poisson-binomial-comparison/blob/b34cde620016c85e5c7d5461630c0fde3f098d4b/PoissonBinomialComparison/MainTheorem.lean#L20-L42)　long-mathematics/poisson-binomial-comparison

- [覆盖记录](https://github.com/long-mathematics/poisson-binomial-comparison/blob/b34cde620016c85e5c7d5461630c0fde3f098d4b/FORMALIZATION_STATUS.md)　long-mathematics/poisson-binomial-comparison

- [Kontorovich 定理 3](https://arxiv.org/pdf/2409.10368v2#page=3)　arXiv 2409.10368v2

### 三、柯西积分、傅里叶变换和 Hölder 的来处

- [Vedaldi 与 Zisserman 的 Efficient Additive Kernels via Explicit Feature Maps，第 3 节、图 1](https://www.robots.ox.ac.uk/~vgg/publications/2010/Vedaldi10/vedaldi10.pdf#page=3)　www.robots.ox.ac.uk

- [Kontorovich，A homogenization principle for total variation，式 (1) 至 (4)、定理 1](https://arxiv.org/pdf/2604.03882#page=2)　arXiv 2604.03882

- [文中提到的 $8/9$](https://arxiv.org/pdf/2604.03882#page=1)　arXiv 2604.03882

- [Eskenazis、Nayar、Tkocz，第 3 节，式 (9) 至 (12)](https://link.springer.com/article/10.1007/s00208-023-02669-9#Sec3)　link.springer.com

## L190

**哪些数学步骤已经通过 Lean？**

原题稿中出现　[G10](../topics/G10.md)

### 怎样复核

- [Lean 官方公理说明](https://lean-lang.org/doc/reference/latest/Axioms/)　lean-lang.org

## L191

**月牙什么时候被三角形赶上？**

原题稿中出现　[G7](../topics/G7.md)

### 推导和复核

- [Random sections of spherical convex bodies](https://arxiv.org/abs/2007.07297)　arXiv 2007.07297

## L192

**等边三角形反超月牙的独立积分证书**

### 为什么误差界能决定符号

- [Arb 球算术](https://python-flint.readthedocs.io/en/latest/arb.html)　python-flint.readthedocs.io

## L193

**临界胜率的精确方程**

- [Arb 实数区间运算](https://python-flint.readthedocs.io/en/latest/arb.html)　python-flint.readthedocs.io

## L194

**月牙的全局临界胜率**

原题稿中出现　[G8](../topics/G8.md)

- [Globe-hopping](https://arxiv.org/abs/2001.06442)　arXiv 2001.06442

## L195

**查新结论，哪些已经有人做过？**

### 2. 最接近的前身

- [Berg、Ordentlich、Shayevitz，2024 修订综述，§3](https://arxiv.org/pdf/2312.15225#page=9)　arXiv 2312.15225

- [Grudka 等，2013，命题 1](https://arxiv.org/pdf/1303.5591#page=2)　arXiv 1303.5591

- [Cohen、Ganor、Raz，2014，定理 10、引理 12](https://drops.dagstuhl.de/storage/00lipics/lipics-vol028-approx-random2014/LIPIcs.APPROX-RANDOM.2014.618/LIPIcs.APPROX-RANDOM.2014.618.pdf#page=5)　drops.dagstuhl.de

- [Braverman、Garg、Zamir，2021，§5](https://www.ias.edu/sites/default/files/BrGaZa21.pdf#page=20)　www.ias.edu

- [Managoli 与 Prabhakaran，2026-11 修订稿](https://arxiv.org/abs/2605.12063)　arXiv 2605.12063

- [Garg、Raz、Tal，2017](https://arxiv.org/abs/1708.02639)　arXiv 1708.02639

- [相关 Lean 实现](https://github.com/cslib-community/cslib-frontier/blob/f082e6b3df3c1c19c00a4d3a77420bf8ecc35e77/CslibFrontier/Computability/BranchingProgram/ExtractorLearningLowerBound.lean#L26-L52)　cslib-community/cslib-frontier

- [Dong、Roth、Su，Gaussian Differential Privacy，定理 3.5](https://arxiv.org/pdf/1905.02383#page=19)　arXiv 1905.02383

- [Campbell、Engelund，2026，命题 2.3](https://arxiv.org/pdf/2607.20373#page=4)　arXiv 2607.20373

- [Massart，2000，附录引理 5.2](https://www.numdam.org/article/AFST_2000_6_9_2_245_0.pdf#page=57)　www.numdam.org

- [公开 Lean 实现](https://github.com/cslib-community/cslib-frontier/blob/f082e6b3df3c1c19c00a4d3a77420bf8ecc35e77/CslibFrontier/Probability/BitString/Massart.lean#L130-L155)　cslib-community/cslib-frontier

## L196

**高斯比较的先例，以及不用热方程的另一条路**

### 2. 实际有多接近？

- [§2，定理 2.1](https://link.springer.com/content/pdf/10.1007/BF00366270.pdf#page=3)　link.springer.com

- [2017 年修订稿，式 (2.14)–(2.16)](https://arxiv.org/pdf/1606.08920#page=10)　arXiv 1606.08920

- [附录 A，式 (A.5)–(A.7)](https://arxiv.org/pdf/1606.08920#page=27)　arXiv 1606.08920

- [命题 2.3，式 (2.6)](https://arxiv.org/pdf/2607.20373#page=4)　arXiv 2607.20373

- [Gaussian Differential Privacy，作者稿定理 3.5](https://arxiv.org/pdf/1905.02383#page=19)　arXiv 1905.02383

- [2022 年定理 1](https://arxiv.org/pdf/2210.17520#page=2)　arXiv 2210.17520

- [2023 年修订稿，定理 11 及其证明](https://arxiv.org/pdf/2209.15596#page=7)　arXiv 2209.15596

- [2026-11-07 修订稿，定理 3.5–3.6](https://arxiv.org/pdf/2602.06756#page=6)　arXiv 2602.06756

### 3. 另一条较短的下界证明

- [Haeusler，1988](https://doi.org/10.1214/aop/1176991901)　doi.org

- [Mourrat，2013，定理 1.1，式 (1.3)](https://arxiv.org/pdf/1103.5050#page=2)　arXiv 1103.5050

## L197

**上界的先例，怎样区分已知技巧和本题的结论？**

### 1. 逐前缀重标号有明确的先例

- [Free randomness amplification using bipartite chain correlations，2013，命题 1](https://arxiv.org/pdf/1303.5591#page=2)　arXiv 1303.5591

- [补充材料第 6 页，式 (31) 及紧随的归纳](https://arxiv.org/pdf/1303.5591#page=6)　arXiv 1303.5591

### 2. 研究对象最接近的单读程序工作

- [Two Sides of the Coin Problem，2014，第 4 页定义 3–5 和 §2.1](https://drops.dagstuhl.de/storage/00lipics/lipics-vol028-approx-random2014/LIPIcs.APPROX-RANDOM.2014.618/LIPIcs.APPROX-RANDOM.2014.618.pdf#page=4)　drops.dagstuhl.de

- [第 5–6 页定理 10 与引理 12](https://drops.dagstuhl.de/storage/00lipics/lipics-vol028-approx-random2014/LIPIcs.APPROX-RANDOM.2014.618/LIPIcs.APPROX-RANDOM.2014.618.pdf#page=5)　drops.dagstuhl.de

- [Tight Space Complexity of the Coin Problem，2021，首页与 §5](https://www.ias.edu/sites/default/files/BrGaZa21.pdf#page=1)　www.ias.edu

- [Memory Constrained Adversarial Hypothesis Testing，2026-11 修订，前两页](https://arxiv.org/pdf/2605.12063#page=1)　arXiv 2605.12063

### 3. 真正产生指数宽度阈值的是哪一步？

- [Massart，2000，附录引理 5.2](https://www.numdam.org/article/AFST_2000_6_9_2_245_0.pdf#page=57)　www.numdam.org

- [CslibFrontier 的 Lean 声明与证明，固定提交第 130 行起](https://github.com/cslib-community/cslib-frontier/blob/f082e6b3df3c1c19c00a4d3a77420bf8ecc35e77/CslibFrontier/Probability/BitString/Massart.lean#L130-L155)　cslib-community/cslib-frontier

- [一般分支程序定义](https://github.com/cslib-community/cslib-frontier/blob/f082e6b3df3c1c19c00a4d3a77420bf8ecc35e77/CslibFrontier/Computability/BranchingProgram/Basic.lean#L15-L31)　cslib-community/cslib-frontier

### 4. 有序二元决策图方向

- [ECCC TR99-011，原报告摘要](https://eccc.weizmann.ac.il/eccc-reports/1999/TR99-011/index.html)　eccc.weizmann.ac.il

## L198

**文档改了，能沿着一条路移动问题，保住旧输出吗？**

### 1. 每个旧输出的可达条件

- [Wainwright 与 Jordan，命题 3.2 和定理 3.3](https://www2.cs.arizona.edu/~pachecoj/courses/csc665-1/papers/WainwrightJordan_TR2008.pdf#page=65)　www2.cs.arizona.edu

- [Rubacher 2026](https://proceedings.mlr.press/v306/rubacher26a.html)　proceedings.mlr.press

### 4. 一条直线的三种弯法

- [Dembo 与 Montanari 的 Ising 模型，式 (2.7)](https://arxiv.org/pdf/0804.4726#page=5)　arXiv 0804.4726

## L199

**两张平面交换位置后，张量的谱价格会回来吗？**

### 1. 从两个会交换的平面开始

- [Conway、Hardin、Sloane 的 Grassmann 弦距离嵌入，定理 2](https://arxiv.org/pdf/math/0208004#page=20)　arXiv 0208004

- [欧氏张量几何定理 1.1](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/intro.tex#L39-L58)　openai/math

### 原文与本页的区分

- [原文关于移动指标的界](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/prices.tex#L64-L77)　openai/math

- [联合凸性命题](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/prices.tex#L493-L513)　openai/math

- [等距不变的 Hilbert 空间价格系统](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/hilbert.tex#L12-L31)　openai/math

- [线性收缩不增价](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/hilbert.tex#L119-L135)　openai/math

### 附录 A. 何时才可忽略指标的排列？

- [Fadell 与 Neuwirth 的配置空间论文](https://www.mscand.dk/article/download/10517/8538)　www.mscand.dk

### 附录 B. 算术手稿中直接可用的群码公式

- [OpenAI 2026 年 12 月 11 日版 Arithmetic tensor geometry 的附录 A](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L6990-L7040)　openai/math

- [Zhou 第 4.3 节](https://arxiv.org/pdf/2611.38525#page=78)　arXiv 2611.38525

- [算术稿关于切分积分的讨论](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L520-L557)　openai/math

### 移动和多留一份旧坐标

- [线段复制引理](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L7089-L7101)　openai/math

### 附录 C. 两层包含都可能严格

- [算术张量几何手稿用来比较切秩的 little Coppersmith–Winograd 张量](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L310-L334)　openai/math

### 切秩相同，谱价格却可能不同

- [原文定义](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L237-L253)　openai/math

- [欧氏稿对普通和的估计](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/prices.tex#L118-L131)　openai/math

### 来源与复核边界

- [OpenAI 数学仓库 2026 年 12 月 12 日合并版本](https://github.com/openai/math/commit/0a7d702ba75db81ba09de7600adeefcd637588c1)　openai/math

- [双误差定理](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L232-L301)　openai/math

- [第 379 组的 Lean 范围](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/379.md)　openai/math

## L200

**两张平面交换位置时，怎样让记忆跟着走？**

原题稿中出现　[A5](../topics/A5.md)

### 一次交换说明了什么？

- [欧氏张量几何原文](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/intro.tex#L39-L58)　openai/math
