# SharpTV · 独立乘积总变差的最佳统一常数

[主定理入口 SharpTV.lean](SharpTV.lean) · [复验记录](VERIFICATION.md) · [内核复验程序](audit/Replay.lean)

A 与 B 是两个可能的世界。如果真实世界是 A，各轮分别服从 $P_i$，如果是 B，则分别服从 $Q_i$。给定真实世界后各轮相互独立。每轮可以有自己的可测空间和概率分布。

令 $\delta_i$ 为第 $i$ 轮总变差， $R$ 为这些数的欧氏范数， $D$ 为联合分布的总变差。总变差取可测事件概率之差的绝对值的上确界，范围为 $[0,1]$。在等先验二分类中，最佳平均正确率为 $(1+D)/2$。

```math
D\ge (2\Phi(1)-1)\min(1,R),\qquad R=\sqrt{\sum_i \delta_i^2}.
```

$\Phi$ 表示标准正态分布函数。Lean 里直接写出密度从负无穷到给定实数的积分。常数 $2\Phi(1)-1$ 约为 0.6826894921。形式化中使用积分精确值，没有用小数代替常数。

| Lean 定理 | 证明内容 |
|---|---|
| `SharpTV.lower` | 任意有限索引、任意逐坐标可测空间、各自两份概率测度下的下界，包含零信号。 |
| `SharpTV.strictLower` | 总强度 $R>0$ 时严格大于该下界。 |
| `SharpTV.counterexample` | 每个严格更大的实数，都能被一个 $R=1$ 的有限布尔乘积实验击败。 |
| `SharpTV.bestConstant` | 用 `IsGreatest` 断言该数是有效系数集合的最大元。 |

最后一项的集合用 `Fin n` 和普通类型宇宙 `Type` 定义。前两项本身对索引和样本空间有宇宙多态性。反例只需布尔变量，足以排除更大系数。有限实验在 $R>0$ 时都严格高于下界，常数仍然最佳，因为有一系列越来越多轮的实验可以无限逼近它。

## 怎样读证明

1. [Defs](SharpTV/Defs.lean) 和 [Measure](SharpTV/Measure.lean) 规定归一化。用 Hahn 分解选取每轮的最优事件，把任意观测压成一个比特。单轮总变差保持，多轮联合总变差只能下降或持平。另构造真实的布尔概率测度，用于最优性。
2. [Cauchy](SharpTV/Cauchy.lean) 由傅里叶反演证明标准柯西分布的特征函数。[Overlap](SharpTV/Overlap.lean) 将联合重叠率表示为使用同一个柯西变量的乘积积分。[Aggregate](SharpTV/Aggregate.lean) 用逐点加权算术几何平均不等式分离各轮，直接取得证明主定理需要的加权和。
3. [WaveBasic](SharpTV/WaveBasic.lean)、[UnitMoments](SharpTV/UnitMoments.lean)、[BitAlgebra](SharpTV/BitAlgebra.lean) 用单位圆变换、整数次矩和多项式一致逼近处理连续实数次幂。这里无需把整个圆周卷绕密度当作已知定理。
4. [Crossing](SharpTV/Crossing.lean) 证明偏置情形到对称情形的矩比较。[Beta](SharpTV/Beta.lean) 先逐点用微积分基本定理再交换积分并归一化。[BitMoment](SharpTV/BitMoment.lean) 将这些结论接在一起。
5. [Scalar](SharpTV/Scalar.lean) 及其依赖覆盖任意实参数的标量界、严格递降、控制收敛和标准正态分布换算。[Lower](SharpTV/Lower.lean) 处理零坐标、占主导的坐标和一般情形。
6. [Sharpness](SharpTV/Sharpness.lean) 和 [SharpnessAux](SharpTV/SharpnessAux.lean) 对每个正整数 $k$ 建立 $2k$ 轮的精确见证，再用极限排除任何更大的统一系数。

形式化范围以上述四条主定理为准。它覆盖统一下界及最优性，未将研究笔记中其他方向的近极值分类、各强度区间精确包络、全部加强式或新颖性判断包括在内。

## 复验

[索引 P2](../../topics/P2.md) · [原核验摘要](verification.json)

原项目已编译和重验。此处随附同一批源文件及核验报告。打包时仅比对 LF 规范化后的 SHA-256，没有重复构建。首次复验需要 Lean 4.19.0 和网络或已备好的依赖。在本目录运行

~~~sh
lake update
lake exe cache get
lake build SharpTV
lake env lean --run audit/Replay.lean
~~~

仓库未打包 Mathlib、缓存或工具链。审计程序使用相同版本 Lean 内核，不能取代对命题和实际建模假设的核查。

## 文献定位

[Kontorovich 的定理 1 和引理 2](https://arxiv.org/pdf/2409.10368v2)给出同一归一化的常数级下界和二值约化。[Long 的固定总间隔研究](https://hexagonmath.org/2611.00708v1)包含此前同分布实验的中央门槛结论。这里的约束量使用总变差平方和。当前 Lean 证明只依赖固定的 Mathlib 环境及项目源文件，无需假定上述手稿结论。本记录不作首创判断。
