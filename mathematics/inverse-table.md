# Can a table of binary testing times recover the whole experiment?

[中文导读](inverse-zh.md) · [Adaptive comparison](adaptive-comparison.md) · [Online simulation](causal-simulation.md) · [Exact grid checks](../checks/inverse_table.py)

**Answer in a small-contrast regime.** For fixed finite state count, one threshold per pair determines an asymptotically equivalent Gaussian model for every repetition count, even when the testing times have very different scales. One additional scalar check per pair characterizes when this Gaussian reconstruction is valid. It is a check on the observation laws and cannot in general be inferred from the times themselves.

## 1. Definitions and statements

There are $M\ge2$ possible states. A query specifies a known experiment $P=(P_i)$, one law per state. Repetitions are independent given the state and selected query. The menu is finite in each problem and every query may be repeated. It may vary along a sequence. The state count is fixed. For states $i,j$ define $T_{ij}$ using independent repetitions of this query alone. It is the first positive integer at which a randomized decision can identify the truth with probability at least $2/3$ **under both states**. Set $T_{ij}=\infty$ for identical laws. Put

```math
z=\Phi^{-1}(2/3),\qquad
d_{ij}^2=\frac{4z^2}{T_{ij}},\qquad
h_{ij}^2=\int(\sqrt{p_i}-\sqrt{p_j})^2 .
```

Use any common dominating measure for the query. For distinct laws put

```math
K_{ij}=\int (p_i^{1/4}-p_j^{1/4})^4,\qquad
\xi_{ij}=\int\frac{|\sqrt{p_i}-\sqrt{p_j}|^3}{\sqrt{p_i}+\sqrt{p_j}},
\qquad
\lambda=\max_{a,i,j}\frac{\xi_{ij}}{h_{ij}^2}.
```

Use $1/\infty=0$, zero integrand when both densities vanish, zero ratios on identical laws, and zero maxima for an empty index set. The maximum includes all queries $a$ in the menu. All these quantities are invariant under a change of dominating measure.

**Theorem.** Suppose the smallest finite $T_{ij}$ tends to infinity. The following conditions are equivalent.

1. The fourth-root diagnostic $\max K_{ij}/h_{ij}^2$ tends to zero.
2. $\lambda\to0$.
3. For each pair of distinct laws, its binary experiment at **its own** time $T_{ij}$ approaches the two Gaussian shifts with unit variance and means $-z,z$ in two-way total variation simulation distance, uniformly over the menu and pairs.
4. The full menu approaches the following Gaussian reconstruction from the tables alone, in both directions of online simulation, uniformly for all numbers of queries and all adaptive clients.

To reconstruct a query, fit centered vectors $v_i$ with smallest possible maximum **relative squared-distance error** to $d_{ij}^2$. Enforce zero distances exactly. If there is a choice, any minimizer works. The synthetic query in state $i$ returns a fresh $N(v_i,I)$ in dimension at most $M-1$. The infimum simulation errors in 4 are $O(M\lambda^{1/3})$ when 2 holds, with absolute implied constants. This rate is not claimed sharp.

In 3 the state names are preserved by the kernels. A single success probability at the threshold does not assert two-way simulation. In 4 the simulation rules may use the original laws. The synthetic model and the optimal scores on it need only the tables. The result is about the statistical information in a specified experiment, not a universal decoder for an unlabeled stream of numbers.

The proof below separates the elementary criterion for Gaussian binary limits from the [stronger online comparison](causal-simulation.md) used to pass to 4. For one fixed horizon without feedback the [fixed-design proof](adaptive-comparison.md) already suffices.

## 2. A fourth-root test and necessary conditions

The algebraic identity and three inequalities below have [finite-alphabet Lean proofs](../lean/ObservationBounds/ObservationBounds/Contrast.lean).

For a pair suppress the indices. Put $x=p^{1/4}$ and $y=q^{1/4}$. The identity $(x^2-y^2)^2=(x-y)^2(x+y)^2$ and Cauchy–Schwarz give

```math
K\le\xi,\qquad \xi^2\le4 h^2 K.
```

For the second inequality, split the integrand as $|x^2-y^2|$ times $(x^2-y^2)^2/(x^2+y^2)$, and use $(x+y)^2\le2(x^2+y^2)$. These estimates prove 1 equivalent to 2. Another Cauchy–Schwarz argument gives $h\le 2\xi/h^2$ for $h>0$, since

```math
h^4\le\xi\int|\sqrt p-\sqrt q|(\sqrt p+\sqrt q)
\le2h\xi .
```

For $0<s<1$ put $J_s=\int p^s q^{1-s}$, and write $A=J_{1/2},B=J_{1/4},C=J_{3/4}$. A direct expansion gives

```math
\frac K8=1-\frac{B+C}{2}-\frac34(1-A).
```

Under independent products the $J_s$ multiply. A randomized transformation can only increase them, by conditional Hölder. For two pairs on a common space with corresponding total variation distances at most $\epsilon$, the difference in $J_s$ is at most $(2\epsilon)^s+(2\epsilon)^{1-s}$. This follows by splitting the product difference, using $|u^s-v^s|\le|u-v|^s$ and applying Hölder. Thus two-way simulation to vanishing error forces convergence of all three product affinities, including cases with singular parts.

For the two shifts in 3, $J_s=\exp(-2s(1-s)z^2)$. Therefore 3 implies

```math
T(1-A)\longrightarrow z^2/2,\qquad
T(1-B),\ T(1-C)\longrightarrow 3z^2/8 .
```

Indeed if $a_T^T\to e^{-u}>0$ then $T(1-a_T)\to u$. Combining the three limits gives $TK\to0$ and $Th^2\to z^2$. This proves 3 implies 1. All arguments are valid along any sequence of pairs, giving uniformity.

For later use, at $T$ rounds the binary minimax success lies in $[2/3,2/3+h]$. An additional observation can be generated from the first law at cost at most $\mathrm{TV}(P,Q)\le h$. Moreover $h\to0$ whenever $T\to\infty$. At $T-1$ rounds the minimum **sum** of the two errors must exceed $1/3$, since a smaller or equal sum suffices for both constraints. This sum is the integral of the smaller density, at most $A^{T-1}$. Hence $h^2\le 2\log(3)/(T-1)$ for $T>1$.

If 4 holds, choose the same query $T$ times and restrict to two states. The resulting Gaussian experiment reduces exactly to a scalar shift pair with means $`\pm\sqrt T\,\lVert v_i-v_j\rVert/2`$ and unit variance, by taking the sample mean and projecting. Orthogonal components can be independently restored. Its minimax success is $`\Phi(\sqrt T\,\lVert v_i-v_j\rVert/2)`$ and must tend to $2/3$ by the preceding paragraph. Thus the scalar means tend to $\pm z$, proving 3. This implication works for any proposed unit-covariance Gaussian reconstruction.

## 3. Calibrating an integer threshold

We show the uniform relation

```math
T h^2=z^2+O(\xi/h^2)
```

as $\xi/h^2\to0$ for a pair. This estimate will control even very small entries of the fitted distance matrix. Set $a=\sqrt p,b=\sqrt q$ and $\gamma=\xi/h^2$. Under the probability measure with density $ab/A$, use $Y=\log(a/b)$ on the common support. The following pointwise errors are bounded by an absolute constant times $|a-b|^3/(a+b)$.

```math
\left|ab\log(a/b)-\tfrac12(a^2-b^2)\right|,\qquad
\left|ab\log^2(a/b)-(a-b)^2\right|,\qquad
ab|\log(a/b)|^3.
```

All products involving the logarithm are set to zero at $ab=0$. To verify the bounds, normalize $a+b=1$. Around $a=b$ expand $\log((1+t)/(1-t))=2t+O(t^3)$ with $t=a-b$ on this normalization. Away from equality the quotients extend continuously to the two endpoints. The case $a+b=0$ is zero.

Since $A=1-h^2/2$ and $h\le2\gamma$, the tilted mean is $O(\xi)$, the variance is $h^2(1+O(\gamma))$ and the third absolute centered moment is $O(\xi)$. For $n h^2$ in any fixed compact subinterval of $(0,\infty)$, the classical [Berry–Esseen inequality](https://arxiv.org/pdf/1111.6554#page=1) gives a Kolmogorov error $O(\gamma)$ for $S_n=\sum Y_l$ compared with $N(0,nh^2)$. Indeed the standardized error is $`O(\xi/(\sqrt n\, h^3))`$, the mean shift is $O(n\xi)$ and the relative variance error is $O(\gamma)$.

With a fair coin on ties, the likelihood test's error under $P$ equals

```math
A^n\mathbb E\left[e^{S_n}\left(\mathbf1_{S_n<0}+\tfrac12\mathbf1_{S_n=0}\right)\right]
```

under the tilted product. Under $Q$ replace $S_n$ by $-S_n$. Outcomes exclusive to one hypothesis are classified correctly. The test functions have bounded variation with an absolute bound, so Kolmogorov error controls both expectations, including atoms. For a centered normal of variance $v=nh^2$ this expectation is $e^{v/2}\Phi(-\sqrt v)$. As $A^n=e^{-v/2}(1+O(nh^4))$, both errors are $\Phi(-\sqrt v)+O(\gamma)$. The minimax error lies between their average, optimal for equal priors, and their maximum.

Take $n$ near $z^2/(2h^2)$ and $2z^2/h^2$ to bracket $T$. Now apply the uniform estimate at $T$ and $T-1$. Success crosses $2/3$ within an error $O(\gamma)$ in $v$ because $\Phi(\sqrt v)$ has positive derivative there and $h^2=O(\gamma^2)$. This proves the calibration with no lower bound on the likelihood ratio.

## 4. From the table to all queries

Fit a symmetric positive semidefinite matrix $G$ with $G\mathbf1=0$ and minimize $u\ge0$ subject to

```math
(1-u)d_{ij}^2\le G_{ii}+G_{jj}-2G_{ij}\le (1+u)d_{ij}^2 .
```

This includes identical pairs. A zero matrix is feasible with $u=1$. Centering and the upper bound on distances bound all Gram entries on $u\le1$, so a minimizer exists. Take a Gram factorization to obtain the vectors $v_i$. The usual [Euclidean distance matrix construction](https://www.convexoptimization.com/TOOLS/Gower1.pdf) is elementary here. If squared distances form a matrix $D$, the only possible centered Gram matrix is $-JDJ/2$ with $J=I-\mathbf1\mathbf1^\top/M$. A symmetric hollow $D$ is realizable exactly when this Gram matrix is positive semidefinite. Expanding its entries recovers the prescribed distances.

Under 2 the actual vectors $2\sqrt{p_i}$ in a common $L^2$ space have squared distances $4h_{ij}^2=d_{ij}^2(1+O(\lambda))$, by Section 3. After centering they span at most $M-1$ dimensions. They certify that the optimal $u$ is $O(\lambda)$, even though the fit uses only the integer tables. An additive eigenvalue truncation alone would not give this guarantee for pairs with very different times.

For two unit-covariance Gaussian observations with mean distance $s$,

```math
h_G^2=2(1-e^{-s^2/8})=s^2/4+O(s^4),\qquad
\xi_G=O(s^3)\quad(s\to0).
```

For the second estimate use $|\sqrt p-\sqrt q|/(\sqrt p+\sqrt q)=|\tanh(\log(p/q)/4)|$. The absolute third moment of the log likelihood under either law is $O(s^3)$ for $s\le1$, and $(\sqrt p+\sqrt q)^2\le 2(p+q)$. Now $s^2=d_{ij}^2(1+O(\lambda))$ and $h_{ij}\le2\lambda$. The parameters $\rho,\tau$ of the [online comparison](causal-simulation.md) are both $O(\lambda)$. The case of exact zero distances carries no charge. The online bound proves 2 implies 4, with the stated rate.

## 5. What is completely determined

Within the class $\lambda\to0$, two sequences on the same state and query sets become equivalent in the online sense if and only if their binary times agree to relative error tending to zero uniformly, with identical-law pairs matching. More precisely, use the maximum of

```math
\frac{|1/T_{P,ij}-1/T_{Q,ij}|}{1/T_{P,ij}+1/T_{Q,ij}}
```

and the convention of Section 1. Sufficiency follows from Section 3 and the online comparison. For necessity repeat a query at $n=T_{P,ij}$ and use the two Gaussian approximations. Under $P$ the binary limiting success is $2/3$. Under $Q$ the approximation has success $\Phi(z\sqrt{T_{P,ij}/T_{Q,ij}}(1+o(1)))$, including the limits at zero and infinity. The two successes must agree asymptotically, forcing relative agreement. A finite time versus an infinite time is separated by at least $1/6$ in success. This proves the claim by selecting a worst pair along any offending subsequence.

This covers fixed, but arbitrarily long, sequences of nonadaptive queries as well. For one experiment with $n$ repetitions the Gaussian surrogate reduces to a single unit-covariance observation with means $`\sqrt n\,v_i`$. Scores for returning one name, several names, or a specified attribute can all be computed on the same model. Errors are additive in bounded rewards. Converting a uniform success approximation into a relative error in a sample-size threshold still requires an appropriate crossing of the target level.

**Scope of the weak condition.** With uniformly bounded likelihood ratios in both directions, $\xi/h^2\to0$ is equivalent to the negligible contribution of fixed-size single-observation likelihood jumps on the pair's own scale. Indeed the numerator is comparable to $\mathbb E_i|p_j/p_i-1|^3$ and the denominator to its second moment. Split the third moment at a small fixed cutoff, and use boundedness for the converse. Here the requirement is imposed at every pair's time. [The earlier worst-pair bound](gaussian-100.md) needed this only at the longest time scale.

## 6. Why a test on the laws is needed

Here is a finite-alphabet obstruction with all likelihood ratios between $1/3$ and 3 on the common support of each instrument. There are three states. On a given trial, with probability $1/(20m)$ a mark appears. Otherwise the report is blank. Conditional on a mark, one device uses the four sign triples $`x\in\{-1,1\}^3`$ with product $+1$ and the other uses product $-1$. In state $i$ each allowed triple has probability $(1+x_i/2)/4$.

Announce any pair of states. The other sign is determined by the product constraint. Dropping it and restoring it with the opposite parity converts one experiment to the other exactly. Thus even all repeated binary experiments match. Their common testing times diverge, since the probability of seeing any mark at a fixed number of trials vanishes. The ratio $\xi/h^2$ stays constant and positive, because both integrals acquire the same thinning factor.

With one mark and uniform prior the two optimal three-name success probabilities are $1/2$ and $5/12$, by summing the largest of the three weighted likelihoods for each possible report. At $m$ trials the probability of exactly one mark is at least $(1/20)(19/20)$ and that of two or more is at most $1/800$. Zero marks have equal performance. Thus even allowing an arbitrary reversed advantage on the multiple-mark event, the success difference is at least

```math
\frac1{20}\frac{19}{20}\frac1{12}-\frac1{800}
=\frac{13}{4800}>0 .
```

The [finite check](../checks/adaptive_queries.py) verifies the mark probabilities and arithmetic. This discrete argument is independent of the more involved [spherical realization](proper-subsets.md). It shows that weak contrast cannot be omitted from a general recovery guarantee. It does not rule out other non-Gaussian classes with their own reconstruction rules.

## 7. What is classical and what to verify

Hellinger transforms and likelihood processes are classical tools for convergence of experiments. Compare [Jacod, Convergence of filtered statistical models and Hellinger processes](https://www.sciencedirect.com/science/article/pii/0304414989900537). Section 3 uses the ordinary independent-sum Berry–Esseen bound, stated for example in [Shevtsova](https://arxiv.org/pdf/1111.6554#page=1). The distance test is standard Euclidean distance geometry. The role of these ingredients here is to give a criterion at the pair's own **integer minimax time**, a relative-error reconstruction and a single comparison for adaptive queries. No priority claim is made.

For review, check the use of a tilted measure on common support, the fitting of arbitrarily small distances, and the [online simulation proof](causal-simulation.md). The [finite arithmetic script](../checks/inverse_table.py) does not verify a convergence theorem. For the separate question of which time tables are possible for the original sphere device see [realization on equidistant maps](inverse-sphere.md).
