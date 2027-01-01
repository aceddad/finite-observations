# Identical binary sample sizes can hide a strict excess over the Gaussian bound

[中文导读](beyond-zh.md) · [Original model](../NEXT.md) · [Gaussian benchmark](gaussian-100.md) · [Rare patches](rare-caps.md) · [Checks](../checks/beyond_gaussian.py)

**Status.** This is a written research argument with finite checks, not a Lean-verified theorem. The numerical size of the strict excess is not estimated. We welcome scrutiny of the likelihood replacement in Sections 4–5 and of the simultaneous calibration in Section 7.

## 1. Statement

Take the sphere with normalized area. Every map is a continuous probability density with values in $[1/2,3/2]$. Fix one continuous positive reference density $\rho$ satisfying the identifiability assumption of [Y46](../topics/Y46.md). In each round, for each of $t=1/4,1/2,3/4$, draw three independent points from $(1-t)f+t\rho$ and report their three pairwise inner products. The three groups and the rounds are independent. The reference and observation rule are the same for all lists.

The estimator knows the list of $M$ maps. It may randomize. It must be correct with probability at least $p=2/3$ at **each** possible truth. Write $T_{ij}$ for the smallest deterministic number of rounds needed when the truth is promised to be either $i$ or $j$. Write $N_M$ for the corresponding minimum without the promise.

Use standard Gaussian density $\phi$ and CDF $\Phi$. Define

```math
G_r(a)=\int_{\mathbb R}\phi(s-a)\Phi(s)^{r-1}\,ds,\qquad
G_r(a_r)=p,\qquad
z=\Phi^{-1}(p),\quad d_0=4z^2,\quad C_r=\frac{a_r^2}{2z^2}.
```

Thus $a_2=\sqrt{2}z$ and $C_2=1$. For fixed $M$, the weak-signal bound in [Section 7 of the Gaussian note](gaussian-100.md) is $C_M$.

**Claim.** Fix $M\ge3$ and the reference. There is a constant $\delta>0$ such that for every sufficiently large integer $m$ we can choose two lists $A_m,B_m$ with the following properties.

- In each list every pair of maps has integrated absolute distance exactly $1/2$.
- In **both** lists, for **every pair**, $T_{ij}=m$. In fact the optimal worst-case success at exactly $m$ rounds for each binary subproblem is $p$.
- Yet $N_M(A_m)/m\to C_M$ and $N_M(B_m)/m>C_M+\delta$.

The lists can change with $m$. We match one exact binary threshold for every pair. We do not match full binary experiments or their error curves at other sample sizes. The earlier [constant-factor comparison from the binary table](pair-profile.md) remains valid. The result shows why its constants cannot simply be replaced by a sharp Gaussian prescription.

### Construction in brief

Keep candidate 1 at a common baseline. Candidates 2 to $M$ share the same rare positive signal. Small smooth perturbations separate these candidates from each other. We subtract the Gaussian-equivalent variance of the shared signal, then compensate for its skewness. The skewness compensation required by a binary test is strictly smaller than the one required by full identification. Independent adjustments of all edges then give the exact integer thresholds.

Throughout, big-O constants may depend on the fixed reference, $M$ and a fixed smooth basis. Where two limits appear we first take $m$ large for a fixed small $\beta>0$, then use estimates as $\beta\downarrow0$. An error $O(\beta^j)+o_m(1)$ has its first constant independent of sufficiently small $\beta$. The rate of the second term may depend on $\beta$.

## 2. Ingredients supplied by the spherical experiment

Use the baseline $g=1+c\sum_{l=1}^M H_l$ of the [pair-to-list construction](pair-to-list.md), where $H_l$ are zonal Legendre functions about a fixed axis. Take $c>0$ so small that $|g-1|<1/(64M)$. Let $Q=P_g$ be its law for one round.

**Smooth directions.** For a mean-zero direction $u$ in the span of these $M$ functions, denote by $S_u$ the derivative at zero of $dP_{g+\theta u}/dQ$. The map $u\mapsto S_u$ is linear, with zero mean. The difference between the $1/4$ and $3/4$ pair moments recovers each coefficient of $u$ to first order, so $\mathbb E_Q S_u S_v$ defines a positive definite inner product. The resulting finite-dimensional unit sphere of directions and its scores are uniformly bounded in sup norm.

**Rare directions.** By [the cap construction, Sections 2–5](rare-caps.md), take a deterministic mean-zero continuous $h_m$, bounded in absolute value by 2, and set

```math
1+W_m=\frac{dP_{g+\beta h_m}}{dQ},\qquad
v_m=\mathbb E_Q W_m^2,\quad
\kappa_m=m\mathbb E_Q W_m^3,\quad
\gamma_m=m\log(1+v_m).
```

Here and below $\mathbb E_Q W_m=0$. There are positive constants $c_*,C_*$ for which, for all small enough $\beta$ and then large enough $m$,

```math
|W_m|\le C_*\beta<1/2,\qquad
m v_m\le C_*\beta^2,\qquad
c_*\beta^6\le\kappa_m\le C_*\beta^6,\qquad
m\mathbb E_Q W_m^4\le C_*\beta^8.
```

In selecting the signs, include all the smooth basis functions in the finite family in Section 2.1 of that construction. In particular, the averaged three-point terms containing both $h_m$ and a bounded combination of the smooth basis functions have $L^2$ norm $O(m^{-1/2})$. All such bounds concern the **actual visible record**.

## 3. Put independent controls on the edges

In the smooth score space restrict to $\mathbb E_Q[W_m S_u]=0$. At least $M-1$ dimensions remain. Choose orthonormal coordinates there once for each $m$. In these coordinates let $w_1=0$ and choose $w_2,\ldots,w_M$ with a prescribed array of squared distances $D_{ij}$ sufficiently close to $d_0$ on every edge. This can be done continuously in the distances. The Gram matrix of the nonzero vectors is

```math
V_{ij}=(D_{1i}+D_{1j}-D_{ij})/2,\qquad i,j>1,\quad D_{ii}=0 .
```

At the constant array it equals $(d_0/2)(I+\mathbf1\mathbf1^\top)$, strictly positive definite. Take its positive square root. All choices below stay in a compact positive definite neighborhood. Denote the corresponding directions and scores by $u_i,S_i$.

Take temporary maps $g$ and $g+\beta h_m+m^{-1/2}u_i$ for $i>1$. They lie within $1/(8M)$ of 1 for small $\beta$ and large $m$. We may use, up to $o_m(1)$ in total variation over $O(m)$ rounds, the surrogate one-round densities relative to $Q$

```math
1,\qquad (1+W_m)(1+S_i/\sqrt m),\quad i>1 .
```

Indeed, the latter densities integrate to 1 by the score restriction and are positive. In the true likelihood expand first in $m^{-1/2}u_i$. The constant term is $1+W_m$. In the linear coefficient the difference from $S_i$ has norm $O(m^{-1/2})$ in $L^2(Q)$, by the mixed-term property in Section 2 and the product rule for the three groups. Products involving the perturbation of another group's density have the same bound. All quadratic and higher terms together are $O(m^{-1})$ in sup norm. Adding $W_m S_i/\sqrt m$ costs $O(m^{-1})$ in $L^2(Q)$. The resulting one-round $L^2$ difference is $O(m^{-1})$. All densities have a common positive lower bound, so the square-root distance is of the same or smaller order. Multiplication of affinities gives total variation $O(m^{-1/2})$ at $O(m)$ rounds.

**Fix the source distances.** Apply the [two-dimensional cell construction](visible-energy.md) to every temporary map, including the first one, with $m^6$ subdivisions along each coordinate. The new maps have all pair distances exactly $1/2$, are continuous in the distance controls and cost only another $O(m^{-1/2})$ in total variation on this time scale. We use these actual maps when calibrating the binary thresholds. In the calculations the common base law remains $Q$, prior to the cell modification.

## 4. Separating the smooth part without assuming the whole experiment is Gaussian

Take $n$ rounds and write $\tau=n/m$, in a fixed compact subinterval of $(0,\infty)$. In this section expectations are under $Q^n$ unless specified otherwise. Let

```math
R_m=\sum_{\ell=1}^n\log(1+W_{m,\ell}),\qquad
Y_{m,i}=\sum_{\ell=1}^n\log(1+S_{i,\ell}/\sqrt m).
```

Subscripts $\ell$ indicate independent copies of the same row, with $W$ and the smooth scores taken on the **same** row. In computing Bayes success we may replace $Y_m$ by an independent Gaussian vector $Y$ with mean $`-\tau\,\mathrm{diag}(V)/2`$ and covariance $\tau V$, leaving $R_m$ unchanged, at cost $o_m(1)$.

To verify this, use any subsequence on which $\tau,V$ converge. The smooth log vector has the asserted Gaussian limit by Taylor expansion and the bounded triangular-array CLT. The scalar $R_m$ is tight since $\mathbb E R_m^2=O(\beta^2)$. For fixed $t$ and a fixed linear combination $S$ of the scores, the one-row characteristic factors have covariance (in the bilinear sense)

```math
\mathbb E[(1+W_m)^{it}e^{iS/\sqrt m}]
-\mathbb E[(1+W_m)^{it}]\,\mathbb E[e^{iS/\sqrt m}]
=O(m^{-3/2}).
```

The linear cross term vanishes by $\mathbb E W_m S=0$. The remaining terms are bounded by a constant times $\mathbb E W_m^2/\sqrt m+\mathbb E|W_m|/m$. Replacing the linear exponent by the corresponding combination of log increments has the same bound, by boundedness of the scores. Taking $n$-th powers shows independence in every joint limit. The product likelihoods have bounded second moments, since each has mean 1 and one-row second moment $1+O(1/m)$. The independent Gaussian replacement also has bounded second moments. Hence taking the expectation of a weighted maximum is legitimate by uniform integrability. The subsequence argument permits varying priors and distances in the stated compact sets.

For a binary comparison **within** the group $i>1$, $e^{R_m}$ now factors out of both likelihoods with expectation 1. Its optimal worst-case success is therefore $\Phi(\sqrt{\tau D_{ij}}/2)+o_m(1)$. In using Bayes calculations for binary tests we take the minimum over priors as justified by [the binary equalizer argument](gaussian-100.md). Uniformity also follows from the fact that optimal Bayes success is Lipschitz in the prior in the sum norm, with constant 1.

## 5. Keep the third-order term

Consider either a pair consisting of candidate 1 and a group member, or the entire list. Use $r$ for the number under consideration, and restrict $V$ to the selected group indices. For a probability vector $\pi$ on these labels let

```math
B(v)=\mathbb E_Y\max\left(\pi_1,e^v \max_{i>1}\pi_i e^{Y_i}\right),\qquad
F(x)=B(\log(1+x)),\quad x>-1 .
```

The preceding section reduces Bayes success to $\mathbb E B(R_m)+o_m(1)$. Replace $W_m$ one increment at a time by $Z_m=\exp(\sigma_m Z-\sigma_m^2/2)-1$, with $Z$ independent standard normal and $\sigma_m^2=\log(1+v_m)$. Thus $Z_m$ has mean zero and variance $v_m$, and its third and fourth moments are $O(v_m^2)$.

**Replacement formula.** Let $\mathcal G_\pi(\tau,D')$ be Gaussian Bayes success when the squared distances are $\tau D'$. Define $D'$ by adding $\gamma_m$ to the edges incident to 1, leaving all other edges unchanged. Then the Bayes success of the actual maps is

```math
\mathcal G_\pi(\tau,D')
+\frac{\tau\kappa_m}{6}F'''(0)
+O(\beta^7)+o_m(1).
```

To see the error bound, first note that $B$ is smooth in $v$. A fixed positive multiple of $\mathbf1\mathbf1^\top$ can be subtracted from the positive definite covariance $\tau V$ uniformly on our compact neighborhood. Thus an independent scalar normal can be split off in the common direction. Differentiating its density gives bounds $C_j(1+e^v)$ through order four, uniformly in the prior. Derivatives are continuous in the prior and smooth with bounded derivatives in the covariance on compact positive definite neighborhoods, by differentiating the Gaussian density.

For one replacement, fix the sum $R$ of all other log increments, some already replaced, independent of the one being changed. Expand $B(R+\log(1+x))$ through the cubic term at $x=0$. The remainder is at most $C(1+e^R)|x|^4$. This follows by differentiation on $|x|\le1/2$. Outside that interval use the bound $1+e^R(1+x)$ on the function and the bounds on the Taylor coefficients. Thus even lognormal tails near $x=-1$ cause no difficulty.

The first two moments match exactly. The third derivative at zero in this conditional expansion is $B'''(R)-3B''(R)+2B'(R)$. Its expectation differs from $F'''(0)$ by $O(\beta)$, because $\mathbb E R^2=O(\beta^2)$, $\mathbb E e^{2R}=O(1)$ and the difference is bounded by $C |R|(1+e^R)$. The moment bounds for $R$ follow by summing independent log increments and using $|\mathbb E\log(1+W_m)|=O(v_m)$, $\mathbb E\log^2(1+W_m)=O(v_m)$, and the matching exponential second moments. The cumulative remainder is $O(\beta^8)+o_m(1)$, and $n v_m^2=o_m(1)$. The third-derivative replacement costs $O(\beta^7)$. The fully replaced sum adds a common Gaussian log likelihood of variance $\tau\gamma_m$, giving exactly the claimed change in squared distances.

## 6. Why two labels and many labels require different compensation

Work first at equal prior, equal squared distances $d_0$, and $\tau=C_r$. Set

```math
A_r=\frac{G_r'(a_r)}{r a_r}>0,\qquad
q_r=\frac13\left(2+\frac{G_r''(a_r)}{a_rG_r'(a_r)}\right).
```

At these parameters

```math
F(0)=p,\qquad F''(0)=A_r,\qquad F'''(0)=-3A_r q_r.
```

To check the signs, first multiply the likelihood of candidate 1 alone by $1+y$ and call the resulting expected weighted maximum $U(y)$. In the Gaussian representation with means $a_r e_i$, differentiation gives

```math
U'(y)=\frac1r G_r\big(a_r+\log(1+y)/a_r\big).
```

Indeed the derivative is the probability, under candidate 1, that its shifted score beats the others, divided by $r$. Multiplying all the *other* likelihoods instead gives $F(x)=(1+x)U(-x/(1+x))$. Hence $F''(0)=U''(0)$ and $F'''(0)=-3U''(0)-U'''(0)$, as stated.

Adding the same small increment $s$ to all squared distances incident to 1 has derivative $\tau A_r/2$ in Gaussian success at zero. For $s>0$ this follows by multiplying the group likelihoods by an independent lognormal factor with log variance $\tau s$ and mean factor one. The derivative extends across zero by smoothness in the Gram matrix. Symmetry therefore assigns $\tau A_r/(2(r-1))$ to each incident edge.

**Strict inequality.** We have $q_2=1/2$ and $q_r>1/2$ for every $r\ge3$. In fact,

```math
G'_r(a)=(r-1)\int\phi(t-a)\phi(t)\Phi(t)^{r-2}\,dt.
```

Without the last factor the normalized product has mean $a/2$. For $r>2$ the strictly increasing weight raises that mean. The logarithmic derivative $G''_r/G'_r$ is this new mean minus $a$, and so is strictly larger than $-a/2$. Equality holds for $r=2$.

## 7. Calibrating every binary pair at once

Choose fixed $q_-<1/2<q_+<q_M$. Allow independent controls

```math
\begin{aligned}
D_{1j} &= d_0-\gamma_m+x_{1j}\kappa_m,
& q_-\le x_{1j}\le q_+,\\
D_{ij} &= d_0+x_{ij}\beta^7,
& -1\le x_{ij}\le1,\qquad 1<i<j.
\end{aligned}
```

The $D$ here are the **smooth** squared distances before the shared signal is added. The adjusted Gaussian distances $D'$ in Section 5 no longer contain the $-\gamma_m$ term. The array is admissible in Section 3 for sufficiently small $\beta$ and large $m$.

### 7.1 Opposite signs on each pair of faces

Evaluate the optimal worst-case binary success on the **actual** maps after exactly $m$ rounds.

- For two group members, Section 4 gives $\Phi(\sqrt{D_{ij}}/2)+o_m(1)$. On the two faces of this edge, the signs relative to $p$ are strictly opposite for fixed small $\beta$ and then sufficiently large $m$.
- For an edge incident to 1, Sections 5–6 give, at the uniform binary prior,

```math
p+\frac{\kappa_m A_2}{2}(x_{1j}-1/2)+O(\beta^7)+o_m(1).
```

The lower face is strictly below $p$, so the worst-case success is below $p$ there.

For the upper face we must handle **all** binary priors. Here is the detail. Uniformly in the prior, the expansion has the form $H(\pi)+\kappa_m B_\pi(x_{1j})+O(\beta^7)+o_m(1)$, where $H$ is the unperturbed Gaussian Bayes success, and $B_\pi$ is continuous in $\pi$. To obtain it, expand $\mathcal G_\pi$ at $d_0$ and evaluate the cubic coefficient at $d_0$ as well. The latter costs $O(\beta^2\kappa_m)$ because the smooth distances differ from $d_0$ by $O(\beta^2)$. The common Gaussian error function $H$ has unique minimum $p$ at equal prior. Symmetry and convexity give the minimum. Strictness follows since the likelihood ratio has a positive density on $(0,\infty)$ and decision thresholds for distinct interior priors differ.

At equal prior $B_\pi(q_+)=A_2(q_+-1/2)/2>0$. Thus the coefficient is uniformly positive on a neighborhood of equal prior. Outside this neighborhood the unperturbed success is separated above $p$ by compactness. Since $\kappa_m\ge c_*\beta^6$, the whole upper face is strictly above $p$ for all priors, for sufficiently small $\beta$ and then large $m$.

These estimates are uniform across the other controls. All comparisons are strict before the next step.

### 7.2 A common zero and a full-list obstruction

For each edge let $f_e$ be the optimal worst-case binary success at $m$ minus $p$. These are continuous functions on the control box. The construction at fixed $m$ uses fixed sign choices, a fixed orthonormal basis and a fixed grid. The positive Gram square root varies continuously, as do the dwell times and hence the experiments in total variation.

There is a common zero. Indeed project $x-f(x)$ coordinatewise onto the box and take a Brouwer fixed point. The strict face signs keep a fixed point off every face, whereupon $f(x)=0$. For each pair, the one-round likelihood ratio has full interval support by continuity and connectedness as in [Section 5 of the Gaussian note](gaussian-100.md). The binary optimum strictly improves with each additional round. Thus every minimum is exactly $m$.

For the full list take the uniform prior. At $n=\lfloor(C_M+\beta^7)m\rfloor$, Sections 5–6 and the incident-edge derivatives give

```math
p+\frac{C_M\kappa_m A_M}{2}
   \left(\frac{1}{M-1}\sum_{j=2}^M x_{1j}-q_M\right)
   +O(\beta^7)+o_m(1).
```

All within-group changes, and the time change from $C_M$, cost $O(\beta^7)+o_m(1)$. The error from the cubic coefficient's smooth-covariance dependence is $O(\beta^2\kappa_m)$. The term in parentheses is bounded above by $q_+-q_M<0$ throughout the box. Uniform-prior success is therefore strictly below $p$ for all small enough fixed $\beta$ and all large enough $m$. A rule with success at least $p$ at each truth is impossible. This proves the assertion for list $B_m$ with $\delta=\beta^7$. The floor does not weaken the strict real inequality.

### 7.3 The matched Gaussian benchmark list

Omit the rare perturbation. Allow each smooth squared distance to range independently in a small fixed interval around $d_0$, keeping the Gram matrix positive definite. Perform the same map-distance modification. The smooth Gaussian limit gives opposite strict signs on each pair of faces, so the same fixed-point argument makes all $T_{ij}=m$. Every convergent subsequence of calibrated distance arrays must limit to $d_0$ on all edges, since at time 1 the limiting pair success is $\Phi(\sqrt{D_{ij}}/2)$. The full experiment tends at every fixed positive time to the corresponding regular simplex. The Gaussian success crosses $p$ strictly at $C_M$. This proves the assertion for $A_m$.

## 8. Interpretation and checks

The sign difference comes from the third derivative after compensating the **shared** signal. Multiplying just the first likelihood instead would change that derivative. Calibrating only average binary success would also leave a gap in the argument. The construction above takes care of both issues.

The ratio $C_M$ remains sharp under the weak-signal condition. This construction shows it is not an upper bound without that condition, even when all entries of the binary sample-size table agree at one chosen success threshold. It does not give the unrestricted optimum. In particular, $\delta$ may depend very strongly on $M$ and $\rho$. Nothing here changes the order $\Theta(\log M)$ or establishes a larger asymptotic coefficient as $M$ grows.

The [finite check](../checks/beyond_gaussian.py) checks the conversion of the third derivative, the centered proxy moments, and a strict sign margin for three labels. It does not evaluate the finite spherical experiment or give a usable sample size for the counterexample.

**Related tools.** The one-at-a-time replacement method is classical. See Chatterjee, [A generalization of the Lindeberg principle](https://arxiv.org/abs/math/0508519). The static Gaussian comparison used in defining the benchmark has prior literature, including [Corradini and Strokorb, Theorem 4.7](https://arxiv.org/pdf/2209.02039#page=16). The auxiliary comparison is not used to assert an ordering of the non-Gaussian experiments. The proof here is an AI-assisted research note. We do not claim priority.
