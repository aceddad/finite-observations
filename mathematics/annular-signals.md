# Thin angular windows as statistical signals on the sphere

[Use in the proper-subset problem](proper-subsets.md) · [中文导读](proper-zh.md) · [Three-point experiment](../NEXT.md)

**Purpose.** This note constructs actual continuous densities whose visible three-point experiments contain a prescribed finite collection of weak, rare angular marks. The output approximation is in total variation over a growing number of rounds, in both directions after random processing. We give the details because an arbitrary statistical table cannot be assumed to come from this observation device.

## 1. Setup

Normalize the area of $S^2$ to one. Fix a continuous positive reference $\rho$ and a continuous probability density $g$ sufficiently close to 1. A triple is sampled independently from the mixture with density $(1-t)f+t\rho$, with $t=1/4,1/2,3/4$ in three separate groups. Only the dot products within each triple and the group labels are retained.

Let $A$ average all arguments of a function by the same uniform element of $O(3)$. Let $\lambda$ be the law of the Gram record of three independent uniform points. A function on triples after applying $A$ is a function of the record. A product density on triples, after applying $A$, is the record density relative to $\lambda$.

Fix a finite binary array of **windows** by candidate, with the same column sum for all candidates. Give each row $j$ its own unit interval $I_j=[s_j,s_j+1]$ in $(1,S)$, all disjoint for some fixed $S$. The variable in these intervals will be the rescaled squared chord length

```math
s=m\lVert x-y\rVert^2=2m(1-x\cdot y).
```

For each integer scale $m$, define a smooth background experiment with maps $g+m^{-1/2}u_i$. The directions $u_i$ have zero mean and vary over a bounded subset of a fixed finite-dimensional space of continuous functions. Their values can depend on $m$. Fix a small amplitude $\beta>0$.

We will construct mean-zero, continuous, deterministic fields $h_{i,m}$ with $|h_{i,m}|\le2$. Use maps

```math
f_{i,m}=g+m^{-1/2}u_i+\beta h_{i,m}.
```

The choices of $g,\beta$ keep these maps strictly inside the allowed brightness range for all large $m$. The fields can be chosen before the smooth controls $u_i$ are set.

**Result.** For any fixed $C$ and all $0\le n\le Cm$, the $n$-round experiment is asymptotically equivalent to the product of the smooth background experiment and the independent Poisson marks in Section 5. The approximation errors tend to zero uniformly over this range, the finite candidate list and the stated controls. Equivalence means random processing in both directions, with no knowledge of the true label, with maximum total variation error tending to zero. It suffices here that the controls and reference are known.

## 2. A radial covariance with disjoint slots

Choose a smooth nonzero nonnegative radial function supported in a ball of radius $1/4$ in $\mathbb R^3$. Write $\lambda_0$ for its convolution with its reflection. Let

```math
C_0(x)=\sum_{j\ge0}2^{-4j}\lambda_0(2^j x).
```

This is radial, supported in a ball of radius $1/2$, twice continuously differentiable and positive definite. Its Fourier transform is bounded below by $c(1+\lVert\xi\rVert)^{-7}$ with $c>0$. Indeed its summands in frequency space are nonnegative. Choose the first scale at which $2^{-j}\xi$ lies in a fixed small ball where $\widehat{\lambda_0}$ is bounded below. The scaling factor at that index is $2^{-7j}$.

Let $\psi$ be a nonnegative smooth bump supported inside $(0,1)$, positive on an interval. Write $b_{ji}$ for the entries of the binary array. Set

```math
C_i(x)=C_0(x)+\alpha\sum_j b_{ji}\psi(\lVert x\rVert^2-s_j).
```

For a sufficiently small fixed $\alpha>0$, every $C_i$ is positive definite. Each bump is smooth and compactly supported on $\mathbb R^3$, so its Fourier transform decays faster than any polynomial. The common lower bound on $\widehat{C_0}$ permits all these finite perturbations while keeping the spectra nonnegative. By Fourier inversion the corresponding quadratic forms are positive semidefinite. The same $\alpha$ may be used for any fixed finite collection of arrays with the same windows.

Take a centered Gaussian field on the sphere with covariance $C_i(\sqrt m(x-y))$ and apply sine pointwise to obtain $X$. We suppress $i,m$ here. A continuous version exists: the twice differentiable even covariance makes the variance of an increment $O_m(\lVert x-y\rVert^2)$. Gaussian fourth moments and the continuity criterion in two-dimensional charts suffice. The field $X$ is bounded by 1 and has a sign-symmetric law. Values in two collections at mutual distances greater than $\sqrt{S/m}$ are independent. Its covariance, by the characteristic function of a normal pair, is

```math
\mathbb E X(x)X(y)=K_i(s)
=e^{-C_0(0)}\sinh C_i(\sqrt m(x-y)).
```

There is a common nonnegative core supported on $s\le1/4$. On $I_j$ the covariance is $b_{ji}k(s-s_j)$ with $k(u)=e^{-C_0(0)}\sinh(\alpha\psi(u))$. Elsewhere it is zero. In particular all columns have the same integrated covariance in the $s$ variable.

## 3. Retaining the pair spikes and removing the other terms

Write $r=m^{-1/2}$. Constants can depend on $S$ and the chosen functions. Norms in this section use normalized uniform product measure. We prove for a fixed finite family of continuous bounded functions $v,w$ that there are realizations and a low-frequency subtraction giving $h=h_{i,m}$ with

```math
\begin{aligned}
\lVert A(h\otimes v\otimes w)\rVert_2&=o(r),\\
\lVert A(h\otimes h\otimes v)-K_i(s)\textstyle\int v\rVert_2&=o(r),\\
\lVert A(h^{\otimes3})\rVert_2&=o(r).
\end{aligned}
```

In the middle line $s$ uses the first two variables. Permutations are allowed. Include the constant function, the baseline mixtures and a basis for the smooth directions. Multilinearity then permits bounded combinations.

### 3.1 Two moment estimates from short-range dependence

The expectation of $A(X\otimes X\otimes v)$ is exactly $K_i(s)\int v$. Its expected squared deviation from this mean is $O(r^3)$. Also $\mathbb E\lVert A(X^{\otimes3})\rVert_2^2=O(r^3)$. We justify the powers below.

In estimating the norm of a centered tensor average we can replace $O(3)$ by $SO(3)$ for an upper bound since the first invariant space is contained in the second. For an orthogonal averaging projection, its squared norm on an input equals the inner product of the input with its common rotation average. Thus we integrate a four-point covariance or a six-point expectation over one Haar rotation $R$ and independent uniform points $x,y$ or $x,y,z$.

For a fixed large constant $D$ let $p_R=\Pr_x(\lVert x-Rx\rVert\le Dr)$. If the rotation angle is $\theta\in[0,\pi]$, then

```math
p_R\le\min(1,C r^2/\sin^2(\theta/2)),\qquad
\mathbb E_R p_R^2=O(r^3),\qquad
\mathbb E_R p_{R^2}=O(r).
```

Indeed, the perpendicular distance to the rotation axis is multiplied by $2\sin(\theta/2)$ to get the chord length. The projection of a uniform point onto the axis is uniform on $[-1,1]$. The Haar angle density is $2\sin^2(\theta/2)/\pi$, as follows from the double cover by uniform unit quaternions. Split the integral at angle $r$ for the first estimate. For the squared rotation also account for angles within $r$ of $\pi$, using $|\sin\theta|$ in the denominator.

Connect two evaluation locations if their distance is at most $`\sqrt S\,r`$. Separate connected components of this finite graph carry independent random vectors, each invariant in law under a simultaneous sign flip. Nonzero product expectations require every component to have even size. Thus the locations admit a pairing with the members of every pair within $Dr$ of each other, taking $D$ at least $5\sqrt S$.

- **Four points.** For the covariance of $X(x)X(y)$ and $X(Rx)X(Ry)$ there must also be a connection across the two groups, since otherwise the covariance vanishes. If an odd component occurs, the full expectation vanishes and the subtracted product can only be nonzero when both within-group pairs are close, which forces even components. A nonzero covariance therefore permits a close matching across groups. The identity matching costs $\mathbb E p_R^2$. A swap requires $y$ near $Rx$ and $x$ near $R^2x$ (with twice the distance constant), costing $O(r^2)\mathbb E p_{R^2}$. The extra bounded factors involving $v$ do not affect the order.
- **Six points.** If a pair is internal to the unrotated triple there is also a pair internal to the rotated triple. If they correspond to the same two indices, their closeness and the remaining self-match cost $O(r^4)$ after integration. Otherwise two different pairs among $x,y,z$ must be close, again costing $O(r^4)$. For a cross matching the permutation is the identity, a transposition or a three-cycle. The corresponding upper bounds are $\mathbb E p_R^3\le\mathbb E p_R^2$, $O(r^2)\mathbb E p_R=O(r^4)$ and $O(r^4)$ respectively. In the last case keep two successive pairing constraints and integrate two independent uniform points in sequence.

All finite products are bounded. This proves the stated squared-norm estimates.

### 3.2 Removing low modes

The covariance operator of $X$ on $L^2(\sigma)$ has norm $O(r^2)$ by the row and column integrals of its absolute kernel. For fixed $v,w$ the linear map $T:u\mapsto A(u\otimes v\otimes w)$ is Hilbert–Schmidt. One direct argument writes it as a kernel: for an input triple $x,y,z$, condition the Haar average on $Rx=a$. The kernel in $a$ is a conditional average of $v(Ry)w(Rz)$, bounded by $\lVert v\rVert_\infty\lVert w\rVert_\infty$. Equivalently, use orthogonal projection onto the harmonic invariant lines as in the [energy note](reference-noise.md). Thus, for $P_L$ the projection through degree $L$, including the constant,

```math
\mathbb E\lVert T(I-P_L)X\rVert_2^2
\le C r^2\lVert T(I-P_L)\rVert_{\mathrm{HS}}^2 .
```

The multiplier of $r^2$ tends to zero as $L\to\infty$. For each **fixed** $L$, all coefficients of $P_L X$ are $O_{\Pr}(r)$, also in sup norm since the range is fixed. Here $O_{\Pr}$ means bounded in probability after division by the stated scale. Replacing $X$ by $X-P_L X$ in the second and third displays of Section 3 changes them by $O_{\Pr,L}(r^2)$. For a term with one low factor, expand it in the fixed finite basis. Its coefficients are $O_{\Pr}(r)$ and the remaining averaged terms are $O_{\Pr,L}(r)$ by the linear estimate or by Section 3.1, using $\lVert K_i(s)\rVert_2=O(r)$. Terms with two low factors are directly $O_{\Pr,L}(r^2)$.

Choose $L=L(m)$ increasing sufficiently slowly. More explicitly, for each accuracy $1/b$ first choose $L_b$ making the linear mean-square estimate small enough for all required functions by Markov's inequality. Then take a common cutoff in $m$ above which all the other errors exceed $r/b$ with total probability below $1/4$, and $\lVert P_{L_b}X\rVert_\infty\le1$ except with probability below $1/4$. Make the linear failure probability below $1/4$ as well. Take increasing cutoffs, and select one successful realization at each intermediate scale. The resulting $h$ has zero mean and sup norm at most 2. This proves the three assertions simultaneously. The Gaussian fields are only an existence device. They are fixed before drawing any observations.

## 4. The one-group approximation

Write $b_t$ for the density of a Gram record from $g$ at proportion $t$, relative to $\lambda$. Let $b_{t,i,m}$ be the corresponding smooth density from $g+m^{-1/2}u_i$. The difference is uniformly $O(m^{-1/2})$. The actual record density under candidate $i$ is, up to $o(m^{-1/2})$ in $L^2(\lambda)$,

```math
b_{t,i,m}+\beta^2(1-t)^2\sum_{a<b} K_i\big(m\lVert x_a-x_b\rVert^2\big).
```

This follows by expanding the three-point product and applying Section 3. Each summand here is a function of the visible dot products. Although the displayed approximation is not exactly normalized, the next experiment will be normalized.

A near pair has $s\le S$. For a fixed pair of positions choose the earlier member as first point and let $v$ be its dot product with the remaining third point. Under uniform sampling, $s$ has density $1/(4m)$ on $[0,4m]$, $v$ is independently uniform on $[-1,1]$, and the relative azimuth is independently uniform on the circle. The latter variable fills in the third dot product by the usual cosine formula. Two or more near pairs have probability $O(m^{-2})$, by conditioning on the shared point.

Let $b_t^*(v)$ denote $b_t$ evaluated with the near pair coincident and both its dot products with the other point equal to $v$. The function $b_t$ is continuous on the compact Gram space by common rotation averaging. It has the same limit for each choice of pair by symmetry. Uniformly as $m\to\infty$, whenever the designated pair is near, $b_{t,i,m}=b_t^*(v)+o(1)$.

For each $t$ define the finite mark intensity, with counting measure on the three possible position pairs $a<b$,

```math
d\nu_{i,t}(a,b,s,v)=
\left[b_t^*(v)+\beta^2(1-t)^2 K_i(s)\right]
\frac{ds}{4}\frac{dv}{2},\qquad
0\le s\le S,\quad -1\le v\le1 .
```

Its mass $\Lambda_t$ is independent of $i$ by the equal column sums. Here and below $m$ is large enough that $\Lambda_t/m<1$. Simulate a normalized experiment as follows.

- With probability $1-\Lambda_t/m$ return a smooth record conditioned on **no** near pair.
- Otherwise sample a mark from $\nu_{i,t}/\Lambda_t$ and generate the record with an independent uniform relative azimuth.

The no-mark contribution has density equal to $b_{t,i,m}$ on its allowed region up to a factor $1+O(1/m)$. On the region with exactly one near pair, the mark contribution has precisely the intensity's bracketed density relative to $\lambda$, now with $s=m\lVert x_a-x_b\rVert^2$. The difference from the approximation above is $o(1)$ on a region of mass $O(1/m)$. On the multiple-near-pair region all densities are bounded, with mass $O(m^{-2})$. Thus the one-group $L^2$ error is $o(m^{-1/2})$. The true density is bounded below by a positive constant. Squared Hellinger error is consequently $o(1/m)$, enough for total variation error $o(1)$ on every $n\le Cm$ by multiplication of affinities.

Conversely, a record lets us recover the flag and mark whenever there is at most one near pair. The ambiguity on multiple near pairs has total probability $O(n/m^2)$ over all samples. In the simulated record the unreported azimuth can be redrawn on demand. Thus the experiment with explicit flags, marks and conditional nonrare records works in both directions.

## 5. Separating out the smooth experiment

The flagged experiment is asymptotically equivalent, uniformly for $n\le Cm$, to the following **independent** product:

1. all $n$ rounds of the smooth background experiment;
2. for each $t$, a Poisson count with mean $n\Lambda_t/m$, followed by that many independent marks with law $\nu_{i,t}/\Lambda_t$.

Here are the randomizations proving this assertion.

- At a marked position insert a missing conditional smooth record from the known baseline $b_t$ conditioned on no near pair. Conditional smooth laws for different labels differ by $O(m^{-1/2})$ in total variation. There are only $O(1)$ marked positions in expectation. The reverse kernel simply drops these positions.
- A whole independent sample of smooth records conditioned individually to be nonrare can be changed to unconditioned smooth records, and conversely, with vanishing total error. To condition, retain nonrare records and replace rare ones by baseline nonrare draws. To uncondition, independently replace nonrare draws by baseline rare draws at the **baseline** rare probability. Each smooth density is within $O(m^{-1/2})$ of the baseline uniformly, and the baseline is bounded below. Rare probabilities are $O(1/m)$ and their differences are $O(m^{-3/2})$. The two errors are therefore $O(m^{-3/2})$ per position in total variation.
- For each group, the independent flags have common probability $\Lambda_t/m$. Discard their positions, which can be restored uniformly given the number marked. The count differs from its Poisson replacement by $O(n/m^2)$ in total variation. For example, compare each Bernoulli variable of parameter $p$ to a Poisson variable of mean $p$ at cost $O(p^2)$ and sum. If a replacement count exceeds $n$, the inverse kernel may return any fixed valid outcome. The conditional mark rule need not be simulated from a label since the kernel retains the observed marks.

The three errors tend to zero. This completes the claimed approximation. The independent decomposition is a conclusion about the sequence of **visible** experiments. A decoder never gets the raw point coordinates or the identity of the true template.

## 6. Assumptions and sources

Restriction of radial positive definite functions to a sphere using chord length has a long history. For context see Gneiting, [Strictly and non-strictly positive definite functions on spheres](https://arxiv.org/pdf/1111.7077#page=6). A source for the Bernoulli-to-Poisson approximation is Le Cam, [An approximation theorem for the Poisson binomial distribution](https://msp.org/pjm/1960/10-4/pjm-v10-n4-p11-p.pdf#page=1). The disjoint slots here use squared chord length, which has exactly constant density for two uniform points on the two-sphere. The mark formula must be changed for other dimensions.

This is a written research argument. In particular the pointwise covariance construction, the integrated squared-error estimates and the equivalence of experiments have not been formalized. The finite tests in the companion note apply to the limiting mark calculation.
