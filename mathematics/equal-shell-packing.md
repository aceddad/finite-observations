# Removing the sample-size threshold for references outside the target band

[Original energy bound](reference-noise.md) · [Upper construction](bounded-design.md) · [中文说明](noise-zh.md) · [A finite angular check](../checks/shell_packing.py)

**What changes.** The earlier sign-cube argument paid for all second-order changes of the observations. We can arrange for many of them to agree exactly. The resulting lower bound matches the rate of the estimator for all sample sizes when the reference avoids the target band. It also improves the sufficient sample size for unrestricted reference design.

## 1. Statement

In the [same experiment](reference-noise.md), take $D,n\ge1$ and $0<a\le1/2$. The input density is in $[1/2,3/2]$, the reference is $1+r$ with $\lVert r\rVert_\infty\le a$, and we measure the expected total squared error in layers 1 through $D$. For a specified reference let $R_n(r)$ be the minimax risk over estimators. Write

```math
A_1=\frac{D^5}{n a^4},\quad
A_2=\sqrt{\frac{D^5}{n a^2}},\quad
A_3=\frac{D^3}{n a^4}.
```

The following constants are absolute. The reference may be designed separately at each sample size.

1. For every reference, $R_n(r)\ge c\min(1,\max(A_3,\min(A_1,A_2)))$.
2. If $r$ has no positive **even** component of degree at most $D$, then $R_n(r)\ge c\min(1,A_1)$.
3. Consequently the best risk for references supported above the target band is $\Theta(\min(1,A_1))$ **for all $n$**. This remains true if we require finite bandwidth and a uniform parametric rate at fixed $D$ for all sample sizes, by the [overlap obstruction](reference-layers.md) and the [bounded construction](bounded-design.md).
4. Without support restrictions, the optimized risk is $\Theta(A_1)$ whenever $n\ge D^5/a^6$. It is of constant order whenever $n\le\max(D^3/a^4,D^5/a^2)$. The intermediate regime with small $a$ is not fully characterized by this result.

In item 3, the optimized risk takes the infimum over designs within the stated class. A particular reference in that class can be singular.

## 2. A packing with exactly equal energies at every frequency

We prove the following for all sufficiently large $D$. For any fixed $r$ there are $\exp(c_0D^2)$ or more real spherical polynomials $h$ with the properties below. The letter $A$ denotes averaging over common orthogonal transformations of three sphere points.

- Each $h$ is odd, of degrees between $D/4$ and $D/2$, and $\lVert h\rVert_\infty\le40$. Distinct choices have $L^2$ distance at least $1/2$.
- At each degree $l$, $\lVert h_l\rVert_2$ is the same for every choice and $h_l\perp r_l$.
- Uniformly over choices and pairs,

```math
\begin{aligned}
\lVert A(h\otimes r\otimes r)\rVert_2^2&\le C a^4/D^3,\\
\lVert A(h\otimes h\otimes r)-A(h'\otimes h'\otimes r)\rVert_2^2
&\le C a^2/D^3.
\end{aligned}
```

If $r$ has no positive even layers through $D$, the last term vanishes. Indeed the first two degrees are odd and sum to at most $D$.

### 2.1 A box of controlled functions

For each odd $l$ in the band, choose a $q_l=2l$ dimensional real subspace of $\mathcal H_l\cap r_l^\perp$. Let $p=\sum q_l$. For sufficiently large $D$, $D^2/32\le p\le D^2$. On this orthogonal direct sum, take a standard Gaussian coefficient vector $X$. Use the same letter for the associated polynomial. Its pointwise variance is bounded by $\sum(2l+1)\le2p$.

Choose an orthonormal basis in each subspace diagonalizing the restriction of $Q_l$ from [the energy inequality](reference-noise.md). Impose the following simultaneous bounds with $T=10$.

- All $p$ coordinates have magnitude at most $T$.
- $|X(x)|\le 2T\sqrt p$ at every point of a fixed spherical net of chordal mesh $1/(24D)$.

We can take at most $16(24D)^2$ net points by disjoint spherical caps. The second bound implies $\lVert X\rVert_\infty\le4T\sqrt p$. To see this, restrict to a great circle. A trigonometric polynomial of degree at most $D$ and sup norm $B$ has angular derivative at most $(1+2e)DB<7DB$. Multiply by $z^D$ to get an ordinary polynomial of degree $2D$ and use Cauchy's estimate on a circle of radius $1/(2D)$ around a unit point. The ordinary polynomial has modulus at most $B\max(1,|z|^{2D})$ by the maximum principle applied inside and to the reversed polynomial outside. Undoing the multiplication gives the extra $DB$. The nearest net point to a maximizer has angular distance at most $\pi/(48D)$.

Let $\mathcal C$ be this closed symmetric convex box of linear inequalities. Its standard Gaussian probability is at least

```math
(1-2e^{-50})^{300000p}\ge \exp(-10^{-6}p).
```

Indeed there are at most $300000p$ slabs, and the Gaussian rectangle inequality of Šidák applies to the joint centered vector of all those linear measurements. It allows correlations and follows for singular vectors by approximation. Simple union bounds at fixed $T$ would not suffice here.

On $\mathcal C$ the first of the desired observation bounds already holds after putting $h=X/\sqrt p$. In fact the coordinate bound and the choice of basis give

```math
\lVert A(X\otimes r\otimes r)\rVert_2^2
\le T^2\sum_{l\text{ in band}}\mathrm{tr}(Q_l)
\le 2T^2a^4/D .
```

### 2.2 Control the quadratic terms before fixing the radii

Under the Gaussian distribution conditioned on $\mathcal C$, the mean is zero and the Poincaré constant is at most 1. This is the Gaussian case of the Brascamp–Lieb inequality. One can approximate the slab constraints by adding positive multiples of fourth powers of both positive-part violations to the Gaussian potential. Its Hessian stays at least the identity. Dominated convergence gives the bound for the linear and quadratic functions used here. In particular the conditional covariance is at most the identity. The coordinates need not be independent after conditioning.

Put $Z(X)=A(X\otimes X\otimes r)$. For ordered band degrees $j,k$ and positive reference degree $l$, the invariant component is a scalar quadratic form in $X$ times a unit tensor. Before restricting to the chosen subspaces the squared Frobenius norm of its matrix is $\lVert r_l\rVert^2/d_l$, by the isometry in [Section 2](reference-noise.md). Restriction cannot increase this norm. For any such matrix $B$, Poincaré and the covariance bound give

```math
\mathrm{Var}_{\mathcal C}(X^\top B X)
\le \mathbb E_{\mathcal C}\lVert (B+B^\top)X\rVert^2
\le4\lVert B\rVert_F^2 .
```

For each $l$, there are at most $D(2l+1)$ ordered choices since $|j-k|\le l$. Orthogonality gives

```math
\mathbb E_{\mathcal C}\lVert Z(X)-\mathbb E_{\mathcal C} Z(X)\rVert^2
\le4Da^2 .
```

The conditional mean need not vanish. We keep only points within $`4\sqrt D\,a`$ of that **common mean**, losing at most a quarter of the conditional probability by Markov's inequality. After dividing by $p$, their pairwise differences satisfy the required bound.

### 2.3 Freeze all radii while retaining many directions

Also require $\lVert X\rVert^2\ge p/4$. Before conditioning, the probability of violating this bound is at most $\exp(p/8)2^{-p/2}<e^{-p/5}$ by the Laplace transform of a chi-square variable. Thus the remaining event has unconditional probability at least $\tfrac12 e^{-10^{-6}p}$ for large $D$.

Disintegrate the **original** standard Gaussian by its vector of shell radii $s_l=\lVert X_l\rVert$. At some fixed collection of radii the remaining event has conditional probability at least $\tfrac13 e^{-10^{-6}p}$. In that fiber,

```math
S=\sum s_l^2\ge p/4,\qquad s_l^2\le T^2 q_l.
```

Before imposing the remaining event, the fiber measure is the product of uniform sphere measures at the prescribed radii. We use this product measure for small-ball estimates. We do **not** treat directions after the slab constraints as independent.

For any fixed center $y$ with the same radii, $\langle X,y\rangle$ has moment generating function bounded by $\exp(t^2 T^2 S/2)$. Indeed on the unit sphere in dimension $q$, the even moments of one coordinate are $(2k-1)!!/[q(q+2)\cdots(q+2k-2)]$, bounded by the Gaussian moments of variance $1/q$. This formula follows by writing a standard Gaussian as its independent radius and direction. Multiply the resulting moment generating function bounds and use $\sum s_l^4/q_l\le T^2 S$.

If $\lVert X-y\rVert\le\sqrt p/2$, then $\langle X,y\rangle\ge S-p/8\ge S/2$. Hence every such ball has product probability at most $\exp(-p/(32T^2))$. A maximal separated subset of the remaining event must have at least

```math
\tfrac13\exp\big((1/(32T^2)-10^{-6})p\big)
```

points. This proves the packing assertion after division by $\sqrt p$.

## 3. The statistical lower bounds

Use candidate densities $1+\theta h$ for the packing above, with $0<\theta\le1/80$. The target separation is at least $\theta/2$. In each mixture expand the cubic record law around $1+tr$. The following cancellations occur before comparing any two candidates.

1. The component with one $h$ and two constants vanishes. The terms with one constant, one $h$ and one $r$ vanish by shell orthogonality.
2. The terms with a constant and two copies of $h$ agree across the list, by equality of all shell norms. Indeed each invariant pair tensor contracts to the inner product of matching-degree components.
3. The cubic term in $h$ vanishes under simultaneous inversion because $h$ is odd.

Only the two tensors controlled in Section 2 and their permutations remain. Each three-point record density is bounded below by $1/8$ relative to uniform Gram data. The inequality $D_{\rm KL}(P\Vert Q)\le\chi^2(P\Vert Q)$ and independence of the three groups give the one-round pairwise bound

```math
D_{\rm KL}(P_i\Vert P_j)
\le C D^{-3}\left(\theta^2 a^4+\theta^4a^2\right).
```

The fourth-power term is absent when the specified even reference layers are absent.

Take $\theta^2=c_1\min(1,A_1,A_2)$ for a sufficiently small absolute $c_1$. For every pair the $n$-round relative entropy is at most one quarter of the log packing size. Fix a center hypothesis. Some candidate is output with probability at most the reciprocal packing size under the center. Under that candidate, success probability $p_*$ would imply an entropy cost of at least $p_*$ times the log size minus $\log2$ by binary data processing. Hence the worst error probability is at least a fixed constant. Decoding to the nearest packed target yields the desired lower bound in squared error. If the fourth-power term is absent, the same proof takes $\theta^2=c_1\min(1,A_1)$.

For the additional two-point bound, pick a single packed $h$ and compare $1\pm\theta h$. The even terms now cancel exactly, regardless of the reference. The same one-round estimate with only $\theta^2a^4$ remains. Take $\theta^2=c_2\min(1,A_3)$ with a sufficiently small absolute constant and use the two-point testing bound.

All arguments so far assumed large $D$. For the remaining bounded set of degrees, take a unit first harmonic perpendicular to $r_1$ and compare its two signs. The cubic term vanishes, and the surviving linear term has norm at most a constant times $a^2$. This yields $c\min(1,1/(na^4))$ and absorbs the finitely many smaller $D$ by changing the absolute constant.

## 4. Sources and scope

The two probabilistic inputs are the [Šidák rectangle inequality](https://doi.org/10.1080/01621459.1967.10482935) and the Poincaré inequality for log-concave perturbations of the standard Gaussian. For the latter see Barthe and Klartag, [Section on Gaussian perturbations](https://arxiv.org/pdf/1907.01823#page=17). See also the [Gaussian correlation theorem](https://arxiv.org/abs/1512.08776) and [Scarlett and Cevher on information-theoretic lower bounds](https://arxiv.org/pdf/1901.00555#page=13).

This is a written proof. The finite check verifies the numerical margins, shell counts and a low-degree example of the cancellations. It does not verify the probabilistic existence argument or claim that the hidden absolute constants are small.
