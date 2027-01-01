# A bounded reference with uniform information in every target direction

[Main statistical bound and notation](reference-noise.md) · [中文导读](noise-zh.md) · [Scope and corrections](../EVIDENCE.md)

This note gives the existence step of the upper bound. It is separate from the explicit nine-layer construction. Constants are absolute and not intended for computation.

**Claim.** Given $D\ge1$ and $0<a\le1/2$, there is a spherical polynomial $r$ of degree $O(D)$ with no component of degrees 0 through $D$ and with $\lVert r\rVert_\infty\le a$, for which

```math
Q_l\succeq c\,a^4 D^{-3} I_{d_l}\qquad(1\le l\le D)
```

for a universal $c>0$. The comparison means that every eigenvalue is at least the indicated number. The actual reference is $1+r$.

## 1. A filter with an absolute bound

Use the scalar function $v$ equal to 1 on $[0,1]$, zero on $[2,\infty)$, and $1-3s^2+2s^3$ for $s=x-1\in[0,1]$. For a positive integer $N$ define the multiplier $V_N$ by $v_j=v(j/N)$ in degree $j$. Its integral kernel is

```math
Z_N(t)=\sum_{j=0}^{2N}(2j+1)v_j P_j(t).
```

Here $t$ is the inner product of two sphere points. On $[-1,1]$ with normalized length, $\lVert Z_N\rVert_2\le 2N+1\le3N$. By the three-term recurrence, the $P_j$ coefficient of $(1-t)Z_N$ is

```math
j(2v_j-v_{j-1}-v_{j+1})+v_j-v_{j+1},
```

with the first term zero at $j=0$. These coefficients vanish outside $N\le j\le2N$. The first derivative of $v$ is bounded by $3/2$ and is 6-Lipschitz, so each coefficient is at most $14/N$ in absolute value. Orthogonality gives $\lVert(1-t)Z_N\rVert_2\le14/N$. On $1-t\le N^{-2}$ use Cauchy–Schwarz with the first norm bound. On the complement use the second bound and the fact that the squared norm of $(1-t)^{-1}$ there is at most $N^2/2$. Thus

```math
\lVert V_N\rVert_{\infty\to\infty}\le\lVert Z_N\rVert_1
\le17/\sqrt2<13.
```

We will apply $V_H-V_D$ after clipping. This removes the low layers exactly while preserving the whole band between $3D+1$ and $H$.

## 2. A random block and its flattened pair matrices

Let $W$ be a sufficiently large absolute integer multiple of $D$, $H=3D+W$, and take degrees $3D+1,\ldots,H$. Write $p$ for the dimension of this block. We have $W^2\le p\le9W^2$. Choose orthonormal coordinates and a vector $G$ of $p$ independent standard Gaussians. Use the same symbol for the resulting random spherical polynomial. Its variance at every point is $p$ by the addition formula.

For fixed $l\le D$ use the unordered edges $e=(j,k)$ in the block with $1\le k-j\le l$ and $k-j$ of the same parity as $l$. Exclude loops. The number of edges $m$ and maximum graph degree $\Delta$ satisfy

```math
m\ge Wl/4,\qquad \Delta\le2l,\qquad m/\Delta\ge W/8 .
```

Indeed there are at least $l/2$ allowed differences, each yielding at least $W-D$ pairs.

Fix a unit vector $h\in\mathcal H_l$. In the notation of [Section 2 of the main proof](reference-noise.md), flatten $U_lh$ for each edge into a real matrix $A_e$ of Frobenius norm 1. Let $H_e$ be symmetric on the full block with only the off-diagonal blocks $A_e,A_e^\top$ at that edge. Set

```math
Z_e(x)=x_j^\top A_e x_k=\tfrac12 x^\top H_e x .
```

The operator norm of $H_e$ is at most 1, its squared Frobenius norm is 2, and $\sum_e\lVert H_e x\rVert^2\le\Delta\lVert x\rVert^2$. For the original Gaussian vector $Z_e(G)$ has second moment 1 and fourth moment at most 9. Condition on one of the two vectors and use the fourth moment of a scalar normal, then the second moment of a Gaussian quadratic form. Hölder yields $\mathbb E|Z_e(G)|\ge1/3$.

## 3. Clip without paying a growing sup norm

Let $T=16$, let $P$ be orthogonal projection onto the block, and define, pointwise before projection,

```math
\psi(u)=T\sqrt p\,\tanh(u/(T\sqrt p)),\qquad
X=P\psi(G),\qquad U=X-G.
```

The map $G\mapsto X$ is odd, 1-Lipschitz and commutes with rotations. Its Jacobian $J$ on the block is self-adjoint, a compression of multiplication by $\psi'(G)$. Hence $0\preceq J\preceq I$.

We give details of the concentration estimates used here. For a function $F$ of a standard Gaussian with square-integrable gradient in the applications below,

```math
\mathrm{Var}(F)\le(\pi^2/8)\mathbb E\lVert\nabla F\rVert^2
\le 2\mathbb E\lVert\nabla F\rVert^2 .
```

For an $L$-Lipschitz function,

```math
\Pr(|F-\mathbb EF|>u)\le2\exp(-2u^2/(\pi^2 L^2)).
```

To check the constants, connect two independent standard Gaussian vectors by $G_\theta=G\cos\theta+G'\sin\theta$ on $[0,\pi/2]$. At fixed $\theta$, the position and velocity are independent standard Gaussians. Integrate the directional derivative along the rotation. For the variance use Cauchy–Schwarz and divide the expected squared difference by two. For the exponential moment subtract an independent copy by Jensen, use Jensen along the interval, then the Gaussian moment generating function on the velocity. This gives an upper bound $\exp(\pi^2 L^2 t^2/8)$ for the centered exponential moment. Approximation by convolution gives the Lipschitz case.

In particular $X$ has covariance at most $2I$. For any deterministic vector $b$ in the block,

```math
\mathbb E\lVert(J-I)b\rVert^2
\le\int\mathbb E\left[\frac{G(x)^4}{T^4p^2}\right]|b(x)|^2\,d\sigma(x)
=\frac{3}{T^4}\lVert b\rVert^2 .
```

This follows from $1-\psi'(u)\le u^2/(T^2p)$ and contraction of projection. Applying the variance inequality to $\langle b,U\rangle$ yields $\mathrm{Cov}(U)\preceq 6T^{-4} I$.

Now fix one edge. Both $Z_e(X)$ and $Z_e(G)$ have mean zero. For $X$ this follows from rotational symmetry: the mean is an invariant linear functional of the positive-degree vector $h$. The gradient of their difference is

```math
JH_e U+(J-I)H_e G .
```

The expected squared norm of the first term is at most $12/T^4$ by the covariance bound. For the second term, $H_e G$ is random and may be correlated with $G$. At a fixed point $x$, put $A=G(x)$, $B=(H_e G)(x)$. The centered joint Gaussian identity

```math
\mathbb E[A^4 B^2]=3p^2\mathbb E B^2+12p(\mathbb E AB)^2
\le15p^2\mathbb E B^2
```

bounds the expected squared norm of the second term by $30/T^4$, after integration. Consequently

```math
\mathbb E\left| Z_e(X)-Z_e(G)\right|^2\le168/T^4,
\qquad 1/4\le\mathbb E|Z_e(X)|\le 2 .
```

The factor $168$ comes from bounding the squared norm of a sum by twice the sum of squared norms, then applying the variance bound with constant 2. One cannot assume that the blocks remain independent after clipping.

## 4. Simultaneous lower bound for all directions

For the fixed $l,h$ under consideration write

```math
Y_h(x)=\frac1m\sum_e |Z_e(x)|,\qquad
R_h(x)=\left(\sum_e\lVert H_e x\rVert^2\right)^{1/2}.
```

The covariance bound gives $\mathbb E R_h(X)^2\le4m$. The function $G\mapsto R_h(X)$ is $\sqrt\Delta$-Lipschitz. Hence the event $R_h(X)>4\sqrt m$ has probability at most $2\exp(-8m/(\pi^2\Delta))$.

On the convex set $R_h(x)\le4\sqrt m$, the function $Y_h$ is $4\sqrt{\Delta/m}$-Lipschitz. Indeed for each choice of signs, the gradient of the corresponding signed average is $m^{-1}\sum_e \pm H_e x$. Summing coordinate block by coordinate block bounds its squared norm by $\Delta R_h(x)^2/m^2$. Take the maximum over the sign choices. Since $X$ is 1-Lipschitz this also gives a Lipschitz bound on the preimage of this good set.

Extend the restricted scalar function to all $G$ with the same Lipschitz constant, for instance by taking the infimum over its values on the good set plus the Lipschitz constant times distance. Clip the extension to $[0,\Delta T^2 p/(2m)]$. This range contains the original $Y_h(X)$ by $\lVert X\rVert\le T\sqrt p$ and the edge degree bound. Its length is at most $36 T^2 W$. Thus the change in expectation due to extension is at most $72T^2 W\exp(-8m/(\pi^2\Delta))$, below $1/32$ for large enough $W$. Concentrating the extension at tolerance $1/32$ and accounting for the bad set shows

```math
\Pr\left\{|Y_h(X)-\mathbb E Y_h(X)|>1/16\right\}
\le 4\exp(-W/655360).
```

Take a $1/64$-net in the target unit sphere of cardinality at most $129^{d_l}$, by ordinary volumetric packing. A union bound over all these nets and $D$ degrees has probability cost at most $4D\cdot129^{2D+1}\exp(-W/655360)$, less than 1 for a sufficiently large absolute multiple $W/D$. This is deliberately conservative.

For one simultaneous realization all net values are in $[3/16,3]$. Because $h\mapsto Y_h(X)$ is a seminorm, its maximum on the unit sphere is at most $3/(1-1/64)$ and its minimum is at least $3/16-3/63>1/8$. No independence between directions or edges was used.

## 5. The final reference

Use the successful realization to set

```math
r=\lambda(V_H-V_D)\psi(G),\qquad
\lambda=\frac{a}{26 T\sqrt p}.
```

The filter bound gives the desired sup norm, exact removal of all degrees through $D$ and maximum degree at most $2H$. On the block we have $r_j=\lambda X_j$. Therefore, using only the selected edges,

```math
\langle h,Q_l h\rangle
\ge\frac{\lambda^4}{d_l}\sum_e Z_e(X)^2
\ge\frac{\lambda^4 m}{64 d_l}
\ge c_0\frac{a^4}{D^3}.
```

Here $m/d_l\ge W/12$, $p\le9W^2$, and $W/D$ is a fixed absolute constant. This proves the claim.

Filtered approximation on spheres has a substantial literature, including Wang and Sloan, [On filtered polynomial approximation on the sphere](https://arxiv.org/abs/1509.03792). We included a direct estimate for our cutoff. The proof gives existence with a large width constant. It neither proposes that width in practice nor establishes the same guarantee for the minimum support of [the layer result](reference-layers.md).
