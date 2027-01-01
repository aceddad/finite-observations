# How many reference layers give stable recovery of spherical moments?

[中文导读](anchor-zh.md) · [Exact degree-10 certificate](../checks/anchor10.json) · [Rank checker](../checks/anchor_layers.py) · [Independent Cartesian test](../checks/anchor_cartesian.py)

**Research note.** We consider unlabelled three-point observations at three fixed mixture proportions. The unknown distribution need not be band-limited. A fixed reference can recover the first $D$ spherical harmonic layers at the parametric rate using just

```math
\boxed{B_D=\left\lceil 2\sqrt{2L+1}\right\rceil,\qquad
L=\text{largest odd integer at most }D}
```

nonconstant degrees. Fewer degrees cannot do it, even with nonlinear estimators. The smallest possible maximum occupied degree is $D+B_D$. Both minima are achieved together by a generic reference on the consecutive degrees $D+1,\ldots,D+B_D$ with a constant background.

Here "stable" has the precise meaning below. The result is a written proof, accompanied by exact finite tests. It makes no priority claim. The most useful points to check are the lower bound at the uniform input, the rank lemma for an individual harmonic and the treatment of edges that share a reference coefficient.

## 1. The apparatus and the loss

Let $\sigma$ be normalized area on $S^2$. Let $\mathcal H_l$ be the real degree-$l$ spherical harmonic space, $d_l=2l+1$, and $\Pi_l$ the orthogonal projection. For a probability measure $\mu$, write $\mu_l$ for the Riesz representative in $\mathcal H_l$ of integration against $\mu$ on this space. With $P_l(1)=1$ the Legendre normalization,

```math
\mu_l(w)=d_l\int P_l(x\cdot w)\,d\mu(x).
```

Fix a known probability density $\rho=1+\sum_{j\in J}r_j$, with each nonzero $r_j\in\mathcal H_j$, $J$ finite and positive. For each of $t=1/4,1/2,3/4$, independently draw three points from $(1-t)\mu+t\rho\sigma$. Retain only the three pairwise dot products. The group label $t$ is known. One round contains all three groups. Rounds are independent.

For fixed $D\ge1$ the target is $u=(\mu_l)_{1\le l\le D}$. We require estimators satisfying

```math
\sup_{\mu}\mathbb E_\mu\sum_{l=1}^{D}
\lVert \widehat u_l-\mu_l\rVert_{L^2(\sigma)}^2
\le \frac{C(D,\rho)}{n}
```

from $n$ rounds, with the same finite constant for all $n$ and all unknown probabilities. The reference stays fixed as $n$ grows. The impossibility results already hold for continuous input densities between $1/2$ and $3/2$. We count **occupied nonconstant harmonic degrees** of the reference, not scalar coefficients, sample size, mixture proportions or numerical conditioning.

## 2. An exact criterion for a fixed finite reference

For each $l\le D$ form the set of vectors in $\mathcal H_l$

```math
\mathcal V_l=\{\Pi_l(r_j r_k):j,k\in J,\ j\le k\}.
```

**Criterion.** The prescribed rate holds if and only if

1. $J$ contains no degree from 1 through $D$;
2. $\mathcal V_l$ spans $\mathcal H_l$ at every target degree.

### 2.1 A linear readout by interpolation

For one ordered triple define the bounded statistic

```math
K_{ljk}(X,Y,Z)=\int P_l(X\cdot w)P_j(Y\cdot w)P_k(Z\cdot w)\,d\sigma(w).
```

It is unchanged by a simultaneous orthogonal transformation. The Gram matrix determines the triple up to such a transformation, even for linearly dependent points. Thus the statistic is a continuous function of the observed dot products. If the points are permuted, one can symmetrize the statistic without changing its expectation.

Write $q=(1-t)\mu+t\rho\sigma$. Independence and the addition formula give

```math
d_l d_j d_k\,\mathbb E_t K_{ljk}=\int q_l q_j q_k\,d\sigma .
```

Since $r_l=0$ at target degrees, divide the right side by $1-t$. The result is a polynomial of degree at most two in $t$, with value $\int\mu_l r_j r_k$ at $t=1$. Interpolation at the three prescribed proportions gives

```math
\langle\mu_l,\Pi_l(r_j r_k)\rangle
=d_l d_j d_k
\left(\tfrac43\mathbb E_{1/4} K_{ljk}
-6\mathbb E_{1/2} K_{ljk}
+12\mathbb E_{3/4} K_{ljk}\right).
```

There is no assumption on the unknown high degrees. The interpolation removes their contributions. Use a fixed left inverse on each layer and replace expectations by empirical means. Every statistic has absolute value at most one. The vector of estimates is unbiased, and its expected squared error is at most a constant times $1/n$. The same triples can be reused for every statistic. This argument does not assume independence between the statistics computed from one triple.

### 2.2 Why overlap obstructs the rate

For densities, the law of the Gram record has density equal to the common orthogonal average of $q^{\otimes3}$, relative to the record from uniform points. Denote this averaging projection by $A$. At the uniform input the mixed density is $b_t=1-t+t\rho$. In a mean-zero direction $h$, the two inputs $1\pm s h$ give records whose density difference consists exactly of a linear and a cubic term in $s$.

If $\rho$ has a nonzero target layer, choose a rotation generator with $h$ the derivative of the rotated $\rho$, nonzero in that layer. This is possible because a function fixed by all rotations is constant. The direction is smooth and has zero mean. The derivative of the rotated $b_t$ is $t h$. Since $A$ removes common rotations, the first-order term vanishes at **every** prescribed proportion. We need not rotate the instrument. We vary the unknown input in the fixed direction $h$.

The two record densities now differ by $O(s^3)$ in sup norm. For small $s$ their common positive lower bound follows from $1-t\ge1/4$ and the input bounds. Thus the one-round affinity loss is $O(s^6)$, including all three proportions. At $s=c n^{-1/6}$ with $c>0$ small, the total variation of $n$-round laws is bounded away from one. The targets are separated by a constant times $s$. Nearest-target testing therefore gives a worst-case squared error lower bound of order $n^{-1/3}$, excluding $C/n$. This argument applies to any estimator. Some directions may even be invisible exactly.

### 2.3 Why spanning is necessary

Now suppose the reference has no target layers. If the span condition fails, take a nonzero $h\in\mathcal H_l$ orthogonal to all of $\mathcal V_l$. Again compare the inputs $1\pm s h$. In the first variation the terms with one or two constant slots vanish by orthogonality. The remaining terms vanish by the contraction rule below. This gives the same $n^{-1/3}$ obstruction. If $l$ is odd, the cubic term itself vanishes by simultaneous inversion. The maps then give identical records at all proportions for any sufficiently small $s$.

**Contraction rule.** For real harmonics of degrees $l,j,k$, the common orthogonal average of their tensor product vanishes unless the triangle inequalities hold and $l+j+k$ is even. When these conditions hold it vanishes if the integral of their pointwise product is zero.

One elementary verification represents each harmonic by a symmetric traceless tensor. Every orthogonal invariant obtained by testing the triple against any polynomial in the three dot products is a sum of index pairings. This follows by separately integrating the three sphere variables. Uniform odd moments vanish and even moments are normalized sums over pairings, by polarizing $`\int (w\cdot x)^{2a}\,d\sigma(x)=\lVert w\rVert^{2a}/(2a+1)`$. Closed index loops only contribute constants. A pairing within a traceless tensor vanishes. The numbers of cross pairings must then be $(l+j-k)/2,(l+k-j)/2,(j+k-l)/2$, so every surviving contraction gives the same scalar by symmetry. The integral of the pointwise product gives a nonzero multiple of that contraction when the numbers are nonnegative integers. Polynomials are dense on the compact set of Gram triples. Hence vanishing of the scalar kills the entire signed record measure.

## 3. A rank lemma for one harmonic

Let $l,j,k$ be positive and satisfy the triangle and parity conditions. For every nonzero real harmonic $h$ of degree $l$ the bilinear pairing

```math
(v,w)\longmapsto\int h v w\,d\sigma,\qquad
v\in\mathcal H_j,\quad w\in\mathcal H_k
```

has rank **at least $j+k-l+1$**. This bound is uniform in $h$.

Complexify the spaces, using the bilinear dot product, and set

```math
a(z)=(1-z^2,\ i(1+z^2),\ 2z),\qquad
U_d(z,x)=(a(z)\cdot x)^d .
```

Since $a(z)\cdot a(u)=-2(z-u)^2$, these are harmonic in $x$. By the same moment pairing formula, $`\int U_d(z,x)U_d(u,x)\,d\sigma(x)`$ is a nonzero multiple of $(z-u)^{2d}$. Its coefficient matrix is invertible and anti-diagonal. Thus the $2d+1$ coefficients of $U_d$ in $z$ form a basis. In particular $h(a(z))$ cannot vanish identically, since the integral of $h(x)U_l(z,x)$ is a nonzero constant times that value. Here $h$ is evaluated by its homogeneous harmonic extension.

Let $H$ be the symmetric polarization of $h$. Write $a_1=(l+j-k)/2$, $a_2=(l+k-j)/2$, and $b=(j+k-l)/2$. The coefficient matrix in $z,u$ of the following polynomial represents our pairing:

```math
\int h(x)U_j(z,x)U_k(u,x)\,d\sigma(x)
=C(z-u)^{2b}H(a(z)^{[a_1]},a(u)^{[a_2]}),\qquad C\ne0.
```

Brackets indicate repeated arguments. This is again the unique surviving contraction. Choose $z_0$ with $h(a(z_0))\ne0$ and translate $z,u$ by the same $z_0$. Translation is an invertible basis change. The first nonzero homogeneous part is a nonzero multiple of $(z-u)^{2b}$. In rows and columns 0 through $2b$, all entries with index sum below $2b$ are zero, and every entry with sum exactly $2b$ is nonzero. The minor is invertible. The triangle inequalities ensure $2b\le2\min(j,k)$. Complexification preserved the original real rank.

## 4. Shared reference channels still give generic independence

Fix a target layer $l$. Let the available reference indices be a finite subset of the integers strictly larger than $l$. Draw an undirected edge $jk$, allowing loops, if $|j-k|\le l$ and $l+j+k$ is even. We count unordered pairs because pointwise multiplication is symmetric.

**Claim.** Generically in the reference coefficients, every chosen set of $s\le 2l+1$ such edges gives $s$ independent vectors $\Pi_l(r_jr_k)$. For spanning it suffices to prove this for $s=2l+1$ if there are that many edges. We give the slightly stronger version.

### 4.1 Counting independent scalar constraints

Take harmonic bases with rational polynomial coefficients, obtainable by solving the Laplace equations on homogeneous polynomials. All triple product constants in these bases are rational by the moment formula. Temporarily fix an arbitrary nonzero real $h$ in the target layer. Let $F$ be the field generated over the rationals by its coefficients. For any selected graph with edge set $E$, consider the simultaneous equations

```math
\int h r_j r_k\,d\sigma=0,\qquad jk\in E .
```

If the total number of real reference coordinates is $N$, **the transcendence degree over $F$ of the coordinates of any solution is at most $N-|E|$**. Equivalently, despite sharing variables, the constraints cost at least one free scalar per edge in this count.

Induct on the number of vertices. Take the highest vertex $k$, put $q=k-l$, and let $d$ count its nonloop neighbors. Each edge joins vertices of the same parity if $l$ is even, and of opposite parity if $l$ is odd. Thus $d\le\lfloor q/2\rfloor$ and every vertex (counting a loop once) has degree at most $\lceil q/2\rceil$ in the current graph. Indeed, all vertices lie in $l+1,\ldots,k$.

For each neighbor $j$ the equation is linear in $r_k$, with coefficient vector $A_{kj}(h)r_j$ in the dual of $\mathcal H_k$.

1. **Independent coefficient vectors.** Expose the remaining vertices first and apply induction to their internal edges. The $d$ independent linear equations remove $d$ coordinates of $r_k$. If a loop at $k$ is present, the quadratic form $\int h r_k^2$ has rank at least $2k-l+1>2d$ by Section 3. It cannot vanish identically on a subspace of codimension $d$. Indeed, in coordinates adapted to that subspace, the complementary square block of the symmetric matrix would be zero, forcing rank at most $2d$. Therefore the loop removes at least one further transcendence degree. All these calculations are over the field already generated by $h$ and the other vertices.
2. **Dependent coefficient vectors.** Pick a neighbor $j$ whose vector is in the span of the other $d-1$ vectors. Now remove **$j$**, retaining $k$, and apply induction to all edges not incident to $j$. Over the field of those remaining vertices, $r_j$ is constrained to the inverse image of a subspace of dimension at most $d-1$ under $A_{kj}(h)$. The codimension is at least $j+k-l+1-(d-1)$, at least the degree of $j$. Indeed $d+\deg(j)\le q$ and $j>l$. This pays for every removed edge including a possible loop. No extra parameters are charged for dependency coefficients, since membership in a known span is itself a linear system over the remaining field.

This proves the count, with the empty graph as base. The rank lower bound remains valid over the indicated coefficient fields because the matrices have entries there and rank is tested by minors.

### 4.2 From the count to actual coefficients

Choose all $N$ reference coordinates algebraically independent over the rationals. If the $s$ vectors fail to be independent, there is a nonzero $h$ annihilating all of them inside any prescribed rational $s$-dimensional subspace of $\mathcal H_l$. Indeed the span of the functionals has dimension less than $s$. Normalize one coordinate of $h$ to 1. Its field then costs at most $s-1$ transcendence degrees. Section 4.1 would give a total of at most $(s-1)+(N-s)=N-1$, a contradiction.

A corresponding minor is therefore a nonzero polynomial in the real reference coordinates. There are only finitely many layers and edge sets to be checked for fixed $D$ and $J$. Their exceptional sets are contained in a proper algebraic subset. Scaling all nonconstant coefficients by the same small positive number preserves every rank and gives a positive reference as close to 1 as desired. This also proves existence with rational polynomial coefficients by density.

## 5. Counting the layers exactly

Necessity follows at the largest odd $L\le D$. All useful pairs for that layer join an even and an odd occupied degree. With $B$ occupied degrees there are at most $\lfloor B^2/4\rfloor$ such pairs. Section 2 forces this number to be at least $2L+1$. It also forces the first active degree to exceed $D$. This gives both lower bounds in the introduction.

For sufficiency set $B=B_D$ and use the $B$ consecutive layers starting at $D+1$. For each $1\le l\le D$ the number of useful pairs is

```math
A_l=\sum_{\substack{0\le h\le\min(l,B-1)\\h\equiv l\ (2)}}(B-h).
```

We verify $A_l\ge2l+1$.

- For odd $l=2r-1$ before saturation, $A_l=r(B-r)$. If $B\ge8$ then $r\le B/2$ gives $A_l\ge4r$. Once all odd differences are available the count is $\lfloor B^2/4\rfloor$, sufficient by definition.
- For even $l=2r$ before saturation, $A_l=(r+1)(B-r)$. If $B\ge8$, this is at least $4(r+1)$. At saturation the count is the number of same-parity pairs including loops. It exceeds the odd saturated count by at least $\lfloor B/2\rfloor$. This covers the possible extra two dimensions from $D=L+1$.
- The small budgets $B<8$ are $4,6,7$, corresponding respectively to $D=1,2$, $3,4$ and $5,6$. For the maximum $D$ of each pair, the lists of counts are $(3,6)$, $(5,10,8,12)$ and $(6,12,10,15,12,16)$.

Combining with Section 4 proves the result. The number of real coordinates available across the active reference spaces is $B(2D+B+2)$, of order $D^{3/2}$. We make no claim that all of these coordinates need to be nonzero or stored separately.

| Desired degrees | Active layers needed | One possible support |
|---|---:|---|
| 1 | 4 | 2–5 |
| 1–3 | 6 | 4–9 |
| 1–10 | 9 | 11–19 |
| 1–17 | 12 | 18–29 |
| 1–100 | 29 | 101–129 |

## 6. How many proportions?

**Band-limited unknown.** If the unknown has no components above $D$, each high slot equals $t r_j$. A single known $0<t<1$ then suffices using the same reference. Divide by $(1-t)t^2$ in the statistic of Section 2.1. This conclusion concerns the stated high-frequency support design.

**Unrestricted unknown.** For the weak references constructed here, three proportions are necessary among the three preset ones. More generally let $t_1,t_2\in[0,3/4]$. Split $\rho-1=r_E+r_O$ into the even and odd parts. Suppose $J$ avoids the target layers and $\lVert\rho-1\rVert_\infty\le1/16$. Take two unknown densities

```math
1-\frac{t_1}{1-t_1}r_E-\frac{t_2}{1-t_2}r_O\ \pm h_1 ,
```

where $h_1$ is nonzero of degree 1 and $\lVert h_1\rVert_\infty\le1/8$. Both are in $[1/2,3/2]$. At $t_1$ the even reference part cancels. Only the constant and odd nonconstant degrees remain. Products with three odd factors average to zero, and the other odd layers are orthogonal to the first. The Gram law is unchanged by the sign choice. At $t_2$ the odd reference part cancels, and the two mixtures are antipodal transforms of one another. Therefore neither experiment, even with infinitely many samples from both, identifies the first moment.

The three-proportion upper bound handles that very ambiguity. We have not proved that every strong reference must fail with two proportions. The lower bound on the **number of active layers** in Section 5 has no small-amplitude requirement.

## 7. An exact witness and the boundary of the computation

The [degree-10 witness](../checks/anchor10.json) uses $`J=\{11,\ldots,19\}`$. Write $U_j(z,x)=\sum_{s=0}^{2j}B_{js}(x)z^s$ using Section 3. The file records Gaussian integers $c_{js}$ as two integer coordinates, positive weights $w_{js}$ and a common denominator $H$. Use

```math
\rho(x)=1+\frac1H\sum_{j,s}\frac{c_{js}}{w_{js}} B_{js}(x).
```

Reality follows from $\overline{B_{js}}=(-1)^{j+s}B_{j,2j-s}$ and the matching coefficient symmetry. These functions are orthogonal for the Hermitian product, and

```math
(2j+1)\lVert B_{js}\rVert_2^2
=4^j\binom{2j}{s}\big/\binom{2j}{j} .
```

The weights round the square roots of the right side upward. Each Gaussian integer has modulus below 10. Thus each unscaled layer has norm at most 10 in $L^2$ and sup norm at most $10\sqrt{2j+1}$ by the addition formula. With $H=160 B\lceil\sqrt{2\max J+1}\rceil$, the deviation from 1 is at most $1/16$.

To check rank, use the triple integral of the three null-vector powers. Up to a nonzero constant for each row, the polynomial to contract in its two high variables is

```math
(z-u)^{l+j-k}(z-v)^{l+k-j}(u-v)^{j+k-l}.
```

For each target layer the file stores the selected $2l+1$ rows and one nonzero determinant residue. Reduction of the Gaussian rational entries uses the prime 65537, with $i$ sent to 256. All denominators used in these rows are invertible there. A nonzero residue proves nonvanishing of the original determinant. The scaling constants omitted from each row are nonzero in characteristic zero. A failed modular test alone would not prove a zero determinant.

From the repository root, run

~~~sh
python -IB checks/anchor_layers.py
python -IB checks/anchor_cartesian.py
~~~

The first script re-creates the degree-10 witness, checks its residues and verifies selected other layer designs. The second reconstructs a reference directly in Cartesian coordinates for $D=1$. It integrates real polynomials using exact rational sphere moments and decodes the first moment $(1/3,1/2,1/6)$ of a three-atom unknown with high-frequency content. These are population calculations. Neither script gives a useful uniform numerical condition number as $D$ grows.

**Follow-up.** See [noise amplification](reference-noise.md) for a separate bounded-input risk theorem, the trace price of this witness and a better conditioned design on the same nine layers.

## 8. Position relative to earlier work

The idea of using two available harmonic factors to read a third linearly has precedents. Liu and Moitra discuss frequency marching and stability in [Algorithms from Invariants](https://arxiv.org/pdf/2106.02680#page=5). Bendory, Edidin, Katz and Kreymer analyze rank in [Orbit recovery for spherical functions](https://arxiv.org/pdf/2508.02674#page=7). Compare the [standard harmonic normalization](https://dlmf.nist.gov/14.30.E9) and [three-harmonic couplings](https://dlmf.nist.gov/34.3).

In this problem the high layers belong to a known reference mixed into every draw. The treatment of unknown high-frequency contamination and the lower bound for an arbitrary estimator are part of the question. [Y48](../topics/Y48.md) asked for a finite reference for low targets. Here we impose a uniform statistical rate and count occupied degrees. For products of two polynomials of degrees at most $d$, the target here is $D=2d$. The minimum for mere population uniqueness with overlap allowed is a separate question.
