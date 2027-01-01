# How much noise does a spherical reference amplify?

[中文导读](noise-zh.md) · [Minimum layer count](reference-layers.md) · [Bounded reference construction](bounded-design.md) · [Exact trace checks](../checks/anchor_trace.py)

**Question.** A full-rank design permits consistent recovery. How much error can it amplify, even when the system is full rank? We study the joint squared error in all the recovered coefficients, rather than the error in a single coefficient.

**Update.** [The equal-energy packing](equal-shell-packing.md) improves the sufficient threshold here to $D^5/a^6$. With the reference above the target band it establishes a matching, truncated risk for every sample size. The shorter sign-cube proof below gives a weaker result on its own.

## 1. A rate and a finite comparison

Use normalized area on the unit sphere. The unknown density $f$ lies in $[1/2,3/2]$. The fixed, known reference is $\rho=1+r$, continuous with mean 1 and $\lVert r\rVert_\infty\le a$, where $0<a\le1/2$. Each of $n$ independent rounds gives three independent triples at reference proportions $1/4,1/2,3/4$, observing only their within-triple Gram matrices. Write $f_l=\Pi_l f$ for projection onto real spherical harmonics of degree $l$. Let

```math
\mathcal R_n(D,a)=
\inf_{\rho,\,\widehat f}\ \sup_f\
\mathbb E_f\sum_{l=1}^{D}\lVert\widehat f_l-f_l\rVert_2^2 .
```

The infimum allows the reference and the decoder to be designed together before seeing the unknown. There are absolute positive constants $c,C$ such that for $D\ge1$,

```math
c\min\left(\frac{D^5}{na^4},\frac{a^4}{D^3}\right)
\le\mathcal R_n(D,a)
\le C\min\left(1,\frac{D^5}{na^4}\right).
```

**Thus the rate is $D^5/(na^4)$ when $n\ge D^8/a^8$.** The sufficient sample-size threshold is conservative. We do not claim a matching answer for smaller $n$. The upper construction has maximum reference degree $O(D)$ and works for every $n$. It does not prove that the minimum *number* of occupied layers achieves the same asymptotic noise bound.

A separate computation in Section 6 compares two explicit references for $D=10$, each on the minimum nine layers. Replacing the first reference by the second reduces the inverse-frame trace by a factor between **40.398 and 40.399**, using all eligible pairs in both cases. The trace is a noise proxy with rigorous comparisons to the risk of the specified estimators. It is not an accuracy percentage or an assertion of a 40-fold improvement for every input.

## 2. The information matrix and its budget

Let $d_l=2l+1$, and let $A$ denote orthogonal averaging over the common action of $O(3)$ on the three factors. It is the projection onto functions of the Gram matrix. For $h\in\mathcal H_l$ define a positive semidefinite matrix $Q_l$ by

```math
\langle h,Q_l h\rangle=
\lVert A(h\otimes r\otimes r)\rVert_2^2
=\sum_{j,k\ge1} |\langle I_{ljk},h\otimes r_j\otimes r_k\rangle|^2.
```

The sum runs over **ordered** pairs with admissible triangle and parity. $I_{ljk}$ is the norm-one invariant tensor in $\mathcal H_l\otimes\mathcal H_j\otimes\mathcal H_k$, obtained by normalizing the form $`\int h u v\,d\sigma`$. The [contraction rule](reference-layers.md) shows that this invariant line is the entire invariant subspace in those slots. Distinct degree triples are orthogonal.

For fixed $j,k$ the map

```math
U_l h=\sqrt{d_l}\ I_{ljk}(h,\cdot,\cdot)
\quad\text{into } \mathcal H_j\otimes\mathcal H_k
```

is an isometry, with orthogonal images for differing $l$. Indeed the maps commute with rotations and reflections. A rotation-invariant operator from one layer to another has a kernel depending only on the dot product. By the addition formula such an operator is zero across distinct layers and scalar within a layer. The Hilbert–Schmidt norm of $U_l$ is $\sqrt{d_l}$, giving the identity on its source.

Write $E=\lVert r\rVert_2^2$. For each pair, Bessel's inequality applied to $r_j\otimes r_k$ and the images of $U_l$ gives

```math
\boxed{\displaystyle \sum_{l=1}^D d_l\,\mathrm{tr}(Q_l)\le E^2\le a^4.}
```

The proof works for an arbitrary bounded reference, even with infinitely many active layers. Use finite truncation in $L^2$ or monotone summation of the squared projected norms.

**A stronger bound when all reference degrees exceed $D$.** Define

```math
w_l=2-\frac{l(l+1)}{2(D+1)(D+2)} .
```

Then one can insert $w_l$ in the last sum. Here is the argument for the extra factor. Set $s_j=\sqrt{j(j+1)}$. The sum of squared norms of the three infinitesimal coordinate rotations on a degree-$j$ harmonic equals $s_j^2$ times its squared norm. This is the spherical Laplacian identity, obtained by expanding the three rotation generators and using homogeneity and harmonicity.

For $v=r_j\otimes r_k$ under simultaneous rotations, this energy equals $(s_j^2+s_k^2)\lVert v\rVert^2$. The cross terms vanish because each real rotation generator is skew-adjoint. For an arbitrary tensor in the same product space the energy is at most $(s_j+s_k)^2$ times its squared norm by the triangle inequality on the direct sum of the three derivative spaces.

Decompose $v$ into its projections $v_l$ on the above invariant copies, $1\le l\le D$, and their orthogonal complement. All subspaces are rotation invariant, so the energies add. On the $l$-th copy the exact energy factor is $l(l+1)$. Consequently

```math
\sum_{l=1}^D
\frac{(s_j+s_k)^2-l(l+1)}{2s_j s_k}\lVert v_l\rVert^2
\le\lVert v\rVert^2.
```

For $j,k>D$ every coefficient is at least $w_l$. Summing proves the weighted budget. In particular, for full rank, Cauchy–Schwarz on the eigenvalues gives the deterministic benchmark

```math
E^2 J\ge\left(\sum_{l=1}^D d_l^{3/2}\sqrt{w_l}\right)^2,\qquad
J=\sum_{l=1}^{D}\mathrm{tr}(Q_l^{-1}).
```

The benchmark here concerns the normalization and measurement family just specified.

## 3. Lower bound against all estimators

A small singular value of one proposed decoder would not suffice. We work with the complete observation law.

For each layer $\lceil D/2\rceil\le l\le D$ choose an orthonormal basis of $\mathcal H_l\cap r_l^\perp$. The resulting list has at least $D^2/2$ and at most $3D^2$ elements. For the selected layers $d_l\ge D$. Applying Section 2, at least $D^2/4$ orthonormal directions $h_i$ satisfy

```math
\lVert A(h_i\otimes r\otimes r)\rVert_2^2
\le 4a^4/D^3 .
```

Let their number be $s$ and put $L=a^2/D^{3/2}$. Use the sign cube

```math
f_v=1+\eta\sum_{i=1}^s v_i h_i,\qquad v_i\in\{-1,1\},\qquad
\eta=\frac1{1024}\min\left(\frac{D^{3/2}}{a^2\sqrt n},
                              \frac{a^2}{D^{5/2}}\right).
```

By the addition formula, the pointwise norm of the evaluation vector for all target layers is $\sqrt{D(D+2)}$. Thus the perturbation is bounded by $3D^2\eta<1/2$, so all inputs are allowed.

For a neighboring pair write the inputs as $1+u\pm\eta h_i$. Then $`\lVert u\rVert_2\le\sqrt s\,\eta\le 2L/1024`$. For a fixed proportion set $b=1+tr$. The term $A(h_i\otimes b\otimes b)$ has norm at most $2L$. Indeed the constant-constant part vanishes and the two mixed terms vanish by $h_i\perp r_l$. Replacing $b$ by $b+(1-t)u$ increases the norm by at most $2\lVert b\rVert_2\lVert u\rVert_2+\lVert u\rVert_2^2$, giving a bound $3L$. These bounds also hold for the other permutations.

Taking the difference of the two cubic laws, the norm of the resulting record-density difference relative to uniform Gram data is at most $18\eta L+2\eta^3\le20\eta L$. This includes the cubic term. Each record density is at least $1/8$, so its pairwise affinity loss is at most the squared norm of the density difference. For $3n$ independent records the total variation is at most $`\sqrt{2400n}\,\eta L\le\sqrt{2400}/1024<1/20`$.

With uniform signs, even disclosing all other signs, the probability of a wrong sign for coordinate $i$ is at least $19/40$. Each mistake costs at least $\eta^2$ in squared error. Sum over the orthogonal directions, and bound the worst case by the average. This proves the stated lower bound uniformly over the reference, including references with unknown-target overlap.

## 4. From a normalized measurement frame to an estimator

Take a reference supported above $D$. For each chosen ordered pair use the statistic $I_{ljk}(X,Y,Z)$, a function of the observed Gram record. At each proportion average over all $n$ independent records. Combine the three averages with weights $4/3,-6,12$ as in [the interpolation identity](reference-layers.md). The mean vector for layer $l$ equals $B_l f_l$, where the rows of $B_l$ are the functionals $`\langle I_{ljk},\,\cdot\,\otimes r_j\otimes r_k\rangle`$. Use the ordinary left inverse $(B_l^\top B_l)^{-1}B_l^\top$.

The functions for distinct ordered triples are orthonormal under three uniform points and all have mean zero there. They can be evaluated on **the same data**. If one-point mixture densities lie between $u$ and $v$, variance of every linear combination of these functions lies between $u^3$ and $v^3$ times the squared coefficient norm. For the lower bound minimize over a constant subtracted from the function and use the uniform mean-zero property. For the upper bound use the uncentered second moment.

Thus if $Q_l^{\rm sel}=B_l^\top B_l$ and $J_{\rm sel}=\sum_l\mathrm{tr}((Q_l^{\rm sel})^{-1})$, the total mean squared error of this particular unbiased estimator lies between

```math
\frac{u^3 W}{n}J_{\rm sel}
\quad\text{and}\quad
\frac{v^3 W}{n}J_{\rm sel},
\qquad
W=(4/3)^2+6^2+12^2 .
```

The full system has $Q_l^{\rm sel}=Q_l$. Selecting fewer rows only reduces the information matrix in positive semidefinite order. We do not claim that ordinary least squares is the best possible estimator.

## 5. Attaining the order with a bounded reference

The [construction and proof](bounded-design.md) produce a deterministic choice among clipped Gaussian harmonic fields with a bounded spectral filter, such that $\lVert r\rVert_\infty\le a$, all active nonconstant layers lie above $D$ and below an absolute constant times $D$, and every $Q_l$ for $l\le D$ is bounded below by $c_0 a^4 D^{-3}$ times the identity. The constant $c_0>0$ is absolute. It can be very small.

There are $D(D+2)$ target coordinates. Apply Section 4 with $v=3/2$ to obtain the claimed upper bound. Returning the zero vector for the nonconstant components always costs at most $\lVert f-1\rVert_2^2\le1/4$. The reference can be chosen once for each $D,a$. No distribution of the unknown is used in this selection.

## 6. A finite, checkable improvement at the minimum layer count

The two references use precisely degrees 11 through 19 and the [coordinate convention of the layer certificate](reference-layers.md). We compare three systems. In each selected unordered pair with distinct degrees both orders are used. The target is in the first slot.

| System | Frame | Inverse trace $J_{\rm sel}$, approximate |
|---|---|---:|
| A | [Original reference](../checks/anchor10.json), first $2l+1$ eligible pairs per layer in lexicographic order, including reverse orders | $5.41926\cdot10^{20}$ |
| B | Same reference, all 191 eligible unordered pairs across the layers, 337 ordered triples | $8.38997\cdot10^{18}$ |
| C | [Adjusted reference](../checks/balanced10.json), same rows as B | $2.07681\cdot10^{17}$ |

The improvement from A to B only changes how the same observations are read. For C the locations of the nine layers are unchanged but the reference coefficients are changed **before** sampling. The energy $E$ is approximately $2.989825\cdot10^{-6}$ in both designs, with $1-10^{-8}\le E_C/E_B\le1$. By the evaluation bound $\sqrt{279E}$ on the direct sum, both sup deviations are below $1/16$.

The [exact checker](../checks/anchor_trace.py) verifies

```math
64.592<J_A/J_B<64.593,\qquad
40.398<J_B/J_C<40.399,\qquad
2609.413<J_A/J_C<2609.414.
```

For the same bounded unknown and the same number of rounds, Section 4 guarantees that the MSE of B divided by that of C exceeds $40.398/27>1.49$. At the uniform unknown this ratio exceeds $40.398(15/17)^3>27$. These comparisons use the two indicated estimators. In addition, the **energy-normalized** price of C is less than 5.2 times the universal lower bound in Section 2, without any assertion of global optimality.

### Exact arithmetic behind the script

For an eligible triple let $S=(l+j+k)/2$ and use the monomial coefficients of

```math
(z-u)^{l+j-k}(z-v)^{l+k-j}(u-v)^{j+k-l}.
```

The common proportionality factor in the trilinear form cancels when normalizing the tensor. Let $b_{js}^2$ be the squared norm of the null-vector coefficient $B_{js}$ in the earlier note. To get the real orthonormal basis, use the real and imaginary parts of $B_{js}$ for $s<j$ with squared norms $b_{js}^2/2$, and the real central coefficient with squared norm $b_{jj}^2$.

The squared norm of the displayed trilinear tensor in orthonormal coordinates is

```math
N_{ljk}=\frac{d_l d_j d_k(2S+1)!}{16^S}
\prod_{q\ \mathrm{in}\ (l,j,k)}\frac{(2S-2q)!}{(q!)^2}.
```

Repeated degrees occur with multiplicity. One derivation divides the usual squared Gaunt norm $`d_l d_j d_k\int_{-1}^1 P_l P_j P_k\,dx/2`$ by the square of the scalar removed from the null-vector powers. The latter scalar is

```math
\frac{(-2)^S l!j!k!}{(S-l)!(S-j)!(S-k)!(2S+1)!!}.
```

Use the standard [three-harmonic integral](https://dlmf.nist.gov/34.3.E21) and the [zero magnetic-index formula](https://dlmf.nist.gov/34.3.E5). The checker also computes the norm by direct summation in small degrees.

For each row, contract the two high indices with their exact complex rational coefficients. The low slot is converted to its real coordinates. The sum of outer products divided by $N_{ljk}$, with multiplicity two for unequal high indices, gives a rational Gram matrix $T$ **before** rescaling the low basis. If $D_0$ is diagonal with the low basis norms, then $Q_l=D_0^{-1} T D_0^{-1}$ and the contribution to the price is $\mathrm{tr}(D_0^2 T^{-1})$. The code uses a further rational diagonal rescaling for numerical convenience.

An approximate inverse $R$ is proposed with floating-point arithmetic, symmetrized and read as exact dyadic rationals. All following checks are rational. If the maximum absolute row sum $\epsilon$ of $I-RT$ is below one, $T$ is invertible, hence positive definite. The eigenvalues of $T^{1/2} R T^{1/2}$ lie in $[1-\epsilon,1+\epsilon]$ by similarity. This encloses the desired trace between $\mathrm{tr}(D_0^2 R)/(1+\epsilon)$ and $\mathrm{tr}(D_0^2 R)/(1-\epsilon)$. Bounds are summed before taking price ratios.

~~~sh
python -IB checks/anchor_trace.py
~~~

An optional [search script](../tools/search_reference.py) uses NumPy and SciPy to propose the second table. It solves a sequence of regularized inverse-trace problems and rounds the coefficients. The witness is verified independently of optimization convergence. The convergence of a particular optimizer is not part of the claim.

## 7. Relationship to other work

- The normalization and linear readout build on the [reference-layer proof](reference-layers.md). For frequency marching and why conditioning matters, compare [Liu and Moitra](https://arxiv.org/pdf/2106.02680#page=5). Their orbit-recovery model and our fixed known reference have different observation rules.
- The lower bound is a sign-cube argument in the spirit of Assouad. The frame price is an inverse-trace design objective. The separate construction uses filtered spherical approximation and Gaussian concentration. We provide the estimates used here and do not claim those methods as new.
- This is an AI-assisted written proof with independently checkable finite arithmetic for Section 6. The asymptotic minimax bounds and random existence argument have not been verified in Lean.
