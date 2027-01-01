# Which testing-time tables can the same sphere device realize?

[中文导读](inverse-zh.md) · [The reconstruction theorem](inverse-table.md) · [Exact distance test](../checks/inverse_table.py)

Take a fixed number $M\ge2$ of states, a fixed admissible reference and the original [three-mixture sphere experiment](pair-to-list.md). Every target table $T$ is symmetric with positive finite integers off the diagonal. The minimum off-diagonal time tends to infinity. Drop the common squared-distance factor $4z^2$, where $z=\Phi^{-1}(2/3)$, and form the symmetric hollow matrix

```math
D_{ij}=1/T_{ij}\quad (i\ne j).
```

Write $u(D)$ for the least maximum relative entrywise change, off the diagonal, that makes $D$ a matrix of **squared** Euclidean distances.

## 1. Results

- **Relative realization.** The condition $u(D)\to0$ is necessary and sufficient for sphere tables in the [small-contrast class](inverse-table.md) to realize all prescribed binary times to relative error tending to zero. The candidate densities may be chosen continuous and zonal in $[1/2,3/2]$, with every pair at integrated absolute distance exactly $1/2$.
- **Exact integers in the interior.** Suppose for some fixed $0<\eta<1$ that every independent symmetric perturbation $D'_{ij}/D_{ij}\in[1-\eta,1+\eta]$ is still a squared Euclidean distance matrix, for every sufficiently late table. Then all the requested integers can be realized **exactly and simultaneously**, eventually, with the same guarantees on the maps.
- The relative claim allows arbitrarily disparate time scales and matrices approaching the boundary. The exact assertion uses the stated margin. It does not settle exact attainability on every degenerate face.

The margin holds, for example, if the centered Gram matrix on $\mathbf1^\perp$ has smallest eigenvalue at least $c\max D_{ij}$ for a fixed $c>0$. Indeed the operator norm of its change is at most $M\eta\max D_{ij}/2$. Regular simplices are one example. The times need not all be equal.

## 2. Constructing the layouts with all source distances fixed

Necessity in the relative statement follows from [binary calibration](inverse-table.md). The vectors $\sqrt{p_i}/z$ of the actual one-round report densities have squared distances equal to $D_{ij}(1+o(1))$. Here taking reciprocals preserves vanishing relative errors.

For sufficiency let $D'$ be a squared Euclidean fit with relative error tending to zero. For the exact assertion we will instead vary $D'$ over the entire box in Section 1. In either use take centered vectors $v_i$ of squared distances $s_{ij}^2=4z^2D'_{ij}$. The principal square root of the centered Gram matrix gives one continuous choice in $M$ coordinates, also at singular matrices. All the norms are at most $s_{\max}=\max s_{ij}\to0$. The layout may change from table to table.

Fix once and for all a zonal base $b$ very near 1 and bounded zonal directions $g_l$ with zero integral, whose scores are orthonormal under the true one-round observation law at $b$. The [visible-score construction](pair-to-list.md) produces $M$ such directions using two complementary ratios. The small nonzero coefficients of $b$ can be chosen so that the temporary maps

```math
b_i=b+\sum_l v_{il}g_l
```

all lie in $1\pm 1/(8M)$ eventually. Denote by $p(v)$ the temporary report density relative to the report law at $b$. It is a polynomial of degree at most nine in its finite coordinates with bounded coefficients, by conditioning the full nine-point likelihood on the observations. Its derivative at zero is a linear isometry $S$ into $L^2$ by choice of scores.

The Taylor estimate needed for close pairs is a **difference** estimate. In the uniform norm near zero,

```math
\sqrt{p(v_i)}-\sqrt{p(v_j)}
=\tfrac12 S(v_i-v_j)+O(s_{\max}s_{ij}).
```

This follows by bounding the derivative along the joining segment, since $p$ stays bounded away from zero. Separate remainders of order $s_{\max}^2$ would be insufficient for a very close pair. Consequently the temporary squared Hellinger distances are $s_{ij}^2(1+O(s_{\max}))/4$, and all pointwise square-root differences are $O(s_{ij})$.

Apply the continuous [sign walk on fine cells](fixed-separation.md) to all temporary maps. It makes every integrated absolute distance exactly $1/2$, retaining normalization, continuity and the allowed range. Relative to the same reference measure at $b$, each changed record density differs from its temporary version in $L^2$ by at most $C L^{-1/3}$ for $L$ height cells. All report densities are uniformly bounded above and away from zero for this fixed device. The square roots thus obey the same order of error. Take $L$ so large that this error is at most $s_{\min}^2$, using the minimum over the whole box when varying $D'$. The same walk and cell count work continuously throughout the box.

The final distances therefore satisfy

```math
h_{ij}^2=\tfrac14s_{ij}^2(1+O(s_{\max})),\qquad
\xi_{ij}=O(s_{ij}^3).
```

For the second bound the temporary cube integral is $O(s_{ij}^3)$ and the change of each root has cube integral at most a constant times its squared $L^2$ error, of order $s_{\min}^4$. Use $|x+y|^3\le4(|x|^3+|y|^3)$ and the lower bound on the densities. Thus $\lambda=O(s_{\max})\to0$. Section 3 of the [inverse proof](inverse-table.md) now gives actual times equal to $(1+O(s_{\max}))/D'_{ij}$. This proves relative realization.

## 3. Hitting every integer in an interior box

Write $D'_{ij}=(1+x_{ij})D_{ij}$ with $x$ in the symmetric edge box of radius $\eta$. Let $F_{ij}(x)$ be the best worst-state binary success for this pair at the **specified** time $T_{ij}$, minus $2/3$. The map is continuous because the lifts depend continuously on the parameters, and each finite product and optimal bounded reward are continuous in total variation.

Uniformly on the box, we have $T_{ij}h_{ij}^2=z^2(1+x_{ij})(1+O(s_{\max}))$. The normal estimate of [Section 3](inverse-table.md) therefore gives

```math
F_{ij}(x)=\Phi(z\sqrt{1+x_{ij}})-2/3+O(s_{\max}).
```

The signs are eventually strictly opposite on the two corresponding faces. Project $x-F(x)$ coordinatewise onto the box. Brouwer's fixed point theorem gives a fixed point, and the strict face signs exclude every boundary point. Hence $F(x)=0$ simultaneously. The argument also works for a shrinking box if its radius divided by $\sqrt{\max D_{ij}}$ tends to infinity and the radius stays bounded away from one.

Each pair consists of different positive continuous record densities with one-round likelihood ratio supported on an entire nontrivial interval. By [strict binary improvement](gaussian-100.md), at the preceding integer the best success is strictly below $2/3$. Thus the actual minimum is exactly the requested integer for every pair. This step would fail for some discrete experiments with success plateaus.

## 4. How to disprove a proposed layout

For any centered positive semidefinite matrix $X$ with $\langle |X|,D\rangle>0$, one has

```math
u(D)\ \ge\ \frac{\langle X,D\rangle_+}{\langle |X|,D\rangle}.
```

Here $X\mathbf1=0$, absolute values are entrywise and the inner product sums over all ordered pairs. Every squared Euclidean matrix $D'$ satisfies $\langle X,D'\rangle\le0$, as seen by centering and factoring its Gram matrix. Apply the relative box inequality. In fact the supremum of these certificates equals $u(D)$. For any smaller nonnegative box radius, separate its compact symmetric hollow-matrix box from the closed convex cone of squared Euclidean matrices. Orient the separating symmetric matrix to be nonpositive on the cone and strictly positive on the box. Change its diagonal to give zero row sums, which affects neither pairing. Testing on squared distances of arbitrary real scalars $w_i$ gives $-2 w^\top X w\le0$, hence $X$ is positive semidefinite. The infimum over the box is exactly the numerator before taking the positive part minus the radius times the denominator. This supplies a certificate larger than the proposed smaller radius. If the distance is zero every lower certificate is zero.

**Four names around a cycle.** [Finite-dimensional Lean verification](../lean/ObservationBounds/ObservationBounds/Cycle.lean). Ask for time $4m$ along each side and $m$ on each diagonal. Rescale $D$ so its sides have squared length 1 and its diagonals 4. Every three-name test fits a straight line. Yet $X=cc^\top$ with $c=(1,-1,1,-1)$ certifies $u(D)\ge1/3$. A square with squared sides $4/3$ and squared diagonals $8/3$ achieves this. No small-contrast family can approach these six target times to vanishing relative error as $m$ grows. This example uses conditional negative definiteness, not a failure of the triangle inequality.

The [exact checker](../checks/inverse_table.py) gives Gram columns or a separating vector for a rational table. It checks both certificates on the cycle. A separating vector need not be the optimal certificate on other inputs. A general nearest-distance solver is not included. The spherical existence proof supplies no practical upper bound on the number of height cells needed for a specified numerical tolerance.
