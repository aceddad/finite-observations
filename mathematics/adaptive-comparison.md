# A comparison bound independent of the number of adaptive queries

[中文导读](adaptive-zh.md) · [Rational checks](../checks/adaptive_queries.py) · [Related binary budgets](pair-profile.md)

**Written argument for independent review.** The finite sum for a pair in Section 4 has a [Lean verification](../lean/ObservationBounds/ObservationBounds/Tree.lean). We compare the optimal values of two systems of noisy questions about one hidden name. All errors below are absolute differences of rewards in $[0,1]$. The numerical constant is deliberately loose. The bound is useful as a uniform convergence statement.

## 1. Setting and bound

There are $M\ge2$ possible states. A finite tree describes the available queries. Each edge selects one query, and the node after an edge is determined by the history of **queries**. The policy chooses the next edge using the entire history, including reports. At each edge $a$ there are two experiments $P^a$ and $Q^a$, each with one law for each state. Conditional on the true state, history and selected query, the new observation in the respective system has that edge's prescribed law. The two systems may use different observation spaces. Use standard Borel observations and finite query and terminal decision sets. Randomization is allowed.

At a leaf the reward is a common function of state, query path and final decision. Early stopping, a pathwise budget and sums of rewards normalized to lie in $[0,1]$ can be encoded in this tree. The admissible paths and rewards do not depend directly on private reports. In particular, the hidden state is fixed and not a controlled state process.

For each edge separately, dominate all laws of one experiment by a common measure and put $a_i=\sqrt{p_i}$. Suppress the query index. Define

```math
h_{P,ij}^2=\int (a_i-a_j)^2,\qquad
\xi_{P,ij}=\int \frac{|a_i-a_j|^3}{a_i+a_j}.
```

Use $0/0=0$ throughout these definitions. These quantities do not depend on the dominating measure. The affinity is $1-h^2/2$. Think of $\xi/h^2$ as the mean relative contrast under the probability proportional to squared square-root differences. A small $h$ alone need not imply a small ratio.

Define $D_{ij}=h_{P,ij}^2+h_{Q,ij}^2$ at each edge and take the following maxima over all edges and pairs.

```math
\rho=\max\frac{|h_{P,ij}^2-h_{Q,ij}^2|}{D_{ij}},
\qquad
\tau=\max\frac{\xi_{P,ij}+\xi_{Q,ij}}{D_{ij}} .
```

**Comparison theorem.** For every common prior, the optimal expected rewards satisfy

```math
|V_P-V_Q|\ \le\ \min\left(1,\ 17M\left(\sqrt\rho+\tau^{1/3}\right)\right).
```

The same estimate holds for the two optimal worst-state rewards. There is no factor for the depth, number of actions or number of terminal decisions. The comparison allows separate optimal policies in the two systems. It does not say that either policy can read the other system's observations directly.

If every query is prescribed in advance, the same bound applies to the **two-way simulation distance** of the resulting product experiments, with total variation normalized as the supremum over events. In this case kernels can depend on the entire prescribed design and horizon.

## 2. Smoothing the continuation value

For nonnegative weights $w$, every optimal continuation value $F(w)$ is a supremum of linear functions with coefficients in $[0,1]$. The coefficients are state-wise rewards of a policy. Thus $F$ is homogeneous of degree one, convex, coordinatewise nondecreasing and 1-Lipschitz in the sum norm. For a leaf it is a finite maximum. At a non-leaf $h$,

```math
F_h^P(w)=\max_a P^a F_{ha}^P(w),\qquad
P^a F(w)=\int F((w_i p_i^a)_i).
```

The integrals use the dominating measure for the query. Induction gives continuous values and measurable optimizers by breaking the finite ties in a fixed order. The weights need not be normalized.

For $0<\eta\le1$, independent standard normal $Z_i$ and $g_i=\exp(\eta Z_i-\eta^2/2)$ put

```math
G(w)=S_\eta F(w)=\mathbb E F((w_i g_i)_i).
```

Then $0\le G(w)-F(w)\le(\eta/2)\sum w_i$. The lower bound is Jensen. For the upper bound, interpret the factors as likelihood ratios of a tag with distribution $N(\eta e_i,I)$ in state $i$ relative to $N(0,I)$. A policy given an independent null tag cannot improve the optimum. Replacing that tag by the informative one changes any payoff by at most its total variation $2\Phi(\eta/2)-1\le\eta/2$ in each state.

Two facts are crucial.

1. $G_h^Q=S_\eta F_h^Q$ satisfies $G_h^Q\ge Q^a G_{ha}^Q$ for **every** available $a$. Integration commutes with the tag and the expectation of the maximum dominates each expectation. We pay for the smoothing only at the root.
2. On a positive face of the orthant, for active indices,

```math
0\le G_i\le1,\qquad
|w_iw_jG_{ij}|\le\eta^{-1}\min(w_i,w_j),\qquad
|w_iw_jw_lG_{ijl}|\le3\eta^{-2}\min(w_i,w_j,w_l).
```

Here subscripts on $G$ denote derivatives, including repeated indices. Restrict first to the face, so zero coordinates never require derivatives. Indeed $G_i$ in log-weight coordinates is a Gaussian convolution of the bounded derivative $F_i$ with variance $\eta^2 I$ and a translated mean, because the factor $g_i$ tilts the normal by $\eta e_i$. Lipschitz continuity justifies the first differentiation almost everywhere followed by integration. The first two derivatives of the convolution in log coordinates are bounded by $1/\eta$ and $2/\eta^2$ by differentiating the Gaussian density. Converting back gives $|w_jw_l G_{ijl}|\le 2/\eta^2+1/\eta$. Symmetry of the indices gives the minimum. The same argument on every face handles priors with zeros.

## 3. One step, including singular observations

Take a maximizing weight $w_b$ and abbreviate $c=a_b$ and $r_i=|a_i-c|$. If all weights are zero there is nothing to prove. Set $s_i=\min(1,r_i/c)$ with value 1 when $c=0<r_i$ and 0 when both are zero. Then

```math
\int s_i r_i^2\le3\xi_{P,ib}.
```

Indeed $a_i+c\le 2c+r_i$. Clip the square roots at $2c$. For $c>0$ put $u_i=\min(a_i,2c)^2/c^2-1$ and set $u_i=0$ elsewhere. Write $y_i=c u_i$ and $t_i=2(a_i-c)$. Directly,

```math
|y_i|\le3r_i,\quad |y_i-t_i|\le2s_i r_i,\quad
|u_i|\le3s_i.
```

For $a_i\le2c$ the difference $y_i-t_i$ is $r_i^2/c$ when $c>0$. In the clipped range use $r_i>c$. The missing mass is at most $4\int s_i r_i^2$ because clipping changes only $a_i>2c$. This includes points where the pivot law vanishes. Consequently, with expectation under $P_b$,

```math
\begin{aligned}
|P G(w)-\mathbb E_b G((w_i(1+u_i))_i)|
   &\le12\sum_i w_i\xi_{P,ib},\\
|\mathbb E_b u_i|&\le12\xi_{P,ib},\\
\mathbb E_b |u_i|^3&\le81\xi_{P,ib},\\
|\mathbb E_b u_i u_j-C_{P,ij}|&\le30(\xi_{P,ib}+\xi_{P,jb}),\\
C_{P,ij}&=\int t_i t_j
=2(h_{P,ib}^2+h_{P,jb}^2-h_{P,ij}^2).
\end{aligned}
```

The first line uses homogeneity and Lipschitz continuity. For the last estimate, $|y_i y_j-t_i t_j|\le(6s_i+4s_j)r_i r_j$. The larger $r$ has the larger $s$, so the integrand is at most $10(s_i r_i^2+s_j r_j^2)$.

Taylor expand $G$ from $w$ to $(w_i(1+u_i))_i$. At interpolation parameter $v<1$ every active coordinate is at least $(1-v)w_i$. In the third derivative bound cancel one factor $1+v u_i$ by using that index in the minimum, and similarly for either other index. This bounds the absolute contribution of a triple to the third directional derivative by

```math
\frac{3}{\eta^2(1-v)^2}
\min(w_i,w_j,w_l)\,|u_i u_j u_l|.
```

The product after the fraction is at most $(w_i|u_i|^3+w_j|u_j|^3+w_l|u_l|^3)/3$. The integral remainder has weight $(1-v)^2/2$. One may first stop short of one and pass to the limit by continuity and domination. The total third-order error is at most $(3/2)81 M^2\eta^{-2}\sum_i w_i\xi_{P,ib}$.

The second-order substitution costs at most $30M\eta^{-1}\sum_i w_i\xi_{P,ib}$. Combining the clipping and first-order costs gives

```math
\left|P G(w)-G(w)-\tfrac12\sum_{ij}w_iw_jG_{ij}(w) C_{P,ij}\right|
\le176 M^2\eta^{-2}\sum_i w_i\xi_{P,ib}.
```

The same expansion for $Q$ uses the **same** pivot, determined by the weights. By the triangle inequality in the square-root embedding, $D_{ij}\le2(D_{ib}+D_{jb})$. Hence $|C_{P,ij}-C_{Q,ij}|\le6\rho(D_{ib}+D_{jb})$. Using the Hessian estimate once more,

```math
|P G(w)-Q G(w)|\le
\left(6M\rho/\eta+176 M^2\tau/\eta^2\right)
\sum_i w_i D_{ib}.
```

## 4. Why the errors do not accumulate with depth

It suffices to treat $\rho\le 1/2$, since otherwise the comparison is trivial. Follow a $P$ policy, taking each dominating measure to be a probability, for instance the equally weighted mixture on its edge. Use the resulting reference law of histories. Start at $w=\pi$, and after a query update to $w'_i=w_i p_i$ for that edge. If needed, pad stopped paths with null queries. Conditional on the past and the chosen edge,

```math
\mathbb E[\sqrt{w'_i w'_j}\mid\mathrm{past},a]
=\sqrt{w_i w_j}(1-h_{P,ij}^2/2).
```

Since $h_{P,ij}^2\ge D_{ij}/4$, the expected decrease of this nonnegative process pays at least $\sqrt{w_i w_j}D_{ij}/8$. As $w_b$ is maximal, $w_i\le\sqrt{w_i w_b}$. The term $i=b$ costs zero. Summing over the tree under this reference law gives

```math
\mathbb E\sum_{\mathrm{steps}}\sum_i w_iD_{ib}
\le8\sum_{i\ne j}\sqrt{\pi_i\pi_j}
\le8(M-1).
```

In particular, the identity is conditional and holds under a policy that changes the next query in response to its reports. It does not require the observations along a realized path to have independent conditional laws given the completed path.

At each step apply Section 3 to $G_{ha}^Q$. Its conditional expected value after this $P$ query is at most $G_h^Q(w)$ plus the one-step error, by Section 2. At leaves $G_h^Q$ dominates the common terminal value. Telescoping along an optimal $P$ policy and removing the root tag yields

```math
V_P-V_Q\le \eta/2+48 M^2\rho/\eta+1408 M^3\tau/\eta^2 .
```

Exchange $P,Q$ for the other direction. Put $x=M(\sqrt\rho+\tau^{1/3})$. If $0<16x\le1$, take $\eta=16x$. The three terms are at most $8x,3x,5.5x$. For larger $x$ use the trivial unit bound and at zero send $\eta$ to zero. This proves the estimate.

## 5. What the bound transfers

For a given reward, close the convex set of vectors of state-wise performances achievable by randomized policies. Maximizing the minimum coordinate is the same as minimizing the optimal prior-weighted reward over priors, by finite-dimensional separation. Thus the worst-state comparison follows. The estimate is uniform over rewards, not just the reward for identifying a name.

For a fixed nonadaptive design, write $\epsilon$ for the bound. Here is the extra argument giving simulation in total variation. Quantize the target experiment $Q$ to a finite partition, writing $q_{ij}$ for the chance of cell $j$ under state $i$. From $P$ one can simulate these cell probabilities to maximum row total variation at most $\epsilon$ plus any positive tolerance. Otherwise separate the matrix $q$ from the closure of the matrices attainable by randomization of $P$ plus the ball of row-wise total variation radius $\epsilon$ in the zero-row-sum subspace. If $H$ separates, the support function of that ball equals $\epsilon\sum_i(\max_j H_{ij}-\min_j H_{ij})$. Subtract each row minimum, take the row ranges as prior weights normalized by their sum, and normalize each nonconstant row to a reward in $[0,1]$. Constant rows have zero prior. In $Q$ one can simply report the cell, so separation contradicts the Bayes bound.

For arbitrarily accurate finite partitions, take the densities of the finitely many target laws relative to their uniform mixture. They are bounded by $M$. Partition simultaneously by narrow intervals of each density. Resampling within a reported cell from the mixture produces conditional averages of these densities, with vanishing total variation error. Null cells can be assigned an arbitrary fixed law. This gives one direction and exchanging the experiments gives the other. For a single simulator that handles all adaptively chosen queries, a further [mixed-tester argument](causal-simulation.md) is needed.

## 6. Checks, literature and limits

The [exact script](../checks/adaptive_queries.py) optimizes a three-state tree in both directions, compares it with every nonadaptive query allocation, and checks that every pair's initial affinity mass equals the remaining mass plus the expected decrements. The check includes varying query choices. It does not prove a Taylor bound or a limit theorem.

The decision interpretation of total variation simulation is classical. See [Mariucci, Theorem 2.7](https://arxiv.org/pdf/1605.03301#page=5) for the randomization criterion. For weak-signal and limit-experiment approaches to adaptive sampling, compare [Kuang and Wager](https://arxiv.org/abs/2101.09855), [Hirano and Porter](https://arxiv.org/abs/2302.03117) and [Adusumilli](https://arxiv.org/abs/2601.00739). The comparison above works directly with a finite tree and finite hidden state space. Its proof uses a smoothed continuation value and the cumulative decrease of square-root likelihood products. We have not established priority for this form of the estimate.

Points to audit first are the clipping when the pivot assigns zero probability, the cancellation at a vanishing weight in the third derivative, and the direction of the inequality after smoothing a maximum. The estimate can be vacuous even on modest examples. Neither the dependence on $M$ nor the exponents are claimed optimal.
