# How far can top-r performance move when all small subexperiments agree?

[中文示例](top-r-zh.md) · [Exact finite solver](../checks/top_r.py) · [Link to the sphere](proper-subsets.md)

**Written result.** For any number of candidates, the set of possible differences between optimal top-list success curves can be described by a one-dimensional moment problem. This includes arbitrary observation spaces. Finite symmetric random lists suffice to attain the entire set of differences.

## 1. What is compared

There are $M$ labels. An experiment is a collection of laws $P_i$ on one measurable space. The observer knows these laws. Two experiments agree through order $k$ if on every subset of at most $k$ labels each experiment can be generated from the other by a randomization independent of the true label. Different subsets may use different randomizations.

Fix the same prior $\pi$ in the two experiments. Let $V_r(P,\pi)$ be the largest probability of including the truth in a list of $r$ distinct labels after one observation. Here $r$ is the allowed output length, **not** the restriction size $k$. One observation could itself be a whole fixed batch. Set $V_0=0$, $V_M=1$. Write

```math
f_r(s)=\min(1,r/s),\qquad s=1,\ldots,M.
```

**Profile theorem.** As the experiments and their common prior vary subject to agreement through order $k$, the possible vectors $(V_r(P,\pi)-V_r(Q,\pi))_{r=1}^M$ are exactly

```math
\left(\sum_{s=1}^M(\mu_s-\nu_s) f_r(s)\right)_{r=1}^M ,
\qquad
\sum_s \mu_s s^j=\sum_s\nu_s s^j
\quad (0\le j< k),
```

where $\mu,\nu$ are probabilities on the integer grid $1,\ldots,M$. Every such vector can be realized with the **uniform** prior. The direct implication works for any fixed prior. The converse is not a claim about prescribing a nonuniform prior in advance.

In particular for each $r$ the largest absolute gap is

```math
2\min_{\deg p\le k-1}\ \max_{1\le s\le M}|f_r(s)-p(s)|.
```

The same scalar supremum holds for the difference between the two optimal worst-case success probabilities, with randomized rules. The entire-profile statement uses a common prior. Changing to a separate worst prior for each $r$ need not preserve the argument about joint differences.

## 2. Reduction by thresholding

Choose a common dominating finite measure for the laws of one experiment. Write $w_i(x)$ for the density of $\pi_iP_i$. For each nonempty subset $S$, integrate the indicator of

```math
S=\{i:w_i(x)>t\}
```

over observations $x$ and levels $t>0$. Denote the resulting mass by $a_S$. For each $i$, $\sum_{S\ni i}a_S=\pi_i$. Thus $\mu_s=s\sum_{|S|=s}a_S$ is a probability. The sum of the $r$ largest scores at $x$ is the integral over $t$ of $\min(r,|S|)$. Consequently $V_r=\sum_s\mu_s f_r(s)$.

For any nonempty label subset $B$, write $H(B)=\int\min_{i\in B} w_i$. It is the minimum probability of correctly naming the truth when required to guess one label in $B$, with the prior on $B$ left unnormalized. Therefore it is preserved under two-way simulation on $B$. This remains true for zero prior mass. Summing over $j$-subsets gives

```math
\sum_{s=1}^M \mu_s \binom{s-1}{j-1}
=j\sum_{|B|=j}H(B).
```

Indeed both sides count each $a_S$ with coefficient $j\binom{|S|}{j}$. The polynomials on the left for $j=1,\ldots,k$ form a basis through degree $k-1$. This proves necessity.

**Approximate restrictions.** If both simulation errors on every relevant subset are at most $\epsilon$ in total variation, each $H(B)$ changes by at most $\epsilon\pi(B)$. Thus the difference in each displayed moment, divided by $\binom{M-1}{j-1}$, is at most $j\epsilon$. For fixed $M,k$, any subsequential limit of the two curves satisfies the exact moment constraints.

## 3. Converse by random lists

Given $\mu$, choose size $s$ with that law, then return a uniformly random $s$-subset containing the true label. For uniform prior the true label conditional on the returned subset is uniform on it. Thus $V_r=\sum_s\mu_s f_r(s)$, simultaneously in $r$. Symmetric tie-breaking gives the same success separately for every truth.

Suppose a subset of $b\le k$ possible labels is announced. The probability, at size $s$, of a specified intersection of size $t$ containing the truth is

```math
\frac{\binom{M-b}{s-t}}{\binom{M-1}{s-1}}
=\frac{(s-1)_{t-1}(M-s)_{b-t}}{(M-1)_{b-1}},
```

where subscripts denote falling factorials and impossible choices contribute zero. Intersections missing the truth have probability zero. This is a polynomial in $s$ of degree at most $b-1$. Matching moments ensure exactly the same restricted-report law. Given that intersection, the distribution of the rest of the original report is independent of which member of the intersection is true. Resample the missing part using the desired instrument's conditional rule. This establishes matching of the **experiments**, not just matching of the particular scores.

## 4. Exact scalar optimization

For any polynomial of degree less than $k$, subtract it inside the expectation difference and use the triangle inequality. Conversely the distance in the supremum norm from $f_r$ to the polynomial subspace has a norm-one dual witness annihilating that subspace whenever the distance is positive. This is finite-dimensional separation. Its positive and negative parts each have mass $1/2$ because constants are annihilated. Doubling them supplies the two probabilities, proving the formula. If the distance is zero, use identical probabilities.

For a randomized worst-case decision, optimal success is the infimum over priors of optimal average success. One proof takes the closure of the convex set of achievable success vectors in $[0,1]^M$ and separates it from the open upper orthant above the minimax level. The separating weights are nonnegative and may be normalized to a prior. Taking the difference between two minima gives the same upper bound. The symmetric list construction attains it.

The [solver](../checks/top_r.py) uses an alternating set of $k+1$ grid points $s_i$ with signed weights $w_i=1/\prod_{j\ne i}(s_i-s_j)$. Lagrange interpolation gives zero moments through degree $k-1$. On this set subtract an alternating residual of signed size $\sum w_i f_r(s_i)/\sum |w_i|$ so that the interpolation polynomial has degree less than $k$. If an outside point has larger absolute error, insert it and discard a point to keep alternation. The signed average of the old residual at the new points then strictly improves the lower bound. There are finitely many sets. At termination the polynomial and the pair of list-size laws certify the same value. The solver compares rational numbers throughout. It is intended for moderate integer grids.

## 5. Two exact consequences

### Only pairs have to match

Now the only nontrivial moment is the mean of $s$. For $r=1$, the largest gap at a given mean is the difference between the line joining $(1,1)$ and $(M,1/M)$ and the lower convex polygon through the grid points $(s,1/s)$. Maximizing at an integer yields

```math
\max_{1\le s\le M}\frac{(s-1)(M-s)}{Ms}.
```

At $M=100$ the maximizing $s$ is 10. One instrument reports the truth with probability $10/11$ and all names otherwise. The other reports a random list of ten containing the truth. Their optimal top-one success probabilities are $91/100$ and $1/10$. Their expected ranks under optimal ordering are both $11/2$. For top ten the second is perfect and the first succeeds with probability $101/110$.

The mean-rank statement is general. For any common prior and matching binary restrictions, the sum of the optimal top-$r$ success probabilities over $r=1,\ldots,M-1$ is the same, since $\sum_{r=1}^{M-1} f_r(s)=M-(s+1)/2$. One optimal ordering of the scores realizes all the list lengths at once.

### All proper subsets match

If $k=M-1$, the nullspace of the moment constraints is one-dimensional. Thus, writing $d_r=V_r(P,\pi)-V_r(Q,\pi)$,

```math
d_r=(-1)^{r-1}\binom{M-2}{r-1}d_1,\qquad
|d_r|\le\frac{\binom{M-2}{r-1}}{M2^{M-2}},
\qquad 1\le r<M.
```

Indeed the signed size mass must be proportional to $(-1)^{s-1}\binom{M-1}{s-1}$. The positive and negative masses of this vector both equal $2^{M-2}$. Multiply by $f_r(s)$, use $\binom{M-1}{s-1}/s=\binom Ms/M$ and sum $\min(s,r)$ by levels to obtain the formula. Both signs and all scalar magnitudes up to the upper bound can be attained by symmetric list instruments, by mixing the two extremal size laws with the same common law.

**Application to the two sphere lists.** In the [limiting experiments](proper-subsets.md), at every fixed positive finite time the odd list has strictly greater optimal top-one success. All proper restrictions match and each limit is symmetric in the labels. It follows that the odd list wins for every odd output length below $M$, and the even list wins for every even length below $M$, also in the worst-case criterion. For fixed $M$ the same strict signs eventually hold in the corresponding finite experiments at that time. For this last step use the smooth Gaussian limit conditional on the count and the marks, just as for top one, and sum the largest $r$ weighted likelihoods instead of taking only the largest one. Positive Gaussian separation rules out ties in the limit. This consequence is conditional on the written spherical realization and calibration argument. The universal upper bound can be tiny as $M$ grows. The 81-point example only requires agreement on pairs.

## 6. Precedents and scope

Pinelis, [Theorem 3 and Proposition 4](https://arxiv.org/pdf/1712.00812#page=3), gives sharp bounds for Bayes top-one error in terms of the total pairwise variation of the prior-weighted laws. In his notation that variation sum is $M-\mathbb E_\mu s$, by summing differences of threshold indicators. The pairwise top-one envelope above agrees with these existing bounds. Its 100-label value is an illustration, not a new misclassification bound.

For the general method of matching moments and optimizing a uniform polynomial approximation, compare Wu and Yang, [the dual polynomial approximation problem](https://arxiv.org/pdf/1504.01227#page=21). The earlier [Y78](../topics/Y78.md) treats a signed binary target on list experiments. Here the threshold construction applies to arbitrary experiments with a common prior, records the whole list-success curve and uses a single integer size coordinate. The [finite solver](../checks/top_r.py) validates certificates on specified grids. This argument is not covered by the Lean proof of the finite alternating maximum.
