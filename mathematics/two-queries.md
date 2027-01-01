# The value of choosing the second question after the first answer

[中文例子](two-queries-zh.md) · [Lean 4 proofs](../lean/TwoQueries/README.md) · [Exact enumeration](../checks/two_queries.py) · [Online simulation](causal-erasure.md)

## 1. A sharp curve

The hidden state is 0 or 1 with equal prior. The first report has laws $p,q$ on a finite set $I$. A second query $a$ is selected from a known finite menu. In the two states its laws are $P_a,Q_a$ on a finite set $Y$. Conditional on the state and the query, this second draw is fresh and its law does not depend on the first report. Both reports and the query identity are retained for the final decision. Different finite output alphabets may be padded with zeros.

A fixed plan chooses its query before seeing the first report. A contingent plan sees the first report before choosing. Both can decide freely after the two reports. Randomization cannot improve the optimum under the given prior, by conditioning on all independent random seeds.

Write $F$ for optimal fixed success, $G$ for optimal contingent success and $R=2(1-F)$. Then

```math
G\le 1-\frac{R^2}{1+R},\qquad
G-F\le\frac{R(1-R)}{2(1+R)}
\le \frac{3-2\sqrt2}{2}.
```

For **each** $R\in[0,1]$ a binary first report and two binary follow-ups attain the first two bounds. The last bound is attained at $R=\sqrt2-1$. This includes arbitrary finite first reports, not just a bit. The [Lean statement](../lean/TwoQueries/TwoQueries/Model.lean) accepts even a lower bound $R$ on every fixed plan's total error. The [sharpness module](../lean/TwoQueries/TwoQueries/Sharp.lean) gives a direct optimal-score comparison and a witness at the peak.

If the first query can also be selected before play, freeze the first query of an optimal contingent plan. The best fixed plan may also select that first query, so the same upper curve remains valid by monotonicity in $F$. The attaining example uses different menus at the two stages.

## 2. Reuse one branch as a fixed plan

The sum of the two conditional errors of a Bayes decision on a fixed pair of laws is the sum of their pointwise minima. For a plan $a(i)$ put

```math
E(a)=\sum_{i,j}\min(p_i P_{a(i)}(j),q_i Q_{a(i)}(j)).
```

Thus $R$ is the minimum of $E$ over constant plans and $A=2(1-G)$ is the minimum over all plans. We prove $A\ge 2R^2/(1+R)$.

Fix a plan with optimal final decisions. For each first reply $i$, take the decision rule that the plan uses on the second report in this branch. Let $d_i$ be its error in state 0 and $e_i$ its error in state 1, conditional on using this query. Its contribution is $p_i d_i+q_i e_i$. It is permissible to run that same query and rule after any **other** first reply $j$, or to ignore the second report and make the better constant guess. For any one such pair $(d,e)$ we therefore have

```math
R\le\sum_j\min(m_j,p_jd+q_je),\qquad
m_j=\min(p_j,q_j).
\qquad (1)
```

The sum is at least the optimal error of the fixed query in question. This is the only experiment-specific step needed for the upper bound. It would fail for a second observation whose conditional law could secretly depend on the first answer as well as the query and state.

## 3. Keep the two excesses separate

Work first with $0<R<1$. Let

```math
b=(1-R)/R,\quad x_j=p_j-m_j,\quad y_j=q_j-m_j,\quad
u_j=\min(x_j,bm_j),\quad v_j=\min(y_j,bm_j).
```

Set $L=\sum_jm_j$, $U=\sum_j u_j$, $V=\sum_jv_j$. Then $L\ge R$, $\sum_jx_j=\sum_jy_j=1-L$ and $U+V\le bL$ since at most one excess is positive at each answer. For a fixed pair in (1) put $w=d+e$. Equation (1) implies $w\ge R$, so $w(1+b)\ge1$.

Each summand in (1) is at most $(m_j+u_j+v_j)w$. If an excess was clipped this upper bound already covers $m_j$, and otherwise it covers $p_jd+q_je$. We can instead keep the full $x_jd$ and use $(m_j+v_j)w+x_jd$ as upper bound, or use the reverse choice. Summing,

```math
R\le (L+U+V)w,\qquad
R\le (L+V)w+(1-L)d,\qquad
R\le (L+U)w+(1-L)e.
```

Since $bL\ge1-L$, this proves

```math
w\ge\frac{R}{L+U+V},\quad
w+bd\ge\frac{R}{L+V},\quad
w+be\ge\frac{R}{L+U}.
\qquad (2)
```

Return now to the actual branch $i$. The following linear combination of (2) uses three nonnegative weights. In the first inequality the only lost terms are $b(x_i-u_i)d_i+b(y_i-v_i)e_i$.

```math
\begin{aligned}
b(p_i d_i+q_i e_i)
&\ge (bm_i-u_i-v_i)w_i + u_i(w_i+bd_i)+v_i(w_i+be_i)\\
&\ge R\left(\frac{bm_i-u_i-v_i}{L+U+V}
             +\frac{u_i}{L+V}+\frac{v_i}{L+U}\right).
\end{aligned}
```

Summing and writing $W=U+V$ gives

```math
\frac{b A}{R}\ge
\frac{bL-W}{L+W}+\frac{U}{L+V}+\frac{V}{L+U}
\ge\frac{bL-W}{L+W}+\frac{2W}{2L+W}
\ge\frac{2b}{b+2}.
```

For the middle inequality the difference is

```math
\frac{(U-V)^2(L+W)}{(L+U)(L+V)(2L+W)} .
```

For the last it is

```math
\frac{(bL-W)(bW+2(bL-W))}{(b+2)(L+W)(2L+W)} .
```

Both are nonnegative. This gives the claimed bound. The case $R=0$ is immediate. At $R=1$ apply the bound with every smaller positive lower bound on the fixed error and approach one. The [formal proof](../lean/TwoQueries/TwoQueries/Model.lean) instead derives a contradiction at an explicit intermediate value. The peak follows from

```math
\frac{3-2\sqrt2}{2}-\frac{R(1-R)}{2(1+R)}
=\frac{(R+1-\sqrt2)^2}{2(1+R)}.
```

## 4. Attainment

The first report names the truth with probability $1/(1+R)$ and otherwise names the other state. The second query names a state to check. It gives a hit with probability $1-R$ when correct and never otherwise.

For either fixed query, the first report naming the checked state contributes $R/(1+R)$ to the sum of errors and the other report contributes $R^2/(1+R)$. Their sum is $R$. Checking the name **opposite** to the first report makes both contributions $R^2/(1+R)$. Equivalently, trust the first report unless the check fires. The strategy fails just when the initial report was incorrect and the check missed. This attains the curve, including the endpoints.

## 5. Rigidity at equality

This section is a written argument beyond the Lean scope. Suppose $0<R<1$ and the curve is attained. Discard zero-probability replies. All inequalities in Section 3 for an optimal plan are equalities. The two displayed residuals force

```math
U=V=bL/2>0,\qquad
u_i+v_i=b m_i\quad\text{at every reply}.
```

For a branch with $p_i>q_i>0$, we have $u_i=b m_i>0$. Equality in its term of (2) implies $w_i+bd_i=R/(L+V)$. Since $b(L+V)>1-L$, the preceding upper estimate for $R$ forces $d_i=0$. Thus $w_i=e_i=R/(L+V)$.

Reuse this test after every first report. In the estimate

```math
R\le\sum_j\min(m_j,q_jw_i)\le
\sum_j(m_j+v_j)w_i=(L+V)w_i=R
```

take a branch with $v_j>0$, which exists. Then $m_j+v_j=(1+b)m_j=m_j/R$. Equality requires $w_i\le R$. As $w_i\ge R$, we have $w_i=R$ and $L+V=1$. By symmetry $L+U=1$. Now $U=\sum x_j$ and $V=\sum y_j$, so no excess was lost to clipping. Every positive-probability first response has likelihood ratio $1/R$ or $R$, including the exclusion of reports unique to one state. The total probabilities on the two classes are fixed by normalization. Within either class the conditional distribution is independent of the state. The first experiment is therefore equivalent by randomization to the noisy binary name in Section 4.

For the query used on a state-0-favoring branch, let $P,Q$ denote its second-report laws. We proved $d=0,e=R$. Its fixed-query optimum must also equal $R$ by (1), and all the pointwise comparisons of optimal branch risk with reused risk must be equalities. In the opposite first class $p_j=R q_j$, so equality gives $\sum_y\min(RP(y),Q(y))=R$. Hence $Q\ge RP$ pointwise. On the set where the chosen test declares 0, $P$ has mass 1 and $Q$ has mass $R$. Thus $Q=RP+(1-R)H$ for a law $H$ supported off that set. This is exactly a one-sided check for state 1, up to extra state-independent randomness conditional on its answer. The same reasoning with states reversed gives the other check.

Conversely, these two checks and the noisy name attain the bound whenever no other menu option improves the fixed error below $R$. Unused queries need not have this structure. The characterization concerns experiments up to mutual randomization, not their literal number or names of messages.

For an estimate when the optimum is only approached, see the [linear stability argument](two-stability.md). Its key additional finite residual inequality has a Lean proof.

## 6. Consequences for online simulation and limits of the claim

In the [paper-slip model](causal-erasure.md), assume that an erasure source of probability $r$ can simulate every preannounced second query exactly. This is equivalent to $R\ge r$. Its optimal online simulation error against all clients is $(r-A)_+/2$, since the client's least common mass is exactly the contingent plan's minimal overlap $A$. As $2R^2/(1+R)$ is increasing on $[0,1]$, the largest possible online error is

```math
\frac{r(1-r)}{2(1+r)}.
```

Equality follows from Section 4 with $R=r$. In particular the earlier value $1/12$ at $r=1/3$ was already extremal for that specified erasure rate. This corollary uses the separate written argument about causal flows.

Adaptive improvement is an established phenomenon. Compare the two-call classical examples of [Harrow, Hassidim, Leung and Watrous, Section 5](https://arxiv.org/pdf/0909.0256#page=7). They allow reuse of a common input menu, so the distinction in Section 1 matters. For a different regime with many sensors and error exponents, see [Tay](https://arxiv.org/abs/1108.6121). These comparisons do not establish priority for the finite curve. The theorem assumes an equal prior and fresh second observations. It does not resolve an arbitrary number of rounds or a larger state space.

For unequal priors see [the two-reply formula and its three-reply counterexample](two-prior.md).

The [integer script](../checks/two_queries.py) checks the sharp family at 101 points and 714,825 finite two-query menus across four grids. The first two numbers in each grid are the alphabet size and probability denominator of the first report. The last two give the corresponding data for each of two follow-ups. The enumeration removes exchange of the state rows of the first report, retaining **all** second menus, and removes order of the two follow-ups. There are 283 interior equalities in this enumeration. All satisfy the likelihood-ratio and one-sided conditions. These counts are not counts of inequivalent experiments.
