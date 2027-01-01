# Near-maximal two-query gains force the experiment to be nearly canonical

[中文导读](two-stability-zh.md) · [Two-query theorem](two-queries.md) · [Lean residual](../lean/TwoQueries/TwoQueries/Stability.lean) · [Exact checks](../checks/two_stability.py)

Keep the finite, equal-prior, conditionally fresh model of the [sharp curve](two-queries.md). The first report is fixed. Let $R\in(0,1)$ be the sum of errors of the best fixed plan, $A$ that of a given adaptive plan using optimal terminal decisions, and

```math
\epsilon=A-\frac{2R^2}{1+R}.
```

This is twice the shortfall in success from the sharp curve. A nonoptimal terminal decision can always be replaced by an optimal one, only decreasing this shortfall.

**Stability statement.** At fixed $R$, if $\epsilon$ is small, the first experiment is within $O_R(\epsilon)$ in two-way simulation distance of the binary name that is correct with probability $1/(1+R)$. The menu contains a check for each side within $O_R(\epsilon)$ of revealing that side with probability $1-R$ and never falsely confirming it. A separate pair of randomizations is allowed for each comparison. The constants do not depend on the alphabet sizes or menu length. They can be chosen uniformly when $R$ stays in a compact subinterval of $(0,1)$. Linear order cannot be improved in general.

The quantitative statement applies to the existence of two suitable follow-ups. Other menu items can be arbitrary provided the two performance constraints remain true. We first give a finite certificate, then translate it into a statistical statement.

## 1. Three losses in the sharp bound

Use the notation of the [proof of the curve](two-queries.md). In particular $p,q$ are first-report laws, $b=(1-R)/R$, $m_i=\min(p_i,q_i)$, $x_i=p_i-m_i$, $y_i=q_i-m_i$, $u_i=\min(x_i,bm_i)$, $v_i=\min(y_i,bm_i)$. Denote sums of $m,u,v$ by $L,U,V$. Put

```math
W=U+V,\qquad C=bL-W,\qquad
D=\sum_i\left||p_i-q_i|-b m_i\right|
=C+(1-L-U)+(1-L-V).
```

Each of the three terms on the right is nonnegative. Indeed $C$ counts the shortages relative to $b m_i$ while the other two count the two directions of excess. The key estimate is

```math
RUV(2-2L-U-V)\le R W C + b\epsilon .
\qquad (1)
```

This inequality, before division by any of $U,V$, is [`menu_stability`](../lean/TwoQueries/TwoQueries/Stability.lean). It applies to every contingent plan under the stated fixed-query lower bound.

The two scalar squares in the proof of the curve additionally imply

```math
C\le\frac{4(b+2)}{R^2\min(b,2)}\epsilon,\qquad
(U-V)^2\le 2b\epsilon/R.
\qquad (2)
```

Indeed each displayed residual there is at most $b\epsilon/R$. For the first use $bW+2C\ge bL\min(b,2)$ and $(L+W)(2L+W)\le4$. For the second use $L+U,L+V\le1$ and $(2L+W)/(L+W)\le2$.

Since $W=bL-C\ge1-R-C$, both $U,V$ exceed or equal $k=(1-R)/4$ once the upper bound on $C$ and the upper bound on $|U-V|$ in (2) are each at most $k$. In that range (1) gives

```math
D\le C(1+2/k)+\frac{b\epsilon}{Rk^2}.
\qquad (3)
```

One can instead use the actual measured $U,V$ in (1) when positive. The quadratic balance estimate in (2) by itself would only control the difference of the clipped masses at square-root order. What makes (3) linear is the extra inequality (1).

## 2. Proof of the extra inequality

Fix any one branch's terminal binary test, write its two errors as $d,f$, its sum as $w=d+f$ and set $P=L+V$. As in the reuse argument, $w\ge R$ and $R\le P w+(1-L)d$. Write

```math
E=w+bd-R/P.
```

Then $bVd\le PE$ because $1-L\le bL$. Another bound comes from the loss on the opposite side. At each first report set $c_j=bm_j-u_j-v_j$. We have

```math
v_j((1+b)w-1)-c_j\le
b\left((m_j+v_j)w+x_j d-\min(m_j,p_j d+q_j f)\right).
```

If $v_j=0$ the left side is nonpositive and the right side nonnegative by the original clipping estimate. If $v_j>0$, then $u_j=x_j=0$ and substituting the upper bound $m_j$ for the minimum reduces the claim to $v_j w\le b m_j w$.

Sum over $j$. The sum of the minima is at least $R$. Since $1+b=1/R$,

```math
V(w-R)\le R(C+bPE).
```

Now $R(1-P)\le P(w-R)+(1-L)d$. Multiply by $V$, use the two estimates just proved and $1-L\le bR$, $P\le1$. The result is

```math
V(1-L-V)\le C+E/R .
```

For a branch $i$, call this slack $E_i$ and the state-swapped one $F_i=w_i+b f_i-R/(L+U)$. In the branch sum of the proof of the curve, keeping these nonnegative slacks gives $\sum_i(u_i E_i+v_i F_i)\le b\epsilon$. Multiply the last displayed estimate by $u_i$ and its swapped version by $v_i$, then sum to obtain (1).

## 3. Returning to experiments

Let $`S_0=\{i:p_i\ge q_i\}`$ and $S_1$ its complement. Set $M_j=\sum_{i\in S_j}m_i$ and $M_*=1/(b+2)=R/(1+R)$. The two sums of excesses are each $1-L$, so

```math
|L-2M_*|\le D/(b+2),\qquad
|M_0-M_*|+|M_1-M_*|\le \frac{D+2D/(b+2)}b.
```

For the second assertion first bound the sum of $|bM_j-(1-L)|$ by $D$. Assume $U,V>0$, so both groups have positive mass. Construct a copy $p^*,q^*$ of the canonical binary first experiment on the original alphabet. Given report class $j$, draw within it according to $m_i/M_j$. Forgetting the within-class symbol restores the canonical report.

Before normalizing the class masses, use $((1+b)m_i,m_i)$ on $S_0$ and the reverse on $S_1$. Their total absolute discrepancy from the true two rows, summed over both rows, is $D$. Replacing the class masses by $M_*$ costs at most $(1+b)\sum_j|M_j-M_*|$ in either row. Hence the maximum row total variation, and thus also two-way simulation distance, is at most

```math
\eta=\frac D2\left(1+\frac{(1+b)(1+2/(b+2))}{b}\right).
```

We next select just one branch with $E_i\le b\epsilon/U$ and $u_i>0$. Such a branch exists by the weighted slack bound. For its chosen query, the terminal test has

```math
d\le\epsilon/(UV),\qquad
0\le w-R\le R(C+b^2\epsilon/U)/V.
```

Let $\kappa$ be the sum of the two upper bounds. From that query we can generate the ideal check on state 1 to error at most $\kappa$ by declaring a hit whenever the test declares 1. Its false-hit probability is $d$ and the miss probability differs from $R$ by at most $d+(w-R)$.

For the reverse direction let $P_0,P_1$ now denote the two laws of this selected query. Use densities with the same letters. Replacing the first report by its canonical version changes any fixed query's optimal error sum by at most $2\eta$. Thus

```math
\int\min(P_0,R P_1)+\int\min(R P_0,P_1)
\ \ge\ (1+R)(R-2\eta).
```

The first term is at most $d+R f=Rw+(1-R)d$, by using the selected test. Therefore

```math
\int(RP_0-P_1)_+\le 2(1+R)\eta+\kappa .
```

To simulate the selected query from the ideal check, on a miss generate $P_0$. On a hit generate the positive part of $P_1-RP_0$, normalized to mass one. The state-0 row is exact and the state-1 row has total variation error equal to the last positive-part integral. This proves two-way comparison. Exchange $U,V$ and the states to select the other query. For a small enough deficit at fixed interior $R$ the two queries must differ. Indeed under the query chosen for state 1 there is an event of probability at most $\kappa$ under state 0 and at least $1-R-\kappa$ under state 1. The bound on $\int(RP_1-P_0)_+$ required of a state-0 check cannot then tend to zero.

## 4. Why the linear order and the selection condition matter

**Linear obstruction.** Keep the two ideal checks. With probability $t$ replace the first report by a common blank, flagged as such, otherwise give the canonical name. The fixed-query minimum is still $R$, since the check used alone has error sum $R$. The adaptive loss is $\epsilon=tR(1-R)/(1+R)$ and $D=t(1-R)/R$. The total variation between the two first-report laws drops by $t(1-R)/(1+R)$. A randomization cannot increase this distance, and a simulation error of $\delta$ on both rows can change it by at most $2\delta$. Thus a linear dependence on $\epsilon$ is unavoidable even for comparing only the first experiments.

**Unused options.** At $R=1/3$, add a third query revealing the truth with probability $1/4$ and otherwise returning a blank. Its fixed error sum is $3/8>1/3$. It cannot improve on the optimal adaptive bound either. Yet it has a state-exclusive signal on each side, and $\int(RP_0-P_1)_+=1/12$. Even at exact attainment one cannot claim that every item in the menu is a canonical one-sided check.

**An erroneous shortcut.** The two integrals in Section 3 have a lower bound on their sum. Bounding the first only by $R$ would leave slack $R(1-R)$ in the second, even when $\eta=0$. The selected-test estimate $d+R f$ is essential. The [regression script](../checks/two_stability.py) also keeps a small example in which the false shortcut fails for an optimal fixed query. The two first-report rows are $(1/4,3/4)$ and its reversal, $R=37/112$, $\eta_{\mathrm{actual}}=1/596$ and the positive-part integral is $111/784$.

## Scope of verification

[Lean](../lean/TwoQueries/README.md) verifies (1) for actual finite laws and the estimates in the proof of that residual. The explicit bounds (2)–(3), row normalizations, two-way simulations and sharp order argument above are written proofs. The [exact script](../checks/two_stability.py) checks the inequalities on finite menus, including zeros, the failed shortcut and the linear witness. No statement here addresses arbitrary priors or feedback that changes the conditional law of a specified second test.
