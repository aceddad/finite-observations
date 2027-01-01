# A sharp prior-dependent bound, and the first place it breaks

[中文导读](two-prior-zh.md) · [General equal-prior result](two-queries.md) · [Lean upper bound and construction](../lean/TwoQueries/TwoQueries/Prior.lean) · [Lean counterexample](../lean/TwoQueries/TwoQueries/Three.lean) · [Exact checks](../checks/two_prior.py)

## 1. Two possible first replies

Let the two prior probabilities be $a,b>0$ with $a+b=1$. Keep the fresh follow-up model of the [two-query theorem](two-queries.md), but for now allow **only two possible first reports**. The menu and the follow-up alphabets can be arbitrarily large and finite.

On this page $r$ is the **average error probability** of the best fixed plan, not a sum of conditional errors. Thus $0\le r\le\min(a,b)$. Let $G$ be the increase in optimal success when the second question may depend on the first answer.

**Theorem.** The largest possible gain at fixed $a,b,r$ is

```math
H(a,b,r)=\frac{r(a-r)(b-r)}{ab-r^2}
=\left(\frac1r+\frac1{a-r}+\frac1{b-r}\right)^{-1}
```

in the interior. At the endpoints the gain is zero. If $a=b=1/2$, this agrees with the sharp curve for arbitrary first alphabets, with $R=2r$ in the earlier notation.

**Proof.** Write the first joint masses, including the priors, as $(p,q)$ for the two states at the first report and $(s,t)$ at the second. Thus $p+s=a$ and $q+t=b$. Order the reports so $pt\ge sq$.

Take an optimal contingent plan. Its conditional terminal rule for the first report, considered as a test on its chosen follow-up alone, has two state-wise errors $d,e$. The other branch has errors $f,g$. Define $X=pd+qe$ and $Y=sf+tg$. The contingent error is $X+Y$, and $G=r-X-Y$.

If we choose the first branch's query in advance, we can apply its test on both reports. This gives $r\le ad+be$. Alternatively we can apply it on the first report and make a constant guess on the other, giving $r\le X+s$. Likewise $r\le af+bg$ and $r\le q+Y$. The ordering of the reports gives

```math
qr\le bX,\qquad sr\le aY.
```

For instance $bX-q(ad+be)=(pt-sq)d\ge0$. Hence

```math
rG\le(b-r)X,\qquad rG\le(a-r)Y.
```

Multiply by $a-r$ and $b-r$ respectively and add. This gives $G(ab-r^2)\le r(a-r)(b-r)$. When $r=0$ the conclusion is immediate. If $r=\min(a,b)>0$ one of the last two inequalities forces $G=0$. The [Lean proof](../lean/TwoQueries/TwoQueries/Prior.lean) includes both likelihood orderings and uses joint masses as inputs.

**Attainment.** For interior parameters put

```math
m=r/a,\qquad n=r/b,\qquad
x=\frac{(a-r)ab}{ab-r^2},\qquad
y=\frac{(b-r)ab}{ab-r^2}.
```

Use first-report joint masses $(x,mx)$ and $(ny,y)$. The state totals are $x+ny=a$ and $mx+y=b$. To check state 0, give a hit only under state 0 and miss with probability $m$ there. To check state 1, give a hit only under state 1 and miss with probability $n$ there.

Checking state 0 in advance has error $m(x+ny)=r$. Checking state 1 has error $n(mx+y)=r$. Checking the less likely state in each branch gives error $mn(x+y)$, exactly $r-H(a,b,r)$. For the boundary cases use a perfect first report or an uninformative experiment throughout.

## 2. Two effective tests also suffice for the bound

This extension is a written proof. A test here means the follow-up query **together with a binary rule on its result**. Different thresholds on the same multi-valued report can count as different tests.

Take a deterministic optimal contingent plan, breaking ties in favor of a constant guess when possible. Suppose at most two distinct nonconstant tests are used. Discard the rows on which a constant guess is selected. In these rows every query has the same optimal loss as the constant guess, since a better query would improve the plan. If the discarded state masses are $p_0,q_0$ and their total optimal error is $c$, the retained rows have masses $a'=a-p_0$, $b'=b-q_0$ and fixed minimum $r'=r-c$. The gain is unchanged. Here $c\le p_0,q_0$.

Group the retained rows by test. The four reuse inequalities of Section 1 still hold for these two aggregates. A fixed plan can use a given test in both groups, or use it on its own group and make a constant guess on the other. The calculation did not require the masses to sum to one. With just one group the gain is zero. Otherwise the three arguments $r',a'-r',b'-r'$ of the reciprocal expression are no larger than $r,a-r,b-r$. Monotonicity proves the same upper bound, since the zero cases are immediate.

In particular two **binary** follow-ups suffice for this condition, even with many first reports. For each such follow-up order its two outcomes by likelihood ratio, allowing an infinite endpoint. The only useful nonconstant decision guesses state 0 on the outcome more favorable to state 0. The reversed rule cannot strictly beat the better constant guess. Null outcomes and ties can be assigned a constant rule. Thus a menu of two binary follow-ups yields at most two effective tests.

## 3. A strict three-by-three exception

Let $a=7/11$ and $b=4/11$. The three first-report columns of the joint probability table are

```math
\frac1{11}\begin{pmatrix}1&3&3\\1&1&2\end{pmatrix}.
```

Use three follow-up questions. Each outputs a tentative state. The probabilities of an incorrect tentative answer in states 0 and 1 are respectively

```math
(2/3,0),\qquad(0,11/12),\qquad(1/15,4/5).
```

Always re-optimize the final decision using both reports. The table of error contributions, scaled by 11, is as follows.

| First reply | Query 1 | Query 2 | Query 3 |
|---|---:|---:|---:|
| 1 | 2/3 | 11/12 | 13/15 |
| 2 | 1 | 11/12 | 1 |
| 3 | 2 | 11/6 | 9/5 |

Indeed for joint masses $p,q$ and errors $d,e$, the unscaled contribution is $\min(pd,q(1-e))+\min(p(1-d),qe)$. Every column has total $11/3$, so $r=1/3$. The diagonal is optimal row by row. Dividing its sum by 11 gives error $203/660$. Thus

```math
G=\frac{17}{660},\qquad
H(7/11,4/11,1/3)=\frac{10}{393},\qquad
G-H=\frac9{28820}>0.
```

The three first replies and three distinct tests are necessary for this kind of violation by Sections 1 and 2. Three queries need not be necessary if an individual query can offer multiple nonconstant tests. In a menu of binary follow-ups, the two counts are minimal.

[Lean](../lean/TwoQueries/TwoQueries/Three.lean) verifies the probability constraints, all fixed risks, the diagonal risk and the exact separation. Optimality of the diagonal also follows from the table or the [exact check](../checks/two_prior.py) over all 27 plans. The example breaks the sharper **prior-dependent** formula, well below the equal-prior peak of about 8.58 percentage points.

## 4. Worst-state success with two possible first reports

For fixed $r$ and an arbitrary prior, the prior-dependent bound satisfies

```math
H(a,b,r)\le \frac{r(1-2r)}{1+2r}.
```

Indeed $a+b=1$ and $ab\le1/4$ in the interior formula. Equivalently, sum the last two reciprocals and use their minimum at equal arguments. This step also has a [Lean proof](../lean/TwoQueries/TwoQueries/Prior.lean).

Now compare maximizing the smaller of the two state-conditional successes, allowing an initial lottery over fixed schedules. Write $F_*,G_*$ for the resulting fixed and contingent scores. For finite signals and menus, finite minimax identifies each score with the minimum over priors of the corresponding Bayes optimum. Take a prior minimizing the **fixed** score. Its fixed error is $r=1-F_*$ and its contingent success is at least $G_*$. Hence for two possible first reports,

```math
G_*-F_*\le\frac{r(1-2r)}{1+2r}.
```

This is sharp at every $0\le r\le1/2$. Use the [symmetric construction](two-queries.md) with $R=2r$ and randomize uniformly over simultaneous exchange of the two labels, including the selected check and final rule. This equalizes the two conditional performances without changing the average. No worst-state score can exceed its equal-prior optimum, proving equality. In particular the sharp maximum gain is again $(3-2\sqrt2)/2$.

This minimax consequence uses the two-report hypothesis. A fixed deterministic choice of second question without an initial lottery is another benchmark. For arbitrary first alphabets and arbitrary priors see the separate [uniform lottery argument](query-lottery.md). It gives the same absolute constant without extending the tighter prior-dependent curve.

## 5. What is being compared

The [earlier fixed-signal problem](two-queries.md) is motivated by classical adaptive channel discrimination. For two calls to a common menu see [Harrow and others, Section 5](https://arxiv.org/pdf/0909.0256#page=7). In our two-stage construction the first signal and the subsequent checks play different roles. The exact finite formulas here are project derivations. No originality claim follows from the literature search.
