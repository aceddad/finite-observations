# Two preselected queries suffice uniformly over binary priors

[中文导读](query-lottery-zh.md) · [Construct and check the lottery](../checks/query_lottery.py) · [Lean scalar bounds](../lean/TwoQueries/TwoQueries/Lottery.lean) · [Related two-query result](two-queries.md)

**Written theorem for independent review.** There are two possible states and a nonempty finite menu of queries. Each query has two known laws on a finite response alphabet. At prior $t=\Pr(0)$ let $S_j(t)$ be the optimal probability of identifying the state after query $j$. Put $S(t)=\max_j S_j(t)$.

There exist two menu entries $i,j$ and a weight $\lambda\in[0,1]$ depending only on the menu such that **simultaneously for every prior**,

```math
0\le S(t)-\lambda S_i(t)-(1-\lambda)S_j(t)
\le C,\qquad C=\frac{3-2\sqrt2}{2}.
```

Only **one** follow-up query is performed. Its index is drawn in advance using this lottery and is known when decoding. The final decision may use the actual prior or posterior. The constant is optimal even if a larger support is permitted. A single menu entry cannot always achieve this uniform bound.

## 1. Consequences

For an arbitrary prior and first signal, condition on that signal. The second observation is fresh conditional on the state and selected query. Apply the bound at the posterior, then average. The best adaptive correct probability is at most $C$ above the performance of the preselected lottery. The best fixed query optimized for that particular prior and first experiment does at least as well as the lottery. This covers arbitrary finite first alphabets and unequal priors, even though the [tighter prior-dependent formula](two-prior.md) fails at three replies.

In a finite problem allowing randomization, the same bound holds for the improvement in optimal worst-state correct probability. Take a prior minimizing fixed-plan Bayes success. At that prior adaptive Bayes success is at most $C$ higher. Finite minimax gives the conclusion. Alternatively, the fixed menu lottery itself has this guarantee when its terminal rule is optimized for worst-state performance. If the first query is selectable too, freeze a Bayes-optimal adaptive first query at the minimizing prior and compare to fixing both questions.

The [symmetric two-check example](two-queries.md) attains $C$ when the first signal and follow-ups can come from different menus. In the example the miss rate is $R=\sqrt2-1$. Its two posteriors have equal probability. Each check is best at one posterior and worse by $2C$ at the other. This proves both sharpness claims. Worst-state sharpness follows by symmetry and initial randomization. Sharpness with an identical menu at both stages is a separate question.

## 2. From experiments to a polygon

For any query and any deterministic final rule let $h_0,h_1$ be the probabilities of guessing state 0 under the two respective states. Attach the point

```math
p=(h_0+h_1)/2,\qquad z=(h_0-h_1)/2 .
```

At $x=2t-1$ the success is $1-t+z+px$. The two constant rules give $(0,0),(1,0)$. The upper hull of all the points is a concave polygon $g$ on $[0,1]$ with endpoints zero and $0\le g(p)\le\min(p,1-p)$. Its vertices come from actual rules. With maxima taken at vertices, put

```math
F(x)=\max_p(g(p)+px),\qquad
T_p(x)=\max(0,x,g(p)+px).
```

Then $S(t)=1-t+F(x)$. The query attached to vertex $p$ guarantees $1-t+T_p(x)$ by optionally ignoring its result. It suffices to approximate $F$ from below by a mixture of two such $T$ functions.

To form the hull, sort each query's outcomes by increasing $Q(y)/(P(y)+Q(y))$ where $P,Q$ are the two laws. Skip double zeros. Start at the constant guess 1 and switch outcomes to guess 0 in that order. This path suffices since outcomes switch in precisely this order as $t$ increases. Ties give collinear points. For context on binary experiment geometry, compare [Bertschinger and Rauh, Propositions 15–16](https://arxiv.org/pdf/1401.3146#page=7). We use the finite planar hull directly.

## 3. Selecting two actual vertices

If the maximum height of $g$ is at most $C$, any one query works by using a constant guess. Otherwise choose a peak at a vertex of coordinate $s$. Index the two sides by distance from the respective endpoint,

```math
l(p)=g(p)\quad(0\le p\le s),\qquad
r(q)=g(1-q)\quad(0\le q\le1-s).
```

Both are nondecreasing. At $x=-u$ and $x=u$, for $0\le u\le1$, the gains of $F$ over the better constant guess are respectively

```math
f(u)=\max_p(l(p)-pu),\qquad j(u)=\max_q(r(q)-qu).
```

The maxima are over the original vertices on each indicated side. Vertices beyond the peak cannot improve the corresponding maximum.

Call a positive left vertex admissible if $f(l(p)/p)\le C$, and a positive right vertex admissible if $j(r(q)/q)\le C$. Include the zero endpoint on each side. Choose admissible vertices by the coupled rule

```math
p\in\arg\max_z(l(z)-za),\qquad
q\in\arg\max_z(r(z)-zb),\qquad
a=\frac{r(q)}{1-q},\quad b=\frac{l(p)}{1-p}.
```

Each maximum here is restricted to its own admissible vertices. Break ties toward smaller coordinates. The two denominators are positive. Since $a(q),b(p)$ are nondecreasing, each best response is nonincreasing in the opposite coordinate. Indeed comparison of the objectives at two parameters gives this by addition, and equal parameters give the same choice. Start at $p=0$, update $q$ then $p$, and repeat. The full update is nondecreasing as a function of $p$. Iteration from the minimum cannot decrease and therefore stabilizes on a finite set.

If $p=0$, then $f(a)=0$. Otherwise the positive vertex maximizing $l(z)/z$ has a positive gain at $a$ and is admissible since $f(l(z)/z)=0$. This contradicts the choice of $p$. Now $T_{1-q}$ by itself succeeds, since the errors at its two bends are $f(a)=0$ and $j(r(q)/q)\le C$. The other zero case is symmetric. Both cannot vanish when the peak exceeds $C$.

## 4. The four bends

Take $p,q>0$. Write $A_0=l(p)/p$, $B_0=r(q)/q$. We have $p+q\le1$ and $a\le A_0$, $b\le B_0$ by the two nonnegative gains. Mix $T_p$ and $T_{1-q}$ with weights $\lambda,1-\lambda$. Between successive bends $-A_0,-a,b,B_0$ the difference between $F$ and the mixture is convex and thus bounded by its endpoint values. At $-1,1$ it vanishes. At $-A_0,B_0$ it is at most $C$ by admissibility. At the two inner bends it is

```math
H-\lambda L,\qquad K-(1-\lambda)J,\qquad
H=f(a),\quad K=j(b),\quad L=l(p)-pa,\quad J=r(q)-qb .
```

If $H\le C$, the right vertex alone works because both of its bends have error at most $C$. Similarly if $K\le C$ the left vertex alone works. Henceforth suppose $H,K>C$. The precise condition for feasible weights is

```math
\frac{H-C}{L}+\frac{K-C}{J}\le1 .
```

The two denominators are positive by the estimates below. In the implementation one simply balances the two inner errors, clipping the weight $(H-K+J)/(L+J)$ to $[0,1]$.

Call the left side clipped if $H>L$, and the right side clipped if $K>J$. The following facts will be used.

1. Since $l(p)=b(1-p)\le p$, we have $L\le b(1-a)/(1+b)$. Likewise $J\le a(1-b)/(1+a)$.
2. Suppose the left side is clipped. Define $A=\max_{z>0}(l(z)-C)/z$. Thus $0<A<1$, $f(A)=C$, and left admissibility means $l(z)/z\ge A$. A vertex attaining this defining maximum has height $C+z A\le z$, hence $z\ge C/(1-A)$. This vertex is admissible. A maximizing vertex for $H$ must be inadmissible and have strictly positive gain, so $a<A$. It follows that

```math
L\ge C\frac{1-a}{1-A},\qquad
b\ge\frac{C}{1-A-C},\qquad
H\le\frac{(A-a)(K+b)}{A+b}.
```

For the middle bound use fact 1 and the first bound. For the last take a vertex $z$ giving $H$. Its height is at most $zA$ by inadmissibility, and at most $K+b-zb$ by evaluating its line at $b$. The maximum of $\min(z(A-a),K+b-z(a+b))$ is the stated expression. The reversed inequalities hold on a clipped right side, with $B=\max_{z>0}(r(z)-C)/z$.
3. On a clipped left side $H>C$ since $f(a)\ge L\ge C(1-a)/(1-A)>C$. The other side has the analogous property. The inequalities below will control the required positive weights even if the opposite error is already small.

## 5. Neither side clipped

Here $H=L$ and $K=J$. Take $\lambda=H/(H+K)$. Both inner errors are $HK/(H+K)$. This is increasing in either gain. By fact 1 it is at most

```math
\frac{ab(1-a)(1-b)}{(a+b)(1-ab)}
\le \frac{s(1-s)}{2(1+s)}
\le C,\qquad s=(a+b)/2 .
```

For the middle step use $ab\le s^2$ and $(1-a)(1-b)\le(1-s)^2$. The final inequality is the [peak of the two-query curve](two-queries.md). In the present nontrivial case $0<a,b<1$.

## 6. Both sides clipped

Use the last bound of fact 2 on each side. Solving the two linear inequalities gives

```math
H\le\frac{B(A-a)}{A+B},\qquad K\le\frac{A(B-b)}{A+B}.
```

For example the denominator in elimination before cancellation is $(A+b)(B+a)-(A-a)(B-b)=(A+B)(a+b)>0$. It is enough to show

```math
\frac{(B(A-a)/(A+B)-C)(1-A)}{C(1-a)}
+
\frac{(A(B-b)/(A+B)-C)(1-B)}{C(1-b)}
\le1.
```

Each term is decreasing in its own small coordinate, $a$ or $b$. For the first term this follows by expanding $A-a=(1-a)-(1-A)$, and likewise for the second. Replace $a$ by $C/(1-B-C)$ and $b$ by $C/(1-A-C)$ using fact 2. Both replacements are below 1, which also gives $A,B<1-2C$.

Put $s=(A+B)/2,\ d=(A-B)/2$. Subtract this last upper bound on the sum from 1 and multiply by the positive quantity $C(A+B)(1-A-2C)(1-B-2C)$. The result factors as

```math
2(\sqrt2-1/2-s)
\left[
 s(s-2+\sqrt2)^2(2\sqrt2-2-s)
 +d^2(2s^2-2s+1-d^2)
\right].
```

This is nonnegative since $s\le1-2C=2\sqrt2-2$, $d^2\le s^2$ and $\sqrt2<3/2$. This check is [`double_clip`](../lean/TwoQueries/TwoQueries/Lottery.lean).

## 7. Exactly one side clipped

Assume the left side is clipped. The other case follows by exchanging states. Then $J=K$ and we need $K(H-C)\le CL$. By fact 2 it is enough that

```math
K(H-C)(1-X)\le C^2,\qquad
X=\frac{A-a}{1-a}.
```

Define $u=(a+b)/(1+a)$ and $t=\sqrt{(1-a)/(1+a)}$. All three variables $X,u,t$ lie in $[0,1]$ and $u>0$. In this section $t$ is a scalar parameter, distinct from the prior. Facts 1 and 2 give

```math
K\le a(1-u),\qquad
H\le \frac{u t^2 X}{u+t^2 X}.
```

Indeed substitute $K\le a(1-b)/(1+a)$ into the bound on $H$ before changing variables. Set $z=(u+X)/2$ and $k=2t^2/(1+t)^2$. Then $H\le kz$ because

```math
(u+X)(u+t^2 X)-(1+t)^2uX=(u-tX)^2 .
```

Also $(1-u)(1-X)\le(1-z)^2$. We can use the slightly smaller rational constant $c=3/35<C$. We have $k\ge H>C$, hence $t>1/4$. Therefore

```math
K(H-C)(1-X)\le a(1-z)^2(kz-c)
\le \frac{4a(k-c)^3}{27k^2}
\le c^2.
```

For the middle inequality set $D=k-c$ and $y=k(1-z)$ and use $4D^3-27y^2(D-y)=(2D-3y)^2(D+3y)$. The last step uses $a=(1-t^2)/(1+t^2)$. Clearing positive factors, it is the nonnegativity for $1/4\le t\le1$ of

```math
P(t)=309268t^7-373060t^6+56142t^5+48690t^4
      -5535t^3-1647t^2+135t+27.
```

Specifically $27c^2 k^2-4a(k-c)^3=4 P(t)/(35^3(1+t)^5(1+t^2))$. The following exact certificate can be checked by multiplication. The entries are coefficients in increasing powers of $x$ of $\sum_{i=0}^7 c_i x^i y^{7-i}$.

| Interval | $x$ | $y$ | Expression | Coefficients $c_0$ through $c_7$ |
|---|---|---|---|---|
| $[1/4,2/3]$ | $4t-1$ | $2-3t$ | $5^7 P(t)$ | 723300, 7667900, 35107350, 79607250, 88383125, 40746225, 3351675, 230075 |
| $[2/3,1]$ | $3t-2$ | $1-t$ | $P(t)$ | 230075, 295980, 956010, 2302040, 2445645, 1283820, 332198, 34020 |

All the coefficients are positive and $x,y$ are nonnegative on the indicated interval. The [Lean file](../lean/TwoQueries/TwoQueries/Lottery.lean) checks the polynomial, the middle inequality and the resulting scalar implication `single_clip`.

This finishes all cases. No interpolation of menu entries is required to choose the two vertices.

## 8. Verification boundaries

The upper hull reduction, alternating choice, contact estimates, statistical interpretation and assembly of the cases are written arguments. The [Lean audit](../lean/TwoQueries/README.md) covers the scalar bounds of Sections 5–7. The [solver](../checks/query_lottery.py) independently recomputes the optimal decision probabilities from each original channel. It tests every posterior at which any channel changes a terminal decision, plus the two endpoints. Between these points each individual score is affine. The maximum of affine scores minus the fixed lottery's affine score is convex there, so these checks certify the constructed lottery on the entire prior interval for each supplied rational menu.

The solver uses exact rational comparisons to the irrational peak, via $3-2d\ge0$ and $(3-2d)^2\ge8$ for an error $d\ge0$. Its regression set has 910 menu instances and exercises all six cases in the code. The regression is not the proof for arbitrary menus. An earlier construction used an interpolated point on a hull edge. Restricting to original vertices makes the two-clipped case essential and removes the extra menu entry.

This argument uses classical planar geometry of two-state decision problems. For the distinction between this theorem and comparing two repeated uses of a single menu, see [Harrow and others, Section 5](https://arxiv.org/pdf/0909.0256#page=7). We have not established priority for the uniform lottery or its constant.
