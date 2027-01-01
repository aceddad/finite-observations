# A covering bound from generic affine sections

[中文导读](slices-zh.md) · [Lean statement and audit](../lean/AffineSlices/README.md) · [Application to identification](dimension.md) · [Project](../README.en.md)

**Research note, 2027-01-02.** The version of the question used here is [Zhang and Kileel, arXiv:2311.05116v4](https://arxiv.org/html/2311.05116v4), specifically Definition 2.1 and Conjecture 2.8. We state explicitly which parameters are fixed. We welcome prior references and attempts to falsify the hypotheses or the proof.

## Statement

Let $V$ be a subset of the closed Euclidean unit ball of $\mathbb R^N$. Take integers $K\ge1$ and $0\le n\le N$. Assume the following conditions.

1. For each codimension $0\le j\le n$, almost every affine flat of that codimension meets $V$ in at most $K$ path components. At codimension zero this includes $V$ itself.
2. For codimension greater than $n$, almost every affine flat misses $V$.

Here "almost every" uses the rigid-motion invariant measure class on affine flats. Write $\mathcal N(V,\varepsilon)$ for the number of open Euclidean balls of radius $\varepsilon$ needed to cover $V$, allowing centers in $V$ only. For every $\varepsilon>0$,

```math
\boxed{\displaystyle
\mathcal N(V,\varepsilon)
\le K\sum_{j=0}^n
     \left(\frac{4\pi(n+1)}{\varepsilon}\right)^j
\le K\left(1+\frac{4\pi(n+1)}{\varepsilon}\right)^n .}
```

The bound also holds for the cardinality of every finite $\varepsilon$-separated subset. The ambient dimension $N$ does not enter. Section 4 gives a second bound with improved dependence on $n$ when $\log K=O(n)$.

**Scope of the consequence.** With $K$, positive $n$ and $\varepsilon>0$ fixed independently of $N$, no such family in the Euclidean unit ball can have covering numbers growing as $\Omega(N^n)$. This rules out the fixed-parameter reading of Conjecture 2.8 in the cited preprint. The conjecture's one-line statement does not quantify every parameter. The conclusion here concerns that reading. It does not contradict Theorem 2.6, which is an upper bound, and it does not exclude growth obtained by shrinking $\varepsilon$, increasing $K$, or enlarging the ball.

For example, an $n$-dimensional unit ball embedded in higher dimensions is $(1,n)$ regular. Already on that example one can get an $N^n$ lower bound by choosing $\varepsilon=1/N$, simply by comparison of volumes in the $n$-plane. Also, a set contained only in $[-1,1]^N$ may have Euclidean radius $\sqrt N$. The two normalizations matter.

## 1. Generic cuts

Use a random affine hyperplane

```math
H=\{x:g\cdot x=b\},\qquad (g,b)\sim\mathcal N(0,I_{N+1}).
```

Draw the rows independently. Two facts are needed.

**Simultaneous sections.** Almost surely, any fixed finite collection of rows in this sequence satisfies both section conditions for every subcollection, with the codimension equal to the number of rows up to $N$. More than $N$ rows have no common solution almost surely.

Indeed, for $j\le N$ the matrix $G$ of normals has full row rank almost surely. Its kernel has the uniform distribution on the linear Grassmannian by orthogonal invariance. Given $G$, the closest point to zero of the intersection is

```math
x_0=G^\top(GG^\top)^{-1}b .
```

The map from offsets to $x_0$ is a linear isomorphism onto the row space. Its conditional law has a density there. Choosing a uniform direction and Lebesgue measure on the perpendicular offsets gives precisely the invariant measure class of Definition 2.1. A null exceptional set of flats therefore pulls back to a null set of tuples. For $j>N$, independent offsets almost surely lie outside the range of $G$. There are only finitely many subcollections. This argument needs no measurability of the component count outside the usual almost-everywhere hypothesis, since one can take measurable null supersets of exceptions.

**Separation.** For two fixed points $x,y$ in the unit ball,

```math
\Pr\{H\text{ strictly separates }x,y\}
=\frac{\theta}{\pi}
\ge\frac{\lVert x-y\rVert}{2\pi},
\qquad \theta=\angle((x,1),(y,1)).
```

In the plane of the two lifted vectors the normal has a uniform angle. Opposite signs occupy a fraction $\theta/\pi$ of the circle. The case $x=y$ is immediate. The squared area of the lifted parallelogram is

```math
\lVert x-y\rVert^2+
\lVert x\rVert^2\lVert y\rVert^2-(x\cdot y)^2
\ge\lVert x-y\rVert^2 .
```

Its side lengths have product at most 2. Use $\theta\ge\sin\theta$.

## 2. The short proof

It is convenient to work with an iterated condition. Call a set good at depth $j$ if it has at most $K$ path components and, for almost every next row, its section is good at depth $j-1$. At depth zero require instead that almost every next row misses the set. The law of the next row always lives in the original ambient space. The first fact above and Fubini give this property at depth $n$. One can equivalently take the nested almost-everywhere quantifiers for each row count and intersect the finitely many resulting full-measure conditions at each step.

At depth zero there are at most $K$ points. A path between distinct points would be cut with positive probability by the separation estimate.

Fix a finite $\varepsilon$-packing and put $r=\varepsilon/(2(n+1))$. After $i$ cuts, maintain separation $\delta_i=\varepsilon-2ir>0$. Suppose the current packing has $m$ points.

* At most $K$ of the points are alone in their respective path components, where "alone" counts only packing points.
* For each remaining point $x$, choose a path in the current set to another packing point. Stop at the **first** point $y_x$ at distance $r$ from $x$. This exists since $\delta_i>r$ whenever a cut is needed. The stopped path lies in the closed $r$-ball around $x$.
* A fresh row strictly separates the two endpoints with probability at least $r/(2\pi)$. The expected number of separated pairs is at least $(m-K)r/(2\pi)$. There is a good cut separating at least this many pairs. Only finitely many preselected endpoint pairs were used. Their separation events need not be independent.
* On one such cut, take one crossing of each separated stopped path. All these points lie on the **same** good section. They have mutual distances at least $\delta_i-2r=\delta_{i+1}$, so none have coalesced.

Consequently $m\le K+(2\pi/r)m'$ for some packing of size $m'$ one level lower. Iteration from the depth-zero bound proves the displayed sum. A greedy construction of an internal net must stop because this bounds **every finite packing**. Neither closedness of $V$ nor a measurable choice of crossing points is required.

**Why adding the counts of many coordinate sections need not work.** A point can help cover many sections at once. For example, take a short line segment in the unit ball with all direction coordinates nonzero, centered at zero. Each coordinate hyperplane hits it at zero, and arbitrarily small generic translations give intersections clustered as tightly as desired. The sum of the individual covering numbers can grow with the number of sections while the covering number of the segment stays fixed. This illustrates a risk in the heuristic following Conjecture 2.8. The upper bound above is the argument that rules out the growth uniformly.

## 3. The version checked by Lean

[AffineSlices.covering](../lean/AffineSlices/AffineSlices.lean) uses an arbitrary finite-dimensional real inner product space. For a probability law on affine equations giving positive measure to every nonempty open set, it assumes the simultaneous intersection conditions for independent rows, for lengths zero through $n+1$. It gives an internal net with

```math
|S|\le K\left(1+\frac{512(n+1)}{\varepsilon}\right)^n .
```

The proof uses only density of admissible next cuts once the iterated condition has been obtained. It replaces the random-angle estimate by the following elementary argument, explaining the different constant. The passage from invariant affine-flat measure to Gaussian rows in Section 1 remains a written argument. The Lean statement is explicit about its row assumptions.

For pairs $(x_i,y_i)$ of common length $r$ in the unit ball, write $z_i=(x_i-y_i)/r$. Choose an orthonormal basis. We can select a sign for each basis direction so that their signed sum $w$ satisfies

```math
|\langle w,z_i\rangle|>1/2,\qquad
|\langle w,x_i\rangle|,|\langle w,y_i\rangle|\le4
```

on at least $1/16$ of the pairs. Here is the certificate used in [Signs.lean](../lean/AffineSlices/Slice/Signs.lean).

For a partially chosen sum $w$, let $a_v=\langle w,v\rangle$, and let $u_v$ be the energy of $v$ in the unassigned coordinates. Put

```math
P_2(v)=a_v^2+u_v,\qquad
P_4(v)=a_v^4+6a_v^2u_v+3u_v^2.
```

Sum $8P_2(z_i)-P_4(z_i)-2-P_2(x_i)-P_2(y_i)$ over all pairs. Initially each summand is at least 1. Assigning a sign in one coordinate and averaging over its two choices preserves $P_2(v)$ and lowers $P_4(v)$ by twice the fourth power of that coordinate of $v$. Thus some choice never decreases the sum. At the end every summand is at most 16, and is nonpositive unless the three desired inequalities hold.

Each successful pair now spans an open interval of offsets in $[-4,4]$ of length at least $r/2$. Integration over the offset gives one cut separating at least a fraction $r/256$ of all the pairs. The strict inequalities survive a small perturbation of the normal and offset, so a dense family of good cuts suffices. Repeat the stopped-path proof with this weaker fraction.

The Lean proof checks the sign selection, integration, perturbation, first crossing, packing induction, construction of the net and passage from simultaneous row hypotheses to dense nested sections. The [audit instructions](../lean/AffineSlices/README.md) give exact scope and reproducibility details.

### 3.1 A second formal entry point: move one flat at a time

[AffineSlices.rigid_covering](../lean/AffineSlices/AffineSlices.lean) dispenses with independence of the rows and the full-support condition on the law of each row. Instead take **one common nonzero law of rigid motions**. Require that for each fixed flat specified by $j$ equations with independent normals, its image under almost every motion cuts $V$ into at most $K$ path components for $0\le j\le n$, and misses $V$ for $j=n+1$. The exceptional motions may depend on the chosen flat. When $n=N$ there is no independent system of $n+1$ normals.

The invariant-flat hypothesis implies this one by choosing a Haar-uniform orthogonal map $U$ and an independent standard Gaussian translation $a$. For a fixed flat $x_0+P$ with $x_0$ normal to $P$, its image has direction $UP$ and closest point to zero

```math
Ux_0+\mathrm{proj}_{(UP)^\perp}a .
```

The direction is uniform. Given $U$, the translated normal coordinate has a positive density everywhere on the perpendicular space. This gives exactly the same null sets as invariant affine-flat measure. This identification of measure classes is written mathematics. Lean allows any nonzero law meeting the fixed-flat hypotheses and does not construct Haar measure on a Grassmannian.

The proof in [Motion.lean](../lean/AffineSlices/Slice/Motion.lean) uses a countably branching tree of deterministic tests, not an uncountable intersection of full-measure sets.

- Represent the equation $w\cdot x=t$ by its augmented row $(w,t)$. Keep the augmented rows linearly independent. If the system has a solution, restricting to that solution identifies the augmented rows as a linear graph over the normals, so the normals are also independent. Inconsistent systems contribute empty slices.
- At each prefix of length at most $n$, choose a countable dense subset of next rows outside its span. This is possible because the augmented row space has dimension $N+1$. At length $N+1$ every such system is inconsistent.
- The hypotheses therefore hold at all nodes simultaneously for almost every motion. Under one fixed motion the pushforward of a row is $(Uw,t+\langle Uw,a\rangle)$. This is a continuous surjection of row space, so each set of children remains dense. Induction gives precisely the dense-section condition used by the packing argument.

In particular, this route avoids choosing measurable coordinates on the space of intersections or conditioning on the path components of a random flat. The Euclidean statement that $j$ independent normal equations define codimension $j$, and the standard interpretation of the invariant measure class just described, explain how to read the formal input in the language of Definition 2.1.

## 4. A second proof using sign patterns

Here is a different estimate. It applies even to a finite packing in $V\cap B(0,1)$ when the section hypotheses hold for an unbounded $V$. Intersections in this argument are always taken in the original $V$. For $n\ge1$ and $0<\varepsilon\le2$ the bound is

```math
\mathcal N(V\cap B(0,1),\varepsilon)
\le 2K\left[
\frac{128\pi e}{\varepsilon}
\left(1+\frac{\log K}{n}\right)\right]^n.
```

This keeps the exponent of $1/\varepsilon$ and removes the factor $n$ in the base when $K$ is at most exponential in $n$. The first proof has the advantage of linear dependence on $K$ for all $K$. For a bounded set one can take the smaller bound.

### 4.1 A sign count from sections

Take $m$ independent affine rows as in Section 1. Almost surely all intersections have the required properties. With the rows fixed in such position, write $\ell_i$ for their affine functions. A weak sign vector $`\sigma\in\{-1,1\}^m`$ is realized if some $x\in V$ satisfies $\sigma_i\ell_i(x)\ge0$ for all $i$. The number of weak sign vectors is at most

```math
K\sum_{j=0}^{\min(n,m)}2^j\binom mj .
```

For each realized vector, choose a witness with as many vanishing rows as possible. This is a maximum of integer counts between 0 and $m$. Let $J$ be its zero set. In the section defined by $J$, take the path component containing the witness. **Every remaining sign is forced throughout this component.** Otherwise follow a path until the first vanishing of any remaining row. At that time all weak inequalities still hold and there is an extra zero, a contradiction. Thus it suffices to specify $J$, one of at most $K$ components of its section, and the $|J|$ choices of signs on zeros. This proves the count. The same reasoning applies simultaneously to every sublist.

In particular, the set of strict sign vectors on any fixed finite set of points in $V$ has VC dimension at most $v=8(n+\log K)$ almost surely. Indeed, to shatter $s\ge n$ coordinates requires

```math
2^s\le K (2es/n)^n .
```

Here $\sum_{j\le n}\binom{s}{j}\le(es/n)^n$, by weighting terms with $(n/s)^j$ in the binomial theorem. If $s\ge 8(n+\log K)$, dividing the logarithm of the right side by $s$ gives at most $(1+\log(16e))/8<\log2$. Ties on a fixed finite sample have probability zero.

### 4.2 Packing by a weighted edge count

For completeness, use the one-inclusion graph argument behind [Haussler's packing lemma](https://www.sciencedirect.com/science/article/pii/0097316595900527). Fix a finite $\varepsilon$-packing of size $L$ inside the unit ball. Give each distinct recorded sign vector weight equal to its multiplicity. Sum the smaller endpoint weight over edges joining vectors that differ in exactly one coordinate. Call this sum $W$.

**Upper bound.** For any binary family $A$ of VC dimension at most $v$, its unweighted graph has at most $v|A|$ edges. To see this, split by the last bit, and let $U,I$ be the union and intersection of the two projected families. Edges in the earlier coordinates are bounded by the sum of the edge counts of $U,I$. The last coordinate contributes $|I|$. Use induction on the number of coordinates, observing that $I$ has VC dimension at most $v-1$ if nonempty, since it can add the last bit to every shattered set. The empty and zero-dimensional cases have no edges. Applying this at each positive integer weight threshold gives $W\le vL$.

**Lower bound.** Condition on the first $m-1$ rows. If the last row splits a class of size $a$ into sizes $b$ and $a-b$, it contributes $\min(b,a-b)\ge b(a-b)/a$ in its coordinate. Each of the $\binom a2$ unordered pairs is separated with probability at least $p=\varepsilon/(2\pi)$. This gives conditional expectation at least $p(a-1)/2$ from that class. With $D_{m-1}$ the number of distinct signatures before the last row, exchangeability gives

```math
vL\ge\mathbb E W\ge
\frac{mp}{2}(L-\mathbb E D_{m-1}).
```

Choose $m=\lceil4v/p\rceil$. Then $L\le2\mathbb E D_{m-1}$. Since $m-1\ge n$ and $m-1<4v/p$, combining this with the sign count proves the second bound. Only random signs at finitely many fixed points are averaged. There is no need to integrate an uncountable family of path choices.

## 5. What the bounds do and do not settle

- **Sharp radius exponent.** The ordinary $n$-dimensional ball with $K=1$ needs at least $\varepsilon^{-n}$ balls by volume. With enough ambient directions, $K$ disjoint parallel closed $n$-balls of radius $1/2$ can be centered at distinct orthogonal offsets of length $1/2$ normal to their common direction. They lie inside the unit ball and meet the section conditions by convexity and generic dimension. At $\varepsilon<1/4$ this gives a lower bound $K(2\varepsilon)^{-n}$.
- **Different normalizations.** For a cube of side 2, rescaling to a Euclidean unit ball costs $\sqrt N$ in the radius. There is no support here for dropping that rescaling. For $n=0$ the trivial bound is $K$.
- **Applications.** In the statistical problem, [the direct rank argument](dimension.md) works for the image of the polynomial map. This note instead counts path components on generic sections without choosing a polynomial parameterization.
- **Audit boundary.** Section 3 is formalized with the displayed larger constant. Sections 1, 2 and 4 are written proofs. No external review or priority is claimed. A check of the result should start with the specified radius convention, the codimension-zero condition, and the quantifiers in the conjecture.

## Sources and positioning

1. Yifan Zhang and Joe Kileel, [Covering Number of Real Algebraic Varieties and Beyond: Improved Bounds and Applications, preprint v4](https://arxiv.org/html/2311.05116v4), especially notation, Definition 2.1, Theorem 2.6 and the paragraph following Conjecture 2.8. [Journal record](https://doi.org/10.1007/s10208-025-09735-5). Section numbers and the formulation discussed here refer to the preprint.
2. For the angle interpretation of random hyperplane separation, see Plan and Vershynin, [Dimension reduction by random hyperplane tessellations](https://arxiv.org/abs/1111.4452). Our proof uses only two vectors at a time and linearity of expectation.
3. David Haussler, [Sphere packing numbers for subsets of the Boolean n-cube with bounded Vapnik-Chervonenkis dimension](https://www.sciencedirect.com/science/article/pii/0097316595900527), and the [later treatment of packing via shatter functions](https://drops.dagstuhl.de/storage/00lipics/lipics-vol034-socg2015/LIPIcs.SOCG.2015.96/LIPIcs.SOCG.2015.96.pdf#page=2). Section 4.2 includes the finite argument with constants.

This note grew out of a question about recovering high-dimensional objects from families of sections. It was developed with AI assistance. The implementation and proofs are provided for independent verification.
