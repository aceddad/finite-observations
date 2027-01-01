# When every proper subproblem agrees but the full sphere experiment does not

[中文导读](proper-zh.md) · [Angular realization lemma](annular-signals.md) · [Original protocol](../NEXT.md) · [Earlier finite-list problem](../topics/Y73.md)

**Written argument for review.** This note is about the least fixed number of rounds needed to identify a label with probability at least $2/3$ at each possible truth. The two lists in the claim are observed through the same device. Conditioning on a subset means the observer is told that the true label belongs to that subset. The true label itself is unknown and fixed across all rounds.

## 1. Claim

Fix $M\ge3$ and a positive continuous reference satisfying the three-proportion identifiability assumption. For each sufficiently large integer $m$ there are two lists $O_m$ and $E_m$, each consisting of $M$ continuous probability densities on the unit two-sphere. Their values lie in $[1/2,3/2]$. Each round consists of the same three mixtures as in [the original question](../NEXT.md), with only three within-triple dot products per mixture.

1. Within either list every pair of original densities has integrated absolute distance exactly $1/2$.
2. Every pair of labels in either list needs **exactly $m$ rounds** when that pair is announced in advance. At $m$ rounds the optimal worst-case success for each pair is exactly $2/3$.
3. On **every proper nonempty subset of labels**, the two experiments can simulate each other with total variation error tending to zero, uniformly over all numbers of repetitions.
4. On the full list there are distinct constants $c_O<c_E$ such that $N_M(O_m)/m\to c_O$ and $N_M(E_m)/m\to c_E$.

To make item 3 precise, for a subset $B$ and two experiments $P_i,Q_i$ indexed by $i\in B$ define the one-way deficiency

```math
\delta_B(P,Q)=\inf_T\max_{i\in B}\lVert T P_i-Q_i\rVert_{\mathrm{TV}},
```

where $T$ is a Markov kernel independent of the truth. Write $\Delta_B$ for the maximum of the two directions. With $P^{O_m},P^{E_m}$ denoting the families of one-round laws, we claim

```math
\max_{\emptyset\ne B\subsetneq [M]}\,
\sup_{n\ge 0}\Delta_B((P^{O_m})^{\otimes n},(P^{E_m})^{\otimes n})\longrightarrow0 .
```

The kernel may depend on $B,n,m$ and both candidate lists. There is no assertion of exact finite equality of the proper restrictions. Nor is there a common simulation kernel that works without knowing the excluded label.

## 2. Encode an alternating family in angular windows

Give the odd subsets of $[M]$ distinct, disjoint unit windows in the squared-chord variable $s$ of the [realization lemma](annular-signals.md). There are $2^{M-1}$ slots. In list O put a 1 in the column of label $i$ precisely when the corresponding odd subset contains $i$. In list E use all even subsets, including the empty subset, on the same windows, in any bijective order. Use the same bump, amplitude and common covariance core in the lemma. Each column has $2^{M-2}$ ones.

Choose a baseline graph $g$ as in [the orthogonal-score construction](pair-to-list.md), with $M-1$ directions, arbitrarily close to uniform. At scale $m$, use a smooth perturbation $u_i/\sqrt m$ and a rare field $\beta h_{i,m}$ from the lemma. The latter can be chosen once for the finite collection of smooth basis functions, independently of any bounded choices of their coefficients.

The lemma gives the following description up to vanishing two-way error at $n\le Cm$ for every fixed $C$.

- One observes $n$ rounds from the smooth maps alone.
- Independently, one receives Poisson marks. At time $c=n/m$ the mean total count is $c\Lambda$ for the same constant $\Lambda>0$ in both lists and under every truth. The marks have the same group and pair-position labels as in the lemma.

Off the slots the mark law is common. Inside the slots use the local coordinate in the unit interval, retaining the other observed components. The unnormalized vector of conditional likelihoods at slot $S$ is

```math
b+u\mathbf1_{i\in S},\qquad 1\le i\le M.
```

For fixed other components $b>0$ and $u\ge0$ do not depend on which slot was chosen. On a set of positive measure $u>0$. Indeed $b$ is the value $b_t^*(v)$ of the smooth baseline at coincident points, and $u$ is the common bump scaled by $\beta^2(1-t)^2$. The common intensity factor is as in Section 4 of the realization lemma. Marks outside all active windows are allowed. Their presence does not identify a label.

On a proper restriction, choose any omitted label $j$. The bijection $`S\mapsto S\mathbin{\triangle}\{j\}`$ between the two kinds of slots preserves every likelihood for the remaining labels. Translate the within-slot coordinate unchanged. This gives an exact two-way simulation of the mark part for all times.

## 3. The full-list statistic that survives the cancellation

For any vector of nonnegative weights $w_i$ we have

```math
\sum_{S\subseteq[M]}(-1)^{|S|+1}
\max_{1\le i\le M} w_i(b+u\mathbf1_{i\in S})
=\left[(b+u)\min_i w_i-b\max_i w_i\right]_+ .
```

The [Lean proof](../lean/ParityMarks/ParityMarks.lean) toggles a label of smallest weight. Here is another proof. Every maximum starts at the common floor $b\max w_i$. For a level $t$ above that floor the maximum crosses $t$ if $S$ hits the indices with $(b+u)w_i>t$. If any index is absent from that set of indices, toggle it to cancel the alternating sum. If all are present, every nonempty $S$ qualifies and the alternating sum is 1. Integrate over the levels. This is the same parity mechanism as in [the earlier list experiment](../topics/Y73.md), now for a highest-likelihood decision with arbitrary positive background.

Condition on a total number of marks. The Bayes success is an integral of a maximum of weighted likelihoods. Replace the mark channels one at a time from even to odd, treating the likelihoods of the other marks and the smooth record, multiplied by the prior, as the weights $w_i$. The identity makes every replacement nondecreasing for every prior. The total count distribution is the same, so the comparison survives averaging over it.

With equal prior, a regular simplex Gaussian smooth observation and positive finite time, the improvement is strict. The event of exactly one mark has positive probability. The Gaussian likelihoods can be simultaneously as close as desired, with positive probability, by taking the observation near the common circumcenter. For some positive-measure set of within-slot coordinates $u$ is bounded below by a positive number, while $b$ is bounded above. The positive part is then strictly positive on a set of positive measure.

Both limiting full experiments are symmetric under permutations of candidates. The simplex permits rigid relabelings and either parity family permits a permutation of the slots. Thus the equal-prior optimum equals the best worst-case success by symmetrizing a decision rule. The strict gap is a gap in the required criterion.

## 4. Matching binary budgets on actual continuous maps

Here are the details needed to turn the mark calculation into the claimed spherical result.

**Local smooth component.** In the orthogonal-score coordinates choose vectors $v_i$ with $v_1=0$. Set $u_i$ to the corresponding linear combination of the smooth directions. For $n/m\to c>0$ the limit of the smooth part is a Gaussian location observation with identity covariance and means $`\sqrt c\,v_i`$. This is the expansion of [Section 4 of the Gaussian note](gaussian-100.md). It applies along any subsequence of bounded controls converging to such vectors. Multiplying by the independent mark likelihoods keeps convergence of Bayes values. For clarity, conditional on a bounded count, the mark weights are bounded and their law at time $c$ conditional on that count is fixed. The Poisson count tail has uniformly small probability on bounded times. In the presence of distinct Gaussian means there are no ties, almost surely, among positive-prior labels. Success probabilities of the corresponding likelihood rules at each truth therefore converge too.

**Set the binary target.** At time 1 and with no smooth separation, the common binary success of the two mark experiments tends to $1/2$ as $\beta$ tends to zero. The finite intensities converge in total variation to a common intensity. Fix a sufficiently small positive $\beta$ so that this success is below $2/3$, and so that the temporary maps are within $1/(8M)$ of uniform for large $m$. By symmetry each binary mark experiment has equal-prior optimal success equal to its minimax success. Either parity gives the same binary experiment, since $M\ge3$.

Add an independent Gaussian pair with squared separation $d$. Binary success varies continuously and strictly increasingly in $d$, tending to 1. A larger separation can be viewed as the original observation plus an independent Gaussian increment. An uninformative increment cannot hurt, and on the positive-probability event of zero marks the Gaussian improvement is strict. Hence there is a unique $d_*>0$ giving success $2/3$. All pairs have this same root.

**Calibrate every edge.** Take the box of squared distances $d_{ij}\in[d_*-s,d_*+s]$ for small fixed $s>0$. As in [the edge-control argument](beyond-gaussian.md), the Gram matrix $(d_{1i}+d_{1j}-d_{ij})/2$ on indices greater than 1 is positive definite throughout the box, with zero diagonal distances $d_{ii}=0$. Use its positive square root in the same coordinates in both lists.

For each control array first construct the temporary maps. Apply the [equal-distance modification](visible-energy.md) using $m^6$ subdivisions per coordinate. Its contribution to the error at $n\le Cm$ is uniformly $o(1)$. Its grid and closed walk are fixed at a given $m$, so the actual modified maps depend continuously on the controls. This gives the exact original-image distances in the claim.

On the opposite faces for an edge, the optimal binary success at $m$ rounds lies strictly below and strictly above the target for all sufficiently large $m$. Otherwise extract a convergent subsequence of controls and use the Gaussian-plus-mark limit. The minimizing binary prior is allowed to vary. Bayes values are uniformly Lipschitz in the prior, and the binary equalizer argument in [Section 5](gaussian-100.md) identifies their minimum with worst-case success.

Subtract $2/3$ from each edge's achieved binary optimum. The resulting continuous map on the box has opposite face signs. Apply the Brouwer fixed point theorem to the coordinatewise projection of the identity minus this map onto the box. The signs force an interior fixed point, hence a common zero. Do this separately for O and E. The actual maps are continuous, strictly positive and distinct. By identifiability their record laws are distinct, and the one-round likelihood ratios have full interval support. Binary minimum error therefore strictly decreases with each additional round, by the argument in the Gaussian note. Thus the minimum is exactly $m$ for every pair.

Every sequence of such calibrated arrays converges to the constant squared-distance array $d_*$, since any limit point has every pair calibrated in the limiting experiment. In particular the smooth directions in O and E approach the **same** vectors. The temporary smooth maps in the two lists then differ by $o(m^{-1/2})$ in sup norm label by label.

## 5. Uniformity over all sample counts and the full-list gap

For $0\le n\le Cm$, the smooth parts of the two calibrated lists differ by $o(1)$ in total variation by a square-root-density bound and multiplication of affinities. Their mark parts on each proper subset are equivalent by toggling one omitted label. Composition of the randomizations from [the realization lemma](annular-signals.md) proves the desired two-way approximation uniformly on this range. No convergence of the smooth parts to a Gaussian in total variation on their original sample spaces is needed for this step.

For $n>Cm$, use the exact calibration $T_{ij}=m$. The [posterior sampling bound](pair-to-list.md) gives worst-case error at most

```math
\frac{M-1}{2}\left(\frac{\sqrt8}{3}\right)^C .
```

Estimate the label and simulate the other experiment at that label. The total variation error is at most the misidentification probability. First send $m$ to infinity for fixed $C$, then $C$ to infinity. This proves uniformity over all $n$, with a single bound uniform over the repetition count. There are only finitely many proper subsets for fixed $M$.

For the full experiments let $S_O(c),S_E(c)$ be the limiting optimal worst-case success functions. At time $c>0$ their Gaussian means have all squared separations $c d_*$. Each success function is continuous, starts at $1/M$ and tends to 1. Each strictly increases: one may retain the old observations, add independent increments, and on the event that both mark counts are zero the regular-simplex Gaussian success strictly improves. Equivalence between the two Gaussian increments and a single observation at combined time follows by an orthogonal sum-and-difference transform with one ancillary component. The marked Poisson increments can be pooled or split uniformly given their count.

By Section 3, $S_O(c)>S_E(c)$ at every positive finite time. Their unique $2/3$ crossing times therefore satisfy $c_O<c_E$. Use the convergence in Section 4 on each side of either crossing. Monotonicity in the number of rounds gives the claimed limits for the actual finite tables.

## 6. Limitations and audit priorities

This answers a fixed-$M$ question. It does not give a gap uniform as $M$ grows. The angular construction uses exponentially many slots in $M$. The positivity margin and the probability of a single mark can be very small. No claim of a useful numerical gap at 100 labels is intended.

The [finite certificate](../checks/proper_subsets.py) checks the slot permutations, the alternating maximum identity and repeated finite-channel examples. It does not prove the stochastic limit. A reader auditing the written argument should check the covariance centering and integrated moment estimates in the realization lemma, the direction of each simulation, and the distinction between equal binary thresholds and identical binary experiments. The earlier Lean status of [Y73](../topics/Y73.md) does not transfer to these new statements.
