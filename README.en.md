# Finite Observations

[中文首页](README.md) · [Reading and verification guide in Chinese](GUIDE.md) · [New results and proof status](RESULTS.md) · [Topic catalogue](ROADMAP.md) · [Prior work](REFERENCES.md) · [Evidence and corrections](EVIDENCE.md)

How accurately can we recover a quantity from partial observations? What must we retain to reach a given accuracy? This repository pairs selected mathematical results with Lean 4 proofs, written arguments and exact Python checks. Most notes are in Chinese.

**The value of choosing the second question.** Two equally likely states, one fixed signal and a menu of fresh follow-ups. Choosing after seeing the first signal can improve optimal success by at most $(3-2\sqrt 2)/2$, about **8.58 percentage points**. We give the sharp curve for every fixed-plan error, a binary construction and [Lean proofs](lean/TwoQueries/README.md). [Statement and equality cases](mathematics/two-queries.md) · [Near equality](mathematics/two-stability.md) · [Unequal priors](mathematics/two-prior.md) · [Exact checks](checks/two_queries.py)

**One lottery for all priors.** A [planar construction](mathematics/query-lottery.md) selects at most two queries and a mixing weight before the prior or first signal is specified. Draw just one query. The loss from the posterior-optimal choice is at most the same 8.58 percentage points, with a sharp constant. [Exact menu solver](checks/query_lottery.py) · [Lean scalar estimates](lean/TwoQueries/TwoQueries/Lottery.lean). The geometric reduction is a written argument for review.

**Reconstructing the experiment from testing times.** When even the easiest distinct pair takes increasingly many trials and the state count stays fixed, a [fourth-root criterion](mathematics/inverse-table.md) characterizes Gaussian reconstruction from one integer per pair and query. The criterion requires observation laws. The reconstruction uses only the tables. [Realization on equidistant sphere maps](mathematics/inverse-sphere.md) gives relative recovery and, under an interior margin, simultaneous exact integer times. These are written arguments for independent review. [Exact distance checks](checks/inverse_table.py) · [Lean proofs of finite steps](lean/ObservationBounds/README.md)

**Pairwise versus full identification.** Keep one reference fixed. Each round consists of three independent triples of sphere points at three mixture ratios. Only the pairwise inner products within each triple are observed. With success at least $2/3$ for each possible truth, the worst ratio of sample sizes for exact identification among $M$ known densities and for the hardest promised pair is $\Theta(\log M)$. On any admissible affine family of dimension $d$ with nonempty relative interior it is $\Theta(\min(\log M,d))$. See the [construction](mathematics/pair-to-list.md), [pairwise budget profile](mathematics/pair-profile.md) and [dimension bounds](mathematics/dimension.md) for the precise assumptions and written proofs in Chinese.

**Fixed image distance.** The logarithmic gap persists when every pair of original densities is exactly 1/2 apart in integrated absolute distance. The [construction](mathematics/fixed-separation.md) uses a continuous walk on sign vectors with prescribed local means. [Exact path checks](checks/fixed_separation.py)

**Same 100-map distances and same hardest-pair budget.** For every sufficiently large integer $k$, two constructions have all source distances equal to 1/2 and hardest-pair budget exactly $k$. Their full budgets divided by $k$ converge to approximately **5.040** and **23.711**. The entire tables of pairwise testing times need not match. [Written proof and sharp weak-signal bound](mathematics/gaussian-100.md) · [Interval certificate](checks/gaussian_100.py)

[A rare-event construction](mathematics/rare-caps.md) shows why the weak-signal assumption matters. [Spherical energy by layer](mathematics/visible-energy.md) extends the equal-distance construction beyond a common axis.

**Research argument for review.** Even if every pair has the same exact binary sample size at one success threshold, shared rare signals can produce a strict excess over the weak-signal Gaussian bound. The [proof and audit questions](mathematics/beyond-gaussian.md) give a qualitative gap, without a numerical estimate of its size.

**Top-list accuracy.** Agreement on every binary restriction allows an **81 percentage point** gap in top-one success among 100 candidates, even though mean ranks agree. Our [profile theorem](mathematics/top-r.md) describes the joint differences at all list lengths under a common prior through a moment problem on the integers. It recovers the known top-one envelope and gives an [exact solver](checks/top_r.py) for each list length.

**From binary tests to all proper subproblems.** The [angular-window construction](mathematics/annular-signals.md) and [proper-subset argument](mathematics/proper-subsets.md) describe two families on the same device that become equivalent on every proper restriction, uniformly in the repetition count, but have different asymptotic full-identification budgets. This is a written argument for review. Only the [finite parity identities](lean/ParityMarks/README.md) are checked in Lean.

**Adaptive queries.** For a common finite tree of experiments on a fixed hidden state, we give a [horizon-independent comparison](mathematics/adaptive-comparison.md) of optimal values in terms of pairwise Hellinger distances and the concentration of evidence. The bound also applies to stopping before a finite deadline. [Exact four-query checks](checks/adaptive_queries.py) accompany the written argument for review.

**Simulation with feedback.** The [extension to interactive clients](mathematics/causal-simulation.md) gives one online simulator for all clients with the same bound. Under two states and an erasure source, the [exact formula](mathematics/causal-erasure.md) includes an example with zero error for either preannounced schedule but error $1/12$ for one simulator serving all clients. [Exact check](checks/causal.py)

## Optimal number of occupied reference layers

For fixed $D$, how many nonconstant degrees of one known reference suffice to recover the first $D$ spherical harmonic layers with uniform $O(1/n)$ squared risk from three mixtures, even if the unknown measure has arbitrarily high frequencies? For $D=10$ the minimum is **nine**. Degrees 11–19 work together. The theorem concerns a rate at fixed $D$, not conditioning as $D$ grows.

[Statement and proof](mathematics/reference-layers.md) · [Exact witness](checks/anchor10.json) · [Cartesian check](checks/anchor_cartesian.py)

**Noise amplification.** For unknown densities in $[1/2,3/2]$ and references at most $0<a\le1/2$ from uniform in sup norm with nonconstant degrees above $D$, the optimized worst-case squared risk is $\Theta(\min(1,D^5/(na^4)))$. With unrestricted spectral support, matching bounds hold for $n\ge D^5/a^6$. [Energy budget](mathematics/reference-noise.md) · [Bounded construction](mathematics/bounded-design.md) · [Sharper lower bound](mathematics/equal-shell-packing.md) · [Exact checks at degree 10](checks/anchor_trace.py)

## Covering bounds from affine sections

A bound for sets in a Euclidean unit ball with at most $K$ path components on generic sections through codimension $n$ (including zero), and empty generic higher-codimension sections, **independent of ambient dimension**. The [written proof](mathematics/affine-slices.md) discusses the fixed-parameter reading of Zhang and Kileel's Conjecture 2.8 in preprint v4. A [Lean theorem](lean/AffineSlices/AffineSlices.lean) gives a larger constant for i.i.d. equations or for rigid images of each fixed flat under a common law of motions. [Proof scope and replay](lean/AffineSlices/README.md)

## A sharp bound for independent observations

Under each of two hypotheses, suppose the observations are independent. Let $\delta_i$ be the total variation distance between the two laws of observation $i$, normalized to lie in $[0,1]$. Write $D$ for the total variation distance between the joint laws. For any finite number of observations,

```math
D \ge \underbrace{(2\Phi(1)-1)}_{\approx\,0.68268949}
\min\left\lbrace 1,\sqrt{\sum_i\delta_i^2}\right\rbrace.
```

Here $\Phi$ is the standard normal CDF. **The coefficient is optimal.** For example, when the squared distances sum to one, the best equal-prior test has accuracy at least **84.13%**. Finite families of binary observations can approach this limit arbitrarily closely.

[Lean theorem](lean/SharpTV/SharpTV.lean#L57) · [Lower bound](lean/SharpTV/SharpTV.lean#L27) · [Sharpness witnesses](lean/SharpTV/SharpTV.lean#L42) · [Verification record](lean/SharpTV/VERIFICATION.md)

To rebuild, use the toolchain specified in [lean-toolchain](lean/SharpTV/lean-toolchain) and the pinned Mathlib revision in [lakefile.toml](lean/SharpTV/lakefile.toml). The first build needs access to dependencies.

~~~sh
cd lean/SharpTV
lake update
lake exe cache get
lake build SharpTV
lake env lean --run audit/Replay.lean
~~~

## Three results to explore

| Result | Scope | Materials |
|---|---|---|
| **How many cycle moments suffice?** | Sample uniformly on a convex spherical polygon in the two-sphere. For the fixed reproducing kernel of spherical polynomials of degree at most $d\ge1$, one mean per cycle length determines the worst RMS amplification at exactly $(d+1)^2$ consecutive orders starting at 1. | [Upper and lower bounds](mathematics/S9.md) |
| **Pairwise equivalence can hide a decision gap.** | Two instruments are equivalent on every pair of inputs. For eight equally likely three-bit strings, one predicts a fixed bit with success $3/4$ after one observation. The other reaches only $85/128$ after two. | [Model and derivation](mathematics/Y76.md) · [Enumeration](checks/eight.py) |
| **Two-round integer comparison.** | Each party announces the unique maximizer of $m$ scores, then sends one bit after seeing both announcements. For $m\ge2$, the largest input alphabet has size $3m-1$ with affine scores and $4m-3$ with quadratic scores. | [Proof](mathematics/score-curves.md) · [Decision table](checks/curve.json) · [Checker](checks/curve_comparison_326.py) |

## Reproduce and search

Run from the repository root with Python 3.11+ and the standard library.

~~~sh
python -IB checks/eight.py
python -IB checks/query_lottery.py --example
python -IB checks/quadratic_sweep_326.py 3
python -IB find.py "cycle moments"
python -IB find.py FO12 --to FO10
python -IB find.py Y8 --to S9
python -IB find.py --refs Kontorovich
python -IB check.py
~~~

The first command prints exact success probabilities of `9/16`, `85/128` and `813/1024` for one, two and three queries. The last command checks links, dependencies, selected calculations and Lean source hashes. For separate Lean builds, follow the instructions in each [proof project](GUIDE.md#如何复验).

For offline browsing, extract the repository and open `index.html`. The offline map and search combine the original [326 topics](ROADMAP.md) with [24 later entries](RESULTS.md), including experiments, counterexamples and open questions. Each card separates the verification status in the original project from evidence shipped here. English keywords cover selected entries. The [original](INDEX.json) and [supplementary](results.json) indexes distinguish mathematical prerequisites (`requires`) from background references (`background`).

## Citation and contributions

Use [CITATION.cff](CITATION.cff) and include the topic ID, file and declaration, for example `P2 · lean/SharpTV/SharpTV.lean · SharpTV.bestConstant`. Credit the [original sources](REFERENCES.md) for results you use. Corrections and counterexamples are welcome. The project uses AI assistance and has not undergone comprehensive independent peer review.

**Licensing**　Code and Lean proofs use the [MIT License](LICENSES/MIT.txt). Research notes, written proofs and catalogue data use [CC BY 4.0](LICENSES/CC-BY-4.0.txt). See [scope and suggested attribution](LICENSE). Third-party works retain their own terms.

[Contributing](CONTRIBUTING.md) · [Open questions](OPEN_PROBLEMS.md) · [Research background](RESEARCH.md)
