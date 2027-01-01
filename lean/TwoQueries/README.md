# TwoQueries · The sharp gain from one adaptive choice

[中文介绍](../../mathematics/two-queries-zh.md) · [Proof in context](../../mathematics/two-queries.md) · [Verification record](verification.json)

Two equally likely states, a fixed first signal and a menu of fresh second experiments. Fixing the second query in advance still allows the final decision to use **both** observations. The optimal increase in average correct probability from selecting the query after the first signal is

```math
(3-2\sqrt2)/2.
```

At fixed total error $R$ of the best preannounced query the exact smallest possible adaptive total error is $2R^2/(1+R)$. Total error is the sum of the two state-conditional error probabilities. At equal prior the error probability is half of this sum.

## Where to read the statements

- [Model](TwoQueries/Model.lean) defines `risk` by the sum of the pointwise minima of the two joint mass functions. `best_test` constructs a branch-optimal pair of errors. `two_query_bound` proves the full curve for arbitrary finite report alphabets and any contingent choice function, including $R=0,1$. The menu type need not be finite for this implication.
- [Sharp](TwoQueries/Sharp.lean) defines the two binary experiments. `valid_example` checks the probability laws. `sharp_example` gives both fixed errors and the attaining plan for each $R$. `maximal_gain` bounds the correct-probability difference for any fixed optimizer and any contingent plan. `maximal_gain_attained` proves optimality of the contingent plan and the exact peak difference.
- [Clip](TwoQueries/Clip.lean), [Bounds](TwoQueries/Bounds.lean) and [Scalar](TwoQueries/Scalar.lean) prove the intermediate inequalities.

- [Stability](TwoQueries/Stability.lean) proves an additional inequality for an arbitrary menu. `menu_stability` is the quantitative residual (1) in [the stability note](../../mathematics/two-stability.md). The linear-order conclusions and the comparisons by randomization are written arguments.

- [Prior](TwoQueries/Prior.lean) gives the sharp prior-dependent product inequality for two first replies, its attaining parameters and the equal-prior envelope. [Three](TwoQueries/Three.lean) verifies the rational counterexample for three first replies. In these two modules the first weights include the priors, so `risk` is the average error probability. The extension by grouping decisions and the minimax implication are discussed in the [prior note](../../mathematics/two-prior.md).

- [Lottery](TwoQueries/Lottery.lean) verifies the scalar bounds for three geometric cases in the [prior-independent lottery](../../mathematics/query-lottery.md). The passage from the experiments to a polygon, the selection of two vertices and the full statistical guarantee are written arguments.

The identification of a minimum of two masses with optimal binary decision error, and the passage from randomized policies to mixtures of deterministic plans, are explained in the written note. The Lean results work directly with the finite overlap sums. The classification of **all** equality cases and the application to [online simulation](../../mathematics/causal-erasure.md) are separate written arguments.

## Rebuild

Use the toolchain and [pinned Mathlib](lakefile.toml). From this directory run

~~~sh
lake update
lake exe cache get
lake build TwoQueries
lake env lean audit/Axioms.lean
lake env lean --run audit/Replay.lean
~~~

The recorded run used Lean 4.19.0 directly against the pinned shared Mathlib with an empty output directory and warnings treated as errors. [Thirty-two named results](audit/Axioms.lean) use only `propext`, `Classical.choice` and `Quot.sound`. [Kernel replay](audit/Replay.lean) rechecked 96 local declarations in ten modules, including definitions and helpers. Compiler stages, four named summation specializations and one named natural-number cast specialization are excluded. The root repository check verifies source hashes against the saved report and does not rerun Lean.
