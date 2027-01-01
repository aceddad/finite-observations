# ObservationBounds · Finite parts of the comparison and reconstruction proofs

[中文导读](../../mathematics/inverse-zh.md) · [Project root](ObservationBounds.lean) · [Verification record](verification.json)

| Lean module | What is proved | Application |
|---|---|---|
| [Contrast](ObservationBounds/Contrast.lean) | Atomic contrast inequalities, the finite-sum bounds $K\le\xi$, $\xi^2\le4 h^2K$ and $h^6\le4\xi^2$, and the exact fourth-power identity for three affinities | [Binary diagnostic](../../mathematics/inverse-table.md) |
| [Cycle](ObservationBounds/Cycle.lean) | A four-point inequality in every finite Euclidean dimension, the sharp relative squared-distance correction $1/3$, the planar square and the exact line realization of each triple | [Four-name obstruction](../../mathematics/inverse-sphere.md) |
| [Tree](ObservationBounds/Tree.lean) | The single-step affinity identity, its telescoping sum over finite histories, and the bound by eight times the initial mass | [Cumulative charge](../../mathematics/adaptive-comparison.md) |

In `Contrast`, the inputs $x_i,y_i$ are the fourth roots of two probability mass functions. The notation $h^6$ denotes the cube of the squared Hellinger distance in the convention of the note. Zero masses are allowed. In `Tree`, the product of square-root probabilities is already represented by a weight. The assumptions specify normalization at each history, the equation for the total mass of the next level and a local inequality for the charge. The lemma proves the resulting cumulative bound. It does not construct the stochastic process or derive the local analytic comparison.

**Outside Lean.** General integrals, the limit theorem, the simulation games, Gaussian smoothing, the matrix fit for arbitrary tables, integer calibration and the sphere construction remain written proofs.

## Rebuild and audit

Use Lean 4.19.0 with the Mathlib revision in [lakefile.toml](lakefile.toml). From this directory run

~~~sh
lake update
lake exe cache get
lake build ObservationBounds
lake env lean audit/Axioms.lean
lake env lean --run audit/Replay.lean
~~~

The recorded run used direct invocations of the pinned Lean compiler and a fresh local output directory, with warnings treated as errors. [Eleven named results](audit/Axioms.lean) have only `propext`, `Classical.choice` and `Quot.sound` in their axiom reports. [Replay](audit/Replay.lean) starts with upstream imports only. It checks local kernel declarations again and rejects local axioms. The excluded compiler entries are stage declarations and two specialized summation routines for `distSq`. The 21 local declarations across four modules include definitions and auxiliary lemmas.

The root repository check compares hashes and the saved audit. It does not recompile Lean.
