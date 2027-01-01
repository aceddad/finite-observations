# Finite Observations

[中文首页](README.md) · [Topic catalogue](ROADMAP.md) · [Prior work](REFERENCES.md) · [Evidence and corrections](EVIDENCE.md)

How accurately can we recover a quantity from partial observations? What must we retain to reach a given accuracy? This repository pairs selected mathematical results with Lean 4 proofs, written arguments and exact Python checks. Most notes are in Chinese.

**Pairwise versus full identification.** For a fixed reference and three mixtures on the sphere, the worst ratio of the sample sizes for exact identification among $M$ known maps and for the hardest promised pair grows as $\Theta(\log M)$. A construction with 100 maps gives a ratio above 2.18. [Written proof in Chinese](mathematics/pair-to-list.md) · [Exact checks](checks/pair_list.py)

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
python -IB checks/quadratic_sweep_326.py 3
python -IB find.py "cycle moments"
python -IB find.py Y8 --to S9
python -IB find.py --refs Kontorovich
python -IB check.py
~~~

The first command prints exact success probabilities of `9/16`, `85/128` and `813/1024` for one, two and three queries. The last command checks links, dependencies, selected calculations and Lean source hashes. Rebuilding the proof requires the separate Lean commands above.

For offline browsing, extract the repository and open `index.html`. The [catalogue](ROADMAP.md) covers 326 topics, including experiments, counterexamples and open questions. Each card separates the verification status in the original project from evidence shipped here. English keywords cover selected entries. The [JSON index](INDEX.json) distinguishes mathematical prerequisites (`requires`) from background references (`background`).

## Citation and contributions

Use [CITATION.cff](CITATION.cff) and include the topic ID, file and declaration, for example `P2 · lean/SharpTV/SharpTV.lean · SharpTV.bestConstant`. Credit the [original sources](REFERENCES.md) for results you use. Corrections and counterexamples are welcome. The project uses AI assistance and has not undergone comprehensive independent peer review.

**Licensing**　Code and Lean proofs use the [MIT License](LICENSES/MIT.txt). Research notes, written proofs and catalogue data use [CC BY 4.0](LICENSES/CC-BY-4.0.txt). See [scope and suggested attribution](LICENSE). Third-party works retain their own terms.

[Contributing](CONTRIBUTING.md) · [Open questions](OPEN_PROBLEMS.md) · [Research background](RESEARCH.md)
