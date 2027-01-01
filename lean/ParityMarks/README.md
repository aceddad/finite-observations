# ParityMarks · the finite part of the angular-window comparison

[中文直觉](../../mathematics/proper-zh.md) · [Proof in context](../../mathematics/proper-subsets.md) · [Lean source](ParityMarks.lean) · [Axiom and replay report](verification.json)

Given a nonempty finite set of labels $I$, weights $w_i\ge0$, base $b\ge0$ and increment $u\ge0$, a report $S$ gives score $(b+u)w_i$ to labels in $S$ and $bw_i$ to others. Take the largest score in $I$.

- `proper` proves that the odd and even sums of *any* real-valued function of the report restricted to a proper subset agree.
- `alternating_max` proves that the sum of the maximum scores on odd reports minus the sum on even reports equals $\max(0,(b+u)\min w-b\max w)$.
- `positive_gap_iff` proves the exact strictness condition.

The short proof pairs each report omitting a label of minimum weight with the report adding it. Whenever the starting report is nonempty, adding a minimum-weight label cannot improve the maximum. Only the empty report and the singleton survive. For `proper` use an omitted label instead.

These identities are for finite sums. The spherical realization, passage to Poisson marks, experiment comparison, repeated observations and simultaneous calibration are written arguments outside the Lean file.

## Rebuild

From this directory, with Lean 4.19.0 and the pinned Mathlib revision available, run

~~~sh
lake update
lake exe cache get
lake build ParityMarks
lake env lean audit/Axioms.lean
lake env lean --run audit/Replay.lean
~~~

The project was checked via direct Lean invocations into a clean build directory, using the same toolchain and shared upstream library. Four entry points were audited. The replay rechecks local kernel declarations in a base containing only upstream imports. It excludes compiler stages and enumerated specializations for filtering, sums and maxima. See [the exact exclusions](audit/Replay.lean).
