# AffineSlices · covering from affine sections

[English proof](../../mathematics/affine-slices.md) · [中文导读](../../mathematics/slices-zh.md) · [Main theorem](AffineSlices.lean) · [Recorded checksums and audit](verification.json)

For a set in the unit ball of a finite-dimensional real inner product space, let a row $(w,t)$ mean the equation $\langle w,x\rangle=t$. Take any probability measure on rows that assigns positive mass to each nonempty open subset of row space. Assume that for $j=0,\ldots,n$ almost every system of $j$ independent rows cuts the set into at most $K$ path components, and almost every system of $n+1$ rows misses it. For every positive radius the theorem produces a finite set of centers in the set, with **open** balls covering it and with

```math
|S|\le K\left(1+\frac{512(n+1)}{\varepsilon}\right)^n .
```

The point set need not be closed. For $j=0$ the condition is imposed on the set itself. The formal predicate `Few` bounds the size of each finite collection of representatives no two of which can be joined by a path in that section.

**An alternative theorem.** `AffineSlices.rigid_covering` uses any nonzero law of rigid motions. For each fixed set of $j$ equations with independent normals, assume that almost every motion gives the required section bound for that flat. One common law is used for all flats, but the exceptional set can depend on the flat. This gives the same displayed bound. See [the proof of the reduction](Slice/Motion.lean) and [the written measure-class identification](../../mathematics/affine-slices.md).

## Check the proof

Lean 4.19.0 and the Mathlib commit in [lakefile.toml](lakefile.toml) are pinned. From this directory, with the corresponding toolchain and dependencies available, run

~~~sh
lake update
lake exe cache get
lake build AffineSlices
lake env lean audit/Axioms.lean
lake env lean --run audit/Replay.lean
~~~

The recorded build used the same pinned Lean and Mathlib via direct Lean invocations, with a fresh project output directory and warnings as errors. It did not rebuild upstream Mathlib. The checksums normalize source line endings to LF.

| Module | What to check |
|---|---|
| [Signs](Slice/Signs.lean) | A nondecreasing quartic potential selects a normal that works for at least one pair in sixteen. |
| [Sweep](Slice/Sweep.lean) | Integrating over offsets yields the factor 256. Strictly cut endpoints still straddle after a small perturbation. |
| [Reach](Slice/Reach.lean) | A continuous path has a first exit to the required distance. |
| [Packing](Slice/Packing.lean) | Transfer a finite packing to one section, then induct on the remaining number of cuts. |
| [Motion](Slice/Motion.lean) | A countable dense tree gives the needed nested condition for a common law of rigid motions. |
| [AffineSlices](AffineSlices.lean) | Turn the packing into a finite internal net and derive the nested condition from simultaneous product-measure conditions. |

The [axiom check](audit/Axioms.lean) reports only `propext`, `Classical.choice` and `Quot.sound` on ten entry points. The [replay](audit/Replay.lean) imports only upstream modules and resubmits local kernel declarations. It excludes compiler-only entries consisting of generated code stages, two recursion implementations and two specializations for finite sums. The replay uses the same Lean kernel. Neither the identification of the invariant affine-flat measure with the appropriate class of equations nor the two sharper bounds in the English note are part of this formalization.
