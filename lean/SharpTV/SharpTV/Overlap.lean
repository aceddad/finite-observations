import SharpTV.OverlapAux
import SharpTV.Cauchy

noncomputable section
open MeasureTheory
open scoped BigOperators
namespace SharpTV

/-- The common Cauchy parameter encodes the overlap of two products. -/
theorem prod_overlap {ι : Type*} [Fintype ι] (p q : ι → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1) (hq : ∀ i, q i ∈ Set.Icc (0:ℝ) 1) :
    (∫ u, ∏ i, charBit (p i) (q i) u ∂cauchy) = ((1-binTV p q : ℝ):ℂ) :=
  prod_overlap_of_phase cauchy_phase p q hp hq

end SharpTV
