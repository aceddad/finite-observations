import SharpTV.SharpnessAux
import SharpTV.BitMoment

/-!
# Sharpness for arbitrary larger real constants

Every witness is a genuine finite product on a family of copies of Bool.
The size is exactly one. Thus the same examples defeat a larger constant
even if one only tests the inequality on that level set.
-/

noncomputable section
open MeasureTheory
namespace SharpTV

/-- The complementary pair of size-one witnesses in every even dimension. -/
theorem even_witness (k : ℕ) (hk : 1 ≤ k) :
    ∃ (P Q : Fin (2*k) → Measure Bool),
      (∀ i, IsProbabilityMeasure (P i)) ∧ (∀ i, IsProbabilityMeasure (Q i)) ∧
      size (fun i => tv (P i) (Q i)) = 1 ∧
      tv (Measure.pi P) (Measure.pi Q) = central (k:ℝ) := by
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  obtain ⟨hd,hd1⟩ := even_scale hk
  obtain ⟨P,Q,hP,hQ,hcoord,hprod⟩ :=
    even_product_of_moment hd hd1 (bit_moment_symm hk' hd hd1)
  exact ⟨P,Q,hP,hQ,even_size hk _ hcoord,hprod⟩

/-- Sharpness of gaussC over all finite products. -/
theorem sharp (c : ℝ) (hc : gaussC < c) :
    ∃ (n : ℕ) (P Q : Fin n → Measure Bool),
      (∀ i, IsProbabilityMeasure (P i)) ∧ (∀ i, IsProbabilityMeasure (Q i)) ∧
      size (fun i => tv (P i) (Q i)) = 1 ∧ tv (Measure.pi P) (Measure.pi Q) < c := by
  obtain ⟨k,hk,hkc⟩ := exists_even_index c hc
  obtain ⟨P,Q,hP,hQ,hs,he⟩ := even_witness k hk
  exact ⟨2*k,P,Q,hP,hQ,hs,he.trans_lt hkc⟩

end SharpTV
