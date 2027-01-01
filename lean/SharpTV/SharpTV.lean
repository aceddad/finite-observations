import SharpTV.Lower
import SharpTV.Sharpness

/-!
# The sharp universal constant in total variation tensorization

The coordinates are independent given either hypothesis. They can have different
observation spaces and arbitrary probability laws. TV is normalized to [0,1].
The lower bound holds in arbitrary universes. Optimality already follows on
finite products of two-point observation spaces.
-/
noncomputable section
open MeasureTheory Set
namespace SharpTV

/-- Standard normal distribution function, written without a probability-library alias. -/
def Phi (t : ℝ) : ℝ :=
  ∫ x : ℝ in Iic t, Real.exp (-(x^2)/2) / Real.sqrt (2 * Real.pi)

theorem gaussC_eq : gaussC = 2 * Phi 1 - 1 := gaussC_eq_normal

section Arbitrary
variable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
variable (P Q : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (P i)]
  [∀ i, IsProbabilityMeasure (Q i)]

theorem lower :
    (2 * Phi 1 - 1) * min 1 (Real.sqrt (∑ i, tv (P i) (Q i) ^ 2)) ≤
      tv (Measure.pi P) (Measure.pi Q) := by
  rw [← gaussC_eq]
  exact product_lower P Q

theorem strictLower (h : 0 < Real.sqrt (∑ i, tv (P i) (Q i) ^ 2)) :
    (2 * Phi 1 - 1) * min 1 (Real.sqrt (∑ i, tv (P i) (Q i) ^ 2)) <
      tv (Measure.pi P) (Measure.pi Q) := by
  rw [← gaussC_eq]
  exact product_strict P Q h

end Arbitrary

/-- A larger coefficient fails for a finite Bernoulli example of Euclidean size 1. -/
theorem counterexample (c : ℝ) (hc : 2 * Phi 1 - 1 < c) :
    ∃ (n : ℕ) (P Q : Fin n → Measure Bool),
      (∀ i, IsProbabilityMeasure (P i)) ∧ (∀ i, IsProbabilityMeasure (Q i)) ∧
      Real.sqrt (∑ i, tv (P i) (Q i) ^ 2) = 1 ∧
      tv (Measure.pi P) (Measure.pi Q) < c := by
  rw [← gaussC_eq] at hc
  exact sharp c hc

/-- All valid coefficients on finite families of small measurable spaces. -/
def valid : Set ℝ := {c | ∀ (n : ℕ) (X : Fin n → Type) [∀ i, MeasurableSpace (X i)]
    (P Q : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (P i)]
    [∀ i, IsProbabilityMeasure (Q i)],
    c * min 1 (Real.sqrt (∑ i, tv (P i) (Q i) ^ 2)) ≤ tv (Measure.pi P) (Measure.pi Q)}

/-- Optimality in the literal order-theoretic sense. -/
theorem bestConstant : IsGreatest valid (2 * Phi 1 - 1) := by
  constructor
  · intro n X m P Q hP hQ
    exact lower P Q
  · intro c hc
    by_contra! h
    obtain ⟨n,P,Q,hP,hQ,hs,ht⟩ := counterexample c h
    have bound := @hc n (fun _ => Bool) (fun _ => inferInstance) P Q hP hQ
    rw [hs, min_self, mul_one] at bound
    exact (not_lt_of_ge bound) ht

#print axioms SharpTV.lower
#print axioms SharpTV.strictLower
#print axioms SharpTV.counterexample
#print axioms SharpTV.bestConstant

end SharpTV
