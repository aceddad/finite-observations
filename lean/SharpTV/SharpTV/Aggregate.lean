import SharpTV.Overlap
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith

/-! The weighted integral step. Zero coordinates are allowed. The
pointwise weighted AM-GM bound suffices, without a separate normalization
of each of the integrands in the generalized Hölder inequality. -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators Classical
namespace SharpTV

variable {ι : Type*} [Fintype ι]

theorem aggregate (p q v : ι → ℝ) (b : ℝ)
    (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) (hq : ∀ i, q i ∈ Icc (0 : ℝ) 1)
    (hn : ∀ i, 0 ≤ v i) (hsum : ∑ i, v i = 1)
    (hbound : ∀ i u, ‖charBit (p i) (q i) u‖ ≤ 1)
    (hi : ∀ i, Integrable (fun u => ‖charBit (p i) (q i) u‖ ^ (v i)⁻¹) cauchy)
    (h : ∀ i, 0 < v i →
        (∫ u, ‖charBit (p i) (q i) u‖ ^ (v i)⁻¹ ∂cauchy) < 1 - b) :
    b < binTV p q := by
  let z (i : ι) (u : ℝ) := ‖charBit (p i) (q i) u‖ ^ (v i)⁻¹
  have hmajor (u : ℝ) :
      ‖∏ i, charBit (p i) (q i) u‖ ≤ ∑ i, v i * z i u := by
    rw [norm_prod]
    refine le_trans ?_ (Real.geom_mean_le_arith_mean_weighted
      Finset.univ v (fun i => z i u) (fun i _ => hn i) hsum
        (fun i _ => Real.rpow_nonneg (norm_nonneg _) _))
    apply Finset.prod_le_prod (fun i _ => norm_nonneg _)
    intro i _
    change ‖charBit (p i) (q i) u‖ ≤ (z i u) ^ v i
    unfold z
    rcases (hn i).eq_or_lt with he|he
    · rw [← he, Real.rpow_zero]
      exact hbound i u
    · rw [← Real.rpow_mul (norm_nonneg _), inv_mul_cancel₀ he.ne', Real.rpow_one]
  have hinter (i : ι) : Integrable (fun u => v i * z i u) cauchy := (hi i).const_mul (v i)
  have hcmp : ‖∫ u, ∏ i, charBit (p i) (q i) u ∂cauchy‖ ≤
      ∫ u, ∑ i, v i * z i u ∂cauchy :=
    norm_integral_le_of_norm_le
      (integrable_finset_sum _ (fun i _ => hinter i)) (ae_of_all _ hmajor)
  rw [prod_overlap p q hp hq, Complex.norm_real, Real.norm_eq_abs,
    integral_finset_sum _ (fun i _ => hinter i)] at hcmp
  simp_rw [integral_const_mul] at hcmp
  have witness : ∃ i ∈ Finset.univ, 0 < v i := by
    by_contra! ht
    have h0 : ∑ i, v i = 0 :=
      Finset.sum_eq_zero (fun i hi => le_antisymm (ht i hi) (hn i))
    linarith
  have hlt : ∑ i, v i * (∫ u, z i u ∂cauchy) < ∑ i, v i * (1-b) := by
    apply Finset.sum_lt_sum
    · intro i _
      rcases (hn i).eq_or_lt with he|he
      · rw [← he, zero_mul, zero_mul]
      · exact (mul_lt_mul_of_pos_left (h i he) he).le
    · obtain ⟨i,hi',hpos⟩ := witness
      exact ⟨i,hi',mul_lt_mul_of_pos_left (h i hpos) hpos⟩
  rw [← Finset.sum_mul, hsum, one_mul] at hlt
  have hf := (le_abs_self _).trans_lt (hcmp.trans_lt hlt)
  linarith

end SharpTV
