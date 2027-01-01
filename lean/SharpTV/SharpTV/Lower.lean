import SharpTV.Measure
import SharpTV.Scalar
import SharpTV.Aggregate
import SharpTV.BitMoment

/-! The strict inequality for all finite nontrivial experiments.
Only the index type is finite. The observations need not be discrete. -/

noncomputable section
open MeasureTheory Set
open scoped BigOperators Classical
namespace SharpTV

private theorem single_strict {p q R : ℝ} (hp : p ≤ 1) (hq : 0 ≤ q) (hpq : q < p)
    (hd1 : p-q < 1) (hR : 0 < R) (hsmall : 2*(p-q)^2 ≤ R^2) :
    (∫ u, ‖charBit p q u‖ ^ (((p-q)^2/R^2)⁻¹) ∂cauchy) <
      1 - gaussC * min 1 R := by
  have hd := sub_pos.mpr hpq
  let m := ((p-q)^2/R^2)⁻¹ / 2
  have hm : 1 ≤ m := by
    dsimp [m]
    rw [inv_div]
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    apply (le_div_iff₀ (by positivity : 0 < (p-q)^2)).mpr
    linarith
  have h2 : 2*m = ((p-q)^2/R^2)⁻¹ := by unfold m; ring
  have he : Real.sqrt (2*m)*(p-q) = R := by
    rw [h2,inv_div,Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hR.le, Real.sqrt_sq hd.le]
    exact div_mul_cancel₀ _ hd.ne'
  rw [← h2]
  apply lt_of_le_of_lt (bit_moment_le hq hp hpq hd1 hm)
  apply sub_lt_sub_left
  have hl := betaCDF_lower hm hd hd1
  rw [he] at hl
  rw [mul_comm gaussC]
  exact lt_of_lt_of_le
    (mul_lt_mul_of_pos_left (gaussC_lt_central hm) (lt_min zero_lt_one hR)) hl

private theorem large_strict {R x : ℝ} (hR : 0 < R) (hx : 0 ≤ x)
    (h : R^2 ≤ 2*x^2) :
    gaussC * min 1 R < x := by
  have hle : R ≤ Real.sqrt 2 * x := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    exact h
  calc
    gaussC * min 1 R ≤ gaussC * R := mul_le_mul_of_nonneg_left (min_le_right _ _) gaussC_pos.le
    _ < (1 / Real.sqrt 2) * R := mul_lt_mul_of_pos_right gaussC_lt_inv_sqrt_two hR
    _ ≤ x := by
      rw [one_div, inv_mul_le_iff₀ (by positivity : 0 < Real.sqrt 2)]
      exact hle

variable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
variable (P Q : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (P i)]
  [∀ i, IsProbabilityMeasure (Q i)]

/-- Strict lower bound whenever the vector of one-round distances is nonzero. -/
theorem product_strict (hR : 0 < size (fun i => tv (P i) (Q i))) :
    gaussC * min 1 (size (fun i => tv (P i) (Q i))) <
      tv (Measure.pi P) (Measure.pi Q) := by
  let d := fun i => tv (P i) (Q i)
  let R := size d
  change 0 < R at hR
  by_cases big : ∃ i, R^2 ≤ 2*(d i)^2
  · obtain ⟨i,hi⟩ := big
    exact (large_strict hR (tv_nonneg _ _) hi).trans_le (tv_le_pi P Q i)
  push_neg at big
  by_cases full : ∃ i, 1 ≤ d i
  · obtain ⟨i,hi⟩ := full
    have hC : gaussC < 1 := by
      refine gaussC_lt_inv_sqrt_two.trans ?_
      rw [div_lt_iff₀ (by positivity : 0 < Real.sqrt 2), one_mul]
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg (2:ℝ)]
    exact ((mul_le_of_le_one_right gaussC_pos.le (min_le_left _ _)).trans_lt hC).trans_le
      (hi.trans (tv_le_pi P Q i))
  push_neg at full
  let v := fun i => (d i)^2/R^2
  have hn : ∀ i, 0 ≤ v i := fun i => div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hsum : ∑ i, v i = 1 := by
    have hs : R^2 = ∑ i, (d i)^2 := Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    unfold v
    rw [← Finset.sum_div, ← hs, div_self (by positivity)]
  obtain ⟨p,q,hp,hq,he,hle⟩ := binaryReduction P Q
  apply lt_of_lt_of_le _ hle
  refine aggregate p q v _ hp hq hn hsum (fun i => norm_charBit_le (hp i) (hq i))
    (fun i => bit_power_integrable (hp i) (hq i) (inv_nonneg.mpr (hn i))) ?_
  intro i hi
  have hd : 0 < d i := by
    rcases (tv_nonneg (P i) (Q i)).eq_or_lt with h|h
    · have z : d i = 0 := h.symm
      simp [v, z] at hi
    · exact h
  have de : p i - q i = d i := he i
  have h := single_strict (hp i).2 (hq i).1
    (sub_pos.mp (show 0 < p i - q i by rw [de]; exact hd)) (by rw [de]; exact full i) hR
    (by rw [de]; exact (big i).le)
  rw [de] at h
  exact h

/-- Finite products of arbitrary, possibly different, probability spaces. -/
theorem product_lower :
    gaussC * min 1 (size (fun i => tv (P i) (Q i))) ≤
      tv (Measure.pi P) (Measure.pi Q) := by
  have h := Real.sqrt_nonneg (∑ i, tv (P i) (Q i) ^ 2)
  change 0 ≤ size (fun i => tv (P i) (Q i)) at h
  rcases h.eq_or_lt with h|h
  · rw [← h, min_eq_right zero_le_one, mul_zero]
    exact tv_nonneg _ _
  · exact (product_strict P Q h).le

end SharpTV
