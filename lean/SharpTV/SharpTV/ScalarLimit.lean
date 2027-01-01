import SharpTV.ScalarBasic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
The limiting half-Gaussian integral. The positive part in rescaled makes
all functions live on the same domain. The tail vanishes for each fixed
m > 1. No integrability claim is made for m = 1 on the full half-line.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace SharpTV

namespace Scalar

def rescaled (m x : ℝ) : ℝ := (max (1 - x^2 / (2*m)) 0) ^ (m-1)

lemma rescaled_continuous {m : ℝ} (hm : 1 ≤ m) : Continuous (rescaled m) := by
  apply (Real.continuous_rpow_const (sub_nonneg.mpr hm)).comp
    (show Continuous (fun x : ℝ => max (1 - x^2 / (2*m)) 0) by fun_prop)

lemma rescaled_zero {m x : ℝ} (hm : 1 < m) (hx : Real.sqrt (2*m) < x) :
    rescaled m x = 0 := by
  have hp : 0 < 2*m := by linarith
  have hz : 2*m ≤ x^2 := by nlinarith [Real.sq_sqrt hp.le, Real.sqrt_nonneg (2*m)]
  have : 1-x^2/(2*m) ≤ 0 := sub_nonpos.mpr ((one_le_div hp).mpr hz)
  unfold rescaled
  rw [max_eq_right this, Real.zero_rpow (by linarith : m-1 ≠ 0)]

lemma rescaled_le {m : ℝ} (hm : 2 ≤ m) (x : ℝ) :
    ‖rescaled m x‖ ≤ Real.exp (-(1/4:ℝ)*x^2) := by
  have hp : 0 < 2*m := by linarith
  unfold rescaled
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (le_max_right _ _) _)]
  rcases lt_or_ge 0 (1-x^2/(2*m)) with h | h
  · rw [max_eq_left h.le, Real.rpow_def_of_pos h, Real.exp_le_exp]
    have bound := Real.log_le_sub_one_of_pos h
    calc
      _ ≤ ((1-x^2/(2*m))-1)*(m-1) :=
        mul_le_mul_of_nonneg_right bound (by linarith)
      _ ≤ _ := by
        rw [show ((1-x^2/(2*m))-1)*(m-1) = -(x^2)*(m-1)/(2*m) by ring]
        rw [div_le_iff₀ hp]
        nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hm)]
  · rw [max_eq_right h, Real.zero_rpow (by linarith : m-1 ≠ 0)]
    exact (Real.exp_pos _).le

lemma rescaled_tendsto (x : ℝ) :
    Tendsto (fun m : ℝ => rescaled m x) atTop (𝓝 (Real.exp (-(x^2)/2))) := by
  have hbase : Tendsto (fun m : ℝ => 1 + (-(x^2)/2)/m) atTop (𝓝 1) := by
    simpa using
      (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := -(x^2)/2)).div_atTop (tendsto_id : Tendsto (id : ℝ → ℝ) atTop atTop))
  have h := (tendsto_one_plus_div_rpow_exp (-(x^2)/2)).div hbase one_ne_zero
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [hbase.eventually (Ioi_mem_nhds zero_lt_one)] with m hm
  change 0 < 1 + (-(x^2)/2)/m at hm
  unfold rescaled
  rw [show 1-x^2/(2*m) = 1+ (-(x^2)/2)/m by ring, max_eq_left hm.le,
      Real.rpow_sub_one hm.ne']
  rfl

lemma rescaled_integral_tendsto (s : Set ℝ) :
    Tendsto (fun m : ℝ => ∫ x in s, rescaled m x) atTop
      (𝓝 (∫ x : ℝ in s, Real.exp (-(x^2)/2))) := by
  apply MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun x : ℝ => Real.exp (-(1/4:ℝ)*x^2))
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with m hm
    exact (rescaled_continuous hm).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (2:ℝ)] with m hm
    exact Eventually.of_forall (rescaled_le hm)
  · exact (integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/4)).integrableOn
  · exact Eventually.of_forall rescaled_tendsto

lemma rescaled_eq {m x : ℝ} (hm : 1 < m) (hx : x ∈ Icc (0:ℝ) (Real.sqrt (2*m))) :
    rescaled m x = weight m (x / Real.sqrt (2*m)) := by
  have hp : 0 < 2*m := by linarith
  have hl : x^2 ≤ 2*m := by nlinarith [hx.1, hx.2, Real.sq_sqrt hp.le]
  have hle : 0 ≤ 1 - x^2 / (2*m) := sub_nonneg.mpr ((div_le_one hp).mpr hl)
  unfold rescaled weight
  rw [div_pow, Real.sq_sqrt hp.le, max_eq_left hle]

lemma rescaled_scale {m b : ℝ} (hm : 1 < m) (hb : 0 ≤ b) (hb' : b ≤ Real.sqrt (2*m)) :
    (∫ x in Ioc (0:ℝ) b, rescaled m x) =
    Real.sqrt (2*m) * primitive m (b / Real.sqrt (2*m)) := by
  have hp : 0 < 2*m := by linarith
  rw [← intervalIntegral.integral_of_le hb]
  calc
    _ = ∫ x in (0:ℝ)..b, weight m (x / Real.sqrt (2*m)) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hb]
      exact fun _ hx => rescaled_eq hm ⟨hx.1, hx.2.trans hb'⟩
    _ = _ := by
      rw [intervalIntegral.integral_comp_div (weight m) (Real.sqrt_pos_of_pos hp).ne',
        zero_div, smul_eq_mul]
      rfl

lemma central_ratio {m : ℝ} (hm : 1 < m) :
    central m =
      (∫ x in Ioc (0:ℝ) 1, rescaled m x) / (∫ x in Ioi (0:ℝ), rescaled m x) := by
  have hp : 0 < 2*m := by linarith
  have hr := Real.sqrt_pos_of_pos hp
  have den : (∫ x in Ioi (0:ℝ), rescaled m x) =
      Real.sqrt (2*m) * primitive m 1 := by
    rw [← Ioc_union_Ioi_eq_Ioi hr.le]
    rw [MeasureTheory.integral_union_eq_left_of_forall measurableSet_Ioi
        (fun x hx => rescaled_zero hm hx)]
    rw [rescaled_scale hm hr.le le_rfl, div_self hr.ne']
  rw [den, rescaled_scale hm zero_le_one (sqrt_gt hm.le).le, mul_div_mul_left _ _ hr.ne']
  rfl

lemma gauss_den_pos : 0 < ∫ x : ℝ in Ioi (0:ℝ), Real.exp (-(x^2)/2) := by
  have h : (fun x : ℝ => Real.exp (-(x^2)/2)) =
      (fun x : ℝ => Real.exp (-(1/2:ℝ)*x^2)) := by funext x; congr 1; ring
  rw [h, integral_gaussian_Ioi]
  positivity

end Scalar

open Scalar

theorem gaussC_pos : 0 < gaussC := by
  have h : 0 < ∫ x : ℝ in (0:ℝ)..1, Real.exp (-(x^2)/2) := by
    apply intervalIntegral.integral_pos zero_lt_one
    · exact (show Continuous (fun x : ℝ => Real.exp (-(x^2)/2)) by fun_prop).continuousOn
    · exact fun x _ => (Real.exp_pos _).le
    · exact ⟨0, ⟨le_rfl,zero_le_one⟩, Real.exp_pos _⟩
  exact div_pos h gauss_den_pos

theorem tendsto_central : Tendsto central atTop (𝓝 gaussC) := by
  unfold gaussC
  rw [intervalIntegral.integral_of_le zero_le_one]
  have h := (rescaled_integral_tendsto (Ioc 0 1)).div
    (rescaled_integral_tendsto (Ioi 0)) gauss_den_pos.ne'
  exact h.congr' ((eventually_gt_atTop (1:ℝ)).mono (fun _ hm => (central_ratio hm).symm))

end SharpTV
