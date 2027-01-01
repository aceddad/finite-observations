import SharpTV.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Elementary properties of the central beta integral. The exponent is real:
the later application of Hölder's inequality does not give integer parameters.
-/
noncomputable section
open MeasureTheory Set
namespace SharpTV

namespace Scalar

def weight (m x : ℝ) : ℝ := (1 - x ^ 2) ^ (m - 1)
def primitive (m d : ℝ) : ℝ := ∫ x in (0:ℝ)..d, weight m x

lemma weight_continuous {m : ℝ} (hm : 1 ≤ m) : Continuous (weight m) := by
  exact (Real.continuous_rpow_const (sub_nonneg.mpr hm)).comp
    (continuous_const.sub (continuous_id.pow 2))

lemma weight_ii {m : ℝ} (hm : 1 ≤ m) (a b : ℝ) :
    IntervalIntegrable (weight m) volume a b :=
  (weight_continuous hm).intervalIntegrable _ _

lemma weight_nonneg (m : ℝ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    0 ≤ weight m x := by
  apply Real.rpow_nonneg
  nlinarith [hx.1,hx.2]

lemma prim_pos {m : ℝ} (hm : 1 ≤ m) :
    0 < primitive m 1 := by
  apply intervalIntegral.integral_pos zero_lt_one (weight_continuous hm).continuousOn
  · exact fun x hx => weight_nonneg m ⟨hx.1.le,hx.2⟩
  · exact ⟨0, ⟨le_rfl,zero_le_one⟩, by simp [weight]⟩

lemma prim_adjacent {m : ℝ} (hm : 1 ≤ m) (a b : ℝ) :
    primitive m a + (∫ x in a..b, weight m x) = primitive m b :=
  intervalIntegral.integral_add_adjacent_intervals (weight_ii hm _ _) (weight_ii hm _ _)

lemma prim_mono {m a b : ℝ} (hm : 1 ≤ m) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    primitive m a ≤ primitive m b := by
  have h : 0 ≤ ∫ x in a..b, weight m x :=
    intervalIntegral.integral_nonneg hab fun _ hx =>
      weight_nonneg m ⟨ha.trans hx.1, hx.2.trans hb⟩
  exact (le_add_of_nonneg_right h : primitive m a ≤ _).trans_eq (prim_adjacent hm a b)

lemma prim_scale (m t : ℝ) :
    primitive m t = t * ∫ x in (0:ℝ)..1, weight m (t*x) := by
  simpa only [smul_eq_mul, mul_zero, mul_one, primitive] using
    (intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) (weight m) t).symm

lemma scale_mono {m a b : ℝ} (hm : 1 ≤ m) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (∫ x in (0:ℝ)..1, weight m (b*x)) ≤ ∫ x in (0:ℝ)..1, weight m (a*x) := by
  have int (t : ℝ) : IntervalIntegrable (fun x => weight m (t*x)) volume 0 1 :=
    ((weight_continuous hm).comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  apply intervalIntegral.integral_mono_on zero_le_one (int b) (int a)
  intro x hx
  have hl := mul_nonneg ha hx.1
  have hle := mul_le_mul_of_nonneg_right hab hx.1
  have hhi : b*x ≤ 1 := mul_le_one₀ hb hx.1 hx.2
  apply Real.rpow_le_rpow _ _ (sub_nonneg.mpr hm) <;> nlinarith

lemma sqrt_gt {m : ℝ} (hm : 1 ≤ m) : 1 < Real.sqrt (2*m) := by
  rw [Real.lt_sqrt zero_le_one]
  linarith

lemma radius_lt {m : ℝ} (hm : 1 ≤ m) : 1 / Real.sqrt (2*m) < 1 :=
  (div_lt_one (by linarith [sqrt_gt hm] : 0 < Real.sqrt (2*m))).mpr (sqrt_gt hm)

lemma rad_sq {m : ℝ} (hm : 1 ≤ m) : (1 / Real.sqrt (2*m)) ^ 2 = 1 / (2*m) := by
  rw [div_pow, one_pow, Real.sq_sqrt (by linarith : 0 ≤ 2*m)]

lemma weight_next (m x : ℝ) : weight (m+1) x = (1-x^2)^m := by
  simp only [weight, add_sub_cancel_right]

lemma recurrence_raw {m s : ℝ} (hm : 1 ≤ m) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    (2*m+1) * primitive (m+1) s - (2*m) * primitive m s = s * (1-s^2)^m := by
  let g (x : ℝ) := x * (1-x^2)^m
  let dg (x : ℝ) := (2*m+1) * weight (m+1) x - (2*m) * weight m x
  have hnext : 1 ≤ m+1 := by linarith
  have gcont : Continuous g := continuous_id.mul
    ((Real.continuous_rpow_const (by linarith : 0 ≤ m)).comp
      (continuous_const.sub (continuous_id.pow 2)))
  have int1 := (weight_ii hnext 0 s).const_mul (2*m+1)
  have int2 := (weight_ii hm 0 s).const_mul (2*m)
  have der (x : ℝ) (hx : x ∈ Ioo (0:ℝ) s) : HasDerivAt g (dg x) x := by
    have h : 0 < 1-x^2 := by nlinarith [hx.1, hx.2]
    have hbase : HasDerivAt (fun y : ℝ => 1-y^2) (-(2*x)) x := by
      simpa using ((hasDerivAt_id' x).pow 2).const_sub 1
    have hd := (hasDerivAt_id' x).mul (hbase.rpow_const (p := m) (Or.inr hm))
    convert hd using 1
    dsimp only [dg]
    rw [weight_next]
    unfold weight
    have hp : (1-x^2)^m = (1-x^2)^(m-1) * (1-x^2) := by
      rw [Real.rpow_sub_one h.ne', div_mul_cancel₀ _ h.ne']
    rw [hp]
    ring
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs
    gcont.continuousOn der (int1.sub int2)
  dsimp only [g, dg] at key
  rw [intervalIntegral.integral_sub int1 int2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, zero_mul, sub_zero] at key
  exact key

lemma recurrence {m s : ℝ} (hm : 1 ≤ m) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    betaCDF (m+1) s = betaCDF m s + s * (1-s^2)^m / (2*m*primitive m 1) := by
  have h := recurrence_raw hm hs hs1
  have h1 := recurrence_raw hm (s := 1) zero_le_one le_rfl
  have hm0 : 0 < m := by linarith
  rw [one_pow, sub_self, Real.zero_rpow hm0.ne', mul_zero] at h1
  have hden : (2*m+1) * primitive (m+1) 1 = 2*m*primitive m 1 := sub_eq_zero.mp h1
  change primitive (m+1) s / primitive (m+1) 1 = primitive m s / primitive m 1 + _
  have hp := prim_pos hm
  have hk : 2*m+1 ≠ 0 := by positivity
  rw [← mul_div_mul_left (primitive (m+1) s) (primitive (m+1) 1) hk, hden]
  rw [show (2*m+1)*primitive (m+1) s = 2*m*primitive m s + s*(1-s^2)^m by linarith]
  rw [add_div, mul_div_mul_left _ _ (by positivity : 2*m ≠ 0)]

end Scalar

open Scalar

theorem betaDen_pos {m : ℝ} (hm : 1 ≤ m) :
    0 < ∫ x : ℝ in (0:ℝ)..1, (1-x^2)^(m-1) := prim_pos hm

theorem central_one : central 1 = 1 / Real.sqrt 2 := by
  simp [central, betaCDF]

theorem betaCDF_lower {m d : ℝ} (hm : 1 ≤ m) (hd : 0 < d) (hd1 : d < 1) :
    min 1 (Real.sqrt (2*m)*d) * central m ≤ betaCDF m d := by
  let k := Real.sqrt (2*m)
  have hk : 1 < k := sqrt_gt hm
  have hk0 : 0 < k := by linarith
  have hden := prim_pos hm
  change min 1 (k*d) * (primitive m (1/k) / primitive m 1) ≤ primitive m d / primitive m 1
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hden.le
  rcases le_total d (1/k) with hsmall | hlarge
  · rw [min_eq_right (by rw [mul_comm]; exact (le_div_iff₀ hk0).mp hsmall),
      prim_scale m (1/k), prim_scale m d]
    have hle := scale_mono hm hd.le hsmall (radius_lt hm).le
    convert mul_le_mul_of_nonneg_left hle hd.le using 1
    field_simp
    ring
  · rw [min_eq_left (by rw [mul_comm]; exact (div_le_iff₀ hk0).mp hlarge), one_mul]
    exact prim_mono hm (by positivity) hlarge hd1.le

end SharpTV
