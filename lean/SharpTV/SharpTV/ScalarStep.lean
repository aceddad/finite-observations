import SharpTV.ScalarBasic
import Mathlib.Analysis.SpecialFunctions.Integrals

/-!
The decrease from arbitrary real m to m+1 is proved directly on [s,z].
Here s = 1/√(2m+2), z = 1/√(2m). We integrate a quadratic minorant,
without making a second change of variables involving a square root.
-/
noncomputable section
open MeasureTheory Set
namespace SharpTV.Scalar

/-- A logarithmic minorant, valid even for 0 ≤ r < 1. -/
lemma minorant {a b c r : ℝ} (hc : 0 < c) (hcb : c ≤ b) (hba : b ≤ a)
    (hr : 0 ≤ r) :
    a ^ r * (1 - r/c * (a-b)) ≤ b ^ r := by
  have hb : 0 < b := lt_of_lt_of_le hc hcb
  have ha : 0 < a := hb.trans_le hba
  have hlog : -( (a-b) / c ) ≤ Real.log (b/a) := by
    calc
      _ ≤ -((a-b)/b) := neg_le_neg (div_le_div_of_nonneg_left (sub_nonneg.mpr hba) hc hcb)
      _ = -(a/b - 1) := by rw [sub_div, div_self hb.ne']
      _ ≤ -Real.log (a/b) := neg_le_neg (Real.log_le_sub_one_of_pos (by positivity))
      _ = Real.log (b/a) := by rw [Real.log_div ha.ne' hb.ne', Real.log_div hb.ne' ha.ne']; ring
  have hp : 1 - r/c * (a-b) ≤ (b/a)^r := by
    rw [Real.rpow_def_of_pos (by positivity : 0 < b/a)]
    calc
      _ = -((a-b)/c) * r + 1 := by ring
      _ ≤ Real.log (b/a) * r + 1 := add_le_add (mul_le_mul_of_nonneg_right hlog hr) le_rfl
      _ ≤ _ := Real.add_one_le_exp _
  rw [Real.div_rpow hb.le ha.le] at hp
  exact (mul_comm _ _).trans_le ((le_div_iff₀ (Real.rpow_pos_of_pos ha r)).mp hp)

/-- Exact expression for the integral of the chosen quadratic. -/
lemma quad_lower {m s z : ℝ} (hm : 1 ≤ m) (hs : 0 ≤ s) (hsz : s ≤ z) (hz : z < 1) :
    weight m s * ((z-s) - (m-1)/(1-z^2) * ((z^3-s^3)/3 - s^2*(z-s))) ≤
      ∫ x in s..z, weight m x := by
  let c := (m-1)/(1-z^2)
  let Q := fun x : ℝ => 1 - c * (x^2 - s^2)
  have hQ : Continuous Q := by unfold Q; fun_prop
  have iQ := hQ.intervalIntegrable s z (μ := volume)
  have hi : (∫ x in s..z, Q x) = (z-s) - c * ((z^3-s^3)/3 - s^2*(z-s)) := by
    have i1 : IntervalIntegrable (fun _ : ℝ => (1:ℝ)) volume s z := intervalIntegrable_const
    have i2 : IntervalIntegrable (fun x : ℝ => x^2) volume s z :=
      (continuous_id.pow 2).intervalIntegrable _ _
    have i3 : IntervalIntegrable (fun _ : ℝ => s^2) volume s z := intervalIntegrable_const
    unfold Q
    rw [intervalIntegral.integral_sub i1 ((i2.sub i3).const_mul c),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_sub i2 i3,
        integral_pow, intervalIntegral.integral_const,
        intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    norm_num
    ring_nf
    simp
  change weight m s * ((z-s) - c * _) ≤ _
  rw [← hi, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hsz (iQ.const_mul _) (weight_ii hm s z)
  intro x hx
  have hpos : 0 < 1-z^2 := by nlinarith
  have h1 : 1-z^2 ≤ 1-x^2 := by nlinarith [hx.1, hx.2]
  have h2 : 1-x^2 ≤ 1-s^2 := by nlinarith [hx.1]
  have h := minorant hpos h1 h2 (sub_nonneg.mpr hm)
  rw [show 1-s^2-(1-x^2) = x^2-s^2 by ring] at h
  exact h

/-- Rational remainder after setting h=z/s. -/
lemma remainder_pos {h : ℝ} (h1 : 1 < h) (h2 : h^2 ≤ 2) :
    0 < (h-1)
        - ((1/(h^2-1)-1)/(1-(h^2-1)/2)) * ((h^2-1)/(2*h^2))
          * ((h^3-1)/3 - (h-1))
        - (1-(h^2-1)/(2*h^2))/(2*(1/(h^2-1))) := by
  have h0 : 0 < h := by linarith
  have hp : 0 < h^2-1 := by nlinarith
  have hq : 0 < 3-h^2 := by linarith
  have hpoly : 0 < 3*h^3+h^2-3*h+7 := by
    nlinarith [mul_pos h0 hp]
  calc
    _ < (h-1)^3 * (3*h^3+h^2-3*h+7) / (12*h^2*(3-h^2)) := by
      have : 0 < h-1 := by linarith
      positivity
    _ = _ := by
      rw [show 1-(h^2-1)/2 = (3-h^2)/2 by ring]
      field_simp [hq.ne', hp.ne', h0.ne']
      ring

lemma num_strict {m s z : ℝ} (hm : 1 ≤ m) (hs : 0 < s) (hz : 0 < z)
    (es : s^2 = 1/(2*(m+1))) (ez : z^2 = 1/(2*m)) :
    s*(1-s^2)/(2*m) < (z-s) - (m-1)/(1-z^2) * ((z^3-s^3)/3 - s^2*(z-s)) := by
  have hm0 : 0 < m := by linarith
  let h := z/s
  have hh : h^2 = 1 + 1/m := by
    unfold h
    rw [div_pow, es, ez]
    field_simp
    ring
  have h0 : 0 < h := by unfold h; positivity
  have h1 : 1 < h := by nlinarith [show 0 < 1/m by positivity]
  have h2 : h^2 ≤ 2 := by
    have : 1/m ≤ 1 := (div_le_one hm0).mpr hm
    linarith
  have ha : h^2 - 1 = 1/m := by linarith
  have hb : m = 1/(h^2-1) := by rw [ha]; simp
  have ec : z^2 = (h^2-1)/2 := by rw [ez, ha]; ring
  have ed : s^2 = (h^2-1)/(2*h^2) := by
    rw [es, ha, hh]
    field_simp
  have e : z = s*h := (mul_div_cancel₀ _ hs.ne').symm
  have hgap : 0 < (h-1) - ((m-1)/(1-z^2))*s^2*((h^3-1)/3-(h-1)) -
      (1-s^2)/(2*m) := by
    rw [ec, ed, hb]
    exact remainder_pos h1 h2
  have hmul := mul_pos hs hgap
  rw [e] at hmul ⊢
  apply sub_pos.mp
  convert hmul using 1
  ring

lemma central_step {m : ℝ} (hm : 1 ≤ m) : central (m+1) < central m := by
  let s := 1 / Real.sqrt (2 * (m+1))
  let z := 1 / Real.sqrt (2 * m)
  have hm0 : 0 < m := by linarith
  have hm1 : 1 ≤ m+1 := by linarith
  have hs : 0 < s := by unfold s; positivity
  have hz : 0 < z := by unfold z; positivity
  have hsl : s < 1 := radius_lt hm1
  have hzl : z < 1 := radius_lt hm
  have hsz : s ≤ z := by
    unfold s z
    exact div_le_div_of_nonneg_left zero_le_one (by positivity)
      (Real.sqrt_le_sqrt (by linarith))
  have hw : 0 < weight m s :=
    Real.rpow_pos_of_pos (by nlinarith : 0 < 1-s^2) _
  have hc : weight m s * (1-s^2) = (1-s^2)^m := by
    unfold weight
    rw [Real.rpow_sub_one (by nlinarith : 1-s^2 ≠ 0), div_mul_cancel₀ _ (by nlinarith)]
  have hnum := num_strict hm hs hz (rad_sq hm1) (rad_sq hm)
  have hj : s*(1-s^2)^m/(2*m) < ∫ x in s..z, weight m x := by
    calc
      _ = weight m s * (s*(1-s^2)/(2*m)) := by rw [← hc]; ring
      _ < _ := lt_of_lt_of_le (mul_lt_mul_of_pos_left hnum hw)
        (quad_lower hm hs.le hsz hzl)
  have hsum := prim_adjacent hm s z
  change betaCDF (m+1) s < betaCDF m z
  rw [recurrence hm hs.le hsl.le]
  change primitive m s / primitive m 1 + _ < primitive m z / primitive m 1
  rw [← div_div, ← add_div]
  apply div_lt_div_of_pos_right _ (prim_pos hm)
  linarith only [hsum, hj]

end SharpTV.Scalar
