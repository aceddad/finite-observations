import SharpTV.Defs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! A single-crossing estimate for all real moments of order at least one. -/
noncomputable section
open MeasureTheory Set
namespace SharpTV

theorem coupled_bounds {d w : ℝ} (hd : 0 < d) (hw : d ≤ w) (hw1 : w ≤ 1) (u : ℝ) :
    coupled d w u ∈ Icc (0:ℝ) 1 := by
  have hw0 := lt_of_lt_of_le hd hw
  have den : 0 < w^2 + d^2*u^2 := by positivity
  unfold coupled
  constructor
  · rw [sub_nonneg, div_le_iff₀ den]
    have e1 : 0 ≤ w*(w-d^2) :=
      mul_nonneg hw0.le (by nlinarith [hw.trans hw1])
    have e2 := mul_nonneg (sq_nonneg (d*u)) (sub_nonneg.mpr hw1)
    nlinarith only [e1,e2]
  · exact sub_le_self _ (by positivity)

lemma coupled_cont {d w : ℝ} (hw : 0 < w) : Continuous (coupled d w) := by
  unfold coupled
  have h : ∀ u : ℝ, w^2 + d^2*u^2 ≠ 0 := fun u => by positivity
  exact continuous_const.sub (Continuous.div (by fun_prop) (by fun_prop) h)

lemma coupled_one {d u : ℝ} :
    coupled d 1 u = (1-d^2)/(1+d^2*u^2) := by
  unfold coupled
  have h : 0 < 1+d^2*u^2 := by positivity
  simp only [one_pow,mul_one]
  field_simp
  ring

private lemma power_line {x y h m : ℝ} (hm : 1 ≤ m) (hx : 0 ≤ x) (_hy : 0 ≤ y)
    (hh : 0 ≤ h) (side : (h ≤ y ∧ y ≤ x) ∨ (x ≤ y ∧ y ≤ h)) :
    y^m + m*h^(m-1)*(x-y) ≤ x^m := by
  have c : Continuous (fun z : ℝ => z^m) := continuous_id.rpow_const (fun _ => Or.inr (by linarith))
  have d : ∀ z : ℝ, HasDerivAt (fun x : ℝ => x^m) (m*z^(m-1)) z :=
    fun z => Real.hasDerivAt_rpow_const (.inr hm)
  rcases lt_trichotomy y x with H|H|H
  · obtain ⟨t,ht,e⟩ := exists_hasDerivAt_eq_slope (fun z : ℝ => z^m)
      (fun z => m*z^(m-1)) H c.continuousOn (fun z _ => d z)
    have le : h ≤ t := by rcases side with h|h <;> linarith [ht.1]
    have le' := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hh le (sub_nonneg.mpr hm)) (show 0 ≤ m by linarith)
    have l := (le_div_iff₀ (sub_pos.mpr H)).mp (le'.trans_eq e)
    linarith
  · simp [H]
  · obtain ⟨t,ht,e⟩ := exists_hasDerivAt_eq_slope (fun z : ℝ => z^m)
      (fun z => m*z^(m-1)) H c.continuousOn (fun z _ => d z)
    have le : t ≤ h := by rcases side with h|h <;> linarith [ht.2]
    have le' := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (hx.trans ht.1.le) le (sub_nonneg.mpr hm)) (show 0 ≤ m by linarith)
    have l := (div_le_iff₀ (sub_pos.mpr H)).mp (e.symm.trans_le le')
    linarith

private lemma crossing {d w : ℝ} (hd : 0 < d) (hw : d ≤ w) (hw1 : w ≤ 1) (u : ℝ) :
    let h := (1-d^2)/(1+w)
    (h ≤ coupled d w u ∧ coupled d w u ≤ coupled d 1 u) ∨
    (coupled d 1 u ≤ coupled d w u ∧ coupled d w u ≤ h) := by
  have hw0 := lt_of_lt_of_le hd hw
  have den : 0 < w^2 + d^2*u^2 := by positivity
  have den1 : 0 < 1 + d^2*u^2 := by positivity
  have diff : coupled d 1 u - coupled d w u =
      d^2 * (1+u^2) * (1-w) * (w-d^2*u^2) /
      ((w^2+d^2*u^2)*(1+d^2*u^2)) := by
    rw [coupled_one]
    unfold coupled
    field_simp
    ring
  have line : coupled d w u - (1-d^2)/(1+w) =
      (w^2-d^2)*(w-d^2*u^2)/((1+w)*(w^2+d^2*u^2)) := by
    unfold coupled
    field_simp
    ring
  have hn : 0 ≤ w^2-d^2 := by nlinarith
  have kn : 0 ≤ 1-w := sub_nonneg.mpr hw1
  dsimp
  rcases le_total (d^2*u^2) w with h|h
  · left
    have hn' := sub_nonneg.mpr h
    constructor
    · rw [← sub_nonneg, line]
      positivity
    · rw [← sub_nonneg, diff]
      positivity
  · right
    have hn' := sub_nonpos.mpr h
    constructor
    · rw [← sub_nonpos, diff]
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
        (by positivity) hn') (by positivity)
    · rw [← sub_nonpos, line]
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hn hn') (by positivity)

theorem coupled_integrable {μ : Measure ℝ} [IsFiniteMeasure μ] {d w m : ℝ}
    (hd : 0 < d) (hw : d ≤ w) (hw1 : w ≤ 1) (hm : 0 ≤ m) :
    Integrable (fun u => (coupled d w u)^m) μ := by
  have c := (coupled_cont (d := d) (hd.trans_le hw)).rpow_const (p := m) (fun _ => .inr hm)
  refine (integrable_const (1:ℝ)).mono' c.aestronglyMeasurable (ae_of_all _ fun u => ?_)
  have h := coupled_bounds hd hw hw1 u
  rw [Real.norm_of_nonneg (Real.rpow_nonneg h.1 m)]
  exact Real.rpow_le_one h.1 h.2 hm

theorem coupled_convex_order {μ : Measure ℝ} [IsFiniteMeasure μ] {d w m : ℝ}
    (hd : 0 < d) (hw : d ≤ w) (hw1 : w ≤ 1) (hm : 1 ≤ m)
    (he : (∫ u, coupled d 1 u ∂μ) = ∫ u, coupled d w u ∂μ) :
    (∫ u, (coupled d w u)^m ∂μ) ≤ ∫ u, (coupled d 1 u)^m ∂μ := by
  have hd1 := hw.trans hw1
  let h := (1-d^2)/(1+w)
  let a := m*h^(m-1)
  have hh : 0 ≤ h := div_nonneg (by nlinarith) (by linarith)
  have im : 0 ≤ m := by linarith
  have i1 : Integrable (coupled d 1) μ := by
    simpa using coupled_integrable (μ := μ) hd hd1 le_rfl (m := 1) zero_le_one
  have iw : Integrable (coupled d w) μ := by
    simpa using coupled_integrable (μ := μ) hd hw hw1 (m := 1) zero_le_one
  have hineq := integral_mono ((coupled_integrable (μ := μ) hd hw hw1 im).add
    ((i1.sub iw).const_mul a)) (coupled_integrable hd hd1 le_rfl im)
    (fun u => power_line hm (coupled_bounds hd hd1 le_rfl u).1
      (coupled_bounds hd hw hw1 u).1 hh (crossing hd hw hw1 u))
  change (∫ x, (coupled d w x)^m + a * (coupled d 1 x - coupled d w x) ∂μ) ≤ _ at hineq
  have idiff : Integrable (fun x => coupled d 1 x - coupled d w x) μ := i1.sub iw
  rw [integral_add (coupled_integrable hd hw hw1 im) (idiff.const_mul a),
    integral_const_mul, integral_sub i1 iw, he, sub_self, mul_zero, add_zero] at hineq
  exact hineq

end SharpTV
