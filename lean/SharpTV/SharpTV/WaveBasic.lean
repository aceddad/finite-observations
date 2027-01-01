import SharpTV.KernelDefs
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Positive-frequency moments of the Cayley transform

For a finite real measure with characteristic function exp(-b) at b ≥ 0,
multiplication by the Cayley transform acts on the integrals of all
nonnegative frequencies by the same real multiplier. This is the Laplace
representation of (1 - i a u)⁻¹ followed by Fubini.
-/
noncomputable section
open MeasureTheory Set
open scoped ComplexConjugate
namespace SharpTV

private theorem denom_wave_ne (a u : ℝ) :
    (1 - ↑(a * u) * Complex.I : ℂ) ≠ 0 := by
  intro h
  have h' := congrArg Complex.re h
  simp at h'

theorem continuous_wave (a : ℝ) : Continuous (wave a) := by
  unfold wave
  exact (continuous_const.div
    (continuous_const.sub ((Complex.continuous_ofReal.comp
      (continuous_const.mul continuous_id)).mul continuous_const))
    (denom_wave_ne a)).sub continuous_const

theorem norm_wave (a u : ℝ) : ‖wave a u‖ = 1 := by
  have h := denom_wave_ne a u
  have he : wave a u * (1 - ↑(a*u) * Complex.I) = conj (1 - ↑(a*u) * Complex.I) := by
    rw [wave, sub_mul, div_mul_cancel₀ _ h, one_mul]
    simp only [map_sub, map_one, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  have hn := congrArg norm he
  rw [norm_mul, Complex.norm_conj] at hn
  exact mul_right_cancel₀ (norm_ne_zero_iff.mpr h) (hn.trans (one_mul _).symm)

namespace WaveProof

private def mixed (a b : ℝ) (k : ℕ) (u : ℝ) :=
  phase b u * wave a u ^ k

private def kernel (a b : ℝ) (k : ℕ) (t u : ℝ) : ℂ :=
  (Real.exp (-t) : ℂ) * mixed a (b + a*t) k u

private theorem norm_mixed (a b : ℝ) (k : ℕ) (u : ℝ) : ‖mixed a b k u‖ = 1 := by
  rw [mixed, phase, norm_mul, Complex.norm_exp_ofReal_mul_I, norm_pow, norm_wave,
    one_pow, one_mul]

private theorem continuous_mixed (a : ℝ) (k : ℕ) :
    Continuous (fun z : ℝ × ℝ => mixed a z.1 k z.2) := by
  unfold mixed phase
  exact (Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp (continuous_fst.mul continuous_snd)).mul
      continuous_const)).mul (((continuous_wave a).comp continuous_snd).pow k)

private theorem int_mixed {μ : Measure ℝ} [IsFiniteMeasure μ] (a b : ℝ) (k : ℕ) :
    Integrable (mixed a b k) μ := by
  refine (integrable_const (1:ℝ)).mono' ?_ ?_
  · exact ((continuous_mixed a k).comp
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · filter_upwards with u
    exact le_of_eq (norm_mixed a b k u)

private theorem int_kernel {μ : Measure ℝ} [IsFiniteMeasure μ] (a b : ℝ) (k : ℕ) :
    Integrable (Function.uncurry (kernel a b k))
      ((volume.restrict (Ioi (0:ℝ))).prod μ) := by
  have hfirst : Integrable (fun t : ℝ => Real.exp (-t)) (volume.restrict (Ioi 0)) :=
    integrableOn_exp_neg_Ioi 0
  have hsecond : Integrable (fun _ : ℝ => (1:ℝ)) μ := integrable_const _
  refine (hfirst.mul_prod hsecond).mono' ?_ ?_
  · have hc₁ : Continuous (fun z : ℝ × ℝ => (Real.exp (-z.1) : ℂ)) := by fun_prop
    have hc₂ : Continuous (fun z : ℝ × ℝ => (b + a*z.1, z.2)) := by fun_prop
    have hc := hc₁.mul ((continuous_mixed a k).comp hc₂)
    change Continuous (Function.uncurry (kernel a b k)) at hc
    exact hc.aestronglyMeasurable
  · filter_upwards with z
    change ‖(Real.exp (-z.1) : ℂ) * mixed a (b + a*z.1) k z.2‖ ≤ Real.exp (-z.1) * 1
    rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le, norm_mixed]

private theorem integrate_time (a b : ℝ) (k : ℕ) (u : ℝ) :
    (∫ t in Ioi (0:ℝ), kernel a b k t u) =
    (mixed a b (k+1) u + mixed a b k u) / 2 := by
  let s : ℂ := -1 + ↑(a*u) * Complex.I
  have hs : s.re < 0 := by simp [s]
  calc
    _ = ∫ t : ℝ in Ioi 0, mixed a b k u * Complex.exp (s * t) := by
      refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
      unfold kernel mixed phase s
      rw [mul_left_comm, Complex.ofReal_exp]
      have h : (↑((b+a*t)*u) : ℂ) * Complex.I + ↑(-t) =
          ↑(b*u) * Complex.I + (-1 + ↑(a*u)*Complex.I) * ↑t := by
        push_cast
        ring
      rw [← mul_assoc, ← Complex.exp_add, h, Complex.exp_add]
      ring
    _ = _ := by
      rw [integral_const_mul, integral_exp_mul_complex_Ioi hs 0]
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
      unfold s
      rw [show (-1 + ↑(a*u) * Complex.I : ℂ) =
        -(1 - ↑(a*u) * Complex.I) by ring, neg_div_neg_eq]
      have step : (1:ℂ) / (1 - ↑(a*u) * Complex.I) = (wave a u + 1) / 2 := by
        unfold wave
        ring
      rw [step]
      unfold mixed
      rw [pow_succ]
      ring

private theorem integrate_freq {μ : Measure ℝ} [IsFiniteMeasure μ]
    {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (k : ℕ) (c : ℂ)
    (ih : ∀ z : ℝ, 0 ≤ z →
      (∫ u, mixed a z k u ∂μ) = (Real.exp (-z) : ℂ) * c) :
    (∫ t in Ioi (0:ℝ), ∫ u, kernel a b k t u ∂μ) =
    (↑(Real.exp (-b)) * c) * (1 / (1 + (a:ℂ))) := by
  let s : ℂ := -(1 + (a:ℂ))
  have hs : s.re < 0 := by
    simp [s]
    exact lt_trans (neg_neg_of_pos ha) zero_lt_one
  calc
    _ = ∫ t : ℝ in Ioi 0, (↑(Real.exp (-b)) * c) * Complex.exp (s * t) := by
      refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
      have ht' : 0 < t := ht
      unfold kernel
      rw [integral_const_mul, ih (b+a*t) (add_nonneg hb (mul_pos ha ht').le)]
      unfold s
      simp only [Complex.ofReal_exp]
      rw [← mul_assoc, ← Complex.exp_add]
      have h : ((↑(-t) : ℂ) + ↑(-(b+a*t))) =
          ↑(-b) + -(1 + (a:ℂ))*↑t := by
        push_cast
        ring
      rw [h, Complex.exp_add]
      ring
    _ = _ := by
      rw [integral_const_mul, integral_exp_mul_complex_Ioi hs 0]
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, s, neg_div_neg_eq]

theorem mixed_integral {μ : Measure ℝ} [IsFiniteMeasure μ]
    (law : ∀ b : ℝ, 0 ≤ b → (∫ u, phase b u ∂μ) = (Real.exp (-b) : ℂ))
    {a : ℝ} (ha : 0 < a) (k : ℕ) :
    ∀ b : ℝ, 0 ≤ b →
      (∫ u, phase b u * wave a u ^ k ∂μ) =
        (Real.exp (-b) : ℂ) * ↑(((1-a)/(1+a))^k) := by
  induction k with
  | zero =>
    intro b hb
    simpa using law b hb
  | succ k ih =>
    intro b hb
    change (∫ u, mixed a b (k+1) u ∂μ) = _
    have h := integral_integral_swap (int_kernel (μ := μ) a b k)
    simp_rw [integrate_time] at h
    rw [integrate_freq ha hb k (↑(((1-a)/(1+a))^k)) ih, integral_div,
      integral_add (int_mixed a b (k+1)) (int_mixed a b k)] at h
    have hprev : (∫ u, mixed a b k u ∂μ) = _ := ih b hb
    rw [hprev] at h
    rw [eq_div_iff (by norm_num : (2:ℂ) ≠ 0)] at h
    rw [eq_sub_iff_add_eq.mpr h.symm]
    rw [pow_succ]
    have hn : (1 + (a:ℂ)) ≠ 0 := by
      exact_mod_cast (show (1 + a) ≠ 0 from (by positivity))
    push_cast
    field_simp
    ring

end WaveProof
end SharpTV
