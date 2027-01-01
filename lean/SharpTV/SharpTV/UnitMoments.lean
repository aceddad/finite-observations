import SharpTV.KernelDefs
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The real parts of two unit-modulus functions have identical laws
if all their nonnegative Fourier moments agree. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ComplexConjugate
namespace SharpTV
namespace UnitMoments

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]
variable {z w : ℝ → ℂ}

private lemma re_bound {a : ℂ} (ha : ‖a‖ = 1) : a.re ∈ Icc (-1 : ℝ) 1 :=
  abs_le.mp (Complex.abs_re_le_norm a |>.trans_eq ha)

private lemma unit_id (a : ℂ) (ha : ‖a‖ = 1) (k : ℕ) :
    (a^(k+1)).re * a.re = ((a^(k+2)).re + (a^k).re) / 2 := by
  have he : a * conj a = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ha]; norm_num
  have h : a^(k+1) * (a + conj a) = a^(k+2) + a^k := by
    rw [mul_add, pow_succ a (k+1), pow_succ a k, mul_assoc (a^k) a (conj a), he, mul_one]
  rw [Complex.add_conj] at h
  have h' := congrArg Complex.re h
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    Complex.add_re] at h'
  linarith

private def fn (z : ℝ → ℂ) (n k : ℕ) (x : ℝ) : ℝ :=
  (z x ^ k).re * (z x).re ^ n

private lemma fn_int (hc : Continuous z) (hn : ∀ x, ‖z x‖ = 1) (n k : ℕ) :
    Integrable (fn z n k) μ := by
  have h : Continuous (fn z n k) := by unfold fn; fun_prop
  refine (integrable_const (1 : ℝ)).mono' h.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  dsimp [fn]
  rw [abs_mul, abs_pow]
  have h1 : |(z x ^ k).re| ≤ 1 := by simpa [norm_pow, hn] using Complex.abs_re_le_norm (z x^k)
  have h2 : |(z x).re| ≤ 1 := (Complex.abs_re_le_norm _).trans_eq (hn x)
  exact (mul_le_mul h1 (pow_le_one₀ (abs_nonneg _) h2) (by positivity) zero_le_one).trans_eq
    (one_mul _)

private lemma recurrence (hc : Continuous z) (hn : ∀ x, ‖z x‖ = 1) (n k : ℕ) :
    (∫ x, fn z (n+1) (k+1) x ∂μ) =
      ((∫ x, fn z n (k+2) x ∂μ) + (∫ x, fn z n k x ∂μ)) / 2 := by
  rw [← integral_add (fn_int hc hn _ _) (fn_int hc hn _ _), ← integral_div]
  apply integral_congr_ae
  filter_upwards with x
  dsimp [fn]
  rw [pow_succ (z x).re, mul_comm ((z x).re ^ n), ← mul_assoc, unit_id _ (hn x)]
  ring

private lemma mixed (cz : Continuous z) (cw : Continuous w)
    (hz : ∀ x, ‖z x‖ = 1) (hw : ∀ x, ‖w x‖ = 1)
    (h : ∀ k : ℕ, (∫ x, z x ^ k ∂μ) = ∫ x, w x ^ k ∂μ) (n k : ℕ) :
    (∫ x, fn z n k x ∂μ) = ∫ x, fn w n k x ∂μ := by
  induction n generalizing k with
  | zero =>
    have hint (u : ℝ → ℂ) (cu : Continuous u) (hu : ∀ x, ‖u x‖ = 1) :
        Integrable (fun x => u x ^ k) μ := by
      refine (integrable_const (1 : ℝ)).mono' (cu.pow k).aestronglyMeasurable ?_
      exact ae_of_all _ fun x => by simp [norm_pow, hu]
    simpa only [fn, pow_zero, mul_one, ← RCLike.re_to_complex, integral_re (hint z cz hz), integral_re (hint w cw hw)]
      using congrArg Complex.re (h k)
  | succ n ih =>
    cases k with
    | zero =>
      simpa [fn, pow_succ, mul_comm] using ih 1
    | succ k =>
      rw [recurrence cz hz, recurrence cw hw, ih (k+2), ih k]

private lemma poly_int (cz : Continuous z) (hz : ∀ x, ‖z x‖ = 1) (p : Polynomial ℝ) :
    Integrable (fun x => p.eval (z x).re) μ := by
  simp_rw [Polynomial.eval_eq_sum_range]
  refine integrable_finset_sum _ fun k _ => ?_
  have hi : Integrable (fun x => (z x).re ^ k) μ := by
    have hi0 := fn_int (μ := μ) cz hz k 0
    change Integrable (fun x => (z x ^ (0 : ℕ)).re * (z x).re ^ k) μ at hi0
    simpa using hi0
  exact hi.const_mul _

private lemma poly_eq (cz : Continuous z) (cw : Continuous w)
    (hz : ∀ x, ‖z x‖ = 1) (hw : ∀ x, ‖w x‖ = 1)
    (h : ∀ k : ℕ, (∫ x, z x ^ k ∂μ) = ∫ x, w x ^ k ∂μ) (p : Polynomial ℝ) :
    (∫ x, p.eval (z x).re ∂μ) = ∫ x, p.eval (w x).re ∂μ := by
  have hi (u : ℝ → ℂ) (cu : Continuous u) (hu : ∀ x, ‖u x‖ = 1) (k : ℕ) :
      Integrable (fun x => p.coeff k * (u x).re ^ k) μ := by
    simpa [fn] using (fn_int (μ := μ) cu hu k 0).const_mul (p.coeff k)
  simp_rw [Polynomial.eval_eq_sum_range]
  rw [integral_finset_sum _ (fun k _ => hi z cz hz k),
    integral_finset_sum _ (fun k _ => hi w cw hw k)]
  apply Finset.sum_congr rfl
  intro k _
  rw [integral_const_mul, integral_const_mul]
  congr 1
  simpa [fn] using mixed cz cw hz hw h k 0

private lemma error_bound {f : ℝ → ℝ} (hf : Continuous f) (cz : Continuous z)
    (hz : ∀ x, ‖z x‖ = 1) {p : Polynomial ℝ} {ε : ℝ}
    (hp : ∀ y ∈ Icc (-1 : ℝ) 1, |p.eval y - f y| < ε) :
    |(∫ x, p.eval (z x).re ∂μ) - ∫ x, f (z x).re ∂μ| ≤ ε := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-1 : ℝ) 1) hf.continuousOn
  have hi : Integrable (fun x => f (z x).re) μ :=
    (integrable_const C).mono' (hf.comp (Complex.continuous_re.comp cz)).aestronglyMeasurable
      (ae_of_all _ fun x => hC _ (re_bound (hz x)))
  rw [← integral_sub (poly_int cz hz p) hi, ← Real.norm_eq_abs]
  apply le_trans (norm_integral_le_of_norm_le_const (C := ε)
    (ae_of_all μ fun x => by rw [Real.norm_eq_abs]; exact (hp _ (re_bound (hz x))).le))
  simp

theorem continuous_eq (cz : Continuous z) (cw : Continuous w)
    (hz : ∀ x, ‖z x‖ = 1) (hw : ∀ x, ‖w x‖ = 1)
    (h : ∀ k : ℕ, (∫ x, z x ^ k ∂μ) = ∫ x, w x ^ k ∂μ)
    {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ x, f (z x).re ∂μ) = ∫ x, f (w x).re ∂μ := by
  by_contra hne
  have hpos := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn (-1) 1 f hf.continuousOn
    (|(∫ x, f (z x).re ∂μ) - ∫ x, f (w x).re ∂μ| / 3) (by positivity)
  have h₁ := abs_le.mp (error_bound (μ := μ) hf cz hz hp)
  have h₂ := abs_le.mp (error_bound (μ := μ) hf cw hw hp)
  rw [poly_eq cz cw hz hw h p] at h₁
  rcases abs_cases ((∫ x, f (z x).re ∂μ) - ∫ x, f (w x).re ∂μ) with h'|h' <;> linarith

end UnitMoments
end SharpTV
