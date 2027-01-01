import SharpTV.Defs
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integrals for the one-coordinate comparison

We first integrate the derivative at fixed real coordinate on the compact
interval [0,d], including d = 1. Fubini then separates the parameter and
the space variable. The endpoint d = 1 normalizes the whole expression.
This avoids differentiating an improper integral under the integral sign.
-/

noncomputable section
open MeasureTheory Set Real Filter
open scoped Real
namespace SharpTV

private theorem density_form (u : ℝ) :
    density u = π⁻¹ * (1 + u^2)⁻¹ := by
  simp [density, mul_comm]

private theorem density_int_for_beta : Integrable density := by
  simpa only [show density = fun u : ℝ => π⁻¹ * (1 + u^2)⁻¹ from funext density_form]
    using integrable_inv_one_add_sq.const_mul π⁻¹

private theorem density_one_for_beta : (∫ u : ℝ, density u) = 1 := by
  rw [show density = fun u : ℝ => π⁻¹ * (1 + u^2)⁻¹ from funext density_form,
    integral_const_mul, integral_univ_inv_one_add_sq, inv_mul_cancel₀ Real.pi_pos.ne']

/-- The mean does not depend on the asymmetry parameter w. -/
theorem coupled_mean {d w : ℝ} (hd : 0 < d) (hw : 0 < w) :
    (∫ u : ℝ, density u * coupled d w u) = 1 - d := by
  have h : 0 < d / w := div_pos hd hw
  have e : (fun u : ℝ => density u * coupled d w u) =
      fun u : ℝ => density u - (d^2 / (π * w)) * (1 + ((d/w)*u)^2)⁻¹ := by
    funext u
    unfold density coupled
    have h₁ : 0 < w^2 + d^2 * u^2 := by positivity
    have h₂ : 0 < 1 + u^2 := by positivity
    have h₄ : 0 < π := Real.pi_pos
    have h₃ : 1 + ((d/w)*u)^2 = (w^2 + d^2*u^2)/w^2 := by
      field_simp
      ring
    rw [h₃]
    field_simp
    ring
  have hi : Integrable (fun u : ℝ => (1 + ((d/w)*u)^2)⁻¹) :=
    integrable_inv_one_add_sq.comp_mul_left' h.ne'
  rw [e, integral_sub density_int_for_beta (hi.const_mul _),
    density_one_for_beta, integral_const_mul,
    Measure.integral_comp_mul_left (fun u : ℝ => (1 + u^2)⁻¹) (d/w),
    integral_univ_inv_one_add_sq, smul_eq_mul, abs_of_pos (inv_pos.mpr h)]
  have hπ := Real.pi_pos
  field_simp
  ring

namespace BetaProof

private def g (m t : ℝ) := (1 - t^2) ^ (m-1)
private def k (m u : ℝ) := ((1 + u^2) ^ (m+1))⁻¹

private def primitive (m u t : ℝ) :=
  density u * (1 - ((1 - t^2) / (1 + t^2 * u^2)) ^ m)

private def kernel (m t u : ℝ) :=
  (2 * m / π * g m t * t) * k m (t*u)

private def mass (m : ℝ) := 2 * m / π * ∫ u : ℝ, k m u

private theorem continuous_g {m : ℝ} (hm : 1 ≤ m) : Continuous (g m) :=
  (continuous_const.sub (continuous_id.pow 2)).rpow_const
    (fun _ => Or.inr (sub_nonneg.mpr hm))

private theorem continuous_k (m : ℝ) : Continuous (k m) := by
  apply Continuous.inv₀
  · exact (continuous_const.add (continuous_id.pow 2)).rpow_const
      (fun u => Or.inl (show (1:ℝ) + u^2 ≠ 0 by positivity))
  · intro u
    exact (Real.rpow_pos_of_pos (by positivity) _).ne'

private theorem integrable_k {m : ℝ} (hm : 1 ≤ m) : Integrable (k m) := by
  apply integrable_inv_one_add_sq.mono' (continuous_k m).aestronglyMeasurable
  filter_upwards with u
  unfold k
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  apply inv_anti₀ (by positivity)
  simpa only [Real.rpow_one] using
    (Real.rpow_le_rpow_of_exponent_le (x := 1 + u^2)
      (by nlinarith [sq_nonneg u]) (show (1:ℝ) ≤ m + 1 by linarith))

private theorem kernel_cont {m : ℝ} (hm : 1 ≤ m) :
    Continuous (Function.uncurry (kernel m)) :=
  ((continuous_const.mul ((continuous_g hm).comp continuous_fst)).mul continuous_fst).mul
    ((continuous_k m).comp (continuous_fst.mul continuous_snd))

private theorem kernel_integral {m t : ℝ} (ht : 0 < t) :
    (∫ u : ℝ, kernel m t u) = mass m * g m t := by
  unfold kernel mass
  rw [integral_const_mul, Measure.integral_comp_mul_left (k m) t, smul_eq_mul,
    abs_of_pos (inv_pos.mpr ht)]
  field_simp
  ring

private theorem kernel_integrable {m d : ℝ} (hm : 1 ≤ m) (hd : d ≤ 1) :
    Integrable (Function.uncurry (kernel m)) ((volume.restrict (Ioc 0 d)).prod volume) := by
  apply (integrable_prod_iff (kernel_cont hm).aestronglyMeasurable).2
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact ((integrable_k hm).comp_mul_left' ht.1.ne').const_mul (2 * m / π * g m t * t)
  · have hi : IntegrableOn (fun t : ℝ => mass m * g m t) (Ioc 0 d) :=
      (continuous_const.mul (continuous_g hm)).integrableOn_Ioc
    refine hi.integrable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht₀ : 0 < t := ht.1
    have ht₁ := le_trans ht.2 hd
    have ht₂ : 0 ≤ 1 - t^2 := by nlinarith
    have hm₀ : 0 < m := by linarith
    have hp (u : ℝ) : 0 ≤ kernel m t u := by
      unfold kernel k g
      positivity
    change mass m * g m t = ∫ u : ℝ, ‖kernel m t u‖
    simp_rw [Real.norm_eq_abs, abs_of_nonneg (hp _)]
    exact (kernel_integral ht₀).symm

private theorem primitive_cont {m : ℝ} (hm : 1 ≤ m) (u : ℝ) :
    Continuous (primitive m u) := by
  have hc : Continuous (fun t : ℝ => (1 - t^2) / (1 + t^2 * u^2)) :=
    (continuous_const.sub (continuous_id.pow 2)).div
      (continuous_const.add ((continuous_id.pow 2).mul continuous_const))
      (fun t => (show (1:ℝ) + t^2 * u^2 ≠ 0 by positivity))
  exact continuous_const.mul (continuous_const.sub
    (hc.rpow_const (fun _ => Or.inr (by linarith : 0 ≤ m))))

private theorem primitive_deriv {m t : ℝ} (hm : 1 ≤ m) (ht : 0 < t) (ht' : t < 1)
    (u : ℝ) : HasDerivAt (primitive m u) (kernel m t u) t := by
  have hn : 0 < 1 - t^2 := by nlinarith
  have hd : 0 < 1 + t^2 * u^2 := by positivity
  have h₁ : 0 < 1 + u^2 := by positivity
  have hπ := Real.pi_pos
  have hr : 0 < (1 + t^2 * u^2) ^ (m-1) := Real.rpow_pos_of_pos hd _
  have he : (1 + (t*u)^2) ^ (m+1) =
      (1 + t^2 * u^2) ^ (m-1) * (1 + t^2 * u^2)^2 := by
    rw [mul_pow, ← Real.rpow_two (1 + t^2 * u^2), ← Real.rpow_add hd]
    congr 1
    ring
  have num := ((hasDerivAt_id' t).pow 2).const_sub (1:ℝ)
  have den := (((hasDerivAt_id' t).pow 2).mul_const (u^2)).const_add (1:ℝ)
  have der := (((num.div den hd.ne').rpow_const (Or.inr hm)).const_sub (1:ℝ)).const_mul
    (density u)
  convert der using 1
  unfold kernel k g density
  rw [he, Real.div_rpow hn.le hd.le]
  field_simp
  ring

private theorem primitive_integral {m d : ℝ} (hm : 1 ≤ m) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (u : ℝ) : (∫ t in Ioc (0:ℝ) d, kernel m t u) = primitive m u d := by
  have hcu : Continuous (fun t : ℝ => (t,u)) := continuous_id.prodMk continuous_const
  have hc := (kernel_cont hm).comp hcu
  change Continuous (fun t : ℝ => kernel m t u) at hc
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f := primitive m u) (f' := fun t => kernel m t u) hd
    (primitive_cont hm u).continuousOn
    (fun t ht => primitive_deriv hm ht.1 (lt_of_lt_of_le ht.2 hd') u)
    (hc.intervalIntegrable 0 d)
  rw [intervalIntegral.integral_of_le hd] at hf
  have he : primitive m u 0 = 0 := by simp [primitive]
  rwa [he, sub_zero] at hf

private theorem factorization {m d : ℝ} (hm : 1 ≤ m) (hd : 0 ≤ d) (hd' : d ≤ 1) :
    (∫ u : ℝ, primitive m u d) = mass m * ∫ t in (0:ℝ)..d, g m t := by
  have h := kernel_integrable hm hd'
  calc
    _ = ∫ u : ℝ, ∫ t in Ioc (0:ℝ) d, kernel m t u := by
      simp_rw [primitive_integral hm hd hd']
    _ = ∫ t in Ioc (0:ℝ) d, ∫ u : ℝ, kernel m t u := (integral_integral_swap h).symm
    _ = ∫ t in Ioc (0:ℝ) d, mass m * g m t := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact kernel_integral ht.1
    _ = _ := by rw [integral_const_mul, intervalIntegral.integral_of_le hd]

private theorem normalize {m : ℝ} (hm : 1 ≤ m) :
    mass m * (∫ t in (0:ℝ)..1, g m t) = 1 := by
  rw [← factorization hm zero_le_one le_rfl]
  have hp : m ≠ 0 := by linarith
  have he : (fun u => primitive m u 1) = density := by
    funext u
    simp [primitive, Real.zero_rpow hp]
  rw [he, density_one_for_beta]

theorem moment {m d : ℝ} (hm : 1 ≤ m) (hd : 0 < d) (hd1 : d < 1) :
    (∫ u : ℝ, density u * ((1 - d^2) / (1 + d^2 * u^2)) ^ m) = 1 - betaCDF m d := by
  have hi : Integrable (fun u => primitive m u d) := by
    refine (kernel_integrable hm hd1.le).integral_prod_right.congr ?_
    exact Eventually.of_forall (primitive_integral hm hd.le hd1.le)
  have he : (fun u : ℝ => density u * ((1-d^2)/(1+d^2*u^2)) ^ m) =
      fun u => density u - primitive m u d := by
    funext u
    unfold primitive
    ring
  rw [he, integral_sub density_int_for_beta hi, density_one_for_beta,
    factorization hm hd.le hd1.le]
  congr 1
  change mass m * (∫ t in (0:ℝ)..d, g m t) =
    (∫ t in (0:ℝ)..d, g m t) / (∫ t in (0:ℝ)..1, g m t)
  have h := normalize hm
  have hne := right_ne_zero_of_mul_eq_one h
  apply (eq_div_iff hne).mpr
  rw [mul_right_comm, h, one_mul]

end BetaProof

/-- The normalized beta moment for every real exponent m ≥ 1. -/
theorem betaMoment {m d : ℝ} (hm : 1 ≤ m) (hd : 0 < d) (hd1 : d < 1) :
    (∫ u : ℝ, density u * ((1 - d^2) / (1 + d^2 * u^2)) ^ m) = 1 - betaCDF m d :=
  BetaProof.moment hm hd hd1

end SharpTV
