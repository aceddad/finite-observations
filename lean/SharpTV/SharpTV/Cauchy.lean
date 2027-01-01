import SharpTV.KernelDefs
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The characteristic function of the standard Cauchy measure,
obtained by inverting the Fourier transform of exp(-2π |x|). -/
noncomputable section
open MeasureTheory Set Filter Real
open scoped FourierTransform Topology
namespace SharpTV

theorem density_pos (u : ℝ) : 0 < density u := by
  unfold density
  positivity

theorem continuous_density : Continuous density := by
  unfold density
  exact continuous_const.div (by fun_prop) (fun u => by positivity)

private lemma density_eq : density = fun x : ℝ => π⁻¹ * (1+x^2)⁻¹ := by
  ext x
  simp [density, mul_comm]

theorem integrable_density : Integrable density := by
  rw [density_eq]
  exact integrable_inv_one_add_sq.const_mul _

theorem density_integral : (∫ u : ℝ, density u) = 1 := by
  rw [density_eq, integral_const_mul, integral_univ_inv_one_add_sq, inv_mul_cancel₀ Real.pi_ne_zero]

instance : IsProbabilityMeasure cauchy where
  measure_univ := by
    unfold cauchy
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal integrable_density
        (ae_of_all _ fun u => (density_pos u).le), density_integral, ENNReal.ofReal_one]

theorem cauchy_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℝ → E) :
    (∫ u, g u ∂cauchy) = ∫ u, density u • g u := by
  unfold cauchy
  rw [integral_withDensity_eq_integral_toReal_smul
    continuous_density.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (density_pos _).le]

theorem continuous_phase (b : ℝ) : Continuous (phase b) := by
  unfold phase
  fun_prop

@[simp] theorem norm_phase (b u : ℝ) : ‖phase b u‖ = 1 := by
  simp [phase, Complex.norm_exp]

private def laplace (x : ℝ) : ℂ := Complex.exp (↑(-2*π*|x| : ℝ))

private theorem integrable_laplace : Integrable laplace := by
  rw [← integrableOn_univ, ← (Iic_union_Ioi (a := (0 : ℝ))), integrableOn_union]
  constructor
  · refine (integrableOn_exp_mul_complex_Iic (a := ((2*π : ℝ) : ℂ))
      (by simp; positivity) 0).congr_fun ?_ measurableSet_Iic
    intro x hx
    simp only [laplace, abs_of_nonpos (mem_Iic.mp hx)]
    congr 1
    push_cast
    ring
  · refine (integrableOn_exp_mul_complex_Ioi (a := ((-2*π : ℝ) : ℂ))
      (by simp; positivity) 0).congr_fun ?_ measurableSet_Ioi
    intro x hx
    simp [laplace, abs_of_pos (mem_Ioi.mp hx)]

private lemma combine_fractions (w : ℝ) :
    1 / ((2:ℂ)*π*(1-w*Complex.I)) +
      -1 / ((-2:ℂ)*π*(1+w*Complex.I)) = (density w : ℂ) := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hm : (1:ℂ) - w * Complex.I ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    simp at hh
  have hp : (1:ℂ) + w * Complex.I ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    simp at hh
  have he : (1:ℂ) + (w:ℂ)^2 = (1-w*Complex.I)*(1+w*Complex.I) := by
    rw [mul_comm (1-w*Complex.I), ← sq_sub_sq, mul_pow, Complex.I_sq]
    ring
  unfold density
  push_cast
  rw [he]
  field_simp
  ring

private theorem fourier_laplace : 𝓕 laplace = (fun u : ℝ => (density u : ℂ)) := by
  funext w
  rw [Real.fourierIntegral_real_eq_integral_exp_smul]
  let f : ℝ → ℂ := fun v => Complex.exp (↑(-2*π*v*w : ℝ) * Complex.I) * laplace v
  change (∫ x, f x) = _
  let a : ℂ := 2*π*(1-w*Complex.I)
  let b : ℂ := -2*π*(1+w*Complex.I)
  have ha : 0 < a.re := by simp [a]; positivity
  have hb : b.re < 0 := by simp [b]; positivity
  have hneg : EqOn (fun x : ℝ => Complex.exp (a*x)) f (Iic 0) := by
    intro x hx
    dsimp only [f, laplace, a]
    rw [abs_of_nonpos (mem_Iic.mp hx), ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hpos : EqOn (fun x : ℝ => Complex.exp (b*x)) f (Ioi 0) := by
    intro x hx
    dsimp only [f, laplace, b]
    rw [abs_of_pos (mem_Ioi.mp hx), ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hf : Integrable f := by
    rw [← integrableOn_univ, ← (Iic_union_Ioi (a := (0 : ℝ))), integrableOn_union]
    exact ⟨(integrableOn_exp_mul_complex_Iic ha 0).congr_fun hneg measurableSet_Iic,
      (integrableOn_exp_mul_complex_Ioi hb 0).congr_fun hpos measurableSet_Ioi⟩
  rw [← integral_add_compl measurableSet_Iic hf, compl_Iic,
    ← setIntegral_congr_fun measurableSet_Iic hneg,
    ← setIntegral_congr_fun measurableSet_Ioi hpos,
    integral_exp_mul_complex_Iic ha, integral_exp_mul_complex_Ioi hb]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  exact combine_fractions w

theorem cauchy_phase (b : ℝ) :
    (∫ u, phase b u ∂cauchy) = (↑(Real.exp (-|b|)) : ℂ) := by
  have hcont : Continuous laplace := by unfold laplace; fun_prop
  have hfourier : Integrable (𝓕 laplace) := by
    rw [fourier_laplace]
    exact integrable_density.ofReal
  have h := integrable_laplace.fourier_inversion hfourier
    (hcont.continuousAt (x := b / (2*π)))
  rw [Real.fourierIntegralInv_eq_fourierIntegral_neg, fourier_laplace,
    Real.fourierIntegral_real_eq_integral_exp_smul] at h
  rw [cauchy_integral]
  have he : -2*π*|b/(2*π)| = -|b| := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2*π)]
    field_simp
    ring
  conv_rhs => rw [Complex.ofReal_exp, ← he]
  refine Eq.trans ?_ h
  apply integral_congr_ae
  filter_upwards with u
  have hu : -2*π*u* -(b/(2*π)) = b*u := by field_simp; ring
  rw [hu, Complex.real_smul, smul_eq_mul, mul_comm]
  rfl

end SharpTV
