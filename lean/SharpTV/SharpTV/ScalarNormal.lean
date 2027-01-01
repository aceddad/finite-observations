import SharpTV.ScalarLimit

/-!
The Gaussian constant is written as a ratio of integrals in the limit
argument. Here we identify it with twice the standard normal CDF at 1,
minus 1, with the CDF written as an explicit integral of its density.
-/
noncomputable section
open MeasureTheory Set
namespace SharpTV

theorem gaussC_eq_normal :
    gaussC = 2 * (∫ x : ℝ in Iic (1:ℝ),
      Real.exp (-(x^2)/2) / Real.sqrt (2 * Real.pi)) - 1 := by
  let f := fun x : ℝ => Real.exp (-(x^2)/2)
  have hfun : f = fun x : ℝ => Real.exp (-(1/2:ℝ)*x^2) := by
    funext x
    dsimp only [f]
    congr 1
    ring
  have hint : Integrable f := by
    rw [hfun]
    exact integrable_exp_neg_mul_sq (by norm_num)
  have hfull : (∫ x : ℝ, f x) = Real.sqrt (2 * Real.pi) := by
    rw [hfun, integral_gaussian, show Real.pi / (1/2) = 2 * Real.pi by ring]
  have hhalf : (∫ x in Ioi (0:ℝ), f x) = Real.sqrt (2 * Real.pi) / 2 := by
    rw [hfun, integral_gaussian_Ioi, show Real.pi / (1/2) = 2 * Real.pi by ring]
  have hsum := MeasureTheory.integral_add_compl (measurableSet_Iic (a := (1:ℝ))) hint
  rw [compl_Iic, hfull] at hsum
  have hsplit := MeasureTheory.setIntegral_union
    (Ioc_disjoint_Ioi_same (a := (0:ℝ)) (b := (1:ℝ))) measurableSet_Ioi
    hint.integrableOn hint.integrableOn
  rw [Ioc_union_Ioi_eq_Ioi zero_le_one, hhalf] at hsplit
  have hs : 0 < Real.sqrt (2 * Real.pi) := by positivity
  have hx : (∫ x in Ioc (0:ℝ) 1, f x) = (∫ x in Iic (1:ℝ), f x) -
      Real.sqrt (2 * Real.pi)/2 := by linarith
  unfold gaussC
  rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_div]
  change (∫ x in Ioc (0:ℝ) 1, f x) / (∫ x in Ioi (0:ℝ), f x) =
    2 * ((∫ x in Iic (1:ℝ), f x) / Real.sqrt (2 * Real.pi)) - 1
  rw [hx, hhalf]
  field_simp
  ring

#print axioms gaussC_eq_normal

end SharpTV
