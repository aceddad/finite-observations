import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

/-! Scalar inequalities for the two-stage binary testing frontier. -/
noncomputable section
namespace TwoQueries

/-- Average two one-sided bounds without losing the equality case. -/
theorem balance {l u v : ℝ} (hl : 0 < l) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    2*(u+v)/(2*l+u+v) ≤ u/(l+v) + v/(l+u) := by
  have h : u/(l+v) + v/(l+u) - 2*(u+v)/(2*l+u+v) =
      (u-v)^2 * (l+u+v) / ((l+v)*(l+u)*(2*l+u+v)) := by
    field_simp
    ring
  apply sub_nonneg.mp
  rw [h]
  positivity

theorem scalar_bound {l w b : ℝ} (hl : 0 < l) (hw : 0 ≤ w)
    (hb : 0 < b) (cap : w ≤ b*l) :
    2*b/(b+2) ≤ (b*l-w)/(l+w) + 2*w/(2*l+w) := by
  have h : (b*l-w)/(l+w) + 2*w/(2*l+w) - 2*b/(b+2) =
      (b*l-w) * (b*w+2*(b*l-w)) / ((b+2)*(l+w)*(2*l+w)) := by
    field_simp
    ring
  apply sub_nonneg.mp
  rw [h]
  have := sub_nonneg.mpr cap
  positivity

theorem aggregate {l u v b R : ℝ} (hl : 0 < l) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hb : 0 < b) (hr : 0 < R) (eq : (1+b)*R = 1) (cap : u+v ≤ b*l) :
    b*(2*R^2/(1+R)) ≤
    (b*l-u-v)*(R/(l+u+v)) + u*(R/(l+v)) + v*(R/(l+u)) := by
  have h := scalar_bound hl (add_nonneg hu hv) hb cap
  have h1 := balance hl hu hv
  rw [← add_assoc (2*l) u v] at h
  have h3 : 2*b/(b+2) ≤
      (b*l-(u+v))/(l+(u+v)) + (u/(l+v)+v/(l+u)) := by linarith
  have heq : 1+R = (b+2)*R := by linarith
  calc
    _ = R * (2*b/(b+2)) := by rw [heq]; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 hr.le
    _ = _ := by
      rw [add_assoc l u v, sub_sub, mul_add, mul_add]
      ring

/-- Best possible increase in the correct probability for equal priors. -/
theorem peak_bound {R : ℝ} (hr : 0 ≤ R) :
    (R - 2*R^2/(1+R))/2 ≤ (3 - 2*Real.sqrt 2)/2 := by
  have hz : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have h : (3 - 2*Real.sqrt 2)/2 - (R - 2*R^2/(1+R))/2 =
      (R+1-Real.sqrt 2)^2 / (2*(1+R)) := by
    field_simp
    nlinarith only [hz,congrArg (fun t : ℝ => R*t) hz]
  apply sub_nonneg.mp
  rw [h]
  positivity

theorem peak_attained :
    let R := Real.sqrt 2 - 1
    0 < R ∧ R < 1 ∧ (R - 2*R^2/(1+R))/2 = (3 - 2*Real.sqrt 2)/2 := by
  have hz : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have hp := Real.sqrt_nonneg 2
  have h1 : 0 < Real.sqrt 2 - 1 := by nlinarith
  dsimp only
  refine ⟨h1, by nlinarith, ?_⟩
  field_simp
  nlinarith only [hz]

end TwoQueries
