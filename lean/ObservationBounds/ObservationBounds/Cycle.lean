import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin

/-! A family of squared distances on four labels that passes every
triangle test. The sharp relative correction on the entire family is 1/3. -/
noncomputable section
namespace ObservationBounds
open Finset
variable {ι : Type*} [Fintype ι]

def distSq (a b : ι → ℝ) : ℝ := ∑ i, (a i - b i)^2

theorem quadrilateral (a b c d : ι → ℝ) :
    distSq a c + distSq b d ≤
      distSq a b + distSq b c + distSq c d + distSq d a := by
  unfold distSq
  simp only [← sum_add_distrib]
  exact sum_le_sum fun i _ => by
    nlinarith only [sq_nonneg (a i - b i + c i - d i)]

/-- Even a one-sided relaxation on all six entries costs at least 1/3. -/
theorem cycle_lower (a b c d : ι → ℝ) {u : ℝ}
    (ab : distSq a b ≤ 1+u) (bc : distSq b c ≤ 1+u)
    (cd : distSq c d ≤ 1+u) (da : distSq d a ≤ 1+u)
    (ac : 4*(1-u) ≤ distSq a c) (bd : 4*(1-u) ≤ distSq b d) :
    1/3 ≤ u := by
  linarith [quadrilateral a b c d]

/-- The optimal correction is attained by a planar square. -/
theorem cycle_upper :
    ∃ a b c d : Fin 2 → ℝ, distSq a b = 1+1/3 ∧ distSq b c = 1+1/3 ∧
      distSq c d = 1+1/3 ∧ distSq d a = 1+1/3 ∧
      distSq a c = 4*(1-1/3) ∧ distSq b d = 4*(1-1/3) := by
  let r := Real.sqrt (4/3)
  have h : r^2 = 4/3 := Real.sq_sqrt (by norm_num)
  refine ⟨fun _ => 0, fun i => if i = 0 then r else 0,
    fun _ => r, fun i => if i = 0 then 0 else r, ?_⟩
  simp [distSq, Fin.sum_univ_two, h]
  norm_num

/-- Every deleted-label triple fits the original data on the line. -/
theorem three_fit :
    ∃ a b c : Unit → ℝ, distSq a b = 1 ∧ distSq b c = 1 ∧ distSq a c = 4 := by
  refine ⟨fun _ => 0, fun _ => 1, fun _ => 2, ?_⟩
  norm_num [distSq]

end ObservationBounds
