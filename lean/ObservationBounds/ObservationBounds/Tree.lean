import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
Square-root mass of a fixed pair across a finite adaptive history tree.
A finite history type may be padded with zero weights. No factorization
of the law given a completed query path is used.
-/
noncomputable section
namespace ObservationBounds
open Finset
variable {H Y : Type*} [Fintype H] [Fintype Y]

theorem one_step (x y : Y → ℝ) (m : ℝ)
    (hx : ∑ b, x b ^ 2 = 1) (hy : ∑ b, y b ^ 2 = 1) :
    m * (∑ b, (x b - y b)^2) =
      2 * (m - ∑ b, m * x b * y b) := by
  have h : (∑ b, (x b - y b)^2) =
      ∑ b, (x b ^ 2 + y b ^ 2 - 2 * (x b * y b)) := by
    exact sum_congr rfl (fun b _ => by ring)
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, hx, hy] at h
  rw [h]
  simp only [mul_assoc, ← mul_sum]
  ring

/-- Sum of the losses at every depth of a finite tree. The next level
is made of the child masses. Its representation can change at each depth. -/
theorem tree_identity (n : ℕ) (w : ℕ → H → ℝ) (x y : ℕ → H → Y → ℝ)
    (hx : ∀ t < n, ∀ h, ∑ b, x t h b ^ 2 = 1)
    (hy : ∀ t < n, ∀ h, ∑ b, y t h b ^ 2 = 1)
    (branch : ∀ t < n, ∑ h, w (t+1) h =
        ∑ h, ∑ b, w t h * x t h b * y t h b) :
    (∑ t ∈ range n, ∑ h, w t h * (∑ b, (x t h b - y t h b)^2)) =
        2 * ((∑ h, w 0 h) - ∑ h, w n h) := by
  rw [← sum_range_sub' (fun t => ∑ h, w t h) n, mul_sum]
  apply sum_congr rfl
  intro t ht
  have ht' := mem_range.mp ht
  rw [branch t ht', ← sum_sub_distrib, mul_sum]
  exact sum_congr rfl fun h _ => one_step _ _ _ (hx t ht' h) (hy t ht' h)

/-- The discrepancy charge can be bounded without a factor n. -/
theorem tree_budget (n : ℕ) (w d : ℕ → H → ℝ) (x y : ℕ → H → Y → ℝ)
    (hw : ∀ t h, 0 ≤ w t h)
    (hx : ∀ t < n, ∀ h, ∑ b, x t h b ^ 2 = 1)
    (hy : ∀ t < n, ∀ h, ∑ b, y t h b ^ 2 = 1)
    (branch : ∀ t < n, ∑ h, w (t+1) h =
        ∑ h, ∑ b, w t h * x t h b * y t h b)
    (localCost : ∀ t < n, ∀ h, d t h ≤ 4 * ∑ b, (x t h b - y t h b)^2) :
    (∑ t ∈ range n, ∑ h, w t h * d t h) ≤ 8 * ∑ h, w 0 h := by
  calc
    _ ≤ 4 * ∑ t ∈ range n, ∑ h, w t h * (∑ b, (x t h b - y t h b)^2) := by
      rw [mul_sum]
      refine sum_le_sum (fun t ht => ?_)
      rw [mul_sum]
      refine sum_le_sum (fun h _ => ?_)
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (localCost t (mem_range.mp ht) h) (hw t h)
    _ ≤ _ := by
      rw [tree_identity n w x y hx hy branch]
      linarith only [sum_nonneg (s := univ) (fun h _ => hw n h)]

end ObservationBounds
