import TwoQueries.Model
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-! The sharper prior-dependent bound can fail with three first replies. -/
noncomputable section
namespace TwoQueries
namespace Three

-- The first rows are joint masses with prior (7/11,4/11).
def first0 (i : Fin 3) : ℝ := if i.val = 0 then 1/11 else 3/11
def first1 (i : Fin 3) : ℝ := if i.val = 2 then 2/11 else 1/11

def miss0 (i : Fin 3) : ℝ := if i.val = 0 then 2/3 else if i.val = 1 then 0 else 1/15
def miss1 (i : Fin 3) : ℝ := if i.val = 0 then 0 else if i.val = 1 then 11/12 else 4/5

def follow0 (a : Fin 3) (y : Bool) : ℝ := if y then miss0 a else 1-miss0 a
def follow1 (a : Fin 3) (y : Bool) : ℝ := if y then 1-miss1 a else miss1 a

theorem valid :
    (∀ i, 0 ≤ first0 i ∧ 0 ≤ first1 i) ∧
    (∑ i, first0 i) = 7/11 ∧ (∑ i, first1 i) = 4/11 ∧
    (∀ i y, 0 ≤ follow0 i y ∧ 0 ≤ follow1 i y) ∧
    (∀ i, (∑ y, follow0 i y) = 1 ∧ (∑ y, follow1 i y) = 1) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i
    fin_cases i <;> norm_num [first0,first1]
  · norm_num [Fin.sum_univ_succ,first0]
  · norm_num [Fin.sum_univ_succ,first1]
  · intro i y
    fin_cases i <;> cases y <;> norm_num [follow0,follow1,miss0,miss1]
  · intro i
    fin_cases i <;> norm_num [Fintype.sum_bool,follow0,follow1,miss0,miss1]

theorem fixed (a : Fin 3) :
    risk first0 first1 follow0 follow1 (fun _ => a) = 1/3 := by
  fin_cases a <;>
    norm_num [risk, Fin.sum_univ_succ, overlap, Fintype.sum_bool,
      first0,first1,follow0,follow1,miss0,miss1,min_def]

theorem contingent :
    risk first0 first1 follow0 follow1 id = 203/660 := by
  norm_num [risk, Fin.sum_univ_succ, overlap, Fintype.sum_bool,
    first0,first1,follow0,follow1,miss0,miss1,min_def]

theorem separation :
    let R : ℝ := 1/3
    R-risk first0 first1 follow0 follow1 id -
      R*(7/11-R)*(4/11-R)/((7/11)*(4/11)-R^2) = 9/28820 := by
  dsimp only
  rw [contingent]
  norm_num

end Three
end TwoQueries
