import TwoQueries.Bounds
import Mathlib.Tactic.Choose

/-!
Two finite-signal experiments. Conditional on the state the second
observation is fresh with a law determined by the chosen query.
Total error is twice the probability of error with equal prior.
-/
noncomputable section
namespace TwoQueries
open Finset
variable {I A Y : Type*} [Fintype I] [Fintype Y]

/-- Minimum error contribution from one row of the first observation. -/
def overlap (x y : ℝ) (p q : Y → ℝ) : ℝ := ∑ j, min (x * p j) (y * q j)

/-- Total error of the optimal final decision for an arbitrary contingent plan. -/
def risk (p q : I → ℝ) (P Q : A → Y → ℝ) (a : I → A) : ℝ :=
  ∑ i, overlap (p i) (q i) (P (a i)) (Q (a i))

theorem best_test (x y : ℝ) (P Q : Y → ℝ) (hp : ∀ j, 0 ≤ P j) (hq : ∀ j, 0 ≤ Q j)
    (sp : ∑ j, P j = 1) (sq : ∑ j, Q j = 1) :
    ∃ d e : ℝ, 0 ≤ d ∧ 0 ≤ e ∧
      overlap x y P Q = x*d + y*e ∧
      ∀ u v : ℝ, overlap u v P Q ≤ min (min u v) (u*d + v*e) := by
  let D : Y → ℝ := fun j => if x * P j ≤ y * Q j then P j else 0
  let E : Y → ℝ := fun j => if x * P j ≤ y * Q j then 0 else Q j
  refine ⟨∑ j, D j, ∑ j, E j, ?_, ?_, ?_, ?_⟩
  · exact sum_nonneg fun j _ => by unfold D; split <;> simp [hp]
  · exact sum_nonneg fun j _ => by unfold E; split <;> simp [hq]
  · rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl (fun j _ => ?_)
    unfold D E
    split
    · rename_i h
      simp [min_eq_left h]
    · rename_i h
      simp [min_eq_right (le_of_not_ge h)]
  · intro u v
    unfold overlap
    refine le_min (le_min ?_ ?_) ?_
    · calc
        _ ≤ ∑ j, u * P j := sum_le_sum (fun j _ => min_le_left _ _)
        _ = _ := by rw [← mul_sum, sp, mul_one]
    · calc
        _ ≤ ∑ j, v * Q j := sum_le_sum (fun j _ => min_le_right _ _)
        _ = _ := by rw [← mul_sum, sq, mul_one]
    · rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum (fun j _ => ?_)
      unfold D E
      split
      · simpa only [mul_zero, add_zero] using min_le_left (u*P j) (v*Q j)
      · simpa only [mul_zero, zero_add] using min_le_right (u*P j) (v*Q j)

/-- The testing bound includes the two endpoint values. -/
theorem closed_frontier [Nonempty I] (p q d e : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (sp : ∑ i, p i = 1) (sq : ∑ i, q i = 1)
    (hd : ∀ i, 0 ≤ d i) (he : ∀ i, 0 ≤ e i)
    {R : ℝ} (hr : 0 ≤ R) (hr1 : R ≤ 1)
    (test : ∀ i, R ≤ reused p q (d i) (e i)) :
    2*R^2/(1+R) ≤ ∑ i, (p i*d i + q i*e i) := by
  let A := ∑ i, (p i*d i + q i*e i)
  have hA : 0 ≤ A := sum_nonneg fun i _ =>
    add_nonneg (mul_nonneg (hp i) (hd i)) (mul_nonneg (hq i) (he i))
  rcases hr.eq_or_lt with hz | h
  · rw [← hz]
    norm_num
    exact hA
  rcases hr1.lt_or_eq with h1 | h1
  · exact frontier p q d e hp hq sp sq hd he h h1 test
  subst R
  change (2:ℝ)*1^2/(1+1) ≤ A
  norm_num
  by_contra! bad
  let t := (1+A)/2
  have ht : 0 < t := by unfold t; linarith
  have ht' : t < 1 := by unfold t; linarith
  have h2 : 2*t^2/(1+t) ≤ A := frontier p q d e hp hq sp sq hd he ht ht'
    (fun i => ht'.le.trans (test i))
  have h3 := (div_le_iff₀ (show 0 < 1+t by positivity)).mp h2
  unfold t at h3
  nlinarith only [bad,h3]

/-- Any lower bound on the error sum of every fixed second question gives
a lower bound on the error sum of every contingent plan. -/
theorem two_query_bound [Nonempty I] (p q : I → ℝ) (P Q : A → Y → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (sp : ∑ i, p i = 1) (sq : ∑ i, q i = 1)
    (hP : ∀ a j, 0 ≤ P a j) (hQ : ∀ a j, 0 ≤ Q a j)
    (sP : ∀ a, ∑ j, P a j = 1) (sQ : ∀ a, ∑ j, Q a j = 1)
    {R : ℝ} (hr : 0 ≤ R) (hr1 : R ≤ 1)
    (fixed : ∀ a, R ≤ risk p q P Q (fun _ => a)) (act : I → A) :
    2*R^2/(1+R) ≤ risk p q P Q act := by
  have ex := fun i => best_test (p i) (q i) (P (act i)) (Q (act i))
    (hP (act i)) (hQ (act i)) (sP (act i)) (sQ (act i))
  choose d e hd he eq rangeBound using ex
  have test : ∀ i, R ≤ reused p q (d i) (e i) := by
    intro i
    apply (fixed (act i)).trans
    exact sum_le_sum (fun j _ => rangeBound i (p j) (q j))
  unfold risk
  simp_rw [eq]
  exact closed_frontier p q d e hp hq sp sq hd he hr hr1 test

theorem probability_gap {R A : ℝ} (hr : 0 ≤ R)
    (h : 2*R^2/(1+R) ≤ A) :
    (1-A/2) - (1-R/2) ≤ (3-2*Real.sqrt 2)/2 := by
  linarith only [h, peak_bound hr]

end TwoQueries
