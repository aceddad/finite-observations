import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
A deterministic substitute for a random normal.
Choose signs of orthonormal coordinates one at a time. A quartic potential
is nondecreasing for at least one choice. There is no dimension factor.
-/

noncomputable section
namespace AffineSlices
open scoped RealInnerProductSpace Classical
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {α ι : Type*}

private def remSq (v : ι → E) (s : Finset ι) (x : E) : ℝ :=
  ∑ i ∈ s, ⟪v i, x⟫ ^ 2

private def potential (v : ι → E) (s : Finset ι) (w x y z : E) : ℝ :=
  8 * (⟪w,z⟫ ^ 2 + remSq v s z)
    - (⟪w,z⟫ ^ 4 + 6 * ⟪w,z⟫ ^ 2 * remSq v s z + 3 * remSq v s z ^ 2)
    - 2 - (⟪w,x⟫ ^ 2 + remSq v s x) - (⟪w,y⟫ ^ 2 + remSq v s y)

private theorem step (v : ι → E) (s : Finset ι) {i : ι} (hi : i ∉ s) (w x y z : E) :
    2 * potential v (insert i s) w x y z ≤
      potential v s (w+v i) x y z + potential v s (w-v i) x y z := by
  have h (u : E) : remSq v (insert i s) u = ⟪v i,u⟫ ^ 2 + remSq v s u := by
    simp only [remSq, Finset.sum_insert hi]
  unfold potential
  simp only [h, inner_add_left, inner_sub_left]
  linarith only [show 0 ≤ ⟪v i,z⟫ ^ 4 by positivity]

private theorem choose_signs (v : ι → E) (T : Finset α) (x y z : α → E)
    (s : Finset ι) (w : E) :
    ∃ u : E, ∑ j ∈ T, potential v s w (x j) (y j) (z j) ≤
      ∑ j ∈ T, potential v ∅ u (x j) (y j) (z j) := by
  induction s using Finset.induction_on generalizing w with
  | empty => exact ⟨w,le_rfl⟩
  | @insert i s hi ih =>
    have h := Finset.sum_le_sum
      (s := T) (fun j _ => step v s hi w (x j) (y j) (z j))
    rw [← Finset.mul_sum, Finset.sum_add_distrib] at h
    obtain ⟨u,hu⟩ := ih (w+v i)
    obtain ⟨u',hu'⟩ := ih (w-v i)
    by_cases h1 : ∑ j ∈ T, potential v (insert i s) w (x j) (y j) (z j) ≤
        ∑ j ∈ T, potential v s (w+v i) (x j) (y j) (z j)
    · exact ⟨u, h1.trans hu⟩
    · refine ⟨u', le_trans ?_ hu'⟩
      linarith only [h, h1]

private theorem initial [Fintype ι] (v : OrthonormalBasis ι ℝ E)
    {x y z : E} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hz : ‖z‖ = 1) :
    1 ≤ potential v Finset.univ 0 x y z := by
  have h (u : E) : remSq v Finset.univ u = ‖u‖ ^ 2 := by
    simpa only [remSq, Real.norm_eq_abs, sq_abs] using v.sum_sq_norm_inner u
  unfold potential
  simp only [h, inner_zero_left, hz]
  nlinarith [norm_nonneg x, norm_nonneg y]

private theorem quartic_bound (a b c : ℝ) :
    8*c^2 - c^4 - 2 - a^2 - b^2 ≤
      if 1/2 < |c| ∧ |a| ≤ 4 ∧ |b| ≤ 4 then 16 else 0 := by
  have h : 8*c^2 - c^4 ≤ 16 := by nlinarith [sq_nonneg (c^2-4)]
  split_ifs with g
  · nlinarith [sq_nonneg a, sq_nonneg b]
  · by_cases hc : 1/2 < |c|
    · by_cases ha : |a| ≤ 4
      · have hb : ¬ |b| ≤ 4 := fun e => g ⟨hc,ha,e⟩
        nlinarith [sq_abs b, sq_nonneg a]
      · nlinarith [sq_abs a, sq_nonneg b]
    · nlinarith [sq_abs c, abs_nonneg c, sq_nonneg (c^2), sq_nonneg a, sq_nonneg b]

/-- The endpoints project into [-4,4] and their projections are separated. -/
abbrev Good (w : E) (r : ℝ) (x y : E) : Prop :=
  r/2 < |⟪w,x⟫ - ⟪w,y⟫| ∧ |⟪w,x⟫| ≤ 4 ∧ |⟪w,y⟫| ≤ 4

/-- For paired points at distance r in the unit ball, one normal is good for
at least a sixteenth of the pairs. The indices need not be distinct points. -/
theorem many_good [FiniteDimensional ℝ E] (T : Finset α) (x y : α → E)
    {r : ℝ} (hr : 0 < r)
    (hx : ∀ j ∈ T, ‖x j‖ ≤ 1) (hy : ∀ j ∈ T, ‖y j‖ ≤ 1)
    (hd : ∀ j ∈ T, dist (x j) (y j) = r) :
    ∃ w : E, (T.card : ℝ) ≤ 16 * ((T.filter fun j => Good w r (x j) (y j)).card : ℝ) := by
  let v := stdOrthonormalBasis ℝ E
  let z (j : α) := r⁻¹ • (x j-y j)
  have hz (j) (hj : j ∈ T) : ‖z j‖ = 1 := by
    rw [show z j = _ from rfl, norm_smul, norm_inv, Real.norm_of_nonneg hr.le,
      ← dist_eq_norm, hd j hj, inv_mul_cancel₀ hr.ne']
  obtain ⟨w,hw⟩ := choose_signs v T x y z Finset.univ 0
  refine ⟨w,?_⟩
  calc
    (T.card : ℝ) = ∑ _j ∈ T, (1:ℝ) := by simp
    _ ≤ ∑ j ∈ T, potential v Finset.univ 0 (x j) (y j) (z j) :=
      Finset.sum_le_sum fun j hj => initial v (hx j hj) (hy j hj) (hz j hj)
    _ ≤ ∑ j ∈ T, potential v ∅ w (x j) (y j) (z j) := hw
    _ ≤ ∑ j ∈ T, if Good w r (x j) (y j) then (16:ℝ) else 0 := by
      refine Finset.sum_le_sum fun j _ => ?_
      have he : (1:ℝ)/2 < |⟪w,z j⟫| ↔ r/2 < |⟪w,x j⟫ - ⟪w,y j⟫| := by
        rw [show z j = r⁻¹ • (x j - y j) by rfl, real_inner_smul_right,
          inner_sub_right, abs_mul, abs_inv,
          abs_of_pos hr, ← div_eq_inv_mul, lt_div_iff₀ hr]
        ring_nf
      have h := quartic_bound ⟪w,x j⟫ ⟪w,y j⟫ ⟪w,z j⟫
      simp only [he] at h
      simpa [potential, remSq, Good] using h
    _ = _ := by rw [← Finset.sum_filter]; simp [mul_comm]

end AffineSlices
