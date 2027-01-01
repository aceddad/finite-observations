import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
Finite contrast identities. The masses at an outcome are x^4 and y^4.
Inputs may vanish, including on only one side of the experiment.
-/
noncomputable section
namespace ObservationBounds
open Finset
variable {ι : Type*}

/-- The contrast integral on a single atom. Division by zero gives zero. -/
def charge (x y : ℝ) : ℝ := |x^2 - y^2|^3 / (x^2 + y^2)

lemma charge_nonneg (x y : ℝ) : 0 ≤ charge x y := by
  unfold charge
  positivity

theorem charge_bounds {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x - y)^4 ≤ charge x y ∧
    charge x y ≤ 2 * |x^2 - y^2| * (x - y)^2 := by
  by_cases h : x^2 + y^2 = 0
  · have x0 : x = 0 := by nlinarith [sq_nonneg y]
    have y0 : y = 0 := by nlinarith [sq_nonneg x]
    simp [charge, x0, y0]
  have hd : 0 < x^2 + y^2 := lt_of_le_of_ne (by positivity) (Ne.symm h)
  have e : |x^2 - y^2| = |x-y| * (x+y) := by
    rw [show x^2-y^2=(x-y)*(x+y) by ring,
      abs_mul, abs_of_nonneg (add_nonneg hx hy)]
  constructor
  · apply (le_div_iff₀ hd).2
    have hm : |x-y| ≤ x+y := abs_le.mpr ⟨by linarith, by linarith⟩
    have hn : x^2+y^2 ≤ (x+y)^2 := by nlinarith [mul_nonneg hx hy]
    have hk := mul_le_mul hm hn (by positivity) (add_nonneg hx hy)
    rw [e, mul_pow, show (x-y)^4 = |x-y|^3 * |x-y| by
      rw [← pow_succ]
      change (x-y)^(2*2) = |x-y|^(2*2)
      rw [pow_mul, pow_mul, sq_abs]]
    simpa only [mul_assoc, ← pow_succ', show (2:ℕ)+1=3 from rfl] using
      (mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ |x-y|^3))
  · apply (div_le_iff₀ hd).2
    have hk : |x^2-y^2|^2 ≤ 2 * (x-y)^2 * (x^2+y^2) := by
      rw [e, mul_pow, sq_abs]
      nlinarith only [mul_le_mul_of_nonneg_left
        (show (x+y)^2 ≤ 2*(x^2+y^2) by nlinarith [sq_nonneg (x-y)]) (sq_nonneg (x-y))]
    nlinarith only [mul_le_mul_of_nonneg_left hk (abs_nonneg (x^2-y^2))]

/-- The small-contrast statistic is squeezed between two finite sums. -/
theorem contrast_sandwich (s : Finset ι) (x y : ι → ℝ)
    (hx : ∀ i ∈ s, 0 ≤ x i) (hy : ∀ i ∈ s, 0 ≤ y i) :
    (∑ i ∈ s, (x i - y i)^4) ≤ (∑ i ∈ s, charge (x i) (y i)) ∧
    (∑ i ∈ s, charge (x i) (y i))^2 ≤
    4 * (∑ i ∈ s, (x i ^ 2 - y i ^ 2)^2) * ∑ i ∈ s, (x i - y i)^4 := by
  refine ⟨sum_le_sum (fun i hi => (charge_bounds (hx i hi) (hy i hi)).1), ?_⟩
  have h : (∑ i ∈ s, charge (x i) (y i)) ≤
      2 * ∑ i ∈ s, |x i ^ 2 - y i ^ 2| * (x i - y i)^2 := by
    rw [mul_sum]
    exact sum_le_sum fun i hi => by
      rw [← mul_assoc]
      exact (charge_bounds (hx i hi) (hy i hi)).2
  have h2 := pow_le_pow_left₀ (sum_nonneg (fun i _ => charge_nonneg (x i) (y i))) h 2
  have hc := sum_mul_sq_le_sq_mul_sq s (fun i => |x i ^ 2 - y i ^ 2|)
    (fun i => (x i - y i)^2)
  simp only [sq_abs, ← pow_mul, show (2:ℕ)*2=4 by decide] at hc
  nlinarith only [h2,hc]

/-- The three powers in the binary diagnostic are J_{1/2}, J_{1/4}, J_{3/4}. -/
theorem three_affinities (s : Finset ι) (x y : ι → ℝ)
    (hx : (∑ i ∈ s, x i ^ 4) = 1) (hy : (∑ i ∈ s, y i ^ 4) = 1) :
    (∑ i ∈ s, (x i - y i)^4) / 8 =
      1 - ((∑ i ∈ s, x i * y i ^ 3) + ∑ i ∈ s, x i ^ 3 * y i) / 2 -
        3 / 4 * (1 - ∑ i ∈ s, x i ^ 2 * y i ^ 2) := by
  have h : (∑ i ∈ s, (x i - y i)^4) = ∑ i ∈ s,
      (x i ^ 4 + y i ^ 4 - 4 * (x i * y i ^ 3) - 4 * (x i ^ 3 * y i)
        + 6 * (x i ^ 2 * y i ^ 2)) := by
    exact sum_congr rfl (fun i _ => by ring)
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, hx, hy] at h
  rw [h]
  ring

/-- Small relative contrast forces the Hellinger distance itself to be small. -/
theorem distance_cube (s : Finset ι) (x y : ι → ℝ)
    (hx : (∑ i ∈ s, x i ^ 4) = 1) (hy : (∑ i ∈ s, y i ^ 4) = 1) :
    (∑ i ∈ s, (x i ^ 2 - y i ^ 2)^2)^3 ≤
        4 * (∑ i ∈ s, charge (x i) (y i))^2 := by
  let r : ι → ℝ := fun i => |x i ^ 2 - y i ^ 2|
  let t : ι → ℝ := fun i => x i ^ 2 + y i ^ 2
  let L := ∑ i ∈ s, r i ^ 2
  let C := ∑ i ∈ s, charge (x i) (y i)
  have hL : 0 ≤ L := sum_nonneg (fun i _ => sq_nonneg (r i))
  have step : L^2 ≤ C * ∑ i ∈ s, r i * t i := by
    refine sum_sq_le_sum_mul_sum_of_sq_eq_mul s (fun i _ => charge_nonneg (x i) (y i))
      (fun i _ => mul_nonneg (abs_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _))) ?_
    intro i _
    change (r i ^ 2)^2 = r i ^ 3 / t i * (r i * t i)
    by_cases h : t i = 0
    · unfold t at h
      have hx0 : x i = 0 := by nlinarith [sq_nonneg (y i)]
      have hy0 : y i = 0 := by nlinarith [sq_nonneg (x i)]
      simp [r,t,hx0,hy0]
    · field_simp
      ring
  have tsum : (∑ i ∈ s, t i ^ 2) ≤ 4 := by
    calc
      _ ≤ ∑ i ∈ s, 2 * (x i ^ 4 + y i ^ 4) := by
        exact sum_le_sum fun i _ => by
          unfold t
          nlinarith only [sq_nonneg (x i ^ 2 - y i ^ 2)]
      _ = _ := by rw [← mul_sum, sum_add_distrib, hx, hy]; norm_num
  have hcs : (∑ i ∈ s, r i * t i)^2 ≤ L * 4 :=
    (sum_mul_sq_le_sq_mul_sq s r t).trans (mul_le_mul_of_nonneg_left tsum hL)
  have h4 := pow_le_pow_left₀ (sq_nonneg L) step 2
  rw [mul_pow] at h4
  have h5 := h4.trans (mul_le_mul_of_nonneg_left hcs (sq_nonneg C))
  have hid : (∑ i ∈ s, (x i ^ 2 - y i ^ 2)^2) = L := by simp only [L, r, sq_abs]
  rw [hid]
  rcases hL.eq_or_lt with h0 | hp
  · rw [← h0, zero_pow (by decide : (3:ℕ) ≠ 0)]; positivity
  apply le_of_mul_le_mul_left _ hp
  change L * L^3 ≤ L * (4 * C^2)
  nlinarith only [h5]

end ObservationBounds
