import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

/-! Truncated directional imbalances for an arbitrary first report. -/
noncomputable section
namespace TwoQueries
open Finset

def clip (b x y : ℝ) : ℝ := min (x - min x y) (b*min x y)

theorem clip_nonneg {b x y : ℝ} (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ clip b x y :=
  le_min (sub_nonneg.mpr (min_le_left x y)) (mul_nonneg hb (le_min hx hy))

theorem clip_cap {b x y : ℝ} (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    clip b x y + clip b y x ≤ b * min x y := by
  rcases le_total x y with h|h
  · simp only [clip, min_eq_left h, min_eq_right h, sub_self,
      min_eq_left (mul_nonneg hb hx), zero_add]
    exact min_le_right _ _
  · simp only [clip, min_eq_right h, min_eq_left h, sub_self,
      min_eq_left (mul_nonneg hb hy), add_zero]
    exact min_le_right _ _

theorem capped_total {b x y d e : ℝ} (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hw : 1 ≤ (1+b)*(d+e)) :
    min (min x y) (x*d + y*e) ≤ (min x y + clip b x y + clip b y x)*(d+e) := by
  have hm : 0 ≤ min x y := le_min hx hy
  have hw' : min x y ≤ (min x y + b * min x y) * (d+e) := by
    nlinarith only [mul_le_mul_of_nonneg_left hw hm]
  unfold clip
  rw [min_comm y x]
  rcases le_total (x-min x y) (b*min x y) with h|h
  · rw [min_eq_left h]
    rcases le_total (y-min x y) (b*min x y) with k|k
    · rw [min_eq_left k]
      apply (min_le_right _ _).trans
      nlinarith only [mul_nonneg (sub_nonneg.mpr (min_le_left x y)) he,
        mul_nonneg (sub_nonneg.mpr (min_le_right x y)) hd]
    · rw [min_eq_right k]
      apply (min_le_left _ _).trans
      nlinarith only [hw', mul_nonneg (sub_nonneg.mpr (min_le_left x y)) (add_nonneg hd he)]
  · rw [min_eq_right h]
    have hb' : 0 ≤ b*min x y := mul_nonneg hb hm
    have hp := le_min (sub_nonneg.mpr (min_le_right x y)) hb'
    exact (min_le_left _ _).trans (hw'.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hp) (add_nonneg hd he)))

theorem capped_one {b x y d e : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hd : 0 ≤ d) (hw : 1 ≤ (1+b)*(d+e)) :
    min (min x y) (x*d + y*e) ≤
      (min x y + clip b y x)*(d+e) + (x-min x y)*d := by
  have hm : 0 ≤ min x y := le_min hx hy
  unfold clip
  rw [min_comm y x]
  rcases le_total (y-min x y) (b*min x y) with k|k
  · rw [min_eq_left k]
    apply (min_le_right _ _).trans
    nlinarith only [mul_nonneg (sub_nonneg.mpr (min_le_right x y)) hd]
  · rw [min_eq_right k]
    apply (min_le_left _ _).trans
    nlinarith only [mul_le_mul_of_nonneg_left hw hm,
      mul_nonneg (sub_nonneg.mpr (min_le_left x y)) hd]

end TwoQueries
