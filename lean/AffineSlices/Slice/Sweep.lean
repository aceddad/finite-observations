import Slice.Signs
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
Sweep an offset across a clipped interval. Use only open sign conditions, so
every conclusion about a dense family of hyperplanes passes to every offset.
-/

noncomputable section
namespace AffineSlices
open scoped RealInnerProductSpace Classical
open MeasureTheory Set
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {α : Type*}

/-- The affine functional cuts the two endpoints strictly apart. -/
def Cuts (p : E × ℝ) (x y : E) : Prop :=
  p.2 ∈ Ioo (min ⟪p.1,x⟫ ⟪p.1,y⟫) (max ⟪p.1,x⟫ ⟪p.1,y⟫)

theorem cuts_open (x y : E) : IsOpen {p : E × ℝ | Cuts p x y} := by
  have cx : Continuous fun p : E × ℝ => ⟪p.1,x⟫ := continuous_fst.inner continuous_const
  have cy : Continuous fun p : E × ℝ => ⟪p.1,y⟫ := continuous_fst.inner continuous_const
  exact (isOpen_lt (cx.min cy) continuous_snd).inter (isOpen_lt continuous_snd (cx.max cy))

/-- A finite list of strict cuts survives a perturbation to a dense family. -/
theorem perturb {D : Set (E × ℝ)} (hd : Dense D) (T : Finset α) (x y : α → E)
    (p : E × ℝ) (h : ∀ i ∈ T, Cuts p (x i) (y i)) :
    ∃ q ∈ D, ∀ i ∈ T, Cuts q (x i) (y i) := by
  let U (i : α) := {q : E × ℝ | Cuts q (x i) (y i)}
  have ho : IsOpen (⋂ i ∈ T, U i) := isOpen_biInter_finset (fun i _ => cuts_open (x i) (y i))
  have hp : p ∈ ⋂ i ∈ T, U i := mem_iInter₂.mpr h
  obtain ⟨q,hq,hq'⟩ := hd.exists_mem_open ho ⟨p,hp⟩
  have he : ∀ i ∈ T, q ∈ U i := mem_iInter₂.mp hq'
  exact ⟨q,hq,he⟩

private theorem interval_sum (T : Finset α) (l u : α → ℝ) (r C : ℝ)
    (hr : ∀ i ∈ T, r / 2 ≤ u i - l i)
    (hb : ∀ i ∈ T, -4 ≤ l i ∧ u i ≤ 4)
    (hc : ∀ t : ℝ, ((T.filter fun i => t ∈ Ioo (l i) (u i)).card : ℝ) ≤ C) :
    (T.card : ℝ) * (r / 2) ≤ 8 * C := by
  let f (i : α) := (Ioo (l i) (u i)).indicator (fun _ => (1:ℝ))
  have hf (i) (_ : i ∈ T) : Integrable (f i) volume :=
    (integrable_indicator_iff measurableSet_Ioo).mpr
      (integrableOn_const.mpr (Or.inr measure_Ioo_lt_top))
  let g := (Ioo (-4:ℝ) 4).indicator (fun _ => C)
  have hg : Integrable g volume :=
    (integrable_indicator_iff measurableSet_Ioo).mpr
      (integrableOn_const.mpr (Or.inr measure_Ioo_lt_top))
  have bound : (fun t => ∑ i ∈ T, f i t) ≤ g := by
    intro t
    by_cases h : t ∈ Ioo (-4:ℝ) 4
    · change (∑ i ∈ T, f i t) ≤ _
      have hh (i : α) : f i t = if t ∈ Ioo (l i) (u i) then (1:ℝ) else 0 := by
        by_cases hi : t ∈ Ioo (l i) (u i) <;> simp [f,hi]
      simp only [g, Set.indicator_of_mem h, hh]
      rw [← Finset.sum_filter]
      simpa using hc t
    · have hu (i : α) (hi : i ∈ T) : f i t = 0 := by
        apply Set.indicator_of_not_mem
        exact fun ht => h ⟨lt_of_le_of_lt (hb i hi).1 ht.1,lt_of_lt_of_le ht.2 (hb i hi).2⟩
      change (∑ i ∈ T, f i t) ≤ _
      rw [Finset.sum_eq_zero hu, show g t = 0 from Set.indicator_of_not_mem h _]
  calc
    (T.card : ℝ) * (r/2) = ∑ _i ∈ T, (r/2) := by simp
    _ ≤ ∑ i ∈ T, ∫ t, f i t := by
      refine Finset.sum_le_sum fun i hi => ?_
      dsimp [f]
      rw [integral_indicator measurableSet_Ioo, setIntegral_const, Real.volume_real_Ioo,
        smul_eq_mul, mul_one]
      exact (hr i hi).trans (le_max_left _ _)
    _ = ∫ t, ∑ i ∈ T, f i t := (integral_finset_sum T hf).symm
    _ ≤ ∫ t, g t := integral_mono (integrable_finset_sum T hf) hg bound
    _ = 8*C := by
      dsimp [g]
      rw [integral_indicator measurableSet_Ioo, setIntegral_const, Real.volume_real_Ioo,
        smul_eq_mul]
      norm_num

/-- If no admissible hyperplane cuts more than C endpoint pairs in the unit
ball, at most 256 C / r pairs can have common length r. -/
theorem sweep [FiniteDimensional ℝ E] (T : Finset α) (x y : α → E)
    {r : ℝ} (hr : 0 < r) {C : ℝ} {D : Set (E × ℝ)} (hd : Dense D)
    (hx : ∀ i ∈ T, ‖x i‖ ≤ 1) (hy : ∀ i ∈ T, ‖y i‖ ≤ 1)
    (hxy : ∀ i ∈ T, dist (x i) (y i) = r)
    (cap : ∀ p ∈ D, ∀ s : Finset α, s ⊆ T →
      (∀ i ∈ s, Cuts p (x i) (y i)) → (s.card : ℝ) ≤ C) :
    (T.card : ℝ) * r ≤ 256 * C := by
  obtain ⟨w,hw⟩ := many_good T x y hr hx hy hxy
  let S := T.filter fun i => Good w r (x i) (y i)
  let l i := min ⟪w,x i⟫ ⟪w,y i⟫
  let u i := max ⟪w,x i⟫ ⟪w,y i⟫
  have hs (i) (hi : i ∈ S) : Good w r (x i) (y i) := (Finset.mem_filter.mp hi).2
  have hlen (i) (hi : i ∈ S) : r/2 ≤ u i - l i := by
    have h := (hs i hi).1.le
    dsimp only [u,l]
    rcases le_total ⟪w,x i⟫ ⟪w,y i⟫ with hxy'|hyx'
    · rw [max_eq_right hxy', min_eq_left hxy']
      rwa [abs_of_nonpos (sub_nonpos.mpr hxy'), neg_sub] at h
    · rw [max_eq_left hyx', min_eq_right hyx']
      rwa [abs_of_nonneg (sub_nonneg.mpr hyx')] at h
  have hbd (i) (hi : i ∈ S) : -4 ≤ l i ∧ u i ≤ 4 := by
    obtain ⟨_,ha,hb⟩ := hs i hi
    exact ⟨le_min (abs_le.mp ha).1 (abs_le.mp hb).1, max_le (abs_le.mp ha).2 (abs_le.mp hb).2⟩
  have hsum := interval_sum S l u r C hlen hbd (by
    intro t
    let s := S.filter fun i => t ∈ Ioo (l i) (u i)
    obtain ⟨q,hq,hq'⟩ := perturb hd s x y (w,t)
      (fun _ hi => (Finset.mem_filter.mp hi).2)
    exact cap q hq s (fun _ hi => (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1) hq')
  change (T.card : ℝ) ≤ 16 * (S.card : ℝ) at hw
  linarith only [mul_le_mul_of_nonneg_right hw hr.le, hsum]

end AffineSlices
