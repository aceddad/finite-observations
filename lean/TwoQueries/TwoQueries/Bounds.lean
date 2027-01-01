import TwoQueries.Clip
import TwoQueries.Scalar

/-! The common part and the two directed excesses of the first report. -/
noncomputable section
namespace TwoQueries
open Finset
variable {ι : Type*} [Fintype ι]

/-- What can be done by fixing a follow-up test but still using the first
answer to decide whether to use that test or a constant guess. -/
def reused (p q : ι → ℝ) (d e : ℝ) : ℝ :=
  ∑ i, min (min (p i) (q i)) (p i * d + q i * e)

theorem swap_reused (p q : ι → ℝ) (d e : ℝ) :
    reused q p e d = reused p q d e := by
  unfold reused
  apply sum_congr rfl
  intro i _
  rw [min_comm (q i), add_comm]

theorem sum_one {p q : ι → ℝ} {b R l v d e : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (sp : ∑ i, p i = 1)
    (hd : 0 ≤ d) (hw : 1 ≤ (1+b)*(d+e))
    (test : R ≤ reused p q d e)
    (el : ∑ i, min (p i) (q i) = l)
    (ev : ∑ i, clip b (q i) (p i) = v) :
    R ≤ (l+v)*(d+e) + (1-l)*d := by
  apply test.trans
  unfold reused
  calc
    _ ≤ ∑ i, ((min (p i) (q i) + clip b (q i) (p i))*(d+e) +
        (p i-min (p i) (q i))*d) :=
      sum_le_sum (fun i _ => capped_one (hp i) (hq i) hd hw)
    _ = _ := by rw [sum_add_distrib, ← sum_mul, ← sum_mul,
      sum_add_distrib, sum_sub_distrib, el, ev, sp]

theorem sum_all {p q : ι → ℝ} {b R l u v d e : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (sp : ∑ i, p i = 1) (sq : ∑ i, q i = 1)
    (hd : 0 ≤ d) (he : 0 ≤ e)
    (hr : 0 < R) (hrl : R ≤ l) (hb : 0 < b) (eq : (1+b)*R = 1)
    (test : R ≤ reused p q d e)
    (el : ∑ i, min (p i) (q i) = l)
    (eu : ∑ i, clip b (p i) (q i) = u)
    (ev : ∑ i, clip b (q i) (p i) = v) :
    R/(l+u+v) ≤ d+e ∧
    R/(l+v) ≤ d+e+b*d ∧
    R/(l+u) ≤ d+e+b*e := by
  have hl := lt_of_lt_of_le hr hrl
  have hu : 0 ≤ u := eu ▸ sum_nonneg (fun i _ => clip_nonneg hb.le (hp i) (hq i))
  have hv : 0 ≤ v := ev ▸ sum_nonneg (fun i _ => clip_nonneg hb.le (hq i) (hp i))
  have hw0 : R ≤ d+e := by
    apply test.trans
    unfold reused
    calc
      _ ≤ ∑ i, (p i*d+q i*e) := sum_le_sum (fun i _ => min_le_right _ _)
      _ = _ := by rw [sum_add_distrib, ← sum_mul, ← sum_mul, sp, sq]; ring
  have hw : 1 ≤ (1+b)*(d+e) := by
    nlinarith only [eq, mul_le_mul_of_nonneg_left hw0 (by positivity : 0 ≤ 1+b)]
  refine ⟨(div_le_iff₀ (by positivity : 0 < l+u+v)).mpr ?_,
    (div_le_iff₀ (by positivity : 0 < l+v)).mpr ?_,
    (div_le_iff₀ (by positivity : 0 < l+u)).mpr ?_⟩
  · apply test.trans
    unfold reused
    calc
      _ ≤ ∑ i, (min (p i) (q i) + clip b (p i) (q i) +
          clip b (q i) (p i))*(d+e) :=
        sum_le_sum (fun i _ => capped_total hb.le (hp i) (hq i) hd he hw)
      _ = _ := by rw [← sum_mul, sum_add_distrib, sum_add_distrib, el, eu, ev, mul_comm]
  · have h := sum_one hp hq sp hd hw test el ev
    have ht : 1-l ≤ b*(l+v) := by
      nlinarith only [eq, hrl, mul_le_mul_of_nonneg_left hrl hb.le, mul_nonneg hb.le hv]
    nlinarith only [h, mul_le_mul_of_nonneg_right ht hd]
  · have el' : ∑ i, min (q i) (p i) = l := by simpa only [min_comm] using el
    have test' : R ≤ reused q p e d := by rw [swap_reused]; exact test
    have hw' : 1 ≤ (1+b)*(e+d) := by rwa [add_comm e]
    have h := sum_one hq hp sq he hw' test' el' eu
    have ht : 1-l ≤ b*(l+u) := by
      nlinarith only [eq, hrl, mul_le_mul_of_nonneg_left hrl hb.le, mul_nonneg hb.le hu]
    nlinarith only [h, mul_le_mul_of_nonneg_right ht he]

theorem branch_cost {p q d e b α β γ : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hd : 0 ≤ d) (he : 0 ≤ e) (hb : 0 ≤ b)
    (all : α ≤ d+e) (up : β ≤ d+e+b*d) (down : γ ≤ d+e+b*e) :
    (b*min p q - clip b p q - clip b q p)*α +
    clip b p q * β + clip b q p * γ ≤ b*(p*d+q*e) := by
  have h1 := mul_le_mul_of_nonneg_left all
    (show 0 ≤ b*min p q - clip b p q - clip b q p by linarith [clip_cap hb hp hq])
  have h2 := mul_le_mul_of_nonneg_left up (clip_nonneg hb hp hq)
  have h3 := mul_le_mul_of_nonneg_left down (clip_nonneg hb hq hp)
  have h4 := mul_le_mul_of_nonneg_right
    (show clip b p q ≤ p-min p q from min_le_left _ _) (mul_nonneg hb hd)
  have h5 := mul_le_mul_of_nonneg_right
    (show clip b q p ≤ q-min p q by rw [min_comm p q]; exact min_le_left _ _)
    (mul_nonneg hb he)
  nlinarith only [h1,h2,h3,h4,h5]

/-- If each chosen binary test, when reused as the single fixed follow-up,
leaves total error at least R, even the contingent plan must pay this much. -/
theorem frontier [Nonempty ι] (p q d e : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (sp : ∑ i, p i = 1) (sq : ∑ i, q i = 1)
    (hd : ∀ i, 0 ≤ d i) (he : ∀ i, 0 ≤ e i)
    {R : ℝ} (hr : 0 < R) (hr1 : R < 1)
    (test : ∀ i, R ≤ reused p q (d i) (e i)) :
    2*R^2/(1+R) ≤ ∑ i, (p i*d i + q i*e i) := by
  let b := (1-R)/R
  have hb : 0 < b := div_pos (sub_pos.mpr hr1) hr
  have eq : (1+b)*R = 1 := by unfold b; field_simp
  let l := ∑ i, min (p i) (q i)
  let u := ∑ i, clip b (p i) (q i)
  let v := ∑ i, clip b (q i) (p i)
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hrl : R ≤ l := (test i₀).trans (sum_le_sum (fun i _ => min_le_left _ _))
  have hu : 0 ≤ u := sum_nonneg (fun i _ => clip_nonneg hb.le (hp i) (hq i))
  have hv : 0 ≤ v := sum_nonneg (fun i _ => clip_nonneg hb.le (hq i) (hp i))
  have hcap : u+v ≤ b*l := by
    unfold u v l
    rw [← sum_add_distrib, mul_sum]
    exact sum_le_sum (fun i _ => clip_cap hb.le (hp i) (hq i))
  have ht := aggregate (hr.trans_le hrl) hu hv hb hr eq hcap
  apply le_of_mul_le_mul_left _ hb
  apply ht.trans
  change ((b*l-u-v)*(R/(l+u+v)) + u*(R/(l+v)) + v*(R/(l+u))) ≤ _
  calc
    _ = ∑ i, ((b*min (p i) (q i)-clip b (p i) (q i)-clip b (q i) (p i))*(R/(l+u+v))
        + clip b (p i) (q i)*(R/(l+v)) + clip b (q i) (p i)*(R/(l+u))) := by
      simp only [sum_add_distrib, ← sum_mul, sum_sub_distrib, ← mul_sum, l,u,v]
    _ ≤ _ := by
      rw [mul_sum]
      refine sum_le_sum (fun i _ => ?_)
      obtain ⟨a,c,f⟩ := sum_all (l:=l) (u:=u) (v:=v) hp hq sp sq (hd i) (he i)
        hr hrl hb eq (test i) rfl rfl rfl
      exact branch_cost (hp i) (hq i) (hd i) (he i) hb.le a c f

end TwoQueries
