import TwoQueries.Model

/-! A quantitative residual for near-attainment of the two-query bound.
The constants in the resulting estimates are not optimized. -/
noncomputable section
namespace TwoQueries
open Finset
variable {I : Type*} [Fintype I]

theorem row_residual {p q d e b : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hb : 0 < b) (hw : 1 ≤ (1+b)*(d+e)) :
    clip b q p * ((1+b)*(d+e)-1) - (b*min p q - clip b p q - clip b q p) ≤
    b * ((min p q + clip b q p)*(d+e) + (p-min p q)*d - min (min p q) (p*d+q*e)) := by
  have hc := capped_one hp hq hd hw
  rcases le_total p q with h|h
  · have hz : clip b p q = 0 := by
      unfold clip
      rw [min_eq_left h, sub_self, min_eq_left (mul_nonneg hb.le hp)]
    have hc' : clip b q p ≤ b * min p q := by rw [min_comm p q]; exact min_le_right _ _
    have h1 := mul_le_mul_of_nonneg_right hc' (add_nonneg hd he)
    have h2 := mul_le_mul_of_nonneg_left (min_le_left (min p q) (p*d+q*e)) hb.le
    rw [hz]
    nlinarith only [h1,h2,mul_nonneg hb.le
      (mul_nonneg (sub_nonneg.mpr (min_le_left p q)) hd)]
  · have hz : clip b q p = 0 := by
      unfold clip
      rw [min_eq_left h, sub_self, min_eq_left (mul_nonneg hb.le hq)]
    apply le_trans _ (mul_nonneg hb.le (sub_nonneg.mpr hc))
    rw [hz]
    have hc' : clip b p q ≤ b * min p q := min_le_right _ _
    linarith

theorem scalar_residual {L V R b c w d : ℝ}
    (hL : R ≤ L) (hr : 0 < R) (hb : 0 < b) (hv : 0 ≤ V)
    (hd : 0 ≤ d) (hc : 0 ≤ c) (hP : L+V ≤ 1) (eq : (1+b)*R = 1)
    (hs : R ≤ (L+V)*w + (1-L)*d)
    (hcost : V*((1+b)*w-1)-c ≤ b*((L+V)*w+(1-L)*d-R)) :
    V*(1-L-V) ≤ c + (1+b)*(w+b*d-R/(L+V)) := by
  let P := L+V
  let E := w+b*d-R/P
  have hP0 : 0 < P := add_pos_of_pos_of_nonneg (hr.trans_le hL) hv
  have he : P*E = P*w + P*b*d - R := by
    unfold E
    field_simp
    ring
  have hp : P = L+V := rfl
  have ht : 1-L ≤ b*L := by nlinarith only [eq,hL,mul_le_mul_of_nonneg_left hL hb.le]
  have hde : b*V*d ≤ P*E := by
    rw [he,hp]
    nlinarith only [hs,mul_le_mul_of_nonneg_right ht hd]
  have hE : 0 ≤ E := nonneg_of_mul_nonneg_right
    ((mul_nonneg (mul_nonneg hb.le hv) hd).trans hde) hP0
  have hPE : P*E ≤ E := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hP hE
  have hw : V*(w-R) ≤ R*(c+b*E) := by
    have h0 : (L+V)*w+(1-L)*d-R ≤ E := by
      apply le_trans _ hPE
      rw [he,hp]
      nlinarith only [mul_le_mul_of_nonneg_right ht hd, mul_nonneg (mul_nonneg hb.le hv) hd]
    have h1 : V*((1+b)*w-1) ≤ c+b*E := by
      linarith only [hcost,mul_le_mul_of_nonneg_left h0 hb.le]
    nlinarith only [mul_le_mul_of_nonneg_left h1 hr.le,congrArg (fun t => V*w*t) eq]
  have ha : (1-L)*d*V ≤ R*E := by
    have h2 : 1-L ≤ R*b := by linarith only [hL,eq]
    nlinarith only [mul_le_mul_of_nonneg_right h2 (mul_nonneg hd hv),
      mul_le_mul_of_nonneg_left (hde.trans hPE) hr.le]
  have h3 : (L+V)*(V*(w-R)) ≤ R*(c+b*E) := by
    exact (mul_le_mul_of_nonneg_left hw hP0.le).trans
      (mul_le_of_le_one_left (by positivity) hP)
  change V*(1-L-V) ≤ c + (1+b)*E
  apply le_of_mul_le_mul_left _ hr
  nlinarith only [ha,h3,mul_le_mul_of_nonneg_right hs hv]

theorem per_query_residual {p q : I → ℝ} {b R L U V d e : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (sp : ∑ i, p i = 1) (sq : ∑ i, q i = 1)
    (hd : 0 ≤ d) (he : 0 ≤ e)
    (hr : 0 < R) (hrl : R ≤ L) (hb : 0 < b) (eq : (1+b)*R = 1)
    (test : R ≤ reused p q d e)
    (el : ∑ i, min (p i) (q i) = L)
    (eu : ∑ i, clip b (p i) (q i) = U)
    (ev : ∑ i, clip b (q i) (p i) = V) :
    V*(1-L-V) ≤ (b*L-U-V) + (1+b)*(d+e+b*d-R/(L+V)) := by
  have hv : 0 ≤ V := ev ▸ sum_nonneg (fun i _ => clip_nonneg hb.le (hq i) (hp i))
  have hw0 : R ≤ d+e := by
    apply test.trans
    unfold reused
    calc
      _ ≤ ∑ i, (p i*d+q i*e) := sum_le_sum (fun i _ => min_le_right _ _)
      _ = _ := by rw [sum_add_distrib, ← sum_mul, ← sum_mul, sp, sq]; ring
  have hw : 1 ≤ (1+b)*(d+e) := by
    nlinarith only [eq, mul_le_mul_of_nonneg_left hw0 (by positivity : 0 ≤ 1+b)]
  have hc : 0 ≤ b*L-U-V := by
    have cap := sum_le_sum (s:=univ) (fun i _ => clip_cap hb.le (hp i) (hq i))
    rw [sum_add_distrib, ← mul_sum, el, eu, ev] at cap
    linarith
  have hP : L+V ≤ 1 := by
    have hvx : V ≤ ∑ i, (q i-min (p i) (q i)) := by
      rw [← ev]
      exact sum_le_sum (fun i _ => by rw [min_comm (p i)]; exact min_le_left _ _)
    rw [sum_sub_distrib, sq, el] at hvx
    linarith
  apply scalar_residual hrl hr hb hv hd hc hP eq (sum_one hp hq sp hd hw test el ev)
  have sumCost := sum_le_sum (s:=univ) (fun i _ => row_residual (hp i) (hq i) hd he hb hw)
  unfold reused at test
  simp only [sum_sub_distrib, sum_add_distrib, ← sum_mul, ← mul_sum, sp, el, eu, ev] at sumCost
  nlinarith only [sumCost,mul_le_mul_of_nonneg_left test hb.le]

theorem deficit_branch {p q d e b L U V R : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hb : 0 < b) (hr : 0 < R) (eq : (1+b)*R = 1)
    (all : R/(L+U+V) ≤ d+e)
    (up : V*(1-L-V) ≤ (b*L-U-V) + (1+b)*(d+e+b*d-R/(L+V)))
    (dn : U*(1-L-U) ≤ (b*L-U-V) + (1+b)*(d+e+b*e-R/(L+U))) :
    (b*min p q - clip b p q - clip b q p)*(R/(L+U+V)) +
      clip b p q*(R/(L+V) + R*(V*(1-L-V)-(b*L-U-V))) +
      clip b q p*(R/(L+U) + R*(U*(1-L-U)-(b*L-U-V))) ≤
      b*(p*d+q*e) := by
  apply branch_cost hp hq hd he hb.le all
  · have h := mul_le_mul_of_nonneg_left up hr.le
    nlinarith only [h,congrArg (fun t => t*(d+e+b*d-R/(L+V))) eq]
  · have h := mul_le_mul_of_nonneg_left dn hr.le
    nlinarith only [h,congrArg (fun t => t*(d+e+b*e-R/(L+U))) eq]

/-- A quantitative refinement of the curve. L is the first common mass,
U and V the totals of the capped imbalances. No division by U or V is needed. -/
theorem deficit_bound [Nonempty I] (p q d e : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (sp : ∑ i, p i = 1) (sq : ∑ i, q i = 1)
    (hd : ∀ i, 0 ≤ d i) (he : ∀ i, 0 ≤ e i)
    {R : ℝ} (hr : 0 < R) (hr1 : R < 1)
    (test : ∀ i, R ≤ reused p q (d i) (e i)) :
    let b := (1-R)/R
    let L := ∑ i, min (p i) (q i)
    let U := ∑ i, clip b (p i) (q i)
    let V := ∑ i, clip b (q i) (p i)
    let A := ∑ i, (p i*d i+q i*e i)
    R*U*V*(2-2*L-U-V) ≤ R*(U+V)*(b*L-U-V) + b*(A-2*R^2/(1+R)) := by
  let b := (1-R)/R
  have hb : 0 < b := div_pos (sub_pos.mpr hr1) hr
  have eq : (1+b)*R = 1 := by unfold b; field_simp
  let L := ∑ i, min (p i) (q i)
  let U := ∑ i, clip b (p i) (q i)
  let V := ∑ i, clip b (q i) (p i)
  obtain ⟨i₀⟩ := ‹Nonempty I›
  have hrl : R ≤ L := (test i₀).trans (sum_le_sum (fun i _ => min_le_left _ _))
  have hu : 0 ≤ U := sum_nonneg (fun i _ => clip_nonneg hb.le (hp i) (hq i))
  have hv : 0 ≤ V := sum_nonneg (fun i _ => clip_nonneg hb.le (hq i) (hp i))
  have hcap : U+V ≤ b*L := by
    unfold U V L
    rw [← sum_add_distrib, mul_sum]
    exact sum_le_sum (fun i _ => clip_cap hb.le (hp i) (hq i))
  have ht := aggregate (hr.trans_le hrl) hu hv hb hr eq hcap
  have hm : ∑ i, min (q i) (p i) = L := by
    apply sum_congr rfl
    exact fun i _ => min_comm _ _
  have hres :
      (b*L-U-V)*(R/(L+U+V)) +
      U*(R/(L+V) + R*(V*(1-L-V)-(b*L-U-V))) +
      V*(R/(L+U) + R*(U*(1-L-U)-(b*L-U-V))) ≤
      b*∑ i, (p i*d i+q i*e i) := by
    calc
      _ = ∑ i, ((b*min (p i) (q i)-clip b (p i) (q i)-clip b (q i) (p i))*(R/(L+U+V)) +
            clip b (p i) (q i)*(R/(L+V) + R*(V*(1-L-V)-(b*L-U-V))) +
            clip b (q i) (p i)*(R/(L+U) + R*(U*(1-L-U)-(b*L-U-V)))) := by
        simp only [sum_add_distrib, ← sum_mul, sum_sub_distrib, ← mul_sum, L,U,V]
      _ ≤ _ := by
        conv_rhs => rw [mul_sum]
        refine sum_le_sum (fun i _ => ?_)
        have h := (sum_all (l:=L) (u:=U) (v:=V) hp hq sp sq (hd i) (he i)
          hr hrl hb eq (test i) rfl rfl rfl).1
        have a := per_query_residual (L:=L) (U:=U) (V:=V) hp hq sp sq
          (hd i) (he i) hr hrl hb eq (test i) rfl rfl rfl
        have test' : R ≤ reused q p (e i) (d i) := by rw [swap_reused]; exact test i
        have k := per_query_residual (L:=L) (U:=V) (V:=U) hq hp sq sp
          (he i) (hd i) hr hrl hb eq test' hm rfl rfl
        rw [add_comm (e i) (d i)] at k
        have ck : b*L-V-U=b*L-U-V := by ring
        rw [ck] at k
        exact deficit_branch (hp i) (hq i) (hd i) (he i) hb hr eq h a k
  change R*U*V*(2-2*L-U-V) ≤ R*(U+V)*(b*L-U-V) +
    b*((∑ i, (p i*d i+q i*e i))-2*R^2/(1+R))
  nlinarith only [hres,ht]

/-- Direct certificate in terms of an actual menu and its first-report laws. -/
theorem menu_stability {A Y : Type*} [Nonempty I] [Fintype Y]
    (p q : I → ℝ) (P Q : A → Y → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (sp : ∑ i, p i = 1) (sq : ∑ i, q i = 1)
    (hP : ∀ a j, 0 ≤ P a j) (hQ : ∀ a j, 0 ≤ Q a j)
    (sP : ∀ a, ∑ j, P a j = 1) (sQ : ∀ a, ∑ j, Q a j = 1)
    {R : ℝ} (hr : 0 < R) (hr1 : R < 1)
    (fixed : ∀ a, R ≤ risk p q P Q (fun _ => a)) (act : I → A) :
    let b := (1-R)/R
    let L := ∑ i, min (p i) (q i)
    let U := ∑ i, clip b (p i) (q i)
    let V := ∑ i, clip b (q i) (p i)
    R*U*V*(2-2*L-U-V) ≤ R*(U+V)*(b*L-U-V) +
      b*(risk p q P Q act - 2*R^2/(1+R)) := by
  have ex := fun i => best_test (p i) (q i) (P (act i)) (Q (act i))
    (hP (act i)) (hQ (act i)) (sP (act i)) (sQ (act i))
  choose d e hd he eq rangeBound using ex
  have test : ∀ i, R ≤ reused p q (d i) (e i) := by
    intro i
    apply (fixed (act i)).trans
    exact sum_le_sum (fun j _ => rangeBound i (p j) (q j))
  unfold risk
  simp_rw [eq]
  exact deficit_bound p q d e hp hq sp sq hd he hr hr1 test

end TwoQueries
