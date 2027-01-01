import TwoQueries.Sharp
import Mathlib.Data.Fintype.BigOperators

/-!
An arbitrary prior and a two-valued first report. The four entries
p i and q i are joint masses, so risk is now the actual probability
of error. No prior factors need to be inserted in the overlap sum.
-/
noncomputable section
namespace TwoQueries
open Finset

/-- The harmonic inequality after ordering the two first likelihood ratios. -/
theorem ordered_pair {p q r s d e f g R : ℝ}
    (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hd : 0 ≤ d) (hg : 0 ≤ g) (order : r*q ≤ p*s)
    (a : R ≤ p+r) (b : R ≤ q+s) (hR : 0 ≤ R)
    (a1 : R ≤ (p+r)*d+(q+s)*e) (a2 : R ≤ (p+r)*f+(q+s)*g)
    (c1 : R ≤ (p*d+q*e)+r) (c2 : R ≤ q+(r*f+s*g)) :
    let u := p+r-R
    let v := q+s-R
    let gain := R - ((p*d+q*e)+(r*f+s*g))
    gain*(u*v+R*(u+v)) ≤ R*u*v := by
  let X := p*d+q*e
  let Y := r*f+s*g
  have h1 : q*R ≤ (q+s)*X := by
    unfold X
    nlinarith only [mul_le_mul_of_nonneg_left a1 hq, mul_le_mul_of_nonneg_right order hd]
  have h2 : r*R ≤ (p+r)*Y := by
    unfold Y
    nlinarith only [mul_le_mul_of_nonneg_left a2 hr, mul_le_mul_of_nonneg_right order hg]
  have hd1 : R*(R-(X+Y)) ≤ (q+s-R)*X := by
    change R ≤ q+Y at c2
    nlinarith only [h1,mul_le_mul_of_nonneg_left c2 hR]
  have hd2 : R*(R-(X+Y)) ≤ (p+r-R)*Y := by
    change R ≤ X+r at c1
    nlinarith only [h2,mul_le_mul_of_nonneg_left c1 hR]
  change (R-(X+Y))*((p+r-R)*(q+s-R)+R*((p+r-R)+(q+s-R))) ≤ R*(p+r-R)*(q+s-R)
  nlinarith only [mul_le_mul_of_nonneg_right hd1 (sub_nonneg.mpr a),
    mul_le_mul_of_nonneg_right hd2 (sub_nonneg.mpr b)]

theorem reuse_bool {A Y : Type*} [Fintype Y] (p q : Bool → ℝ) (P Q : A → Y → ℝ)
    (hP : ∀ a j, 0 ≤ P a j) (hQ : ∀ a j, 0 ≤ Q a j)
    (sP : ∀ a, ∑ j, P a j = 1) (sQ : ∀ a, ∑ j, Q a j = 1)
    {R : ℝ} (fixed : ∀ a, R ≤ risk p q P Q (fun _ => a)) (act : Bool → A)
    (i : Bool) :
    ∃ d e : ℝ, 0 ≤ d ∧ 0 ≤ e ∧
      overlap (p i) (q i) (P (act i)) (Q (act i)) = p i*d+q i*e ∧
      R ≤ (p i+p (!i))*d+(q i+q (!i))*e ∧
      R ≤ (p i*d+q i*e)+p (!i) ∧ R ≤ (p i*d+q i*e)+q (!i) := by
  obtain ⟨d,e,hd,he,hk,h⟩ := best_test (p i) (q i) (P (act i)) (Q (act i))
    (hP _) (hQ _) (sP _) (sQ _)
  have hf : R ≤ (p i*d+q i*e) + overlap (p (!i)) (q (!i)) (P (act i)) (Q (act i)) := by
    rw [← hk]
    have z := fixed (act i)
    rw [risk, Fintype.sum_bool] at z
    cases i
    · simpa only [Bool.not_false,add_comm] using z
    · simpa only [Bool.not_true] using z
  have hm := hf.trans (add_le_add_left (h (p (!i)) (q (!i))) (p i*d+q i*e))
  have hm' : R ≤ min (min (p (!i)) (q (!i))) (p (!i)*d+q (!i)*e) + (p i*d+q i*e) := by
    rw [add_comm]
    exact hm
  obtain ⟨hh,ht⟩ := le_min_iff.mp (show R-(p i*d+q i*e) ≤ _ from sub_le_iff_le_add.mpr hm')
  obtain ⟨ha,hb⟩ := le_min_iff.mp hh
  exact ⟨d,e,hd,he,hk,by linarith only [ht],by linarith only [ha],by linarith only [hb]⟩

/-- Sharp upper bound with a two-valued first answer, in product form.
The two prior probabilities are the row sums a and b. -/
theorem binary_prior_bound {A Y : Type*} [Fintype Y] (p q : Bool → ℝ) (P Q : A → Y → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hP : ∀ a j, 0 ≤ P a j) (hQ : ∀ a j, 0 ≤ Q a j)
    (sP : ∀ a, ∑ j, P a j = 1) (sQ : ∀ a, ∑ j, Q a j = 1)
    {R a b : ℝ} (sa : p true+p false=a) (sb : q true+q false=b)
    (ha : R ≤ a) (hb : R ≤ b) (hr : 0 ≤ R)
    (fixed : ∀ act, R ≤ risk p q P Q (fun _ => act)) (act : Bool → A) :
    (R - risk p q P Q act) * (a*b-R^2) ≤ R*(a-R)*(b-R) := by
  obtain ⟨d,e,hd,he,hk,ha1,h1,h1'⟩ := reuse_bool p q P Q hP hQ sP sQ fixed act true
  obtain ⟨f,g,hf,hg,hj,ha2,h2,h2'⟩ := reuse_bool p q P Q hP hQ sP sQ fixed act false
  simp only [Bool.not_false, Bool.not_true] at *
  rw [risk,Fintype.sum_bool,hk,hj]
  subst a b
  rcases le_total (p false * q true) (p true * q false) with ord|ord
  · have o := ordered_pair (hq true) (hp false) hd hg ord ha hb hr ha1 (by
      rw [add_comm (p true),add_comm (q true)]; exact ha2) h1 (by linarith only [h2'])
    dsimp only at o
    nlinarith only [o]
  · have xa : R ≤ p false+p true := by linarith only [ha]
    have xb : R ≤ q false+q true := by linarith only [hb]
    have o := ordered_pair (hq false) (hp true) hf he ord xa xb hr ha2 (by
      rw [add_comm (p false),add_comm (q false)]; exact ha1) h2 (by linarith only [h1'])
    dsimp only at o
    nlinarith only [o]

/-- A truthful positive result and a state-dependent miss rate. -/
def sensor (m : ℝ) (truth a : Bool) : Bool → ℝ := checkLaw m truth a

theorem sensor_overlap {x y m n : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hm : m ≤ 1) (hn : n ≤ 1) (a : Bool) :
    overlap x y (sensor m true a) (sensor n false a) =
    if a then min (x*m) y else min x (y*n) := by
  have hx' := mul_nonneg hx (sub_nonneg.mpr hm)
  have hy' := mul_nonneg hy (sub_nonneg.mpr hn)
  cases a <;> simp [overlap, Fintype.sum_bool, sensor, checkLaw, hx', hy']

/-- The two slopes and masses for the attaining two-valued experiment.
The row totals a and b are prior weights. -/
theorem witness_parameters {R a b : ℝ} (hr : 0 < R) (ha : R < a) (hb : R < b) :
    ∃ m n x y : ℝ, 0 ≤ m ∧ m ≤ 1 ∧ 0 ≤ n ∧ n ≤ 1 ∧ 0 ≤ x ∧ 0 ≤ y ∧
      m*a = R ∧ n*b = R ∧ x+n*y=a ∧ m*x+y=b := by
  have ha' := hr.trans ha
  have hb' := hr.trans hb
  have hd : 0 < a*b-R^2 := by
    nlinarith only [mul_lt_mul_of_pos_right ha hb', mul_lt_mul_of_pos_left hb hr]
  refine ⟨R/a,R/b,(a-R)*a*b/(a*b-R^2),(b-R)*a*b/(a*b-R^2),
    (by positivity),(div_le_one ha').mpr ha.le,
    (by positivity),(div_le_one hb').mpr hb.le,
    div_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr ha.le) ha'.le) hb'.le) hd.le,
    div_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hb.le) ha'.le) hb'.le) hd.le,
    div_mul_cancel₀ _ ha'.ne',div_mul_cancel₀ _ hb'.ne',?_,?_⟩
  · field_simp
    ring
  · field_simp
    ring

theorem witness_scores {R a b m n x y : ℝ}
    (hm : 0 ≤ m) (hm' : m ≤ 1) (hn : 0 ≤ n) (hn' : n ≤ 1) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ma : m*a = R) (nb : n*b = R) (sa : x+n*y=a) (sb : m*x+y=b) :
    let p : Bool → ℝ := fun i => if i then x else n*y
    let q : Bool → ℝ := fun i => if i then m*x else y
    let err := risk p q (sensor m true) (sensor n false)
    (∀ c, err (fun _ => c) = R) ∧
    (R - err (fun i => !i))*(a*b-R^2) = R*(a-R)*(b-R) := by
  have mn : m*n ≤ 1 := mul_le_one₀ hm' hn hn'
  have a1 : m*x*n ≤ x := by nlinarith only [mul_le_mul_of_nonneg_right mn hx]
  have a2 : n*y*m ≤ y := by nlinarith only [mul_le_mul_of_nonneg_right mn hy]
  have ev : (R-(m*x*n+n*y*m))*(a*b-R^2) = R*(a-R)*(b-R) := by
    have hprod : m*n*(a*b) = R^2 := by
      calc
        _ = (m*a)*(n*b) := by ring
        _ = _ := by rw [ma,nb,sq]
    have h1 : (a*b-R^2)*(x+y) = (a+b-2*R)*a*b := by
      have ex : (1-m*n)*x = a-R := by
        nlinarith only [sa,nb,congrArg (fun t => n*t) sb]
      have ey : (1-m*n)*y = b-R := by
        nlinarith only [sb,ma,congrArg (fun t => m*t) sa]
      nlinarith only [congrArg (fun t => t*(x+y)) hprod,
        congrArg (fun t => t*(a*b)) ex,congrArg (fun t => t*(a*b)) ey]
    nlinarith only [congrArg (fun t => t*(a+b-2*R)) hprod,congrArg (fun t => m*n*t) h1]
  dsimp only
  constructor
  · intro c
    rw [risk,Fintype.sum_bool]
    simp only [Bool.false_eq_true, if_true, if_false]
    rw [sensor_overlap hx (mul_nonneg hm hx) hm' hn',
      sensor_overlap (mul_nonneg hn hy) hy hm' hn']
    have t1 : min (n*y) (y*n) = n*y := by rw [mul_comm y n,min_self]
    have t2 : min (x*m) (m*x) = x*m := by rw [mul_comm m x,min_self]
    cases c <;> simp [min_eq_right a1, min_eq_left a2,t1,t2]
    · nlinarith only [nb,congrArg (fun t => n*t) sb]
    · nlinarith only [ma,congrArg (fun t => m*t) sa]
  · rw [risk,Fintype.sum_bool]
    simp only [Bool.false_eq_true, if_true, if_false]
    rw [sensor_overlap hx (mul_nonneg hm hx) hm' hn',
      sensor_overlap (mul_nonneg hn hy) hy hm' hn']
    simpa only [Bool.not_false, Bool.not_true, Bool.false_eq_true, if_true, if_false,
      min_eq_right a1, min_eq_left a2] using ev

theorem uniform_envelope {a b R gain : ℝ}
    (h : a+b=1) (hR : 0 ≤ R) (hr : R < a) (hs : R < b)
    (bound : gain*(a*b-R^2) ≤ R*(a-R)*(b-R)) :
    gain ≤ R*(1-2*R)/(1+2*R) := by
  have hd : 0 < a*b - R^2 := by
    nlinarith only [mul_lt_mul_of_pos_right hr (hR.trans_lt hs),mul_le_mul_of_nonneg_left hs.le hR]
  have hb : 0 ≤ 1-4*a*b := by
    nlinarith only [sq_nonneg (a-b),congrArg (fun t : ℝ => t^2) h]
  have he : R*(1-2*R)*(a*b-R^2) - R*(a-R)*(b-R)*(1+2*R) = R^2*(1-4*a*b) := by
    nlinarith only [congrArg (fun t : ℝ => R^2*(1+2*R)*t) h]
  apply (le_div_iff₀ (by positivity : 0 < 1+2*R)).mpr
  apply le_of_mul_le_mul_right _ hd
  nlinarith only [he, mul_nonneg (sq_nonneg R) hb,
    mul_le_mul_of_nonneg_right bound (by positivity : 0 ≤ 1+2*R)]

end TwoQueries
