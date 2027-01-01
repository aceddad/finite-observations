import TwoQueries.Scalar

/-!
Scalar bounds for a prior-independent lottery. See query-lottery.md
for the upper hull construction and the reduction to these cases.
-/
noncomputable section
namespace TwoQueries


/-- The two unclipped peaks can be shared at the sharp constant. -/
theorem inner_product_bound {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha' : a ≤ 1) (hb' : b ≤ 1) :
    a*b*((1-a)*(1-b)) ≤ (3-2*Real.sqrt 2)/2 * ((a+b)*(1-a*b)) := by
  let x := (a+b)/2
  let C := (3-2*Real.sqrt 2)/2
  have hx : 0 ≤ x := by unfold x; positivity
  have hx' : x ≤ 1 := by unfold x; linarith
  have hC : 0 ≤ C := by
    unfold C
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have h1 : a*b ≤ x^2 := by unfold x; nlinarith only [sq_nonneg (a-b)]
  have h2 : (1-a)*(1-b) ≤ (1-x)^2 := by unfold x; nlinarith only [sq_nonneg (a-b)]
  have h3 : x*(1-x) ≤ 2*C*(1+x) := by
    have hv := peak_bound hx
    have hz : 0 < 1+x := by positivity
    have eh : x-2*x^2/(1+x)=x*(1-x)/(1+x) := by field_simp; ring
    rw [eh] at hv
    have hg : x*(1-x)/(1+x) ≤ 2*C := by unfold C; linarith only [hv]
    exact (div_le_iff₀ hz).mp hg
  calc
    _ ≤ x^2*(1-x)^2 := mul_le_mul h1 h2
      (mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr hb')) (sq_nonneg _)
    _ ≤ C * (2*x*(1-x^2)) := by
      nlinarith only [mul_le_mul_of_nonneg_left h3 (mul_nonneg hx (sub_nonneg.mpr hx'))]
    _ ≤ _ := by
      change C * (2*x*(1-x^2)) ≤ C * ((a+b)*(1-a*b))
      rw [show 2*x=a+b by unfold x; ring]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith only [h1])
        (add_nonneg ha hb)) hC


def seventh (t : ℝ) : ℝ :=
  309268*t^7-373060*t^6+56142*t^5+48690*t^4-5535*t^3-1647*t^2+135*t+27

set_option maxHeartbeats 2000000 in
theorem seventh_nonneg {t : ℝ} (ht : 1/4 ≤ t) (ht' : t ≤ 1) : 0 ≤ seventh t := by
  rcases le_total t (2/3) with h|h
  · let x := 4*t-1
    let y := 2-3*t
    have hx : 0 ≤ x := by unfold x; linarith
    have hy : 0 ≤ y := by unfold y; linarith
    have he : 5^7 * seventh t = 723300*x^0*y^7 +
        7667900*x^1*y^6 +
        35107350*x^2*y^5 +
        79607250*x^3*y^4 +
        88383125*x^4*y^3 +
        40746225*x^5*y^2 +
        3351675*x^6*y^1 +
        230075*x^7*y^0 := by
      unfold seventh x y
      ring
    apply nonneg_of_mul_nonneg_right _ (show (0:ℝ) < 5^7 by norm_num)
    rw [he]
    positivity
  · let x := 3*t-2
    let y := 1-t
    have hx : 0 ≤ x := by unfold x; linarith
    have hy : 0 ≤ y := by unfold y; linarith
    have he : seventh t = 230075*x^0*y^7 +
        295980*x^1*y^6 +
        956010*x^2*y^5 +
        2302040*x^3*y^4 +
        2445645*x^4*y^3 +
        1283820*x^5*y^2 +
        332198*x^6*y^1 +
        34020*x^7*y^0 := by
      unfold seventh x y
      ring
    rw [he]
    positivity

set_option maxHeartbeats 1200000 in
theorem envelope_cost {t : ℝ} (ht : 1/4 ≤ t) (ht' : t ≤ 1) :
    let k := 2*t^2/(1+t)^2
    let c : ℝ := 3/35
    4*((1-t^2)/(1+t^2))*(k-c)^3 ≤ 27*c^2*k^2 := by
  intro k c
  have h : 0 ≤ t := by linarith
  have e : (27*c^2*k^2-4*((1-t^2)/(1+t^2))*(k-c)^3) *
      ((1+t)^5*(1+t^2)*35^3) = 4*seventh t := by
    unfold k c seventh
    field_simp
    ring
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_left _ (show 0 < (1+t)^5*(1+t^2)*35^3 by positivity)
  rw [e]
  exact mul_nonneg (by norm_num) (seventh_nonneg ht ht')

theorem cubic_max {k c z : ℝ} (hk : c ≤ k) (hz : z ≤ 1) (hkp : 0 ≤ k) :
    27*k^2*((1-z)^2*(k*z-c)) ≤ 4*(k-c)^3 := by
  have e : 4*(k-c)^3-27*k^2*((1-z)^2*(k*z-c)) =
      (2*(k-c)-3*k*(1-z))^2 * ((k-c)+3*k*(1-z)) := by ring
  apply sub_nonneg.mp
  rw [e]
  exact mul_nonneg (sq_nonneg _) (add_nonneg (sub_nonneg.mpr hk)
    (mul_nonneg (by positivity) (sub_nonneg.mpr hz)))

/-- The two weighted segments can share their inner errors when only
one of the unconstrained optimizers lies outside the safe vertex set. -/
theorem harmonic_tangent {u X t H : ℝ} (ht : 0 ≤ t) (hu : 0 < u)
    (hX : 0 ≤ X) (h : H*(u+t^2*X) ≤ u*t^2*X) :
    H ≤ (2*t^2/(1+t)^2)*((u+X)/2) := by
  have he : H*(1+t)^2 ≤ t^2*(u+X) := by
    apply le_of_mul_le_mul_right _ (show 0 < u+t^2*X by positivity)
    nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (1+t)),
      mul_nonneg (sq_nonneg t) (sq_nonneg (u-t*X))]
  have hd : 0 < (1+t)^2 := by positivity
  rw [show (2*t^2/(1+t)^2)*((u+X)/2) = (t^2*(u+X))/(1+t)^2 by ring]
  exact (le_div_iff₀ hd).mpr he

theorem single_clip {u X t H K C : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hu : 0 < u) (hu' : u ≤ 1) (hX : 0 ≤ X) (hX' : X ≤ 1)
    (hc : 3/35 ≤ C) (hh : C ≤ H)
    (h1 : H*(u+t^2*X) ≤ u*t^2*X) (h2 : K ≤ (1-t^2)/(1+t^2)*(1-u)) :
    K*(H-C)*(1-X) ≤ C^2 := by
  let c : ℝ := 3/35
  let z := (u+X)/2
  let k := 2*t^2/(1+t)^2
  let a := (1-t^2)/(1+t^2)
  have az : 0 ≤ a := div_nonneg (by nlinarith) (by positivity)
  have hz : z ≤ 1 := by unfold z; linarith
  have hab : H ≤ k*z := harmonic_tangent ht hu hX h1
  have kc : c ≤ k := (hc.trans hh).trans (hab.trans (mul_le_of_le_one_right
    (by unfold k; positivity) hz))
  have hp : 0 < k := lt_of_lt_of_le (by unfold c; norm_num) kc
  have ht0 : 1/4 ≤ t := by
    have h3 : 3/35*(1+t)^2 ≤ 2*t^2 := (le_div_iff₀ (by positivity)).mp kc
    by_contra! bad
    nlinarith only [h3,mul_nonneg ht (sub_nonneg.mpr bad.le),bad]
  have hc0 : 0 ≤ H-C := sub_nonneg.mpr hh
  have hprod : (1-u)*(1-X) ≤ (1-z)^2 := by
    unfold z
    nlinarith only [sq_nonneg (u-X)]
  calc
    _ = K*(1-X)*(H-C) := by ring
    _ ≤ a*(1-u)*(1-X)*(H-C) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr hX')) hc0
    _ ≤ a*(1-z)^2*(k*z-c) := by
      rw [mul_assoc a (1-u)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hprod az)
        (sub_le_sub hab hc) hc0 (mul_nonneg az (sq_nonneg _))
    _ ≤ c^2 := by
      have h4 : 4*a*(k-c)^3 ≤ 27*c^2*k^2 := envelope_cost ht0 ht'
      have h5 := mul_le_mul_of_nonneg_left (cubic_max kc hz hp.le) az
      apply le_of_mul_le_mul_left _ (show 0 < 27*k^2 by positivity)
      nlinarith only [h4,h5]
    _ ≤ C^2 := pow_le_pow_left₀ (by norm_num) hc 2

def sideNumerator (A B c : ℝ) : ℝ :=
  (1-A)*(1-A-2*c)*(B*(A*(1-B-c)-c)-c*(A+B)*(1-B-c))

set_option maxHeartbeats 2000000 in
theorem double_clip {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (la : A ≤ 2*Real.sqrt 2-2) (lb : B ≤ 2*Real.sqrt 2-2) :
    let c := (3-2*Real.sqrt 2)/2
    sideNumerator A B c + sideNumerator B A c ≤
      c*(A+B)*(1-A-2*c)*(1-B-2*c) := by
  intro c
  let s := (A+B)/2
  let d := (A-B)/2
  let t := Real.sqrt 2
  have ht : t^2=2 := Real.sq_sqrt (by norm_num)
  have he : c*(A+B)*(1-A-2*c)*(1-B-2*c) -
      (sideNumerator A B c + sideNumerator B A c) =
      2*(t-1/2-s)*(s*(s-2+t)^2*(2*t-2-s)+d^2*(2*s^2-2*s+1-d^2)) -
      s*(t^2-2)*(s-2*t+2)*(2*s-2*t+1) := by
    unfold sideNumerator s d c t
    ring
  have h0 : 0 ≤ s := by unfold s; positivity
  have hs : s ≤ 2*t-2 := by unfold s t; linarith
  have hq : 0 ≤ t-1/2-s := by nlinarith only [ht,hs]
  have hc : 0 ≤ 2*s^2-2*s+1-d^2 := by
    have hd : d^2 ≤ s^2 := by unfold s d; nlinarith only [mul_nonneg hA hB]
    nlinarith only [hd,sq_nonneg (1-s)]
  have hr : 0 ≤ 2*t-2-s := by linarith
  apply sub_nonneg.mp
  rw [he,ht,sub_self,mul_zero,zero_mul,zero_mul,sub_zero]
  positivity

end TwoQueries
