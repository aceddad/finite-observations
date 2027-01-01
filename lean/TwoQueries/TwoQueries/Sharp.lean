import TwoQueries.Model
import Mathlib.Data.Fintype.BigOperators

/-! A noisy first name followed by a one-sided check. -/
noncomputable section
namespace TwoQueries

/-- A correct first answer has probability 1 / (1 + R). -/
def nameLaw (R : ℝ) (truth y : Bool) : ℝ :=
  if y = truth then 1/(1+R) else R/(1+R)

/-- Only the chosen name can produce a positive reply. -/
def checkLaw (R : ℝ) (truth a hit : Bool) : ℝ :=
  if a = truth then (if hit then 1-R else R) else (if hit then 0 else 1)

theorem valid_example {R : ℝ} (hr : 0 ≤ R) (hr1 : R ≤ 1) :
    (∀ t y, 0 ≤ nameLaw R t y) ∧ (∀ t, ∑ y, nameLaw R t y = 1) ∧
    (∀ t a y, 0 ≤ checkLaw R t a y) ∧ (∀ t a, ∑ y, checkLaw R t a y = 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t y
    unfold nameLaw
    split <;> positivity
  · intro t
    cases t <;> simp [Fintype.sum_bool, nameLaw] <;> field_simp
    ring
  · intro t a y
    unfold checkLaw
    split_ifs <;> linarith
  · intro t a
    cases t <;> cases a <;> simp [Fintype.sum_bool, checkLaw]

theorem check_overlap {x y R : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hr : R ≤ 1) (a : Bool) :
    overlap x y (checkLaw R false a) (checkLaw R true a) =
    if a then min x (y*R) else min (x*R) y := by
  have hx' := mul_nonneg hx (sub_nonneg.mpr hr)
  have hy' := mul_nonneg hy (sub_nonneg.mpr hr)
  cases a <;> simp [overlap, Fintype.sum_bool, checkLaw, hx', hy']

/-- Both preannounced questions have exactly the prescribed error.
The rule asking about the other name attains the lower bound. -/
theorem sharp_example {R : ℝ} (hr : 0 ≤ R) (hr1 : R ≤ 1) :
    (∀ a, risk (nameLaw R false) (nameLaw R true)
        (checkLaw R false) (checkLaw R true) (fun _ => a) = R) ∧
    risk (nameLaw R false) (nameLaw R true)
        (checkLaw R false) (checkLaw R true) (fun i => !i) = 2*R^2/(1+R) := by
  have hn := (valid_example hr hr1).1
  have h1 : 1/(1+R)*R = R/(1+R) := by ring
  have h2 : R/(1+R)*R ≤ 1/(1+R) := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  have h3 : R/(1+R)*R + R/(1+R) = R := by field_simp; ring
  simp only [one_div] at h1 h2
  constructor
  · intro a
    unfold risk
    rw [Fintype.sum_bool, check_overlap (hn _ _) (hn _ _) hr1,
      check_overlap (hn _ _) (hn _ _) hr1]
    cases a <;> simp [nameLaw, h1, min_eq_left h2, min_eq_right h2] <;> linarith
  · unfold risk
    rw [Fintype.sum_bool, check_overlap (hn _ _) (hn _ _) hr1,
      check_overlap (hn _ _) (hn _ _) hr1]
    simp [nameLaw, min_eq_left h2, min_eq_right h2]
    ring

/-- Direct probability statement with a fixed optimal query and an
arbitrary adaptive alternative. Only the probability laws and the
fixed optimum are assumed. -/
theorem maximal_gain {I A Y : Type*} [Fintype I] [Nonempty I] [Fintype Y]
    (p q : I → ℝ) (P Q : A → Y → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (sp : ∑ i, p i = 1) (sq : ∑ i, q i = 1)
    (hP : ∀ a j, 0 ≤ P a j) (hQ : ∀ a j, 0 ≤ Q a j)
    (sP : ∀ a, ∑ j, P a j = 1) (sQ : ∀ a, ∑ j, Q a j = 1)
    (a₀ : A) (fixed : ∀ a, risk p q P Q (fun _ => a₀) ≤ risk p q P Q (fun _ => a))
    (act : I → A) :
    (1-risk p q P Q act/2) - (1-risk p q P Q (fun _ => a₀)/2)
      ≤ (3-2*Real.sqrt 2)/2 := by
  have h0 : 0 ≤ risk p q P Q (fun _ => a₀) := by
    exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ =>
      le_min (mul_nonneg (hp i) (hP a₀ j)) (mul_nonneg (hq i) (hQ a₀ j))))
  have h1 : risk p q P Q (fun _ => a₀) ≤ 1 := by
    calc
      _ ≤ ∑ i, p i := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        calc
          _ ≤ ∑ j, p i*P a₀ j := Finset.sum_le_sum (fun j _ => min_le_left _ _)
          _ = _ := by rw [← Finset.mul_sum, sP, mul_one]
      _ = _ := sp
  exact probability_gap h0 (two_query_bound p q P Q hp hq sp sq hP hQ sP sQ h0 h1 fixed act)

/-- The peak of the bound is a difference of actual optimal scores. -/
theorem maximal_gain_attained :
    let R := Real.sqrt 2 - 1
    let score := fun a => 1 - risk (nameLaw R false) (nameLaw R true)
        (checkLaw R false) (checkLaw R true) a / 2
    0 ≤ R ∧ R ≤ 1 ∧
    (∀ a, score (fun _ => a) = 1-R/2) ∧
    (∀ act, score act ≤ score (fun i => !i)) ∧
    score (fun i => !i) - score (fun _ => false) = (3-2*Real.sqrt 2)/2 := by
  obtain ⟨h0,h1,h2⟩ := peak_attained
  obtain ⟨hn,sn,hc,sc⟩ := valid_example h0.le h1.le
  obtain ⟨fixed,adaptive⟩ := sharp_example h0.le h1.le
  dsimp only
  refine ⟨h0.le,h1.le,fun a => by rw [fixed a],?_,?_⟩
  · intro act
    rw [adaptive]
    have h := two_query_bound _ _ _ _ (hn false) (hn true) (sn false) (sn true)
      (hc false) (hc true) (sc false) (sc true) h0.le h1.le (fun a => (fixed a).ge) act
    linarith only [h]
  · rw [adaptive,fixed false]
    linarith only [h2]

end TwoQueries
