import SharpTV.KernelDefs
import Mathlib.Data.Complex.Trigonometric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The product-overlap identity from the single characteristic function formula.
All denominators involving a zero mass are dealt with before using log laws. -/
noncomputable section
open MeasureTheory
open scoped BigOperators Classical
namespace SharpTV

private theorem log_flip (a b : ℝ) :
    Real.log (b/a) = -Real.log (a/b) := by
  rw [← Real.log_inv, inv_div]

/-- The transform of a symmetric experiment is real, with known sign oscillations. -/
theorem charBit_complement (p u : ℝ) :
    charBit p (1-p) u =
      ((Real.sqrt (p*(1-p)) * (2 * Real.cos ((Real.log (p/(1-p))/2)*u)) : ℝ) : ℂ) := by
  unfold charBit atom
  rw [show (1:ℝ)-(1-p) = p by ring, mul_comm (1-p) p, log_flip p (1-p)]
  rw [← mul_add, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_cos,
    Complex.ofReal_ofNat, Complex.two_cos]
  simp only [phase, neg_div, neg_mul, Complex.ofReal_neg]

theorem charBit_symm {d : ℝ} (_hd : 0 < d) (_hd1 : d < 1) (u : ℝ) :
    ∃ x : ℝ, charBit ((1+d)/2) ((1-d)/2) u = (x:ℂ) := by
  rw [show (1-d)/2 = 1-(1+d)/2 by ring]
  exact ⟨_,charBit_complement _ _⟩

private theorem overlap_min_left {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a ≤ b) :
    Real.sqrt (a*b)*Real.exp (-|Real.log (a/b)/2|) = a := by
  have hlog := Real.log_nonpos (div_pos ha hb).le ((div_le_one hb).mpr h)
  have hhalf : Real.log (a/b) / 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg hlog (by norm_num)
  rw [abs_of_nonpos hhalf, neg_neg, Real.exp_half, Real.exp_log (div_pos ha hb),
      ← Real.sqrt_mul (mul_nonneg ha.le hb.le), show a*b*(a/b)=a*a by field_simp; ring,
      Real.sqrt_mul_self ha.le]

theorem overlap_min {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a*b)*Real.exp (-|Real.log (a/b)/2|) = min a b := by
  rcases ha.eq_or_lt with h|ha
  · rw [← h, min_eq_left hb]
    simp
  rcases hb.eq_or_lt with h|hb
  · rw [← h, min_eq_right ha.le]
    simp
  rcases le_total a b with h|h
  · rw [min_eq_left h]
    exact overlap_min_left ha hb h
  · rw [min_eq_right h, mul_comm a b, log_flip b a, neg_div, abs_neg]
    exact overlap_min_left hb ha h

private theorem atom_pair {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (u : ℝ) : atom (a*c) (b*d) u = atom a b u * atom c d u := by
  by_cases h₁ : a=0
  · simp [h₁, atom]
  by_cases h₂ : b=0
  · simp [h₂, atom]
  by_cases h₃ : c=0
  · simp [h₃, atom]
  by_cases h₄ : d=0
  · simp [h₄, atom]
  unfold atom phase
  rw [show a*c*(b*d) = a*b*(c*d) by ring, Real.sqrt_mul (mul_nonneg ha hb),
    ← div_mul_div_comm, Real.log_mul (div_ne_zero h₁ h₂) (div_ne_zero h₃ h₄),
    add_div, add_mul, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.ofReal_mul]
  ring

private theorem prod_atom {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (u : ℝ) :
    (∏ i ∈ s, atom (a i) (b i) u) = atom (∏ i ∈ s, a i) (∏ i ∈ s, b i) u := by
  induction s using Finset.induction_on with
  | empty => simp [atom,phase]
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi, ih, atom_pair (ha i) (hb i)]

private theorem bitMass_nn {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (x : Bool) : 0 ≤ bitMass p x := by
  cases x
  · exact sub_nonneg.mpr hp.2
  · exact hp.1

variable {ι : Type*} [Fintype ι]

private def pathMass (p : ι → ℝ) (x : ι → Bool) := ∏ i, bitMass (p i) (x i)

private theorem pathMass_nn {p : ι → ℝ} (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1) (x : ι → Bool) :
    0 ≤ pathMass p x :=
  Finset.prod_nonneg (fun i _ => bitMass_nn (hp i) _)

private theorem expand_charBit (p q : ι → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1)
    (hq : ∀ i, q i ∈ Set.Icc (0:ℝ) 1) (u : ℝ) :
    (∏ i, charBit (p i) (q i) u) =
      ∑ x : ι → Bool, atom (pathMass p x) (pathMass q x) u := by
  let w : ι → Bool → ℂ := fun i b => atom (bitMass (p i) b) (bitMass (q i) b) u
  have h : ∀ i, charBit (p i) (q i) u = ∑ b, w i b := by
    intro i
    rw [Fintype.sum_bool]
    rfl
  simp_rw [h]
  rw [Fintype.prod_sum w]
  apply Finset.sum_congr rfl
  intro x _
  exact prod_atom Finset.univ (fun i => bitMass (p i) (x i)) (fun i => bitMass (q i) (x i))
    (fun i => bitMass_nn (hp i) _) (fun i => bitMass_nn (hq i) _) u

theorem prod_overlap_of_phase
    (hchar : ∀ b : ℝ, (∫ u, phase b u ∂cauchy) = (Real.exp (-|b|) : ℂ))
    (p q : ι → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1)
    (hq : ∀ i, q i ∈ Set.Icc (0:ℝ) 1) :
    (∫ u, ∏ i, charBit (p i) (q i) u ∂cauchy) = ((1-binTV p q : ℝ):ℂ) := by
  have hi (b : ℝ) : Integrable (phase b) cauchy := by
    by_contra h
    have hzero := integral_undef h
    rw [hchar] at hzero
    exact Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne' hzero
  simp_rw [expand_charBit p q hp hq]
  rw [integral_finset_sum Finset.univ
      (f := fun x : ι → Bool => atom (pathMass p x) (pathMass q x))
      (fun x _ => (hi _).const_mul _)]
  unfold binTV
  rw [sub_sub_cancel, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro x _
  change (∫ u, atom (pathMass p x) (pathMass q x) u ∂cauchy) = _
  unfold atom
  rw [integral_const_mul, hchar, ← Complex.ofReal_mul,
    overlap_min (pathMass_nn hp x) (pathMass_nn hq x)]
  rfl

end SharpTV
