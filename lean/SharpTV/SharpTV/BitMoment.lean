import SharpTV.Wave
import SharpTV.BitAlgebra
import SharpTV.UnitMoments
import SharpTV.Crossing
import SharpTV.Beta

/-! Comparing the moduli after separating the coordinates. -/
noncomputable section
open MeasureTheory Set
namespace SharpTV

lemma phase_pow_integral (b : ℝ) (hb : 0 ≤ b) (k : ℕ) :
    (∫ u, (phase b u)^k ∂cauchy) = (↑(Real.exp (-b)^k) : ℂ) := by
  have he : (fun u => (phase b u)^k) = phase (k*b) := by
    funext u
    unfold phase
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [he, cauchy_phase, abs_of_nonneg (by positivity), ← Real.exp_nat_mul, mul_neg]

lemma norm_charBit_le {p q : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1) (u : ℝ) :
    ‖charBit p q u‖ ≤ 1 := by
  have aux (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : ‖atom x y u‖ ≤ (x+y)/2 := by
    rw [atom, norm_mul, norm_phase, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _)]
    nlinarith [Real.sq_sqrt (mul_nonneg hx hy), sq_nonneg (x-y), Real.sqrt_nonneg (x*y)]
  unfold charBit
  refine (norm_add_le _ _).trans ?_
  linarith [aux p q hp.1 hq.1, aux (1-p) (1-q) (sub_nonneg.mpr hp.2) (sub_nonneg.mpr hq.2)]

lemma continuous_charBit (p q : ℝ) : Continuous (charBit p q) := by
  unfold charBit atom
  exact (continuous_const.mul (continuous_phase _)).add (continuous_const.mul (continuous_phase _))

lemma bit_power_integrable {p q s : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1)
    (hs : 0 ≤ s) : Integrable (fun u => ‖charBit p q u‖^s) cauchy := by
  have hc := (continuous_charBit p q).norm.rpow_const (p := s) (fun _ => Or.inr hs)
  refine (integrable_const (1 : ℝ)).mono' hc.aestronglyMeasurable (ae_of_all _ fun u => ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  exact Real.rpow_le_one (norm_nonneg _) (norm_charBit_le hp hq u) hs

private lemma bit_coupling {p q m : ℝ} (hq : 0 ≤ q) (hp : p ≤ 1)
    (h : q < p) (hd : p-q < 1) (hm : 1 ≤ m) :
    ∃ w : ℝ, p-q ≤ w ∧ w ≤ 1 ∧ (p+q = 1 → w=1) ∧
      (∫ u, ‖charBit p q u‖^((2:ℝ)*m) ∂cauchy) =
      ∫ u, (coupled (p-q) w u)^m ∂cauchy := by
  obtain ⟨A,B,a,b,w,_,ha,hb,hle,h1,hmatch,hz,hs,hw⟩ := bitAlgebra hq hp h hd
  refine ⟨w,hle,h1,hs,?_⟩
  have mom : ∀ k : ℕ, (∫ u, (phase b u)^k ∂cauchy) = ∫ u, (wave a u)^k ∂cauchy := by
    intro k
    rw [phase_pow_integral b hb, wave_integral ha, hmatch]
  have hf : Continuous (fun t : ℝ => (A+B*t)^m) :=
    (continuous_const.add (continuous_const.mul continuous_id)).rpow_const
      (fun _ => Or.inr (show 0 ≤ m by linarith))
  have eq := UnitMoments.continuous_eq (continuous_phase b) (continuous_wave a)
    (norm_phase b) (norm_wave a) mom hf
  simp_rw [Real.rpow_mul (norm_nonneg _) (2:ℝ) m, Real.rpow_two, hz, hw]
  exact eq

private lemma symmetric_value {m d : ℝ} (hm : 1 ≤ m) (hd : 0 < d) (hd1 : d < 1) :
    (∫ u, (coupled d 1 u)^m ∂cauchy) = 1 - betaCDF m d := by
  rw [cauchy_integral]
  simp_rw [smul_eq_mul, coupled_one]
  exact betaMoment hm hd hd1

theorem bit_moment_le {p q m : ℝ} (hq : 0 ≤ q) (hp : p ≤ 1)
    (h : q < p) (hd : p-q < 1) (hm : 1 ≤ m) :
    (∫ u, ‖charBit p q u‖^((2:ℝ)*m) ∂cauchy) ≤ 1 - betaCDF m (p-q) := by
  obtain ⟨w,hw,h1,_,he⟩ := bit_coupling hq hp h hd hm
  have hpq := sub_pos.mpr h
  rw [he, ← symmetric_value hm hpq hd]
  apply coupled_convex_order hpq hw h1 hm
  rw [cauchy_integral,cauchy_integral]
  simp_rw [smul_eq_mul]
  rw [coupled_mean hpq zero_lt_one, coupled_mean hpq (hpq.trans_le hw)]

theorem bit_moment_symm {m d : ℝ} (hm : 1 ≤ m) (hd : 0 < d) (hd1 : d < 1) :
    (∫ u, ‖charBit ((1+d)/2) ((1-d)/2) u‖^((2:ℝ)*m) ∂cauchy) = 1 - betaCDF m d := by
  obtain ⟨w,_,_,hs,e⟩ := bit_coupling (q := (1-d)/2) (p := (1+d)/2)
    (by linarith) (by linarith) (by linarith) (by linarith) hm
  rw [hs (by ring), show (1+d)/2 - (1-d)/2 = d by ring] at e
  exact e.trans (symmetric_value hm hd hd1)

end SharpTV
