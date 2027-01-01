import SharpTV.KernelDefs
import Mathlib.Data.Complex.Trigonometric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Algebra of a biased Bernoulli pair

The squared transform modulus and its monotone representative are affine
functions of the real parts of two different unit-circle valued maps.
The coordinate with a vanishing mass is included without a logarithm law
at zero.
-/
noncomputable section
open scoped ComplexConjugate
namespace SharpTV
namespace BitProof

private theorem phase_sub (α β u : ℝ) :
    phase α u * conj (phase β u) = phase (α-β) u := by
  unfold phase
  rw [← Complex.exp_conj, ← Complex.exp_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

private theorem norm2 (x y α β u : ℝ) :
    ‖(x:ℂ)*phase α u + (y:ℂ)*phase β u‖^2 =
    x^2+y^2+2*x*y*(phase (α-β) u).re := by
  have hp (a : ℝ) : Complex.normSq (phase a u) = 1 := by
    rw [Complex.normSq_eq_norm_sq, phase, Complex.norm_exp_ofReal_mul_I, one_pow]
  rw [Complex.sq_norm, Complex.normSq_add, Complex.normSq_mul, Complex.normSq_mul,
      Complex.normSq_ofReal, Complex.normSq_ofReal, hp, hp, map_mul, Complex.conj_ofReal,
      mul_mul_mul_comm (x:ℂ) (phase α u) (y:ℂ), phase_sub,
      ← Complex.ofReal_mul, Complex.re_ofReal_mul]
  ring

private theorem wave_real (a u : ℝ) : (wave a u).re = 2/(1+(a*u)^2)-1 := by
  simp [wave, Complex.div_re, Complex.normSq_apply, sq]

private theorem coupled_eq {A B d w : ℝ} (hw : 0 < w)
    (h₁ : A+B=1-d^2/w) (h₂ : A-B=1-w) (u : ℝ) :
    coupled d w u = A+B*(wave (d/w) u).re := by
  have hpos : 0 < 1 + (d/w*u)^2 := by positivity
  have hden : 0 < w^2+d^2*u^2 := by positivity
  rw [wave_real]
  calc
    coupled d w u = ((A+B)+(A-B)*(d/w*u)^2)/(1+(d/w*u)^2) := by
      rw [h₁,h₂,coupled]
      field_simp
      ring
    _ = _ := by field_simp; ring

private theorem exp_link {x y : ℝ} (hy : 0 < y) (hlt : y < x) :
    (1 - (x-y)/(x+y))/(1 + (x-y)/(x+y)) = Real.exp (-Real.log (x/y)) := by
  have hx : 0 < x := hy.trans hlt
  have hsum : 0 < x+y := by positivity
  have hden : 0 < 1+(x-y)/(x+y) :=
    add_pos zero_lt_one (div_pos (sub_pos.mpr hlt) hsum)
  rw [Real.exp_neg, Real.exp_log (div_pos hx hy), inv_div]
  field_simp
  ring

private theorem log_link {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hp' : 0 < 1-p) (hq' : 0 < 1-q) :
    Real.log (p/q)/2 - Real.log ((1-p)/(1-q))/2 =
    Real.log (Real.sqrt (p*(1-q))/Real.sqrt (q*(1-p))) := by
  rw [Real.log_div hp.ne' hq.ne', Real.log_div hp'.ne' hq'.ne',
    Real.log_div (Real.sqrt_pos.mpr (mul_pos hp hq')).ne'
      (Real.sqrt_pos.mpr (mul_pos hq hp')).ne',
    Real.log_sqrt (mul_pos hp hq').le, Real.log_sqrt (mul_pos hq hp').le,
    Real.log_mul hp.ne' hq'.ne', Real.log_mul hq.ne' hp'.ne']
  ring

end BitProof

open BitProof in
theorem bitAlgebra {p q : ℝ} (hq : 0 ≤ q) (hp : p ≤ 1) (h : q < p) (_hd : p - q < 1) :
    ∃ A B a b w : ℝ, |B| ≤ A ∧ 0 < a ∧ 0 ≤ b ∧ p-q ≤ w ∧ w ≤ 1 ∧
      (1-a)/(1+a) = Real.exp (-b) ∧
      (∀ u : ℝ, ‖charBit p q u‖^2 = A + B*(phase b u).re) ∧
      (p+q=1 → w=1) ∧
      ∀ u : ℝ, coupled (p-q) w u = A + B*(wave a u).re := by
  have hp0 : 0 < p := hq.trans_lt h
  have hp' : 0 ≤ 1-p := sub_nonneg.mpr hp
  have hq' : 0 < 1-q := sub_pos.mpr (h.trans_le hp)
  let x := Real.sqrt (p*q)
  let y := Real.sqrt ((1-p)*(1-q))
  let L := Real.sqrt (p*(1-q))
  let R := Real.sqrt (q*(1-p))
  let w := (L+R)^2
  let A := x^2+y^2
  let B := 2*x*y
  have hL : 0 < L := Real.sqrt_pos.mpr (mul_pos hp0 hq')
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hw_symm : p+q=1 → w=1 := by
    intro hsum
    dsimp [w, L, R]
    rw [show 1-q=p by linarith, show 1-p=q by linarith,
      Real.sqrt_mul_self hp0.le, Real.sqrt_mul_self hq, hsum, one_pow]
  have hL2 : L^2=p*(1-q) := Real.sq_sqrt (mul_pos hp0 hq').le
  have hR2 : R^2=q*(1-p) := Real.sq_sqrt (mul_nonneg hq hp')
  have hx2 : x^2=p*q := Real.sq_sqrt (mul_nonneg hp0.le hq)
  have hy2 : y^2=(1-p)*(1-q) := Real.sq_sqrt (mul_nonneg hp' hq'.le)
  have hxy : x*y=L*R := by
    dsimp [x,y,L,R]
    rw [← Real.sqrt_mul (mul_nonneg hp0.le hq), ← Real.sqrt_mul (mul_pos hp0 hq').le]
    congr 1
    ring
  have hB : B=2*(L*R) := by rw [← hxy]; dsimp [B]; ring
  have hAB : |B| ≤ A := by
    dsimp [A,B]
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (x+y)],by nlinarith [sq_nonneg (x-y)]⟩
  have hd : (L-R)*(L+R)=p-q := by nlinarith [hL2,hR2]
  have hsm : 0 < L+R := add_pos_of_pos_of_nonneg hL hR
  have hw : 0 < w := sq_pos_of_pos hsm
  have hlt : R < L := by
    by_contra! hle
    have hz := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) hsm.le
    linarith
  have hdw : p-q ≤ w := by
    rw [← hd, show w=(L+R)*(L+R) by exact sq _]
    exact mul_le_mul_of_nonneg_right (by linarith) hsm.le
  have hminus : A-B=1-w := by
    rw [hB]
    dsimp [A,w]
    nlinarith
  have hw1 : w ≤ 1 := by linarith [le_trans (le_abs_self B) hAB]
  have hplus : A+B=1-(p-q)^2/w := by
    have hdiv : (p-q)^2/w=(L-R)^2 := by
      rw [← hd, mul_pow, div_eq_iff hw.ne']
    rw [hdiv, hB]
    dsimp [A]
    nlinarith
  have htw := coupled_eq hw hplus hminus
  have hchar (u : ℝ) : ‖charBit p q u‖^2 =
      A + B*(phase (Real.log (p/q)/2 - Real.log ((1-p)/(1-q))/2) u).re :=
    norm2 x y _ _ _
  rcases hR.eq_or_lt with hz | hRpos
  · have hzero : B = 0 := by rw [hB, ← hz]; ring
    refine ⟨A,B,1/2,Real.log 3,w,hAB,by norm_num,Real.log_nonneg (by norm_num),hdw,hw1,
      ?_,?_,hw_symm,?_⟩
    · rw [Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ) < 3)]
      norm_num
    · intro u
      rw [hchar u,hzero,zero_mul,zero_mul]
    · intro u
      rw [htw u,hzero,zero_mul,zero_mul]
  · have hpos : 0 < q*(1-p) := by rw [← hR2]; exact sq_pos_of_pos hRpos
    have hq0 : 0 < q := pos_of_mul_pos_left hpos hp'
    have hp1 : 0 < 1-p := pos_of_mul_pos_right hpos hq
    refine ⟨A,B,(p-q)/w,Real.log (L/R),w,hAB,div_pos (sub_pos.mpr h) hw,
      Real.log_nonneg ((one_le_div hRpos).mpr hlt.le),hdw,hw1,?_,?_,hw_symm,htw⟩
    · have he : (p-q)/w=(L-R)/(L+R) := by
        rw [← hd, show w=(L+R)*(L+R) by exact sq _]
        field_simp
        exact mul_assoc _ _ _
      rw [he]
      exact exp_link hRpos hlt
    · intro u
      rw [hchar u, log_link hp0 hq0 hp1 hq']

end SharpTV
