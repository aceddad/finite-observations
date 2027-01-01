import SharpTV.Measure
import SharpTV.Overlap
import SharpTV.ScalarLimit

/-!
# Exact even-dimensional Bernoulli witnesses

For complementary probabilities the one-bit characteristic function is real.
An even number of equal factors therefore gives a nonnegative function.
We use one real moment identity to compute the resulting total variation.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Topology
namespace SharpTV

/-- The factorwise norm estimate is exact on this even product. -/
private theorem exact_prod {d : ℝ} (hd : 0 < d) (hd1 : d < 1)
    (k : ℕ) (u : ℝ) :
    (∏ _ : Fin (2*k), charBit ((1+d)/2) ((1-d)/2) u) =
    (↑(‖charBit ((1+d)/2) ((1-d)/2) u‖ ^ ((2:ℝ)*k)) : ℂ) := by
  obtain ⟨x,hx⟩ := charBit_symm hd hd1 u
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hx,
    Complex.norm_real, Real.norm_eq_abs, show 2*(k:ℝ) = ((2*k:ℕ):ℝ) by norm_cast,
    Real.rpow_natCast]
  simp only [pow_mul, sq_abs, Complex.ofReal_pow]

/-- Realizing a prescribed moment by actual probability measures.
No limiting measure is needed. -/
theorem even_product_of_moment {k : ℕ} {d : ℝ} (hd : 0 < d) (hd1 : d < 1)
    (hm : (∫ u, ‖charBit ((1+d)/2) ((1-d)/2) u‖ ^ ((2:ℝ)*k) ∂cauchy) =
          1 - betaCDF (k:ℝ) d) :
    ∃ (P Q : Fin (2*k) → Measure Bool),
      (∀ i, IsProbabilityMeasure (P i)) ∧ (∀ i, IsProbabilityMeasure (Q i)) ∧
      (∀ i, tv (P i) (Q i) = d) ∧
      tv (Measure.pi P) (Measure.pi Q) = betaCDF (k:ℝ) d := by
  let p : Fin (2*k) → ℝ := fun _ => (1+d)/2
  let q : Fin (2*k) → ℝ := fun _ => (1-d)/2
  have hp : ∀ i, p i ∈ Icc (0:ℝ) 1 := fun _ => by unfold p; constructor <;> linarith
  have hq : ∀ i, q i ∈ Icc (0:ℝ) 1 := fun _ => by unfold q; constructor <;> linarith
  have hpq : ∀ i, q i ≤ p i := fun _ => by unfold p q; linarith
  obtain ⟨P,Q,hP,hQ,hcoord,hprod⟩ := binaryRealization p q hp hq hpq
  refine ⟨P,Q,hP,hQ,?_,?_⟩
  · intro i
    rw [hcoord]
    unfold p q
    ring
  · rw [hprod]
    have e := prod_overlap p q hp hq
    change (∫ u, ∏ _ : Fin (2*k), charBit ((1+d)/2) ((1-d)/2) u ∂cauchy) =
      ((1 - binTV p q:ℝ):ℂ) at e
    simp_rw [exact_prod hd hd1 k] at e
    rw [integral_complex_ofReal, hm] at e
    exact sub_right_inj.mp (Complex.ofReal_injective e.symm)

theorem even_scale {k : ℕ} (hk : 1 ≤ k) :
    0 < 1 / Real.sqrt (2 * (k:ℝ)) ∧ 1 / Real.sqrt (2 * (k:ℝ)) < 1 := by
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have h : 1 < Real.sqrt (2 * (k:ℝ)) := by
    apply Real.lt_sqrt_of_sq_lt
    linarith
  exact ⟨one_div_pos.mpr (by linarith), (div_lt_one (by linarith)).mpr h⟩

theorem even_size {k : ℕ} (hk : 1 ≤ k) (d : Fin (2*k) → ℝ)
    (hd : ∀ i, d i = 1 / Real.sqrt (2 * (k:ℝ))) :
    size d = 1 := by
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have h : 0 < 2 * (k:ℝ) := by linarith
  unfold size
  simp_rw [hd]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_mul, Nat.cast_ofNat, div_pow, Real.sq_sqrt h.le, one_pow,
      mul_one_div, div_self h.ne', Real.sqrt_one]

/-- Any real number strictly larger than the limiting ratio is defeated
by a finite even index set. -/
theorem exists_even_index (c : ℝ) (hc : gaussC < c) :
    ∃ k : ℕ, 1 ≤ k ∧ central (k:ℝ) < c := by
  have h : Tendsto (fun k : ℕ => central (k:ℝ)) atTop (𝓝 gaussC) :=
    tendsto_central.comp tendsto_natCast_atTop_atTop
  exact ((eventually_ge_atTop (1:ℕ)).and (h.eventually (gt_mem_nhds hc))).exists

end SharpTV
