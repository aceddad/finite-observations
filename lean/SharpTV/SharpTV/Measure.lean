import SharpTV.Defs
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Decomposition.Hahn
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.Linarith

/-!
# Binary reduction for arbitrary finite products of probability measures

All spaces can depend on the index. The Hahn set is a measurable event
attaining the total variation of a pair of probability measures. Its bit
preserves that one-round total variation, while compressing all coordinates
may decrease the product total variation. Conversely, Bernoulli pairs are
realized by probability measures on Bool, also for parameters 0 and 1.
-/
noncomputable section
open MeasureTheory
open scoped BigOperators Classical
namespace SharpTV

section One
variable {α : Type*} [MeasurableSpace α]

/-- Total variation distance. For probability measures this uses the [0,1]
normalization, not the mass of the variation of a signed measure. -/
def tv (P Q : Measure α) : ℝ :=
  sSup {d : ℝ | ∃ E : Set α, MeasurableSet E ∧ d = |P.real E - Q.real E|}

variable (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

private theorem tv_of_max {E : Set α} (hE : MeasurableSet E)
    (top : ∀ F : Set α, MeasurableSet F → P.real F - Q.real F ≤ P.real E - Q.real E) :
    tv P Q = P.real E - Q.real E := by
  have hp : 0 ≤ P.real E - Q.real E := by
    simpa only [measureReal_empty, sub_zero] using top ∅ MeasurableSet.empty
  unfold tv
  apply IsGreatest.csSup_eq
  refine ⟨⟨E, hE, (abs_of_nonneg hp).symm⟩, ?_⟩
  rintro _ ⟨F,hF,rfl⟩
  refine abs_le.mpr ⟨?_, top F hF⟩
  have hc := top Fᶜ hF.compl
  rw [measureReal_compl hF, measureReal_compl hF, measureReal_univ_eq_one,
    measureReal_univ_eq_one] at hc
  linarith

/-- In particular, the supremum is attained with the sign P - Q. -/
theorem exists_tv_event : ∃ E : Set α, MeasurableSet E ∧
    tv P Q = P.real E - Q.real E ∧
    ∀ F : Set α, MeasurableSet F → P.real F - Q.real F ≤ P.real E - Q.real E := by
  obtain ⟨E,hE,pos,neg⟩ := hahn_decomposition P Q
  have top : ∀ F : Set α, MeasurableSet F → P.real F - Q.real F ≤ P.real E - Q.real E := by
    intro F hF
    have he : Q.real (E \ F) ≤ P.real (E \ F) :=
      ENNReal.toReal_mono (measure_ne_top _ _) (pos _ (hE.diff hF) Set.diff_subset)
    have hf : P.real (F \ E) ≤ Q.real (F \ E) :=
      ENNReal.toReal_mono (measure_ne_top _ _) (neg _ (hF.diff hE) (fun _ h => h.2))
    have pF := measureReal_inter_add_diff (μ := P) (s := F) hE
    have qF := measureReal_inter_add_diff (μ := Q) (s := F) hE
    have pE := measureReal_inter_add_diff (μ := P) (s := E) hF
    have qE := measureReal_inter_add_diff (μ := Q) (s := E) hF
    rw [Set.inter_comm E F] at pE qE
    linarith
  exact ⟨E,hE,tv_of_max P Q hE top,top⟩

theorem event_le_tv {F : Set α} (hF : MeasurableSet F) :
    P.real F - Q.real F ≤ tv P Q := by
  obtain ⟨_,_,h,top⟩ := exists_tv_event P Q
  exact (top F hF).trans_eq h.symm

theorem tv_nonneg : 0 ≤ tv P Q := by
  simpa only [measureReal_empty, sub_zero] using event_le_tv P Q MeasurableSet.empty

theorem tv_le_one : tv P Q ≤ 1 := by
  obtain ⟨E,_,h,_⟩ := exists_tv_event P Q
  rw [h]
  exact (sub_le_self _ measureReal_nonneg).trans measureReal_le_one

theorem tv_map_le {β : Type*} [MeasurableSpace β] {f : α → β} (hf : Measurable f) :
    tv (P.map f) (Q.map f) ≤ tv P Q := by
  letI : IsProbabilityMeasure (P.map f) := isProbabilityMeasure_map hf.aemeasurable
  letI : IsProbabilityMeasure (Q.map f) := isProbabilityMeasure_map hf.aemeasurable
  obtain ⟨E,hE,h,_⟩ := exists_tv_event (P.map f) (Q.map f)
  rw [h, measureReal_def, measureReal_def, Measure.map_apply hf hE, Measure.map_apply hf hE]
  exact event_le_tv P Q (hf hE)

section Finite
variable [Fintype α] [MeasurableSingletonClass α]

private theorem event_delta (F : Set α) :
    P.real F - Q.real F =
    ∑ x : α, if x ∈ F then P.real {x} - Q.real {x} else 0 := by
  rw [← Finset.sum_filter, Finset.sum_sub_distrib, sum_measureReal_singleton,
    sum_measureReal_singleton]
  simp

theorem tv_finite :
    tv P Q = 1 - ∑ x : α, min (P.real {x}) (Q.real {x}) := by
  let E := {x : α | Q.real {x} ≤ P.real {x}}
  have hE : MeasurableSet E := (Set.toFinite E).measurableSet
  have hsum : P.real E - Q.real E = ∑ x : α, (P.real {x} - min (P.real {x}) (Q.real {x})) := by
    rw [event_delta]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : Q.real {x} ≤ P.real {x}
    · rw [if_pos (show x ∈ E from hx), min_eq_right hx]
    · rw [if_neg (show x ∉ E from hx), min_eq_left (le_of_not_ge hx), sub_self]
  have top : ∀ F : Set α, MeasurableSet F → P.real F - Q.real F ≤ P.real E - Q.real E := by
    intro F _
    rw [hsum, event_delta P Q F]
    apply Finset.sum_le_sum
    intro x _
    split
    · exact sub_le_sub_left (min_le_right _ _) _
    · exact sub_nonneg.mpr (min_le_left _ _)
  rw [tv_of_max P Q hE top, hsum, Finset.sum_sub_distrib, sum_measureReal_singleton,
    Finset.coe_univ, measureReal_univ_eq_one]

end Finite
end One

section Many
variable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
  (P Q : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)]

private theorem eval_real (i : ι) (E : Set (X i)) :
    (Measure.pi P).real (Function.eval i ⁻¹' E) = (P i).real E := by
  rw [measureReal_def, ← Set.univ_pi_update_univ, Measure.pi_pi,
    Finset.prod_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [Function.update_self]
    rfl
  · intro j _ hji
    rw [Function.update_of_ne hji, measure_univ]

theorem tv_le_pi (i : ι) : tv (P i) (Q i) ≤ tv (Measure.pi P) (Measure.pi Q) := by
  obtain ⟨E,hE,h,_⟩ := exists_tv_event (P i) (Q i)
  rw [h, ← eval_real P i E, ← eval_real Q i E]
  exact event_le_tv _ _ ((measurable_pi_apply i) hE)

private def observe (E : ∀ i, Set (X i)) (x : ∀ i, X i) (i : ι) : Bool :=
  if x i ∈ E i then true else false

omit [Fintype ι] in
private theorem measurable_observe {E : ∀ i, Set (X i)} (hE : ∀ i, MeasurableSet (E i)) :
    Measurable (observe E) := by
  apply measurable_pi_iff.mpr
  intro i
  exact Measurable.ite ((measurable_pi_apply i) (hE i)) measurable_const measurable_const

private theorem observe_mass {E : ∀ i, Set (X i)} (hE : ∀ i, MeasurableSet (E i))
    (x : ι → Bool) :
    ((Measure.pi P).map (observe E)).real {x} = ∏ i, bitMass ((P i).real (E i)) (x i) := by
  have fibers : observe E ⁻¹' {x} = Set.univ.pi (fun i => if x i then E i else (E i)ᶜ) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ_pi, funext_iff]
    refine forall_congr' (fun i => ?_)
    cases h : x i <;> simp [observe]
  rw [measureReal_def, Measure.map_apply (measurable_observe hE) (measurableSet_singleton _),
    fibers, Measure.pi_pi, ENNReal.toReal_prod]
  apply Finset.prod_congr rfl
  intro i _
  change (P i).real (if x i then E i else (E i)ᶜ) = _
  cases h : x i <;> simp [bitMass, measureReal_compl (hE i)]

/-- No assumption about the spaces being mutually identical or countable. -/
theorem binaryReduction :
    ∃ p q : ι → ℝ, (∀ i, p i ∈ Set.Icc (0:ℝ) 1) ∧ (∀ i, q i ∈ Set.Icc (0:ℝ) 1) ∧
      (∀ i, p i - q i = tv (P i) (Q i)) ∧
      binTV p q ≤ tv (Measure.pi P) (Measure.pi Q) := by
  choose E hE hm _ using fun i => exists_tv_event (P i) (Q i)
  refine ⟨fun i => (P i).real (E i), fun i => (Q i).real (E i),
    fun _ => ⟨measureReal_nonneg,measureReal_le_one⟩,
    fun _ => ⟨measureReal_nonneg,measureReal_le_one⟩, fun i => (hm i).symm, ?_⟩
  have hf := measurable_observe hE
  letI : IsProbabilityMeasure ((Measure.pi P).map (observe E)) :=
    isProbabilityMeasure_map hf.aemeasurable
  letI : IsProbabilityMeasure ((Measure.pi Q).map (observe E)) :=
    isProbabilityMeasure_map hf.aemeasurable
  have h := tv_map_le (Measure.pi P) (Measure.pi Q) hf
  rw [tv_finite] at h
  simp only [observe_mass P hE, observe_mass Q hE] at h
  exact h

end Many

section Bernoulli
private def coin (p : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1) : Measure Bool :=
  (PMF.bernoulli (ENNReal.ofReal p) (ENNReal.ofReal_le_one.mpr hp.2)).toMeasure

private instance coin_prob (p : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1) : IsProbabilityMeasure (coin p hp) := by
  unfold coin
  infer_instance

private theorem coin_mass (p : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1) (x : Bool) :
    (coin p hp).real {x} = bitMass p x := by
  have ht : (coin p hp).real {true} = p := by
    simp only [measureReal_def, coin, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.bernoulli_apply, Bool.cond_true, ENNReal.toReal_ofReal hp.1]
  cases x with
  | false =>
    have hc : ({false} : Set Bool) = {true}ᶜ := by ext y; cases y <;> simp
    rw [hc, measureReal_compl (measurableSet_singleton _), measureReal_univ_eq_one, ht]
    rfl
  | true => exact ht

private theorem tv_coin (p q : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1) (hq : q ∈ Set.Icc (0:ℝ) 1)
    (h : q ≤ p) :
    tv (coin p hp) (coin q hq) = p - q := by
  rw [tv_finite, Fintype.sum_bool]
  simp only [coin_mass, bitMass, Bool.false_eq_true, if_false, if_true,
    min_eq_right h, min_eq_left (sub_le_sub_left h 1)]
  linarith

variable {ι : Type*} [Fintype ι]

private theorem pi_coin_mass (p : ι → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1) (x : ι → Bool) :
    (Measure.pi (fun i => coin (p i) (hp i))).real {x} = ∏ i, bitMass (p i) (x i) := by
  rw [← Set.univ_pi_singleton, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  apply Finset.prod_congr rfl
  intro i _
  exact coin_mass _ _ _

/-- Bernoulli probability measures witness the same bound in the uncompressed problem. -/
theorem binaryRealization (p q : ι → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1)
    (hq : ∀ i, q i ∈ Set.Icc (0:ℝ) 1) (h : ∀ i, q i ≤ p i) :
    ∃ P Q : ι → Measure Bool, (∀ i, IsProbabilityMeasure (P i)) ∧
      (∀ i, IsProbabilityMeasure (Q i)) ∧ (∀ i, tv (P i) (Q i) = p i - q i) ∧
      tv (Measure.pi P) (Measure.pi Q) = binTV p q := by
  refine ⟨fun i => coin (p i) (hp i), fun i => coin (q i) (hq i),
    fun _ => inferInstance, fun _ => inferInstance, fun i => tv_coin _ _ _ _ (h i), ?_⟩
  rw [tv_finite]
  simp only [pi_coin_mass, binTV]

end Bernoulli
end SharpTV
