import Mathlib.MeasureTheory.Constructions.Pi
import Slice.Motion
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
From the almost-everywhere condition for affine equations to a finite net.
The parameter space for one equation is E × ℝ. The bridge from the invariant
measure on affine Grassmannians to generic equations is given in the note.
-/

noncomputable section
namespace AffineSlices
open Set MeasureTheory Filter
open scoped Classical
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def Covers (S : Finset E) (V : Set E) (δ : ℝ) : Prop :=
  ∀ x ∈ V, ∃ y ∈ S, dist x y < δ

omit [InnerProductSpace ℝ E] in
private theorem net_or_pack (V : Set E) {δ : ℝ} (hd : 0 < δ) (m : ℕ) :
    ∃ S : Finset E, (↑S : Set E) ⊆ V ∧ Sep S δ ∧ (S.card = m ∨ Covers S V δ) := by
  induction m with
  | zero => exact ⟨∅,by simp,by simp [Sep],Or.inl rfl⟩
  | succ m ih =>
    obtain ⟨S,hs,hsep,h⟩ := ih
    by_cases hc : Covers S V δ
    · exact ⟨S,hs,hsep,Or.inr hc⟩
    have hsize := h.resolve_right hc
    unfold Covers at hc
    push_neg at hc
    obtain ⟨x,hx,hh⟩ := hc
    have hn : x ∉ S := by
      intro hm
      have := hh x hm
      rw [dist_self] at this
      exact not_le_of_gt hd this
    refine ⟨insert x S,?_,?_,Or.inl (by rw [Finset.card_insert_of_not_mem hn,hsize])⟩
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl|hy'
      · exact hx
      · exact hs hy'
    · intro y hy z hz hne
      rcases Finset.mem_insert.mp hy with rfl|hy' <;>
        rcases Finset.mem_insert.mp hz with rfl|hz'
      · exact False.elim (hne rfl)
      · exact hh z hz'
      · rw [dist_comm]; exact hh y hy'
      · exact hsep y hy' z hz' hne

/-- Internal centers, open balls, and no compactness assumption on V. -/
theorem net [FiniteDimensional ℝ E] {K n : ℕ} {V : Set E}
    (h : Regular K n V) (hb : ∀ x ∈ V, ‖x‖ ≤ 1) {δ : ℝ} (hd : 0 < δ) :
    ∃ S : Finset E, (↑S : Set E) ⊆ V ∧ Covers S V δ ∧
      (S.card : ℝ) ≤ K * (1+512*((n:ℝ)+1)/δ)^n := by
  obtain ⟨m,hm⟩ := exists_nat_gt ((K:ℝ) * (1+512*((n:ℝ)+1)/δ)^n)
  obtain ⟨S,hs,hsep,hor⟩ := net_or_pack V hd m
  have bound := packing h hb hd hs hsep
  exact ⟨S,hs,hor.resolve_left (fun he => not_le_of_gt hm (he ▸ bound)),bound⟩

section Equations

variable [MeasurableSpace E]

/-- The iterated a.e. quantifier, with a separate offset on each cut. -/
def Rows (μ : Measure (E × ℝ)) (P : Set E → Prop) : ℕ → Set E → Prop
  | 0, V => P V
  | j+1, V => ∀ᵐ p ∂μ, Rows μ P j (sectionAt V p)

/-- The full-measure hypothesis is required for each codimension separately.
No choice of a sample point or path needs to be measurable. -/
theorem regular_of_rows {μ : Measure (E × ℝ)} [μ.IsOpenPosMeasure]
    {K n : ℕ} {V : Set E}
    (hf : ∀ j ≤ n, Rows μ (Few K) j V)
    (he : Rows μ (fun U => U = ∅) (n+1) V) : Regular K n V := by
  induction n generalizing V with
  | zero =>
    rw [Regular]
    refine ⟨hf 0 le_rfl, ?_⟩
    apply Measure.dense_of_ae (μ := μ)
    simpa only [Rows] using he
  | succ n ih =>
    rw [Regular]
    refine ⟨hf 0 (Nat.zero_le _),?_⟩
    apply Measure.dense_of_ae (μ := μ)
    have hp : ∀ᵐ p ∂μ, ∀ j ≤ n, Rows μ (Few K) j (sectionAt V p) := by
      apply ae_all_iff.mpr
      intro j
      apply ae_all_iff.mpr
      intro hj
      exact hf (j+1) (Nat.succ_le_succ hj)
    rw [Rows] at he
    exact (hp.and he).mono fun _ h => ih h.1 h.2

/-- Euclidean covering bound independent of the ambient dimension under
a.e. affine-equation section bounds, for any full-support law on equations. -/
theorem net_of_rows [FiniteDimensional ℝ E] {μ : Measure (E × ℝ)} [μ.IsOpenPosMeasure]
    {K n : ℕ} {V : Set E} (hb : ∀ x ∈ V, ‖x‖ ≤ 1)
    (hf : ∀ j ≤ n, Rows μ (Few K) j V)
    (he : Rows μ (fun U => U = ∅) (n+1) V)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ S : Finset E, (↑S : Set E) ⊆ V ∧ Covers S V δ ∧
      (S.card : ℝ) ≤ K * (1+512*((n:ℝ)+1)/δ)^n :=
  net (regular_of_rows hf he) hb hd

/-- A tuple of equations without any specified order of evaluation. -/
def intersectRows (V : Set E) {j : ℕ} (w : Fin j → E × ℝ) : Set E :=
  {x | x ∈ V ∧ ∀ i, x ∈ sectionAt V (w i)}

private theorem cons_inter (V : Set E) {j : ℕ} (p : E × ℝ) (q : Fin j → E × ℝ) :
    intersectRows V ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (j+1) => E × ℝ) 0).symm
      (p,q)) = intersectRows (sectionAt V p) q := by
  ext x
  change (x ∈ V ∧ ∀ i, x ∈ sectionAt V (@Fin.insertNth _ (fun _ => E × ℝ) 0 p q i)) ↔ _
  simp only [Fin.insertNth_zero', Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ,
    intersectRows, sectionAt, mem_setOf_eq]
  aesop

theorem rows_of_product {μ : Measure (E × ℝ)} [IsProbabilityMeasure μ]
    {P : Set E → Prop} {j : ℕ} {V : Set E}
    (h : ∀ᵐ w ∂(Measure.pi (fun _ : Fin j => μ)), P (intersectRows V w)) : Rows μ P j V := by
  induction j generalizing V with
  | zero =>
    obtain ⟨w,hw⟩ := h.exists
    simpa [Rows,intersectRows] using hw
  | succ j ih =>
    have e := (measurePreserving_piFinSuccAbove (fun _ : Fin (j+1) => μ) 0).symm
    have hg : ∀ᵐ p ∂μ, ∀ᵐ q ∂(Measure.pi (fun _ : Fin j => μ)),
        P (intersectRows (sectionAt V p) q) := by
      have hp := Measure.ae_ae_of_ae_prod (e.quasiMeasurePreserving.ae h)
      exact hp.mono fun p h' => h'.mono fun q h'' => (cons_inter V p q) ▸ h''
    rw [Rows]
    exact hg.mono fun _ h' => ih h'

/-- Main entry: i.i.d. affine equations with full support.
The assumptions speak of simultaneous intersections for each row count.
The centers belong to the set and use open Euclidean balls. -/
theorem covering [FiniteDimensional ℝ E] {μ : Measure (E × ℝ)}
    [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    {K n : ℕ} {V : Set E} (hb : ∀ x ∈ V, ‖x‖ ≤ 1)
    (hf : ∀ j ≤ n, ∀ᵐ w ∂(Measure.pi (fun _ : Fin j => μ)), Few K (intersectRows V w))
    (he : ∀ᵐ w ∂(Measure.pi (fun _ : Fin (n+1) => μ)), intersectRows V w = ∅)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ S : Finset E, (↑S : Set E) ⊆ V ∧ Covers S V δ ∧
      (S.card : ℝ) ≤ K * (1+512*((n:ℝ)+1)/δ)^n :=
  net_of_rows (μ := μ) hb (fun j hj => rows_of_product (hf j hj))
    (rows_of_product (P := fun W => W = ∅) he) hd

end Equations

section RigidMotions
variable {Ω : Type*} [MeasurableSpace Ω]

/-- For any common nonzero law of rigid motions, test each fixed flat
under that same law. The assumptions do not impose independence of the
equations or require that a single motion work for every flat at once. -/
theorem rigid_covering [FiniteDimensional ℝ E] {μ : Measure Ω} [NeZero μ]
    {g : Ω → Motion E} {K n : ℕ} {V : Set E} (hn : n ≤ Module.finrank ℝ E)
    (hb : ∀ x ∈ V, ‖x‖ ≤ 1)
    (hf : ∀ s : Finset (E × ℝ), s.card ≤ n → independent s →
      ∀ᵐ ω ∂μ, Few K (moved V (g ω) s))
    (he : ∀ s : Finset (E × ℝ), s.card = n+1 → independent s →
      ∀ᵐ ω ∂μ, moved V (g ω) s = ∅)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ S : Finset E, (↑S : Set E) ⊆ V ∧ Covers S V δ ∧
      (S.card : ℝ) ≤ K * (1+512*((n:ℝ)+1)/δ)^n :=
  net (regular_of_motion hn hf he) hb hd

end RigidMotions

end AffineSlices
