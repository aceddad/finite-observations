import Slice.Packing
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
An alternative route to dense sections. For each fixed independent system
of affine equations we assume that its rigid image satisfies the required
condition almost surely, all with respect to the SAME nonzero law of motions.
There are no measurability assumptions on the set whose size we bound.
-/

noncomputable section
namespace AffineSlices
open Set MeasureTheory Filter
open scoped RealInnerProductSpace Classical
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A motion x ↦ Ux + a. -/
structure Motion (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  U : E ≃ₗᵢ[ℝ] E
  a : E

def Motion.act (g : Motion E) (x : E) : E := g.U x + g.a

def flat (s : Finset (E × ℝ)) : Set E :=
  {x | ∀ p ∈ s, ⟪p.1,x⟫ = p.2}

/-- Normals indexed by the equations, so two parallel equations are not independent. -/
def independent (s : Finset (E × ℝ)) : Prop :=
  LinearIndepOn ℝ Prod.fst (s : Set (E × ℝ))

def moved (V : Set E) (g : Motion E) (s : Finset (E × ℝ)) : Set E :=
  V ∩ g.act '' flat s

private def push (g : Motion E) (p : E × ℝ) : E × ℝ :=
  (g.U p.1,p.2 + ⟪g.U p.1,g.a⟫)

private theorem pushed_dense (g : Motion E) {D : Set (E × ℝ)} (h : Dense D) :
    Dense (push g '' D) := by
  have hs : Function.Surjective (push g) := by
    rintro ⟨w,t⟩
    exact ⟨(g.U.symm w,t-⟪w,g.a⟫),by simp [push]⟩
  have hc : Continuous (push g) :=
    (g.U.continuous.comp continuous_fst).prodMk
      (continuous_snd.add ((g.U.continuous.comp continuous_fst).inner continuous_const))
  exact hs.denseRange.dense_image hc h

private theorem mem_moved {V : Set E} {g : Motion E} {s : Finset (E × ℝ)} {x : E} :
    x ∈ moved V g s ↔ x ∈ V ∧ ∀ p ∈ s, ⟪g.U p.1,x⟫ = p.2 + ⟪g.U p.1,g.a⟫ := by
  constructor
  · rintro ⟨hx,y,hy,rfl⟩
    refine ⟨hx,?_⟩
    intro p hp
    rw [Motion.act,inner_add_right,g.U.inner_map_map,hy p hp]
  · rintro ⟨hx,h⟩
    refine ⟨hx,g.U.symm (x-g.a),?_,by simp [Motion.act]⟩
    intro p hp
    rw [← g.U.inner_map_eq_flip,inner_sub_right,h p hp,add_sub_cancel_right]

private theorem move_insert (V : Set E) (g : Motion E) (s : Finset (E × ℝ)) (p : E × ℝ) :
    moved V g (insert p s) = sectionAt (moved V g s) (push g p) := by
  ext x
  simp only [mem_moved,Finset.forall_mem_insert,sectionAt,mem_setOf_eq,push]
  tauto

private theorem move_empty (V : Set E) (g : Motion E) :
    moved V g ∅ = V := by
  ext x; simp [mem_moved]

private def Aug (s : Finset (E × ℝ)) : Prop :=
  LinearIndepOn ℝ id (s : Set (E × ℝ))

/-- If augmented rows are independent, either the normals are independent or
the system is inconsistent. This also handles n = ambient dimension. -/
private theorem independent_of_solution {s : Finset (E × ℝ)}
    (hs : Aug s) (h : (flat s).Nonempty) : independent s := by
  obtain ⟨x,hx⟩ := h
  let L : E →ₗ[ℝ] E × ℝ := (LinearMap.id : E →ₗ[ℝ] E).prod (innerₗ E x)
  change LinearIndependent ℝ (fun p : ↥s => p.val.1)
  apply LinearIndependent.of_comp L
  have eq : L ∘ (fun p : ↥s => p.val.1) = fun p : ↥s => p.val := by
    funext p
    apply Prod.ext
    · rfl
    · change ⟪x,p.val.1⟫ = p.val.2
      rw [real_inner_comm]
      exact hx p.val p.property
  rw [eq]
  exact hs

variable [FiniteDimensional ℝ E]

private theorem next_rows {s : Finset (E × ℝ)} (hs : Aug s)
    (hn : s.card ≤ Module.finrank ℝ E) :
    ∃ D : Set (E × ℝ), D.Countable ∧ Dense D ∧ ∀ p ∈ D, p ∉ s ∧ Aug (insert p s) := by
  let W := Submodule.span ℝ (s : Set (E × ℝ))
  have ht : W ≠ ⊤ := by
    intro e
    have h : Module.finrank ℝ W ≤ s.card := finrank_span_finset_le_card s
    rw [e,finrank_top,Module.finrank_prod,Module.finrank_self] at h
    omega
  have hd : Dense (W : Set (E × ℝ))ᶜ := by
    rw [← interior_eq_empty_iff_dense_compl]
    by_contra h
    exact ht (W.eq_top_of_nonempty_interior' (nonempty_iff_ne_empty.mpr h))
  obtain ⟨D,hD,hc,hd'⟩ := hd.exists_countable_dense_subset
  refine ⟨D,hc,hd',?_⟩
  intro p hp
  have out : p ∉ W := hD hp
  have notin : p ∉ (s : Set (E × ℝ)) := fun h => out (Submodule.subset_span h)
  refine ⟨notin,?_⟩
  unfold Aug
  rw [Finset.coe_insert,linearIndepOn_id_insert notin]
  exact ⟨hs,out⟩

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

omit [FiniteDimensional ℝ E] in
/-- Countably many deterministic child tests suffice at a fixed prefix. -/
private theorem inherit_dense (V : Set E) (g : Ω → Motion E) (s : Finset (E × ℝ))
    {D : Set (E × ℝ)} (hc : D.Countable) (hd : Dense D)
    (P : Set E → Prop)
    (h : ∀ p ∈ D, ∀ᵐ ω ∂μ, P (moved V (g ω) (insert p s))) :
    ∀ᵐ ω ∂μ, Dense {q : E × ℝ | P (sectionAt (moved V (g ω) s) q)} := by
  have h' : ∀ᵐ ω ∂μ, ∀ p ∈ D, P (moved V (g ω) (insert p s)) :=
    (ae_ball_iff hc).mpr h
  refine h'.mono fun ω good => (pushed_dense (g ω) hd).mono ?_
  rintro _ ⟨p,hp,rfl⟩
  change P (sectionAt (moved V (g ω) s) (push (g ω) p))
  rw [← move_insert]
  exact good p hp

/-- Pull simultaneous assertions on rigid images of fixed flats back to
iterated dense sets of admissible cuts. No conditioning on random components. -/
theorem regular_of_motion {V : Set E} {K n : ℕ} (hn : n ≤ Module.finrank ℝ E)
    {g : Ω → Motion E} [NeZero μ]
    (hf : ∀ s : Finset (E × ℝ), s.card ≤ n → independent s →
      ∀ᵐ ω ∂μ, Few K (moved V (g ω) s))
    (he : ∀ s : Finset (E × ℝ), s.card = n+1 → independent s →
      ∀ᵐ ω ∂μ, moved V (g ω) s = ∅) :
    Regular K n V := by
  have anyF (s : Finset (E × ℝ)) (hcard : s.card ≤ n) (ha : Aug s) :
      ∀ᵐ ω ∂μ, Few K (moved V (g ω) s) := by
    by_cases h : (flat s).Nonempty
    · exact hf s hcard (independent_of_solution ha h)
    · refine Eventually.of_forall fun ω U hu _ => ?_
      have h' : (↑U : Set E) ⊆ ∅ := by
        simpa [moved,not_nonempty_iff_eq_empty.mp h] using hu
      have heU : U = ∅ := by
        apply Finset.eq_empty_iff_forall_not_mem.mpr
        exact fun _ hx => h' hx
      simp [heU]
  have anyE (s : Finset (E × ℝ)) (hcard : s.card = n+1) (ha : Aug s) :
      ∀ᵐ ω ∂μ, moved V (g ω) s = ∅ := by
    by_cases h : (flat s).Nonempty
    · exact he s hcard (independent_of_solution ha h)
    · exact Eventually.of_forall fun ω => by simp [moved,not_nonempty_iff_eq_empty.mp h]
  have aux (j : ℕ) (s : Finset (E × ℝ)) (hc : s.card+j=n) (ha : Aug s) :
      ∀ᵐ ω ∂μ, Regular K j (moved V (g ω) s) := by
    induction j generalizing s with
    | zero =>
      have hcard : s.card = n := by simpa using hc
      obtain ⟨D,hcD,hd,hD⟩ := next_rows ha (hcard.le.trans hn)
      have more := inherit_dense (μ := μ) V g s hcD hd (fun W => W = ∅)
        (fun p hp => anyE (insert p s)
          (by rw [Finset.card_insert_of_not_mem (hD p hp).1,hcard]) (hD p hp).2)
      exact ((anyF s hcard.le ha).and more).mono fun _ h => by rw [Regular]; exact h
    | succ j ih =>
      have hcard : s.card ≤ n := by omega
      obtain ⟨D,hcD,hd,hD⟩ := next_rows ha (hcard.trans hn)
      have more := inherit_dense (μ := μ) V g s hcD hd (Regular K j)
        (fun p hp => ih (insert p s)
          (by rw [Finset.card_insert_of_not_mem (hD p hp).1]; omega) (hD p hp).2)
      exact ((anyF s hcard ha).and more).mono fun _ h => by rw [Regular]; exact h
  have empty : Aug (∅ : Finset (E × ℝ)) := by
    unfold Aug
    rw [Finset.coe_empty]
    exact linearIndepOn_empty ℝ _
  obtain ⟨ω,hω⟩ := (aux n ∅ (by simp) empty).exists
  rwa [move_empty] at hω

end AffineSlices
