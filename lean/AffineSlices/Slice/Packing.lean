import Slice.Reach

/-!
A packing bound from iterated dense families of affine sections.
All sections are taken in the original real inner product space.
-/

noncomputable section
namespace AffineSlices
open scoped RealInnerProductSpace Classical
open Set
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- At most K path components, phrased using finite sets of representatives. -/
def Few (K : ℕ) (V : Set E) : Prop :=
  ∀ S : Finset E, (↑S : Set E) ⊆ V →
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ JoinedIn V x y) → S.card ≤ K

/-- At each node there is a dense set of valid next affine cuts.
At depth n, one further generic cut misses the set. -/
def Regular (K : ℕ) : ℕ → Set E → Prop
  | 0, V => Few K V ∧ Dense {p : E × ℝ | sectionAt V p = ∅}
  | n+1, V => Few K V ∧ Dense {p : E × ℝ | Regular K n (sectionAt V p)}

def Sep (S : Finset E) (δ : ℝ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ dist x y

omit [InnerProductSpace ℝ E] in
private theorem separated_hits {S : Finset E} {δ r : ℝ} (hs : Sep S δ)
    (hr : 2*r < δ) (z : E → E) (hz : ∀ x ∈ S, dist x (z x) ≤ r) :
    (S.image z).card = S.card ∧ Sep (S.image z) (δ-2*r) := by
  have h (x) (hx : x ∈ S) (y) (hy : y ∈ S) (hne : x ≠ y) :
      δ-2*r ≤ dist (z x) (z y) := by
    have h1 := dist_triangle x (z x) y
    have h2 := dist_triangle (z x) (z y) y
    rw [dist_comm (z y) y] at h2
    linarith only [h1,h2,hs x hx y hy hne,hz x hx,hz y hy]
  constructor
  · apply Finset.card_image_iff.mpr
    intro x hx y hy e
    by_contra hne
    have hn := h x hx y hy hne
    rw [e,dist_self] at hn
    linarith
  · intro x hx y hy hne
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
    exact h a ha b hb (fun e => hne (congrArg z e))

/-- One step. Pay for at most K singleton representatives and charge the
remaining points to a common hyperplane section. -/
theorem descend [FiniteDimensional ℝ E] {V : Set E} {K : ℕ} (hf : Few K V)
    (hb : ∀ x ∈ V, ‖x‖ ≤ 1) {S : Finset E} (hs : (↑S : Set E) ⊆ V)
    {δ r C : ℝ} (hsep : Sep S δ) (hr : 0 < r) (hrd : 2*r < δ)
    {D : Set (E × ℝ)} (hd : Dense D)
    (hcap : ∀ p ∈ D, ∀ T : Finset E, (↑T : Set E) ⊆ sectionAt V p →
      Sep T (δ-2*r) → (T.card : ℝ) ≤ C) :
    (S.card : ℝ) ≤ K + 256 / r * C := by
  let T := S.filter fun x => ∃ y ∈ S, x ≠ y ∧ JoinedIn V x y
  have sub : T ⊆ S := Finset.filter_subset _ _
  have small : (S \ T).card ≤ K := by
    apply hf
    · exact fun x hx => hs (Finset.mem_sdiff.mp hx).1
    · intro x hx y hy hne hjoin
      obtain ⟨hx',notx⟩ := Finset.mem_sdiff.mp hx
      exact notx (Finset.mem_filter.mpr ⟨hx',y,(Finset.mem_sdiff.mp hy).1,hne,hjoin⟩)
  have exists_end (x) (hx : x ∈ T) : ∃ y : E, NearEnd V x y r := by
    obtain ⟨hx',y,hy,hne,hj⟩ := Finset.mem_filter.mp hx
    exact near_end hj hr (le_trans (by linarith : r ≤ δ) (hsep x hx' y hy hne))
  choose! ends he using exists_end
  have bound := sweep T id ends hr hd
    (fun x hx => hb x (hs (sub hx))) (fun x hx => hb _ (he x hx).1)
    (fun x hx => (he x hx).2.1) (C := C) (by
      intro p hp U hu cut
      have ex (x) (hx : x ∈ U) : ∃ z ∈ sectionAt V p, dist x z ≤ r :=
        (he x (hu hx)).2.2 p (cut x hx)
      choose! z hz hz' using ex
      have sep : Sep U δ :=
        fun x hx y hy => hsep x (sub (hu hx)) y (sub (hu hy))
      obtain ⟨hc,hs'⟩ := separated_hits sep hrd z hz'
      rw [← hc]
      apply hcap p hp _ _ hs'
      intro y hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      exact hz x hx)
  have ht : (T.card : ℝ) ≤ 256 / r * C := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hr]
    exact bound
  rw [← Finset.card_sdiff_add_card_eq_card sub, Nat.cast_add]
  exact add_le_add (by exact_mod_cast small) ht

/-- Finite packing bound for a fixed step radius. -/
theorem packing_step [FiniteDimensional ℝ E] {K n : ℕ} {V : Set E}
    (h : Regular K n V) (hb : ∀ x ∈ V, ‖x‖ ≤ 1)
    {r δ : ℝ} (hr : 0 < r) (hd : 2 * n * r < δ)
    {S : Finset E} (hs : (↑S : Set E) ⊆ V) (hsep : Sep S δ) :
    (S.card : ℝ) ≤ K * (1+256/r)^n := by
  induction n generalizing δ V S with
  | zero =>
    have hδ : 0 < δ := by simpa using hd
    rw [Regular] at h
    have hc := descend h.1 hb hs hsep (by linarith : 0 < δ/4) (by linarith) h.2
      (C := 0) (by
        intro p hp T ht _
        have he : sectionAt V p = ∅ := hp
        have et : T = ∅ := by
          apply Finset.eq_empty_iff_forall_not_mem.mpr
          intro x hx
          have hx' : x ∈ sectionAt V p := ht hx
          rw [he] at hx'
          exact hx'
        simp [et])
    simpa using hc
  | succ n ih =>
    rw [Regular] at h
    push_cast at hd
    have hn : 0 ≤ (n:ℝ) * r := by positivity
    have hc := descend h.1 hb hs hsep hr (by nlinarith) h.2
      (C := K * (1+256/r)^n) (by
        intro p hp T ht hT
        exact ih hp (fun x hx => hb x hx.1) (by nlinarith) ht hT)
    have h1 : (1:ℝ) ≤ (1+256/r)^n :=
      one_le_pow₀ (le_add_of_nonneg_right (by positivity))
    have h2 : (K:ℝ) ≤ K * (1+256/r)^n := le_mul_of_one_le_right (by positivity) h1
    rw [pow_succ]
    linarith only [hc,h2]

/-- No ambient dimension appears in the packing bound. -/
theorem packing [FiniteDimensional ℝ E] {K n : ℕ} {V : Set E}
    (h : Regular K n V) (hb : ∀ x ∈ V, ‖x‖ ≤ 1)
    {δ : ℝ} (hd : 0 < δ) {S : Finset E} (hs : (↑S : Set E) ⊆ V) (hsep : Sep S δ) :
    (S.card : ℝ) ≤ K * (1+512*((n:ℝ)+1)/δ)^n := by
  let r := δ / (2*((n:ℝ)+1))
  have hr : 0 < r := by unfold r; positivity
  have hδ : 2 * n * r < δ := by
    unfold r
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity : 0 < 2*((n:ℝ)+1))]
    linarith
  have he : 256 / r = 512*((n:ℝ)+1)/δ := by
    unfold r
    field_simp
    ring
  rw [← he]
  exact packing_step h hb hr hδ hs hsep

end AffineSlices
