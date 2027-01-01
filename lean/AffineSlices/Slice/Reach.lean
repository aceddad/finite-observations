import Slice.Sweep
import Mathlib.Order.CompleteLatticeIntervals
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Order.IntermediateValue

/-!
A path can be stopped the first time it reaches a specified radius, with
no regularity or closedness assumptions on the set containing the path.
-/

noncomputable section
namespace AffineSlices
open scoped RealInnerProductSpace Classical
open Set unitInterval

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Keep the ambient space fixed even when many hyperplanes have been cut. -/
def sectionAt (V : Set E) (p : E × ℝ) : Set E :=
  {z | z ∈ V ∧ ⟪p.1,z⟫ = p.2}

/-- A pair linked by an arc staying near its first endpoint. Only the
consequence concerning affine cuts will be needed. -/
def NearEnd (V : Set E) (x y : E) (r : ℝ) : Prop :=
  y ∈ V ∧ dist x y = r ∧
  ∀ p : E × ℝ, Cuts p x y → ∃ z ∈ sectionAt V p, dist x z ≤ r

theorem near_end {V : Set E} {x y : E} (h : JoinedIn V x y)
    {r : ℝ} (hr : 0 < r) (hd : r ≤ dist x y) : ∃ y' : E, NearEnd V x y' r := by
  letI : Fact ((0:ℝ) ≤ 1) := ⟨zero_le_one⟩
  obtain ⟨γ,hγ⟩ := h
  let f : I → ℝ := fun t => dist x (γ t)
  have hf : Continuous f := continuous_const.dist γ.continuous
  have h0 : f 0 ≤ r := by simpa [f] using hr.le
  have h1 : r ≤ f 1 := by simpa [f] using hd
  have hne : {t | f t = r}.Nonempty := by
    obtain ⟨t,_,ht⟩ := intermediate_value_Icc (a := (0:I)) (b := 1)
      unitInterval.nonneg' hf.continuousOn (show r ∈ Icc (f 0) (f 1) from ⟨h0,h1⟩)
    exact ⟨t,ht⟩
  obtain ⟨t,hmin⟩ := (isClosed_eq hf continuous_const).isCompact.exists_isLeast hne
  have he : f t = r := hmin.1
  have hbefore (v : I) (hv : v ≤ t) : f v ≤ r := by
    by_contra hn
    have hvr : r < f v := lt_of_not_ge hn
    obtain ⟨u,hu,hur⟩ := intermediate_value_Icc (a := (0:I)) (b := v)
      unitInterval.nonneg' hf.continuousOn (show r ∈ Icc (f 0) (f v) from ⟨h0,hvr.le⟩)
    have htv : t ≤ v := (hmin.2 (show u ∈ {a | f a = r} from hur)).trans hu.2
    exact hvr.ne (he.symm.trans (congrArg f (le_antisymm htv hv)))
  refine ⟨γ t, hγ t, he, ?_⟩
  intro p hp
  let g : I → ℝ := fun v => ⟪p.1,γ v⟫
  have hg : Continuous g := continuous_const.inner γ.continuous
  have inside : p.2 ∈ uIcc (g 0) (g t) := by
    change p.2 ∈ Icc (min ⟪p.1,γ 0⟫ ⟪p.1,γ t⟫) (max ⟪p.1,γ 0⟫ ⟪p.1,γ t⟫)
    rw [γ.source]
    exact ⟨hp.1.le,hp.2.le⟩
  obtain ⟨v,hv,hvp⟩ := intermediate_value_uIcc hg.continuousOn inside
  rw [uIcc_of_le unitInterval.nonneg'] at hv
  exact ⟨γ v,⟨hγ v,hvp⟩,hbefore v hv.2⟩

end AffineSlices
