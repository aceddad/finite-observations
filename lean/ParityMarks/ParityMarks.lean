import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
The finite cancellation in proper-subsets.md. Inputs are weights remaining
after all other observations. References to continuous experiments, limits
and couplings are outside the scope of this module.
-/

noncomputable section
namespace ParityMarks
open Finset
variable {ι : Type*} [DecidableEq ι]

def gap (I : Finset ι) (F : Finset ι → ℝ) : ℝ :=
  (∑ S ∈ I.powerset with S.card % 2 = 1, F S) -
  ∑ S ∈ I.powerset with S.card % 2 = 0, F S

private def alt (F : Finset ι → ℝ) (S : Finset ι) : ℝ :=
  (if S.card % 2 = 1 then F S else 0) - (if S.card % 2 = 0 then F S else 0)

/-- Toggle one fixed label. If all pairs except the empty pair cancel, the
only remaining terms are its singleton and the empty set itself. -/
theorem toggle {I : Finset ι} {a : ι} (ha : a ∈ I) (F : Finset ι → ℝ)
    (h : ∀ S ⊆ I.erase a, S.Nonempty → F (insert a S) = F S) :
    gap I F = F {a} - F ∅ := by
  have he : gap I F = ∑ S ∈ I.powerset, alt F S := by
    simp only [gap,alt,sum_filter,sum_sub_distrib]
  rw [he,← insert_erase ha, sum_powerset_insert (not_mem_erase a I), ← sum_add_distrib]
  rw [Finset.sum_eq_single_of_mem ∅ (by simp)]
  · simp [alt]
    ring
  · intro S hs hne
    have hsub := mem_powerset.mp hs
    have hnot : a ∉ S := fun hm => (mem_erase.mp (hsub hm)).1 rfl
    have hh := h S hsub (nonempty_iff_ne_empty.mpr hne)
    simp only [alt,card_insert_of_not_mem hnot,hh]
    split_ifs <;> first | omega | ring

/-- A function of the marks on a proper subset has the very same sum
over the odd and even families. -/
theorem proper {I J : Finset ι} (h : J ⊂ I) (F : Finset ι → ℝ) :
    gap I (fun S => F (S ∩ J)) = 0 := by
  obtain ⟨a,ha,hj⟩ := Finset.exists_of_ssubset h
  have drop (S : Finset ι) : insert a S ∩ J = S ∩ J := by
    ext i
    by_cases hi : i = a
    · subst i; simp [hj]
    · simp [hi]
  rw [toggle ha _ (by intro S _ _; exact congrArg F (drop S))]
  change F (insert a ∅ ∩ J) - F (∅ ∩ J) = 0
  rw [drop,sub_self]

def score (w : ι → ℝ) (b u : ℝ) (S : Finset ι) (i : ι) : ℝ :=
  if i ∈ S then (b+u)*w i else b*w i

def best (I : Finset ι) (hI : I.Nonempty) (w : ι → ℝ) (b u : ℝ) (S : Finset ι) : ℝ :=
  I.sup' hI (score w b u S)

private theorem upper {I : Finset ι} (hI : I.Nonempty) (w : ι → ℝ) (b u : ℝ)
    (S : Finset ι) {j : ι} (hj : j ∈ I) : score w b u S j ≤ best I hI w b u S :=
  le_sup' (score w b u S) hj

private theorem larger {I : Finset ι} (hI : I.Nonempty) {w : ι → ℝ} {b u : ℝ}
    (hw : ∀ i ∈ I, 0 ≤ w i) (hu : 0 ≤ u) {S T : Finset ι} (hsub : S ⊆ T) :
    best I hI w b u S ≤ best I hI w b u T := by
  refine (sup'_le_iff hI _).mpr fun j hj => le_trans ?_ (upper hI w b u T hj)
  have hh : b*w j ≤ (b+u)*w j := by nlinarith [hw j hj]
  unfold score
  split_ifs with h1 h2 h3
  · exact le_rfl
  · exact False.elim (h2 (hsub h1))
  · exact hh
  · exact le_rfl

/-- The pointwise likelihood comparison for an arbitrary nonnegative
weight vector, a common base b, and an additional mark height u. -/
theorem alternating_max {I : Finset ι} (hI : I.Nonempty) {w : ι → ℝ} {b u : ℝ}
    (hw : ∀ i ∈ I, 0 ≤ w i) (hb : 0 ≤ b) (hu : 0 ≤ u) :
    gap I (best I hI w b u) =
      max ((b+u) * I.inf' hI w - b * I.sup' hI w) 0 := by
  obtain ⟨a,ha,ha'⟩ := I.exists_mem_eq_inf' hI w
  have sync (S : Finset ι) (hs : S ⊆ I.erase a) (hne : S.Nonempty) :
      best I hI w b u (insert a S) = best I hI w b u S := by
    apply le_antisymm _ (larger hI hw hu (subset_insert _ _))
    refine (sup'_le_iff hI _).mpr fun i hi => ?_
    by_cases e : i=a
    · subst i
      obtain ⟨j,hj⟩ := hne
      have hj' := (mem_erase.mp (hs hj)).2
      have he : w a ≤ w j := ha' ▸ (inf'_le w hj' : I.inf' hI w ≤ w j)
      have h := upper hI w b u S hj'
      simp only [score,mem_insert_self,if_true,hj] at h ⊢
      exact (mul_le_mul_of_nonneg_left he (add_nonneg hb hu)).trans h
    · simpa [score,e] using upper hI w b u S hi
  have h0 : best I hI w b u ∅ = b*I.sup' hI w := by
    apply le_antisymm
    · refine (sup'_le_iff hI _).mpr fun i hi => ?_
      simpa [score] using mul_le_mul_of_nonneg_left (le_sup' w hi) hb
    · obtain ⟨i,hi,he⟩ := I.exists_mem_eq_sup' hI w
      rw [he]
      simpa [score] using upper hI w b u ∅ hi
  have h1 : best I hI w b u {a} = max ((b+u)*w a) (b*I.sup' hI w) := by
    apply le_antisymm
    · refine (sup'_le_iff hI _).mpr fun i hi => ?_
      by_cases e : i=a
      · subst i; simp [score]
      · apply le_max_of_le_right
        simpa [score,e] using mul_le_mul_of_nonneg_left (le_sup' w hi) hb
    · apply max_le
      · simpa [score] using upper hI w b u {a} ha
      · rw [← h0]
        exact larger hI hw hu (empty_subset _)
  rw [toggle ha _ sync,h1,h0,ha']
  simpa using (max_sub_sub_right ((b+u)*w a) (b*I.sup' hI w) (b*I.sup' hI w)).symm

/-- Strictly positive contribution at a tie, as well as throughout
the open region defined by the inequality. -/
theorem positive_gap_iff {I : Finset ι} (hI : I.Nonempty) {w : ι → ℝ} {b u : ℝ}
    (hw : ∀ i ∈ I, 0 ≤ w i) (hb : 0 ≤ b) (hu : 0 ≤ u) :
    0 < gap I (best I hI w b u) ↔ b * I.sup' hI w < (b+u)*I.inf' hI w := by
  rw [alternating_max hI hw hb hu]
  simp

end ParityMarks
