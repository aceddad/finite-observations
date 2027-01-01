import SharpTV.ScalarStep
import SharpTV.ScalarLimit
import SharpTV.ScalarNormal

/-!
From any real parameter m ≥ 1, the progression m, m+1, ... decreases
strictly in value and has limit gaussC.
-/
noncomputable section
open Filter
open scoped Topology
namespace SharpTV

lemma gaussC_le_central {m : ℝ} (hm : 1 ≤ m) : gaussC ≤ central m := by
  have ht : Tendsto (fun n : ℕ => m + n) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  apply le_of_tendsto' (tendsto_central.comp ht)
  intro n
  change central (m + (n:ℝ)) ≤ central m
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc]
    exact (Scalar.central_step (by linarith [Nat.cast_nonneg (α := ℝ) n] :
      1 ≤ m+(n:ℝ))).le.trans ih

theorem gaussC_lt_central {m : ℝ} (hm : 1 ≤ m) : gaussC < central m :=
  lt_of_le_of_lt (gaussC_le_central (by linarith : 1 ≤ m+1)) (Scalar.central_step hm)

theorem gaussC_lt_inv_sqrt_two : gaussC < 1 / Real.sqrt 2 := by
  rw [← central_one]
  exact gaussC_lt_central le_rfl

#print axioms betaCDF_lower
#print axioms gaussC_lt_central
#print axioms tendsto_central

end SharpTV
