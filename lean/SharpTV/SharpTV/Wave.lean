import SharpTV.Cauchy
import SharpTV.WaveBasic

noncomputable section
open MeasureTheory
namespace SharpTV

/-- All nonnegative integral powers of the Cayley transform. -/
theorem wave_integral {a : ℝ} (ha : 0 < a) (k : ℕ) :
    (∫ u, (wave a u)^k ∂cauchy) = ↑(((1-a)/(1+a))^k) := by
  have law : ∀ b : ℝ, 0 ≤ b →
      (∫ u, phase b u ∂cauchy) = (Real.exp (-b) : ℂ) := by
    intro b hb
    rw [cauchy_phase, abs_of_nonneg hb]
  have h := WaveProof.mixed_integral law ha k 0 le_rfl
  simpa [phase] using h

end SharpTV
