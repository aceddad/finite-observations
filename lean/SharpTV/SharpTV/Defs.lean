import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fintype.Pi

noncomputable section
open MeasureTheory
open scoped BigOperators Classical
namespace SharpTV

def bitMass (p : ℝ) (x : Bool) : ℝ := if x then p else 1 - p

def binTV {ι : Type*} [Fintype ι] (p q : ι → ℝ) : ℝ :=
  1 - ∑ x : ι → Bool, min (∏ i, bitMass (p i) (x i)) (∏ i, bitMass (q i) (x i))

def betaCDF (m d : ℝ) : ℝ :=
  (∫ x : ℝ in (0 : ℝ)..d, (1 - x^2) ^ (m - 1)) /
  (∫ x : ℝ in (0 : ℝ)..1, (1 - x^2) ^ (m - 1))

def central (m : ℝ) : ℝ := betaCDF m (1 / Real.sqrt (2 * m))

def gaussC : ℝ :=
  (∫ x : ℝ in (0 : ℝ)..1, Real.exp (-(x^2) / 2)) /
  (∫ x : ℝ in Set.Ioi (0 : ℝ), Real.exp (-(x^2) / 2))

def density (u : ℝ) : ℝ := 1 / (Real.pi * (1 + u^2))

def coupled (d w u : ℝ) : ℝ := 1 - d^2 * w * (1 + u^2) / (w^2 + d^2 * u^2)

def size {ι : Type*} [Fintype ι] (d : ι → ℝ) : ℝ :=
  Real.sqrt (∑ i, (d i)^2)

end SharpTV
