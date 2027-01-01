import SharpTV.Defs
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.Complex.Basic

noncomputable section
open MeasureTheory
open scoped ComplexConjugate Classical
namespace SharpTV

def cauchy : Measure ℝ := volume.withDensity (fun u => ENNReal.ofReal (density u))

def phase (b u : ℝ) : ℂ := Complex.exp (↑(b * u) * Complex.I)

def wave (a u : ℝ) : ℂ := 2 / (1 - ↑(a * u) * Complex.I) - 1

def atom (p q u : ℝ) : ℂ := ↑(Real.sqrt (p * q)) * phase (Real.log (p/q) / 2) u

def charBit (p q u : ℝ) : ℂ := atom p q u + atom (1-p) (1-q) u

end SharpTV
