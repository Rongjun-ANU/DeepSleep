module

public import DeepSleep.Base

@[expose] public section

/-! Section 5.2. Controls are fractions of time spent on dedicated training.
A control is extended arbitrarily outside [0,x]. -/

open Set MeasureTheory
noncomputable section
namespace DeepSleep.RealModel

def H (h : ℝ → ℝ) (t : ℝ) := ∫ v in (0:ℝ)..t, h v

def J (x r a b : ℝ) (h : ℝ → ℝ) :=
  ∫ t in (0:ℝ)..x, Real.exp (r*t) * (1 - h t) * (1 + b*t + (a-b)*H h t)

def Admissible (x : ℝ) (h : ℝ → ℝ) : Prop :=
  AEStronglyMeasurable h (volume.restrict (Icc 0 x)) ∧ ∀ t ∈ Icc (0:ℝ) x, h t ∈ Icc (0:ℝ) 1

def block (τ t : ℝ) : ℝ := if t < τ then 1 else 0

end DeepSleep.RealModel
