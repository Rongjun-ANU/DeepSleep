module

public import DeepSleep.Core
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.GCongr

@[expose] public section

/-! The analytic model uses Lebesgue interval integrals over the real numbers. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace DeepSleep.RealModel

/-- All the algebraic exponential assumptions hold over the real numbers. -/
def E : DeepSleep.Exponential ℝ where
  exp := Real.exp
  zero := Real.exp_zero
  pos := Real.exp_pos
  mono := fun h => Real.exp_lt_exp.mpr h
  add := Real.exp_add
  tangent := fun a => by simpa only [add_comm] using Real.add_one_le_exp a

/-- The calligraphic DeepSleep function in the real model. -/
abbrev 𝒮 : ℝ → ℝ := E.S

@[simp] theorem E_exp (t : ℝ) : E.exp t = Real.exp t := rfl

theorem integral_exp (r x : ℝ) :
    (∫ t in (0:ℝ)..x, Real.exp (r*t)) = E.window r x := by
  by_cases hr : r = 0
  · subst r
    simp [Exponential.window]
  · rw [intervalIntegral.integral_comp_mul_left Real.exp hr,
        mul_zero, _root_.integral_exp, Real.exp_zero, smul_eq_mul]
    simp only [Exponential.window, ite_eq_right hr, E_exp, div_eq_mul_inv, mul_comm]

theorem continuous_window (r : ℝ) : Continuous (E.window r) := by
  unfold Exponential.window
  by_cases hr : r = 0
  · simp only [hr, ↓reduceIte]
    exact continuous_id
  · simp only [ite_eq_right hr, E_exp]
    fun_prop

/-- Deadline-normalized output after L units of active work. -/
def B (r : ℝ) (u : ℝ → ℝ) (L : ℝ) : ℝ :=
  ∫ v in (0 : ℝ)..L, Real.exp (-r * v) * u (L - v)

end DeepSleep.RealModel
