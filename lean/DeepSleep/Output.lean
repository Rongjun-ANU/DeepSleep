module

public import DeepSleep.Base

@[expose] public section

/-! Production integrals for the shared-upgrade experiment. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace DeepSleep.RealModel

/-- Productivity integrated over the last k years of a program beginning at n. -/
def output (A₀ n x r α k : ℝ) : ℝ :=
  ∫ t in (n + x - k)..(n + x), α * A₀ * Real.exp (r*t)

/-- Translate the interval, then separate its common starting scale. -/
theorem output_eq (A₀ n x r α k : ℝ) :
    output A₀ n x r α k = E.work A₀ n x r α k := by
  let z := n + x - k
  have shift := intervalIntegral.integral_comp_add_left
    (a := (0:ℝ)) (b := k) (fun t => α * A₀ * Real.exp (r*t)) z
  rw [add_zero, show z + k = n + x by unfold z; ring] at shift
  unfold output
  rw [← shift, Exponential.work, E_exp, ← integral_exp]
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp [z]
  rw [mul_add, Real.exp_add]
  ring

theorem output_positive {A₀ α k : ℝ} (hA : 0 < A₀) (ha : 0 < α) (hk : 0 < k)
    (n x r : ℝ) : 0 < output A₀ n x r α k := by
  rw [output_eq, Exponential.work]
  exact mul_pos (mul_pos (mul_pos ha hA) (E.pos _)) (E.window_pos r hk)

theorem output_ratio {A₀ x α : ℝ} (hA : 0 < A₀) (hx : 0 < x) (ha : 0 < α)
    (n r β k : ℝ) :
    output A₀ n x r β k / output A₀ n x r α x =
    β / α * (if r = 0 then k / x else
      (1 - Real.exp (-r*k)) / (1 - Real.exp (-r*x))) := by
  rw [output_eq, output_eq, E.ratio hA hx ha, E.share_eq hx, E_exp, E_exp]

theorem output_overtaking {A₀ α k : ℝ} (hA : 0 < A₀) (ha : 0 < α) (hk : 0 < k)
    (n x r β : ℝ) :
    output A₀ n x r α x ≤ output A₀ n x r β k ↔
    E.window (-r) x / E.window (-r) k ≤ β / α := by
  rw [output_eq, output_eq, E.overtaking hA ha hk]

/-- The exact and rounded claims, directly for calendar-time production. -/
theorem deepsleep_theorem {A₀ x α : ℝ} (hA : 0 < A₀) (hx : 1 < x) (ha : 0 < α) (n : ℝ) :
    let share := output A₀ n x 1 α 1 / output A₀ n x 1 α x
    share = 𝒮 x ∧ (6321:ℝ)/10000 < 1 - Real.exp (-1) ∧
      1 - Real.exp (-1) < share ∧ share < 1 := by
  dsimp only
  rw [output_eq, output_eq, (E.deepsleep_guarantee hA hx ha n).1]
  exact ⟨rfl, E.percentage.1, E.S_bounds hx⟩

/-- The lower bound stays optimal when durations are restricted to integers ≥ 2. -/
theorem deepsleep_isGLB {A₀ α : ℝ} (hA : 0 < A₀) (ha : 0 < α) (n : ℝ) :
    IsGLB {z : ℝ | ∃ m : ℕ, 2 ≤ m ∧
      output A₀ n m 1 α 1 / output A₀ n m 1 α m = z} (1 - Real.exp (-1)) := by
  constructor
  · rintro z ⟨m, hm, rfl⟩
    have hx : (1:ℝ) < m := by exact_mod_cast (show 1 < m by omega)
    exact (deepsleep_theorem hA hx ha n).2.2.1.le
  · intro c hc
    by_contra! h
    let ε := c - (1 - E.exp (-1))
    have he : 0 < ε := sub_pos.mpr h
    obtain ⟨m, hm⟩ := exists_nat_gt (max 1 ((1 - E.exp (-1))/ε))
    obtain ⟨hx,hl⟩ := max_lt_iff.mp hm
    have hm' : 1 < m := by exact_mod_cast hx
    have hh : c ≤ E.S m := hc ⟨m, hm', (deepsleep_theorem hA hx ha n).1⟩
    have hi := (E.S_limit he hl).2
    unfold ε at hi
    linarith

theorem output_limit {A₀ α k : ℝ} (hA : 0 < A₀) (ha : 0 < α) (hk : 0 < k)
    (n r β : ℝ) :
    Tendsto (fun x => output A₀ n x r β k / output A₀ n x r α x)
      atTop (𝓝 (β/α * (if 0 < r then 1 - Real.exp (-r*k) else 0))) := by
  have h : Tendsto (fun x => E.window (-r) k / E.window (-r) x) atTop
      (𝓝 (if 0 < r then 1 - E.exp (-r*k) else 0)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    by_cases hr : 0 < r
    · filter_upwards [eventually_gt_atTop ((1 - E.exp (-r*k)) / (ε*r))] with x hx
      obtain ⟨lo, hi⟩ := E.floor_limit hr hk hε hx
      rw [Real.dist_eq, ite_eq_left hr, abs_lt]
      constructor <;> linarith
    · filter_upwards [eventually_gt_atTop (E.window (-r) k / ε)] with x hx
      obtain ⟨lo, hi⟩ := E.zero_limit (le_of_not_gt hr) hk hε hx
      rw [Real.dist_eq, ite_eq_right hr, sub_zero, abs_of_pos lo]
      exact hi
  apply (h.const_mul (β/α)).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  rw [output_eq, output_eq, E.ratio hA hx ha]

theorem discounted_output (A₀ n x r α k δ : ℝ) :
    (∫ t in (n+x-k)..(n+x), α * A₀ * Real.exp (r*t) * Real.exp (-(δ*t))) =
      output A₀ n x (r-δ) α k := by
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [mul_assoc, ← Real.exp_add, sub_mul, sub_eq_add_neg]

end DeepSleep.RealModel
end
