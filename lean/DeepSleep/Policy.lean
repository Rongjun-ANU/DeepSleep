module

public import DeepSleep.Allocation

@[expose] public section

/-!
# The original objective and the two-phase special case

The normalization in §5.2 commutes with integration. When learning at work
vanishes, optimizing among all measurable policies gives exactly the value
and the date from §5.1.
-/

open MeasureTheory Set Filter
noncomputable section
namespace DeepSleep.RealModel

variable {u₀ x r a b τ : ℝ} {h : ℝ → ℝ}

def policyValue (u₀ x r a b : ℝ) (h : ℝ → ℝ) : ℝ :=
  ∫ t in (0:ℝ)..x, Real.exp (r*t) * (1 - h t) * (u₀ * (1 + b*t + (a-b)*H h t))

theorem policy_integrable (hx : 0 < x) (hh : Admissible x h) (u₀ r a b : ℝ) :
    IntervalIntegrable
      (fun t => Real.exp (r*t) * (1 - h t) * (u₀ * (1 + b*t + (a-b)*H h t))) volume 0 x := by
  have hi := hh.integrable hx
  have hc := cont_H hi
  exact ((intervalIntegrable_const.sub hi).continuousOn_mul
    (show ContinuousOn (fun t => Real.exp (r*t)) (uIcc 0 x) by fun_prop)).mul_continuousOn
      (by fun_prop)

theorem policy_eq (u₀ x r a b : ℝ) (h : ℝ → ℝ) :
    policyValue u₀ x r a b h = u₀ * J x r a b h := by
  rw [policyValue, J, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  ring

/-- Date with the zero-training constraint imposed, including threshold equality. -/
def policyTime (x r a b : ℝ) : ℝ :=
  if E.critical x r < a - b then E.jointRoot W x r a b else 0

theorem policy_crossing (hx : 0 < x) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    E.Crossing x r a b (policyTime x r a b) := by
  unfold policyTime
  split
  · exact (E.joint_interior (fun _ => W_law) hx hb ‹_›).2
  · exact E.joint_immediate hx ha hb (le_of_not_gt ‹_›)

/-- The optimizer is explicit. Equality is a statement about clock time. -/
theorem policy_optimal (hu : 0 < u₀) (hx : 0 < x) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hh : Admissible x h) (r : ℝ) :
    let star := block (policyTime x r a b)
    policyValue u₀ x r a b h ≤ policyValue u₀ x r a b star ∧
    (policyValue u₀ x r a b h = policyValue u₀ x r a b star ↔
      h =ᵐ[volume.restrict (Icc 0 x)] star) := by
  dsimp only
  rw [policy_eq, policy_eq, mul_le_mul_iff_right₀ hu, mul_right_inj' hu.ne']
  exact block_optimal hx ha hb (policy_crossing hx ha hb) hh

theorem policyTime_no_work_learning (ha : 0 < a) (x r : ℝ) :
    policyTime x r a 0 = trainingTime x r a := by
  rw [policyTime, trainingTime, sub_zero, Exponential.jointRoot, Exponential.switchTime]
  simp only [sub_zero, div_self ha.ne', one_mul]
  split
  · split
    · field_simp
    · rfl
  · rfl

/-- A block actually earns the two-phase value when b = 0. -/
theorem policy_block_no_work_learning (hx : 0 < x) (ht : τ ∈ Icc 0 x) (u₀ r a : ℝ) :
    policyValue u₀ x r a 0 (block τ) = trainingValue u₀ x r a τ := by
  let f := fun t => Real.exp (r*t) * (1 - block τ t) * (u₀ * (1 + 0*t + (a-0)*H (block τ) t))
  have hi : IntervalIntegrable f volume 0 x :=
    policy_integrable hx (block_admissible _ _) u₀ r a 0
  have h₁ : IntervalIntegrable f volume 0 τ := hi.mono_set (by
    rw [uIcc_of_le ht.1, uIcc_of_le hx.le]
    exact Icc_subset_Icc_right ht.2)
  have h₂ : IntervalIntegrable f volume τ x := hi.mono_set (by
    rw [uIcc_of_le ht.2, uIcc_of_le hx.le]
    exact Icc_subset_Icc_left ht.1)
  have hz : (∫ t in (0:ℝ)..τ, f t) = ∫ _ in (0:ℝ)..τ, (0:ℝ) := by
    apply intervalIntegral.integral_congr_Ioo_of_le ht.1
    intro t h
    simp [f, block, h.2]
  change (∫ t in (0:ℝ)..x, f t) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals h₁ h₂, hz, intervalIntegral.integral_zero,
    zero_add, trainingValue, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_Ioo_of_le ht.2
  intro t h
  have he := H_block (ht.1.trans_lt h.1) ht.1 h.1.le
  simp only [f, he, block, ite_eq_right h.1.not_gt]
  ring

theorem unrestricted_training (hu : 0 < u₀) (hx : 0 < x) (ha : 0 < a)
    (hh : Admissible x h) (r : ℝ) :
    policyValue u₀ x r a 0 h ≤ trainingValue u₀ x r a (trainingTime x r a) ∧
    (policyValue u₀ x r a 0 h = trainingValue u₀ x r a (trainingTime x r a) ↔
      h =ᵐ[volume.restrict (Icc 0 x)] block (trainingTime x r a)) := by
  have ho := policy_optimal hu hx ha.le (le_refl 0) hh r
  have ht := training_optimal (r := r) hu hx ha
  dsimp only at ho
  rw [policyTime_no_work_learning ha, policy_block_no_work_learning hx
    ⟨ht.1, ht.2.1.le⟩] at ho
  exact ho

end DeepSleep.RealModel
