module

public import DeepSleep.Base
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Theorem 5.1 over ℝ

Construct the nonnegative branch of Lambert W by the intermediate value theorem.
Identify the production integral with the scalar objective, differentiate it, and
compare it with the payoff from learning while producing for the entire horizon.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace DeepSleep.RealModel

/-- The defining equation has a solution in [0,y] for every nonnegative y. -/
theorem lambert_exists {y : ℝ} (hy : 0 ≤ y) :
    ∃ w ∈ Icc 0 y, w * Real.exp w = y := by
  have hc : Continuous (fun z : ℝ => z * Real.exp z) :=
    continuous_id.mul Real.continuous_exp
  exact intermediate_value_Icc hy hc.continuousOn
    ⟨by simpa using hy, le_mul_of_one_le_right hy (Real.one_le_exp hy)⟩

/-- The principal Lambert function on the nonnegative half-line. The value
assigned outside that half-line is irrelevant to the switching formulas. -/
def W (y : ℝ) : ℝ :=
  if hy : 0 ≤ y then (lambert_exists hy).choose else 0

theorem W_spec {y : ℝ} (hy : 0 ≤ y) :
    W y ∈ Icc 0 y ∧ W y * Real.exp (W y) = y := by
  rw [W, dite_eq_left hy]
  exact (lambert_exists hy).choose_spec

/-- Any real solution at a nonnegative argument is on this branch. -/
theorem W_unique {y w : ℝ} (hy : 0 ≤ y) (hw : w * Real.exp w = y) : w = W y := by
  have hw0 : 0 ≤ w := by
    by_contra! h
    exact (not_lt_of_ge hy) (hw ▸ mul_neg_of_neg_of_pos h (Real.exp_pos w))
  have increasing : StrictMonoOn (fun z : ℝ => z * Real.exp z) (Ici 0) := by
    intro u hu v _ huv
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr huv.le) hu)
      (mul_lt_mul_of_pos_right huv (Real.exp_pos v))
  exact increasing.injOn hw0 (W_spec hy).1.1 (hw.trans (W_spec hy).2.symm)

theorem W_law : E.LambertLaw W := by
  intro y hy
  rw [E_exp]
  exact (W_spec hy.le).2

/-- Productivity integrated between a proposed switch and the deadline. -/
theorem remaining_window (r t x : ℝ) :
    (∫ v in t..x, Real.exp (r * v)) = Real.exp (r * t) * E.window r (x - t) := by
  have hc : Continuous (fun v : ℝ => Real.exp (r * v)) :=
    (continuous_const.mul continuous_id).rexp
  have h := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable 0 t) (hc.intervalIntegrable t x)
  have hadd := E.window_add r t (x - t)
  rw [show t + (x - t) = x by ring, E_exp] at hadd
  rw [integral_exp, integral_exp] at h
  exact add_left_cancel (h.trans hadd)

/-- Equation (20), with zero and signed net growth in the same integral. -/
def trainingValue (u₀ x r g t : ℝ) : ℝ :=
  u₀ * (1 + g * t) * ∫ v in t..x, Real.exp (r * v)

theorem trainingValue_eq (u₀ x r g t : ℝ) :
    trainingValue u₀ x r g t = E.value u₀ x r g t := by
  rw [trainingValue, remaining_window, Exponential.value, E_exp]

theorem trainingValue_closed (u₀ x r g t : ℝ) :
    trainingValue u₀ x r g t =
      if r = 0 then u₀ * (1 + g * t) * (x - t)
      else u₀ * (1 + g * t) / r * (Real.exp (r * x) - Real.exp (r * t)) := by
  rw [trainingValue, remaining_window, Exponential.window]
  by_cases hr : r = 0
  · simp [hr]
  rw [ite_eq_right hr, ite_eq_right hr, E_exp]
  have hs : Real.exp (r * t) * Real.exp (r * (x - t)) = Real.exp (r * x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [← hs]
  ring

/-- Differentiating (20) by the fundamental theorem of calculus, valid even at r = 0. -/
theorem trainingValue_deriv (u₀ x r g t : ℝ) :
    HasDerivAt (trainingValue u₀ x r g)
      (u₀ * Real.exp (r * t) * (g * E.window r (x - t) - (1 + g * t))) t := by
  have hc : Continuous (fun v : ℝ => Real.exp (r * v)) :=
    (continuous_const.mul continuous_id).rexp
  have hi := intervalIntegral.integral_hasDerivAt_left (hc.intervalIntegrable t x)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have hp : HasDerivAt (fun v : ℝ => u₀ * (1 + g * v)) (u₀ * g) t := by
    simpa only [mul_one] using (((hasDerivAt_id' t).const_mul g).const_add 1).const_mul u₀
  have hmul := hp.mul hi
  change HasDerivAt (trainingValue u₀ x r g)
    (u₀ * g * (∫ v in t..x, Real.exp (r * v)) + u₀ * (1 + g * t) * -Real.exp (r * t)) t
    at hmul
  rw [remaining_window] at hmul
  convert hmul using 1
  ring

/-- The derivative's bracket has negative derivative for every positive g. -/
theorem trainingMargin_deriv (x r g t : ℝ) :
    HasDerivAt (fun v => g * E.window r (x - v) - (1 + g * v))
      (-g * (Real.exp (r * (x - t)) + 1)) t := by
  have hc : Continuous (fun v : ℝ => Real.exp (r * v)) :=
    (continuous_const.mul continuous_id).rexp
  have hi := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 (x - t))
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have hw : HasDerivAt (E.window r) (Real.exp (r * (x - t))) (x - t) := by
    simpa only [integral_exp] using hi
  have hsub : HasDerivAt (fun v : ℝ => x - v) (-1) t :=
    (hasDerivAt_id' t).const_sub x
  have hm := ((hw.comp t hsub).const_mul g).sub (((hasDerivAt_id' t).const_mul g).const_add 1)
  change HasDerivAt (fun v => g * E.window r (x - v) - (1 + g * v))
    (g * (Real.exp (r * (x - t)) * -1) - g * 1) t at hm
  convert hm using 1
  ring

theorem trainingMargin_strictAnti {g : ℝ} (hg : 0 < g) (x r : ℝ) :
    StrictAnti (fun v => g * E.window r (x - v) - (1 + g * v)) := by
  apply strictAnti_of_deriv_neg
  intro v
  rw [(trainingMargin_deriv x r g v).deriv]
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hg)
    (add_pos (Real.exp_pos _) zero_lt_one)

/-- The interior equation has exactly one real solution (possibly negative
when the constrained optimum is zero). -/
theorem training_root_iff {g : ℝ} (hg : 0 < g) (x r t : ℝ) :
    g * E.window r (x - t) = 1 + g * t ↔ t = E.switchTime W x r g := by
  have hr := E.switch_equation x r (fun _ => W_law) hg
  have decreasing := trainingMargin_strictAnti hg x r
  constructor
  · intro he
    exact decreasing.injective ((sub_eq_zero.mpr he).trans (sub_eq_zero.mpr hr).symm)
  · exact fun he => he.symm ▸ hr

/-- The objective increases strictly up to the unconstrained root and
decreases strictly beyond it. This also covers the neutral rate. -/
theorem training_shape {u₀ g : ℝ} (hu : 0 < u₀) (hg : 0 < g) (x r : ℝ) :
    StrictMonoOn (trainingValue u₀ x r g) (Iic (E.switchTime W x r g)) ∧
    StrictAntiOn (trainingValue u₀ x r g) (Ici (E.switchTime W x r g)) := by
  have hc : Continuous (trainingValue u₀ x r g) := continuous_iff_continuousAt.mpr
    (fun t => (trainingValue_deriv u₀ x r g t).continuousAt)
  have h := trainingMargin_strictAnti hg x r
  have hz := sub_eq_zero.mpr (E.switch_equation x r (fun _ => W_law) hg)
  constructor
  · apply strictMonoOn_of_deriv_pos (convex_Iic _) hc.continuousOn
    intro t ht
    rw [interior_Iic] at ht
    rw [(trainingValue_deriv u₀ x r g t).deriv]
    exact mul_pos (mul_pos hu (Real.exp_pos _)) (hz.symm.trans_lt (h (mem_Iio.mp ht)))
  · apply strictAntiOn_of_deriv_neg (convex_Ici _) hc.continuousOn
    intro t ht
    rw [interior_Ici] at ht
    rw [(trainingValue_deriv u₀ x r g t).deriv]
    exact mul_neg_of_pos_of_neg (mul_pos hu (Real.exp_pos _)) ((h (mem_Ioi.mp ht)).trans_eq hz)

/-- Equations (21) and (22), including the two boundary cases. -/
def trainingTime (x r g : ℝ) : ℝ :=
  if E.critical x r < g then E.switchTime W x r g else 0

theorem trainingTime_closed (x r g : ℝ) :
    trainingTime x r g =
      if g ≤ (if r = 0 then 1 / x else r / (Real.exp (r * x) - 1)) then 0
      else if r = 0 then (x - 1 / g) / 2
      else (W (Real.exp (1 + r * (x + 1 / g))) - 1) / r - 1 / g := by
  rw [trainingTime, E.critical_eq, E_exp, Exponential.switchTime, E_exp]
  by_cases h : (if r = 0 then 1 / x else r / (Real.exp (r * x) - 1)) < g
  · rw [ite_eq_left h, ite_eq_right (not_le.mpr h)]
  · rw [ite_eq_right h, ite_eq_left (le_of_not_gt h)]

/-- Theorem 5.1. A unique best date among all dates in [0,x], with a positive
training interval precisely above the reciprocal integrated productivity. -/
theorem training_optimal {u₀ x r g : ℝ} (hu : 0 < u₀) (hx : 0 < x) (hg : 0 < g) :
    0 ≤ trainingTime x r g ∧ trainingTime x r g < x ∧
    (0 < trainingTime x r g ↔ 1 / (∫ v in (0 : ℝ)..x, Real.exp (r * v)) < g) ∧
    ∀ t ∈ Icc 0 x, t ≠ trainingTime x r g →
      trainingValue u₀ x r g t < trainingValue u₀ x r g (trainingTime x r g) := by
  rw [integral_exp]
  have proof : (0 < trainingTime x r g ↔ E.critical x r < g) ∧
      E.optimal u₀ x r g (trainingTime x r g) := by
    unfold trainingTime
    split
    · rename_i ht
      obtain ⟨hp, ho⟩ := E.interior (fun _ => W_law) hu hx hg ht
      exact ⟨iff_of_true hp ht, ho⟩
    · rename_i ht
      exact ⟨iff_of_false (lt_irrefl 0) ht, E.immediate hu hx hg (le_of_not_gt ht)⟩
  refine ⟨proof.2.1, proof.2.2.1, proof.1, ?_⟩
  intro t ht hne
  rw [trainingValue_eq, trainingValue_eq]
  exact proof.2.2.2 t ht.1 ht.2 hne

/-- The full-time learner keeps gaining skill even after a competing two-phase
researcher switches to production. This identity retains both sources of gain. -/
theorem learner_advantage (u₀ x r g τ : ℝ) :
    u₀ * (∫ t in (0 : ℝ)..x, (1 + g * t) * Real.exp (r * t)) -
      trainingValue u₀ x r g τ =
    u₀ * (∫ t in (0 : ℝ)..τ, (1 + g * t) * Real.exp (r * t)) +
      u₀ * g * (∫ t in τ..x, (t - τ) * Real.exp (r * t)) := by
  have hc : Continuous (fun t : ℝ => (1 + g * t) * Real.exp (r * t)) := by fun_prop
  have c₁ : Continuous (fun t : ℝ => (1 + g * τ) * Real.exp (r * t)) := by fun_prop
  have c₂ : Continuous (fun t : ℝ => g * ((t - τ) * Real.exp (r * t))) := by fun_prop
  have htail : (∫ t in τ..x, (1 + g * t) * Real.exp (r * t)) =
      (1 + g * τ) * (∫ t in τ..x, Real.exp (r * t)) +
      g * (∫ t in τ..x, (t - τ) * Real.exp (r * t)) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (c₁.intervalIntegrable τ x) (c₂.intervalIntegrable τ x)]
    apply intervalIntegral.integral_congr
    intro t _
    ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 τ)
    (hc.intervalIntegrable τ x), htail, trainingValue]
  ring

/-- Continuous production with the same learning rate strictly dominates every
two-phase schedule, including immediate production at frozen skill and all training. -/
theorem learner_dominates {u₀ x r g τ : ℝ} (hu : 0 < u₀) (hx : 0 < x)
    (hg : 0 < g) (hτ : τ ∈ Icc 0 x) :
    trainingValue u₀ x r g τ <
      u₀ * (∫ t in (0 : ℝ)..x, (1 + g * t) * Real.exp (r * t)) := by
  rw [← sub_pos, learner_advantage]
  have hd : Continuous (fun t : ℝ => (t - τ) * Real.exp (r * t)) := by fun_prop
  have hnd : ∀ t ∈ Icc τ x, 0 ≤ (t - τ) * Real.exp (r * t) :=
    fun t ht => mul_nonneg (sub_nonneg.mpr ht.1) (Real.exp_pos _).le
  rcases hτ.1.eq_or_lt with hzero | ht
  · have htx : τ < x := hzero ▸ hx
    have htail : 0 < ∫ t in τ..x, (t - τ) * Real.exp (r * t) :=
      intervalIntegral.integral_pos htx hd.continuousOn
        (fun t h => hnd t ⟨h.1.le, h.2⟩)
        ⟨x, ⟨htx.le, le_rfl⟩, mul_pos (sub_pos.mpr htx) (Real.exp_pos _)⟩
    have hhead : (∫ t in (0 : ℝ)..τ, (1 + g * t) * Real.exp (r * t)) = 0 := by
      rw [← hzero, intervalIntegral.integral_same]
    rw [hhead, mul_zero, zero_add]
    exact mul_pos (mul_pos hu hg) htail
  · have hh : Continuous (fun t : ℝ => (1 + g * t) * Real.exp (r * t)) := by fun_prop
    have hhead : 0 < ∫ t in (0 : ℝ)..τ, (1 + g * t) * Real.exp (r * t) := by
      apply intervalIntegral.integral_pos ht hh.continuousOn
      · intro t h
        exact (mul_pos (add_pos zero_lt_one (mul_pos hg h.1)) (Real.exp_pos _)).le
      · exact ⟨0, ⟨le_rfl, ht.le⟩, by simp⟩
    exact add_pos_of_pos_of_nonneg (mul_pos hu hhead)
      (mul_nonneg (mul_pos hu hg).le (intervalIntegral.integral_nonneg hτ.2 hnd))

/-- A fixed interval's total weight depends continuously on the net rate. -/
theorem continuous_rate_integral (t x : ℝ) :
    Continuous (fun r : ℝ => ∫ v in t..x, Real.exp (r * v)) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun r v : ℝ => Real.exp (r * v))
    (continuous_fst.mul continuous_snd).rexp t x

/-- The zero-rate formula in (20) gives the two-sided limit. -/
theorem trainingValue_limit (u₀ x g t : ℝ) :
    Tendsto (fun r => trainingValue u₀ x r g t) (𝓝 0)
      (𝓝 (u₀ * (1 + g * t) * (x - t))) := by
  have hc : Continuous (fun r => trainingValue u₀ x r g t) :=
    continuous_const.mul (continuous_rate_integral t x)
  have h := hc.tendsto 0
  rw [trainingValue_closed, ite_eq_left rfl] at h
  exact h

theorem training_threshold_limit {x : ℝ} (hx : 0 < x) :
    Tendsto (E.critical x) (𝓝 0) (𝓝 (1 / x)) := by
  have h := (continuous_rate_integral 0 x).tendsto 0
  simp only [integral_exp] at h
  have hw : E.window 0 x = x := by simp [Exponential.window]
  rw [hw] at h
  exact tendsto_const_nhds.div h hx.ne'

theorem training_threshold_strictAnti (r : ℝ) :
    StrictAntiOn (fun x => E.critical x r) (Ioi 0) := by
  intro x hx y _ hxy
  exact one_div_lt_one_div_of_lt (E.window_pos r hx) (E.window_mono r hxy)

/-- The exact leading coefficient of exponential decay in the positive-rate case. -/
theorem training_threshold_decay {r : ℝ} (hr : 0 < r) :
    Tendsto (fun x => E.critical x r * Real.exp (r * x)) atTop (𝓝 r) := by
  have h : Tendsto (fun x : ℝ => Real.exp (-(r * x))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hr)
  have h' : Tendsto (fun x => r / (1 - Real.exp (-(r * x)))) atTop (𝓝 r) := by
    have hd : Tendsto (fun x => 1 - Real.exp (-(r * x))) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub h
    rw [sub_zero] at hd
    simpa only [div_one, Pi.div_def] using (tendsto_const_nhds (x := r)).div hd one_ne_zero
  refine h'.congr' (Eventually.of_forall fun x => ?_)
  change r / (1 - Real.exp (-(r * x))) = E.critical x r * Real.exp (r * x)
  rw [E.critical_eq, ite_eq_right hr.ne', E_exp, Real.exp_neg,
    show 1 - (Real.exp (r * x))⁻¹ = (Real.exp (r * x) - 1) / Real.exp (r * x) by
      rw [sub_div, div_self (Real.exp_pos _).ne', one_div], div_div_eq_mul_div]
  ring

end DeepSleep.RealModel
