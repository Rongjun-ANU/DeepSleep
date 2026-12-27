module

public import DeepSleep.ControlDefs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Analytical identities for time allocation

For every integrable training fraction the cumulative path is absolutely continuous.
Integration by parts against the negative tail primitive yields the triangular integral
identity in §5.2. Applying the chain rule almost everywhere to a second primitive proves
the change of variable along cumulative training, even if that path has flat pieces.
-/

noncomputable section

open MeasureTheory Set Filter

namespace DeepSleep.RealModel

variable {x : ℝ} {h w f : ℝ → ℝ}

/-- Integration by parts on the triangle of past training and future production.
The two absolutely continuous primitives vanish at opposite ends. -/
theorem training_triangle (hh : IntervalIntegrable h volume 0 x)
    (hw : IntervalIntegrable w volume 0 x) :
    (∫ t in (0 : ℝ)..x, w t * H h t) =
      ∫ t in (0 : ℝ)..x, h t * ∫ v in t..x, w v := by
  let A (t : ℝ) := ∫ v in x..t, w v
  have hc : AbsolutelyContinuousOnInterval (H h) 0 x :=
    hh.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)
  have ha : AbsolutelyContinuousOnInterval A 0 x :=
    hw.absolutelyContinuousOnInterval_intervalIntegral (c := x) (by simp)
  have haX : A x = 0 := by simp [A]
  have hc0 : H h 0 = 0 := by simp [H]
  calc
    _ = ∫ t in (0 : ℝ)..x, H h t * deriv A t := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hw.ae_hasDerivAt_integral] with t ht ht'
      have hd : HasDerivAt A (w t) t := ht (uIoc_subset_uIcc ht') x (by simp)
      rw [hd.deriv, mul_comm]
    _ = -(∫ t in (0 : ℝ)..x, deriv (H h) t * A t) := by
      rw [hc.integral_mul_deriv_eq_deriv_mul ha, haX, hc0]
      ring
    _ = _ := by
      rw [← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hh.ae_hasDerivAt_integral] with t ht ht'
      have hd : HasDerivAt (H h) (h t) t := ht (uIoc_subset_uIcc ht') 0 (by simp)
      rw [hd.deriv, show A t = -(∫ v in t..x, w v) from intervalIntegral.integral_symm t x]
      ring

/-- Substitution along cumulative training. The primitive of the continuous integrand
is Lipschitz on the compact image of the cumulative path. -/
theorem level_eq (hh : IntervalIntegrable h volume 0 x) (hf : Continuous f) :
    (∫ t in (0 : ℝ)..x, h t * f (H h t)) = ∫ y in (0 : ℝ)..H h x, f y := by
  let A (y : ℝ) := ∫ v in (0 : ℝ)..y, f v
  have hd : ∀ y, HasDerivAt A (f y) y := fun y =>
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 y)
      hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have ha : ContDiff ℝ 1 A := contDiff_one_iff_deriv.mpr
    ⟨fun y => (hd y).differentiableAt, by
      rw [show deriv A = f from funext fun y => (hd y).deriv]
      exact hf⟩
  have hc : AbsolutelyContinuousOnInterval (H h) 0 x :=
    hh.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_uIcc.image_of_continuousOn hc.continuousOn)
    ha.locallyLipschitz.locallyLipschitzOn
  have hcomp := hK.comp_absolutelyContinuousOnInterval (mapsTo_image _ _) hc
  calc
    _ = ∫ t in (0 : ℝ)..x, deriv (A ∘ H h) t := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hh.ae_hasDerivAt_integral] with t ht ht'
      have hct : HasDerivAt (H h) (h t) t := ht (uIoc_subset_uIcc ht') 0 (by simp)
      rw [((hd (H h t)).comp t hct).deriv, mul_comm]
    _ = _ := by rw [hcomp.integral_deriv_eq_sub]; simp [Function.comp_apply, H, A]

/-- The remaining exponential window, normalized to the current date. -/
private theorem tail_eq (r t x : ℝ) :
    (∫ v in t..x, Real.exp (r*v)) = Real.exp (r*t) * E.window r (x-t) := by
  have hw : Continuous (fun v : ℝ => Real.exp (r*v)) := by fun_prop
  rw [← intervalIntegral.integral_interval_sub_left (hw.intervalIntegrable 0 x)
    (hw.intervalIntegrable 0 t), integral_exp, integral_exp]
  have hw' := E.window_add r t (x - t)
  rw [show t + (x-t) = x by ring, E_exp] at hw'
  rw [hw']
  ring

/-- The gain over working throughout equals the integral of the marginal value of
the training actually undertaken. The identity holds for all signs of the net rate. -/
theorem gain_eq (hh : IntervalIntegrable h volume 0 x) (r a b : ℝ) :
    J x r a b h - J x r a b 0 =
      ∫ t in (0 : ℝ)..x, h t * E.F x r a b t (H h t) := by
  let W (t : ℝ) := Real.exp (r*t)
  let L (t : ℝ) := 1 + b*t + (a-b)*H h t
  have hw : Continuous W := by unfold W; fun_prop
  have hc : ContinuousOn (H h) (uIcc 0 x) :=
    (hh.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)).continuousOn
  have hl : ContinuousOn L (uIcc 0 x) := by unfold L; fun_prop
  have hp : IntervalIntegrable (fun t => W t * (1 - h t) * L t) volume 0 x :=
    ((intervalIntegrable_const.sub hh).continuousOn_mul hw.continuousOn).mul_continuousOn hl
  have hp0 : IntervalIntegrable (fun t => W t * (1 + b*t)) volume 0 x :=
    (show Continuous (fun t => W t * (1 + b*t)) by fun_prop).intervalIntegrable 0 x
  have hcost : IntervalIntegrable (fun t => h t * (W t * L t)) volume 0 x :=
    hh.mul_continuousOn (hw.continuousOn.mul hl)
  have hwH : IntervalIntegrable (fun t => W t * H h t) volume 0 x :=
    (hw.intervalIntegrable 0 x).mul_continuousOn hc
  have htail : IntervalIntegrable (fun t => h t * ∫ v in t..x, W v) volume 0 x := by
    apply hh.mul_continuousOn
    simp_rw [W, tail_eq]
    have := continuous_window r
    fun_prop
  have h0 : J x r a b 0 = ∫ t in (0 : ℝ)..x, W t * (1 + b*t) := by
    simp [J, H, W]
  rw [h0]
  change (∫ t in (0 : ℝ)..x, W t * (1 - h t) * L t) - _ = _
  rw [← intervalIntegral.integral_sub hp hp0]
  calc
    _ = ∫ t in (0 : ℝ)..x, (a-b)*(W t * H h t) - h t * (W t * L t) := by
      apply intervalIntegral.integral_congr
      intro t _
      unfold L
      ring
    _ = ∫ t in (0 : ℝ)..x, (a-b)*(h t * ∫ v in t..x, W v) - h t * (W t * L t) := by
      rw [intervalIntegral.integral_sub (hwH.const_mul (a-b)) hcost,
          intervalIntegral.integral_sub (htail.const_mul (a-b)) hcost,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          training_triangle hh (hw.intervalIntegrable 0 x)]
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro t _
      simp only [W, L, tail_eq, Exponential.F, E_exp]
      ring

end DeepSleep.RealModel
