module

public import DeepSleep.Base

@[expose] public section

/-!
# Theorem 1.2. A final-sprint guarantee with irregular improvements

All integrals are against volume on the real line. Positivity and local integrability
are needed only on the study interval. No continuity or monotonicity of productivity
is required. We also give an exact witness, a discontinuous example, and the
four-year counterexample to checking just the final pair of dates.
-/

noncomputable section

open Set MeasureTheory Filter
open scoped Topology

namespace DeepSleep.RealModel

/-- Accumulated output from the entry time to a given date. -/
def rollingTotal (P : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, P t

/-- Actual final-window output divided by all output. -/
def rollingShare (P : ℝ → ℝ) (x k : ℝ) : ℝ :=
  (∫ t in x - k..x, P t) / rollingTotal P x

variable {P : ℝ → ℝ} {x k G : ℝ}

private theorem rolling_integrable (hi : LocallyIntegrableOn P (Icc 0 x) volume)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ x) :
    IntervalIntegrable P volume a b :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
    (hi.integrableOn_compact_subset (Icc_subset_Icc ha hb) isCompact_Icc)

private theorem rolling_positive (hi : LocallyIntegrableOn P (Icc 0 x) volume)
    (hp : ∀ t ∈ Icc 0 x, 0 < P t) {u : ℝ} (hu : 0 < u) (hux : u ≤ x) :
    0 < rollingTotal P u :=
  intervalIntegral.intervalIntegral_pos_of_pos_on
    (rolling_integrable hi le_rfl hu.le hux)
    (fun t ht => hp t ⟨ht.1.le, ht.2.le.trans hux⟩) hu

/-- Translation in time and additivity turn the integral of shifted output
into total output minus the first window. -/
private theorem rolling_translation (hk : 0 < k) (hkx : k ≤ x)
    (hi : LocallyIntegrableOn P (Icc 0 x) volume) :
    (∫ t in (0 : ℝ)..x-k, P (t + k)) = rollingTotal P x - rollingTotal P k := by
  rw [intervalIntegral.integral_comp_add_right, zero_add, sub_add_cancel]
  unfold rollingTotal
  exact eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals
    (rolling_integrable hi le_rfl hk.le hkx) (rolling_integrable hi hk.le hkx le_rfl))

/-- Integrating the rolling productivity inequality, including the endpoint k = x. -/
theorem rolling_shift (hk : 0 < k) (hkx : k ≤ x)
    (hi : LocallyIntegrableOn P (Icc 0 x) volume)
    (hg : ∀ t ∈ Icc 0 (x-k), G * P t ≤ P (t+k)) :
    G * rollingTotal P (x-k) ≤ rollingTotal P x - rollingTotal P k := by
  have h0 := sub_nonneg.mpr hkx
  have hint := rolling_integrable hi le_rfl h0 (sub_le_self x hk.le)
  have hshift : IntervalIntegrable (fun t => P (t+k)) volume 0 (x-k) := by
    simpa only [sub_self] using (rolling_integrable hi hk.le hkx le_rfl).comp_add_right k
  rw [← rolling_translation hk hkx hi]
  unfold rollingTotal
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on h0 (hint.const_mul G) hshift hg

theorem rolling_share_eq (hk : 0 < k) (hkx : k ≤ x)
    (hi : LocallyIntegrableOn P (Icc 0 x) volume) :
    rollingShare P x k = (rollingTotal P x - rollingTotal P (x-k)) / rollingTotal P x := by
  have h0 := sub_nonneg.mpr hkx
  have h1 := sub_le_self x hk.le
  unfold rollingShare rollingTotal
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (rolling_integrable hi le_rfl h0 h1) (rolling_integrable hi h0 h1 le_rfl)]
  rw [add_sub_cancel_left]

/-- Theorem 1.2. Includes the explicit positive correction to the strict floor. -/
theorem rolling_guarantee (hk : 0 < k) (hkx : k ≤ x) (hG : 1 < G)
    (hi : LocallyIntegrableOn P (Icc 0 x) volume)
    (hp : ∀ t ∈ Icc 0 x, 0 < P t)
    (hg : ∀ t ∈ Icc 0 (x-k), G * P t ≤ P (t+k)) :
    1 - 1/G < 1 - 1/G + rollingTotal P k / (G * rollingTotal P x) ∧
    1 - 1/G + rollingTotal P k / (G * rollingTotal P x) ≤ rollingShare P x k ∧
    (1 - 1/G + rollingTotal P k / (G * rollingTotal P x) = rollingShare P x k ↔
      G * rollingTotal P (x-k) = rollingTotal P x - rollingTotal P k) := by
  rw [rolling_share_eq hk hkx hi]
  exact Exponential.rolling_floor hG (rolling_positive hi hp (hk.trans_le hkx) le_rfl)
    (rolling_positive hi hp hk hkx) (rolling_shift hk hkx hi hg)

/-- The headline guarantee under arbitrary rolling e-fold growth over one year. -/
theorem rolling_annual_guarantee (hx : 1 ≤ x)
    (hi : LocallyIntegrableOn P (Icc 0 x) volume)
    (hp : ∀ t ∈ Icc 0 x, 0 < P t)
    (hg : ∀ t ∈ Icc 0 (x-1), Real.exp 1 * P t ≤ P (t+1)) :
    (6321 : ℝ) / 10000 < 1 - Real.exp (-1) ∧
    1 - Real.exp (-1) < rollingShare P x 1 := by
  have h := rolling_guarantee zero_lt_one hx (Real.one_lt_exp_iff.mpr zero_lt_one) hi hp hg
  refine ⟨E.percentage.1, ?_⟩
  rw [Real.exp_neg, ← one_div]
  exact h.1.trans_le h.2.1

/-! ## Tightness, even on the subsequence of whole numbers of sprints -/

/-- The exact geometric growth path in the paper. -/
def geometricPath (G k t : ℝ) : ℝ := G ^ (t / k)

theorem geometric_continuous (hG : 1 < G) (k : ℝ) :
    Continuous (geometricPath G k) :=
  (Real.continuous_const_rpow (ne_of_gt (zero_lt_one.trans hG))).comp
    (continuous_id.div_const k)

theorem geometric_growth (hk : 0 < k) (hG : 1 < G) (t : ℝ) :
    geometricPath G k (t+k) = G * geometricPath G k t := by
  unfold geometricPath
  rw [add_div, div_self hk.ne', Real.rpow_add_one (ne_of_gt (zero_lt_one.trans hG)), mul_comm]

/-- The improved finite-horizon bound is attained. -/
theorem rolling_witness (hk : 0 < k) (hkx : k ≤ x) (hG : 1 < G) :
    rollingShare (geometricPath G k) x k =
      1 - 1/G + rollingTotal (geometricPath G k) k / (G * rollingTotal (geometricPath G k) x) := by
  have hi : LocallyIntegrableOn (geometricPath G k) (Icc 0 x) volume :=
    (geometric_continuous hG k).locallyIntegrable.locallyIntegrableOn _
  have hp : ∀ t ∈ Icc 0 x, 0 < geometricPath G k t :=
    fun t _ => Real.rpow_pos_of_pos (zero_lt_one.trans hG) (t / k)
  apply Eq.symm
  apply (rolling_guarantee hk hkx hG hi hp
    (fun t _ => (geometric_growth hk hG t).ge)).2.2.mpr
  rw [← rolling_translation hk hkx hi]
  simp_rw [geometric_growth hk hG]
  rw [intervalIntegral.integral_const_mul]
  rfl

/-- Along the witness, productivity is at least one. Total output therefore
diverges and the first sprint accounts for a vanishing fraction. -/
theorem rolling_head_vanishes (hk : 0 < k) (hG : 1 < G) :
    Tendsto (fun x => rollingTotal (geometricPath G k) k / rollingTotal (geometricPath G k) x)
      atTop (𝓝 0) := by
  have grow : Tendsto (rollingTotal (geometricPath G k)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (tendsto_id (α := ℝ))
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    have h := intervalIntegral.integral_mono_on hx
      (intervalIntegrable_const (c := (1 : ℝ)))
      ((geometric_continuous hG k).intervalIntegrable 0 x (μ := volume))
      (fun t ht => Real.one_le_rpow hG.le (div_nonneg ht.1 hk.le))
    simpa only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one, id_eq,
      rollingTotal] using h
  exact tendsto_const_nhds.div_atTop grow

theorem rolling_limit (hk : 0 < k) (hG : 1 < G) :
    Tendsto (fun x => rollingShare (geometricPath G k) x k) atTop (𝓝 (1 - 1/G)) := by
  have tail : Tendsto (fun x =>
      rollingTotal (geometricPath G k) k / (G * rollingTotal (geometricPath G k) x))
      atTop (𝓝 0) := by
    simpa only [zero_div, div_div, mul_comm G] using
      (rolling_head_vanishes hk hG).div_const G
  refine (show Tendsto (fun x => 1 - 1/G +
    rollingTotal (geometricPath G k) k / (G * rollingTotal (geometricPath G k) x))
    atTop (𝓝 (1 - 1/G)) by simpa only [add_zero] using tail.const_add (1 - 1/G)).congr' ?_
  filter_upwards [eventually_ge_atTop k] with x hx
  exact (rolling_witness hk hx hG).symm

/-- Every proposed larger floor fails even if the horizon must be at least two
whole sprints and be an integer multiple of the sprint length. -/
theorem rolling_sharp_integer (hk : 0 < k) (hG : 1 < G) {c : ℝ} (hc : 1 - 1/G < c) :
    ∃ n : ℕ, 2 ≤ n ∧ rollingShare (geometricPath G k) (n * k) k < c := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ) * k) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hk
  exact ((eventually_ge_atTop (2 : ℕ)).and
    (((rolling_limit hk hG).comp ht).eventually (gt_mem_nhds hc))).exists

/-- The greatest lower bound of the shares of all admissible paths and horizons,
with the sprint length and minimum growth factor fixed. -/
theorem rolling_isGLB (hk : 0 < k) (hG : 1 < G) :
    IsGLB {z : ℝ | ∃ (P : ℝ → ℝ) (x : ℝ), k ≤ x ∧
      LocallyIntegrableOn P (Icc 0 x) volume ∧
      (∀ t ∈ Icc 0 x, 0 < P t) ∧
      (∀ t ∈ Icc 0 (x-k), G * P t ≤ P (t+k)) ∧ rollingShare P x k = z}
      (1 - 1/G) := by
  constructor
  · rintro z ⟨P, x, hkx, hi, hp, hg, rfl⟩
    obtain ⟨hlt, hle, _⟩ := rolling_guarantee hk hkx hG hi hp hg
    exact hlt.le.trans hle
  · intro c hbound
    by_contra! hc
    obtain ⟨n, hn, hlt⟩ := rolling_sharp_integer hk hG hc
    have hn' : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (by omega)
    have hx := le_mul_of_one_le_left hk.le hn'
    exact (not_le.mpr hlt) (hbound ⟨geometricPath G k, n * k, hx,
      (geometric_continuous hG k).locallyIntegrable.locallyIntegrableOn _,
      fun t _ => Real.rpow_pos_of_pos (zero_lt_one.trans hG) (t / k),
      fun t _ => (geometric_growth hk hG t).ge, rfl⟩)

/-! ## A staircase and a counterexample to the endpoint-only condition -/

/-- Once-a-year jumps, with no growth between them. -/
def annualSteps (t : ℝ) : ℝ := Real.exp (⌊t⌋ : ℝ)

theorem annualSteps_growth (t : ℝ) :
    annualSteps (t+1) = Real.exp 1 * annualSteps t := by
  unfold annualSteps
  rw [Int.floor_add_one, Int.cast_add, Int.cast_one, Real.exp_add, mul_comm]

theorem staircase_guarantee (hx : 1 ≤ x) :
    (6321 : ℝ) / 10000 < 1 - Real.exp (-1) ∧
    1 - Real.exp (-1) < rollingShare annualSteps x 1 := by
  have hm : Monotone annualSteps := by
    intro s t hst
    apply Real.exp_monotone
    exact Int.cast_le.mpr (Int.floor_mono hst)
  exact rolling_annual_guarantee hx
    (hm.locallyIntegrable.locallyIntegrableOn _)
    (fun _ _ => Real.exp_pos _) (fun t _ => (annualSteps_growth t).ge)

/-- A four-year path whose only improvement is cubic growth in the last year. -/
def lateUpgrade (t : ℝ) : ℝ := 1 + (Real.exp 1 - 1) * max (t - 3) 0 ^ 3

theorem lateUpgrade_continuous : Continuous lateUpgrade := by
  unfold lateUpgrade
  fun_prop

theorem lateUpgrade_positive (t : ℝ) : 0 < lateUpgrade t := by
  have h := sub_pos.mpr (Real.one_lt_exp_iff.mpr (zero_lt_one : (0 : ℝ) < 1))
  exact add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg h.le (pow_nonneg (le_max_right _ _) 3))

private theorem lateUpgrade_first : rollingTotal lateUpgrade 3 = 3 := by
  calc
    _ = ∫ _t in (0:ℝ)..3, (1:ℝ) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 3)]
      intro t ht
      simp [lateUpgrade, max_eq_right (sub_nonpos.mpr ht.2)]
    _ = _ := by simp

private theorem lateUpgrade_final :
    (∫ t in (3 : ℝ)..4, lateUpgrade t) = 1 + (Real.exp 1 - 1) / 4 := by
  calc
    _ = ∫ t in (3 : ℝ)..4, 1 + (Real.exp 1 - 1) * (t - 3) ^ 3 := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le (by norm_num : (3 : ℝ) ≤ 4)]
      intro t ht
      simp [lateUpgrade, max_eq_left (sub_nonneg.mpr ht.1)]
    _ = _ := by
      have hc : Continuous (fun t : ℝ => (Real.exp 1 - 1) * (t - 3) ^ 3) := by fun_prop
      rw [intervalIntegral.integral_add intervalIntegrable_const (hc.intervalIntegrable 3 4),
        intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_right (fun t : ℝ => t ^ 3) 3, integral_pow]
      norm_num
      ring

theorem lateUpgrade_share :
    rollingShare lateUpgrade 4 1 = (1 + 3 * Real.exp (-1)) / (1 + 15 * Real.exp (-1)) := by
  have ht : rollingTotal lateUpgrade 4 = rollingTotal lateUpgrade 3 +
      (∫ t in (3 : ℝ)..4, lateUpgrade t) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (lateUpgrade_continuous.intervalIntegrable 0 3)
      (lateUpgrade_continuous.intervalIntegrable 3 4)).symm
  have he : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  unfold rollingShare
  rw [show (4 : ℝ) - 1 = 3 by norm_num, ht, lateUpgrade_first, lateUpgrade_final]
  have hp : 0 < Real.exp 1 - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr zero_lt_one)
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  linarith

/-- The last pair of dates shows a factor of e. The resulting share rounds to
32.27%, below 63.21%. The first year violates rolling growth. -/
theorem endpoint_counterexample :
    lateUpgrade 4 / lateUpgrade 3 = Real.exp 1 ∧
    lateUpgrade 1 < Real.exp 1 * lateUpgrade 0 ∧
    (32265 : ℝ) / 100000 < rollingShare lateUpgrade 4 1 ∧
    rollingShare lateUpgrade 4 1 < (32275 : ℝ) / 100000 := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [lateUpgrade]
  · norm_num [lateUpgrade]
  · have lo : (6321 : ℝ) / 10000 < 1 - Real.exp (-1) := E.percentage.1
    have hi : 1 - Real.exp (-1) < (12643 : ℝ) / 20000 := E.percentage.2
    have hd : 0 < 1 + 15 * Real.exp (-1) := by positivity
    rw [lateUpgrade_share, lt_div_iff₀ hd, div_lt_iff₀ hd]
    constructor <;> linarith

end DeepSleep.RealModel
