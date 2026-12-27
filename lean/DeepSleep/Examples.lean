module

public import DeepSleep.Skill
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

@[expose] public section

/-!
# The explicit learning laws of §4

Each example starts from an interval integral. We derive the finite-horizon
expressions before taking any limits. The equal-rate formula for saturating
skill is evaluated directly and identified with a derivative limit.
-/

noncomputable section

open Filter MeasureTheory Asymptotics
open scoped Topology Asymptotics

namespace DeepSleep.RealModel

/-- Linear skill multiplier after s years of active research. -/
def linearSkill (g s : ℝ) : ℝ := 1 + g * s

/-- Saturation with initial skill 1, ceiling 1 + M and learning rate ℓ. -/
def saturatingSkill (M ℓ s : ℝ) : ℝ := 1 + M * (1 - Real.exp (-ℓ * s))

private theorem affineIntegral (c g r a b : ℝ) (hr : r ≠ 0) :
    (∫ t in a..b, (c + g * t) * Real.exp (r * t)) =
      (c + g * b - g / r) * Real.exp (r * b) / r -
      (c + g * a - g / r) * Real.exp (r * a) / r := by
  have hder : ∀ t : ℝ, HasDerivAt
      (fun y => (c + g * y - g / r) * Real.exp (r * y) / r)
      ((c + g * t) * Real.exp (r * t)) t := by
    intro t
    convert! (((((hasDerivAt_id' t).const_mul g).const_add c).sub_const (g / r)).mul
      ((hasDerivAt_id' t).const_mul r).exp).div_const r using 1
    field_simp
    ring
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hder t)
    ((show Continuous (fun t => (c + g * t) * Real.exp (r * t)) by fun_prop).intervalIntegrable _ _)

/-- Equations (14) and (16), integrating over the whole degree. -/
theorem linear_work_full (α A₀ n x g r : ℝ) (hr : 0 < r) :
    (∫ t in (0:ℝ)..x, α * linearSkill g t * (A₀ * Real.exp (r * (n + t)))) =
      α * A₀ * Real.exp (r * n) / r *
        ((1 + g * x - g / r) * Real.exp (r * x) - (1 - g / r)) := by
  calc
    _ = ∫ t in (0:ℝ)..x, (α * A₀ * Real.exp (r * n)) *
          ((1 + g * t) * Real.exp (r * t)) := by
      apply intervalIntegral.integral_congr
      intro t _
      simp only [linearSkill, mul_add r n t, Real.exp_add]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, affineIntegral _ _ _ _ _ hr.ne']
      simp only [mul_zero, Real.exp_zero]
      ring

/-- Equations (15) and (17), including multiplicative decay while asleep. -/
theorem linear_work_sprint (β A₀ n x k g δ r : ℝ) (hr : 0 < r) :
    (∫ t in (x-k)..x, β * Real.exp (-δ * (x-k)) * linearSkill g (t-(x-k)) *
      (A₀ * Real.exp (r * (n + t)))) =
      β * A₀ * Real.exp (r * n) / r * Real.exp (-δ * (x-k)) *
        ((1 + g * k - g / r) * Real.exp (r * x) -
          (1 - g / r) * Real.exp (r * (x-k))) := by
  calc
    _ = ∫ t in (x-k)..x, (β * A₀ * Real.exp (r*n) * Real.exp (-δ*(x-k))) *
          ((1 - g * (x-k) + g * t) * Real.exp (r * t)) := by
      apply intervalIntegral.integral_congr
      intro t _
      simp only [linearSkill, mul_add r n t, Real.exp_add]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, affineIntegral _ _ _ _ _ hr.ne']
      ring

/-- The numerator in the linear asymptotic formula (18) is r times B(k). -/
theorem linear_window (r g L : ℝ) (hr : 0 < r) :
    r * B r (linearSkill g) L =
      1 + g * L - g / r - (1 - g / r) * Real.exp (-r * L) := by
  have he : B r (linearSkill g) L =
      ∫ v in (0:ℝ)..L, (1 + g * L + (-g) * v) * Real.exp (-r * v) := by
    apply intervalIntegral.integral_congr
    intro v _
    unfold linearSkill
    ring
  rw [he, affineIntegral _ _ _ _ _ (neg_ne_zero.mpr hr.ne')]
  simp only [mul_zero, Real.exp_zero]
  field_simp
  ring

private theorem expDecay {r : ℝ} (hr : 0 < r) :
    Tendsto (fun t : ℝ => Real.exp (-r*t)) atTop (𝓝 0) := by
  simpa only [Function.comp_def, id_eq, neg_mul] using
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hr)

/-- The rescaled denominator grows like g x. Only the bounded remainder is discarded. -/
private theorem linear_window_equiv {r g : ℝ} (hr : 0 < r) (hg : 0 < g) :
    (fun x => r * B r (linearSkill g) x) ~[atTop] (fun x => g * x) := by
  have rem : Tendsto (fun x : ℝ => (1 - g / r) - (1 - g / r) * Real.exp (-r * x))
      atTop (𝓝 ((1 - g / r) - (1 - g / r) * 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.mul (expDecay hr))
  apply isEquivalent_of_tendsto_one
  have h := (rem.div_atTop (tendsto_id.const_mul_atTop hg)).const_add 1
  rw [add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  simp only [Pi.div_apply, id_eq, linear_window _ _ _ hr]
  field_simp
  ring

/-- Equation (18) as asymptotic equivalence of the actual window ratio and
the stated inverse-horizon term. There is no sleep penalty here. -/
theorem linear_share_equiv (α β k : ℝ) {r g : ℝ} (hr : 0 < r) (hg : 0 < g) :
    (fun x => β / α * B r (linearSkill g) k / B r (linearSkill g) x) ~[atTop]
      (fun x => β / α * (1 + g*k - g/r - (1 - g/r) * Real.exp (-r*k)) / (g*x)) := by
  have c : (fun _ : ℝ => β / α * (r * B r (linearSkill g) k)) ~[atTop]
      (fun _ => β / α * (1 + g*k - g/r - (1 - g/r) * Real.exp (-r*k))) := by
    rw [linear_window r g k hr]
  refine (c.div (linear_window_equiv hr hg)).congr_left (Eventually.of_forall ?_)
  intro x
  simp only [Pi.div_apply]
  rw [← mul_assoc, mul_comm (β / α) r, mul_assoc r, mul_div_mul_left _ _ hr.ne']

/-- The leading coefficient in (18) is strictly positive. -/
theorem linear_coefficient_pos {α β k g r : ℝ} (ha : 0 < α) (hb : 0 < β)
    (hk : 0 < k) (hr : 0 < r) (hg : 0 < g) :
    0 < β / α * (1 + g*k - g/r - (1 - g/r) * Real.exp (-r*k)) / g := by
  rw [← linear_window r g k hr]
  have hB : 0 < B r (linearSkill g) k := by
    refine B_pos ?_ ?_ hk
    · intro t ht
      exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hg.le ht)
    · intro s _ t _ h
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h hg.le)
  positivity

/-- The ratio of the two output integrals has the same asymptotic expansion,
multiplied by the exact sleep penalty when decay is present. -/
theorem linear_output_equiv {A₀ r g : ℝ} (hA : 0 < A₀) (n α β k δ : ℝ)
    (hr : 0 < r) (hg : 0 < g) :
    skillRatio A₀ n r α β δ (linearSkill g) k ~[atTop]
      (fun x => Real.exp (-δ * (x-k)) *
        (β / α * (1 + g*k - g/r - (1 - g/r) * Real.exp (-r*k)) / (g*x))) := by
  have he : (fun x => Real.exp (-δ * (x-k))) ~[atTop]
      (fun x => Real.exp (-δ * (x-k))) := IsEquivalent.refl
  refine (he.mul (linear_share_equiv α β k hr hg)).congr_left (Eventually.of_forall ?_)
  intro x
  simp only [Pi.mul_apply, skill_ratio_eq hA]
  ring

/-- Under positive scales, (18) holds in the usual quotient-limit sense. -/
theorem linear_output_ratio_tendsto_one {A₀ α β k r g : ℝ} (hA : 0 < A₀) (n δ : ℝ)
    (ha : 0 < α) (hb : 0 < β) (hk : 0 < k) (hr : 0 < r) (hg : 0 < g) :
    Tendsto (fun x => skillRatio A₀ n r α β δ (linearSkill g) k x /
      (Real.exp (-δ * (x-k)) *
        (β / α * (1 + g*k - g/r - (1 - g/r) * Real.exp (-r*k)) / (g*x))))
      atTop (𝓝 1) := by
  refine (isEquivalent_iff_tendsto_one ?_).mp (linear_output_equiv hA n α β k δ hr hg)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  have hc := div_pos (linear_coefficient_pos ha hb hk hr hg) hx
  rw [div_div] at hc
  exact (mul_pos (Real.exp_pos (-δ * (x-k))) hc).ne'

/-- In particular the output ratio in (18) tends to zero. -/
theorem linear_share_tendsto_zero {A₀ r g : ℝ} (hA : 0 < A₀) (n α β k : ℝ)
    (hr : 0 < r) (hg : 0 < g) :
    Tendsto (skillRatio A₀ n r α β 0 (linearSkill g) k) atTop (𝓝 0) := by
  have h := (linear_share_equiv α β k hr hg).symm.tendsto_nhds
    (tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop hg))
  exact h.congr fun x => (skill_ratio_no_decay hA n r α β (linearSkill g) k x).symm

/-- The contribution of the unsaturated part of the skill curve. -/
def saturationKernel (r ℓ L : ℝ) : ℝ :=
  ∫ v in (0:ℝ)..L, Real.exp (-r * v) * Real.exp (-ℓ * (L-v))

theorem saturationKernel_pos (r ℓ : ℝ) {L : ℝ} (hL : 0 < L) :
    0 < saturationKernel r ℓ L := by
  unfold saturationKernel
  apply intervalIntegral.integral_pos hL (by fun_prop)
  · intro v _
    exact (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
  · exact ⟨0, ⟨le_rfl, hL.le⟩, mul_pos (Real.exp_pos _) (Real.exp_pos _)⟩

/-- The nonresonant convolution evaluates to a divided difference. -/
theorem saturationKernel_ne {r ℓ : ℝ} (L : ℝ) (hne : r ≠ ℓ) :
    saturationKernel r ℓ L =
      (Real.exp (-ℓ * L) - Real.exp (-r * L)) / (r-ℓ) := by
  have h : saturationKernel r ℓ L =
      ∫ v in (0:ℝ)..L, Real.exp (-ℓ * L) * Real.exp ((ℓ-r) * v) := by
    apply intervalIntegral.integral_congr
    intro v _
    dsimp only
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [h, intervalIntegral.integral_const_mul, integral_exp]
  unfold Exponential.window
  rw [ite_eq_right (sub_ne_zero.mpr hne.symm), E_exp]
  have he : Real.exp (-ℓ * L) * Real.exp ((ℓ-r) * L) = Real.exp (-r * L) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [← he, show r - ℓ = -(ℓ-r) by ring, div_neg_eq_neg_div]
  ring

/-- At equal rates the integrand is constant. -/
theorem saturationKernel_eq (r L : ℝ) :
    saturationKernel r r L = L * Real.exp (-r * L) := by
  calc
    _ = ∫ _v in (0:ℝ)..L, Real.exp (-r * L) := by
      apply intervalIntegral.integral_congr
      intro v _
      dsimp only
      rw [← Real.exp_add]
      congr 1
      ring
    _ = _ := by simp

/-- The same value is the continuous extension of the divided difference. -/
theorem saturationKernel_removable (r L : ℝ) :
    Tendsto (fun ℓ => (Real.exp (-ℓ * L) - Real.exp (-r * L)) / (r - ℓ))
      (𝓝[≠] r) (𝓝 (L * Real.exp (-r * L))) := by
  have hd : HasDerivAt (fun t => Real.exp (-t * L)) (-(L * Real.exp (-r * L))) r := by
    convert! (((hasDerivAt_id' r).neg).mul_const L).exp using 1
    simp only [Pi.neg_apply]
    ring
  have h := (hasDerivAt_iff_tendsto_slope.mp hd).neg
  rw [neg_neg] at h
  apply h.congr
  intro t
  simp only [slope_def_field]
  rw [show r - t = -(t-r) by ring, div_neg_eq_neg_div]

/-- Exact finite output for any learning rate, including the equal-rate case. -/
theorem saturating_window (M ℓ L : ℝ) {r : ℝ} (hr : 0 < r) :
    B r (saturatingSkill M ℓ) L =
      (1 + M) / r * (1 - Real.exp (-r * L)) - M * saturationKernel r ℓ L := by
  have h : B r (saturatingSkill M ℓ) L =
      ∫ v in (0:ℝ)..L, (1 + M) * Real.exp (-r * v) -
        M * (Real.exp (-r * v) * Real.exp (-ℓ * (L-v))) := by
    apply intervalIntegral.integral_congr
    intro v _
    unfold saturatingSkill
    ring
  rw [h, intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_exp]
  · unfold Exponential.window saturationKernel
    rw [ite_eq_right (neg_ne_zero.mpr hr.ne'), E_exp]
    ring
  · apply Continuous.intervalIntegrable
    fun_prop
  · apply Continuous.intervalIntegrable
    fun_prop

/-- The sprint earns strictly less than it would at ceiling skill throughout. -/
theorem saturating_window_lt_ceiling {M r k : ℝ} (hM : 0 < M) (hr : 0 < r)
    (hk : 0 < k) (ℓ : ℝ) :
    B r (saturatingSkill M ℓ) k <
      (1 + M) * ∫ v in (0:ℝ)..k, Real.exp (-r * v) := by
  rw [saturating_window _ _ _ hr, integral_exp]
  unfold Exponential.window
  rw [ite_eq_right (neg_ne_zero.mpr hr.ne'), E_exp]
  refine lt_of_lt_of_eq (sub_lt_self _ (mul_pos hM (saturationKernel_pos r ℓ hk))) ?_
  ring

private theorem saturationKernel_vanish {r ℓ : ℝ} (hr : 0 < r) (hℓ : 0 < ℓ) :
    Tendsto (saturationKernel r ℓ) atTop (𝓝 0) := by
  by_cases he : r = ℓ
  · subst ℓ
    have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_id.const_mul_atTop hr)).div_const r
    rw [zero_div] at h
    apply h.congr
    intro x
    simp only [Function.comp_def, id_eq, pow_one, saturationKernel_eq, neg_mul]
    field_simp
  · have h := ((expDecay hℓ).sub (expDecay hr)).div_const (r-ℓ)
    rw [sub_zero, zero_div] at h
    exact h.congr (fun L => (saturationKernel_ne L he).symm)

theorem saturating_window_limit (M : ℝ) {r ℓ : ℝ} (hr : 0 < r) (hℓ : 0 < ℓ) :
    Tendsto (B r (saturatingSkill M ℓ)) atTop (𝓝 ((1+M)/r)) := by
  have h := (((expDecay hr).const_sub 1).const_mul ((1+M)/r)).sub
    ((saturationKernel_vanish hr hℓ).const_mul M)
  simp only [sub_zero, mul_one, mul_zero] at h
  exact h.congr fun L => (saturating_window M ℓ L hr).symm

/-- Limit of the skill-adjusted output ratio for δ = 0. -/
def saturationLimit (α β k M r ℓ : ℝ) : ℝ :=
  β / α * (1 - Real.exp (-r*k) - M*r/(1+M) * saturationKernel r ℓ k)

theorem saturationLimit_ratio (α β k ℓ : ℝ) {M r : ℝ} (hM : 0 ≤ M) (hr : 0 < r) :
    saturationLimit α β k M r ℓ = β / α * B r (saturatingSkill M ℓ) k / ((1+M)/r) := by
  have hc : 0 < 1 + M := by positivity
  rw [saturating_window _ _ _ hr, saturationLimit, mul_div_assoc (β / α)]
  congr 1
  field_simp

theorem saturating_share_limit {A₀ M r ℓ : ℝ} (hA : 0 < A₀) (n α β k : ℝ)
    (hM : 0 ≤ M) (hr : 0 < r) (hℓ : 0 < ℓ) :
    Tendsto (skillRatio A₀ n r α β 0 (saturatingSkill M ℓ) k)
      atTop (𝓝 (saturationLimit α β k M r ℓ)) := by
  rw [saturationLimit_ratio _ _ _ _ hM hr]
  have h := (tendsto_const_nhds (x := β / α * B r (saturatingSkill M ℓ) k)).div
    (saturating_window_limit M hr hℓ) (by positivity)
  exact h.congr fun x => (skill_ratio_no_decay hA n r α β (saturatingSkill M ℓ) k x).symm

/-- Equation (19), unequal rates. -/
theorem saturationLimit_ne (α β k M : ℝ) {r ℓ : ℝ} (hne : r ≠ ℓ) :
    saturationLimit α β k M r ℓ =
      β / α * (1 - Real.exp (-r*k) -
        M*r*(Real.exp (-ℓ*k)-Real.exp (-r*k)) / ((1+M)*(r-ℓ))) := by
  rw [saturationLimit, saturationKernel_ne _ hne, div_mul_div_comm]

/-- Equation (19), the equal-rate continuation. -/
theorem saturationLimit_eq (α β k M r : ℝ) :
    saturationLimit α β k M r r =
      β / α * (1 - Real.exp (-r*k) - M*r*k/(1+M) * Real.exp (-r*k)) := by
  rw [saturationLimit, saturationKernel_eq]
  ring

/-- The share stays positive even with arbitrarily high but finite saturation. -/
theorem saturationLimit_pos {α β k M r ℓ : ℝ} (ha : 0 < α) (hb : 0 < β)
    (hk : 0 < k) (hM : 0 ≤ M) (hr : 0 < r) (hℓ : 0 < ℓ) :
    0 < saturationLimit α β k M r ℓ := by
  have hB : 0 < B r (saturatingSkill M ℓ) k := by
    refine B_pos ?_ ?_ hk
    · intro t ht
      have h1 := Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hℓ.le) ht)
      exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hM (sub_nonneg.mpr h1))
    · intro s _ t _ hst
      have h1 := Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left hst (neg_nonpos.mpr hℓ.le))
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub le_rfl h1) hM)
  rw [saturationLimit_ratio _ _ _ _ hM hr]
  positivity

/-- Strict loss relative to fixed skill for every M > 0, at both rate regimes. -/
theorem saturationLimit_lt_static {α β k M r : ℝ} (ha : 0 < α) (hb : 0 < β)
    (hk : 0 < k) (hM : 0 < M) (hr : 0 < r) (ℓ : ℝ) :
    saturationLimit α β k M r ℓ < β / α * (1 - Real.exp (-r*k)) := by
  exact mul_lt_mul_of_pos_left (sub_lt_self _
    (mul_pos (by positivity) (saturationKernel_pos r ℓ hk))) (div_pos hb ha)

/-- Even the logarithmic learning example at the end of §4 loses its floor. -/
theorem logarithmic_share_tendsto_zero {A₀ r : ℝ} (hA : 0 < A₀) (n α β k : ℝ)
    (hr : 0 < r) :
    Tendsto (skillRatio A₀ n r α β 0 (fun t => 1 + Real.log (1+t)) k) atTop (𝓝 0) := by
  refine skill_ratio_unbounded hA n α β hr k ?_ ?_ ?_
  · intro t ht
    exact add_pos_of_pos_of_nonneg zero_lt_one (Real.log_nonneg (le_add_of_nonneg_right ht))
  · intro s hs t _ hst
    have hp : 0 < 1 + s := add_pos_of_pos_of_nonneg zero_lt_one hs
    exact add_le_add le_rfl (Real.log_le_log hp (add_le_add le_rfl hst))
  · apply not_bddAbove_iff.mpr
    intro x
    refine ⟨_, ⟨Real.exp x, (Real.exp_pos x).le, rfl⟩, ?_⟩
    have h := Real.log_le_log (Real.exp_pos x) (le_add_of_nonneg_left zero_le_one)
    rw [Real.log_exp] at h
    exact lt_of_le_of_lt h (lt_add_of_pos_left _ zero_lt_one)

end DeepSleep.RealModel
