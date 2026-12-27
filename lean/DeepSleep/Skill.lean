module

public import DeepSleep.Base

@[expose] public section

/-!
# Human skill and the limiting share (Theorem 4.2)

A positive skill profile need only be monotone on nonnegative active time.
Integrability follows even if the profile has jumps. We bound the last
part of a weighted integral using skill already attained, then use the real
supremum to identify the finite limit or prove divergence to infinity.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace DeepSleep.RealModel

/-- Output on the last L years of a horizon x. Time t runs from entry.
The factor involving δ is the multiplicative penalty for inactivity. -/
def skillOutput (A₀ n x r α δ : ℝ) (u : ℝ → ℝ) (L : ℝ) : ℝ :=
  ∫ t in (x - L)..x, α * Real.exp (-δ * (x - L)) * u (t - (x - L)) *
    (A₀ * Real.exp (r * (n + t)))

/-- Integrability of the actual output stream on its active interval. -/
theorem skillOutput_integrable {u : ℝ → ℝ} (hm : MonotoneOn u (Ici 0))
    (A₀ n x r α δ : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    IntervalIntegrable (fun t => α * Real.exp (-δ * (x - L)) * u (t - (x - L)) *
      (A₀ * Real.exp (r * (n + t)))) volume (x - L) x := by
  have hmono : MonotoneOn (fun t => u (t - (x - L))) (uIcc (x - L) x) := by
    rw [uIcc_of_le (sub_le_self x hL)]
    intro v hv t ht hvt
    exact hm (sub_nonneg.mpr hv.1) (sub_nonneg.mpr ht.1) (by linarith)
  exact (hmono.intervalIntegrable.const_mul _).mul_continuousOn (by fun_prop)

/-- Pull out the common terminal technology and change variables to v = x - t. -/
theorem skillOutput_eq (A₀ n x r α δ : ℝ) (u : ℝ → ℝ) (L : ℝ) :
    skillOutput A₀ n x r α δ u L =
      α * Real.exp (-δ * (x - L)) * (A₀ * Real.exp (r * (n + x))) * B r u L := by
  let f (t : ℝ) :=
    α * Real.exp (-δ * (x - L)) * u (t - (x - L)) * (A₀ * Real.exp (r * (n + t)))
  have hv := intervalIntegral.integral_comp_sub_left (a := 0) (b := L) f x
  rw [sub_zero] at hv
  change (∫ t in (x - L)..x, f t) = _
  rw [← hv, B, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro v _
  dsimp [f]
  rw [show x - v - (x - L) = L - v by ring,
      show r * (n + (x - v)) = r * (n + x) + -r * v by ring, Real.exp_add]
  ring

variable {u : ℝ → ℝ} {r x k v t y : ℝ}

/-- A time-reversed monotone skill profile is antitone on each relevant subinterval. -/
theorem B_integrable (r : ℝ) (hm : MonotoneOn u (Ici 0)) (hv : 0 ≤ v) (hvx : v ≤ x) :
    IntervalIntegrable (fun y => Real.exp (-r * y) * u (x - y)) volume 0 v := by
  have hanti : AntitoneOn (fun y => u (x - y)) (uIcc 0 v) := by
    rw [uIcc_of_le hv]
    intro p hp q hq hpq
    exact hm (sub_nonneg.mpr (hq.2.trans hvx)) (sub_nonneg.mpr (hp.2.trans hvx))
      (by linarith)
  exact hanti.intervalIntegrable.continuousOn_mul (by fun_prop)

private theorem B_restrict (r : ℝ) (hu : ∀ t, 0 ≤ t → 0 < u t)
    (hm : MonotoneOn u (Ici 0)) (hv : 0 ≤ v) (hvx : v ≤ x) :
    (∫ y in (0 : ℝ)..v, Real.exp (-r * y) * u (x - y)) ≤ B r u x := by
  apply intervalIntegral.integral_mono_interval le_rfl hv hvx _
    (B_integrable r hm (hv.trans hvx) le_rfl)
  apply (ae_restrict_iff' measurableSet_Ioc).2
  exact ae_of_all _ fun y hy => (mul_pos (Real.exp_pos _) (hu _ (sub_nonneg.mpr hy.2))).le

theorem B_mono (r : ℝ) (hu : ∀ t, 0 ≤ t → 0 < u t)
    (hm : MonotoneOn u (Ici 0)) : MonotoneOn (B r u) (Ici 0) := by
  intro v hv x _ hvx
  refine le_trans ?_ (B_restrict r hu hm hv hvx)
  refine intervalIntegral.integral_mono_on hv (B_integrable r hm hv le_rfl)
    (B_integrable r hm hv hvx) ?_
  intro y hy
  exact mul_le_mul_of_nonneg_left
    (hm (sub_nonneg.mpr hy.2) (sub_nonneg.mpr (hy.2.trans hvx)) (by linarith))
    (Real.exp_pos _).le

private theorem B_keep_tail (r : ℝ) (hu : ∀ t, 0 ≤ t → 0 < u t)
    (hm : MonotoneOn u (Ici 0)) (ht : 0 ≤ t) (hv : 0 ≤ v) (hx : t + v ≤ x) :
    (∫ y in (0 : ℝ)..v, Real.exp (-r * y)) * u t ≤ B r u x := by
  have hvx : v ≤ x := by linarith
  rw [← intervalIntegral.integral_mul_const]
  refine le_trans ?_ (B_restrict r hu hm hv hvx)
  refine intervalIntegral.integral_mono_on hv (Continuous.intervalIntegrable (by fun_prop) _ _)
    (B_integrable r hm hv hvx) ?_
  intro y hy
  exact mul_le_mul_of_nonneg_left
    (hm ht (sub_nonneg.mpr (hy.2.trans hvx)) (by linarith [hy.2]))
    (Real.exp_pos _).le

theorem B_pos (hu : ∀ t, 0 ≤ t → 0 < u t)
    (hm : MonotoneOn u (Ici 0)) (hx : 0 < x) : 0 < B r u x := by
  have h : 0 < ∫ y in (0 : ℝ)..x, Real.exp (-r * y) :=
    intervalIntegral.integral_pos hx (by fun_prop) (fun y _ => (Real.exp_pos _).le)
      ⟨0, ⟨le_rfl, hx.le⟩, Real.exp_pos _⟩
  exact (mul_pos h (hu 0 le_rfl)).trans_le
    (B_keep_tail r hu hm le_rfl hx.le (by simp))

private theorem weighted_mass (r v : ℝ) :
    r * (∫ y in (0 : ℝ)..v, Real.exp (-r * y)) = 1 - Real.exp (-r * v) := by
  rw [integral_exp]
  have h := E.window_mul (-r) v
  rw [E_exp] at h
  linarith

/-- The two integral estimates needed in the algebraic convergence argument.
The upper estimate uses the terminal skill. The lower estimate only counts
the last v units of time, using the skill attained by time t. -/
theorem B_estimates (hr : 0 < r) (hu : ∀ t, 0 ≤ t → 0 < u t)
    (hm : MonotoneOn u (Ici 0)) : E.SkillBounds r u (B r u) := by
  refine ⟨hr, hu, fun _ hx => B_pos hu hm hx, ?_, ?_⟩
  · intro x hx
    have h : B r u x ≤ (∫ y in (0 : ℝ)..x, Real.exp (-r * y)) * u x := by
      rw [← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_mono_on hx.le (B_integrable r hm hx.le le_rfl)
        (Continuous.intervalIntegrable (by fun_prop) _ _) ?_
      intro y hy
      exact mul_le_mul_of_nonneg_left
        (hm (sub_nonneg.mpr hy.2) hx.le (sub_le_self _ hy.1)) (Real.exp_pos _).le
    have h' := mul_le_mul_of_nonneg_left h hr.le
    rw [← mul_assoc, weighted_mass] at h'
    exact h'.trans (mul_le_of_le_one_left (hu x hx.le).le (sub_le_self _ (Real.exp_pos _).le))
  · intro t v x ht hv hx
    have h := mul_le_mul_of_nonneg_left (B_keep_tail r hu hm ht hv.le hx) hr.le
    rw [← mul_assoc, weighted_mass] at h
    rw [E_exp]
    exact h

theorem skill_tendsto_of_isLUB {U : ℝ} (hm : MonotoneOn u (Ici 0))
    (hU : IsLUB (u '' Ici 0) U) : Tendsto u atTop (𝓝 U) := by
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro d hd
    obtain ⟨_, ⟨t, ht, rfl⟩, h, _⟩ := hU.exists_between hd
    exact (eventually_ge_atTop t).mono fun x hx =>
      h.trans_le (hm ht (le_trans ht hx) hx)
  · intro d hd
    exact (eventually_ge_atTop 0).mono fun x hx =>
      (hU.1 ⟨x, hx, rfl⟩).trans_lt hd

theorem skill_tendsto_of_unbounded (hm : MonotoneOn u (Ici 0))
    (hU : ¬BddAbove (u '' Ici 0)) : Tendsto u atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun d => ?_
  obtain ⟨_, ⟨t, ht, rfl⟩, h⟩ := not_bddAbove_iff.mp hU d
  exact ⟨t, fun x hx => h.le.trans (hm ht (le_trans ht hx) hx)⟩

/-- For a bounded skill curve, the weighted skill integral tends to U/r. -/
theorem B_tendsto_bounded {U : ℝ} (hr : 0 < r) (hu : ∀ t, 0 ≤ t → 0 < u t)
    (hm : MonotoneOn u (Ici 0)) (hU : IsLUB (u '' Ici 0) U) :
    Tendsto (B r u) atTop (𝓝 (U / r)) := by
  have hb := B_estimates hr hu hm
  have h : Tendsto (fun x => r * B r u x) atTop (𝓝 U) := by
    refine tendsto_order.mpr ⟨?_, ?_⟩
    · intro d hd
      obtain ⟨_, ⟨t, ht, rfl⟩, h, _⟩ := hU.exists_between hd
      obtain ⟨X, _, hX⟩ := E.skill_eventual hb ht h
      exact (eventually_ge_atTop X).mono hX
    · intro d hd
      refine (eventually_gt_atTop (0 : ℝ)).mono ?_
      intro x hx
      exact (hb.upper x hx).trans_lt
        ((hU.1 (mem_image_of_mem u (show x ∈ Ici 0 from hx.le))).trans_lt hd)
  simpa only [mul_div_cancel_left₀ _ hr.ne'] using h.div_const r

/-- Unbounded skill drives the weighted denominator to infinity. -/
theorem B_tendsto_unbounded (hr : 0 < r) (hu : ∀ t, 0 ≤ t → 0 < u t)
    (hm : MonotoneOn u (Ici 0)) (hU : ¬BddAbove (u '' Ici 0)) :
    Tendsto (B r u) atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun d => ?_
  obtain ⟨_, ⟨t, ht, rfl⟩, h⟩ := not_bddAbove_iff.mp hU (r * d)
  obtain ⟨X, _, hX⟩ := E.skill_eventual (B_estimates hr hu hm) ht h
  exact ⟨X, fun x hx => le_of_mul_le_mul_left (hX x hx).le hr⟩

/-- The sleeper works the final k years. The comparison researcher works
from entry, earning the same skill profile after equal amounts of work. -/
def skillRatio (A₀ n r α β δ : ℝ) (u : ℝ → ℝ) (k x : ℝ) : ℝ :=
  skillOutput A₀ n x r β δ u k / skillOutput A₀ n x r α 0 u x

variable {A₀ α β δ U : ℝ}

theorem skill_ratio_eq (hA : 0 < A₀) (n r α β δ : ℝ) (u : ℝ → ℝ) (k x : ℝ) :
    skillRatio A₀ n r α β δ u k x =
      (β / α * Real.exp (-δ * (x - k))) * B r u k / B r u x := by
  have h : A₀ * Real.exp (r * (n + x)) ≠ 0 :=
    (mul_pos hA (Real.exp_pos _)).ne'
  rw [skillRatio, skillOutput_eq, skillOutput_eq, neg_zero, zero_mul, Real.exp_zero,
    mul_one]
  let c := A₀ * Real.exp (r * (n + x))
  calc
    _ = (β * Real.exp (-δ * (x - k)) * B r u k * c) / (α * B r u x * c) := by
      dsimp [c]
      congr 1 <;> ring
    _ = _ := by
      rw [mul_div_mul_right _ _ h, div_eq_mul_inv, mul_inv_rev, div_eq_mul_inv, div_eq_mul_inv]
      ring

theorem skill_ratio_no_decay (hA : 0 < A₀) (n r α β : ℝ) (u : ℝ → ℝ) (k x : ℝ) :
    skillRatio A₀ n r α β 0 u k x = β / α * B r u k / B r u x := by
  rw [skill_ratio_eq hA, neg_zero, zero_mul, Real.exp_zero, mul_one]

theorem skill_ratio_bounded (hA : 0 < A₀) (n α β : ℝ) (hr : 0 < r) (k : ℝ)
    (hu : ∀ t, 0 ≤ t → 0 < u t) (hm : MonotoneOn u (Ici 0)) (hU : IsLUB (u '' Ici 0) U) :
    Tendsto (skillRatio A₀ n r α β 0 u k) atTop (𝓝 (β / α * r * B r u k / U)) := by
  have hu0 : 0 < U := (hu 0 le_rfl).trans_le (hU.1 ⟨0, self_mem_Ici, rfl⟩)
  have h := (tendsto_const_nhds (x := β / α * B r u k)).div
    (B_tendsto_bounded hr hu hm hU) (div_pos hu0 hr).ne'
  rw [show β / α * B r u k / (U / r) = β / α * r * B r u k / U by
    rw [div_div_eq_mul_div]; ring] at h
  exact h.congr fun x => (skill_ratio_no_decay hA n r α β u k x).symm

theorem skill_ratio_unbounded (hA : 0 < A₀) (n α β : ℝ) (hr : 0 < r) (k : ℝ)
    (hu : ∀ t, 0 ≤ t → 0 < u t) (hm : MonotoneOn u (Ici 0))
    (hU : ¬BddAbove (u '' Ici 0)) :
    Tendsto (skillRatio A₀ n r α β 0 u k) atTop (𝓝 0) := by
  have h := (tendsto_const_nhds (x := β / α * B r u k)).div_atTop
    (B_tendsto_unbounded hr hu hm hU)
  exact h.congr fun x => (skill_ratio_no_decay hA n r α β u k x).symm

/-- Theorem 4.2. A positive limiting ratio is equivalent to bounded skill,
with no regularity hypothesis beyond positive nondecreasing skill. -/
theorem bounded_skill_criterion (hA : 0 < A₀) (n : ℝ) (hr : 0 < r)
    (ha : 0 < α) (hb : 0 < β) (hk : 0 < k) (hu : ∀ t, 0 ≤ t → 0 < u t)
    (hm : MonotoneOn u (Ici 0)) :
    (∃ c : ℝ, 0 < c ∧ Tendsto (skillRatio A₀ n r α β 0 u k) atTop (𝓝 c)) ↔
      BddAbove (u '' Ici 0) := by
  constructor
  · rintro ⟨c, hc, hlim⟩
    by_contra h
    exact hc.ne' (tendsto_nhds_unique hlim (skill_ratio_unbounded hA n α β hr k hu hm h))
  · intro h
    let U := sSup (u '' Ici 0)
    have hU : IsLUB (u '' Ici 0) U := isLUB_csSup ⟨u 0, 0, self_mem_Ici, rfl⟩ h
    have hu0 : 0 < U := (hu 0 le_rfl).trans_le (hU.1 ⟨0, self_mem_Ici, rfl⟩)
    exact ⟨_, div_pos (mul_pos (mul_pos (div_pos hb ha) hr) (B_pos hu hm hk)) hu0,
      skill_ratio_bounded hA n α β hr k hu hm hU⟩

/-- Equivalently, the limiting share is positive precisely when the skill limit is finite. -/
theorem positive_share_iff_finite_skill_limit (hA : 0 < A₀) (n : ℝ) (hr : 0 < r)
    (ha : 0 < α) (hb : 0 < β) (hk : 0 < k) (hu : ∀ t, 0 ≤ t → 0 < u t)
    (hm : MonotoneOn u (Ici 0)) :
    (∃ c : ℝ, 0 < c ∧ Tendsto (skillRatio A₀ n r α β 0 u k) atTop (𝓝 c)) ↔
      ∃ U : ℝ, Tendsto u atTop (𝓝 U) := by
  rw [bounded_skill_criterion hA n hr ha hb hk hu hm]
  constructor
  · intro h
    exact ⟨_, skill_tendsto_of_isLUB hm (isLUB_csSup ⟨u 0, 0, self_mem_Ici, rfl⟩ h)⟩
  · rintro ⟨U, hU⟩
    refine ⟨U, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact ge_of_tendsto hU ((eventually_ge_atTop t).mono
      fun y hy => hm ht (le_trans ht hy) hy)

/-- Positive inactivity decay destroys the positive floor even if skill is bounded. -/
theorem skill_ratio_decay (hA : 0 < A₀) (n r : ℝ) (ha : 0 < α) (hb : 0 < β)
    (hδ : 0 < δ) (hk : 0 < k) (hu : ∀ t, 0 ≤ t → 0 < u t)
    (hm : MonotoneOn u (Ici 0)) :
    Tendsto (skillRatio A₀ n r α β δ u k) atTop (𝓝 0) := by
  have tshift : Tendsto (fun x : ℝ => x - k) atTop atTop :=
    tendsto_atTop_atTop.mpr fun d => ⟨d + k, fun _ hx => by linarith⟩
  have tdecay : Tendsto (fun x => Real.exp (-δ * (x - k))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (neg_neg_of_pos hδ)).mpr tshift)
  have hlim : Tendsto (fun x => β / α * Real.exp (-δ * (x - k))) atTop (𝓝 0) := by
    simpa only [mul_zero] using tdecay.const_mul (β / α)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · refine (eventually_ge_atTop k).mono fun x hx => ?_
    rw [skill_ratio_eq hA]
    exact (div_pos (mul_pos (mul_pos (div_pos hb ha) (Real.exp_pos _)) (B_pos hu hm hk))
      (B_pos hu hm (hk.trans_le hx))).le
  · refine (eventually_ge_atTop k).mono fun x hx => ?_
    rw [skill_ratio_eq hA, div_le_iff₀ (B_pos hu hm (hk.trans_le hx))]
    exact mul_le_mul_of_nonneg_left (B_mono r hu hm hk.le (hk.le.trans hx) hx)
      (mul_pos (div_pos hb ha) (Real.exp_pos _)).le

end DeepSleep.RealModel
