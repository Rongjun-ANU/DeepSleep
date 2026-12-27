module

public import DeepSleep.ControlIntegrals
public import DeepSleep.Paths
public import DeepSleep.Training

@[expose] public section

/-! Theorem 5.2 in clock time. Compare each unit of training with its earliest
feasible date. Equality determines the policy almost everywhere. -/

open MeasureTheory Set Filter
noncomputable section
namespace DeepSleep.RealModel

variable {x r a b τ : ℝ} {h : ℝ → ℝ}

def reward (x r a b y : ℝ) := max (E.F x r a b y y) 0

theorem continuous_reward (x r a b : ℝ) : Continuous (reward x r a b) := by
  have hw := continuous_window r
  unfold reward Exponential.F
  simp only [E_exp]
  fun_prop

theorem reward_pos (hc : E.Crossing x r a b τ) {y : ℝ} (hy : 0 ≤ y) (hyτ : y < τ) :
    0 < E.F x r a b y y := by
  rw [E.F_diagonal]
  exact mul_pos (E.pos _) ((hc.2.2 y hy (hyτ.trans hc.2.1).le).1 hyτ)

theorem reward_zero (hc : E.Crossing x r a b τ) {y : ℝ} (hy : τ ≤ y) (hyx : y ≤ x) :
    reward x r a b y = 0 := by
  have hm := hc.2.2 y (hc.1.trans hy) hyx
  unfold reward
  apply max_eq_right
  rw [E.F_diagonal]
  apply mul_nonpos_of_nonneg_of_nonpos (E.pos _).le
  rcases hy.eq_or_lt with h | h
  · exact hm.2.2 h.symm
  · exact (hm.2.1 h).le

theorem gain_bound (ha : 0 ≤ a) (hb : 0 ≤ b) (hh : Admissible x h)
    {t : ℝ} (ht : t ∈ Icc 0 x) :
    h t * E.F x r a b t (H h t) ≤ h t * reward x r a b (H h t) := by
  apply mul_le_mul_of_nonneg_left _ (hh.2 t ht).1
  have hy := H_bounds hh ht
  rcases hy.2.eq_or_lt with he | hl
  · rw [he]
    exact le_max_left _ _
  · rcases le_total 0 (E.F x r a b t (H h t)) with hp | hn
    · exact (E.earlier_training ha hb hy.1 hl ht.2 hp).le.trans (le_max_left _ _)
    · exact hn.trans (le_max_right _ _)

theorem block_gain (hx : 0 < x) (hc : E.Crossing x r a b τ) :
    J x r a b (block τ) - J x r a b 0 = ∫ t in (0:ℝ)..τ, reward x r a b t := by
  have hi := (block_admissible x τ).integrable hx
  rw [gain_eq hi]
  have hl := level_eq hi (continuous_reward x r a b)
  rw [H_block hx hc.1 hc.2.1.le] at hl
  rw [← hl]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hx.le]
  intro t ht
  dsimp
  by_cases hl : t < τ
  · rw [H_block_before ht.1 hl.le]
    unfold reward
    rw [max_eq_left (reward_pos hc ht.1 hl).le]
  · simp [block, hl]

theorem reward_total (hc : E.Crossing x r a b τ) {l : ℝ} (hl : l ∈ Icc 0 x) :
    (∫ t in (0:ℝ)..l, reward x r a b t) ≤ ∫ t in (0:ℝ)..τ, reward x r a b t := by
  have hi (p q : ℝ) : IntervalIntegrable (reward x r a b) volume p q :=
    (continuous_reward x r a b).intervalIntegrable _ _
  rcases le_total l τ with h | h
  · exact intervalIntegral.integral_mono_interval le_rfl hl.1 h
      (Eventually.of_forall fun _ => le_max_right _ _) (hi 0 τ)
  · have hz : (∫ t in τ..l, reward x r a b t) = 0 := by
      have hz' : (∫ t in τ..l, reward x r a b t) = ∫ _ in τ..l, (0:ℝ) := by
        apply intervalIntegral.integral_congr_Ioo_of_le h
        exact fun _ ht => reward_zero hc ht.1.le (ht.2.le.trans hl.2)
      simpa using hz'
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 τ) (hi τ l), hz, add_zero]

theorem reward_strict (hc : E.Crossing x r a b τ) {l : ℝ} (hl : 0 ≤ l) (hlt : l < τ) :
    (∫ t in (0:ℝ)..l, reward x r a b t) < ∫ t in (0:ℝ)..τ, reward x r a b t := by
  have hi (p q : ℝ) : IntervalIntegrable (reward x r a b) volume p q :=
    (continuous_reward x r a b).intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 l) (hi l τ)]
  apply lt_add_of_pos_right
  exact intervalIntegral.integral_pos hlt (continuous_reward x r a b).continuousOn
    (fun _ _ => le_max_right _ _) ⟨l, ⟨le_rfl, hlt.le⟩, (reward_pos hc hl hlt).trans_le (le_max_left _ _)⟩

/-- Equality with positive training forces both conditions in the paper at that time. -/
theorem training_equality (ha : 0 ≤ a) (hb : 0 ≤ b) (hh : Admissible x h)
    {t : ℝ} (ht : t ∈ Icc 0 x)
    (he : h t * E.F x r a b t (H h t) = h t * reward x r a b (H h t))
    (hp : 0 < h t) : H h t = t ∧ 0 ≤ E.F x r a b t t := by
  have eq := mul_left_cancel₀ hp.ne' he
  have hf : 0 ≤ E.F x r a b t (H h t) := eq.symm ▸ (show 0 ≤ reward x r a b (H h t) from le_max_right _ _)
  have hy := H_bounds hh ht
  rcases hy.2.eq_or_lt with hs | hs
  · exact ⟨hs, by rwa [hs] at hf⟩
  · have less := E.earlier_training ha hb hy.1 hs ht.2 hf
    exact (less.not_ge (eq.symm ▸ (show E.F x r a b (H h t) (H h t) ≤
      reward x r a b (H h t) from le_max_left _ _))).elim

/-- The two equality conditions exclude late training. -/
theorem training_support (hc : E.Crossing x r a b τ)
    (hh : Admissible x h) {t : ℝ} (ht : t ∈ Icc 0 x) (hne : t ≠ τ)
    (he : 0 < h t → H h t = t ∧ 0 ≤ E.F x r a b t t) :
    h t ≤ block τ t := by
  rcases lt_or_gt_of_ne hne with hl | hl
  · simpa [block, hl] using (hh.2 t ht).2
  rw [block, ite_eq_right hl.not_gt]
  by_contra! hp
  have hf := (he hp).2
  rw [E.F_diagonal] at hf
  exact (mul_neg_of_pos_of_neg (E.pos _) ((hc.2.2 t ht.1 ht.2).2.1 hl)).not_ge hf

theorem cont_H (hi : IntervalIntegrable h volume 0 x) :
    ContinuousOn (H h) (uIcc 0 x) :=
  intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc

/-- Integrate the comparison, retaining its equality condition. -/
theorem gain_certificate (hx : 0 < x) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : E.Crossing x r a b τ) (hh : Admissible x h) :
    J x r a b h - J x r a b 0 ≤ (∫ y in (0:ℝ)..H h x, reward x r a b y) ∧
    (J x r a b h - J x r a b 0 = (∫ y in (0:ℝ)..H h x, reward x r a b y) →
      (h ≤ᵐ[volume.restrict (Ioc 0 x)] block τ) ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 x), 0 < h t → H h t = t ∧ 0 ≤ E.F x r a b t t) := by
  have hi := hh.integrable hx
  have hw := continuous_window r
  have ht := cont_H hi
  have hf : IntervalIntegrable (fun t => h t * E.F x r a b t (H h t)) volume 0 x := by
    apply hi.mul_continuousOn
    unfold Exponential.F
    simp only [E_exp]
    fun_prop
  have hg : IntervalIntegrable (fun t => h t * reward x r a b (H h t)) volume 0 x :=
    hi.mul_continuousOn ((continuous_reward x r a b).comp_continuousOn ht)
  have he : (fun t => h t * E.F x r a b t (H h t)) ≤ᵐ[volume.restrict (Ioc 0 x)]
      (fun t => h t * reward x r a b (H h t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht'
    exact gain_bound ha hb hh ⟨ht'.1.le, ht'.2⟩
  rw [gain_eq hi, ← level_eq hi (continuous_reward x r a b),
    intervalIntegral.integral_of_le hx.le, intervalIntegral.integral_of_le hx.le]
  refine ⟨integral_mono_ae hf.1 hg.1 he, fun eq => ?_⟩
  have hae := (integral_eq_iff_of_ae_le hf.1 hg.1 he).mp eq
  have heq : ∀ᵐ t ∂volume.restrict (Ioc 0 x), 0 < h t → H h t = t ∧ 0 ≤ E.F x r a b t t := by
    filter_upwards [hae, ae_restrict_mem measurableSet_Ioc] with t ht' ht''
    exact training_equality ha hb hh ⟨ht''.1.le, ht''.2⟩ ht'
  refine ⟨?_, by rwa [← restrict_Ioc_eq_restrict_Icc]⟩
  filter_upwards [heq, ae_restrict_mem measurableSet_Ioc, Measure.ae_ne _ τ] with t ht' ht'' hne
  exact training_support hc hh ⟨ht''.1.le, ht''.2⟩ hne ht'

theorem block_optimal (hx : 0 < x) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : E.Crossing x r a b τ) (hh : Admissible x h) :
    J x r a b h ≤ J x r a b (block τ) ∧
    (J x r a b h = J x r a b (block τ) ↔ h =ᵐ[volume.restrict (Icc 0 x)] block τ) := by
  have hy := H_bounds hh (t := x) ⟨hx.le, le_rfl⟩
  obtain ⟨hi,he⟩ := gain_certificate hx ha hb hc hh
  have hs := block_gain hx hc
  have ht := reward_total hc hy
  refine ⟨by linarith, ?_, fun hEq => J_congr hx hEq r a b⟩
  intro hJ
  have hl := (he (by linarith)).1
  have htau : τ ≤ H h x := by
    by_contra! hlt
    have hh' := reward_strict hc hy.1 hlt
    linarith
  have h₁ := (hh.integrable hx).1
  have h₂ := ((block_admissible x τ).integrable hx).1
  rw [← restrict_Ioc_eq_restrict_Icc]
  apply (integral_eq_iff_of_ae_le h₁ h₂ hl).mp
  refine le_antisymm (integral_mono_ae h₁ h₂ hl) ?_
  have hH : H (block τ) x ≤ H h x := (H_block hx hc.1 hc.2.1.le).le.trans htau
  simpa only [H, intervalIntegral.integral_of_le hx.le] using hH

/-- End-to-end optimization over training fractions, with equality exactly up to
a Lebesgue-null set of clock times. Annual slopes are per unit of initial skill. -/
theorem allocation_theorem {u₀ : ℝ} (hu : 0 < u₀)
    (hx : 0 < x) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ τ ∈ Ico (0:ℝ) x, Admissible x (block τ) ∧
      (0 < τ ↔ (1 / (∫ v in (0:ℝ)..x, Real.exp (r*v))) < a - b) ∧
      (0 < τ → (a-b) * (∫ v in (0:ℝ)..x-τ, Real.exp (r*v)) = 1 + a*τ ∧
        τ = E.jointRoot W x r a b) ∧
      ∀ h, Admissible x h →
        u₀ * J x r a b h ≤ u₀ * J x r a b (block τ) ∧
        (u₀ * J x r a b h = u₀ * J x r a b (block τ) ↔
          h =ᵐ[volume.restrict (Icc 0 x)] block τ) := by
  obtain ⟨τ,hc,hiff,hform⟩ := E.joint_switch (r := r) hx ha hb (fun _ _ => W_law)
  refine ⟨τ, ⟨hc.1, hc.2.1⟩, block_admissible _ _, ?_, ?_, ?_⟩
  · rw [integral_exp]
    exact hiff
  · intro hp
    rw [integral_exp]
    refine ⟨?_, hform hp⟩
    have hcrit : 0 < E.critical x r := one_div_pos.mpr (E.window_pos r hx)
    have hd := sub_pos.mp (hcrit.trans (hiff.mp hp))
    rw [hform hp]
    exact E.joint_equation x r (fun _ => W_law) hb hd
  · intro h hh
    obtain ⟨ho,he⟩ := block_optimal hx ha hb hc hh
    exact ⟨mul_le_mul_of_nonneg_left ho hu.le, ⟨fun eq => he.mp (mul_left_cancel₀ hu.ne' eq), fun eq => congrArg (u₀ * ·) (he.mpr eq)⟩⟩

end DeepSleep.RealModel
