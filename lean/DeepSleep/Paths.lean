module

public import DeepSleep.ControlDefs

@[expose] public section

/-!
# Admissible controls and cumulative training

The control may change on a null set without changing any cumulative level or total
production. An initial training block of duration τ reaches level τ and stays there.
-/

noncomputable section
open MeasureTheory Set Filter

namespace DeepSleep.RealModel

variable {x τ : ℝ} {h g : ℝ → ℝ}

private theorem admissible_on (hh : Admissible x h) : IntegrableOn h (Icc 0 x) volume := by
  have hi : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Icc 0 x)) :=
    integrableOn_const isCompact_Icc.measure_lt_top.ne
  apply hi.mono' hh.1
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (hh.2 t ht).1]
  exact (hh.2 t ht).2

theorem Admissible.integrable (hh : Admissible x h) (hx : 0 < x) :
    IntervalIntegrable h volume 0 x :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hx.le).mpr (admissible_on hh)

theorem block_admissible (x τ : ℝ) : Admissible x (block τ) := by
  have hm : Measurable (block τ) := by
    unfold block
    exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
      measurable_const measurable_const
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  intro t _
  unfold block
  split <;> simp

theorem H_bounds (hh : Admissible x h) {t : ℝ} (ht : t ∈ Icc 0 x) :
    H h t ∈ Icc 0 t := by
  have sub : Icc 0 t ⊆ Icc 0 x := Icc_subset_Icc_right ht.2
  have hi : IntervalIntegrable h volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr ((admissible_on hh).mono_set sub)
  constructor
  · exact intervalIntegral.integral_nonneg ht.1 fun v hv => (hh.2 v (sub hv)).1
  calc
    H h t ≤ ∫ _ in (0 : ℝ)..t, (1 : ℝ) :=
      intervalIntegral.integral_mono_on ht.1 hi intervalIntegrable_const
        fun v hv => (hh.2 v (sub hv)).2
    _ = t := by simp

theorem H_block_before {t : ℝ} (ht : 0 ≤ t) (he : t ≤ τ) : H (block τ) t = t := by
  calc
    H (block τ) t = ∫ _ in (0 : ℝ)..t, (1 : ℝ) := by
      apply intervalIntegral.integral_congr_Ioo_of_le ht
      intro v hv
      simp [block, hv.2.trans_le he]
    _ = t := by simp

theorem H_block (hx : 0 < x) (hτ : 0 ≤ τ) (hτx : τ ≤ x) : H (block τ) x = τ := by
  have hi := (block_admissible x τ).integrable hx
  have hl : IntervalIntegrable (block τ) volume 0 τ := by
    apply hi.mono_set
    rw [uIcc_of_le hτ, uIcc_of_le hx.le]
    exact Icc_subset_Icc_right hτx
  have hr : IntervalIntegrable (block τ) volume τ x := by
    apply hi.mono_set
    rw [uIcc_of_le hτx, uIcc_of_le hx.le]
    exact Icc_subset_Icc_left hτ
  have hzero : (∫ v in τ..x, block τ v) = ∫ _ in τ..x, (0 : ℝ) := by
    apply intervalIntegral.integral_congr_Ioo_of_le hτx
    intro v hv
    simp [block, not_lt.mpr hv.1.le]
  unfold H
  rw [← intervalIntegral.integral_add_adjacent_intervals hl hr, hzero,
    intervalIntegral.integral_zero, add_zero]
  exact H_block_before hτ le_rfl

theorem J_congr (hx : 0 < x) (he : h =ᵐ[volume.restrict (Icc 0 x)] g)
    (r a b : ℝ) : J x r a b h = J x r a b g := by
  have he' : ∀ᵐ v ∂volume, v ∈ Icc 0 x → h v = g v := ae_imp_of_ae_restrict he
  have hH : ∀ t ∈ Icc (0 : ℝ) x, H h t = H g t := by
    intro t ht
    apply intervalIntegral.integral_congr_ae
    filter_upwards [he'] with v hv hv'
    have hvt := uIoc_subset_uIcc hv'
    rw [uIcc_of_le ht.1] at hvt
    exact hv ⟨hvt.1, hvt.2.trans ht.2⟩
  unfold J
  apply intervalIntegral.integral_congr_ae
  filter_upwards [he'] with t ht ht'
  have htx := uIoc_subset_uIcc ht'
  rw [uIcc_of_le hx.le] at htx
  rw [ht htx, hH t htx]

end DeepSleep.RealModel
