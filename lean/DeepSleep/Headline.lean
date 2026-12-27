module

public import DeepSleep.Output
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Convert

@[expose] public section

/-! The two actual integrals in (1), monotonicity, the limit in (2),
and rational rounding certificates for the marked points in Figure 1. -/

noncomputable section
open Filter Set
open scoped Topology
namespace DeepSleep.RealModel

theorem final_year_share (n : ℝ) {m : ℕ} (hm : 2 ≤ m) :
    let z := (∫ t in (n + m - 1)..(n + m), Real.exp t) / (∫ t in n..(n + m), Real.exp t)
    z = 𝒮 m ∧ (6321:ℝ) / 10000 < 1 - Real.exp (-1) ∧ 1 - Real.exp (-1) < z ∧ z < 1 := by
  have hx : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  simpa only [output, add_sub_cancel_right, one_mul] using
    deepsleep_theorem zero_lt_one hx zero_lt_one n

theorem S_strictAnti : StrictAntiOn E.S (Ioi 0) := by
  intro x hx y hy h
  rw [E.S_eq_share hx, E.S_eq_share hy]
  exact E.share_decreases hx h zero_lt_one 1

theorem S_tendsto : Tendsto E.S atTop (𝓝 (1 - Real.exp (-1))) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [eventually_gt_atTop ((1 - E.exp (-1)) / ε)] with x hx
  obtain ⟨lo, hi⟩ := E.S_limit he hx
  simp only [E_exp] at lo hi
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr lo)]
  exact sub_lt_iff_lt_add'.mpr hi

/-- Enclose the ratio directly, using outward rational bounds on exp(-1). -/
private theorem enclose (m : ℕ) (hm : 0 < m) (l u : ℝ) (hl : 0 < l) (hu : 0 < u)
    (h₁ : l * (1 - (0.36787944:ℝ)^m) < 1 - 0.36787945)
    (h₂ : 1 - 0.36787944 < u * (1 - (0.36787945:ℝ)^m)) :
    l < E.S m ∧ E.S m < u := by
  have hlo : 0.36787944 < Real.exp (-1) := by
    rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos _)]
    exact Real.exp_one_lt_d9.trans (by norm_num)
  have hhi : Real.exp (-1) < 0.36787945 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    exact lt_trans (by norm_num) Real.exp_one_gt_d9
  have hp : 0 < 1 - Real.exp (-(m:ℝ)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by exact_mod_cast hm)))
  rw [Exponential.S, E_exp, E_exp, lt_div_iff₀ hp, div_lt_iff₀ hp,
    show -(m:ℝ) = (m:ℝ) * (-1) by ring, Real.exp_natCast_mul]
  constructor
  · exact lt_trans (lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (pow_le_pow_left₀ (by norm_num) hlo.le m) 1) hl.le) h₁)
      (sub_lt_sub_left hhi _)
  · exact lt_trans (sub_lt_sub_left hlo _) (lt_of_lt_of_le h₂
      (mul_le_mul_of_nonneg_left
        (sub_le_sub_left (pow_le_pow_left₀ (Real.exp_pos _).le hhi.le m) 1) hu.le))

/-- Shares of 73.11%, 66.52%, 64.39% and 63.64% rounded to 0.01 percentage point. -/
theorem table_shares :
    (0.73105 < E.S 2 ∧ E.S 2 < 0.73115) ∧
    (0.66515 < E.S 3 ∧ E.S 3 < 0.66525) ∧
    (0.64385 < E.S 4 ∧ E.S 4 < 0.64395) ∧
    (0.63635 < E.S 5 ∧ E.S 5 < 0.63645) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · convert enclose 2 (by decide) 0.73105 0.73115 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) using 2
  · convert enclose 3 (by decide) 0.66515 0.66525 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) using 2
  · convert enclose 4 (by decide) 0.64385 0.64395 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) using 2
  · convert enclose 5 (by decide) 0.63635 0.63645 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) using 2

end DeepSleep.RealModel
