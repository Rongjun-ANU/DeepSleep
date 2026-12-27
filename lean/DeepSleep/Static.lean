module

public import DeepSleep.Base
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FunProp

@[expose] public section

/-! Real calculus for the static model and the transition at zero net growth. -/

noncomputable section
open Filter Set
open scoped Topology
namespace DeepSleep.RealModel

private theorem positiveFloor : 0 < 1 - Real.exp (-1) :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))

private theorem expDifference {x : ℝ} (hx : 0 < x) : 0 < Real.exp x - 1 :=
  sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)

private theorem S_form :
    E.S = fun x => (1 - Real.exp (-1)) * Real.exp x / (Real.exp x - 1) := by
  funext x
  simp only [Exponential.S, E_exp]
  rw [Real.exp_neg x, show 1 - (Real.exp x)⁻¹ = (Real.exp x - 1) / Real.exp x by
    field_simp [(Real.exp_pos x).ne'], div_div_eq_mul_div]

/-- Equation (3) gives the exact error for positive durations. -/
theorem S_gap {x : ℝ} (hx : 0 < x) :
    E.S x - (1 - Real.exp (-1)) = (1 - Real.exp (-1)) / (Real.exp x - 1) := by
  rw [S_form]
  have hn := (expDifference hx).ne'
  field_simp
  ring

theorem S_coth {x : ℝ} (hx : 0 < x) :
    E.S x = (1 - Real.exp (-1)) / 2 * (1 + Real.coth (x / 2)) := by
  have hn := (expDifference hx).ne'
  have ha : 0 < Real.exp (x / 2) - Real.exp (-(x / 2)) :=
    sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
  have hc : Real.coth (x / 2) = (Real.exp x + 1) / (Real.exp x - 1) := by
    rw [Real.coth_eq, div_eq_div_iff ha.ne' hn]
    have heq : Real.exp (-(x / 2)) * Real.exp x = Real.exp (x / 2) := by
      rw [← Real.exp_add, show -(x / 2) + x = x / 2 by ring]
    linarith only [heq]
  rw [S_form, hc]
  field_simp
  ring

/-- The pole is simple, with the stated nonzero leading coefficient. -/
theorem S_pole :
    Tendsto (fun x : ℝ => x * E.S x) (𝓝[≠] 0) (𝓝 (1 - Real.exp (-1))) ∧
      0 < 1 - Real.exp (-1) := by
  refine ⟨?_, positiveFloor⟩
  have hd : HasDerivAt (fun x : ℝ => 1 - Real.exp (-x)) 1 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).neg.exp).const_sub 1)
  have hl : Tendsto (fun x : ℝ => (1 - Real.exp (-x)) / x) (𝓝[≠] 0) (𝓝 1) := by
    apply hd.tendsto_slope.congr'
    filter_upwards with t
    simp [slope_def_field]
  have h := (tendsto_const_nhds (x := 1 - Real.exp (-1))).div hl one_ne_zero
  rw [div_one] at h
  apply h.congr'
  filter_upwards with x
  simp only [Pi.div_apply, Exponential.S, E_exp, div_div_eq_mul_div]
  ring

/-- Derivative and strict sign in (4). -/
theorem S_derivative {x : ℝ} (hx : 0 < x) :
    HasDerivAt E.S (-(1 - Real.exp (-1)) * Real.exp x / (Real.exp x - 1)^2) x ∧
      -(1 - Real.exp (-1)) * Real.exp x / (Real.exp x - 1)^2 < 0 := by
  have h := Real.hasDerivAt_exp x
  have hn := expDifference hx
  constructor
  · rw [S_form]
    have deriv := (h.const_mul (1 - Real.exp (-1))).fun_div (h.sub_const 1) hn.ne'
    apply deriv.congr_deriv
    ring
  · exact div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (neg_neg_of_pos positiveFloor) (Real.exp_pos x))
      (pow_pos hn 2)

/-- Arbitrary additive constant in the primitive in (4). -/
theorem S_primitive {x : ℝ} (hx : 0 < x) (c : ℝ) :
    HasDerivAt (fun z => (1 - Real.exp (-1)) * Real.log (Real.exp z - 1) + c)
      (E.S x) x := by
  have h := ((Real.hasDerivAt_exp x).sub_const 1).log (expDifference hx).ne'
  rw [S_form]
  apply ((h.const_mul (1 - Real.exp (-1))).add_const c).congr_deriv
  ring

theorem S_inverse {y : ℝ} (hy : 1 - Real.exp (-1) < y) :
    let x := Real.log (y / (y - (1 - Real.exp (-1))))
    0 < x ∧ E.S x = y ∧ ∀ z, 0 < z → E.S z = y → z = x := by
  let c := 1 - Real.exp (-1)
  have hc : 0 < c := positiveFloor
  have hy' : 0 < y - c := sub_pos.mpr hy
  have hy₁ : 1 < y / (y - c) := (one_lt_div hy').mpr (by linarith)
  have hp := Real.log_pos hy₁
  refine ⟨hp, ?_, ?_⟩
  · rw [S_form]
    dsimp only
    change c * Real.exp (Real.log (y / (y - c))) / _ = y
    rw [Real.exp_log (lt_trans zero_lt_one hy₁), div_eq_iff (sub_pos.mpr hy₁).ne']
    field_simp
    ring
  · intro z hz he
    rw [S_form] at he
    have he' : c * Real.exp z = y * (Real.exp z - 1) := (div_eq_iff (expDifference hz).ne').mp he
    have hf : y / (y - c) = Real.exp z := (div_eq_iff hy'.ne').mpr (by linarith only [he'])
    exact (congrArg Real.log hf).trans (Real.log_exp z) |>.symm

theorem S_extension {x : ℝ} (hx : 0 < x) (hx' : x < 1) : 1 < E.S x ∧ E.S 1 = 1 := by
  rw [E.S_eq_share hx, E.S_eq_share zero_lt_one, div_self (E.window_pos (-1) zero_lt_one).ne']
  exact ⟨(one_lt_div (E.window_pos _ hx)).mpr (E.window_mono _ hx'), rfl⟩

/-! ## Smooth finite horizons and the deadline limit -/

/-- The integral window, viewed as a function of the signed growth rate, is an
analytic divided difference. Its assigned value at zero is the derivative there. -/
theorem window_rate_analytic (x r : ℝ) : AnalyticAt ℝ (fun t => E.window t x) r := by
  let f : ℝ → ℝ := fun t => Real.exp (t * x)
  have heq : (fun t => E.window t x) = dslope f 0 := by
    funext t
    by_cases ht : t = 0
    · subst t
      have hd : HasDerivAt f x 0 := by
        simpa [f] using ((hasDerivAt_id' (0 : ℝ)).mul_const x).exp
      rw [dslope_same, hd.deriv]
      simp [Exponential.window]
    · rw [dslope_of_ne f ht, slope_def_field]
      simp [Exponential.window, ht, f]
  rw [heq]
  exact (show AnalyticAt ℝ f r by unfold f; fun_prop).dslope 0

/-- Equation (11) has no singularity at the Red Queen point for finite duration. -/
theorem finite_share_analytic {x : ℝ} (hx : 0 < x) (k r : ℝ) :
    AnalyticAt ℝ (fun s => E.window (-s) k / E.window (-s) x) r := by
  have h : AnalyticAt ℝ (fun s : ℝ => -s) r := by fun_prop
  exact ((window_rate_analytic k (-r)).comp h).div
    ((window_rate_analytic x (-r)).comp h) (E.window_pos (-r) hx).ne'

theorem zero_growth_limit {x : ℝ} (hx : 0 < x) (k : ℝ) :
    Tendsto (fun s => E.window (-s) k / E.window (-s) x) (𝓝 0) (𝓝 (k / x)) := by
  have h := (finite_share_analytic hx k 0).continuousAt.tendsto
  simpa only [neg_zero, show ∀ z : ℝ, E.window 0 z = z by simp [Exponential.window]] using h

theorem doubling_factor (s T : ℝ) :
    Real.exp (-(Real.log 2 / T) * s) = (2 : ℝ) ^ (-s / T) := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  congr 1
  ring

theorem long_doubling_limit {x : ℝ} (hx : 0 < x) (k α β : ℝ) :
    Tendsto (fun T => β / α * (E.window (-(Real.log 2 / T)) k /
        E.window (-(Real.log 2 / T)) x)) atTop (𝓝 (β / α * (k / x))) := by
  have rate : Tendsto (fun T : ℝ => Real.log 2 / T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  exact ((zero_growth_limit hx k).comp rate).const_mul (β / α)

/-- First-order behavior of the numerator, with the removable singularity handled
by differentiating at zero. -/
theorem small_sprint (r : ℝ) :
    Tendsto (fun k : ℝ => (1 - Real.exp (-r * k)) / k) (𝓝[≠] 0) (𝓝 r) := by
  have hd : HasDerivAt (fun k : ℝ => 1 - Real.exp (-r * k)) r 0 := by
    simpa using ((((hasDerivAt_id' (0 : ℝ)).const_mul (-r)).exp).const_sub 1)
  apply hd.tendsto_slope.congr'
  filter_upwards with t
  simp [slope_def_field]

/-- Equation (10), for arbitrary positive growth and duration. -/
theorem effort_limit (x r : ℝ) :
    Tendsto (fun k => x / k * ((1 - Real.exp (-r*k)) / (1 - Real.exp (-r*x))))
      (𝓝[>] (0 : ℝ)) (𝓝 (r*x / (1 - Real.exp (-r*x)))) := by
  have h := (((small_sprint r).mono_left (nhdsGT_le_nhdsNE 0)).mul_const x).div_const
    (1 - Real.exp (-r*x))
  apply h.congr'
  filter_upwards with k
  ring

/-- The return on active time compares averages per unit time. -/
theorem effort_ratio {x r α A₀ : ℝ} (hx : 0 < x) (hr : 0 < r) (ha : 0 < α) (hA : 0 < A₀)
    (n k : ℝ) :
    (E.work A₀ n x r α k / k) / (E.work A₀ n x r α x / x) =
      x / k * ((1 - Real.exp (-r*k)) / (1 - Real.exp (-r*x))) := by
  have hrati := E.ratio hA hx ha n r α k
  rw [E.share_eq hx, ite_eq_right hr.ne', E_exp, E_exp, div_self ha.ne', one_mul] at hrati
  rw [← hrati]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

theorem sprint_total_limit (A₀ n x r β : ℝ) :
    Tendsto (E.work A₀ n x r β) (𝓝[>] 0) (𝓝 0) := by
  have h := ((continuous_window (-r)).continuousAt (x := 0)).tendsto.const_mul
    (β * (A₀ * E.exp (r * (n + x))))
  rw [E.window_zero, mul_zero] at h
  apply (h.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards with k
  rw [E.work_factor]

/-! ## The minimum duration to break even -/

/-- Equation (9). On its feasible branch the argument of the logarithm is positive. -/
def breakEven (x r α β : ℝ) : ℝ :=
  -1 / r * Real.log (1 - α / β * (1 - Real.exp (-r*x)))

private theorem window_strict (r : ℝ) : StrictMono (E.window r) :=
  fun _ _ h => E.window_mono r h

private theorem window_at_break {x r α β : ℝ} (hx : 0 < x) (hr : 0 < r)
    (ha : 0 < α) (hab : α ≤ β) :
    E.window (-r) (breakEven x r α β) = α / β * E.window (-r) x := by
  have hb : 0 < β := ha.trans_le hab
  have tiny : Real.exp (-r*x) < 1 :=
    Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hr) hx)
  have ratio : α / β ≤ 1 := (div_le_one hb).mpr hab
  have harg : 0 < 1 - α / β * (1 - Real.exp (-r*x)) := by
    have aux := mul_le_mul_of_nonneg_right ratio (sub_nonneg.mpr tiny.le)
    linarith only [aux, Real.exp_pos (-r*x)]
  have undo : Real.exp (-r * breakEven x r α β) = 1 - α / β * (1 - Real.exp (-r*x)) := by
    unfold breakEven
    rw [← mul_assoc, show -r * (-1 / r) = 1 by field_simp, one_mul, Real.exp_log harg]
  apply mul_right_cancel₀ (neg_ne_zero.mpr hr.ne')
  rw [E.window_mul, mul_assoc, E.window_mul, E_exp, E_exp, undo]
  ring

/-- The minimum belongs to the feasible interval, realizes equality, and exactly
characterizes the inequality on cumulative outputs, at any common start date. -/
theorem break_even_minimum {A₀ x r α β : ℝ} (hA : 0 < A₀) (hx : 0 < x) (hr : 0 < r)
    (ha : 0 < α) (hab : α ≤ β) (n : ℝ) :
    let k₀ := breakEven x r α β
    0 < k₀ ∧ k₀ ≤ x ∧
    E.work A₀ n x r β k₀ = E.work A₀ n x r α x ∧
    ∀ k, E.work A₀ n x r α x ≤ E.work A₀ n x r β k ↔ k₀ ≤ k := by
  have hb : 0 < β := ha.trans_le hab
  have hp := E.window_pos (-r) hx
  have hw := window_at_break hx hr ha hab
  have hm : StrictMono (E.work A₀ n x r β) := by
    intro s t hst
    rw [E.work_factor, E.work_factor]
    exact mul_lt_mul_of_pos_left (E.window_mono (-r) hst)
      (mul_pos hb (mul_pos hA (E.pos _)))
  have heq : E.work A₀ n x r β (breakEven x r α β) = E.work A₀ n x r α x := by
    rw [E.work_factor, E.work_factor, hw]
    field_simp
  refine ⟨(window_strict (-r)).lt_iff_lt.mp ?_, (window_strict (-r)).le_iff_le.mp ?_,
    heq, ?_⟩
  · rw [E.window_zero, hw]
    exact mul_pos (div_pos ha hb) hp
  · rw [hw]
    exact mul_le_of_le_one_left hp.le ((div_le_one hb).mpr hab)
  · intro k
    rw [← heq]
    exact hm.le_iff_le

theorem break_even_equal_skill {x r α : ℝ} (hx : 0 < x) (hr : 0 < r) (ha : 0 < α) :
    breakEven x r α α = x := by
  apply (window_strict (-r)).injective
  rw [window_at_break hx hr ha le_rfl, div_self ha.ne', one_mul]

theorem break_even_limit {r α β : ℝ} (hr : 0 < r) (ha : 0 < α) (hab : α < β) :
    Tendsto (fun x => breakEven x r α β) atTop (𝓝 (-1 / r * Real.log (1 - α / β))) := by
  have hb := ha.trans hab
  have h0 : 0 < 1 - α / β := sub_pos.mpr ((div_lt_one hb).mpr hab)
  have hdec : Tendsto (fun x => Real.exp (-r*x)) atTop (𝓝 0) := by
    simpa only [neg_mul, Function.comp_def, id_eq] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hr))
  have h : Tendsto (fun x => 1 - α/β * (1 - Real.exp (-r*x))) atTop (𝓝 (1 - α / β)) := by
    simpa only [sub_zero, mul_one] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub
        (((tendsto_const_nhds (x := (1 : ℝ))).sub hdec).const_mul (α/β)))
  exact (h.log h0.ne').const_mul (-1/r)

theorem no_break_even {A₀ x k α β : ℝ} (hA : 0 < A₀) (hx : 0 < x)
    (hb : 0 < β) (hba : β < α) (hkx : k ≤ x) (n r : ℝ) :
    E.work A₀ n x r β k < E.work A₀ n x r α x := by
  have hp := mul_pos hA (E.pos (r * (n + x)))
  rw [E.work_factor, E.work_factor]
  exact lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left ((window_strict (-r)).monotone hkx) (mul_pos hb hp).le)
    (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hba hp) (E.window_pos (-r) hx))

/-! ## The infinite-horizon kink -/

/-- The frontier discount ratio is μ. Equation (12) at equal ability. -/
def redQueen (r k μ : ℝ) : ℝ :=
  if μ < 1 then 1 - Real.exp (-r * k * (1 - μ)) else 0

theorem redQueen_limit {r k : ℝ} (hr : 0 < r) (hk : 0 < k) (μ : ℝ) :
    Tendsto (fun x => E.window (-(r * (1-μ))) k / E.window (-(r * (1-μ))) x)
      atTop (𝓝 (redQueen r k μ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let s := r * (1-μ)
  by_cases hm : μ < 1
  · have hs : 0 < s := mul_pos hr (sub_pos.mpr hm)
    have hΦ : redQueen r k μ = 1 - E.exp (-s*k) := by
      rw [redQueen, ite_eq_left hm, E_exp]
      unfold s
      rw [show -(r*(1-μ))*k = -r*k*(1-μ) by ring]
    filter_upwards [eventually_gt_atTop ((1 - E.exp (-s*k)) / (ε*s))] with x hx
    obtain ⟨lo, hi⟩ := E.floor_limit hs hk hε hx
    rw [Real.dist_eq, hΦ, abs_lt]
    change -ε < E.window (-s) k / E.window (-s) x - (1 - E.exp (-s*k)) ∧
      E.window (-s) k / E.window (-s) x - (1 - E.exp (-s*k)) < ε
    constructor <;> linarith
  · have hs : s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hr.le (sub_nonpos.mpr (not_lt.mp hm))
    filter_upwards [eventually_gt_atTop (E.window (-s) k / ε)] with x hx
    obtain ⟨lo, hi⟩ := E.zero_limit hs hk hε hx
    rw [Real.dist_eq, redQueen, ite_eq_right hm, sub_zero, abs_of_pos lo]
    exact hi

theorem redQueen_continuous {r k : ℝ} (hr : 0 < r) (hk : 0 < k) :
    Continuous (redQueen r k) := by
  have h : redQueen r k = fun μ => max (1 - Real.exp (-r*k*(1-μ))) 0 := by
    funext μ
    unfold redQueen
    have hneg : -r * k < 0 := mul_neg_of_neg_of_pos (neg_neg_of_pos hr) hk
    split
    · rename_i hm
      exact (max_eq_left (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg hneg.le (sub_nonneg.mpr hm.le))))).symm
    · rename_i hm
      exact (max_eq_right (sub_nonpos.mpr (Real.one_le_exp_iff.mpr
        (mul_nonneg_of_nonpos_of_nonpos hneg.le (sub_nonpos.mpr (not_lt.mp hm)))))).symm
  rw [h]
  fun_prop

theorem redQueen_left (r k : ℝ) :
    HasDerivWithinAt (redQueen r k) (-(r*k)) (Iic 1) 1 := by
  have hderiv : HasDerivAt (fun μ : ℝ => 1 - Real.exp (-r*k*(1-μ))) (-(r*k)) 1 := by
    have h := ((((hasDerivAt_id' (1 : ℝ)).const_sub 1).const_mul (-r*k)).exp).const_sub 1
    apply h.congr_deriv
    simp
  apply hderiv.hasDerivWithinAt.congr_of_mem _ self_mem_Iic
  intro y hy
  rcases (mem_Iic.mp hy).eq_or_lt with rfl | h
  · simp [redQueen]
  · simp [redQueen, h]

theorem redQueen_right (r k : ℝ) :
    HasDerivWithinAt (redQueen r k) 0 (Ici 1) 1 := by
  apply (hasDerivAt_const (1 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr_of_mem _ self_mem_Ici
  intro y hy
  simp [redQueen, not_lt.mpr (mem_Ici.mp hy)]

theorem redQueen_not_differentiable {r k : ℝ} (hr : 0 < r) (hk : 0 < k) :
    ¬ DifferentiableAt ℝ (redQueen r k) 1 := by
  intro hd
  have hl := (uniqueDiffWithinAt_Iic 1).eq_deriv _ (redQueen_left r k)
    hd.hasDerivAt.hasDerivWithinAt
  have hr' := (uniqueDiffWithinAt_Ici 1).eq_deriv _ (redQueen_right r k)
    hd.hasDerivAt.hasDerivWithinAt
  exact (neg_ne_zero.mpr (mul_pos hr hk).ne') (hl.trans hr'.symm)

/-- The signed expression in (11) has an exponentially decaying representation
when the discount exceeds the growth rate, as in (13). -/
theorem early_bird {x γ : ℝ} (hx : 0 < x) (hγ : 0 < γ) (k : ℝ) :
    E.window γ k / E.window γ x =
      Real.exp (-γ * (x-k)) * ((1 - Real.exp (-γ*k)) / (1 - Real.exp (-γ*x))) := by
  have hp : Real.exp (γ*x) - 1 ≠ 0 := (expDifference (mul_pos hγ hx)).ne'
  have hp' : Real.exp (γ*x) ≠ 0 := (Real.exp_pos _).ne'
  have hk' : Real.exp (γ*k) ≠ 0 := (Real.exp_pos _).ne'
  rw [show -γ * (x-k) = γ*k - γ*x by ring, Real.exp_sub, neg_mul, neg_mul,
    Real.exp_neg, Real.exp_neg]
  simp only [Exponential.window, ite_eq_right hγ.ne', E_exp]
  rw [show 1 - (Real.exp (γ*x))⁻¹ = (Real.exp (γ*x) - 1) / Real.exp (γ*x) by
    field_simp]
  field_simp

theorem early_bird_decay {γ : ℝ} (hγ : 0 < γ) (k : ℝ) :
    Tendsto (fun x => E.window γ k / E.window γ x / Real.exp (-γ*(x-k)))
      atTop (𝓝 (1 - Real.exp (-γ*k))) := by
  have hdec : Tendsto (fun x => Real.exp (-γ*x)) atTop (𝓝 0) := by
    simpa only [neg_mul, Function.comp_def, id_eq] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hγ))
  have h := (tendsto_const_nhds (x := 1 - Real.exp (-γ*k))).div
    ((tendsto_const_nhds (x := (1 : ℝ))).sub hdec) (by norm_num)
  rw [sub_zero, div_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  rw [early_bird hx hγ, mul_div_cancel_left₀ _ (Real.exp_pos _).ne']
  rfl

theorem one_year_delay (γ A₀ n x β k : ℝ) :
    E.work A₀ n (x+1) (-γ) β k = Real.exp (-γ) * E.work A₀ n x (-γ) β k := by
  rw [E.work_factor, E.work_factor, E_exp, E_exp, ← add_assoc, mul_add, mul_one, Real.exp_add]
  ring

/-! ## The exact ability threshold in Table 1 -/

private theorem threshold_exp :
    Real.exp 1 / (Real.exp 1 - 1) = 1 / (1 - Real.exp (-1)) := by
  rw [Real.exp_neg,
    show 1 - (Real.exp 1)⁻¹ = (Real.exp 1 - 1) / Real.exp 1 by field_simp [(Real.exp_pos 1).ne'],
    div_div_eq_mul_div, one_mul]

theorem canonical_threshold (x : ℝ) :
    E.window (-1) x / E.window (-1) 1 < Real.exp 1 / (Real.exp 1 - 1) := by
  rw [E.share_eq zero_lt_one, ite_eq_right one_ne_zero, E_exp, E_exp, mul_one, threshold_exp]
  exact (div_lt_div_iff_of_pos_right positiveFloor).mpr (sub_lt_self 1 (Real.exp_pos _))

/-- At the limiting threshold the sleeper wins at *every* finite duration,
although the ratio approaches one. -/
theorem canonical_at_threshold {A₀ α β : ℝ} (hA : 0 < A₀) (ha : 0 < α)
    (hβ : β / α = Real.exp 1 / (Real.exp 1 - 1)) (n : ℝ) :
    (∀ x : ℝ, 1 ≤ x → E.work A₀ n x 1 α x < E.work A₀ n x 1 β 1) ∧
    Tendsto (fun x => E.work A₀ n x 1 β 1 / E.work A₀ n x 1 α x) atTop (𝓝 1) := by
  constructor
  · intro x _
    have h := canonical_threshold x
    rw [← hβ, div_lt_div_iff₀ (E.window_pos (-1) zero_lt_one) ha] at h
    rw [E.work_factor, E.work_factor]
    have h' := mul_lt_mul_of_pos_right h (mul_pos hA (E.pos (1 * (n + x))))
    linarith only [h']
  · have hnorm : β/α * (1 - Real.exp (-1)) = 1 := by
      rw [hβ, threshold_exp, one_div, inv_mul_cancel₀ positiveFloor.ne']
    have h := (redQueen_limit (r := 1) (k := 1) zero_lt_one zero_lt_one 0).const_mul (β/α)
    simp only [redQueen, zero_lt_one, ↓reduceIte, sub_zero, mul_one, hnorm] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [E.ratio hA hx ha]

theorem canonical_sprint_limit :
    Tendsto (fun x => breakEven x 1 1 2) atTop (𝓝 (Real.log 2)) := by
  have h := break_even_limit (r := 1) (α := 1) (β := 2) zero_lt_one zero_lt_one (by norm_num)
  rw [show (1:ℝ) - 1/2 = (2:ℝ)⁻¹ by norm_num, Real.log_inv, div_one, neg_one_mul, neg_neg] at h
  exact h

/-! ## The general doubling-time expressions of (6)–(8) -/

theorem doubling_formula {x T : ℝ} (hx : 0 < x) (hT : 0 < T) (k : ℝ) :
    E.window (-(Real.log 2 / T)) k / E.window (-(Real.log 2 / T)) x =
      (1 - (2:ℝ)^(-k/T)) / (1 - (2:ℝ)^(-x/T)) := by
  have hr := div_pos (Real.log_pos (show (1:ℝ) < 2 by norm_num)) hT
  rw [E.share_eq hx, ite_eq_right hr.ne', E_exp, E_exp, doubling_factor, doubling_factor]

theorem doubling_limit {k T : ℝ} (hk : 0 < k) (hT : 0 < T) (α β : ℝ) :
    Tendsto (fun x => β / α * (E.window (-(Real.log 2 / T)) k /
      E.window (-(Real.log 2 / T)) x)) atTop (𝓝 (β / α * (1 - (2:ℝ)^(-k/T)))) := by
  have hr := div_pos (Real.log_pos (show (1:ℝ) < 2 by norm_num)) hT
  have h := (redQueen_limit hr hk 0).const_mul (β/α)
  simpa only [redQueen, zero_lt_one, ↓reduceIte, sub_zero, mul_one, doubling_factor] using h

theorem doubling_overtaking {A₀ α k T : ℝ} (hA : 0 < A₀) (ha : 0 < α)
    (hk : 0 < k) (hT : 0 < T) (n x β : ℝ) :
    E.work A₀ n x (Real.log 2 / T) α x ≤ E.work A₀ n x (Real.log 2 / T) β k ↔
    (1 - (2:ℝ)^(-x/T)) / (1 - (2:ℝ)^(-k/T)) ≤ β / α := by
  rw [E.overtaking hA ha hk, doubling_formula hk hT]

end DeepSleep.RealModel
