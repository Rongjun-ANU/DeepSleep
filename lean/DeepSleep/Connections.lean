module

public import DeepSleep.Policy
public import DeepSleep.Output

@[expose] public section

/-! Intermediate identities and comparisons in §§3, 5.2 and 5.3. -/

noncomputable section
open MeasureTheory Set Filter
namespace DeepSleep.RealModel

variable {x t y r a b : ℝ}

/-- The tail Q in §5.2. -/
def tailValue (x r t : ℝ) := ∫ v in t..x, Real.exp (r*v)

theorem tail_positive (ht : t < x) (r : ℝ) : 0 < tailValue x r t := by
  rw [tailValue, remaining_window]
  exact mul_pos (Real.exp_pos _) (E.window_pos r (sub_pos.mpr ht))

theorem tail_strictAnti (x r : ℝ) : StrictAnti (tailValue x r) := by
  intro p q hpq
  have hc : Continuous (fun v => Real.exp (r*v)) := by fun_prop
  have h := intervalIntegral.integral_add_adjacent_intervals
    (μ := volume) (hc.intervalIntegrable p q) (hc.intervalIntegrable q x)
  unfold tailValue
  rw [← h]
  exact lt_add_of_pos_left _ (tail_positive hpq r)

theorem marginal_quotient (ht : t < x) (r a b y : ℝ) :
    E.F x r a b t y / tailValue x r t =
      (a-b) - (1 + b*t + (a-b)*y) / E.window r (x-t) := by
  have hw := (E.window_pos r (sub_pos.mpr ht)).ne'
  rw [Exponential.F, E_exp, tailValue, remaining_window, mul_div_mul_left _ _ (Real.exp_pos _).ne']
  field_simp

theorem marginal_strictAnti (ha : 0 ≤ a) (hb : 0 ≤ b) (hy : 0 ≤ y) (x r : ℝ) :
    StrictAntiOn (fun t => E.F x r a b t y / tailValue x r t) (Ico y x) := by
  intro p hp q hq hpq
  dsimp only
  rw [marginal_quotient hp.2, marginal_quotient hq.2]
  apply sub_lt_sub_left
  have hpos : 0 < 1 + b*p + (a-b)*y := by
    rw [show 1 + b*p + (a-b)*y = 1 + a*y + b*(p-y) by ring]
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg one_pos (mul_nonneg ha hy))
      (mul_nonneg hb (sub_nonneg.mpr hp.1))
  rw [div_lt_div_iff₀ (E.window_pos r (sub_pos.mpr hp.2)) (E.window_pos r (sub_pos.mpr hq.2))]
  exact lt_of_lt_of_le
    (mul_lt_mul_of_pos_left (E.window_mono r (sub_lt_sub_left hpq x)) hpos)
    (mul_le_mul_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_left hpq.le hb])
      (E.window_pos r (sub_pos.mpr hp.2)).le)

/-- A unique solution of the interior switch equation, including the s=0 case. -/
theorem policy_root_iff (hb : 0 ≤ b) (hd : b < a) (x r t : ℝ) :
    (a-b) * (∫ v in (0:ℝ)..(x-t), Real.exp (r*v)) = 1 + a*t ↔ t = E.jointRoot W x r a b := by
  have he := E.joint_equation x r (fun _ => W_law) hb hd
  have hm : StrictAnti (E.margin x r a b) := fun _ _ h => E.margin_decreases x r hb hd h
  rw [integral_exp]
  exact ⟨fun h => hm.injective ((sub_eq_zero.mpr h).trans (sub_eq_zero.mpr he).symm),
    fun h => h.symm ▸ he⟩

/-- In the plant model comparison in §5.3, the square root restores the skill level. -/
def plantState (a : ℝ) (h : ℝ → ℝ) (t : ℝ) := (1 + a*H h t)^2 / (2*a)

theorem plant_correspondence {h : ℝ → ℝ} (ha : 0 < a) (hx : 0 < x) (hh : Admissible x h)
    (r : ℝ) :
    ∀ᵐ t ∂volume.restrict (Icc 0 x),
      HasDerivAt (plantState a h) (h t * Real.sqrt (2*a*plantState a h t)) t ∧
      Real.exp (-(-r)*t) * (1 - h t) * Real.sqrt (2*a*plantState a h t) =
        Real.exp (r*t) * (1 - h t) * (1 + a*H h t) := by
  have hd := (hh.integrable hx).ae_hasDerivAt_integral
  filter_upwards [ae_restrict_of_ae hd, ae_restrict_mem measurableSet_Icc] with t ht htx
  have h₀ : 0 ≤ 1 + a*H h t :=
    add_nonneg zero_le_one (mul_nonneg ha.le (H_bounds hh htx).1)
  have hs : Real.sqrt (2*a*plantState a h t) = 1 + a*H h t := by
    rw [plantState, mul_div_cancel₀ _ (by positivity : (2:ℝ)*a ≠ 0), Real.sqrt_sq h₀]
  rw [hs, neg_neg]
  refine ⟨?_, rfl⟩
  have hd' : HasDerivAt (H h) (h t) t := ht (by rwa [uIcc_of_le hx.le]) 0 (by simp)
  apply ((((hd'.const_mul a).const_add 1).pow 2).div_const (2*a)).congr_deriv
  field_simp
  ring

/-- Solar-cell and pricing comparisons in §5.3. The scale is independent of the date. -/
theorem signed_rescaling {g u₀ : ℝ} (hg : 0 < g) (hu : 0 < u₀) (hr : r ≠ 0) (x : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Icc 0 x,
      let v := |r| * (t+1/g)
      let m := |r| * (x+1/g)
      |r| / g ≤ v ∧ v ≤ m ∧
      trainingValue u₀ x r g t =
        c * (if 0 < r then v * (Real.exp m - Real.exp v)
          else v * (Real.exp (-v) - Real.exp (-m))) := by
  refine ⟨u₀*g / r^2 * Real.exp (-(r/g)), by positivity, ?_⟩
  intro t ht
  dsimp only
  refine ⟨by rw [mul_add, mul_one_div]; exact le_add_of_nonneg_left (mul_nonneg (abs_nonneg _) ht.1),
    mul_le_mul_of_nonneg_left (add_le_add_left ht.2 _) (abs_nonneg _), ?_⟩
  have he (w : ℝ) : Real.exp (r*(w+1/g)) = Real.exp (r*w) * Real.exp (r/g) := by
    rw [mul_add, mul_one_div, Real.exp_add]
  rw [trainingValue_closed, ite_eq_right hr, Real.exp_neg]
  rcases lt_or_gt_of_ne hr with hs | hs
  · simp only [abs_of_neg hs, ite_eq_right hs.not_gt, neg_mul, neg_neg, he]
    field_simp
    ring
  · rw [abs_of_pos hs, ite_eq_left hs, he, he]
    field_simp
    ring

private theorem window_rec (r : ℝ) (j : ℕ) :
    (1 + Real.exp (-r)) * E.window (-r) (↑(j+1 : ℕ)) =
      E.window (-r) (↑(j+2 : ℕ)) + Real.exp (-r) * E.window (-r) j := by
  have h (l : ℝ) : E.window (-r) (l+1) = E.window (-r) 1 + Real.exp (-r) * E.window (-r) l := by
    rw [add_comm, E.window_add, E_exp, mul_one]
  rw [show (↑(j+2 : ℕ) : ℝ) = (↑(j+1 : ℕ) : ℝ) + 1 by push_cast; ring, h,
      Nat.cast_add, Nat.cast_one, h]
  ring

/-- The unique solution of the gambler's ruin boundary recurrence at loss/win
odds exp(-r), including r = 0. The probabilistic first-step interpretation is [15]. -/
theorem ruin_recurrence {N : ℕ} (hN : 0 < N) (r : ℝ) (p : ℕ → ℝ)
    (h₀ : p 0 = 0) (h₁ : p N = 1)
    (hrec : ∀ j : ℕ, j + 2 ≤ N →
      (1 + Real.exp (-r)) * p (j+1) = p (j+2) + Real.exp (-r) * p j)
    (k : ℕ) (hk : k ≤ N) :
    p k = E.window (-r) k / E.window (-r) N := by
  have h (j : ℕ) : j ≤ N → p j * E.window (-r) 1 = p 1 * E.window (-r) j := by
    induction j using Nat.twoStepInduction with
    | zero => simp [h₀, E.window_zero]
    | one => simp
    | more j h₁' h₂' =>
      intro hj
      have a := congrArg (· * E.window (-r) 1) (hrec j hj)
      have b := congrArg (p 1 * ·) (window_rec r j)
      have c := congrArg ((1 + Real.exp (-r)) * ·) (h₂' (by omega))
      have d := congrArg (Real.exp (-r) * ·) (h₁' (by omega))
      linarith only [a,b,c,d]
  have he := h N le_rfl
  rw [h₁, one_mul] at he
  rw [eq_div_iff (E.window_pos (-r) (show (0:ℝ) < N by exact_mod_cast hN)).ne']
  apply mul_right_cancel₀ (E.window_pos (-r) zero_lt_one).ne'
  calc
    _ = p k * E.window (-r) 1 * E.window (-r) N := by ring
    _ = _ := by rw [h k hk, he]; ring

end DeepSleep.RealModel
