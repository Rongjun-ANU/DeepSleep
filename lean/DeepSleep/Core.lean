module

public import Init

@[expose] public section

/-!
The DeepSleep guarantee, uneven progress, skill limits and optimal training policies.
The real model discharges the exponential assumptions in Base and constructs W in Training.
-/

open Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Std

namespace DeepSleep

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R]
  [OrderedRing R] [DecidableEq R]

/-- Standard properties of the exponential used below. -/
structure Exponential (R : Type) [Field R] [LE R] [LT R] where
  exp : R → R
  zero : exp 0 = 1
  pos : ∀ a, 0 < exp a
  mono : ∀ {a b}, a < b → exp a < exp b
  add : ∀ a b, exp (a + b) = exp a * exp b
  tangent : ∀ a, 1 + a ≤ exp a

namespace Exponential
variable (E : Exponential R)

/-- Output during an interval of length s starting at epoch zero, with signed rate r. -/
def window (r s : R) : R := if r = 0 then s else (E.exp (r * s) - 1) / r

theorem window_mul (r s : R) : E.window r s * r = E.exp (r * s) - 1 := by
  unfold window
  split
  · subst r
    have := E.zero
    grind
  · exact Field.div_mul_cancel ‹r ≠ 0›

theorem window_zero (r : R) : E.window r 0 = 0 := by
  have := E.window_mul r 0
  have := E.zero
  by_cases h : r = 0
  · simp [window, h]
  · grind

theorem window_mono (r : R) {a b : R} (h : a < b) : E.window r a < E.window r b := by
  have ha := E.window_mul r a
  have hb := E.window_mul r b
  by_cases hp : 0 < r
  · have := E.mono ((mul_lt_mul_iff_of_pos_left hp).mpr h)
    apply (mul_lt_mul_iff_of_pos_right hp).mp
    grind
  by_cases hn : r < 0
  · have := E.mono ((mul_lt_mul_iff_of_neg_left hn).mpr h)
    apply (mul_lt_mul_iff_of_neg_right hn).mp
    grind
  have hz : r = 0 := by grind
  simpa [window, hz] using h

theorem window_pos (r : R) {a : R} (h : 0 < a) : 0 < E.window r a := by
  have := E.window_mono r h
  rw [E.window_zero] at this
  exact this

theorem window_add (r a b : R) :
    E.window r (a + b) = E.window r a + E.exp (r * a) * E.window r b := by
  by_cases h : r = 0
  · subst r
    simp [window]
    have := E.zero
    grind
  have := E.window_mul r a
  have := E.window_mul r b
  have := E.window_mul r (a + b)
  have := E.add (r * a) (r * b)
  grind

/-- Closed-form output at constant ability over the last k units of a horizon x. -/
def work (A₀ n x r ability k : R) : R :=
  ability * A₀ * E.exp (r * (n + x - k)) * E.window r k

theorem work_factor (A₀ n x r ability k : R) :
    E.work A₀ n x r ability k =
      ability * (A₀ * E.exp (r * (n + x))) * E.window (-r) k := by
  have hrev : E.window r k = E.exp (r * k) * E.window (-r) k := by
    by_cases h : r = 0
    · subst r
      have := E.zero
      grind
    have hsum : E.exp (r * k) * E.exp (-r * k) = 1 := by
      rw [← E.add, show r * k + -r * k = 0 by grind, E.zero]
    have := E.window_mul r k
    have := E.window_mul (-r) k
    grind
  unfold work
  rw [hrev]
  have := E.add (r * (n + x - k)) (r * k)
  grind

theorem ratio {A₀ x α : R} (hA : 0 < A₀) (hx : 0 < x) (ha : 0 < α)
    (n r β k : R) :
    E.work A₀ n x r β k / E.work A₀ n x r α x =
      β / α * (E.window (-r) k / E.window (-r) x) := by
  rw [E.work_factor, E.work_factor]
  have hp := mul_pos hA (E.pos (r * (n + x)))
  have hd := mul_pos (mul_pos ha hp) (E.window_pos (-r) hx)
  have he := Field.div_mul_cancel (x := β * (A₀ * E.exp (r * (n + x))) * E.window (-r) k)
    (show α * (A₀ * E.exp (r * (n + x))) * E.window (-r) x ≠ 0 by grind)
  have := Field.div_mul_cancel (x := β) (show α ≠ 0 by grind)
  have hw := E.window_pos (-r) hx
  have := Field.div_mul_cancel (x := E.window (-r) k) (show E.window (-r) x ≠ 0 by grind)
  grind

theorem share_eq {x : R} (hx : 0 < x) (r k : R) :
    E.window (-r) k / E.window (-r) x =
      if r = 0 then k / x else (1 - E.exp (-r * k)) / (1 - E.exp (-r * x)) := by
  split
  · subst r
    rw [show -(0 : R) = 0 by grind]
    simp [window]
  · have hp := E.window_pos (-r) hx
    have := E.window_mul (-r) k
    have := E.window_mul (-r) x
    have := Field.div_mul_cancel (x := E.window (-r) k) (show E.window (-r) x ≠ 0 by grind)
    have := Field.div_mul_cancel (x := 1 - E.exp (-r * k))
      (show 1 - E.exp (-r * x) ≠ 0 by grind)
    grind

theorem overtaking {A₀ α k : R} (hA : 0 < A₀) (ha : 0 < α) (hk : 0 < k) (n x r β : R) :
    E.work A₀ n x r α x ≤ E.work A₀ n x r β k ↔
    E.window (-r) x / E.window (-r) k ≤ β / α := by
  have hp := mul_pos hA (E.pos (r * (n + x)))
  have hm := E.window_pos (-r) hk
  rw [E.work_factor, E.work_factor, Field.div_eq_mul_inv, Field.div_eq_mul_inv,
    le_mul_inv_iff_mul_le _ _ ha]
  have hs := mul_pos hp hm
  rw [← mul_le_mul_iff_of_pos_right (a := E.window (-r) x * (E.window (-r) k)⁻¹ * α) hs]
  have hc := Field.inv_mul_cancel (show E.window (-r) k ≠ 0 by grind)
  rw [show E.window (-r) x * (E.window (-r) k)⁻¹ * α *
      (A₀ * E.exp (r * (n + x)) * E.window (-r) k) =
      α * (A₀ * E.exp (r * (n + x))) * E.window (-r) x by grind]
  grind

/-- Exact excess over the positive asymptotic floor for equal abilities. -/
theorem floor_error {x r k : R} (hx : 0 < x) (hr : 0 < r) (hk : 0 < k) :
    0 < 1 - E.exp (-r * k) ∧
    (E.window (-r) k / E.window (-r) x - (1 - E.exp (-r * k))) *
      (E.exp (r * x) - 1) = 1 - E.exp (-r * k) := by
  have hz := E.zero
  have hneg := E.mono (mul_neg_of_neg_of_pos (show -r < 0 by grind) hk)
  refine ⟨by grind, ?_⟩
  have he : E.exp (-r * x) * E.exp (r * x) = 1 := by
    rw [← E.add, show -r * x + r * x = 0 by grind, E.zero]
  have hn := E.mono (mul_neg_of_neg_of_pos (show -r < 0 by grind) hx)
  have := Field.div_mul_cancel (x := 1 - E.exp (-r * k))
    (show 1 - E.exp (-r * x) ≠ 0 by grind)
  rw [E.share_eq hx, ite_eq_right (show r ≠ 0 by grind)]
  grind

/-- An explicit convergence estimate, expressed without a topological library. -/
theorem floor_limit {r k ε : R} (hr : 0 < r) (hk : 0 < k) (he : 0 < ε)
    {x : R} (hx : (1 - E.exp (-r * k)) / (ε * r) < x) :
    1 - E.exp (-r * k) < E.window (-r) k / E.window (-r) x ∧
    E.window (-r) k / E.window (-r) x < 1 - E.exp (-r * k) + ε := by
  have hz := E.zero
  have hn := E.mono (mul_neg_of_neg_of_pos (show -r < 0 by grind) hk)
  rw [Field.div_eq_mul_inv, mul_inv_lt_iff_lt_mul _ _ (mul_pos he hr)] at hx
  have hpos : 0 < x := by
    apply (mul_lt_mul_iff_of_pos_right (mul_pos he hr)).mp
    grind
  obtain ⟨hC, herr⟩ := E.floor_error hpos hr hk
  have ht := E.tangent (r * x)
  have hrx := mul_pos hr hpos
  have hd : 0 < E.exp (r * x) - 1 := by grind
  have hbound := (mul_le_mul_iff_of_pos_left he).mpr ht
  have hε : 1 - E.exp (-r * k) < ε * (E.exp (r * x) - 1) := by
    have h1 : x * (ε * r) = ε * (1 + r * x) - ε := by grind
    have h2 : ε * (E.exp (r * x) - 1) = ε * E.exp (r * x) - ε := by grind
    grind
  have hlo : 0 < E.window (-r) k / E.window (-r) x - (1 - E.exp (-r * k)) := by
    apply (mul_lt_mul_iff_of_pos_right hd).mp
    grind
  have hhi : E.window (-r) k / E.window (-r) x - (1 - E.exp (-r * k)) < ε := by
    apply (mul_lt_mul_iff_of_pos_right hd).mp
    grind
  grind

/-- For nonpositive net growth the terminal share vanishes, with explicit cutoff. -/
theorem zero_limit {r k ε : R} (hr : r ≤ 0) (hk : 0 < k) (he : 0 < ε)
    {x : R} (hx : E.window (-r) k / ε < x) :
    0 < E.window (-r) k / E.window (-r) x ∧ E.window (-r) k / E.window (-r) x < ε := by
  have hk' := E.window_pos (-r) hk
  rw [Field.div_eq_mul_inv, mul_inv_lt_iff_lt_mul _ _ he] at hx
  have hpos : 0 < x := by
    apply (mul_lt_mul_iff_of_pos_right he).mp
    grind
  have hd := E.window_pos (-r) hpos
  have hlarge : x ≤ E.window (-r) x := by
    by_cases hz : r = 0
    · rw [show -r = 0 by grind]
      simp [window]
    apply (mul_le_mul_iff_of_pos_right (show 0 < -r by grind)).mp
    rw [E.window_mul]
    have := E.tangent (-r * x)
    grind
  rw [Field.div_eq_mul_inv, lt_mul_inv_iff_mul_lt _ _ hd, mul_inv_lt_iff_lt_mul _ _ hd]
  have := (mul_le_mul_iff_of_pos_right he).mpr hlarge
  grind

theorem share_decreases {x y k : R} (hx : 0 < x) (hxy : x < y) (hk : 0 < k) (r : R) :
    E.window (-r) k / E.window (-r) y < E.window (-r) k / E.window (-r) x := by
  have h1 := E.window_pos (-r) hx
  have h2 := E.window_pos (-r) (show 0 < y by grind)
  have h3 := E.window_pos (-r) hk
  have := (mul_lt_mul_iff_of_pos_left h3).mpr (E.window_mono (-r) hxy)
  rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv, mul_inv_lt_iff_lt_mul _ _ h2,
    show E.window (-r) k * (E.window (-r) x)⁻¹ * E.window (-r) y =
      E.window (-r) k * E.window (-r) y * (E.window (-r) x)⁻¹ by grind,
    lt_mul_inv_iff_mul_lt _ _ h1]
  exact this

/-- The DeepSleep function at equal skill, growth rate one and a one-year sprint. -/
def S (x : R) : R := (1 - E.exp (-1)) / (1 - E.exp (-x))

theorem S_eq_share {x : R} (hx : 0 < x) :
    E.S x = E.window (-1) 1 / E.window (-1) x := by
  rw [E.share_eq hx, ite_eq_right (show (1 : R) ≠ 0 by grind),
      show -(1 : R) * 1 = -1 by grind, show -(1 : R) * x = -x by grind]
  rfl

/-- Theorem 1.1. This includes every program with duration at least two. -/
theorem S_bounds {x : R} (hx : 1 < x) : 1 - E.exp (-1) < E.S x ∧ E.S x < 1 := by
  have h1 : (0 : R) < 1 := by grind
  have hp : 0 < x := by grind
  rw [E.S_eq_share hp]
  constructor
  · obtain ⟨hfloor, herr⟩ := E.floor_error hp h1 h1
    rw [show -(1 : R) * 1 = -1 by grind] at hfloor herr
    have hden : 0 < E.exp (1 * x) - 1 := by
      have := E.mono (mul_pos h1 hp)
      have := E.zero
      grind
    apply (mul_lt_mul_iff_of_pos_right hden).mp
    grind
  · rw [Field.div_eq_mul_inv, mul_inv_lt_iff_lt_mul _ _ (E.window_pos (-1) hp)]
    have := E.window_mono (-1) hx
    grind

/-- The lower bound is sharp, with an explicit cutoff for each positive tolerance. -/
theorem S_limit {ε x : R} (he : 0 < ε) (hx : (1 - E.exp (-1)) / ε < x) :
    1 - E.exp (-1) < E.S x ∧ E.S x < 1 - E.exp (-1) + ε := by
  have h1 : (0 : R) < 1 := by grind
  have h := E.floor_limit h1 h1 he (x := x)
  rw [show -(1 : R) * 1 = -1 by grind, show ε * 1 = ε by grind] at h
  have hp : 0 < x := by
    have := E.mono (show -(1 : R) < 0 by grind)
    have := E.zero
    rw [Field.div_eq_mul_inv, mul_inv_lt_iff_lt_mul _ _ he] at hx
    apply (mul_lt_mul_iff_of_pos_right he).mp
    grind
  rw [E.S_eq_share hp]
  exact h hx

/-- Finite displacement inequality for the switch, valid for either sign of the rate. -/
theorem displacement (r : R) {L h : R} (hL : 0 < L) (hh : h ≠ 0) :
    h * E.window r L < (E.window r L + h) * E.window r h := by
  have hA := E.window_pos r hL
  have hp : 0 < h * E.window r h := by
    by_cases hpos : 0 < h
    · exact mul_pos hpos (E.window_pos r hpos)
    have hneg : h < 0 := by grind
    have := E.window_mono r hneg
    rw [E.window_zero] at this
    exact mul_pos_of_neg_of_neg hneg this
  have ha := E.window_mul r L
  have hb := E.window_mul r h
  by_cases hneg : r < 0
  · have hinv : E.exp (r * h) * E.exp (-(r * h)) = 1 := by
      rw [← E.add, show r * h + -(r * h) = 0 by grind, E.zero]
    have htan := (mul_le_mul_iff_of_pos_left (E.pos (r * h))).mpr (E.tangent (-(r * h)))
    have hcomp : h * E.exp (r * h) ≤ E.window r h := by
      apply (mul_le_mul_iff_of_neg_right hneg).mp
      grind
    have hbound := (mul_le_mul_iff_of_pos_left hA).mpr hcomp
    have hstrict := mul_pos (E.pos (r * L)) hp
    have hident : E.window r L * (h * E.exp (r * h)) + h * E.window r h =
        h * E.window r L + E.exp (r * L) * (h * E.window r h) := by grind
    have heq : (E.window r L + h) * E.window r h =
        E.window r L * E.window r h + h * E.window r h := by grind
    grind
  have hcomp : h ≤ E.window r h := by
    by_cases hzero : r = 0
    · simp [window, hzero]
    have hpos : 0 < r := by grind
    apply (mul_le_mul_iff_of_pos_left hpos).mp
    have := E.tangent (r * h)
    grind
  have hbound := (mul_le_mul_iff_of_pos_right hA).mpr hcomp
  have heq : (E.window r L + h) * E.window r h =
      E.window r h * E.window r L + h * E.window r h := by grind
  grind

/-- The two-phase objective. The rate r here is the net rate of the paper. -/
def value (u₀ x r g t : R) : R :=
  u₀ * (1 + g * t) * (E.exp (r * t) * E.window r (x - t))

/-- This predicate includes strict comparison with both endpoints when distinct. -/
def optimal (u₀ x r g t : R) : Prop :=
  0 ≤ t ∧ t < x ∧ ∀ s, 0 ≤ s → s ≤ x → s ≠ t → E.value u₀ x r g s < E.value u₀ x r g t

theorem strict_gain {u₀ x r g t s : R} (hu : 0 < u₀) (hg : 0 < g) (ht : t < x)
    (hs : s ≠ t)
    (hside : g * E.window r (x - t) = 1 + g * t ∨
      (g * E.window r (x - t) ≤ 1 + g * t ∧ t ≤ s)) :
    E.value u₀ x r g s < E.value u₀ x r g t := by
  have hshift : E.exp (r * s) * E.window r (x - s) =
      E.exp (r * t) * (E.window r (x - t) - E.window r (s - t)) := by
    have := E.window_add r (s - t) (x - s)
    have := E.add (r * t) (r * (s - t))
    grind
  have hcmp : g * E.window r (x - t) * E.window r (s - t)
      ≤ (1 + g * t) * E.window r (s - t) := by
    rcases hside with he | ⟨hle, hts⟩
    · rw [he]
      exact Std.le_refl _
    · apply (mul_le_mul_iff_of_pos_right (E.window_pos r (show 0 < s - t by grind))).mpr
      exact hle
  have hstep := E.displacement r (show 0 < x - t by grind) (show s - t ≠ 0 by grind)
  have hmul := (mul_lt_mul_iff_of_pos_left hg).mpr hstep
  have hcore : (1 + g * s) * (E.window r (x - t) - E.window r (s - t)) <
      (1 + g * t) * E.window r (x - t) := by
    have hid : (1 + g * t) * E.window r (x - t) -
        (1 + g * s) * (E.window r (x - t) - E.window r (s - t)) =
        (1 + g * t) * E.window r (s - t) - g * E.window r (x - t) * E.window r (s - t) +
        (g * ((E.window r (x - t) + (s - t)) * E.window r (s - t)) -
        g * ((s - t) * E.window r (x - t))) := by grind
    grind
  have := (mul_lt_mul_iff_of_pos_left (mul_pos hu (E.pos (r * t)))).mpr hcore
  unfold value
  rw [hshift]
  grind

/-- The exact threshold, equal to r / (exp (r*x) - 1) away from zero. -/
def critical (x r : R) := 1 / E.window r x

omit [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem critical_eq (x r : R) :
    E.critical x r = if r = 0 then 1 / x else r / (E.exp (r * x) - 1) := by
  unfold critical window
  split
  · rfl
  · rw [Field.div_div_right]
    grind

theorem immediate {u₀ x r g : R} (hu : 0 < u₀) (hx : 0 < x) (hg : 0 < g)
    (hlow : g ≤ E.critical x r) : E.optimal u₀ x r g 0 := by
  unfold critical at hlow
  rw [Field.div_eq_mul_inv, le_mul_inv_iff_mul_le _ _ (E.window_pos r hx)] at hlow
  refine ⟨by grind, hx, ?_⟩
  intro s hs _ hne
  apply E.strict_gain hu hg hx hne
  exact Or.inr ⟨by grind, hs⟩

/-- The principal Lambert W identity is needed only at positive arguments. -/
def LambertLaw (W : R → R) : Prop := ∀ y, 0 < y → W y * E.exp (W y) = y

def switchTime (W : R → R) (x r g : R) : R :=
  if r = 0 then (x - 1 / g) / 2
  else (W (E.exp (1 + r * (x + 1 / g))) - 1) / r - 1 / g

theorem switch_equation {W : R → R} (x r : R) (hw : r ≠ 0 → E.LambertLaw W)
    {g : R} (hg : 0 < g) :
    g * E.window r (x - E.switchTime W x r g) = 1 + g * E.switchTime W x r g := by
  have hginv := Field.div_mul_cancel (x := (1 : R)) (show g ≠ 0 by grind)
  unfold switchTime
  split
  · subst r
    simp only [window, ite_true]
    have := Field.div_mul_cancel (x := x - 1 / g) (show (2 : R) ≠ 0 by grind)
    grind
  · rename_i hr
    let c := 1 + r * (x + 1 / g)
    let w := W (E.exp c)
    let t := (w - 1) / r - 1 / g
    change g * E.window r (x - t) = 1 + g * t
    have hdiv := Field.div_mul_cancel (x := w - 1) hr
    have htw : r * (x - t) + w = c := by unfold t c; grind
    have hexp : E.exp (r * (x - t)) = w := by
      have he := E.add (r * (x - t)) w
      rw [htw] at he
      have hw' : w * E.exp w = E.exp c := hw hr _ (E.pos c)
      have := E.pos w
      grind
    have ha := E.window_mul r (x - t)
    rw [hexp] at ha
    have hlin : E.window r (x - t) = (w - 1) / r := by grind
    rw [hlin]
    unfold t
    grind

theorem interior {W : R → R} {u₀ x r g : R} (hw : r ≠ 0 → E.LambertLaw W)
    (hu : 0 < u₀) (hx : 0 < x) (hg : 0 < g) (hhigh : E.critical x r < g) :
    0 < E.switchTime W x r g ∧ E.optimal u₀ x r g (E.switchTime W x r g) := by
  let t := E.switchTime W x r g
  have he : g * E.window r (x - t) = 1 + g * t := E.switch_equation x r hw hg
  unfold critical at hhigh
  rw [Field.div_eq_mul_inv, mul_inv_lt_iff_lt_mul _ _ (E.window_pos r hx)] at hhigh
  have ht : 0 < t := by
    by_cases hneg : t < 0
    · have := (mul_lt_mul_iff_of_pos_left hg).mpr
        (E.window_mono r (show x < x - t by grind))
      have := mul_neg_of_pos_of_neg hg hneg
      grind
    by_cases hz : t = 0
    · rw [hz, show x - 0 = x by grind] at he
      grind
    grind
  have htx : t < x := by
    have hp := mul_pos hg ht
    have hn := E.window_zero r
    by_cases hneg : x - t < 0
    · have := (mul_lt_mul_iff_of_pos_left hg).mpr (E.window_mono r hneg)
      grind
    grind
  exact ⟨ht, by grind, htx, fun _ _ _ hs => E.strict_gain hu hg htx hs (Or.inl he)⟩

/-! ## Uneven progress and learning over long horizons -/

section
omit [DecidableEq R]

/-- The shifted integral of the growth condition is the only analytic input.
The whole, early and head amounts stand for I(x), I(x-k), I(k). -/
theorem rolling_floor {G whole early head : R} (hg : 1 < G)
    (hw : 0 < whole) (hh : 0 < head) (shift : G * early ≤ whole - head) :
    1 - 1 / G < 1 - 1 / G + head / (G * whole) ∧
    1 - 1 / G + head / (G * whole) ≤ (whole - early) / whole ∧
    (1 - 1 / G + head / (G * whole) = (whole - early) / whole ↔
      G * early = whole - head) := by
  have hG : 0 < G := by grind
  have hp := mul_pos hG hw
  have h1 := Field.div_mul_cancel (x := (1 : R)) (show G ≠ 0 by grind)
  have h2 := Field.div_mul_cancel (x := head) (show G * whole ≠ 0 by grind)
  have h3 := Field.div_mul_cancel (x := whole - early) (show whole ≠ 0 by grind)
  have heq : (1 - 1 / G + head / (G * whole)) * (G * whole) =
      G * whole - whole + head := by grind
  have hd : (whole - early) / whole * (G * whole) = G * whole - G * early := by grind
  have hpos : 0 < head / (G * whole) := by
    rw [Field.div_eq_mul_inv, lt_mul_inv_iff_mul_lt _ _ hp]
    grind
  refine ⟨by grind, ?_, ?_⟩
  · apply (mul_le_mul_iff_of_pos_right hp).mp
    rw [heq, hd]
    grind
  · constructor
    · intro he
      rw [he, hd] at heq
      grind
    · intro he
      have : (1 - 1 / G + head / (G * whole)) * (G * whole) =
          (whole - early) / whole * (G * whole) := by rw [heq, hd]; grind
      grind

/-- Inputs from bounding the integral of a positive nondecreasing skill profile.
The lower bound keeps the last v units and uses the skill already reached at t. -/
structure SkillBounds (r : R) (u B : R → R) : Prop where
  rate : 0 < r
  skill : ∀ t, 0 ≤ t → 0 < u t
  positive : ∀ x, 0 < x → 0 < B x
  upper : ∀ x, 0 < x → r * B x ≤ u x
  lower : ∀ t v x, 0 ≤ t → 0 < v → t + v ≤ x →
    (1 - E.exp (-r * v)) * u t ≤ r * B x

/-- Supremum of the skill profile on the nonnegative half-line. -/
def SkillSup (u : R → R) (U : R) : Prop :=
  (∀ t, 0 ≤ t → u t ≤ U) ∧ ∀ d, d < U → ∃ t, 0 ≤ t ∧ d < u t

def Converges (f : R → R) (L : R) : Prop :=
  ∀ ε, 0 < ε → ∃ X, 0 < X ∧ ∀ x, X ≤ x → L - ε < f x ∧ f x < L + ε

/-- Every level strictly below an attained skill becomes a lower bound for rB. -/
theorem skill_eventual {r : R} {u B : R → R} (hb : E.SkillBounds r u B)
    {d t : R} (ht : 0 ≤ t) (hd : d < u t) :
    ∃ X, 0 < X ∧ ∀ x, X ≤ x → d < r * B x := by
  have hu := hb.skill t ht
  have hr := hb.rate
  have hgap : 0 < u t - d := by grind
  let v := u t / (r * (u t - d))
  have hp := mul_pos hr hgap
  have hv : 0 < v := by
    unfold v
    rw [Field.div_eq_mul_inv, lt_mul_inv_iff_mul_lt _ _ hp]
    grind
  have hv' : v * (r * (u t - d)) = u t := Field.div_mul_cancel (by grind)
  have hx := (mul_le_mul_iff_of_pos_right hgap).mpr (E.tangent (r * v))
  have inv : E.exp (-r * v) * E.exp (r * v) = 1 := by
    rw [← E.add, show -r * v + r * v = 0 by grind, E.zero]
  have hsmall : E.exp (-r * v) * u t < u t - d := by
    apply (mul_lt_mul_iff_of_pos_left (E.pos (r * v))).mp
    rw [show E.exp (r * v) * (E.exp (-r * v) * u t) = u t by grind]
    rw [show (1 + r * v) * (u t - d) = u t - d + u t by grind] at hx
    grind
  refine ⟨t + v, by grind, ?_⟩
  intro x hxv
  have := hb.lower t v x ht hv hxv
  rw [show (1 - E.exp (-r * v)) * u t = u t - E.exp (-r * v) * u t by grind] at this
  grind

private theorem share_upper {r N d y : R} (hr : 0 < r) (hd : 0 < d) (hy : 0 < y)
    (high : r * N / d < r * y) : N / y < d := by
  rw [Field.div_eq_mul_inv, mul_inv_lt_iff_lt_mul _ _ hd] at high
  rw [Field.div_eq_mul_inv, mul_inv_lt_iff_lt_mul _ _ hy]
  apply (mul_lt_mul_iff_of_pos_left hr).mp
  rw [show r * (d * y) = r * y * d by grind]
  exact high

/-- For N = (β/α) B(k), a bounded skill profile yields limit rN/U. -/
theorem bounded_skill_limit {r N U : R} {u B : R → R} (hb : E.SkillBounds r u B)
    (hn : 0 < N) (hs : SkillSup u U) :
    0 < r * N / U ∧ Converges (fun x => N / B x) (r * N / U) := by
  have hr := hb.rate
  have hu : 0 < U := by
    have := hb.skill 0 (by grind)
    have := hs.1 0 (by grind)
    grind
  let L := r * N / U
  have hL : 0 < L := by
    unfold L
    rw [Field.div_eq_mul_inv, lt_mul_inv_iff_mul_lt _ _ hu]
    have := mul_pos hr hn
    grind
  have eq : L * U = r * N := Field.div_mul_cancel (by grind)
  refine ⟨hL, ?_⟩
  intro ε he
  have hp : 0 < L + ε := by grind
  have hd : r * N / (L + ε) < U := by
    rw [Field.div_eq_mul_inv, mul_inv_lt_iff_lt_mul _ _ hp,
        show U * (L + ε) = L * U + U * ε by grind]
    have := mul_pos hu he
    grind
  obtain ⟨t, ht, h⟩ := hs.2 _ hd
  obtain ⟨X, hX, hh⟩ := E.skill_eventual hb ht h
  refine ⟨X, hX, ?_⟩
  intro x hx
  have hx' : 0 < x := by grind
  have hy := hb.positive x hx'
  have hlo : L ≤ N / B x := by
    rw [Field.div_eq_mul_inv, le_mul_inv_iff_mul_le _ _ hy]
    apply (mul_le_mul_iff_of_pos_left hr).mp
    have h1 := hb.upper x hx'
    have h2 := hs.1 x (by grind)
    have h3 := (mul_le_mul_iff_of_pos_left hL).mpr (show r * B x ≤ U by grind)
    rw [show r * (L * B x) = L * (r * B x) by grind, ← eq]
    exact h3
  exact ⟨show L - ε < N / B x by grind, share_upper hr hp hy (hh x hx)⟩

theorem unbounded_skill_limit {r N : R} {u B : R → R} (hb : E.SkillBounds r u B)
    (hn : 0 < N) (large : ∀ d, ∃ t, 0 ≤ t ∧ d < u t) :
    Converges (fun x => N / B x) 0 := by
  intro ε he
  obtain ⟨t, ht, h⟩ := large (r * N / ε)
  obtain ⟨X, hX, hh⟩ := E.skill_eventual hb ht h
  refine ⟨X, hX, ?_⟩
  intro x hx
  have hy := hb.positive x (by grind)
  have hpos : 0 < N / B x := by
    rw [Field.div_eq_mul_inv, lt_mul_inv_iff_mul_lt _ _ hy]
    grind
  have := share_upper hb.rate he hy (hh x hx)
  grind

/-- The completeness premise is only needed to obtain a supremum in the bounded case. -/
theorem skill_criterion {r N : R} {u B : R → R} (hb : E.SkillBounds r u B) (hn : 0 < N)
    (complete : (∃ M, ∀ t, 0 ≤ t → u t ≤ M) → ∃ U, SkillSup u U) :
    (∃ L, 0 < L ∧ Converges (fun x => N / B x) L) ↔ ∃ M, ∀ t, 0 ≤ t → u t ≤ M := by
  constructor
  · rintro ⟨L, hL, conv⟩
    by_cases h : ∃ M, ∀ t, 0 ≤ t → u t ≤ M
    · exact h
    have large : ∀ d, ∃ t, 0 ≤ t ∧ d < u t := by
      intro d
      by_cases he : ∃ t, 0 ≤ t ∧ d < u t
      · exact he
      exact False.elim (h ⟨d, fun t ht => by grind⟩)
    have hp : 0 < L / 2 := by
      have := Field.div_mul_cancel (x := L) (show (2 : R) ≠ 0 by grind)
      grind
    obtain ⟨X,hX,h1⟩ := conv _ hp
    obtain ⟨Y,hY,h2⟩ := E.unbounded_skill_limit hb hn large _ hp
    have := (h1 (X+Y) (by grind)).1
    have := (h2 (X+Y) (by grind)).2
    have := Field.div_mul_cancel (x := L) (show (2 : R) ≠ 0 by grind)
    grind
  · intro h
    obtain ⟨U, hs⟩ := complete h
    exact ⟨_, E.bounded_skill_limit hb hn hs⟩

end

/-! ## Training and learning during production -/

/-- Algebraic root before enforcing the nonnegative training constraint. -/
def jointRoot (W : R → R) (x r a b : R) : R :=
  if r = 0 then ((a - b) * x - 1) / (2 * a - b)
  else
    let q := (a - b) / a
    (W (q * E.exp (q + r * (x + 1 / a))) - q) / r - 1 / a

/-- The Lambert formula solves the correct two-slope equation for either sign. -/
theorem joint_equation {W : R → R} (x r : R) (hw : r ≠ 0 → E.LambertLaw W)
    {a b : R} (hb : 0 ≤ b) (hd : b < a) :
    (a - b) * E.window r (x - E.jointRoot W x r a b) =
      1 + a * E.jointRoot W x r a b := by
  have ha : 0 < a := by grind
  have hinv := Field.div_mul_cancel (x := (1 : R)) (show a ≠ 0 by grind)
  unfold jointRoot
  split
  · subst r
    simp only [window, ite_true]
    have := Field.div_mul_cancel (x := (a - b) * x - 1) (show 2 * a - b ≠ 0 by grind)
    grind
  · rename_i hr
    let q := (a - b) / a
    let c := q + r * (x + 1 / a)
    let w := W (q * E.exp c)
    let t := (w - q) / r - 1 / a
    change (a - b) * E.window r (x - t) = 1 + a * t
    have hq : 0 < q := by
      unfold q
      rw [Field.div_eq_mul_inv, lt_mul_inv_iff_mul_lt _ _ ha]
      grind
    have hqa : q * a = a - b := Field.div_mul_cancel (by grind)
    have hdiv := Field.div_mul_cancel (x := w - q) hr
    have htw : r * (x - t) + w = c := by unfold t c; grind
    have hexp : q * E.exp (r * (x - t)) = w := by
      have he := E.add (r * (x - t)) w
      rw [htw] at he
      have hw' : w * E.exp w = q * E.exp c := hw hr _ (mul_pos hq (E.pos c))
      have := E.pos w
      grind
    have hwin := E.window_mul r (x - t)
    have hlin : q * E.window r (x - t) = (w - q) / r := by grind
    rw [← hqa, show q * a * E.window r (x - t) = a * (q * E.window r (x - t)) by grind,
        hlin]
    unfold t
    grind

/-- Unweighted marginal gain on the diagonal at training time y. -/
def margin (x r a b y : R) : R := (a - b) * E.window r (x - y) - (1 + a * y)

theorem margin_decreases (x r : R) {a b y z : R} (hb : 0 ≤ b) (hd : b < a) (h : y < z) :
    E.margin x r a b z < E.margin x r a b y := by
  have := (mul_lt_mul_iff_of_pos_left (show 0 < a - b by grind)).mpr
    (E.window_mono r (show x - z < x - y by grind))
  have := (mul_lt_mul_iff_of_pos_left (show 0 < a by grind)).mpr h
  unfold margin
  grind

/-- A crossing determines the policy, including the boundary at the threshold. -/
def Crossing (x r a b τ : R) : Prop :=
  0 ≤ τ ∧ τ < x ∧ ∀ y, 0 ≤ y → y ≤ x →
    (y < τ → 0 < E.margin x r a b y) ∧ (τ < y → E.margin x r a b y < 0) ∧
    (y = τ → E.margin x r a b y ≤ 0)

theorem joint_immediate {x r a b : R} (hx : 0 < x) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hlow : a - b ≤ E.critical x r) : E.Crossing x r a b 0 := by
  refine ⟨by grind, hx, ?_⟩
  intro y hy hyx
  have h0 : E.margin x r a b 0 ≤ 0 := by
    unfold critical at hlow
    rw [Field.div_eq_mul_inv, le_mul_inv_iff_mul_le _ _ (E.window_pos r hx)] at hlow
    unfold margin
    grind
  refine ⟨by grind, ?_, by grind⟩
  intro hp
  by_cases hd : b < a
  · have := E.margin_decreases x r hb hd hp
    grind
  have hwin : 0 ≤ E.window r (x - y) := by
    by_cases h : y = x
    · rw [show x - y = 0 by grind, E.window_zero]
      grind
    have := E.window_pos r (show 0 < x - y by grind)
    grind
  have h1 := mul_nonneg (show 0 ≤ b - a by grind) hwin
  have h2 := mul_nonneg ha hy
  unfold margin
  rw [show (a-b) * E.window r (x-y) = -((b-a) * E.window r (x-y)) by grind]
  grind

theorem joint_interior {W : R → R} {x r a b : R} (hw : r ≠ 0 → E.LambertLaw W)
    (hx : 0 < x) (hb : 0 ≤ b) (hhigh : E.critical x r < a - b) :
    0 < E.jointRoot W x r a b ∧ E.Crossing x r a b (E.jointRoot W x r a b) := by
  let t := E.jointRoot W x r a b
  have hp := E.window_pos r hx
  have hc : 0 < E.critical x r := by
    unfold critical
    rw [Field.div_eq_mul_inv, lt_mul_inv_iff_mul_lt _ _ hp]
    grind
  have hd : b < a := by grind
  have ht : E.margin x r a b t = 0 := by
    unfold margin
    rw [show (a - b) * E.window r (x - t) = 1 + a * t from E.joint_equation x r hw hb hd]
    grind
  have h0 : 0 < E.margin x r a b 0 := by
    unfold critical at hhigh
    rw [Field.div_eq_mul_inv, mul_inv_lt_iff_lt_mul _ _ hp] at hhigh
    unfold margin
    grind
  have hx' : E.margin x r a b x < 0 := by
    unfold margin
    rw [show x - x = 0 by grind, E.window_zero]
    have := mul_pos (show 0 < a by grind) hx
    grind
  have hpos : 0 < t := by
    by_cases h : t < 0
    · have := E.margin_decreases x r hb hd h
      grind
    grind
  have htx : t < x := by
    by_cases h : x < t
    · have := E.margin_decreases x r hb hd h
      grind
    grind
  refine ⟨hpos, by grind, htx, ?_⟩
  intro y _ _
  refine ⟨?_, ?_, by grind⟩
  · intro h
    have := E.margin_decreases x r hb hd h
    grind
  · intro h
    have := E.margin_decreases x r hb hd h
    grind

/-- Marginal gain F(t,y) for taking the y-th unit of training at t. -/
def F (x r a b t y : R) : R :=
  E.exp (r * t) * ((a - b) * E.window r (x - t) - (1 + b * t + (a - b) * y))

omit [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem F_diagonal (x r a b y : R) :
    E.F x r a b y y = E.exp (r * y) * E.margin x r a b y := by
  unfold F margin
  rw [show 1 + b * y + (a - b) * y = 1 + a * y by grind]

omit [DecidableEq R] in
private theorem scaled_crossing {p q A B L M d : R} (hp : 0 < p) (hq : 0 < q)
    (ha : 0 < A) (hab : A ≤ B) (hl : 0 ≤ L) (hlm : L < M)
    (htail : p * L < q * M) (h : 0 ≤ p * (d * L - B)) :
    p * (d * L - B) < q * (d * M - A) := by
  have hL : 0 < L := by
    by_cases hz : L = 0
    · rw [hz, show d*0-B = -B by grind] at h
      have := mul_neg_of_pos_of_neg hp (show -B < 0 by grind)
      grind
    grind
  have ha' := (mul_lt_mul_iff_of_pos_left ha).mpr hlm
  have hb' := (mul_le_mul_iff_of_pos_right (show 0 < M by grind)).mpr hab
  have hprod := (mul_lt_mul_iff_of_pos_left (mul_pos hp hq)).mpr
    (show d*L*M - B*M < d*M*L - A*L by
      rw [show d*L*M = d*M*L by grind]
      grind)
  have cmp : p * (d * L - B) * (q * M) < q * (d * M - A) * (p * L) := by
    rw [show p * (d*L-B) * (q*M) = p * q * (d*L*M - B*M) by grind,
        show q * (d*M-A) * (p*L) = p * q * (d*M*L - A*L) by grind]
    exact hprod
  apply (mul_lt_mul_iff_of_pos_right (mul_pos hp hL)).mp
  by_cases hpos : 0 < p * (d * L - B)
  · have := (mul_lt_mul_iff_of_pos_left hpos).mpr htail
    grind
  rw [show p * (d * L - B) = 0 by grind] at cmp ⊢
  grind

/-- Delaying training strictly reduces a nonnegative gain, for either sign of the rate. -/
theorem earlier_training {x r a b t y : R} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hy : 0 ≤ y) (hyt : y < t) (ht : t ≤ x) (h : 0 ≤ E.F x r a b t y) :
    E.F x r a b t y < E.F x r a b y y := by
  rw [E.F_diagonal]
  unfold F margin
  apply scaled_crossing (E.pos _) (E.pos _) _ _ _ _ _ h
  · have := mul_nonneg ha hy
    grind
  · have := mul_nonneg hb (show 0 ≤ t-y by grind)
    rw [show 1 + b * t + (a-b)*y = 1 + a*y + b * (t-y) by grind]
    grind
  · by_cases he : t = x
    · rw [show x-t = 0 by grind, E.window_zero]
      grind
    have := E.window_pos r (show 0 < x-t by grind)
    grind
  · exact E.window_mono r (by grind)
  · have hy' := E.window_add r y (x-y)
    have ht' := E.window_add r t (x-t)
    rw [show y + (x-y) = x by grind] at hy'
    rw [show t + (x-t) = x by grind] at ht'
    have := E.window_mono r hyt
    grind

/-- How much a training level y contributes. A missing level contributes zero.
A present level carries the time when cumulative training first reached y. -/
def density (x r a b y : R) : Option R → R
  | none => 0
  | some t => E.F x r a b t y

noncomputable def initialBlock (τ y : R) : Option R := by
  classical
  exact if y < τ then some y else none

/-- A level cannot be reached before its own duration has elapsed. -/
def feasible (x y : R) (choice : Option R) : Prop :=
  ∀ t, choice = some t → y ≤ t ∧ t ≤ x

/-- The pointwise maximum and its equality case away from the switch. -/
theorem level_optimal {x r a b τ y : R} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (cross : E.Crossing x r a b τ) (hy : 0 ≤ y) (hyx : y ≤ x)
    {choice : Option R} (allowed : feasible x y choice) :
    E.density x r a b y choice ≤ E.density x r a b y (initialBlock τ y) ∧
    (E.density x r a b y choice = E.density x r a b y (initialBlock τ y) →
      y ≠ τ → choice = initialBlock τ y) := by
  obtain ⟨before, after, atSwitch⟩ := cross.2.2 y hy hyx
  have pos : y < τ → 0 < E.F x r a b y y := by
    intro h
    rw [E.F_diagonal]
    exact mul_pos (E.pos _) (before h)
  have neg : τ < y → E.F x r a b y y < 0 := by
    intro h
    rw [E.F_diagonal]
    exact mul_neg_of_pos_of_neg (E.pos _) (after h)
  have weak : τ ≤ y → E.F x r a b y y ≤ 0 := by
    intro h
    by_cases he : y = τ
    · rw [E.F_diagonal]
      have := (mul_le_mul_iff_of_pos_left (E.pos (r*y))).mpr (atSwitch he)
      grind
    have := neg (by grind)
    grind
  unfold initialBlock
  split
  · rename_i hyτ
    have hp := pos hyτ
    cases choice with
    | none => simp only [density]; grind
    | some t =>
      obtain ⟨hyt, htx⟩ := allowed t rfl
      simp only [density]
      by_cases he : t = y
      · grind
      by_cases ht : 0 ≤ E.F x r a b t y
      · have := E.earlier_training ha hb hy (show y < t by grind) htx ht
        grind
      grind
  · rename_i hyτ
    have hn := weak (by grind)
    cases choice with
    | none => simp only [density]; grind
    | some t =>
      obtain ⟨hyt, htx⟩ := allowed t rfl
      simp only [density]
      by_cases he : t = y
      · subst t
        refine ⟨hn, ?_⟩
        intro hzero hne
        have := neg (by grind)
        grind
      by_cases ht : 0 ≤ E.F x r a b t y
      · have := E.earlier_training ha hb hy (show y < t by grind) htx ht
        grind
      grind

/-- Abstract finite-interval integration facts. Using a relation restricts the comparison
to functions with integrals. AE is almost everywhere on the interval [0,x]. -/
structure IntegralOrder (x : R) where
  integrates : (R → R) → R → Prop
  AE : (R → Prop) → Prop
  comparison : ∀ {f g I J}, integrates f I → integrates g J →
    (∀ y, 0 ≤ y → y ≤ x → f y ≤ g y) →
    I ≤ J ∧ (I = J → AE (fun y => f y = g y))
  except_point : ∀ {p q}, AE p → ∀ c : R,
    (∀ y, 0 ≤ y → y ≤ x → y ≠ c → p y → q y) → AE q

/-- Normalized gain integrand indexed by cumulative training, rather than clock time. -/
def gains (x r a b : R) (plan : R → Option R) (y : R) : R :=
  E.density x r a b y (plan y)

/-- Global optimality in cumulative coordinates. The two integration hypotheses supply
the change of variables for the given plan and the initial block respectively. -/
theorem allocation_optimal {x r a b τ : R} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (cross : E.Crossing x r a b τ) (μ : IntegralOrder x)
    {plan : R → Option R} (allowed : ∀ y, 0 ≤ y → y ≤ x → feasible x y (plan y))
    {J Jstar : R} (gain : μ.integrates (E.gains x r a b plan) J)
    (star : μ.integrates (E.gains x r a b (initialBlock τ)) Jstar) :
    J ≤ Jstar ∧ (J = Jstar → μ.AE (fun y => plan y = initialBlock τ y)) := by
  have h := fun y hy hx => E.level_optimal ha hb cross hy hx (allowed y hy hx)
  obtain ⟨hbound, he⟩ := μ.comparison gain star (fun y hy hx => (h y hy hx).1)
  refine ⟨hbound, ?_⟩
  intro heq
  apply μ.except_point (he heq) τ
  intro y hy hx hne hsame
  exact (h y hy hx).2 hsame hne

/-- One switch, given by the two-rate formula exactly when the threshold is exceeded.
Lambert's identity is only used in the nonzero-rate interior case. -/
theorem joint_switch {W : R → R} {x r a b : R}
    (hx : 0 < x) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hw : E.critical x r < a - b → r ≠ 0 → E.LambertLaw W) :
    ∃ τ, E.Crossing x r a b τ ∧
      (0 < τ ↔ E.critical x r < a - b) ∧ (0 < τ → τ = E.jointRoot W x r a b) := by
  by_cases high : E.critical x r < a - b
  · obtain ⟨hp, hc⟩ := E.joint_interior (hw high) hx hb high
    exact ⟨_, hc, ⟨fun _ => high, fun _ => hp⟩, fun _ => rfl⟩
  exact ⟨0, E.joint_immediate hx ha hb (by grind), by grind, by grind⟩

/-! ## A rational enclosure for the headline percentage -/

section
omit [DecidableEq R]

/-- Square a positive lower bound at a fixed precision of 12 decimal places. -/
private theorem squareLower {x y n m : R}
    (h : x ≤ 1000000000000 * E.exp (n / 16384))
    (hx : 0 < x) (hsq : y * 1000000000000 ≤ x * x) (hm : n + n = m) :
    y ≤ 1000000000000 * E.exp (m / 16384) := by
  let z := 1000000000000 * E.exp (n / 16384)
  have hz : 0 < z := by unfold z; grind
  have hl := (mul_le_mul_iff_of_pos_left hx).mpr h
  have hr := (mul_le_mul_iff_of_pos_right hz).mpr h
  apply (mul_le_mul_iff_of_pos_right (show (0 : R) < 1000000000000 by grind)).mp
  rw [show m / 16384 = n / 16384 + n / 16384 by
        rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]; grind,
      E.add, show 1000000000000 * (E.exp (n / 16384) * E.exp (n / 16384)) * 1000000000000 =
        z * z by unfold z; grind]
  change x * x ≤ x * z at hl
  change x * z ≤ z * z at hr
  grind

private theorem expOne :
    (2718198852772 : R) ≤ 1000000000000 * E.exp 1 := by
  have h0 : (1000061035156 : R) ≤ 1000000000000 * E.exp (1 / 16384) := by
    have ht := (mul_le_mul_iff_of_pos_left (show (0 : R) < 1000000000000 by grind)).mpr
      (E.tangent (1 / 16384))
    have := Field.div_mul_cancel (x := (1 : R)) (show (16384 : R) ≠ 0 by grind)
    rw [show 1000000000000 * (1 + 1 / (16384 : R)) =
      1000000000000 + 1000000000000 * (1 / 16384) by grind] at ht
    grind
  have h1 := E.squareLower h0 (y := 1000122074037) (m := 2) (by grind) (by grind) (by grind)
  clear h0
  have h2 := E.squareLower h1 (y := 1000244162976) (m := 4) (by grind) (by grind) (by grind)
  clear h1
  have h3 := E.squareLower h2 (y := 1000488385567) (m := 8) (by grind) (by grind) (by grind)
  clear h2
  have h4 := E.squareLower h3 (y := 1000977009654) (m := 16) (by grind) (by grind) (by grind)
  clear h3
  have h5 := E.squareLower h4 (y := 1001954973855) (m := 32) (by grind) (by grind) (by grind)
  clear h4
  have h6 := E.squareLower h5 (y := 1003913769632) (m := 64) (by grind) (by grind) (by grind)
  clear h5
  have h7 := E.squareLower h6 (y := 1007842856856) (m := 128) (by grind) (by grind) (by grind)
  clear h6
  have h8 := E.squareLower h7 (y := 1015747224115) (m := 256) (by grind) (by grind) (by grind)
  clear h7
  have h9 := E.squareLower h8 (y := 1031742423297) (m := 512) (by grind) (by grind) (by grind)
  clear h8
  have h10 := E.squareLower h9 (y := 1064492428030) (m := 1024) (by grind) (by grind) (by grind)
  clear h9
  have h11 := E.squareLower h10 (y := 1133144129333) (m := 2048) (by grind) (by grind) (by grind)
  clear h10
  have h12 := E.squareLower h11 (y := 1284015617841) (m := 4096) (by grind) (by grind) (by grind)
  clear h11
  have h13 := E.squareLower h12 (y := 1648696106859) (m := 8192) (by grind) (by grind) (by grind)
  clear h12
  have h14 := E.squareLower h13 (y := 2718198852772) (m := 16384) (by grind) (by grind) (by grind)
  clear h13
  rw [show (16384 : R) / 16384 = 1 by
    have := Field.div_mul_cancel (x := (16384 : R)) (show (16384 : R) ≠ 0 by grind)
    grind] at h14
  exact h14

private theorem expNegOne :
    (367868207269 : R) ≤ 1000000000000 * E.exp (-1) := by
  have h0 : (999938964843 : R) ≤ 1000000000000 * E.exp ((-1) / 16384) := by
    have ht := (mul_le_mul_iff_of_pos_left (show (0 : R) < 1000000000000 by grind)).mpr
      (E.tangent ((-1) / 16384))
    have := Field.div_mul_cancel (x := ((-1) : R)) (show (16384 : R) ≠ 0 by grind)
    rw [show 1000000000000 * (1 + (-1) / (16384 : R)) =
      1000000000000 + 1000000000000 * ((-1) / 16384) by grind] at ht
    grind
  have h1 := E.squareLower h0 (y := 999877933411) (m := (-2)) (by grind) (by grind) (by grind)
  clear h0
  have h2 := E.squareLower h1 (y := 999755881722) (m := (-4)) (by grind) (by grind) (by grind)
  clear h1
  have h3 := E.squareLower h2 (y := 999511823037) (m := (-8)) (by grind) (by grind) (by grind)
  clear h2
  have h4 := E.squareLower h3 (y := 999023884390) (m := (-16)) (by grind) (by grind) (by grind)
  clear h3
  have h5 := E.squareLower h4 (y := 998048721581) (m := (-32)) (by grind) (by grind) (by grind)
  clear h4
  have h6 := E.squareLower h5 (y := 996101250649) (m := (-64)) (by grind) (by grind) (by grind)
  clear h5
  have h7 := E.squareLower h6 (y := 992217701544) (m := (-128)) (by grind) (by grind) (by grind)
  clear h6
  have h8 := E.squareLower h7 (y := 984495967257) (m := (-256)) (by grind) (by grind) (by grind)
  clear h7
  have h9 := E.squareLower h8 (y := 969232309545) (m := (-512)) (by grind) (by grind) (by grind)
  clear h8
  have h10 := E.squareLower h9 (y := 939411269865) (m := (-1024)) (by grind) (by grind) (by grind)
  clear h9
  have h11 := E.squareLower h10 (y := 882493533949) (m := (-2048)) (by grind) (by grind) (by grind)
  clear h10
  have h12 := E.squareLower h11 (y := 778794837461) (m := (-4096)) (by grind) (by grind) (by grind)
  clear h11
  have h13 := E.squareLower h12 (y := 606521398855) (m := (-8192)) (by grind) (by grind) (by grind)
  clear h12
  have h14 := E.squareLower h13 (y := 367868207269) (m := (-16384)) (by grind) (by grind) (by grind)
  clear h13
  rw [show ((-16384) : R) / 16384 = (-1) by
    have := Field.div_mul_cancel (x := ((-16384) : R)) (show (16384 : R) ≠ 0 by grind)
    grind] at h14
  exact h14

/-- The exact floor is above 63.21% and below the rounding midpoint 63.215%. -/
theorem percentage :
    (6321 : R) / 10000 < 1 - E.exp (-1) ∧ 1 - E.exp (-1) < (12643 : R) / 20000 := by
  have h1 := E.expOne
  have h2 := E.expNegOne
  have inv : E.exp (-1) * E.exp 1 = 1 := by
    rw [← E.add, show -(1 : R) + 1 = 0 by grind, E.zero]
  have hl := (mul_le_mul_iff_of_pos_left (E.pos (-1))).mpr h1
  rw [show E.exp (-1) * (1000000000000 * E.exp 1) = 1000000000000 by grind] at hl
  rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv,
      mul_inv_lt_iff_lt_mul _ _ (show (0 : R) < 10000 by grind),
      lt_mul_inv_iff_mul_lt _ _ (show (0 : R) < 20000 by grind)]
  grind

end

/-- The headline comparison directly in terms of the two cumulative outputs.
Both students use the same positive scale and fixed ability. Growth is one
per year. The ratio for the last year exceeds 63.21% for every horizon x > 1. -/
theorem deepsleep_guarantee {A₀ x α : R} (hA : 0 < A₀) (hx : 1 < x) (ha : 0 < α) (n : R) :
    let share := E.work A₀ n x 1 α 1 / E.work A₀ n x 1 α x
    share = E.S x ∧ (6321 : R) / 10000 < share ∧ share < 1 := by
  have xp : 0 < x := by grind
  have scale : α / α = 1 := by
    have h := Field.div_mul_cancel (x := α) (show α ≠ 0 by grind)
    grind
  dsimp only
  rw [E.ratio hA xp ha, scale, ← E.S_eq_share xp]
  have := E.S_bounds hx
  have := E.percentage
  grind

end Exponential
end DeepSleep
