module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonBinaryTransfer
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonAdjacent
import Mathlib.Tactic

/-!
# Changing the aspect of a periodic Wilson box

All lengths in a test have the same integer unit k. A certificate keeps a
second reference time m, which is allowed to change independently. On
enlarging a spatial side, this is the old size of the side. The finite
inequalities involve only the two masses of a binary distribution.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonShapeTwo.Aspect

open WilsonThermal BinaryTransfer Set
open TruthMines.Core.OperatorTheory.OsterwalderSchrader

def scale (t m : ℕ) := (m : ℝ) / t

def headMass (x : ℝ) := 1 / (1+x)

theorem head_range {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ 1) : headMass x ∈ Icc (1/2) 1 := by
  unfold headMass
  have hx' : 0 < 1+x := by linarith
  constructor
  · apply one_div_le_one_div_of_le hx'
    linarith
  · exact (div_le_iff₀ hx').mpr (by linarith)

theorem peak {x q : ℝ} (hx : 0 ≤ x) : peaked q (headMass x) = headMass (x^q) := by
  have hv : 0 < 1+x := by positivity
  have ha : 1-headMass x = x/(1+x) := by unfold headMass; field_simp; ring
  have hb : 0 ≤ x^q := Real.rpow_nonneg hx _
  have hw := Real.rpow_pos_of_pos hv q
  unfold peaked rank
  rw [ha]
  unfold headMass
  rw [Real.div_rpow zero_le_one hv.le, Real.one_rpow, Real.div_rpow hx hv.le]
  field_simp

variable {k t m u l : ℕ} [NeZero k] [NeZero t] [NeZero m] [NeZero u] [NeZero l]

omit [NeZero m] in
theorem bigger (h : t < m) : 1 < scale t m := by
  have ht : (0 : ℝ) < t := by exact_mod_cast NeZero.pos t
  rw [scale, one_lt_div ht]
  exact_mod_cast h

omit [NeZero l] [NeZero m] in
theorem larger (h : m < l) : scale t m < scale t l := by
  have ht : (0 : ℝ) < t := by exact_mod_cast NeZero.pos t
  exact div_lt_div_of_pos_right (by exact_mod_cast h) ht

omit [NeZero m] [NeZero u] in
theorem compose : scale t m / scale t u = scale u m := by
  exact div_div_div_cancel_right₀ (by exact_mod_cast (NeZero.ne t)) _ _

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : ThermalTransfer H)

theorem list_top : ∃ i, ∀ j, T.mass (t*k) j ≤ T.mass (t*k) i := by
  obtain ⟨i, _, hi⟩ := T.exists_top
  exact ⟨i, fun j => div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (T.nonneg _) (hi j) _) (T.pos _ (NeZero.pos _)).le⟩

theorem moments : HasSum (fun j => T.mass (t*k) j ^ scale t m)
    (T.Z (m*k) / T.Z (t*k) ^ scale t m) := by
  refine ((T.powers (m*k) (NeZero.pos _)).div_const (T.Z (t*k) ^ scale t m)).congr_fun
    fun j => ?_
  have ht : (0 : ℝ) < t := by exact_mod_cast NeZero.pos t
  have e : ((t*k:ℕ):ℝ) * scale t m = ((m*k:ℕ):ℝ) := by
    unfold scale
    push_cast
    field_simp
  unfold ThermalTransfer.mass
  rw [Real.div_rpow (pow_nonneg (T.nonneg _) _) (T.pos _ (NeZero.pos _)).le,
    ← Real.rpow_natCast_mul (T.nonneg j), e, Real.rpow_natCast]

omit [NeZero m] in
theorem compare_rpow {A B : ℝ} (ha : 0 < A) (hb : 0 < B)
    (h : A^t ≤ B^m) : A ≤ B ^ scale t m := by
  apply (pow_le_pow_iff_left₀ ha.le (Real.rpow_pos_of_pos hb _).le (NeZero.ne t)).mp
  have ht : (0 : ℝ) < t := by exact_mod_cast NeZero.pos t
  rw [scale, ← Real.rpow_mul_natCast hb.le, div_mul_cancel₀ _ ht.ne', Real.rpow_natCast]
  exact h

variable {N b c a : ℕ} [NeZero a] [NeZero b] [NeZero c] {β x y : ℝ}

def test (N : ℕ) (β : ℝ) (k t m a b c : ℕ)
    [NeZero k] [NeZero t] [NeZero m] [NeZero a] [NeZero b] [NeZero c] (x : ℝ) : Prop :=
  rank (scale t m) (headMass x) ≤ box N β (m*k) (a*k) (b*k) (c*k) /
    box N β (t*k) (a*k) (b*k) (c*k) ^ scale t m

theorem renew (hβ : 0 ≤ β) (ht : t < m) (hl : m < l)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (h : test N β k t m a b c x) :
    test N β k t l a b c x := by
  let W := transfer N (axes (a*k) (b*k) (c*k)) hβ
  obtain ⟨i, hi⟩ := list_top (k := k) (t := t) W
  unfold test at h ⊢
  rw [← to_box _ _ _ _ _ hβ, ← to_box _ _ _ _ _ hβ] at h ⊢
  exact power_above (W.hasSum_mass (NeZero.pos _)) (W.mass_nonneg (NeZero.pos _)) hi
    (bigger ht) (moments W) (head_range hx hx') h (larger hl) (moments W)

theorem later (hβ : 0 ≤ β) (htu : t < u) (hum : u < m)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (hxy : x^u ≤ y^t) (h : test N β k t m a b c x) :
    test N β k u m a b c y := by
  let W := transfer N (axes (a*k) (b*k) (c*k)) hβ
  obtain ⟨i, hi⟩ := list_top (k := k) (t := t) W
  unfold test at h ⊢
  rw [← to_box _ _ _ _ _ hβ, ← to_box _ _ _ _ _ hβ] at h ⊢
  have hyx : x ^ scale t u ≤ y := by
    apply (pow_le_pow_iff_left₀ (Real.rpow_nonneg hx _) hy (NeZero.ne t)).mp
    have ht : (0 : ℝ) < t := by exact_mod_cast NeZero.pos t
    rw [scale, ← Real.rpow_mul_natCast hx, div_mul_cancel₀ _ ht.ne', Real.rpow_natCast]
    exact hxy
  have ht := time_step (W.hasSum_mass (NeZero.pos _)) (W.mass_nonneg (NeZero.pos _)) hi
    (W.pos _ (NeZero.pos _)) (W.pos _ (NeZero.pos _)) (W.pos _ (NeZero.pos _))
    (bigger (htu.trans hum)) (moments W) (head_range hx hx') h
    (bigger htu) (larger hum) (moments W)
  rw [compose, peak hx] at ht
  refine le_trans ((rank_strict (bigger hum)).monotoneOn (head_range hy hy')
    (head_range (Real.rpow_nonneg hx _) (hyx.trans hy')) ?_) ht
  exact one_div_le_one_div_of_le (by positivity) (by linarith only [hyx])

/-- A lower moment bound with reference l buys one side change.
The side is moved to the end of the argument list. -/
theorem switch_side (hβ : 0 ≤ β) (hl : m < l)
    (h : rank (scale t m) (headMass y) ≤ box N β (l*k) (m*k) (b*k) (c*k) /
      box N β (t*k) (m*k) (b*k) (c*k) ^ scale t l) :
    test N β k t m b c l y := by
  have hr := (transfer N (axes (t*k) (b*k) (c*k)) hβ).moment_Z
    (NeZero.pos (m*k)) (NeZero.pos (l*k)) (NeZero.pos m) hl.le (by ring)
  rw [to_box, to_box, switch N β (t*k) (l*k), switch N β (t*k) (m*k)] at hr
  unfold test
  rw [cycle N β (m*k) (l*k), cycle N β (t*k) (l*k), ← switch N β (m*k) (l*k)]
  refine h.trans (div_le_div_of_nonneg_left (box_pos _ _ _ _ _ _).le
    (Real.rpow_pos_of_pos (box_pos _ _ _ _ _ _) _) ?_)
  have ht : (0 : ℝ) < t := by exact_mod_cast NeZero.pos t
  apply (pow_le_pow_iff_left₀ (Real.rpow_nonneg (box_pos _ _ _ _ _ _).le _)
    (Real.rpow_nonneg (box_pos _ _ _ _ _ _).le _) (NeZero.ne t)).mp
  simp only [scale, ← Real.rpow_mul_natCast (box_pos _ _ _ _ _ _).le,
    div_mul_cancel₀ _ ht.ne', Real.rpow_natCast]
  exact hr

theorem side (hβ : 0 ≤ β) (ht : t < m) (hl : m < l) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hc : rank (scale t m) (headMass y) ≤ rank (scale t l) (headMass x))
    (h : test N β k t m m b c x) : test N β k t m b c l y :=
  switch_side hβ hl (hc.trans (renew hβ ht hl hx hx' h))

theorem entry (hβ : 0 ≤ β) (hl : m < l) (hs : l ≤ 2*t) (hx : 0 ≤ x)
    (hc : rank (scale t m) (headMass y) ≤ headMass x ^ scale t l)
    (h : ratio N β (t*k) (m*k) (b*k) (c*k) ≤ (1+x)^2) :
    test N β k t m b c l y := by
  apply switch_side hβ hl
  refine hc.trans ?_
  let W := transfer N (axes (m*k) (b*k) (c*k)) hβ
  have hq := W.moment_Z (NeZero.pos (l*k)) (NeZero.pos (2*(t*k))) (NeZero.pos l)
    hs (by ring)
  rw [to_box, to_box] at hq
  unfold ratio at h
  have h₂ := (div_le_iff₀ (box_pos _ _ _ _ _ _)).mp h
  have hp := pow_le_pow_left₀ (sq_nonneg _) h₂ l
  rw [mul_pow] at hp
  refine (le_div_iff₀ (Real.rpow_pos_of_pos (box_pos _ _ _ _ _ _) _)).mpr ?_
  have he : 0 < headMass x := by unfold headMass; positivity
  rw [← Real.mul_rpow he.le (box_pos _ _ _ _ _ _).le]
  apply (pow_le_pow_iff_left₀
    (Real.rpow_nonneg (mul_nonneg he.le (box_pos _ _ _ _ _ _).le) _)
    (box_pos _ _ _ _ _ _).le (NeZero.ne (2*t))).mp
  have ht : (0 : ℝ) < t := by exact_mod_cast NeZero.pos t
  have heq : scale t l * ((2*t:ℕ):ℝ) = ((2*l:ℕ):ℝ) := by
    unfold scale
    push_cast
    field_simp
  rw [← Real.rpow_mul_natCast (mul_nonneg he.le (box_pos _ _ _ _ _ _).le), heq,
    Real.rpow_natCast, mul_pow, headMass, div_pow, one_pow, one_div, inv_mul_le_iff₀
      (by positivity), pow_mul, pow_mul]
  exact hp.trans (mul_le_mul_of_nonneg_left hq (by positivity))

/-- At aspect two one can rejoin the established propagation theorem. -/
theorem close (hx : 0 ≤ x)
    (h : test N β k t (2*t) (2*t) (2*t) (2*t) x) :
    seam N β (t*k) ≤ 2*x := by
  have ht : (0 : ℝ) < t := by exact_mod_cast NeZero.pos t
  have hr : scale t (2*t) = 2 := by
    unfold scale
    push_cast
    field_simp
  have hp := box_pos N β (t*k) (2*(t*k)) (2*(t*k)) (2*(t*k))
  have hq := box_pos N β (2*(t*k)) (2*(t*k)) (2*(t*k)) (2*(t*k))
  have hx' : 0 < 1+x := by positivity
  have hsq : ratio N β (t*k) (2*(t*k)) (2*(t*k)) (2*(t*k)) ≤ (1+x)^2 := by
    unfold test at h
    simp only [hr, rank, Real.rpow_two, Nat.mul_assoc] at h
    have h₁ := le_trans (le_add_of_nonneg_right (sq_nonneg _)) h
    rw [headMass, div_pow, one_pow, div_le_div_iff₀ (pow_pos hx' _) (pow_pos hp _),
      one_mul, mul_comm _ ((1+x)^2)] at h₁
    exact (div_le_iff₀ hq).mpr h₁
  unfold seam
  refine le_trans (Real.log_le_log (ratio_pos _ _ _ _ _ _) hsq) ?_
  rw [Real.log_pow]
  push_cast
  linarith only [Real.log_le_sub_one_of_pos hx']

theorem exit_fast {L : ℕ} [NeZero L] {r : ℝ} (hβ : 0 ≤ β) (hx : 0 ≤ x) (hx' : x ≤ 0.015)
    (h : test N β k (2*t) (2*(2*t)) (2*(2*t)) (2*(2*t)) (2*(2*t)) x)
    (hr : 0 ≤ r) (hrt : r*↑(2*(t*k)) ≤ 0.276) (hL : 2*(2*(t*k)) ≤ L) :
    Anchor N hβ L (Real.exp (-r)) := by
  have he := close hx h
  simp only [Nat.mul_assoc] at he
  exact even_fast_rate hβ (he.trans (by linarith)) hr hrt hL

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonShapeTwo.Aspect

