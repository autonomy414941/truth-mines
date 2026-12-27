module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonSlabExit
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonCompactWindow

/-!
# Ball renewal for finite Wilson boxes

A state may remember the entire interaction, working coupling, axis
schedule and other data. A transition chooses one child for all scales.
Only the partition functions with shape t × (2t)^3 and (2t)^4 are
needed. The extensive scalar is shared. At the exit the scale can
depend on the state. We keep an explicit bound on the lifted scale
and allow arbitrary changes of state within the class at every step.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonBallBridge

open WilsonSlabExit WilsonShapeTwo

/-- One short torus has volume 8t^4 on the output lattice. -/
def cost (C c : ℝ) (t : ℕ) := 32*C*(t:ℝ)^4 * Real.exp (-c*t)

variable {C c : ℝ} {t d : ℕ}

theorem of_winding {P Q : Pair} {v : ℝ}
    (h : |Real.log P.small - v*(8*(t:ℝ)^4) - Real.log Q.small|
      ≤ C*(8*(t:ℝ)^4) * Real.exp (-c*t))
    (g : |Real.log P.big - v*(16*(t:ℝ)^4) - Real.log Q.big|
      ≤ C*(16*(t:ℝ)^4) * Real.exp (-c*(2*t))) (hc : 0 ≤ c) (hC : 0 ≤ C) :
    Match P Q (cost C c t) := by
  rw [show v*(16*(t:ℝ)^4) = 2*(v*(8*(t:ℝ)^4)) by ring] at g
  apply Match.of_absolute h g
  have hv := Real.exp_le_exp.mpr (show -c*(2*t) ≤ -c*t by nlinarith)
  unfold cost
  linarith only [mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ C*(16*(t:ℝ)^4))]

theorem scale (hd : 2 ≤ d) : 2*(d:ℝ)^4 ≤ (32:ℝ)^(d-1) := by
  have hn : d ≤ 2^(d-1) := by
    have : d-1 < 2^(d-1) := Nat.lt_two_pow_self
    omega
  have hs : 2 ≤ 2^(d-1) := by omega
  have hu : (2:ℝ) ≤ 2^(d-1) := by exact_mod_cast hs
  have hv : (d:ℝ) ≤ 2^(d-1) := by exact_mod_cast hn
  calc
    _ ≤ (2:ℝ)^(d-1) * (2^(d-1))^4 := mul_le_mul hu
      (pow_le_pow_left₀ (by positivity) hv _) (by positivity) (by positivity)
    _ = (32:ℝ)^(d-1) := by rw [← pow_mul, Nat.mul_comm (d-1) 4, pow_mul, ← mul_pow]; norm_num

/-- The bound is summable in the number of descent steps including
mixtures of doubled and larger block sizes. -/
theorem halve (hd : 2 ≤ d) (h : 32 ≤ Real.exp (c*t)) (hC : 0 ≤ C) :
    2 * cost C c (d*t) ≤ cost C c t := by
  have h0 := (scale hd).trans (pow_le_pow_left₀ (by norm_num) h (d-1))
  rw [← Real.exp_nat_mul] at h0
  have hf := mul_le_mul_of_nonneg_right h0 (Real.exp_pos (-c*((d:ℝ)*t))).le
  rw [← Real.exp_add, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one,
    show ((d:ℝ)-1)*(c*t) + -c*(d*t) = -c*t by ring] at hf
  unfold cost
  rw [Nat.cast_mul]
  linarith only [mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ 32*C*(t:ℝ)^4)]

variable {S : Type*}

/-- Membership of the state in the class can be enforced by taking a
subtype. The coupling decrease only needs a positive lower bound.
The terminal condition applies throughout the last overshoot interval. -/
structure Renewal (S : Type*) where
  pair : S → ℕ → Pair
  level : S → ℝ
  top : ℝ
  drop : ℝ
  positive : 0 < drop
  C : ℝ
  c : ℝ
  coeff : 0 ≤ C
  rate : 0 ≤ c
  R : ℕ
  test : ℕ
  hR : 0 < R
  size : 32 ≤ Real.exp (c*R)
  D : ℕ
  hD : 2 ≤ D
  step : ∀ x, top < level x → ∃ y d, 2 ≤ d ∧ d ≤ D ∧ level y ≤ level x - drop ∧
    ∀ t : ℕ, R ≤ t → Match (pair x (d*t)) (pair y t) (cost C c t)
  terminal : ∀ x, level x ≤ top → ∃ t, R ≤ t ∧ t ≤ test ∧
    (pair x t).excess + 2 * cost C c t ≤ 0.03

namespace Renewal

variable (B : Renewal S)

theorem lift (k : ℕ) (x : S) (hk : B.level x ≤ B.top + k*B.drop) :
    ∃ t, B.R ≤ t ∧ t ≤ B.D^k * B.test ∧
      (B.pair x t).excess + 2 * cost B.C B.c t ≤ 0.03 := by
  induction k generalizing x with
  | zero =>
    simp only [CharP.cast_eq_zero, zero_mul, add_zero] at hk
    simpa only [pow_zero, one_mul] using B.terminal x hk
  | succ k ih =>
    by_cases hx : B.level x ≤ B.top
    · obtain ⟨t,ht,ht',hf⟩ := B.terminal x hx
      have hu : 1 ≤ B.D := le_trans (by decide) B.hD
      exact ⟨t, ht, ht'.trans (Nat.le_mul_of_pos_left _
        (pow_pos (by omega : 0 < B.D) _)), hf⟩
    obtain ⟨y,d,hd,hd',hy,hs⟩ := B.step x (lt_of_not_ge hx)
    rw [Nat.cast_succ] at hk
    obtain ⟨t,ht,ht',hf⟩ := ih y (by linarith only [hy,hk])
    have hm := (hs t ht).transport
    have hsize := B.size.trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (by exact_mod_cast ht : (B.R:ℝ) ≤ t) B.rate))
    have hw := halve hd hsize B.coeff
    refine ⟨d*t, ht.trans (Nat.le_mul_of_pos_left t (by omega)), ?_, ?_⟩
    · rw [pow_succ', mul_assoc]
      exact Nat.mul_le_mul hd' ht'
    · linarith only [hm,hw,hf]

theorem reaches (x : S) :
    ∃ t, B.R ≤ t ∧ (B.pair x t).excess + 2 * cost B.C B.c t ≤ 0.03 := by
  obtain ⟨k,hk⟩ := exists_nat_ge ((B.level x - B.top)/B.drop)
  obtain ⟨t,ht,_,hf⟩ := B.lift k x (by
    linarith only [(div_le_iff₀ B.positive).mp hk])
  exact ⟨t,ht,hf⟩

/-- A previous descent may use a different comparison method. Its
allowance is the remaining error envelope evaluated at the lifted time. -/
def Entry (N : ℕ) (β : ℝ) : Prop :=
  ∃ x : S, ∃ a : ℕ, 0 < a ∧ ∀ t : ℕ, B.R ≤ t → ∀ [_h : NeZero (a*t)],
    Match (original N β (a*t)) (B.pair x t) (2 * cost B.C B.c t)

theorem compact {N : ℕ} {K : Set ℝ} (hK : IsCompact K)
    (hb : ∀ β ∈ K, 0 ≤ β) (h : ∀ β ∈ K, B.Entry N β) :
    ∃ r : ℝ, 0 < r ∧ ∃ M : ℕ, ∀ β, ∀ hβ : β ∈ K, ∀ L : ℕ, [NeZero L] →
      M ≤ L → Anchor N (hb β hβ) L (Real.exp (-r)) := by
  apply compact_rate hK hb
  intro β hβ
  obtain ⟨x,a,ha,he⟩ := h β hβ
  obtain ⟨t,ht,hf⟩ := B.reaches x
  let : NeZero (a*t) := ⟨(Nat.mul_pos ha (B.hR.trans_le ht)).ne'⟩
  apply from_test (hb β hβ) (n := a*t)
  exact (he t ht).transport.trans hf

end Renewal

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonBallBridge
