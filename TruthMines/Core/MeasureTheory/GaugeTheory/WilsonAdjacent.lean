module

public import TruthMines.Core.MeasureTheory.GaugeTheory.ThermalAdjacent
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonShapeGap

/-!
# A single Wilson test on a nearly cubical torus

Time is n blocks and each spatial side is n+1 blocks. The proof
enlarges the spatial sides successively to twice the time, then uses
shape-two propagation. There is no divisibility requirement on later
spatial sizes. The test itself compares time n to time 2n.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonShapeTwo

open WilsonThermal
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.ThermalTransfer

variable {N n m s a b c L : ℕ} [NeZero n] [NeZero m] [NeZero s]
    [NeZero a] [NeZero b] [NeZero c] [NeZero L] {β x y r q : ℝ} {hβ : 0 ≤ β}

theorem Dominated.ratio_le (h : Dominated N hβ n a b c x) :
    ratio N β n a b c ≤ (1+x)^2 := by
  let T := transfer N (axes a b c) hβ
  obtain ⟨i, hi, hx⟩ := h
  have hb := pow_le_pow_left₀ (add_nonneg zero_le_one (T.excitation_nonneg hi (NeZero.pos n)))
    (add_le_add (le_refl 1) hx) 2
  rw [T.excitation_defect hi (NeZero.pos n), to_ratio] at hb
  have hh := mul_nonneg (ratio_pos N β n a b c).le (T.excitation_nonneg hi (NeZero.pos (2*n)))
  linarith only [hb, hh]

/-- The side  m*s  is changed to  2*(n*s)  and moved to the last slot.
Only the old time defect, not the operator norm, is needed in this step. -/
theorem rotate_short (hβ : 0 ≤ β) (hm : m ≤ 2*n)
    (h : ratio N β (n*s) (m*s) b c ≤ r) :
    box N β (n*s) b c (2*(n*s)) ^ m ≤ r^n * box N β (m*s) b c (2*(n*s)) ^ n := by
  have ht := (transfer N (axes (n*s) b c) hβ).moment_Z
    (NeZero.pos (m*s)) (NeZero.pos (2*(n*s))) (NeZero.pos m) hm (by ring)
  rw [to_box, to_box, switch N β (n*s) (2*(n*s)), switch N β (n*s) (m*s)] at ht
  rw [cycle N β (n*s) (2*(n*s)), cycle N β (m*s) (2*(n*s)),
    ← switch N β (m*s) (2*(n*s))]
  apply ht.trans
  unfold ratio at h
  have hh := pow_le_pow_left₀ (ratio_pos N β (n*s) (m*s) b c).le h n
  unfold ratio at hh
  rw [div_pow, ← pow_mul, div_le_iff₀ (pow_pos (box_pos _ _ _ _ _ _) _)] at hh
  exact hh

/-- Two successive refinements of the initial cap on the high power.
All inequalities here only involve natural powers of scalars. -/
def NearStep (n : ℕ) (x y : ℝ) : Prop :=
  ∃ p q : ℝ, 0 ≤ p ∧ p < 1 ∧ 0 ≤ q ∧ q < 1 ∧
    (1+x)^(2*n) ≤ 1+p^n ∧
    (1+x)^(2*n) ≤ 1+(↑(n+1:ℕ)-n*p)*q^n ∧
    (1+x)^(2*n) ≤ 1+(↑(n+1:ℕ)-n*q)*y

theorem NearStep.grow (h : NearStep n x y)
    (hv : ratio N β (n*s) ((n+1)*s) b c ≤ (1+x)^2) (hβ : 0 ≤ β) :
    Dominated N hβ (n*s) b c (2*(n*s)) y := by
  let T := transfer N (axes b c (2*(n*s))) hβ
  have hn := NeZero.pos n
  have hs := NeZero.pos s
  have hu : T.Z (n*s)^(n+1) ≤ (1+x)^(2*n) * T.Z ((n+1)*s)^n := by
    rw [to_box, to_box, pow_mul]
    exact rotate_short hβ (by omega) hv
  obtain ⟨i,hi,hm,he⟩ := T.adjacent_envelope hs hn (Nat.lt_succ_self n) hu
  obtain ⟨p,q,hp,hp',hq,hq',hc,hd,hf⟩ := h
  have hr (z : ℝ) (hz : z < 1) : (n:ℝ)*z < ↑(n+1:ℕ) := by
    rw [Nat.cast_succ]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) hz.le) (lt_add_one _)
  have hb : T.excitation i (n*s) ≤ p^n := by
    have he' := he.trans hc
    rw [Nat.cast_succ] at he'
    linarith only [he', mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) n)]
  have hd' := T.adjacent_sharpen hs hi hn (Nat.lt_succ_self n) hp (hr p hp')
    (by simp : (p^n)^(n+1-n) ≤ p^n) hb (he.trans hd)
  exact ⟨i, hi, T.adjacent_sharpen hs hi hn (Nat.lt_succ_self n) hq (hr q hq')
    (by simp : (q^n)^(n+1-n) ≤ q^n) hd' (he.trans hf)⟩

/-- Table format for raising all three spatial sides. -/
def NearRoute (n : ℕ) (x : ℝ) : Prop :=
  ∃ y z, NearStep n x y ∧ NearStep n y z ∧ NearStep n z 0.015

theorem NearRoute.close (h : NearRoute n x) (hβ : 0 ≤ β)
    (hv : ratio N β (n*s) ((n+1)*s) ((n+1)*s) ((n+1)*s) ≤ (1+x)^2) :
    seam N β (n*s) ≤ 0.03 := by
  obtain ⟨y,z,h1,h2,h3⟩ := h
  have hh := (h3.grow (h2.grow (h1.grow hv hβ).ratio_le hβ).ratio_le hβ).ratio_le
  apply (Real.log_le_iff_le_exp (ratio_pos _ _ _ _ _ _)).mpr
  apply hh.trans
  rw [show (0.03:ℝ) = ↑(2:ℕ) * 0.015 by norm_num, Real.exp_nat_mul]
  apply pow_le_pow_left₀ (by norm_num)
  simpa only [add_comm] using Real.add_one_le_exp (0.015:ℝ)

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonShapeTwo
