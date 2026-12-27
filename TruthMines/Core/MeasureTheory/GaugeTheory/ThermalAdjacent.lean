module

public import TruthMines.Core.MeasureTheory.GaugeTheory.ThermalExcitation
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Thermal.Top

/-!
# Detecting excitations from two arbitrary trace powers

The exponents need not be multiples of each other. The estimate is
useful when one of them is the spatial extent and the other is only
one step smaller. The loss in this geometry can be reduced by bounding
the high moment of the excitation sum in terms of the low moment.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.ThermalTransfer

variable {n m : ℕ} {x y r u : ℝ}

private theorem one_add_mul (x : ℝ) (hx : 0 ≤ x) (n : ℕ) :
    1 + (n:ℝ)*x ≤ (1+x)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    apply le_trans _ (mul_le_mul_of_nonneg_right ih (by positivity))
    linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg x)]

/-- A lower bound with both moment corrections retained. -/
theorem adjacent_scalar (hnm : n < m) (hy : 0 ≤ y) (hyx : y ≤ x) :
    1 + m*x - n*y ≤ (1+x)^m / (1+y)^n := by
  have hx := hy.trans hyx
  have h : 1+y ≤ (1+x)^(m-n) :=
    (add_le_add (le_refl 1) hyx).trans <| le_self_pow₀
      (by linarith only [hx]) (by omega)
  let w := (x-y)/(1+y)
  have hw : 0 ≤ w := div_nonneg (sub_nonneg.mpr hyx) (by positivity)
  have he : (1+y)*w = x-y := mul_div_cancel₀ _ (by positivity)
  calc
    1 + m*x - n*y = 1 + ↑(m-n:ℕ)*x + n*((1+y)*w) := by
      rw [he, Nat.cast_sub hnm.le]
      ring
    _ ≤ (1+x)^(m-n) + n*((1+x)^(m-n)*w) :=
      add_le_add (one_add_mul x hx _)
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h hw) (by positivity))
    _ = (1+x)^(m-n)*(1+n*w) := by ring
    _ ≤ (1+x)^(m-n)*(1+w)^n :=
      mul_le_mul_of_nonneg_left (one_add_mul w hw _) (by positivity)
    _ = (1+x)^m / (1+y)^n := by
      rw [show 1+w = (1+x)/(1+y) by unfold w; field_simp; ring,
        div_pow, ← mul_div_assoc, ← pow_add, Nat.sub_add_cancel hnm.le]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : ThermalTransfer H) {i : T.Index}

theorem moment_top (hi : 0 < T.value i) (hmx : ∀ j, T.value j ≤ T.value i)
    (hn : 0 < n) (hnm : n ≤ m) : T.excitation i m ≤ T.excitation i n := by
  classical
  apply hasSum_le _ (T.hasSum_excitation hi (hn.trans_le hnm)) (T.hasSum_excitation hi hn)
  intro j
  split
  · exact le_rfl
  exact pow_le_pow_of_le_one (div_nonneg (T.nonneg _) hi.le)
    ((div_le_one hi).mpr (hmx _)) hnm

variable {s : ℕ}

theorem adjacent_trace (hi : 0 < T.value i) (n m : ℕ) :
    (1+T.excitation i (n*s))^m / (1+T.excitation i (m*s))^n = T.Z (n*s) ^ m / T.Z (m*s) ^ n := by
  rw [T.excitation_trace, T.excitation_trace, div_pow, div_pow, ← pow_mul,
    ← pow_mul, show n*s*m = m*s*n by ring]
  exact div_div_div_cancel_right₀ (pow_pos hi _).ne' _ _

/-- The temporal degree of freedom paid for per new spatial side. -/
theorem adjacent_envelope (hs : 0 < s) (hn : 0 < n) (hnm : n < m) {A : ℝ}
    (h : T.Z (n*s) ^ m ≤ A * T.Z (m*s) ^ n) :
    ∃ i, 0 < T.value i ∧ T.excitation i (m*s) ≤ T.excitation i (n*s) ∧
      1 + m*T.excitation i (n*s) - n*T.excitation i (m*s) ≤ A := by
  obtain ⟨i, hi, hm⟩ := T.exists_top
  have hx := T.moment_top hi hm (Nat.mul_pos hn hs) (Nat.mul_le_mul_right s hnm.le)
  refine ⟨i, hi, hx, (adjacent_scalar hnm
    (T.excitation_nonneg hi (Nat.mul_pos (hn.trans hnm) hs)) hx).trans ?_⟩
  rw [T.adjacent_trace hi, div_le_iff₀ (pow_pos (T.pos (m*s) (Nat.mul_pos (hn.trans hnm) hs)) _)]
  exact h

/-- Recursively usable affine improvement of an initial ceiling. -/
theorem adjacent_sharpen (hs : 0 < s) (hi : 0 < T.value i) (hn : 0 < n) (hnm : n < m)
    (hr : 0 ≤ r) (hm : (n:ℝ)*r < (m:ℝ))
    (hu : u^(m-n) ≤ r^n) (hb : T.excitation i (n*s) ≤ u)
    (h : 1 + m*T.excitation i (n*s) - n*T.excitation i (m*s) ≤ 1 + (m-n*r)*x) :
    T.excitation i (n*s) ≤ x := by
  have ha := T.excitation_nonneg hi (Nat.mul_pos hn hs)
  have hmu : T.excitation i (m*s) ≤ r * T.excitation i (n*s) := by
    apply (pow_le_pow_iff_left₀ (T.excitation_nonneg hi (Nat.mul_pos (hn.trans hnm) hs))
      (mul_nonneg hr ha) hn.ne').mp
    apply (T.moment_excitation hi (Nat.mul_pos hn hs) (Nat.mul_pos (hn.trans hnm) hs) hn hnm.le
      (show m*s*n = n*s*m by ring)).trans
    rw [mul_pow]
    conv_lhs => rw [← Nat.sub_add_cancel hnm.le, pow_add]
    exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ ha hb _).trans hu) (pow_nonneg ha _)
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hm)
  linarith only [h, mul_le_mul_of_nonneg_left hmu (Nat.cast_nonneg (α := ℝ) n)]

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.ThermalTransfer
