module

public import TruthMines.Results.PositiveTwists.Branches

/-! # Boundary data with a displaced pair -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.PositiveTwists

open Filter Topology Set MeasureTheory Complex
open scoped ComplexConjugate

namespace Rows

variable {ι : Type} {D : Rows ι} {L A : ℝ}

variable {F G B B' : ι → ℂ → ℂ} {ε : ℝ}


open scoped Classical

variable {a : ℝ}

def correction (D : Rows ι) (move : Bool) (a : ℝ) (B : ι → ℂ → ℂ) (i : ι) (z : ℂ) :=
  if move = true ∧ i = D.key then shift (-(a^2)) z - shift (D.ordinate B ^ 2) z else 0

def jump (D : Rows ι) (move : Bool) (a : ℝ) (B : ι → ℂ → ℂ) (i : ι) (z : ℂ) :=
  log (1 + D.ratio B i z) + D.correction move a B i z

theorem Driven.ord_sq (h : D.Driven L A B) :
    |D.ordinate B ^ 2| ≤ 1/100 := by
  rw [abs_of_nonneg (sq_nonneg _)]
  nlinarith [h.ordinate_pos, h.ordinate_le]

theorem target_sq (ha : 0 < a) (hu : a ≤ 1/10) :
    |-(a^2)| ≤ 1/100 := by
  rw [abs_neg, abs_of_nonneg (sq_nonneg _)]
  nlinarith

theorem Driven.ratio_short (h : D.Driven L A B) (i : ι)
    {z : ℂ} (hx : 1/9 ≤ z.re) (hz : z.re ≤ 1/8) :
    ‖D.ratio B i z‖ ≤ 9/10 := by
  linarith only [h.small i hx hz, D.decay_one i z.im]

theorem Driven.jump_diff (h : D.Driven L A B) (move : Bool)
    (ha : 0 < a) (hu : a ≤ 1/10) (i : ι) {z : ℂ} (hx : 1/9 ≤ z.re) (hz : z.re ≤ 1/8) :
    DifferentiableAt ℂ (D.jump move a B i) z := by
  have h1 := h.diff i z (by linarith)
  have h2 := h.diff (D.dual i) (-z) (by rw [neg_re]; linarith)
  apply DifferentiableAt.add
  · apply DifferentiableAt.clog (f := fun z => 1 + D.ratio B i z) _ (branch (h.ratio_short i hx hz))
    unfold ratio difference
    fun_prop (disch := assumption)
  · unfold correction
    split
    · exact (shift_diff (target_sq ha hu) hx).sub (shift_diff h.ord_sq hx)
    · exact differentiableAt_const _

theorem Driven.ratio_conj (h : D.Driven L A B) (i : ι) {z : ℂ}
    (hx : 1/9 ≤ z.re) (hz : z.re ≤ 1/8) :
    D.ratio B (D.dual i) (conj z) = conj (D.ratio B i z) := by
  have h2 := h.sym (D.dual i) (-z) (by rw [neg_re]; linarith)
  rw [map_neg] at h2
  simp only [ratio, difference, h2, sign_dual, h.sym i z (by linarith),
    ← map_sub, exp_conj, map_mul]

theorem dual_key_iff (D : Rows ι) (i : ι) : D.dual i = D.key ↔ i = D.key := by
  rw [← D.symm.injective.eq_iff (a := i), fixed]

theorem Driven.jump_conj (h : D.Driven L A B) (move : Bool)
    (ha : 0 < a) (hu : a ≤ 1/10) (i : ι) {z : ℂ} (hx : 1/9 ≤ z.re) (hz : z.re ≤ 1/8) :
    D.jump move a B (D.dual i) (conj z) = conj (D.jump move a B i z) := by
  simp only [jump, h.ratio_conj i hx hz, branch_conj (h.ratio_short i hx hz),
    correction, dual_key_iff, shift_conj (target_sq ha hu) hx, shift_conj h.ord_sq hx,
    map_add, apply_ite (starRingEnd ℂ), map_sub, map_zero]

theorem Driven.jump_size (h : D.Driven L A B) (move : Bool)
    (ha : 0 < a) (hu : a ≤ 1/10) (i : ι) {z : ℂ} (hx : 1/9 ≤ z.re) (hz : z.re ≤ 1/8) :
    ‖D.jump move a B i z‖ ≤ 40 * D.decay i z.im := by
  have hl := log_short (h.ratio_short i hx hz)
  apply (norm_add_le _ _).trans
  have hc : ‖D.correction move a B i z‖ ≤ 34 * D.decay i z.im := by
    unfold correction
    split
    · next hei =>
        rw [hei.2, decay_key]
        apply (norm_sub_le _ _).trans
        exact (add_le_add (shift_bound (target_sq ha hu) hx) (shift_bound h.ord_sq hx)).trans
          (le_of_eq (by ring))
    · rw [norm_zero]
      exact mul_nonneg (by norm_num) (D.dpos _ _).le
  linarith only [hl, hc, h.small i hx hz, D.dpos i z.im]

theorem Driven.jump_move (h : D.Driven L A B) (h' : D.Driven L A B')
    (hε : 0 ≤ ε) (hc : D.Nearby L A ε B B') (move : Bool) (a : ℝ) (i : ι)
    {z : ℂ} (hx : 1/9 ≤ z.re) (hz : z.re ≤ 1/8) :
    ‖D.jump move a B i z - D.jump move a B' i z‖ ≤ ε / 2 * D.decay i z.im := by
  have hl := (log_distance (h.ratio_short i hx hz) (h'.ratio_short i hx hz)).trans
    (mul_le_mul_of_nonneg_left (h.ratio_close h' hε hc i hx hz) (by norm_num))
  have hk : ‖D.correction move a B i z - D.correction move a B' i z‖ ≤
      ε / 10 * D.decay i z.im := by
    unfold correction
    split
    · next hei =>
        rw [hei.2, decay_key, sub_sub_sub_cancel_left]
        apply (log_distance (shift_short h'.ord_sq hx) (shift_short h.ord_sq hx)).trans
        rw [← sub_div, ← ofReal_sub]
        apply (mul_le_mul_of_nonneg_left (shift_decay hx) (by norm_num : (0:ℝ) ≤ 10)).trans
        have hb : |D.ordinate B' + D.ordinate B| ≤ 2/1000 := by
          rw [abs_le]
          constructor <;> linarith [h.ordinate_le, h'.ordinate_le, h.ordinate_pos, h'.ordinate_pos]
        have hd := mul_le_mul hb (h'.ordinate_close h hε hc.symm) (abs_nonneg _) (by norm_num)
        rw [sq_sub_sq, abs_mul, ← mul_div_assoc, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right (by linarith only [hd,hε]) (by positivity)
    · rw [sub_self, norm_zero]
      exact mul_nonneg (by positivity) (D.dpos _ _).le
  rw [jump, jump, add_sub_add_comm]
  apply (norm_add_le _ _).trans
  linarith only [hl, hk, mul_nonneg hε (D.dpos i z.im).le]

end Rows

end TruthMines.Results.PositiveTwists
