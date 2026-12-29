module

public import TruthMines.Results.WilsonWeakCoupling.Strip

/-!
# A local upper bound for a pass through the links on one axis
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.WilsonWeakCoupling

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory SU2WilsonBessel

variable {L r : ℕ} (U : Field L) (Q : Directions)

def err (F : Frame L) (j : Fin 3) (x : Site L) : ℝ :=
  chord (F x) (move U Q j F x)^2

def turn (F : Frame L) (j : Fin 3) (x : Site L) : ℝ :=
  chord (F x) ((move U Q j)^[L] F x)^2

/-- Normalized cost after the i-th pass. On the small torus we must
retain control of the holonomy errors at every intermediate pass. -/
def cost (r : ℕ) (i : Fin 3) (F : Frame L) (j : Fin 3) (x : Site L) : ℝ :=
  ((if j ≤ i then err U Q F j x else 0) +
    (if r = L then turn U Q F j x / r^2 else 0)) / 2

theorem cost_nonneg (r : ℕ) (i : Fin 3) (F : Frame L) (j : Fin 3) (x : Site L) :
    0 ≤ cost U Q r i F j x := by
  unfold cost err turn
  split_ifs <;> positivity

theorem cost_le_four (hr : 0 < r) (i : Fin 3) (F : Frame L) (j : Fin 3) (x : Site L) :
    cost U Q r i F j x ≤ 4 := by
  have h (A B : SUN 2) : chord A B ^ 2 ≤ 4 := by
    exact (pow_le_pow_left₀ (chord_nonneg A B) (chord_le_two A B) 2).trans (by norm_num)
  have h₁ : err U Q F j x ≤ 4 := h _ _
  have h₂ : turn U Q F j x / (r:ℝ)^2 ≤ 4 :=
    (div_le_self (sq_nonneg _) (one_le_pow₀ (by exact_mod_cast hr))).trans (h _ _)
  unfold cost
  split_ifs <;> linarith

namespace Cut

variable (P : Cut L r) (i : Fin 3) (F : Frame L)

/-- An upper bound which can be averaged in the strip coordinate **before**
choosing the quaternion. -/
def charge (d : ZMod L) (j : Fin 3) (x : Site L) : ℝ :=
  let A := P.left U Q i F d
  let B := P.right U Q i F d
  chord (A x) (B x)^2 / (r:ℝ)^2 +
  (if j < i then err U Q A j x + err U Q B j x else 0) +
  (if r = L then turn U Q A j x / (r:ℝ)^2 else 0)

theorem charge_nonneg (d : ZMod L) (j : Fin 3) (x : Site L) :
    0 ≤ P.charge U Q i F d j x := by
  unfold charge err turn
  dsimp only
  split_ifs <;> positivity

private theorem edge_bound (hr : 0 < r) (hq : ∀ j, chord (Q j) 1 ≤ 4 / r)
    (z : ZMod L) (j : Fin 3) (x : Site L) :
    ∃ S, ∀ R, chord R S ^ 2 *
        (if j ≤ i then err U Q (P.interpolate U Q i F z R) j x else 0) ≤
      524288 * P.charge U Q i F (x i + z) j x := by
  let d := x i + z
  let A := P.left U Q i F d
  let B := P.right U Q i F d
  have hq' (a : Fin 3) : chord (Q a) 1 ^ 2 ≤ 16 / (r:ℝ)^2 := by
    refine (pow_le_pow_left₀ (chord_nonneg _ _) (hq a) 2).trans_eq ?_
    rw [div_pow]; norm_num
  have hm : 0 ≤ chord (A x) (B x)^2 / (r:ℝ)^2 := by positivity
  have hc : 0 ≤ if r = L then turn U Q A j x / (r:ℝ)^2 else 0 := by
    unfold turn
    split <;> positivity
  by_cases hj : j ≤ i
  · simp only [ite_eq_left hj, err, move_edge]
    rcases hj.eq_or_lt with h|h
    · subst j
      obtain ⟨S,hs⟩ := join_edge (A x) (B x) ((Q i)⁻¹ * A x * U i x)
        ((Q i)⁻¹ * B x * U i x) (Q i) (U i x) (P.point_mem d) (P.next_mem d)
      refine ⟨S, fun R => ?_⟩
      rw [P.interpolate_along]
      refine (hs R).trans ?_
      have ht : (P.point d - (P.point d + P.rate d))^2 + chord (Q i) 1 ^ 2 ≤
          17 / (r:ℝ)^2 := by
        rw [sub_add_cancel_left, neg_sq]
        have hrate := pow_le_pow_left₀ (P.rate_pos d).le (P.rate_le hr d) 2
        rw [inv_pow, ← one_div] at hrate
        exact (add_le_add hrate (hq' i)).trans_eq (by rw [← add_div]; norm_num)
      simp only [← mul_assoc, mul_inv_cancel, one_mul, chord_self, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, zero_add]
      have ht' := mul_le_mul_of_nonneg_right ht (sq_nonneg (chord (A x) (B x)))
      change _ ≤ 524288 * (chord (A x) (B x)^2 / (r:ℝ)^2 +
        (if i < i then _ else 0) + (if r = L then turn U Q A i x / (r:ℝ)^2 else 0))
      rw [ite_eq_right (lt_irrefl i)]
      rw [div_mul_eq_mul_div, mul_div_assoc] at ht'
      linarith only [ht', hm, hc]
    · obtain ⟨S,hs⟩ := join_edge (A x) (B x) (A (x+axis L j)) (B (x+axis L j))
        (Q j) (U j x) (P.point_mem d) (P.point_mem d)
      refine ⟨S, fun R => ?_⟩
      rw [P.interpolate_across U Q i F z R x h.ne]
      refine (hs R).trans ?_
      simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
        ← move_edge]
      change _ ≤ 524288 * (chord (A x) (B x)^2 / (r:ℝ)^2 +
        (if j < i then err U Q A j x + err U Q B j x else 0) +
        (if r = L then turn U Q A j x / (r:ℝ)^2 else 0))
      rw [ite_eq_left h]
      unfold err
      have hk := mul_le_mul_of_nonneg_right (hq' j) (sq_nonneg (chord (A x) (B x)))
      rw [div_mul_eq_mul_div, mul_div_assoc] at hk
      linarith only [hk,
        hm, hc, sq_nonneg (chord (A x) (move U Q j A x)), sq_nonneg (chord (B x) (move U Q j B x))]
  · refine ⟨1, fun R => ?_⟩
    rw [ite_eq_right hj, mul_zero]
    exact mul_nonneg (by norm_num) (P.charge_nonneg _ _ _ _ _ _ _)

theorem cost_bound (hr : 0 < r) (hq : ∀ j, chord (Q j) 1 ≤ 4 / r)
    (z : ZMod L) (j : Fin 3) (x : Site L) :
    ∃ S, ∀ R, chord R S ^ 2 * cost U Q r i (P.interpolate U Q i F z R) j x ≤
      524288 * P.charge U Q i F (x i + z) j x := by
  obtain ⟨S,hS⟩ := P.edge_bound U Q i F hr hq z j x
  refine ⟨S, fun R => ?_⟩
  have hi := hS R
  unfold cost
  rw [← mul_div_assoc, mul_add]
  apply div_le_iff₀' (by norm_num : (0:ℝ) < 2) |>.mpr
  rw [two_mul]
  refine add_le_add hi ?_
  split
  next h =>
    have h₁ : chord R S ^ 2 ≤ 4 := by
      exact (pow_le_pow_left₀ (chord_nonneg _ _) (chord_le_two _ _) 2).trans (by norm_num)
    let d := x i + z
    let A := P.left U Q i F d
    let B := P.right U Q i F d
    have h₂ : turn U Q (P.interpolate U Q i F z R) j x / (r:ℝ)^2 ≤
        128 * (chord (A x) (B x)^2 / (r:ℝ)^2) +
          2 * (turn U Q A j x / (r:ℝ)^2) := by
      rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
      exact div_le_div_of_nonneg_right (P.cycle_error U Q i F z R x j) (sq_nonneg _)
    apply (mul_le_mul h₁ h₂ (by unfold turn; positivity) (by norm_num)).trans
    change _ ≤ 524288 * (chord (A x) (B x)^2 / (r:ℝ)^2 +
      (if j < i then err U Q A j x + err U Q B j x else 0) +
      (if r = L then turn U Q A j x / (r:ℝ)^2 else 0))
    rw [ite_eq_left h]
    have h₃ : 0 ≤ if j < i then err U Q A j x + err U Q B j x else 0 := by
      unfold err; split <;> positivity
    linarith only [h₃, show 0 ≤ turn U Q A j x / (r:ℝ)^2 by unfold turn; positivity,
      show 0 ≤ chord (A x) (B x)^2 / (r:ℝ)^2 by positivity]
  next =>
    rw [mul_zero]
    exact mul_nonneg (by norm_num) (P.charge_nonneg _ _ _ _ _ _ _)

end Cut

end TruthMines.WilsonWeakCoupling
