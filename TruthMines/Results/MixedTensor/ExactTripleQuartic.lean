module

public import TruthMines.Results.MixedTensor.ExactModel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact contradiction for three-factor quartic mixed tensor products

Proves `ExactAvg.not_tripleQuartic` (degrees `20` and `30`) in both the
separate (`r = .standard`, or `r = .adjoint` with `1 ≁₄ 2`) and coincident
(`r = .adjoint` with `1 ∼₄ 2`) cases.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Results.MixedTensor

open TruthMines.Core.NumberTheory.Analytic.EulerHalfDisk TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.GL2Trace Finset

private def quarticPoly (b : ℝ) : ℝ :=
  5 * b ^ 9 - 21 * b ^ 8 - 6 * b ^ 7 + 75 * b ^ 6 + 20 * b ^ 5 -
    69 * b ^ 4 - 32 * b ^ 3 + 18 * b ^ 2 + 13 * b + 2

private lemma homogeneous_pos {u v c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : 0 < u + v)
    (h0 : 0 < c0) (h1 : 0 ≤ c1) (h2 : 0 ≤ c2) (h3 : 0 ≤ c3) (h4 : 0 ≤ c4)
    (h5 : 0 ≤ c5) (h6 : 0 ≤ c6) (h7 : 0 ≤ c7) (h8 : 0 ≤ c8) (h9 : 0 < c9) :
    0 < c9 * u ^ 9 + c8 * u ^ 8 * v + c7 * u ^ 7 * v ^ 2 + c6 * u ^ 6 * v ^ 3 +
      c5 * u ^ 5 * v ^ 4 + c4 * u ^ 4 * v ^ 5 + c3 * u ^ 3 * v ^ 6 +
      c2 * u ^ 2 * v ^ 7 + c1 * u * v ^ 8 + c0 * v ^ 9 := by
  have hmid : 0 ≤ c8 * u ^ 8 * v + c7 * u ^ 7 * v ^ 2 + c6 * u ^ 6 * v ^ 3 +
      c5 * u ^ 5 * v ^ 4 + c4 * u ^ 4 * v ^ 5 + c3 * u ^ 3 * v ^ 6 +
      c2 * u ^ 2 * v ^ 7 + c1 * u * v ^ 8 := by positivity
  rcases eq_or_lt_of_le hu with rfl | hup
  · have hvp : 0 < v := by linarith
    have hv9 : 0 < c0 * v ^ 9 := by positivity
    linarith [show c9 * (0 : ℝ) ^ 9 = 0 by ring]
  · have hu9 : 0 < c9 * u ^ 9 := by positivity
    have hv9 : 0 ≤ c0 * v ^ 9 := by positivity
    linarith

private lemma quarticPoly_pos {b : ℝ} (hb : -1 ≤ b) : 0 < quarticPoly b := by
  by_cases h1 : b ≤ -1 / 2
  · let u := b - (-1)
    let v := (-1 / 2 : ℝ) - b
    have hid : quarticPoly b = 97 * u ^ 9 + 1252 * u ^ 8 * v + 6672 * u ^ 7 * v ^ 2 +
        19880 * u ^ 6 * v ^ 3 + 39520 * u ^ 5 * v ^ 4 + 58304 * u ^ 4 * v ^ 5 +
        63232 * u ^ 3 * v ^ 6 + 44928 * u ^ 2 * v ^ 7 + 17408 * u * v ^ 8 +
        2560 * v ^ 9 := by unfold quarticPoly u v; ring
    rw [hid]
    exact homogeneous_pos (by unfold u; linarith) (by unfold v; linarith)
      (by unfold u v; linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h2 : b ≤ -1 / 4
  · let u := b - (-1 / 2)
    let v := (-1 / 4 : ℝ) - b
    have hid : quarticPoly b = 27335 * u ^ 9 + 97618 * u ^ 8 * v + 81360 * u ^ 7 * v ^ 2 +
        23840 * u ^ 6 * v ^ 3 + 429472 * u ^ 5 * v ^ 4 + 1268672 * u ^ 4 * v ^ 5 +
        1582336 * u ^ 3 * v ^ 6 + 1030656 * u ^ 2 * v ^ 7 + 349952 * u * v ^ 8 +
        49664 * v ^ 9 := by unfold quarticPoly u v; ring
    rw [hid]
    exact homogeneous_pos (by unfold u; linarith) (by unfold v; linarith)
      (by unfold u v; linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h3 : b ≤ 0
  · let u := b - (-1 / 4)
    let v := (0 : ℝ) - b
    have hid : quarticPoly b = 524288 * u ^ 9 + 3866624 * u ^ 8 * v +
        12353536 * u ^ 7 * v ^ 2 + 22380544 * u ^ 6 * v ^ 3 +
        25259008 * u ^ 5 * v ^ 4 + 18352128 * u ^ 4 * v ^ 5 +
        8551104 * u ^ 3 * v ^ 6 + 2455712 * u ^ 2 * v ^ 7 +
        394412 * u * v ^ 8 + 27335 * v ^ 9 := by unfold quarticPoly u v; ring
    rw [hid]
    exact homogeneous_pos (by unfold u; linarith) (by unfold v; linarith)
      (by unfold u v; linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h4 : b ≤ 1 / 2
  · let u := b - 0
    let v := (1 / 2 : ℝ) - b
    have hid : quarticPoly b = 3259 * u ^ 9 + 31630 * u ^ 8 * v + 129328 * u ^ 7 * v ^ 2 +
        291864 * u ^ 6 * v ^ 3 + 401184 * u ^ 5 * v ^ 4 + 349280 * u ^ 4 * v ^ 5 +
        193280 * u ^ 3 * v ^ 6 + 65792 * u ^ 2 * v ^ 7 + 12544 * u * v ^ 8 +
        1024 * v ^ 9 := by unfold quarticPoly u v; ring
    rw [hid]
    exact homogeneous_pos (by unfold u; linarith) (by unfold v; linarith)
      (by unfold u v; linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h5 : b ≤ 1
  · let u := b - 1 / 2
    let v := (1 : ℝ) - b
    have hid : quarticPoly b = 2560 * u ^ 9 + 7168 * u ^ 8 * v + 3456 * u ^ 7 * v ^ 2 +
        11264 * u ^ 6 * v ^ 3 + 77248 * u ^ 5 * v ^ 4 + 162272 * u ^ 4 * v ^ 5 +
        166216 * u ^ 3 * v ^ 6 + 92544 * u ^ 2 * v ^ 7 + 27032 * u * v ^ 8 +
        3259 * v ^ 9 := by unfold quarticPoly u v; ring
    rw [hid]
    exact homogeneous_pos (by unfold u; linarith) (by unfold v; linarith)
      (by unfold u v; linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h6 : b ≤ 2
  · let u := b - 1
    let v := (2 : ℝ) - b
    have hid : quarticPoly b = 596 * u ^ 9 + 4543 * u ^ 8 * v + 14034 * u ^ 7 * v ^ 2 +
        22994 * u ^ 6 * v ^ 3 + 22153 * u ^ 5 * v ^ 4 + 13043 * u ^ 4 * v ^ 5 +
        4675 * u ^ 3 * v ^ 6 + 975 * u ^ 2 * v ^ 7 + 107 * u * v ^ 8 +
        5 * v ^ 9 := by unfold quarticPoly u v; ring
    rw [hid]
    exact homogeneous_pos (by unfold u; linarith) (by unfold v; linarith)
      (by unfold u v; linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h7 : b ≤ 3
  · let u := b - 2
    let v := (3 : ℝ) - b
    have hid : quarticPoly b = 797 * u ^ 9 + 707 * u ^ 8 * v + 3883 * u ^ 7 * v ^ 2 +
        29491 * u ^ 6 * v ^ 3 + 73279 * u ^ 5 * v ^ 4 + 91353 * u ^ 4 * v ^ 5 +
        65178 * u ^ 3 * v ^ 6 + 27170 * u ^ 2 * v ^ 7 + 6185 * u * v ^ 8 +
        596 * v ^ 9 := by unfold quarticPoly u v; ring
    rw [hid]
    exact homogeneous_pos (by unfold u; linarith) (by unfold v; linarith)
      (by unfold u v; linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · let u := b - 3
    have hu : 0 ≤ u := by unfold u; linarith
    have hid : quarticPoly b = 5 * u ^ 9 + 114 * u ^ 8 + 1110 * u ^ 7 +
        5997 * u ^ 6 + 19514 * u ^ 5 + 38706 * u ^ 4 + 44842 * u ^ 3 +
        26919 * u ^ 2 + 6466 * u + 797 := by unfold quarticPoly u; ring
    rw [hid]
    positivity

private lemma not_tripleQuartic_separate {r : FactorType} {α : Type} [Fintype α]
    (M : ExactAvg (.tripleQuartic r) α)
    (hQ2 : M.E (fun p => r.sqTrace (M.x 1) p * adj (M.x 2) p ^ 2) ≤ 1) : False := by
  let x := M.x 0
  let y := fun p => r.sqTrace (M.x 1) p
  let a := adj (M.x 2)
  let B := fourth (M.x 2)
  have hy_nn : ∀ p, 0 ≤ y p := by
    intro p; cases r with
    | standard => exact M.hx 1 p
    | adjoint => exact sq_nonneg _
  have hExy_le : M.E (fun p => x p * y p) ≤ 1 := by
    cases r with
    | standard =>
      have h : (fun p => x p * y p) = fun p =>
          1 + adj (M.x 0) p + adj (M.x 1) p + adj (M.x 0) p * adj (M.x 1) p := by
        ext p; unfold x y FactorType.sqTrace adj; ring
      rw [h, M.E_add, M.E_add, M.E_add]
      linarith only [M.E_one_le, M.E_adj_le 0, M.E_adj_le 1,
        M.E_adjAdj_le (i := (0 : Fin 3)) (q := (1 : Fin 3)) Nat.zero_lt_one]
    | adjoint =>
      have h : (fun p => x p * y p) = fun p =>
          1 + adj (M.x 0) p + adj (M.x 1) p + fourth (M.x 1) p +
            adj (M.x 0) p * adj (M.x 1) p + adj (M.x 0) p * fourth (M.x 1) p := by
        ext p; unfold x y FactorType.sqTrace adj fourth; ring
      rw [h, M.E_add, M.E_add, M.E_add, M.E_add, M.E_add]
      linarith only [M.E_one_le, M.E_adj_le 0, M.E_adj_le 1, M.E_fourth_le 1,
        M.E_adjAdj_le (i := (0 : Fin 3)) (q := (1 : Fin 3)) Nat.zero_lt_one, M.E_adjFourth_le 0 1]
  have hEB2_le : M.E (fun p => B p ^ 2) ≤ 1 := by
    have h : (fun p => B p ^ 2) = fun p => B p * B p := by ext p; ring
    rw [h]; exact M.E_fourthSq_le 2
  have hZ1 : ∀ p, (B p * M.t p) ^ 2 ≤ (x p * y p) * B p ^ 2 := by
    intro p
    have ht := M.ht p
    simp only [MixedKind.boundTrace] at ht
    have hm := mul_le_mul_of_nonneg_left ht (sq_nonneg (B p))
    linarith [show (B p * M.t p) ^ 2 = B p ^ 2 * M.t p ^ 2 by ring,
      show (x p * y p) * B p ^ 2 = B p ^ 2 * (x p * y p) by ring]
  obtain ⟨heq1, hExy, hEB2⟩ := M.pairing_eq
    (fun p => mul_nonneg (M.hx 0 p) (hy_nn p)) (fun p => sq_nonneg _)
    hZ1 hExy_le hEB2_le M.htarget
  have hExa2_le : M.E (fun p => x p * a p ^ 2) ≤ 1 := by
    have h : (fun p => x p * a p ^ 2) = fun p =>
        1 + adj (M.x 0) p + a p + B p +
          adj (M.x 0) p * a p + adj (M.x 0) p * B p := by
      ext p; unfold x a B adj fourth; ring
    rw [h, M.E_add, M.E_add, M.E_add, M.E_add, M.E_add]
    linarith only [M.E_one_le, M.E_adj_le 0, M.E_adj_le 2, M.E_fourth_le 2,
      M.E_adjAdj_le (i := (0 : Fin 3)) (q := (2 : Fin 3)) (Nat.zero_lt_succ 1), M.E_adjFourth_le 0 2]
  have hZ2_le : M.E (fun p => a p ^ 2 * M.t p) ≤ -1 := by
    have h : (fun p => a p ^ 2 * M.t p) = fun p =>
        M.t p + a p * M.t p + B p * M.t p := by
      ext p; unfold a B adj fourth; ring
    rw [h, M.E_add, M.E_add]
    have hxtr : M.E M.t ≤ 0 ∧ M.E (fun p => a p * M.t p) ≤ 0 := M.hextra
    have htar : M.E (fun p => B p * M.t p) ≤ -1 := M.htarget
    linarith only [hxtr.1, hxtr.2, htar]
  have hZ2_sq : ∀ p, (a p ^ 2 * M.t p) ^ 2 ≤ (x p * a p ^ 2) * (y p * a p ^ 2) := by
    intro p
    have ht := M.ht p
    simp only [MixedKind.boundTrace] at ht
    have hm := mul_le_mul_of_nonneg_left ht (sq_nonneg (a p ^ 2))
    linarith [show (a p ^ 2 * M.t p) ^ 2 = (a p ^ 2) ^ 2 * M.t p ^ 2 by ring,
      show (x p * a p ^ 2) * (y p * a p ^ 2) = (a p ^ 2) ^ 2 * (x p * y p) by ring]
  obtain ⟨heq2, hExa2, _⟩ := M.pairing_eq
    (fun p => mul_nonneg (M.hx 0 p) (sq_nonneg _))
    (fun p => mul_nonneg (hy_nn p) (sq_nonneg _))
    hZ2_sq hExa2_le hQ2 hZ2_le
  have hdecomp : M.E (fun _ => 1) + M.E (adj (M.x 0)) + M.E a + M.E B +
      M.E (fun p => adj (M.x 0) p * a p) + M.E (fun p => adj (M.x 0) p * B p) = 1 := by
    have h : (fun p => x p * a p ^ 2) = fun p =>
        1 + adj (M.x 0) p + a p + B p +
          adj (M.x 0) p * a p + adj (M.x 0) p * B p := by
      ext p; unfold x a B adj fourth; ring
    rw [h, M.E_add, M.E_add, M.E_add, M.E_add, M.E_add] at hExa2
    exact hExa2
  have hE1 : M.E (fun _ => 1) = 1 := by
    linarith only [hdecomp, M.E_one_le, M.E_adj_le 0, M.E_adj_le 2, M.E_fourth_le 2,
      M.E_adjAdj_le (i := (0 : Fin 3)) (q := (2 : Fin 3)) (Nat.zero_lt_succ 1), M.E_adjFourth_le 0 2]
  have hEa0 : M.E (adj (M.x 0)) = 0 := by
    linarith only [hdecomp, M.E_one_le, M.E_adj_le 0, M.E_adj_le 2, M.E_fourth_le 2,
      M.E_adjAdj_le (i := (0 : Fin 3)) (q := (2 : Fin 3)) (Nat.zero_lt_succ 1), M.E_adjFourth_le 0 2]
  have hEa : M.E a = 0 := by
    linarith only [hdecomp, M.E_one_le, M.E_adj_le 0, M.E_adj_le 2, M.E_fourth_le 2,
      M.E_adjAdj_le (i := (0 : Fin 3)) (q := (2 : Fin 3)) (Nat.zero_lt_succ 1), M.E_adjFourth_le 0 2]
  have hEa0a : M.E (fun p => adj (M.x 0) p * a p) = 0 := by
    linarith only [hdecomp, M.E_one_le, M.E_adj_le 0, M.E_adj_le 2, M.E_fourth_le 2,
      M.E_adjAdj_le (i := (0 : Fin 3)) (q := (2 : Fin 3)) (Nat.zero_lt_succ 1), M.E_adjFourth_le 0 2]
  have hEx : M.E x = 1 := by
    have h : x = fun p => 1 + adj (M.x 0) p := by ext p; unfold x adj; ring
    rw [h, M.E_add]; linarith only [hE1, hEa0]
  have hEy_le : M.E y ≤ 1 := by
    cases r with
    | standard =>
      have h : y = fun p => 1 + adj (M.x 1) p := by
        ext p; unfold y FactorType.sqTrace adj; ring
      rw [h, M.E_add]; linarith only [M.E_one_le, M.E_adj_le 1]
    | adjoint =>
      have h : y = fun p => 1 + adj (M.x 1) p + fourth (M.x 1) p := by
        ext p; unfold y FactorType.sqTrace adj fourth; ring
      rw [h, M.E_add, M.E_add]
      linarith only [M.E_one_le, M.E_adj_le 1, M.E_fourth_le 1]
  have hEy : M.E y = 1 := by
    cases r with
    | standard =>
      have h : (fun p => x p * y p) = fun p =>
          1 + adj (M.x 0) p + adj (M.x 1) p + adj (M.x 0) p * adj (M.x 1) p := by
        ext p; unfold x y FactorType.sqTrace adj; ring
      have h' : y = fun p => 1 + adj (M.x 1) p := by
        ext p; unfold y FactorType.sqTrace adj; ring
      rw [h, M.E_add, M.E_add, M.E_add] at hExy
      rw [h', M.E_add]
      linarith only [hExy, hE1, hEa0, M.E_adj_le 1,
        M.E_adjAdj_le (i := (0 : Fin 3)) (q := (1 : Fin 3)) Nat.zero_lt_one]
    | adjoint =>
      have h : (fun p => x p * y p) = fun p =>
          1 + adj (M.x 0) p + adj (M.x 1) p + fourth (M.x 1) p +
            adj (M.x 0) p * adj (M.x 1) p + adj (M.x 0) p * fourth (M.x 1) p := by
        ext p; unfold x y FactorType.sqTrace adj fourth; ring
      have h' : y = fun p => 1 + adj (M.x 1) p + fourth (M.x 1) p := by
        ext p; unfold y FactorType.sqTrace adj fourth; ring
      rw [h, M.E_add, M.E_add, M.E_add, M.E_add, M.E_add] at hExy
      rw [h', M.E_add, M.E_add]
      linarith only [hExy, hE1, hEa0, M.E_adj_le 1, M.E_fourth_le 1,
        M.E_adjAdj_le (i := (0 : Fin 3)) (q := (1 : Fin 3)) Nat.zero_lt_one, M.E_adjFourth_le 0 1]
  have hExa : M.E (fun p => x p * a p) = 0 := by
    have h : (fun p => x p * a p) = fun p => a p + adj (M.x 0) p * a p := by
      ext p; unfold x adj; ring
    rw [h, M.E_add]; linarith only [hEa, hEa0a]
  have hEx2a : M.E (fun p => x p ^ 2 * a p) ≤ 0 := by
    have h : (fun p => x p ^ 2 * a p) = fun p =>
        2 * a p + 3 * (adj (M.x 0) p * a p) + a p * fourth (M.x 0) p := by
      ext p; unfold x adj fourth; ring
    rw [h, M.E_add, M.E_add, M.E_smul, M.E_smul]
    linarith only [hEa, hEa0a, M.E_adjFourth_le 2 0]
  let Ψ := fun p => x p + y p - 2 * B p ^ 2 + x p ^ 2 * a p - x p * a p
  have hEΨ : M.E Ψ ≤ 0 := by
    have h : Ψ = fun p => x p + y p - 2 * B p ^ 2 + x p ^ 2 * a p - x p * a p := rfl
    rw [h, M.E_sub, M.E_add, M.E_sub, M.E_add, M.E_smul]
    linarith only [hEx, hEy, hEB2, hEx2a, hExa]
  have hpt : ∀ p, (a p ≠ 0 → x p = y p ∧ y p = B p) ∧ 0 ≤ Ψ p := by
    intro p
    by_cases hap : a p = 0
    · refine ⟨fun h => absurd hap h, ?_⟩
      have hu1 : M.x 2 p = 1 := by
        have : M.x 2 p - 1 = 0 := hap
        linarith
      have hB1 : B p = -1 := by unfold B fourth; rw [hu1]; ring
      have hxy1 : x p * y p = 1 := by
        have h1p := (heq1 p).1
        rw [hB1] at h1p
        linarith
      have hxp : 0 < x p := by
        rcases eq_or_lt_of_le (show 0 ≤ x p from M.hx 0 p) with h0 | hpos
        · rw [← h0, zero_mul] at hxy1; norm_num at hxy1
        · exact hpos
      have hmul : x p * Ψ p = (x p - 1) ^ 2 := by
        unfold Ψ; rw [hap, hB1]
        linarith [show x p * (x p + y p - 2 * (-1) ^ 2 + x p ^ 2 * 0 - x p * 0) =
          x p ^ 2 + x p * y p - 2 * x p by ring, hxy1,
          show (x p - 1) ^ 2 = x p ^ 2 + 1 - 2 * x p by ring]
      exact nonneg_of_mul_nonneg_right (by rw [hmul]; exact sq_nonneg _) hxp
    · have ha2p : 0 < a p ^ 2 := sq_pos_of_ne_zero hap
      have hxy_eq : x p = y p := by
        have h := (heq2 p).1
        nlinarith [ha2p]
      have hyt : y p = -M.t p := by
        have h := (heq2 p).2
        nlinarith [ha2p]
      have hyB : y p = B p := by
        have h1 : x p * y p = B p ^ 2 := (heq1 p).1
        have h2 := (heq1 p).2
        by_cases hBp : B p = 0
        · rw [hBp] at h1 ⊢
          rw [hxy_eq] at h1
          nlinarith [sq_nonneg (y p)]
        · have hBt : B p * (B p - y p) = 0 := by
            linarith [show B p * y p = -(B p * M.t p) by rw [hyt]; ring, h2]
          exact (sub_eq_zero.mp ((mul_eq_zero.mp hBt).resolve_left hBp)).symm
      refine ⟨fun _ => ⟨hxy_eq, hyB⟩, ?_⟩
      have hBp_nn : 0 ≤ B p := by rw [← hyB]; exact hy_nn p
      have hap1 : 0 ≤ a p + 1 := by
        have : a p + 1 = M.x 2 p := by unfold a adj; ring
        rw [this]; exact M.hx 2 p
      have hBid : B p - 1 = (a p - 2) * (a p + 1) := by
        unfold B a fourth adj; ring
      have hΨid : Ψ p = B p * (a p - 2) ^ 2 * (a p + 1) := by
        unfold Ψ
        rw [hxy_eq, hyB]
        have : B p + B p - 2 * B p ^ 2 + B p ^ 2 * a p - B p * a p =
            B p * (B p - 1) * (a p - 2) := by ring
        rw [this, hBid]; ring
      rw [hΨid]
      positivity
  have hΨ0 := M.eq_zero_of_nonneg (fun p => (hpt p).2) hEΨ
  have hall_xy : ∀ p, x p = y p := by
    intro p
    by_cases hap : a p = 0
    · have hu1 : M.x 2 p = 1 := by have : M.x 2 p - 1 = 0 := hap; linarith
      have hB1 : B p = -1 := by unfold B fourth; rw [hu1]; ring
      have hxy1 : x p * y p = 1 := by
        have h1p := (heq1 p).1; rw [hB1] at h1p; linarith
      have hΨp := hΨ0 p
      unfold Ψ at hΨp
      rw [hap, hB1] at hΨp
      have hsum2 : x p + y p = 2 := by linarith
      have hsq0 : (x p - y p) ^ 2 = 0 := by
        nlinarith [hsum2, hxy1]
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    · exact ((hpt p).1 hap).1
  have hEsq : M.E (fun p => (x p - 1) ^ 2) = 0 := by
    have h : (fun p => (x p - 1) ^ 2) = fun p => x p * y p - 2 * x p + 1 := by
      ext p; rw [← hall_xy p]; ring
    rw [h, M.E_add, M.E_sub, M.E_smul]
    linarith only [hExy, hEx, hE1]
  have hx1 := M.eq_zero_of_nonneg (fun p => sq_nonneg (x p - 1)) hEsq.le
  obtain ⟨p, hp⟩ := M.exists_ne_one hE1 0
  exact hp (sub_eq_zero.mp (sq_eq_zero_iff.mp (hx1 p)))

/-- Contradiction for `tripleQuartic` (`(π₀ boxtimes D₁(r), D₂(4))`). -/
lemma ExactAvg.not_tripleQuartic {r : FactorType} {α : Type} [Fintype α]
    (M : ExactAvg (.tripleQuartic r) α) : False := by
  cases r with
  | standard =>
    apply not_tripleQuartic_separate M
    have h : (fun p => FactorType.standard.sqTrace (M.x 1) p * adj (M.x 2) p ^ 2) =
        fun p => 1 + adj (M.x 1) p + adj (M.x 2) p + fourth (M.x 2) p +
          adj (M.x 1) p * adj (M.x 2) p + adj (M.x 1) p * fourth (M.x 2) p := by
      ext p; unfold FactorType.sqTrace adj fourth; ring
    rw [h, M.E_add, M.E_add, M.E_add, M.E_add, M.E_add]
    linarith only [M.E_one_le, M.E_adj_le 1, M.E_adj_le 2, M.E_fourth_le 2,
      M.E_adjAdj_le (i := (1 : Fin 3)) (q := (2 : Fin 3)) (Nat.lt_succ_self 1), M.E_adjFourth_le 1 2]
  | adjoint =>
    cases h12 : M.eq4 1 2 with
    | false =>
      apply not_tripleQuartic_separate M
      have h : (fun p => FactorType.adjoint.sqTrace (M.x 1) p * adj (M.x 2) p ^ 2) =
          fun p => 1 + adj (M.x 1) p + fourth (M.x 1) p + adj (M.x 2) p + fourth (M.x 2) p +
            adj (M.x 1) p * adj (M.x 2) p + adj (M.x 1) p * fourth (M.x 2) p +
            adj (M.x 2) p * fourth (M.x 1) p + fourth (M.x 1) p * fourth (M.x 2) p := by
        ext p; unfold FactorType.sqTrace adj fourth; ring
      rw [h, M.E_add, M.E_add, M.E_add, M.E_add, M.E_add, M.E_add, M.E_add, M.E_add]
      linarith only [M.E_one_le, M.E_adj_le 1, M.E_fourth_le 1, M.E_adj_le 2,
        M.E_fourth_le 2, M.E_adjAdj_le (i := (1 : Fin 3)) (q := (2 : Fin 3)) (Nat.lt_succ_self 1),
        M.E_adjFourth_le 1 2, M.E_adjFourth_le 2 1,
        M.E_fourthPair_le (i := 1) (q := 2) (by decide) h12]
    | true =>
      have hc := M.hcoinc 1 2 (by decide) h12
      let x := M.x 0
      let A := adj (M.x 0)
      let C := fourth (M.x 0)
      let b := adj (M.x 1)
      let a := adj (M.x 2)
      let B := fourth (M.x 2)
      have hB12 : ∀ p, fourth (M.x 1) p = B p := fun p => congrFun hc.1 p
      have hExb2_le : M.E (fun p => x p * b p ^ 2) ≤ 1 := by
        have h : (fun p => x p * b p ^ 2) = fun p =>
            1 + A p + b p + fourth (M.x 1) p + A p * b p + A p * fourth (M.x 1) p := by
          ext p; unfold x A b adj fourth; ring
        rw [h, M.E_add, M.E_add, M.E_add, M.E_add, M.E_add]
        linarith only [M.E_one_le, M.E_adj_le 0, M.E_adj_le 1, M.E_fourth_le 1,
          M.E_adjAdj_le (i := (0 : Fin 3)) (q := (1 : Fin 3)) Nat.zero_lt_one, M.E_adjFourth_le 0 1]
      have hEB2_le : M.E (fun p => B p ^ 2) ≤ 1 := by
        have h : (fun p => B p ^ 2) = fun p => B p * B p := by ext p; ring
        rw [h]; exact M.E_fourthSq_le 2
      have hZ1 : ∀ p, (B p * M.t p) ^ 2 ≤ (x p * b p ^ 2) * B p ^ 2 := by
        intro p
        have ht := M.ht p
        simp only [MixedKind.boundTrace, FactorType.sqTrace] at ht
        have hm := mul_le_mul_of_nonneg_left ht (sq_nonneg (B p))
        linarith [show (B p * M.t p) ^ 2 = B p ^ 2 * M.t p ^ 2 by ring,
          show (x p * b p ^ 2) * B p ^ 2 = B p ^ 2 * (x p * b p ^ 2) by ring]
      obtain ⟨heq1, hExb2, _⟩ := M.pairing_eq
        (fun p => mul_nonneg (M.hx 0 p) (sq_nonneg _)) (fun p => sq_nonneg _)
        hZ1 hExb2_le hEB2_le M.htarget
      have hb_ne : ∀ p, b p ≠ 0 := by
        intro p hb0
        have hu1 : M.x 1 p = 1 := by have : M.x 1 p - 1 = 0 := hb0; linarith
        have hBm1 : B p = -1 := by
          rw [← hB12 p]; unfold fourth; rw [hu1]; ring
        have h1p := (heq1 p).1
        rw [hb0, hBm1] at h1p
        norm_num at h1p
      have hxab : ∀ p, x p * a p ^ 2 = x p * b p ^ 2 := by
        intro p
        rcases coincident_dichotomy hc p with heq | ⟨_, _, _, hB0, _⟩
        · have hab : a p = b p := by unfold a b adj; rw [heq]
          rw [hab]
        · have h1p : x p * b p ^ 2 = B p ^ 2 := (heq1 p).1
          have hB0' : B p = 0 := hB0
          rw [hB0', zero_pow (by decide)] at h1p
          have hx0 : x p = 0 := (mul_eq_zero.mp h1p).resolve_right (pow_ne_zero 2 (hb_ne p))
          rw [hx0, zero_mul, zero_mul]
      have hExa2 : M.E (fun p => x p * a p ^ 2) = 1 := by
        have h : (fun p => x p * a p ^ 2) = fun p => x p * b p ^ 2 := funext hxab
        rw [h]; exact hExb2
      have hdec_b : M.E (fun _ => 1) + M.E A + M.E b + M.E B +
          M.E (fun p => A p * b p) + M.E (fun p => A p * B p) = 1 := by
        have h : (fun p => x p * b p ^ 2) = fun p =>
            1 + A p + b p + B p + A p * b p + A p * B p := by
          ext p; rw [← hB12 p]; unfold x A b adj fourth; ring
        rw [h, M.E_add, M.E_add, M.E_add, M.E_add, M.E_add] at hExb2
        exact hExb2
      have hdec_a : M.E (fun _ => 1) + M.E A + M.E a + M.E B +
          M.E (fun p => A p * a p) + M.E (fun p => A p * B p) = 1 := by
        have h : (fun p => x p * a p ^ 2) = fun p =>
            1 + A p + a p + B p + A p * a p + A p * B p := by
          ext p; unfold x A a B adj fourth; ring
        rw [h, M.E_add, M.E_add, M.E_add, M.E_add, M.E_add] at hExa2
        exact hExa2
      have hE1 : M.E (fun _ => 1) = 1 := by
        linarith only [hdec_b, M.E_one_le, M.E_adj_le 0, M.E_adj_le 1, M.E_fourth_le 2,
          M.E_adjAdj_le (i := (0 : Fin 3)) (q := (1 : Fin 3)) Nat.zero_lt_one, M.E_adjFourth_le 0 2]
      have hEA : M.E A = 0 := by
        linarith only [hdec_b, M.E_one_le, M.E_adj_le 0, M.E_adj_le 1, M.E_fourth_le 2,
          M.E_adjAdj_le (i := (0 : Fin 3)) (q := (1 : Fin 3)) Nat.zero_lt_one, M.E_adjFourth_le 0 2]
      have hEb : M.E b = 0 := by
        linarith only [hdec_b, M.E_one_le, M.E_adj_le 0, M.E_adj_le 1, M.E_fourth_le 2,
          M.E_adjAdj_le (i := (0 : Fin 3)) (q := (1 : Fin 3)) Nat.zero_lt_one, M.E_adjFourth_le 0 2]
      have hEB : M.E B = 0 := by
        linarith only [hdec_b, M.E_one_le, M.E_adj_le 0, M.E_adj_le 1, M.E_fourth_le 2,
          M.E_adjAdj_le (i := (0 : Fin 3)) (q := (1 : Fin 3)) Nat.zero_lt_one, M.E_adjFourth_le 0 2]
      have hEAb : M.E (fun p => A p * b p) = 0 := by
        linarith only [hdec_b, M.E_one_le, M.E_adj_le 0, M.E_adj_le 1, M.E_fourth_le 2,
          M.E_adjAdj_le (i := (0 : Fin 3)) (q := (1 : Fin 3)) Nat.zero_lt_one, M.E_adjFourth_le 0 2]
      have hEAB : M.E (fun p => A p * B p) = 0 := by
        linarith only [hdec_b, M.E_one_le, M.E_adj_le 0, M.E_adj_le 1, M.E_fourth_le 2,
          M.E_adjAdj_le (i := (0 : Fin 3)) (q := (1 : Fin 3)) Nat.zero_lt_one, M.E_adjFourth_le 0 2]
      have hEa : M.E a = 0 := by
        linarith only [hdec_a, hE1, hEA, hEB, hEAB, M.E_adj_le 2,
          M.E_adjAdj_le (i := (0 : Fin 3)) (q := (2 : Fin 3)) (Nat.zero_lt_succ 1)]
      have hEAa : M.E (fun p => A p * a p) = 0 := by
        linarith only [hdec_a, hE1, hEA, hEB, hEAB, M.E_adj_le 2,
          M.E_adjAdj_le (i := (0 : Fin 3)) (q := (2 : Fin 3)) (Nat.zero_lt_succ 1)]
      let J := fun p => (1 / 2 : ℝ) * a p + (1 / 2 : ℝ) * b p + 7 * (b p * a p) +
        2 * C p + (5 / 2 : ℝ) * (a p * C p) + (5 / 2 : ℝ) * (b p * C p) -
        4 * B p - 3 * A p - (A p * a p) - (A p * b p) - 3 * (A p * B p)
      have hEJ_le : M.E J ≤ 0 := by
        have h : J = fun p => (1 / 2 : ℝ) * a p + (1 / 2 : ℝ) * b p + 7 * (b p * a p) +
            2 * C p + (5 / 2 : ℝ) * (a p * C p) + (5 / 2 : ℝ) * (b p * C p) -
            4 * B p - 3 * A p - (A p * a p) - (A p * b p) - 3 * (A p * B p) := rfl
        rw [h, M.E_sub, M.E_sub, M.E_sub, M.E_sub, M.E_sub, M.E_add, M.E_add, M.E_add,
          M.E_add, M.E_add, M.E_smul, M.E_smul, M.E_smul, M.E_smul, M.E_smul,
          M.E_smul, M.E_smul, M.E_smul, M.E_smul]
        linarith only [hEa, hEb, M.E_adjAdj_le (i := (1 : Fin 3)) (q := (2 : Fin 3)) (Nat.lt_succ_self 1),
          M.E_fourth_le 0, M.E_adjFourth_le 2 0, M.E_adjFourth_le 1 0,
          hEB, hEA, hEAa, hEAb, hEAB]
      have hJ_pos : ∀ p, 0 < J p := by
        intro p
        rcases coincident_dichotomy hc p with heq | ⟨hsum, hprod, _, hB0, _⟩
        · have hab : a p = b p := by unfold a b adj; rw [heq]
          have hxb : x p * b p ^ 2 = B p ^ 2 := (heq1 p).1
          have hBid : B p = b p ^ 2 - b p - 1 := by
            rw [← hB12 p]; unfold b fourth adj; ring
          have hb4J : b p ^ 4 * J p = quarticPoly (b p) := by
            unfold J A C quarticPoly adj fourth
            rw [hab]
            have h1 : b p ^ 4 * (x p ^ 2 - 3 * x p + 1) =
                (x p * b p ^ 2) ^ 2 - 3 * b p ^ 2 * (x p * b p ^ 2) + b p ^ 4 := by ring
            have h2 : b p ^ 4 * (x p - 1) = b p ^ 2 * (x p * b p ^ 2) - b p ^ 4 := by ring
            have h3 : b p ^ 4 * ((x p - 1) * b p) =
                b p ^ 3 * (x p * b p ^ 2) - b p ^ 5 := by ring
            have h4 : b p ^ 4 * ((x p - 1) * B p) =
                b p ^ 2 * B p * (x p * b p ^ 2) - b p ^ 4 * B p := by ring
            have h5 : b p ^ 4 * (b p * (x p ^ 2 - 3 * x p + 1)) =
                b p * ((x p * b p ^ 2) ^ 2 - 3 * b p ^ 2 * (x p * b p ^ 2) + b p ^ 4) := by ring
            have hexp : b p ^ 4 * ((1 / 2 : ℝ) * b p + (1 / 2 : ℝ) * b p + 7 * (b p * b p) +
                2 * (x p ^ 2 - 3 * x p + 1) + (5 / 2 : ℝ) * (b p * (x p ^ 2 - 3 * x p + 1)) +
                (5 / 2 : ℝ) * (b p * (x p ^ 2 - 3 * x p + 1)) -
                4 * B p - 3 * (x p - 1) - (x p - 1) * b p - (x p - 1) * b p -
                3 * ((x p - 1) * B p)) =
                b p ^ 5 + 7 * b p ^ 6 +
                2 * (b p ^ 4 * (x p ^ 2 - 3 * x p + 1)) +
                5 * (b p ^ 4 * (b p * (x p ^ 2 - 3 * x p + 1))) -
                4 * b p ^ 4 * B p - 3 * (b p ^ 4 * (x p - 1)) -
                2 * (b p ^ 4 * ((x p - 1) * b p)) -
                3 * (b p ^ 4 * ((x p - 1) * B p)) := by ring
            rw [hexp, h1, h5, h2, h3, h4, hxb, hBid]
            ring
          have hb4_pos : 0 < b p ^ 4 := by
            have hsq : 0 < b p ^ 2 := sq_pos_of_ne_zero (hb_ne p)
            have : b p ^ 4 = (b p ^ 2) ^ 2 := by ring
            rw [this]; exact sq_pos_of_pos hsq
          have hb_ge : -1 ≤ b p := by
            have := M.hx 1 p; unfold b adj; linarith
          have hG_pos : 0 < quarticPoly (b p) := quarticPoly_pos hb_ge
          rw [← hb4J] at hG_pos
          exact pos_of_mul_pos_right hG_pos hb4_pos.le
        · have h1p : x p * b p ^ 2 = B p ^ 2 := (heq1 p).1
          have hB0' : B p = 0 := hB0
          rw [hB0', zero_pow (by decide)] at h1p
          have hx0 : x p = 0 := (mul_eq_zero.mp h1p).resolve_right (pow_ne_zero 2 (hb_ne p))
          have hA0 : A p = -1 := by unfold A adj; change x p - 1 = -1; rw [hx0]; ring
          have hC0 : C p = 1 := by unfold C fourth; change x p ^ 2 - 3 * x p + 1 = 1; rw [hx0]; ring
          have hJ2 : J p = 2 := by
            unfold J
            rw [hA0, hC0, hB0']
            have hs : a p + b p = 1 := by unfold a b; linarith
            have hp : b p * a p = -1 := hprod
            linarith
          rw [hJ2]; norm_num
      obtain ⟨p₀, _⟩ : ∃ p : α, p ∈ Finset.univ := by
        by_contra! hemp
        have : M.E (fun _ => 1) = 0 := by
          unfold ExactAvg.E
          exact Finset.sum_eq_zero (fun p hp => absurd hp (hemp p))
        linarith
      have hEJ_pos : 0 < M.E J :=
        Finset.sum_pos (fun p _ => mul_pos (M.hw p) (hJ_pos p)) ⟨p₀, Finset.mem_univ p₀⟩
      linarith

end TruthMines.Results.MixedTensor
