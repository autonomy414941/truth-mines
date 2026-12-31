module

public import TruthMines.Results.MixedTensor.ExactModel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact contradiction for four-factor degree-six mixed tensor products

Proves `ExactAvg.not_fourMixed` (degrees `24` and `36`) across all fourth-power
coincidence patterns.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Results.MixedTensor

open TruthMines.Core.NumberTheory.Analytic.EulerHalfDisk TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.GL2Trace Finset

private lemma i01 : (0 : Fin 4) < (1 : Fin 4) := Nat.zero_lt_one
private lemma i02 : (0 : Fin 4) < (2 : Fin 4) := Nat.zero_lt_succ 1
private lemma i03 : (0 : Fin 4) < (3 : Fin 4) := Nat.zero_lt_succ 2
private lemma i12 : (1 : Fin 4) < (2 : Fin 4) := Nat.lt_succ_self 1
private lemma i13 : (1 : Fin 4) < (3 : Fin 4) := by show 1 < 3; omega
private lemma i23 : (2 : Fin 4) < (3 : Fin 4) := Nat.lt_succ_self 2

private lemma four_pairing_locus {x y v w q : ℝ}
    (h1 : x * v = q) (h2 : y * w = q) (h3 : x * w = q) (h4 : x * y = q) :
    0 < x * y → x = y ∧ v = x ∧ w = x := by
  intro hpos
  have hx_ne : x ≠ 0 := fun h0 => by rw [h0, zero_mul] at hpos; linarith
  have hy_ne : y ≠ 0 := fun h0 => by rw [h0, mul_zero] at hpos; linarith
  have hvy : v = y := by
    have : x * (v - y) = 0 := by linarith only [h1, h4]
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hx_ne)
  have hwy : w = y := by
    have : x * (w - y) = 0 := by linarith only [h3, h4]
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hx_ne)
  have hwx : w = x := by
    have : y * (w - x) = 0 := by linarith only [h2, h4]
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hy_ne)
  exact ⟨by linarith only [hwy, hwx], by linarith only [hvy, hwy, hwx], hwx⟩

private lemma four_locus_J_nonneg {x y s t q : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : -1 ≤ s) (ht : -1 ≤ t)
    (h1 : x * s ^ 2 = q) (h2 : y * t ^ 2 = q) (h3 : x * t ^ 2 = q)
    (h4 : y * s ^ 2 = q) (h5 : x * y = q) (h6 : s ^ 2 * t ^ 2 = q)
    (hloc : 4 - 2 * (x + y) - (s ^ 2 + t ^ 2) + 2 * (x * y) = 0) :
    0 ≤ s + t + 3 * ((x ^ 2 - 3 * x + 1) * (y ^ 2 - 3 * y + 1)) -
      3 * ((x - 1) * (y - 1)) - (1 / 4 : ℝ) * s ^ 2 - (1 / 4 : ℝ) * t ^ 2 := by
  let S := x + y
  let H := s ^ 2 + t ^ 2
  let U := x * y
  have hdiff_id : (x ^ 2 - 3 * x + 1) * (y ^ 2 - 3 * y + 1) - (x - 1) * (y - 1) =
      U * (U - 3 * S + 6) + S * (S - 2) := by unfold U S; ring
  rcases eq_or_lt_of_le (mul_nonneg hx hy) with hU0' | hUpos
  · have hU0 : U = 0 := hU0'.symm
    have hq0 : q = 0 := by linarith only [h5, hU0]
    by_cases hH0 : H = 0
    · have hs0 : s = 0 := sq_eq_zero_iff.mp (by unfold H at hH0; linarith [sq_nonneg s, sq_nonneg t])
      have ht0 : t = 0 := sq_eq_zero_iff.mp (by unfold H at hH0; linarith [sq_nonneg s, sq_nonneg t])
      have hS2 : S = 2 := by change 4 - 2 * S - H + 2 * U = 0 at hloc; linarith only [hloc, hH0, hU0]
      have hd0 : (x ^ 2 - 3 * x + 1) * (y ^ 2 - 3 * y + 1) - (x - 1) * (y - 1) = 0 := by
        rw [hdiff_id, hU0, hS2]; ring
      rw [hs0, ht0]; linarith only [hd0]
    · have hx0 : x = 0 := by
        have : x * H = 0 := by unfold H; linarith only [h1, h3, hq0]
        exact (mul_eq_zero.mp this).resolve_right hH0
      have hy0 : y = 0 := by
        have : y * H = 0 := by unfold H; linarith only [h2, h4, hq0]
        exact (mul_eq_zero.mp this).resolve_right hH0
      have hS0 : S = 0 := by unfold S; linarith only [hx0, hy0]
      have hH4 : s ^ 2 + t ^ 2 = 4 := by
        change 4 - 2 * S - (s ^ 2 + t ^ 2) + 2 * U = 0 at hloc
        linarith only [hloc, hS0, hU0]
      have hd0 : (x ^ 2 - 3 * x + 1) * (y ^ 2 - 3 * y + 1) - (x - 1) * (y - 1) = 0 := by
        rw [hdiff_id, hU0, hS0]; ring
      have hst0 : s ^ 2 * t ^ 2 = 0 := by rw [h6, hq0]
      rcases mul_eq_zero.mp hst0 with hs2_0 | ht2_0
      · have hs0 : s = 0 := sq_eq_zero_iff.mp hs2_0
        have ht4 : t ^ 2 = 4 := by linarith only [hH4, hs2_0]
        have ht2 : t = 2 := by
          have : (t - 2) * (t + 2) = 0 := by linarith only [ht4, show (t - 2) * (t + 2) = t ^ 2 - 4 by ring]
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right (by linarith only [ht]))
        linarith only [hd0, hs0, ht2, hH4]
      · have ht0 : t = 0 := sq_eq_zero_iff.mp ht2_0
        have hs4 : s ^ 2 = 4 := by linarith only [hH4, ht2_0]
        have hs2 : s = 2 := by
          have : (s - 2) * (s + 2) = 0 := by linarith only [hs4, show (s - 2) * (s + 2) = s ^ 2 - 4 by ring]
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right (by linarith only [hs]))
        linarith only [hd0, ht0, hs2, hH4]
  · obtain ⟨hxy, hsx, htx⟩ := four_pairing_locus h1 h2 h3 h5 hUpos
    have hS2x : S = 2 * x := by unfold S; linarith only [hxy]
    have hUx2 : U = x ^ 2 := by unfold U; rw [← hxy]; ring
    have hquad : (x - 1) * (x - 2) = 0 := by
      have hl : 4 - 2 * (2 * x) - (x + x) + 2 * x ^ 2 = 0 := by
        have hloc' := hloc
        rw [← hxy, hsx, htx] at hloc'
        linarith only [hloc', show x * x = x ^ 2 by ring]
      linarith only [hl, show 2 * ((x - 1) * (x - 2)) = 4 - 2 * (2 * x) - (x + x) + 2 * x ^ 2 by ring]
    rcases mul_eq_zero.mp hquad with hx1 | hx2
    · have hxeq : x = 1 := sub_eq_zero.mp hx1
      have hS2 : S = 2 := by rw [hS2x, hxeq]; ring
      have hU1 : U = 1 := by rw [hUx2, hxeq]; ring
      have hd1 : (x ^ 2 - 3 * x + 1) * (y ^ 2 - 3 * y + 1) - (x - 1) * (y - 1) = 1 := by
        rw [hdiff_id, hU1, hS2]; ring
      have hs1 : s ^ 2 = 1 := by rw [hsx, hxeq]
      have ht1 : t ^ 2 = 1 := by rw [htx, hxeq]
      linarith only [hd1, hs, ht, hs1, ht1]
    · have hxeq : x = 2 := sub_eq_zero.mp hx2
      have hS4 : S = 4 := by rw [hS2x, hxeq]; ring
      have hU4 : U = 4 := by rw [hUx2, hxeq]; ring
      have hd0 : (x ^ 2 - 3 * x + 1) * (y ^ 2 - 3 * y + 1) - (x - 1) * (y - 1) = 0 := by
        rw [hdiff_id, hU4, hS4]; ring
      have hs2 : s ^ 2 = 2 := by rw [hsx, hxeq]
      have ht2 : t ^ 2 = 2 := by rw [htx, hxeq]
      have hs_gt1 : 1 < s := by
        by_contra! hle
        have : (s - 1) * (s + 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith only [hle]) (by linarith only [hs])
        linarith only [this, hs2, show (s - 1) * (s + 1) = s ^ 2 - 1 by ring]
      have ht_gt1 : 1 < t := by
        by_contra! hle
        have : (t - 1) * (t + 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith only [hle]) (by linarith only [ht])
        linarith only [this, ht2, show (t - 1) * (t + 1) = t ^ 2 - 1 by ring]
      linarith only [hd0, hs2, ht2, hs_gt1, ht_gt1]

/-- Contradiction for `fourMixed` (`(π₀ boxtimes D₂(r), π₁ boxtimes D₃(2))`). -/
lemma ExactAvg.not_fourMixed {r : FactorType} {α : Type} [Fintype α]
    (M : ExactAvg (.fourMixed r) α) : False := by
  let x := M.x 0
  let y := M.x 1
  let v := fun p => r.sqTrace (M.x 2) p
  let w := fun p => adj (M.x 3) p ^ 2
  let a₀ := adj (M.x 0)
  let a₁ := adj (M.x 1)
  let B₀ := fourth (M.x 0)
  let B₁ := fourth (M.x 1)
  let t₃ := adj (M.x 3)
  let B₃ := fourth (M.x 3)
  have hv_nn : ∀ p, 0 ≤ v p := by
    intro p; cases r with
    | standard => exact M.hx 2 p
    | adjoint => exact sq_nonneg _
  have hw_nn : ∀ p, 0 ≤ w p := fun _ => sq_nonneg _
  have hExv_le : M.E (fun p => x p * v p) ≤ 1 := by
    cases r with
    | standard =>
      have h : (fun p => x p * v p) = fun p =>
          1 + a₀ p + adj (M.x 2) p + a₀ p * adj (M.x 2) p := by
        ext p; unfold x v a₀ FactorType.sqTrace adj; ring
      rw [h, M.E_add, M.E_add, M.E_add]
      linarith only [M.E_one_le, M.E_adj_le 0, M.E_adj_le 2, M.E_adjAdj_le i02]
    | adjoint =>
      have h : (fun p => x p * v p) = fun p =>
          1 + a₀ p + adj (M.x 2) p + fourth (M.x 2) p +
            a₀ p * adj (M.x 2) p + a₀ p * fourth (M.x 2) p := by
        ext p; unfold x v a₀ FactorType.sqTrace adj fourth; ring
      rw [h, M.E_add, M.E_add, M.E_add, M.E_add, M.E_add]
      linarith only [M.E_one_le, M.E_adj_le 0, M.E_adj_le 2, M.E_fourth_le 2,
        M.E_adjAdj_le i02, M.E_adjFourth_le 0 2]
  have hEyw_le : M.E (fun p => y p * w p) ≤ 1 := by
    have h : (fun p => y p * w p) = fun p =>
        1 + a₁ p + t₃ p + B₃ p + a₁ p * t₃ p + a₁ p * B₃ p := by
      ext p; unfold y w a₁ t₃ B₃ adj fourth; ring
    rw [h, M.E_add, M.E_add, M.E_add, M.E_add, M.E_add]
    linarith only [M.E_one_le, M.E_adj_le 1, M.E_adj_le 3, M.E_fourth_le 3,
      M.E_adjAdj_le i13, M.E_adjFourth_le 1 3]
  have hExw_le : M.E (fun p => x p * w p) ≤ 1 := by
    have h : (fun p => x p * w p) = fun p =>
        1 + a₀ p + t₃ p + B₃ p + a₀ p * t₃ p + a₀ p * B₃ p := by
      ext p; unfold x w a₀ t₃ B₃ adj fourth; ring
    rw [h, M.E_add, M.E_add, M.E_add, M.E_add, M.E_add]
    linarith only [M.E_one_le, M.E_adj_le 0, M.E_adj_le 3, M.E_fourth_le 3,
      M.E_adjAdj_le i03, M.E_adjFourth_le 0 3]
  have hEyv_le : M.E (fun p => y p * v p) ≤ 1 := by
    cases r with
    | standard =>
      have h : (fun p => y p * v p) = fun p =>
          1 + a₁ p + adj (M.x 2) p + a₁ p * adj (M.x 2) p := by
        ext p; unfold y v a₁ FactorType.sqTrace adj; ring
      rw [h, M.E_add, M.E_add, M.E_add]
      linarith only [M.E_one_le, M.E_adj_le 1, M.E_adj_le 2, M.E_adjAdj_le i12]
    | adjoint =>
      have h : (fun p => y p * v p) = fun p =>
          1 + a₁ p + adj (M.x 2) p + fourth (M.x 2) p +
            a₁ p * adj (M.x 2) p + a₁ p * fourth (M.x 2) p := by
        ext p; unfold y v a₁ FactorType.sqTrace adj fourth; ring
      rw [h, M.E_add, M.E_add, M.E_add, M.E_add, M.E_add]
      linarith only [M.E_one_le, M.E_adj_le 1, M.E_adj_le 2, M.E_fourth_le 2,
        M.E_adjAdj_le i12, M.E_adjFourth_le 1 2]
  have hZ1 : ∀ p, M.t p ^ 2 ≤ (x p * v p) * (y p * w p) := by
    intro p
    have ht := M.ht p; simp only [MixedKind.boundTrace] at ht
    linarith only [ht, show (x p * v p) * (y p * w p) = x p * y p * v p * w p by ring]
  have hZ2 : ∀ p, M.t p ^ 2 ≤ (x p * w p) * (y p * v p) := by
    intro p
    have ht := M.ht p; simp only [MixedKind.boundTrace] at ht
    linarith only [ht, show (x p * w p) * (y p * v p) = x p * y p * v p * w p by ring]
  obtain ⟨heq1, hExv, hEyw⟩ := M.pairing_eq
    (fun p => mul_nonneg (M.hx 0 p) (hv_nn p))
    (fun p => mul_nonneg (M.hx 1 p) (hw_nn p))
    hZ1 hExv_le hEyw_le M.htarget
  obtain ⟨heq2, hExw, hEyv⟩ := M.pairing_eq
    (fun p => mul_nonneg (M.hx 0 p) (hw_nn p))
    (fun p => mul_nonneg (M.hx 1 p) (hv_nn p))
    hZ2 hExw_le hEyv_le M.htarget
  have hdec_xw : M.E (fun _ => 1) + M.E a₀ + M.E t₃ + M.E B₃ +
      M.E (fun p => a₀ p * t₃ p) + M.E (fun p => a₀ p * B₃ p) = 1 := by
    have h : (fun p => x p * w p) = fun p =>
        1 + a₀ p + t₃ p + B₃ p + a₀ p * t₃ p + a₀ p * B₃ p := by
      ext p; unfold x w a₀ t₃ B₃ adj fourth; ring
    rw [h, M.E_add, M.E_add, M.E_add, M.E_add, M.E_add] at hExw
    exact hExw
  have hdec_yw : M.E (fun _ => 1) + M.E a₁ + M.E t₃ + M.E B₃ +
      M.E (fun p => a₁ p * t₃ p) + M.E (fun p => a₁ p * B₃ p) = 1 := by
    have h : (fun p => y p * w p) = fun p =>
        1 + a₁ p + t₃ p + B₃ p + a₁ p * t₃ p + a₁ p * B₃ p := by
      ext p; unfold y w a₁ t₃ B₃ adj fourth; ring
    rw [h, M.E_add, M.E_add, M.E_add, M.E_add, M.E_add] at hEyw
    exact hEyw
  have hE1 : M.E (fun _ => 1) = 1 := by
    linarith only [hdec_xw, M.E_one_le, M.E_adj_le 0, M.E_adj_le 3, M.E_fourth_le 3,
      M.E_adjAdj_le i03, M.E_adjFourth_le 0 3]
  have hEa0 : M.E a₀ = 0 := by
    linarith only [hdec_xw, M.E_one_le, M.E_adj_le 0, M.E_adj_le 3, M.E_fourth_le 3,
      M.E_adjAdj_le i03, M.E_adjFourth_le 0 3]
  have hEt3 : M.E t₃ = 0 := by
    linarith only [hdec_xw, M.E_one_le, M.E_adj_le 0, M.E_adj_le 3, M.E_fourth_le 3,
      M.E_adjAdj_le i03, M.E_adjFourth_le 0 3]
  have hEB3 : M.E B₃ = 0 := by
    linarith only [hdec_xw, M.E_one_le, M.E_adj_le 0, M.E_adj_le 3, M.E_fourth_le 3,
      M.E_adjAdj_le i03, M.E_adjFourth_le 0 3]
  have hEa1 : M.E a₁ = 0 := by
    linarith only [hdec_yw, hE1, hEt3, hEB3, M.E_adj_le 1,
      M.E_adjAdj_le i13, M.E_adjFourth_le 1 3]
  have hEw : M.E w = 1 := by
    have hw' : w = fun p => 1 + t₃ p + B₃ p := by ext p; unfold w t₃ B₃ adj fourth; ring
    rw [hw', M.E_add, M.E_add]; linarith only [hE1, hEt3, hEB3]
  have hEa0w : M.E (fun p => a₀ p * w p) = 0 := by
    have h : (fun p => a₀ p * w p) = fun p => x p * w p - w p := by
      ext p; unfold x a₀ adj; ring
    rw [h, M.E_sub]; linarith only [hExw, hEw]
  have hEa1w : M.E (fun p => a₁ p * w p) = 0 := by
    have h : (fun p => a₁ p * w p) = fun p => y p * w p - w p := by
      ext p; unfold y a₁ adj; ring
    rw [h, M.E_sub]; linarith only [hEyw, hEw]
  have hEv : M.E v = 1 := by
    cases r with
    | standard =>
      have h : (fun p => x p * v p) = fun p =>
          1 + a₀ p + adj (M.x 2) p + a₀ p * adj (M.x 2) p := by
        ext p; unfold x v a₀ FactorType.sqTrace adj; ring
      have hv' : v = fun p => 1 + adj (M.x 2) p := by
        ext p; unfold v FactorType.sqTrace adj; ring
      rw [h, M.E_add, M.E_add, M.E_add] at hExv
      rw [hv', M.E_add]
      linarith only [hExv, hE1, hEa0, M.E_adj_le 2, M.E_adjAdj_le i02]
    | adjoint =>
      have h : (fun p => x p * v p) = fun p =>
          1 + a₀ p + adj (M.x 2) p + fourth (M.x 2) p +
            a₀ p * adj (M.x 2) p + a₀ p * fourth (M.x 2) p := by
        ext p; unfold x v a₀ FactorType.sqTrace adj fourth; ring
      have hv' : v = fun p => 1 + adj (M.x 2) p + fourth (M.x 2) p := by
        ext p; unfold v FactorType.sqTrace adj fourth; ring
      rw [h, M.E_add, M.E_add, M.E_add, M.E_add, M.E_add] at hExv
      rw [hv', M.E_add, M.E_add]
      linarith only [hExv, hE1, hEa0, M.E_adj_le 2, M.E_fourth_le 2,
        M.E_adjAdj_le i02, M.E_adjFourth_le 0 2]
  have hEa0v : M.E (fun p => a₀ p * v p) = 0 := by
    have h : (fun p => a₀ p * v p) = fun p => x p * v p - v p := by
      ext p; unfold x a₀ adj; ring
    rw [h, M.E_sub]; linarith only [hExv, hEv]
  have hEa1v : M.E (fun p => a₁ p * v p) = 0 := by
    have h : (fun p => a₁ p * v p) = fun p => y p * v p - v p := by
      ext p; unfold y a₁ adj; ring
    rw [h, M.E_sub]; linarith only [hEyv, hEv]
  have hEx : M.E x = 1 := by
    have h : x = fun p => 1 + a₀ p := by ext p; unfold x a₀ adj; ring
    rw [h, M.E_add]; linarith only [hE1, hEa0]
  have hEy : M.E y = 1 := by
    have h : y = fun p => 1 + a₁ p := by ext p; unfold y a₁ adj; ring
    rw [h, M.E_add]; linarith only [hE1, hEa1]
  have hEx2 : M.E (fun p => x p ^ 2) ≤ 2 := by
    have h : (fun p => x p ^ 2) = fun p => 2 * 1 + 3 * a₀ p + B₀ p := by
      ext p; unfold x a₀ B₀ adj fourth; ring
    rw [h, M.E_add, M.E_add, M.E_smul, M.E_smul]
    linarith only [hE1, hEa0, M.E_fourth_le 0]
  have hEy2 : M.E (fun p => y p ^ 2) ≤ 2 := by
    have h : (fun p => y p ^ 2) = fun p => 2 * 1 + 3 * a₁ p + B₁ p := by
      ext p; unfold y a₁ B₁ adj fourth; ring
    rw [h, M.E_add, M.E_add, M.E_smul, M.E_smul]
    linarith only [hE1, hEa1, M.E_fourth_le 1]
  have hExy_le : M.E (fun p => x p * y p) ≤ 1 := by
    have h : (fun p => x p * y p) = fun p => 1 + a₀ p + a₁ p + a₀ p * a₁ p := by
      ext p; unfold x y a₀ a₁ adj; ring
    rw [h, M.E_add, M.E_add, M.E_add]
    linarith only [hE1, hEa0, hEa1, M.E_adjAdj_le i01]
  have hEw2 : M.E (fun p => w p ^ 2) ≤ 3 := by
    have h : (fun p => w p ^ 2) = fun p =>
        2 * 1 + 3 * t₃ p + 3 * B₃ p + 2 * (t₃ p * B₃ p) + B₃ p * B₃ p := by
      ext p; unfold w t₃ B₃ adj fourth; ring
    rw [h, M.E_add, M.E_add, M.E_add, M.E_add, M.E_smul, M.E_smul, M.E_smul, M.E_smul]
    linarith only [hE1, hEt3, hEB3, M.E_adjFourth_le 3 3, M.E_fourthSq_le 3]
  have hmain (hEvw_le : M.E (fun p => v p * w p) ≤ 1) : False := by
    have hZ3 : ∀ p, M.t p ^ 2 ≤ (x p * y p) * (v p * w p) := by
      intro p
      have ht := M.ht p; simp only [MixedKind.boundTrace] at ht
      linarith only [ht, show (x p * y p) * (v p * w p) = x p * y p * v p * w p by ring]
    obtain ⟨heq3, hExy, hEvw⟩ := M.pairing_eq
      (fun p => mul_nonneg (M.hx 0 p) (M.hx 1 p))
      (fun p => mul_nonneg (hv_nn p) (hw_nn p))
      hZ3 hExy_le hEvw_le M.htarget
    have hEa0a1 : M.E (fun p => a₀ p * a₁ p) = 0 := by
      have h : (fun p => x p * y p) = fun p => 1 + a₀ p + a₁ p + a₀ p * a₁ p := by
        ext p; unfold x y a₀ a₁ adj; ring
      rw [h, M.E_add, M.E_add, M.E_add] at hExy
      linarith only [hExy, hE1, hEa0, hEa1]
    have hfour : ∀ p, 0 < x p * y p → x p = y p ∧ v p = x p ∧ w p = x p := by
      intro p
      exact four_pairing_locus
        (by linarith only [(heq1 p).1, (heq1 p).2])
        (heq1 p).2
        (by linarith only [(heq2 p).1, (heq2 p).2])
        (by linarith only [(heq3 p).1, (heq3 p).2])
    cases h01 : M.eq4 0 1 with
    | true =>
      have hc01 := M.hcoinc 0 1 i01 h01
      have hall_xy : ∀ p, x p = y p := by
        intro p
        rcases coincident_dichotomy hc01 p with heq | ⟨_, _, _, _, hprod⟩
        · exact heq
        · have hpos : 0 < x p * y p := by change 0 < M.x 0 p * M.x 1 p; rw [hprod]; norm_num
          exact (hfour p hpos).1
      obtain ⟨p, hp⟩ := M.exists_ne_pair hE1 i01
      exact hp (hall_xy p)
    | false =>
      have hEB0B1 : M.E (fun p => B₀ p * B₁ p) ≤ 0 := M.E_fourthPair_le i01 h01
      let K := fun p => (4 - 2 * (x p + y p) - (v p + w p) + 2 * (x p * y p)) ^ 2
      have hUHS : ∀ p, (x p * y p) * ((v p + w p) - (x p + y p)) = 0 := by
        intro p
        rcases eq_or_lt_of_le (mul_nonneg (show 0 ≤ x p from M.hx 0 p)
            (show 0 ≤ y p from M.hx 1 p)) with h0 | hpos
        · rw [← h0, zero_mul]
        · obtain ⟨hxy, hvx, hwx⟩ := hfour p hpos
          rw [← hxy, hvx, hwx]; ring
      have hKid : K = fun p => -8 * 1 + (v p ^ 2 + w p ^ 2 + 2 * (v p * w p)) -
          16 * a₀ p - 16 * a₁ p + 4 * (a₀ p * v p) + 4 * (a₀ p * w p) +
          4 * (a₁ p * v p) + 4 * (a₁ p * w p) - 12 * (a₀ p * a₁ p) +
          4 * (B₀ p * B₁ p) := by
        ext p
        have h0 := hUHS p
        have hpoly : (4 - 2 * (x p + y p) - (v p + w p) + 2 * (x p * y p)) ^ 2 +
            4 * ((x p * y p) * ((v p + w p) - (x p + y p))) =
            -8 * 1 + (v p ^ 2 + w p ^ 2 + 2 * (v p * w p)) -
              16 * a₀ p - 16 * a₁ p + 4 * (a₀ p * v p) + 4 * (a₀ p * w p) +
              4 * (a₁ p * v p) + 4 * (a₁ p * w p) - 12 * (a₀ p * a₁ p) +
              4 * (B₀ p * B₁ p) := by
          unfold x y a₀ a₁ B₀ B₁ adj fourth; ring
        unfold K; linarith only [h0, hpoly]
      have hEK_eq : M.E K = -6 + M.E (fun p => v p ^ 2) + M.E (fun p => w p ^ 2) +
          4 * M.E (fun p => B₀ p * B₁ p) := by
        rw [hKid, M.E_add, M.E_sub, M.E_add, M.E_add, M.E_add, M.E_add, M.E_sub,
          M.E_sub, M.E_add, M.E_add, M.E_add, M.E_smul, M.E_smul, M.E_smul,
          M.E_smul, M.E_smul, M.E_smul, M.E_smul, M.E_smul, M.E_smul, M.E_smul]
        linarith only [hE1, hEvw, hEa0, hEa1, hEa0v, hEa0w, hEa1v, hEa1w, hEa0a1]
      cases r with
      | standard =>
        have hEv2 : M.E (fun p => v p ^ 2) ≤ 2 := by
          have h : (fun p => v p ^ 2) = fun p =>
              2 * 1 + 3 * adj (M.x 2) p + fourth (M.x 2) p := by
            ext p; unfold v FactorType.sqTrace adj fourth; ring
          rw [h, M.E_add, M.E_add, M.E_smul, M.E_smul]
          linarith only [hE1, M.E_adj_le 2, M.E_fourth_le 2]
        have hEK_nn : 0 ≤ M.E K := M.E_nonneg (fun _ => sq_nonneg _)
        linarith only [hEK_eq, hEv2, hEw2, hEB0B1, hEK_nn]
      | adjoint =>
        let s₂ := adj (M.x 2)
        let B₂ := fourth (M.x 2)
        have hdec_xv : M.E (fun _ => 1) + M.E a₀ + M.E s₂ + M.E B₂ +
            M.E (fun p => a₀ p * s₂ p) + M.E (fun p => a₀ p * B₂ p) = 1 := by
          have h : (fun p => x p * v p) = fun p =>
              1 + a₀ p + s₂ p + B₂ p + a₀ p * s₂ p + a₀ p * B₂ p := by
            ext p; unfold x v a₀ s₂ B₂ FactorType.sqTrace adj fourth; ring
          rw [h, M.E_add, M.E_add, M.E_add, M.E_add, M.E_add] at hExv
          exact hExv
        have hEs2 : M.E s₂ = 0 := by
          linarith only [hdec_xv, hE1, hEa0, M.E_adj_le 2, M.E_fourth_le 2,
            M.E_adjAdj_le i02, M.E_adjFourth_le 0 2]
        have hEB2 : M.E B₂ = 0 := by
          linarith only [hdec_xv, hE1, hEa0, M.E_adj_le 2, M.E_fourth_le 2,
            M.E_adjAdj_le i02, M.E_adjFourth_le 0 2]
        have hEv2 : M.E (fun p => v p ^ 2) ≤ 3 := by
          have h : (fun p => v p ^ 2) = fun p =>
              2 * 1 + 3 * s₂ p + 3 * B₂ p + 2 * (s₂ p * B₂ p) + B₂ p * B₂ p := by
            ext p; unfold v s₂ B₂ FactorType.sqTrace adj fourth; ring
          rw [h, M.E_add, M.E_add, M.E_add, M.E_add, M.E_smul, M.E_smul, M.E_smul, M.E_smul]
          linarith only [hE1, hEs2, hEB2, M.E_adjFourth_le 2 2, M.E_fourthSq_le 2]
        have hEK_le : M.E K ≤ 0 := by linarith only [hEK_eq, hEv2, hEw2, hEB0B1]
        have hK0 := M.eq_zero_of_nonneg (fun _ => sq_nonneg _) hEK_le
        let J := fun p => s₂ p + t₃ p + 3 * (B₀ p * B₁ p) - 3 * (a₀ p * a₁ p) -
          (1 / 4 : ℝ) * v p - (1 / 4 : ℝ) * w p
        have hEJ_le : M.E J ≤ -1 / 2 := by
          have h : J = fun p => s₂ p + t₃ p + 3 * (B₀ p * B₁ p) - 3 * (a₀ p * a₁ p) -
              (1 / 4 : ℝ) * v p - (1 / 4 : ℝ) * w p := rfl
          rw [h, M.E_sub, M.E_sub, M.E_sub, M.E_add, M.E_add, M.E_smul, M.E_smul,
            M.E_smul, M.E_smul]
          linarith only [hEs2, hEt3, hEB0B1, hEa0a1, hEv, hEw]
        have hJ_nn : ∀ p, 0 ≤ J p := by
          intro p
          exact four_locus_J_nonneg (M.hx 0 p) (M.hx 1 p)
            (by have := M.hx 2 p; unfold s₂ adj; linarith)
            (by have := M.hx 3 p; unfold t₃ adj; linarith)
            (by change x p * v p = -M.t p; linarith only [(heq1 p).1, (heq1 p).2])
            (heq1 p).2
            (by change x p * w p = -M.t p; linarith only [(heq2 p).1, (heq2 p).2])
            (heq2 p).2
            (by linarith only [(heq3 p).1, (heq3 p).2])
            (heq3 p).2
            (sq_eq_zero_iff.mp (hK0 p))
        linarith only [M.E_nonneg hJ_nn, hEJ_le]
  cases r with
  | standard =>
    apply hmain
    have h : (fun p => v p * w p) = fun p =>
        1 + adj (M.x 2) p + t₃ p + B₃ p +
          adj (M.x 2) p * t₃ p + adj (M.x 2) p * B₃ p := by
      ext p; unfold v w t₃ B₃ FactorType.sqTrace adj fourth; ring
    rw [h, M.E_add, M.E_add, M.E_add, M.E_add, M.E_add]
    linarith only [M.E_one_le, M.E_adj_le 2, M.E_adj_le 3, M.E_fourth_le 3,
      M.E_adjAdj_le i23, M.E_adjFourth_le 2 3]
  | adjoint =>
    cases h23 : M.eq4 2 3 with
    | false =>
      apply hmain
      have h : (fun p => v p * w p) = fun p =>
          1 + adj (M.x 2) p + fourth (M.x 2) p + t₃ p + B₃ p +
            adj (M.x 2) p * t₃ p + adj (M.x 2) p * B₃ p +
            t₃ p * fourth (M.x 2) p + fourth (M.x 2) p * B₃ p := by
        ext p; unfold v w t₃ B₃ FactorType.sqTrace adj fourth; ring
      rw [h, M.E_add, M.E_add, M.E_add, M.E_add, M.E_add, M.E_add, M.E_add, M.E_add]
      linarith only [M.E_one_le, M.E_adj_le 2, M.E_fourth_le 2, M.E_adj_le 3,
        M.E_fourth_le 3, M.E_adjAdj_le i23, M.E_adjFourth_le 2 3,
        M.E_adjFourth_le 3 2, M.E_fourthPair_le i23 h23]
    | true =>
      have hc23 := M.hcoinc 2 3 i23 h23
      let s₂ := adj (M.x 2)
      have hpt : ∀ p, 9 * (s₂ p - t₃ p) ^ 2 ≤ 5 * (3 - (x p + y p)) ^ 2 := by
        intro p
        rcases coincident_dichotomy hc23 p with heq | ⟨hsum, hprod, _, _, _⟩
        · have hst : s₂ p = t₃ p := by unfold s₂ t₃ adj; rw [heq]
          rw [hst, sub_self, zero_pow (by decide), mul_zero]; positivity
        · have hsq5 : (s₂ p - t₃ p) ^ 2 = 5 := by
            have hs : s₂ p + t₃ p = 1 := hsum
            have hp : s₂ p * t₃ p = -1 := hprod
            linarith only [show (s₂ p - t₃ p) ^ 2 = (s₂ p + t₃ p) ^ 2 - 4 * (s₂ p * t₃ p) by ring,
              show (s₂ p + t₃ p) ^ 2 = 1 by rw [hs]; ring, hp]
          have hvw_ne : v p - w p ≠ 0 := by
            have hfac : v p - w p = (s₂ p - t₃ p) * (s₂ p + t₃ p) := by
              change s₂ p ^ 2 - t₃ p ^ 2 = (s₂ p - t₃ p) * (s₂ p + t₃ p); ring
            rw [hfac, show s₂ p + t₃ p = 1 from hsum, mul_one]
            intro h0; rw [h0] at hsq5; norm_num at hsq5
          have hsum_xy0 : x p + y p = 0 := by
            have h1 : x p * v p = y p * w p := (heq1 p).1
            have h2 : x p * w p = y p * v p := (heq2 p).1
            have hmul : (x p + y p) * (v p - w p) = 0 := by
              linarith only [h1, h2,
                show (x p + y p) * (v p - w p) = (x p * v p - y p * w p) - (x p * w p - y p * v p) by ring]
            exact (mul_eq_zero.mp hmul).resolve_right hvw_ne
          rw [hsq5, hsum_xy0]; norm_num
      have hE_lhs : 18 ≤ M.E (fun p => 9 * (s₂ p - t₃ p) ^ 2) := by
        have h : (fun p => 9 * (s₂ p - t₃ p) ^ 2) =
            fun p => 9 * v p + 9 * w p - 18 * (s₂ p * t₃ p) := by
          ext p; change 9 * (s₂ p - t₃ p) ^ 2 = 9 * s₂ p ^ 2 + 9 * t₃ p ^ 2 - 18 * (s₂ p * t₃ p); ring
        rw [h, M.E_sub, M.E_add, M.E_smul, M.E_smul, M.E_smul]
        linarith only [hEv, hEw, M.E_adjAdj_le i23]
      have hE_rhs : M.E (fun p => 5 * (3 - (x p + y p)) ^ 2) ≤ 15 := by
        have h : (fun p => 5 * (3 - (x p + y p)) ^ 2) =
            fun p => 45 * 1 - 30 * x p - 30 * y p + 5 * x p ^ 2 +
              10 * (x p * y p) + 5 * y p ^ 2 := by ext p; ring
        rw [h, M.E_add, M.E_add, M.E_add, M.E_sub, M.E_sub, M.E_smul, M.E_smul,
          M.E_smul, M.E_smul, M.E_smul, M.E_smul]
        linarith only [hE1, hEx, hEy, hEx2, hExy_le, hEy2]
      have hdiff_nn := M.E_nonneg (fun p => sub_nonneg.mpr (hpt p))
      rw [M.E_sub] at hdiff_nn
      linarith only [hE_lhs, hE_rhs, hdiff_nn]

end TruthMines.Results.MixedTensor
