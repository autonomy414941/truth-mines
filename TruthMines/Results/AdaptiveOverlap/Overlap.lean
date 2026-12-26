module

public import TruthMines.Results.AdaptiveOverlap.Words
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Compression on a signed stabilizer space
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.AdaptiveOverlap

open Finset
open scoped InnerProductSpace Classical ComplexConjugate

variable {Ω : Type} [Fintype Ω] {F : Frame Ω}
variable {P G R U Q : Op Ω} {x y : Vec Ω} {ε M b l : ℝ}

theorem qfixed (hq : Q * Q = Q) (x : Vec Ω) : Q (Q x) = Q x := by
  rw [← Module.End.mul_apply, hq]

theorem re_inner_le (x y : Vec Ω) :
    RCLike.re ⟪x, y⟫_ℂ ≤ ‖x‖ * ‖y‖ :=
  (RCLike.re_le_norm _).trans (norm_inner_le_norm x y)

theorem word_bound (hs : Q.IsSymmetric) (hy : Q y = y) (hP : P ∈ F.words) :
    RCLike.re ⟪y, P y⟫_ℂ ≤
      (ε + (1 - ε) * (if ∃ z : Vec Ω, Q z = z ∧ ε * ‖z‖ < ‖Q (P z)‖ then 1 else 0)) * ‖y‖^2 := by
  split
  · have h := re_inner_le y (P y)
    rw [word_norm hP] at h
    linarith only [h]
  · rename_i h
    have he : ‖Q (P y)‖ ≤ ε * ‖y‖ := le_of_not_gt fun e => h ⟨y, hy, e⟩
    calc
      _ = RCLike.re ⟪y, Q (P y)⟫_ℂ := by rw [← hs, hy]
      _ ≤ ‖y‖ * ‖Q (P y)‖ := re_inner_le _ _
      _ ≤ ‖y‖ * (ε * ‖y‖) := mul_le_mul_of_nonneg_left he (norm_nonneg _)
      _ = _ := by ring

theorem sum_word_bound (hs : Q.IsSymmetric) (hy : Q y = y)
    (hε' : ε ≤ 1) (hf : FewLarge F Q ε M) (hx : x ≠ 0) :
    RCLike.re ⟪y, ∑ P ∈ fixed F x, P y⟫_ℂ ≤
      ((fixed F x).card * ε + (1 - ε) * M) * ‖y‖^2 := by
  have h := hf (fixed F x) (filter_subset ..)
    (fun _ hp => fixed_no_neg hx hp) (fun _ hp _ hg => fixed_comm hx hp hg)
  rw [inner_sum, map_sum]
  apply le_trans (sum_le_sum fun P hp => word_bound hs hy (mem_fixed.mp hp).1 (ε := ε))
  rw [← sum_mul, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, sum_boole]
  have h' := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hε')
  exact mul_le_mul_of_nonneg_right (add_le_add le_rfl h') (sq_nonneg _)

def orbitSum (F : Frame Ω) (x y : Vec Ω) : Vec Ω := ∑ P ∈ fixed F x, P y

theorem orbitSum_fixed (hx : x ≠ 0) (hP : P ∈ fixed F x) (y : Vec Ω) :
    P (orbitSum F x y) = orbitSum F x y := by
  unfold orbitSum
  rw [map_sum]
  refine sum_nbij (fun G => P * G) (fun _ h => fixed_mul hx hP h)
    (left_word_inj (mem_fixed.mp hP).1).injOn ?_ (fun _ _ => rfl)
  intro G hG
  exact ⟨P * G, fixed_mul hx hP hG, by dsimp; rw [← mul_assoc, F.sq P (mem_fixed.mp hP).1, one_mul]⟩

theorem orbitSum_inner (z y : Vec Ω) (hz : ∀ P ∈ fixed F x, P z = z) :
    RCLike.re ⟪z, orbitSum F x y⟫_ℂ = (fixed F x).card * RCLike.re ⟪z, y⟫_ℂ := by
  unfold orbitSum
  rw [inner_sum, map_sum, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun P hP => ?_
  rw [← F.symm P (mem_fixed.mp hP).1, hz P hP]

theorem orbitSum_norm (hx : x ≠ 0) (y : Vec Ω) :
    ‖orbitSum F x y‖^2 = (fixed F x).card * RCLike.re ⟪y, orbitSum F x y⟫_ℂ := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), orbitSum_inner _ y (fun _ hp => orbitSum_fixed hx hp y),
    ← inner_conj_symm (orbitSum F x y) y, RCLike.conj_re]

theorem fixed_bound (hs : Q.IsSymmetric) (hq : Q * Q = Q)
    (hε : 0 ≤ ε) (hε' : ε ≤ 1) (hf : FewLarge F Q ε M) (x : Vec Ω) :
    ((fixed F x).card : ℝ) * ‖Q x‖^2 ≤
      ((fixed F x).card * ε + (1 - ε) * M) * ‖x‖^2 := by
  by_cases hx : x = 0
  · simp [hx]
  have hsx := sum_word_bound hs (qfixed hq x) hε' hf hx
  have hS := fixed_pos F x
  let s : ℝ := (fixed F x).card
  let z := orbitSum F x (Q x)
  have hz : ‖z‖^2 ≤ s * ((s * ε + (1 - ε) * M) * ‖Q x‖^2) := by
    rw [orbitSum_norm hx]
    exact mul_le_mul_of_nonneg_left hsx hS.le
  have hxx : RCLike.re ⟪x, Q x⟫_ℂ = ‖Q x‖^2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), hs, qfixed hq]
  have he : s * ‖Q x‖^2 ≤ ‖x‖ * ‖z‖ := by
    have h := re_inner_le x (orbitSum F x (Q x))
    rw [orbitSum_inner _ _ (fun _ hp => (mem_fixed.mp hp).2), hxx] at h
    exact h
  have hxx' : s * ‖Q x‖^2 * (s * ‖Q x‖^2) ≤
      s * ‖Q x‖^2 * ((s * ε + (1 - ε) * M) * ‖x‖^2) := by
    rw [← pow_two]
    apply le_trans (pow_le_pow_left₀ (mul_nonneg hS.le (sq_nonneg _)) he 2)
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left hz (sq_nonneg _)).trans (by apply le_of_eq; ring)
  by_cases hn : ‖Q x‖ = 0
  · have hm : 0 ≤ M := by
      have h := hf ∅ (empty_subset _) (by simp) (by simp)
      simpa using h
    rw [hn, zero_pow (by decide : 2 ≠ 0), mul_zero]
    exact mul_nonneg (add_nonneg (mul_nonneg hS.le hε) (mul_nonneg (sub_nonneg.mpr hε') hm)) (sq_nonneg _)
  · exact le_of_mul_le_mul_left hxx' (mul_pos hS (sq_pos_of_ne_zero hn))

end TruthMines.Results.AdaptiveOverlap
