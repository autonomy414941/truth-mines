module

public import TruthMines.Results.AdaptiveOverlap.Words
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# A Clifford realization of a branch with an anticommuting stabilizer
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.AdaptiveOverlap

open Finset
open scoped InnerProductSpace Classical ComplexConjugate

variable {Ω : Type} [Fintype Ω] {F : Frame Ω}
variable {P G R U Q : Op Ω} {x y : Vec Ω} {ε M b l : ℝ}

def halfRoot : ℝ := (Real.sqrt 2)⁻¹

theorem halfRoot_pos : 0 < halfRoot := by unfold halfRoot; positivity

theorem halfRoot_sq : halfRoot^2 = (2 : ℝ)⁻¹ := by
  unfold halfRoot
  rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

theorem halfRoot_norm : ‖(halfRoot : ℂ)‖ = halfRoot := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos halfRoot_pos]

def turn (P G : Op Ω) : Op Ω := (halfRoot : ℂ) • (1 + P * G)

theorem skew_sq (hP : P ∈ F.words) (hG : G ∈ F.words) (h : P * G = -(G * P)) :
    P * G * (P * G) = -1 := by
  calc
    P * G * (P * G) = -(G * P) * (P * G) := congrArg (· * (P * G)) h
    _ = -1 := by rw [neg_mul, mul_assoc, ← mul_assoc P, F.sq P hP, one_mul, F.sq G hG]

theorem skew_signs (hP : P ∈ F.words) (hG : G ∈ F.words) (hR : R ∈ F.words) :
    P * G * R = R * (P * G) ∨ P * G * R = -(R * (P * G)) := by
  rcases F.signs G hG R hR with a|a <;> rcases F.signs P hP R hR with b|b
  · left; rw [mul_assoc, a, ← mul_assoc, b, mul_assoc]
  · right; rw [mul_assoc, a, ← mul_assoc, b, neg_mul, mul_assoc]
  · right; rw [mul_assoc, a, mul_neg, ← mul_assoc, b, mul_assoc]
  · left; rw [mul_assoc, a, mul_neg, ← mul_assoc, b, neg_mul, neg_neg, mul_assoc]

theorem turn_norm (hP : P ∈ F.words) (hG : G ∈ F.words) (h : P * G = -(G * P))
    (x : Vec Ω) : ‖turn P G x‖ = ‖x‖ := by
  have hzero : RCLike.re ⟪x, P (G x)⟫_ℂ = 0 := by
    have a : ⟪x, P (G x)⟫_ℂ = -⟪P (G x), x⟫_ℂ := by
      calc
        _ = ⟪(G * P) x, x⟫_ℂ := ((F.symm P hP x (G x)).symm).trans
          ((F.symm G hG (P x) x).symm)
        _ = _ := by rw [← Module.End.mul_apply P G, h, LinearMap.neg_apply, inner_neg_left, neg_neg]
    have a' := congrArg RCLike.re a
    rw [map_neg, ← inner_conj_symm (P (G x)) x, RCLike.conj_re] at a'
    linarith
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [turn, LinearMap.smul_apply, LinearMap.add_apply, Module.End.one_apply,
    Module.End.mul_apply, norm_smul, halfRoot_norm, mul_pow, halfRoot_sq,
    norm_add_sq (𝕜 := ℂ), hzero, word_norm hP, word_norm hG]
  ring

theorem turn_clifford (hP : P ∈ F.words) (hG : G ∈ F.words) (h : P * G = -(G * P)) :
    Clifford F (turn P G) := by
  refine ⟨turn_norm hP hG h, ?_⟩
  intro R hR
  rcases skew_signs hP hG hR with he|he
  · refine ⟨R,hR,?_⟩
    unfold turn
    rw [smul_mul_assoc, mul_smul_comm, add_mul, one_mul, he, mul_add, mul_one]
  · have hr : P * G * R = R * G * P := by rw [he, h, mul_neg, neg_neg, mul_assoc]
    have ha : P * G * R * (P * G) = R := by
      rw [he, neg_mul, mul_assoc, skew_sq hP hG h, mul_neg, mul_one, neg_neg]
    refine ⟨P * G * R, F.triple P hP G hG R hR hr, ?_⟩
    unfold turn
    rw [smul_mul_assoc, mul_smul_comm, add_mul, one_mul, mul_add, mul_one, ha, add_comm]

theorem project_as_turn (P : Op Ω) (hx : G x = x) :
    project P x = (halfRoot : ℂ) • turn P G x := by
  have ha : (halfRoot : ℂ) * (halfRoot : ℂ) = (2 : ℂ)⁻¹ := by
    rw [← pow_two, ← Complex.ofReal_pow, halfRoot_sq, Complex.ofReal_inv, Complex.ofReal_ofNat]
  simp only [project, turn, LinearMap.smul_apply, smul_smul, ha, LinearMap.add_apply,
    Module.End.one_apply, Module.End.mul_apply, hx]

end TruthMines.Results.AdaptiveOverlap
