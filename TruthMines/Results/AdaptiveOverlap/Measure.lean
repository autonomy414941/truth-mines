module

public import TruthMines.Results.AdaptiveOverlap.Turn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Disjoint stabilizer cosets and the two squared norms of a measurement
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.AdaptiveOverlap

open Finset
open scoped InnerProductSpace Classical ComplexConjugate

variable {Ω : Type} [Fintype Ω] {F : Frame Ω}
variable {P G R U Q : Op Ω} {x y : Vec Ω} {ε M b l : ℝ}

theorem project_same (h : P x = x) : project P x = x := by
  rw [project, h, ← two_smul ℂ, inv_smul_smul₀ two_ne_zero]

theorem project_other (h : P x = x) : project (-P) x = 0 := by
  rw [project, LinearMap.neg_apply, h, add_neg_cancel, smul_zero]

theorem project_fixed (hP : P ∈ F.words) (x : Vec Ω) :
    P (project P x) = project P x := by
  rw [project, map_smul, map_add, word_twice hP, add_comm]

theorem project_comm (hG : G ∈ fixed F x) (h : P * G = G * P) :
    G ∈ fixed F (project P x) := by
  obtain ⟨hg,hx⟩ := mem_fixed.mp hG
  apply mem_fixed.mpr
  refine ⟨hg, ?_⟩
  rw [project, map_smul, map_add, hx, ← Module.End.mul_apply G, ← h,
    Module.End.mul_apply, hx]

theorem project_card (hP : P ∈ F.words) (h : ∀ G ∈ fixed F x, P * G = G * P)
    (h₀ : P x ≠ x) :
    2 * ((fixed F x).card : ℝ) ≤ ((fixed F (project P x)).card : ℝ) := by
  let T := (fixed F x).image (fun G => P * G)
  have hd : Disjoint (fixed F x) T := by
    apply disjoint_left.mpr
    intro R hR ht
    obtain ⟨G,hG,rfl⟩ := mem_image.mp ht
    apply h₀
    have hr := (mem_fixed.mp hR).2
    rw [Module.End.mul_apply, (mem_fixed.mp hG).2] at hr
    exact hr
  have ht : fixed F x ∪ T ⊆ fixed F (project P x) := by
    apply union_subset (fun G hG => project_comm hG (h G hG))
    apply image_subset_iff.mpr
    intro G hG
    refine mem_fixed.mpr ⟨F.pair P hP G (mem_fixed.mp hG).1 (h G hG), ?_⟩
    rw [Module.End.mul_apply, (mem_fixed.mp (project_comm hG (h G hG))).2,
      project_fixed hP]
  have hz := card_le_card ht
  rw [card_union_of_disjoint hd, show T.card = (fixed F x).card from
    card_image_of_injective _ (left_word_inj hP)] at hz
  rw [two_mul, ← Nat.cast_add]
  exact Nat.cast_le.mpr hz

theorem project_sq_sum (P R : Op Ω) (x : Vec Ω) :
    ‖R (project P x)‖^2 + ‖R (project (-P) x)‖^2 =
      (‖R x‖^2 + ‖R (P x)‖^2) / 2 := by
  simp only [project, LinearMap.neg_apply, ← sub_eq_add_neg, map_smul, map_add, map_sub,
    norm_smul, norm_inv, Complex.norm_two, mul_pow]
  rw [← mul_add, parallelogram_law_with_norm ℂ]
  ring

theorem born (hP : P ∈ F.words) (x : Vec Ω) :
    ‖project P x‖^2 + ‖project (-P) x‖^2 = ‖x‖^2 := by
  have h := project_sq_sum P 1 x
  simp only [Module.End.one_apply, word_norm hP] at h
  exact h.trans (by ring)


end TruthMines.Results.AdaptiveOverlap
