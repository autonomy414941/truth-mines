module

public import TruthMines.Results.AdaptiveOverlap.Measure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

/-!
# Transport of the Clifford orbit estimate through either outcome
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.AdaptiveOverlap

open Finset
open scoped InnerProductSpace Classical ComplexConjugate

variable {Ω : Type} [Fintype Ω] {F : Frame Ω}
variable {P G R U Q : Op Ω} {x y : Vec Ω} {ε M b l : ℝ}

/-- A homogeneous estimate using the actual full group of the branch. -/
def Guard (F : Frame Ω) (Q : Op Ω) (M l : ℝ) (x : Vec Ω) : Prop :=
  ∀ U : Op Ω, Clifford F U → M * ‖Q (U x)‖^2 ≤ l^2 * (fixed F x).card

theorem Guard.gate (h : Guard F Q M l x) (hU : Clifford F U) :
    Guard F Q M l (U x) := by
  intro R hR
  exact (h _ (hR.mul hU)).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hU.card x)) (sq_nonneg _))

theorem fixed_smul (a : ℂ) (x : Vec Ω) : fixed F x ⊆ fixed F (a • x) := by
  intro R hR
  obtain ⟨hr,hx⟩ := mem_fixed.mp hR
  exact mem_fixed.mpr ⟨hr, by rw [map_smul, hx]⟩

theorem Guard.rescale (h : Guard F Q M l x) :
    Guard F Q M (l * halfRoot) ((halfRoot : ℂ) • x) := by
  intro U hU
  rw [map_smul, map_smul, norm_smul, halfRoot_norm, mul_pow, mul_pow]
  calc
    _ = halfRoot^2 * (M * ‖Q (U x)‖^2) := by ring
    _ ≤ halfRoot^2 * (l^2 * (fixed F x).card) :=
      mul_le_mul_of_nonneg_left (h U hU) (sq_nonneg _)
    _ = l^2 * halfRoot^2 * (fixed F x).card := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (card_le_card (fixed_smul _ _))) (mul_nonneg (sq_nonneg _) (sq_nonneg _))

theorem Guard.comm (h : Guard F Q M l x) (hm : 0 ≤ M) (hP : P ∈ F.words)
    (hc : ∀ G ∈ fixed F x, P * G = G * P) (h₀ : P x ≠ x) :
    Guard F Q M (l * halfRoot) (project P x) := by
  intro U hU
  have hh := project_sq_sum P (Q * U) x
  simp only [Module.End.mul_apply] at hh
  have hp : ‖Q (U (project P x))‖^2 ≤ (‖Q (U x)‖^2 + ‖Q (U (P x))‖^2) / 2 :=
    (le_add_of_nonneg_right (sq_nonneg _)).trans hh.le
  apply le_trans (mul_le_mul_of_nonneg_left hp hm)
  have hu := h _ (hU.mul (clifford_word hP))
  rw [Module.End.mul_apply] at hu
  have hl := mul_le_mul_of_nonneg_left (project_card hP hc h₀) (sq_nonneg l)
  rw [mul_pow, halfRoot_sq]
  linarith only [hl, h U hU, hu]

theorem Guard.branch (h : Guard F Q M l x) (hm : 0 ≤ M) (hP : P ∈ F.words)
    (h₀ : P x ≠ x) : Guard F Q M (l * halfRoot) (project P x) := by
  by_cases hc : ∀ G ∈ fixed F x, P * G = G * P
  · exact h.comm hm hP hc h₀
  push Not at hc
  obtain ⟨G,hG,hne⟩ := hc
  obtain ⟨hg,hx⟩ := mem_fixed.mp hG
  have ht := turn_clifford hP hg ((F.signs P hP G hg).resolve_left hne)
  rw [project_as_turn P hx]
  exact (h.gate ht).rescale


end TruthMines.Results.AdaptiveOverlap
