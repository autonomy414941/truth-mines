module

public import TruthMines.Results.AdaptiveOverlap.Statement
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith

/-!
# Signed stabilizers and transport by the normalizer
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.AdaptiveOverlap

open Finset
open scoped InnerProductSpace Classical ComplexConjugate

variable {Ω : Type} [Fintype Ω] {F : Frame Ω}
variable {P G R U Q : Op Ω} {x y : Vec Ω} {ε M b l : ℝ}

theorem mem_fixed : P ∈ fixed F x ↔ P ∈ F.words ∧ P x = x := mem_filter

theorem id_fixed (F : Frame Ω) (x : Vec Ω) : 1 ∈ fixed F x :=
  mem_fixed.mpr ⟨F.identity, rfl⟩

theorem fixed_pos (F : Frame Ω) (x : Vec Ω) : 0 < ((fixed F x).card : ℝ) :=
  Nat.cast_pos.mpr (card_pos.mpr ⟨1, id_fixed F x⟩)

theorem word_twice (hP : P ∈ F.words) (x : Vec Ω) : P (P x) = x := by
  rw [← Module.End.mul_apply, F.sq P hP]
  rfl

theorem word_norm (hP : P ∈ F.words) (x : Vec Ω) : ‖P x‖ = ‖x‖ := by
  have h : ‖P x‖^2 = ‖x‖^2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), F.symm P hP, word_twice hP, inner_self_eq_norm_sq]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

theorem zero_of_neg_eq (e : -x = x) : x = 0 := by
  apply PiLp.ext
  intro i
  apply neg_eq_self.mp
  exact congr($(e) i)

theorem fixed_comm (hx : x ≠ 0) (hP : P ∈ fixed F x) (hG : G ∈ fixed F x) :
    P * G = G * P := by
  obtain ⟨hm,hp⟩ := mem_fixed.mp hP
  obtain ⟨hn,hg⟩ := mem_fixed.mp hG
  rcases F.signs P hm G hn with h | h
  · exact h
  have ha := congr($(h) x)
  simp only [Module.End.mul_apply, LinearMap.neg_apply, hg, hp] at ha
  exact (hx (zero_of_neg_eq ha.symm)).elim

theorem fixed_no_neg (hx : x ≠ 0) (hP : P ∈ fixed F x) : -P ∉ fixed F x := by
  intro h
  have eq := (mem_fixed.mp h).2
  rw [LinearMap.neg_apply, (mem_fixed.mp hP).2] at eq
  exact hx (zero_of_neg_eq eq)

theorem fixed_mul (hx : x ≠ 0) (hP : P ∈ fixed F x) (hG : G ∈ fixed F x) :
    P * G ∈ fixed F x := by
  apply mem_fixed.mpr
  refine ⟨F.pair P (mem_fixed.mp hP).1 G (mem_fixed.mp hG).1 (fixed_comm hx hP hG), ?_⟩
  rw [Module.End.mul_apply, (mem_fixed.mp hG).2, (mem_fixed.mp hP).2]

theorem left_word_inj (hP : P ∈ F.words) : Function.Injective (fun A => P * A) := by
  intro A B hab
  change P * A = P * B at hab
  have h := congrArg (fun R => P * R) hab
  simpa only [← mul_assoc, F.sq P hP, one_mul] using h

theorem clifford_one (F : Frame Ω) : Clifford F 1 := by
  refine ⟨fun _ => rfl, fun A h => ⟨A, h, ?_⟩⟩
  rw [one_mul, mul_one]

theorem clifford_word (hP : P ∈ F.words) : Clifford F P := by
  refine ⟨word_norm hP, ?_⟩
  intro R hR
  rcases F.signs P hP R hR with h | h
  · exact ⟨R, hR, h⟩
  · exact ⟨-R, F.neg R hR, by rw [neg_mul, h]⟩

theorem Clifford.mul (hU : Clifford F U) (hP : Clifford F P) : Clifford F (U * P) := by
  refine ⟨fun v => (hU.1 (P v)).trans (hP.1 v), ?_⟩
  intro G hG
  obtain ⟨R,hR,h₁⟩ := hP.2 G hG
  obtain ⟨S,hS,h₂⟩ := hU.2 R hR
  exact ⟨S, hS, by rw [mul_assoc, h₁, ← mul_assoc, h₂, mul_assoc]⟩

theorem Clifford.inj (hU : Clifford F U) : Function.Injective U := by
  intro x y h
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  rw [← hU.1, map_sub, h, sub_self, norm_zero]

theorem Clifford.card (hU : Clifford F U) (x : Vec Ω) :
    (fixed F x).card ≤ (fixed F (U x)).card := by
  have h : ∀ P : Op Ω, ∃ R : Op Ω, P ∈ F.words → R ∈ F.words ∧ U * P = R * U := by
    intro P
    by_cases hp : P ∈ F.words
    · obtain ⟨R, hr, e⟩ := hU.2 P hp
      exact ⟨R, fun _ => ⟨hr,e⟩⟩
    · exact ⟨P, fun h => (hp h).elim⟩
  choose g hg using h
  apply card_le_card_of_injOn g
  · intro P hP
    obtain ⟨hm,hp⟩ := mem_fixed.mp hP
    obtain ⟨hr,e⟩ := hg P hm
    apply mem_fixed.mpr
    refine ⟨hr, ?_⟩
    rw [← Module.End.mul_apply, ← e, Module.End.mul_apply, hp]
  · intro P hP R hR hpr
    have h₁ := (hg P (mem_fixed.mp hP).1).2
    have h₂ := (hg R (mem_fixed.mp hR).1).2
    rw [hpr, ← h₂] at h₁
    apply LinearMap.ext
    intro v
    apply hU.inj
    exact congr($(h₁) v)

end TruthMines.Results.AdaptiveOverlap
