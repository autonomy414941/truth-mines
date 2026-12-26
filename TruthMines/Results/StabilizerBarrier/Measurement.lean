module

public import TruthMines.Results.StabilizerBarrier.Frame
public import TruthMines.Results.StabilizerBarrier.Coordinate
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Choosing outcomes without increasing the mean
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.StabilizerBarrier

open Finset
open scoped InnerProductSpace Classical ComplexConjugate

variable {Ω : Type} [Fintype Ω] {l m : ℕ}

namespace Frame

variable (F : Frame Ω l)

theorem comm_apply {a b : Label l} (h : Commute (F.W a) (F.W b)) (x : Vec Ω) :
    F.W a (F.W b x) = F.W b (F.W a x) :=
  congrArg (fun A : Op Ω => A x) h.eq

theorem energy_parallelogram (H : Op Ω) (v w : Vec Ω) :
    energy H (v + w) + energy H (v - w) = 2 * energy H v + 2 * energy H w := by
  simp only [energy, map_add, map_sub, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, Complex.add_re, Complex.sub_re]
  ring

/-- Choose a nonzero signed outcome without increasing the Rayleigh quotient. -/
theorem choose_outcome (p : Label l) (H : Op Ω)
    (h : ∀ x, H (F.W p x) = F.W p (H x)) {v : Vec Ω} {b : ℝ}
    (hv : v ≠ 0) (he : energy H v ≤ b * ‖v‖ ^ 2) :
    ∃ y : Vec Ω, (y = v + F.W p v ∨ y = v - F.W p v) ∧
      y ≠ 0 ∧ energy H y ≤ b * ‖y‖ ^ 2 := by
  have h₁ := energy_parallelogram H v (F.W p v)
  have h₂ : energy H (F.W p v) = energy H v := by rw [energy, h, F.isometry]; rfl
  have h₃ : ‖v + F.W p v‖ ^ 2 + ‖v - F.W p v‖ ^ 2 = 4 * ‖v‖ ^ 2 := by
    rw [norm_add_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ), F.norm_word]
    ring
  have hb := congrArg (b * ·) h₃
  by_contra! hn
  have weak (y : Vec Ω) (hy : y = v + F.W p v ∨ y = v - F.W p v) :
      b * ‖y‖ ^ 2 ≤ energy H y := by
    by_cases hz : y = 0
    · simp [hz, energy]
    exact (hn y hy hz).le
  by_cases hz : v + F.W p v = 0
  · have hw : v - F.W p v ≠ 0 := by
      intro hw
      rw [hz, hw] at h₃
      have hp := pow_pos (norm_pos_iff.mpr hv) 2
      simp only [norm_zero] at h₃
      linarith only [hp, h₃]
    linarith only [h₁, h₂, hb, he, weak _ (Or.inl rfl), hn _ (Or.inr rfl) hw]
  · linarith only [h₁, h₂, hb, he, weak _ (Or.inr rfl), hn _ (Or.inl rfl) hz]

theorem outcome_definite {p : Label l} {v w : Vec Ω}
    (hw : w = v + F.W p v ∨ w = v - F.W p v) : F.definite p w := by
  rcases hw with rfl | rfl
  · exact Or.inl (by rw [map_add, F.twice, add_comm])
  · exact Or.inr (by rw [map_sub, F.twice, neg_sub])

theorem keep {p q : Label l} {v w : Vec Ω} (hv : F.definite q v)
    (hc : Commute (F.W q) (F.W p)) (hw : w = v + F.W p v ∨ w = v - F.W p v) :
    F.definite q w := by
  rcases hv with hv | hv
  · left
    rcases hw with rfl | rfl <;> simp only [map_add, map_sub, F.comm_apply hc, hv]
  · right
    rcases hw with rfl | rfl <;> simp only [map_add, map_sub, F.comm_apply hc, hv, map_neg] <;> abel

theorem refine_all (T : Finset (Label l)) (H : Op Ω)
    (hc : ∀ p ∈ T, ∀ q ∈ T, Commute (F.W q) (F.W p))
    (hh : ∀ p ∈ T, ∀ x, H (F.W p x) = F.W p (H x))
    {v : Vec Ω} {b : ℝ} (hv : v ≠ 0) (he : energy H v ≤ b * ‖v‖ ^ 2) :
    ∃ w : Vec Ω, w ≠ 0 ∧ energy H w ≤ b * ‖w‖ ^ 2 ∧ ∀ p ∈ T, F.definite p w := by
  induction T using Finset.induction_on with
  | empty => exact ⟨v, hv, he, by simp⟩
  | @insert p T _ ih =>
    obtain ⟨u, hu, heu, htu⟩ := ih
      (fun x hx y hy => hc x (mem_insert_of_mem hx) y (mem_insert_of_mem hy))
      (fun x hx => hh x (mem_insert_of_mem hx))
    obtain ⟨w, hw, hn, hew⟩ := F.choose_outcome p H (hh p (mem_insert_self ..)) hu heu
    refine ⟨w, hn, hew, ?_⟩
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · exact F.outcome_definite hw
    · exact F.keep (htu q hq) (hc p (mem_insert_self ..) q (mem_insert_of_mem hq)) hw


theorem measure (T : Finset (Label l)) (H : Op Ω)
    (hc : F.Compatible T) (hh : ∀ p ∈ T, ∀ x, H (F.W p x) = F.W p (H x))
    (v : Vec Ω) (hv : ‖v‖ = 1) :
    ∃ w : Vec Ω, ‖w‖ = 1 ∧ energy H w ≤ energy H v ∧ ∀ p ∈ T, F.definite p w := by
  have hn : v ≠ 0 := norm_ne_zero_iff.mp (hv ▸ one_ne_zero)
  obtain ⟨w,hw,he,ht⟩ := F.refine_all T H (fun p hp q hq => hc q hq p hp) hh hn
    (b := energy H v) (by simp [hv])
  have hw' := norm_ne_zero_iff.mpr hw
  let c : ℂ := (‖w‖ : ℂ)⁻¹
  have hmul : ‖c‖ * ‖w‖ = 1 := by simp [c,hw']
  refine ⟨c • w, by rw [norm_smul,hmul], ?_,?_⟩
  · rw [scale_energy]
    refine (mul_le_mul_of_nonneg_left he (sq_nonneg ‖c‖)).trans ?_
    rw [mul_left_comm, ← mul_pow, hmul, one_pow, mul_one]
  · intro p hp
    rcases ht p hp with h|h
    · exact Or.inl (by rw [map_smul,h])
    · exact Or.inr (by rw [map_smul,h,smul_neg])

end Frame

end TruthMines.Results.StabilizerBarrier
