module

public import TruthMines.Results.StabilizerEnergy.Dephase
public import TruthMines.Core.InformationTheory.Quantum.Stabilizer.BinaryWeyl
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
@[expose] public section

set_option autoImplicit false

open Finset TruthMines.Core.InformationTheory
open scoped Classical InnerProductSpace

namespace TruthMines.Results.StabilizerEnergy

open TruthMines.Core.InformationTheory.Quantum.BinaryWeyl
noncomputable section

variable {n m : ℕ}

/-! ## Pure stabilizer rounding on the surviving terms -/

theorem spin_norm_sq (p : Word n) (v : Vec n) :
    ‖spin p v‖ ^ 2 = ‖v‖ ^ 2 := by
  simpa only [inner_self_eq_norm_sq] using congrArg RCLike.re (spin_inner p v v)

theorem energy_parallelogram (H : Op n) (v w : Vec n) :
    energy H (v + w) + energy H (v - w) = 2 * energy H v + 2 * energy H w := by
  simp only [energy, map_add, map_sub, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, Complex.add_re, Complex.sub_re]
  ring

/-- Choose a nonzero signed outcome without increasing the Rayleigh quotient. -/
theorem choose_outcome (p : Word n) (H : Op n)
    (h : ∀ x, H (spin p x) = spin p (H x)) {v : Vec n} {b : ℝ}
    (hv : v ≠ 0) (he : energy H v ≤ b * ‖v‖ ^ 2) :
    ∃ y : Vec n, (y = v + spin p v ∨ y = v - spin p v) ∧
      y ≠ 0 ∧ energy H y ≤ b * ‖y‖ ^ 2 := by
  have h₁ := energy_parallelogram H v (spin p v)
  have h₂ : energy H (spin p v) = energy H v := by rw [energy, h, spin_inner]; rfl
  have h₃ : ‖v + spin p v‖ ^ 2 + ‖v - spin p v‖ ^ 2 = 4 * ‖v‖ ^ 2 := by
    rw [norm_add_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ), spin_norm_sq]
    ring
  have hb := congrArg (b * ·) h₃
  by_contra! hn
  have weak (y : Vec n) (hy : y = v + spin p v ∨ y = v - spin p v) :
      b * ‖y‖ ^ 2 ≤ energy H y := by
    by_cases hz : y = 0
    · simp [hz, energy]
    exact (hn y hy hz).le
  by_cases hz : v + spin p v = 0
  · have hw : v - spin p v ≠ 0 := by
      intro hw
      rw [hz, hw] at h₃
      have hp := pow_pos (norm_pos_iff.mpr hv) 2
      simp only [norm_zero] at h₃
      linarith only [hp, h₃]
    linarith only [h₁, h₂, hb, he, weak _ (Or.inl rfl), hn _ (Or.inr rfl) hw]
  · linarith only [h₁, h₂, hb, he, weak _ (Or.inr rfl), hn _ (Or.inl rfl) hz]

theorem outcome_definite {p : Word n} {v w : Vec n}
    (hw : w = v + spin p v ∨ w = v - spin p v) : Definite p w := by
  rcases hw with rfl | rfl
  · exact Or.inl (by rw [map_add, spin_sq, add_comm])
  · exact Or.inr (by rw [map_sub, spin_sq, neg_sub])

theorem Definite.keep {p q : Word n} {v w : Vec n} (hv : Definite q v)
    (hc : Compatible p q) (hw : w = v + spin p v ∨ w = v - spin p v) :
    Definite q w := by
  rcases hv with hv | hv
  · left
    rcases hw with rfl | rfl <;> simp only [map_add, map_sub, spin_commute hc, hv]
  · right
    rcases hw with rfl | rfl <;> simp only [map_add, map_sub, spin_commute hc, hv, map_neg] <;> abel

theorem refine_all (T : Finset (Word n)) (H : Op n)
    (hc : ∀ p ∈ T, ∀ q ∈ T, Compatible p q)
    (hh : ∀ p ∈ T, ∀ x, H (spin p x) = spin p (H x))
    {v : Vec n} {b : ℝ} (hv : v ≠ 0) (he : energy H v ≤ b * ‖v‖ ^ 2) :
    ∃ w : Vec n, w ≠ 0 ∧ energy H w ≤ b * ‖w‖ ^ 2 ∧ ∀ p ∈ T, Definite p w := by
  induction T using Finset.induction_on with
  | empty => exact ⟨v, hv, he, by simp⟩
  | @insert p T _ ih =>
    obtain ⟨u, hu, heu, htu⟩ := ih
      (fun x hx y hy => hc x (mem_insert_of_mem hx) y (mem_insert_of_mem hy))
      (fun x hx => hh x (mem_insert_of_mem hx))
    obtain ⟨w, hw, hn, hew⟩ := choose_outcome p H (hh p (mem_insert_self ..)) hu heu
    refine ⟨w, hn, hew, ?_⟩
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · exact outcome_definite hw
    · exact Definite.keep (htu q hq) (hc p (mem_insert_self ..) q (mem_insert_of_mem hq)) hw

theorem diagonalize (T : Finset (Word n)) (H : Op n)
    (ht : ∀ p, p ∈ T ↔ ∀ q ∈ T, Compatible p q)
    (hh : ∀ p ∈ T, ∀ x, H (spin p x) = spin p (H x))
    (v : Vec n) (hv : ‖v‖ = 1) :
    ∃ u : Vec n, Stabilizer u ∧ energy H u ≤ energy H v ∧
      ∀ q ∉ T, ⟪u, pauli q u⟫_ℂ = 0 := by
  have hn : v ≠ 0 := norm_ne_zero_iff.mp (hv ▸ one_ne_zero)
  obtain ⟨w, hw, he, ht'⟩ := refine_all T H (fun p => (ht p).mp) hh hn
    (b := energy H v) (by simp [hv])
  have hu : ∀ p ∈ T, Definite p (normalized w) :=
    fun p hp => (ht' p hp).smul _
  refine ⟨normalized w, ⟨norm_normalized hw, T, ht, fun p hp => (hu p hp).eigen⟩, ?_, ?_⟩
  · apply le_of_mul_le_mul_left _ (pow_pos (norm_pos_iff.mpr hw) 2)
    rw [energy_normalized, mul_comm]
    exact he
  · intro q hq
    rw [ht] at hq
    push Not at hq
    obtain ⟨p, hp, hc⟩ := hq
    exact (hu p hp).zero (fun heq => hc heq.symm)

end
end TruthMines.Results.StabilizerEnergy
