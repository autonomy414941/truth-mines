module

public import TruthMines.Results.MixedTensor.CompactTrace
import TruthMines.Results.MixedTensor.ExactFour
import TruthMines.Results.MixedTensor.ExactTripleCubic
import TruthMines.Results.MixedTensor.ExactTripleQuartic
import Mathlib.Tactic

/-! # Closed moment inequalities and recovery of positive weighted atoms -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.MixedTensor.CompactTrace

open TruthMines.Core.NumberTheory.Analytic.EulerHalfDisk TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.GL2Trace Finset Set Filter Topology

abbrev Flags (n : ℕ) := Fin n → Fin n → Bool
abbrev Point (n : ℕ) := ℝ × (Fin n → ℝ) × ℝ

def moment (k : MixedKind) (c : Column k.arity) (p : Point k.arity) : ℝ :=
  values k p.1 p.2.1 p.2.2 c

/-- The asymmetric pole allowances. Off the diagonal the two fourth
powers are either equal at two powers, or admit a pole-free product. -/
def active {n : ℕ} (e : Flags n) : Column n → Prop
  | .adjAdj i j => i < j
  | .fourthFourth i j => i = j ∨ (i < j ∧ e i j = false)
  | _ => True

def ceiling {n : ℕ} : Column n → ℝ
  | .mass => 1
  | .fourthFourth i j => if i = j then 1 else 0
  | .target => -1
  | _ => 0

/-- Closed constraints on the homogeneous coordinates, including the
second-power trace of each coincident pair. -/
structure Admissible (k : MixedKind) (e : Flags k.arity) (p : Point k.arity) : Prop where
  hs : 0 ≤ p.1
  hy : ∀ i, 0 ≤ p.2.1 i
  ht : p.2.2 ^ 2 ≤ squareBound k p.1 p.2.1
  heq : ∀ i j, i < j → e i j = true →
    b p.1 (p.2.1 i) = b p.1 (p.2.1 j) ∧
    b (p.1^2) (d p.1 (p.2.1 i)) = b (p.1^2) (d p.1 (p.2.1 j))

theorem continuous_moment (k : MixedKind) (c : Column k.arity) :
    Continuous (moment k c) := by
  cases k with
  | twoQuarticCoincident => cases c <;> unfold moment <;> dsimp [values, a, b] <;> fun_prop
  | tripleCubic r | tripleQuartic r | fourMixed r =>
    cases r <;> cases c <;> unfold moment <;> dsimp [values, a, b] <;> fun_prop

theorem continuous_squareBound (k : MixedKind) :
    Continuous (fun p : Point k.arity => squareBound k p.1 p.2.1) := by
  cases k with
  | twoQuarticCoincident => dsimp [squareBound, a, b]; fun_prop
  | tripleCubic r | tripleQuartic r | fourMixed r =>
    cases r <;> dsimp [squareBound, a, b] <;> fun_prop

theorem isClosed_admissible (k : MixedKind) (e : Flags k.arity) :
    IsClosed {p : Point k.arity | Admissible k e p} := by
  have h : {p : Point k.arity | Admissible k e p} =
      {p | 0 ≤ p.1} ∩ {p | ∀ i, 0 ≤ p.2.1 i} ∩
      {p | p.2.2 ^ 2 ≤ squareBound k p.1 p.2.1} ∩
      {p | ∀ i j, i < j → e i j = true →
          b p.1 (p.2.1 i) = b p.1 (p.2.1 j) ∧
          b (p.1^2) (d p.1 (p.2.1 i)) = b (p.1^2) (d p.1 (p.2.1 j))} := by
    ext p
    change Admissible k e p ↔ (((_ ∧ _) ∧ _) ∧ _)
    constructor
    · intro hp; exact ⟨⟨⟨hp.hs, hp.hy⟩, hp.ht⟩, hp.heq⟩
    · rintro ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩; exact ⟨h₁,h₂,h₃,h₄⟩
  rw [h]
  refine (((isClosed_le continuous_const continuous_fst).inter ?_).inter
    (isClosed_le (by fun_prop) (continuous_squareBound k))).inter ?_
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter (fun i => isClosed_le continuous_const (by fun_prop))
  · simp only [Set.ofPred_forall]
    repeat' apply isClosed_iInter; intro
    exact (isClosed_eq (by unfold b; fun_prop) (by unfold b; fun_prop)).inter
      (isClosed_eq (by unfold b d; fun_prop) (by unfold b d; fun_prop))

/-- Rescaling by a positive homogeneous radius recovers the raw
coincidence conditions, including the one at the squared prime power. -/
theorem raw_coincidence {s : ℝ} (hs : 0 < s) {y z : ℝ}
    (h₁ : b s y = b s z) (h₂ : b (s^2) (d s y) = b (s^2) (d s z)) :
    b 1 (y / s^2) = b 1 (z / s^2) ∧
    b 1 (d 1 (y / s^2)) = b 1 (d 1 (z / s^2)) := by
  unfold b d at *
  constructor <;> field_simp [hs.ne'] <;> linarith

end TruthMines.Results.MixedTensor.CompactTrace
