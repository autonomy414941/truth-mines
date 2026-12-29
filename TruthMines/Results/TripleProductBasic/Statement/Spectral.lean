/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical.SchurShape

/-!
# The local factors for the triple product in ranks (3,3,3)

Use Dᵢ for the inverse Satake roots, X and Yᵢ for the four
independent arguments. The auxiliary rank-one input is the inverse
central character. Its Rankin–Selberg roots are therefore the
three pairwise products of the entries of Dᵢ. See (6.2.3), §7 and
Corollary 10.6 of Getz–Gu–Hsu–Leslie, arXiv:2503.21648v3.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.TripleProductBasic

abbrev B := Fin 3
abbrev Cell := B → B
abbrev Roots := B → B → ℂ

structure Parameters where
  X : ℂ
  Y : B → ℂ
  D : Roots

/-- Multipliers in the Euler product. The basic section has all six
multipliers equal to one. -/
structure Weights where
  standard : B → ℂ
  rankin : B → ℂ
  small : ∀ i, ‖standard i‖ ≤ 1
  bounded : ∀ i, ‖rankin i‖ ≤ 1

def unitWeights : Weights := ⟨fun _ => 1,fun _ => 1,fun _ => by simp,fun _ => by simp⟩

namespace Parameters

variable (P : Parameters)

def Z (S : ℂ) (i : B) : ℂ :=
  P.X * P.Y i ^ 2 / (S * ∏ j, P.Y j)

def exterior (i a : B) : ℂ := ∏ b ∈ Finset.univ.erase a, P.D i b

/-- A cone of convergence for the reduced series, allowing arbitrary repeated
Satake roots. Here S is the positive square root of the residue
cardinality. -/
def cone (S : ℂ) : Prop :=
  P.X ≠ 0 ∧ (∀ i, P.Y i ≠ 0) ∧
    ∃ r R : ℝ, 0 ≤ r ∧ r < R ∧ (∀ i a, ‖P.D i a‖ ≤ r) ∧
      ‖P.X‖ * R ^ 3 < 1 ∧ (∀ i, ‖P.Y i‖ * R < 1) ∧
      ∀ i, ‖P.Z S i‖ * R ^ 2 < 1

def euler (S : ℂ) (A : Weights) : ℂ :=
  (∏ c : Cell, (1 - P.X * ∏ i, P.D i (c i))⁻¹) *
    (∏ i, ∏ a, (1 - P.Y i * A.standard i * P.D i a)⁻¹) *
    ∏ i, ∏ a, (1 - P.Z S i * A.rankin i * P.exterior i a)⁻¹

end Parameters

end TruthMines.Results.TripleProductBasic
