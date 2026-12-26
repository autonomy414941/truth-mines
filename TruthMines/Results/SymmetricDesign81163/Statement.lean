/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Card
public import Mathlib.GroupTheory.Perm.Basic

/-!
# Statements for Symmetric `2-(81, 16, 3)` Designs (Triplanes of Order `13`)

Defines `SymmetricDesign`, `Triplane81163`, and `DesignAutomorphism` and declares the two
headline claims:

* `Claim.symmetricDesign81163Order13Exclusion` (`13 ∤ |Aut(D)|`)
* `Claim.symmetricDesign81163AutomorphismOrderSpectrum` (`|Aut(D)| = 2^α · 3^β · 5^γ`, `γ ≤ 1`)
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.SymmetricDesign81163

/-- A finite symmetric `2-(v, k, lam)` block design on point type `V` and block type `B`. -/
structure SymmetricDesign (V B : Type*) [Fintype V] [Fintype B] [DecidableEq V] [DecidableEq B]
    (v k lam : Nat) where
  /-- Incidence map sending each block to its finite set of incident points. -/
  inc : B → Finset V
  /-- Number of points equals `v`. -/
  card_points : Fintype.card V = v
  /-- Number of blocks equals `v`. -/
  card_blocks : Fintype.card B = v
  /-- Every block contains `k` points. -/
  block_card : ∀ b : B, (inc b).card = k
  /-- Every two distinct blocks intersect in `lam` points. -/
  inter_card : ∀ b₁ b₂ : B, b₁ ≠ b₂ → (inc b₁ ∩ inc b₂).card = lam
  /-- Every two distinct points lie together in `lam` blocks. -/
  codegree_card :
    ∀ x y : V, x ≠ y → (Finset.univ.filter (fun b : B => x ∈ inc b ∧ y ∈ inc b)).card = lam

/-- Specialization to the open symmetric `2-(81, 16, 3)` triplane of order `13`. -/
abbrev Triplane81163 (V B : Type*) [Fintype V] [Fintype B]
    [DecidableEq V] [DecidableEq B] : Type _ :=
  SymmetricDesign V B 81 16 3

/-- An automorphism of a symmetric design `D` is a pair of point and block permutations preserving
point-block incidence. -/
@[ext]
structure DesignAutomorphism {V B : Type*} [Fintype V] [Fintype B]
    [DecidableEq V] [DecidableEq B] {v k lam : Nat}
    (D : SymmetricDesign V B v k lam) where
  /-- Permutation on points. -/
  pointPerm : Equiv.Perm V
  /-- Permutation on blocks. -/
  blockPerm : Equiv.Perm B
  /-- Incidence preservation. -/
  mem_iff : ∀ (x : V) (b : B), pointPerm x ∈ D.inc (blockPerm b) ↔ x ∈ D.inc b

namespace DesignAutomorphism

instance {V B : Type*} [Fintype V] [Fintype B] [DecidableEq V] [DecidableEq B]
    {v k lam : Nat} {D : SymmetricDesign V B v k lam} : Fintype (DesignAutomorphism D) :=
  Fintype.ofEquiv
    { p : Equiv.Perm V × Equiv.Perm B //
        ∀ (x : V) (b : B), p.1 x ∈ D.inc (p.2 b) ↔ x ∈ D.inc b }
    { toFun := fun s => ⟨s.1.1, s.1.2, s.2⟩
      invFun := fun α => ⟨(α.pointPerm, α.blockPerm), α.mem_iff⟩
      left_inv := fun s => by cases s; rfl
      right_inv := fun α => by cases α; rfl }

end DesignAutomorphism

end TruthMines.SymmetricDesign81163

namespace TruthMines.Results.SymmetricDesign81163

open TruthMines.SymmetricDesign81163

/-- No symmetric `2-(81, 16, 3)` design admits an automorphism of order `13`
(equivalently, `13 ∤ |Aut(D)|`). -/
def Claim.symmetricDesign81163Order13Exclusion : Prop :=
  ∀ (D : Triplane81163 (Fin 81) (Fin 81)),
    ¬ 13 ∣ Fintype.card (DesignAutomorphism D)

/-- For every symmetric `2-(81, 16, 3)` design `D`, the automorphism group order satisfies
`|Aut(D)| = 2^α · 3^β · 5^γ` with `γ ≤ 1`. -/
def Claim.symmetricDesign81163AutomorphismOrderSpectrum : Prop :=
  ∀ (D : Triplane81163 (Fin 81) (Fin 81)),
    ∃ α β γ : Nat, γ ≤ 1 ∧
      Fintype.card (DesignAutomorphism D) = 2 ^ α * 3 ^ β * 5 ^ γ

end TruthMines.Results.SymmetricDesign81163
