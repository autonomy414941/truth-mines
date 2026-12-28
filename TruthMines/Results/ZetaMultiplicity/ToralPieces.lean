module

public import TruthMines.Results.ZetaMultiplicity.Affine

/-!
# Disjoint unions of pieces conjugate into a split torus

A partition of the nonidentity elements into k punctured subgroups
conjugate into the torus gives a positive character identity involving
just k copies of the permutation character on translation cosets.
-/

@[expose] public noncomputable section

open Matrix Finset
open scoped MatrixGroups Classical

open TruthMines.Core.NumberTheory.Arith.CosetFixedPoints

namespace TruthMines.ZetaMultiplicity.Odd

variable {F : Type*} [Field F] [Fintype F]

def affine (C : Subgroup PSL(2,F)) : Subgroup PSL(2,F) := C ⊔ U F

theorem affine_relation {C : Subgroup PSL(2,F)} (hc : C ≤ T F) (x : PSL(2,F)) :
    Nat.card C * fixed x C + fixed x (U F) =
      1 * fixed x ⊥ + Nat.card C * fixed x (affine C) := by
  exact (affine_pair hc).relation x

/-- Class sums over H can be computed by gluing k subgroups of the
split torus at the identity. Subgroups in this list can repeat. -/
def ToralPieces (H : Subgroup PSL(2,F)) (k : ℕ) : Prop :=
  ∃ C : Fin k → Subgroup PSL(2,F), (∀ i, C i ≤ T F) ∧
    ∀ x, Nat.card H * fixed x H + k * fixed x ⊥ =
      fixed x ⊥ + ∑ i, Nat.card (C i) * fixed x (C i)

variable {H : Subgroup PSL(2,F)} {k : ℕ}

theorem ToralPieces.positive (h : ToralPieces H k) :
    ∃ (A : Fin k → Subgroup PSL(2,F)) (a : Fin k → ℕ),
      ∀ x, Nat.card H * fixed x H + k * fixed x (U F) =
        fixed x ⊥ + ∑ i, a i * fixed x (A i) := by
  obtain ⟨C, hc, hp⟩ := h
  refine ⟨fun i => affine (C i), fun i => Nat.card (C i), fun x => ?_⟩
  have he := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => affine_relation (hc i) x)
  rw [sum_add_distrib, sum_add_distrib, sum_const, sum_const, card_univ,
    Fintype.card_fin, smul_eq_mul, smul_eq_mul, one_mul] at he
  specialize hp x
  dsimp only
  omega

end TruthMines.ZetaMultiplicity.Odd
