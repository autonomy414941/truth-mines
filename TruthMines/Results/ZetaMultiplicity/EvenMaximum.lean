module

public import TruthMines.Results.ZetaMultiplicity.EvenDegrees
public import TruthMines.Results.ZetaMultiplicity.Density

/-!
# Zeros at every irreducible degree

The upper bound q+1 is attained. The irreducibles realizing it are
detected by comparing the split dihedral and Borel permutation modules.
-/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Artin
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity

variable {G : Type} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]

theorem exists_mult_gt {H K : Subgroup G} (h : Nat.card H < Nat.card K) :
    ∃ i : Irr ℂ G, (cosetRep K).mult i < (cosetRep H).mult i := by
  by_contra! hh
  have hd : H.index ≤ K.index := by
    simpa only [cosetRep,dim_perm] using dim_le_of_mult_le _ _ hh
  have he := (Nat.mul_le_mul_left (Nat.card H) hd).trans_lt
    (Nat.mul_lt_mul_of_pos_right h (Nat.pos_of_ne_zero K.index_ne_zero_of_finite))
  rw [H.card_mul_index,K.card_mul_index] at he
  exact lt_irrefl _ he

namespace Split

variable {F : Type} [Field F] [Fintype F] [CharP F 2]
    [TopologicalSpace SL(2,F)] [DiscreteTopology SL(2,F)]

theorem exists_maximum (hq : 2 < Fintype.card F) :
    ∃ i : Irr ℂ SL(2,F), i.rep.dim = Fintype.card F + 1 := by
  have hh : Nat.card (dihedral F) < Nat.card (borel F) := by
    rw [card_dihedral,card_borel,mul_comm]
    exact Nat.mul_lt_mul_of_pos_left hq Fintype.card_pos
  obtain ⟨i,hi⟩ := exists_mult_gt hh
  have := dihedral_mult i
  have := twice_dihedral i
  refine ⟨i,?_⟩
  rcases degree_model i with h|h
  · have := coset_antitone (show borel F ≤ ⊤ from le_top) i
    have := (dim_pos_iff i.rep).mpr i.irred.nontrivial
    omega
  · rw [card_field F]
    omega

/-- Hu–Kaneko–Martin–Schildkraut Conjecture 6.2 in even characteristic. -/
theorem irreducible_zeros {M : Type} [Field M] [NumberField M]
    (ρ : SL(2,F) →* Gal(M/ℚ)) (hρ : Function.Injective ρ) (hq : 2 < Fintype.card F)
    (i : Irr ℂ SL(2,F)) (T : ℝ) :
    ∃ z : ℂ, T < |z.im| ∧ 0 < z.re ∧ z.re < 1 ∧ zeta M z = 0 ∧
      (i.rep.dim : WithTop ℤ) ≤ meromorphicOrderAt (zeta M) z := by
  obtain ⟨z,ht,hl,hu,hz,he⟩ := high_zeros ρ hρ hq T
  exact ⟨z,ht,hl,hu,hz,le_trans (by exact_mod_cast degree_le i) he⟩

end Split
end TruthMines.ZetaMultiplicity
