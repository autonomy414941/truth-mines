module

public import TruthMines.Results.ZetaMultiplicity.FourDivides
import all TruthMines.Results.ZetaMultiplicity.FourDivides
public import TruthMines.Results.ZetaMultiplicity.CosetCharacters

/-!
# Repeated irreducible constituents

The same congruence used for the zero count proves directly that
the complex permutation representation has a repeated constituent.
In particular one need not consult the character table of PSL₂.
-/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Artin
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity

namespace Odd

variable {F : Type} [Field F] [Fintype F] (hq : Fintype.card F % 8 = 7)

private lemma dimension_gap (h : Fintype.card F % 4 = 3) :
    (U F).index + (B F).index < 2 * (D F).index := by
  have ha := (U F).card_mul_index
  have hb := congrArg (2 * ·) (B F).card_mul_index
  have hd := (D F).card_mul_index
  rw [card_translations_image] at ha
  rw [← mul_assoc, card_B h, mul_assoc] at hb
  rw [card_D h] at hd
  have h₁ := ha.trans hd.symm
  have h₂ : Fintype.card F * (B F).index = 2 * (D F).index := by
    apply Nat.eq_of_mul_eq_mul_left (Fintype.card_pos (α := Fˣ))
    rw [hb, ← hd, mul_left_comm]
  apply Nat.lt_of_mul_lt_mul_left (a := Fintype.card F)
  rw [mul_add, h₁, h₂, ← add_mul, ← mul_assoc]
  apply Nat.mul_lt_mul_of_pos_right _ (Nat.pos_of_ne_zero ((D F).index_ne_zero_of_finite))
  rw [Split.card_field F]
  have := Fintype.card_pos (α := Fˣ)
  omega

include hq

/-- A repeated constituent in the unordered-pair permutation representation. -/
theorem repeated [TopologicalSpace PSL(2,F)] [DiscreteTopology PSL(2,F)] :
    ∃ i : Irr ℂ PSL(2,F), 2 ≤ (cosetRep (D F)).mult i := by
  have h : Fintype.card F % 4 = 3 := by omega
  obtain ⟨V, hV⟩ := dihedral_relation h
  by_contra! hne
  have hm : ((cosetRep (D F)).copies 2).mult ≤
      ((cosetRep (U F)).prod (cosetRep (B F))).mult := by
    intro i
    have h₁ := mult_identity ⊥ (B F) (U F) (T F) 2 (Fintype.card Fˣ) 2 (Fintype.card Fˣ)
      (borel_relation h) i
    have h₂ := mult_identity (D F) ⊥ (T F) V 6 1 3 4
      (fun x => by simpa only [one_mul] using hV x) i
    have he : 4 ∣ 2 * ((cosetRep (D F)).mult i : ℤ) - (cosetRep (U F)).mult i -
        (cosetRep (B F)).mult i := by
      apply residue (n := Fintype.card Fˣ) (m := (cosetRep (⊥ : Subgroup PSL(2,F))).mult i)
        (c := (cosetRep (T F)).mult i) (v := (cosetRep V).mult i)
        (by rw [Fintype.card_units]; omega)
      · exact_mod_cast h₁
      · rw [one_mul] at h₂
        exact_mod_cast h₂
    rw [mult_copies, mult_prod]
    specialize hne i
    clear h₁ h₂
    obtain ⟨k, hk⟩ := he
    have hu := Int.natCast_nonneg ((cosetRep (U F)).mult i)
    have hb := Int.natCast_nonneg ((cosetRep (B F)).mult i)
    have hk0 : k ≤ 0 := by omega
    have hx : 2 * ((cosetRep (D F)).mult i : ℤ) ≤ (cosetRep (U F)).mult i + (cosetRep (B F)).mult i := by omega
    exact_mod_cast hx
  apply (dimension_gap h).not_ge
  simpa only [dim_copies, dim_prod, cosetRep, dim_perm] using dim_le_of_mult_le _ _ hm

end Odd
end TruthMines.ZetaMultiplicity
