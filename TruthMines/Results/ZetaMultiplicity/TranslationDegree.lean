module

public import TruthMines.Results.ZetaMultiplicity.Indicator
public import TruthMines.Results.ZetaMultiplicity.SquareSum
public import TruthMines.Results.ZetaMultiplicity.RankTwo

/-!
# Multiplicity one on restriction to the translations

For an irreducible representation of SL₂(q) the codimension of the
translation invariants is at most q−1. By the Frobenius relation the
codimension is a multiple of q−1, so only 0 and q−1 can occur.
-/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Artin
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity

variable {G : Type} [Group G] [Fintype G] [TopologicalSpace G] [DiscreteTopology G]

theorem coset_average (H : Subgroup G) [Fintype H] (i : Irr ℂ G) :
    ∑ x : H, (i.rep.character x.val).re = (Nat.card H:ℝ) * (cosetRep H).mult i := by
  let : Invertible (Nat.card H : ℂ) := invertibleOfNonzero
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have he := (i.rep.restrict H).ρ.card_inv_mul_sum_char_eq_finrank
  have hh := congrArg (fun z : ℂ => (Nat.card H : ℂ) * z) he
  rw [mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')] at hh
  rw [mult, pair_comm, cosetRep, pair_perm]
  simpa only [Complex.re_sum, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
    zero_mul, sub_zero] using! congrArg Complex.re hh

theorem regular_mult (i : Irr ℂ G) : (cosetRep (⊥ : Subgroup G)).mult i = i.rep.dim := by
  rw [mult, pair_comm, cosetRep, pair_perm_of_le_ker _ _ bot_le]

namespace Split

variable {F : Type} [Field F] [Fintype F] [CharP F 2]
    [TopologicalSpace SL(2,F)] [DiscreteTopology SL(2,F)]

theorem translation_degree (i : Irr ℂ SL(2,F)) :
    i.rep.dim ≤ Fintype.card Fˣ + (cosetRep (Odd.translations F)).mult i := by
  have hi := Indicator.le_one i.rep i.irred
  have hs := square_sum (fun g => (i.rep.character g).re) (by
    intro x y he
    obtain ⟨g,hg⟩ := isConj_iff.mp he
    rw [← hg,i.rep.character_conj])
  have hg : 0 ≤ ∑ g, (i.rep.character g).re := by
    let : Invertible (Nat.card SL(2,F) : ℂ) := invertibleOfNonzero
      (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    have he := i.rep.ρ.card_inv_mul_sum_char_eq_finrank
    have hh := congrArg (fun z : ℂ => (Nat.card SL(2,F) : ℂ) * z) he
    rw [mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')] at hh
    change 0 ≤ ∑ g, (i.rep.ρ.character g).re
    rw [← Complex.re_sum, hh]
    simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
    positivity
  rw [Complex.re_sum,card_SL₂,← Fintype.card_units] at hi
  rw [character_one, Complex.natCast_re, coset_average, Odd.card_translations] at hs
  push_cast at hi
  have hp : (0:ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  suffices (i.rep.dim:ℝ) ≤ Fintype.card Fˣ + ((cosetRep (Odd.translations F)).mult i:ℝ) by
    exact_mod_cast this
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (Fintype.card F + 1:ℝ) * Fintype.card F by positivity)
  linarith only [hi,hs,hg]

end Split
end TruthMines.ZetaMultiplicity
