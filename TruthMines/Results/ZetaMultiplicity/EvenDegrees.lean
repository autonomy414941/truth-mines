module

public import TruthMines.Results.ZetaMultiplicity.TranslationDegree
public import TruthMines.Results.ZetaMultiplicity.BorelParity
public import TruthMines.Results.ZetaMultiplicity.Gelfand
public import TruthMines.Results.ZetaMultiplicity.TranslationKernel
public import TruthMines.Results.ZetaMultiplicity.Permutation
import all TruthMines.Results.ZetaMultiplicity.StronglyReal
import all TruthMines.Results.ZetaMultiplicity.SplitTorus
import TruthMines.Results.ZetaMultiplicity.Elementary
import Mathlib.Tactic.LinearCombination

/-!
# The irreducible degree bound for SL₂(q) in characteristic two

Every coset of the split dihedral subgroup contains an involution
or the identity. Balance the diagonal entries by a square root when
their product is nonzero, and switch columns otherwise. Thus the
split dihedral coset representation is multiplicity-free. Twice its
multiplicity is the sum of the translation and Borel multiplicities.
This bounds the translation invariants by two dimensions.
-/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Artin
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Split

variable {F : Type} [Field F] [Fintype F] [CharP F 2]
    [TopologicalSpace SL(2,F)] [DiscreteTopology SL(2,F)]

omit [TopologicalSpace SL(2,F)] [DiscreteTopology SL(2,F)] in
private theorem balance {x y : F} (h : x*y ≠ 0) :
    ∃ a : Fˣ, x * a = y * (↑a⁻¹ : F) := by
  have hs : Function.Surjective (fun z : F => z^2) := by
    apply Finite.surjective_of_injective
    intro u v he
    exact (eq_or_eq_neg_of_sq_eq_sq u v he).elim id (fun e => e.trans (CharTwo.neg_eq _))
  obtain ⟨z, hz⟩ := hs (y / x)
  change z ^ 2 = y / x at hz
  obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp h
  have hn : z ≠ 0 := by
    intro e
    exact div_ne_zero hy hx (by rw [← hz, e, zero_pow (by decide : 2 ≠ 0)])
  refine ⟨Units.mk0 z hn, ?_⟩
  apply mul_right_cancel₀ hn
  change x * z * z = y * (↑(Units.mk0 z hn)⁻¹ : F) * z
  rw [mul_assoc, ← sq, hz, mul_div_cancel₀ _ hx, mul_assoc]
  simp [hn]

theorem dihedral_mult (i : Irr ℂ SL(2,F)) : (cosetRep (dihedral F)).mult i ≤ 1 := by
  apply Reflected.mult _ i
  intro g
  by_cases hd : g 0 0 * g 1 1 = 0
  · have hn : g 1 0 * g 0 1 ≠ 0 := by
      intro he
      have hh := Odd.det_entries g
      rw [hd, mul_comm, he, sub_zero] at hh
      exact zero_ne_one hh
    obtain ⟨a, ha⟩ := balance hn
    refine ⟨anti a, .inr ⟨a,rfl⟩, (involution_iff _).mpr ?_⟩
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    simpa [anti, CharTwo.neg_eq] using ha.symm
  obtain ⟨a, ha⟩ := balance hd
  refine ⟨upper a 0, .inl ⟨a,rfl⟩, (involution_iff _).mpr ?_⟩
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  simpa [upper] using ha

theorem twice_dihedral (i : Irr ℂ SL(2,F)) :
    2 * (cosetRep (dihedral F)).mult i =
      (cosetRep (Odd.translations F)).mult i + (cosetRep (borel F)).mult i := by
  have hm := mult_identity ⊥ (borel F) (dihedral F) (torus F)
    1 (Fintype.card F) 2 (Fintype.card Fˣ) (fun g => by
      simpa only [one_mul] using fixed_relation g) i
  have ht : torus F ≤ borel F := by rintro _ ⟨a,rfl⟩; exact ⟨a,0,rfl⟩
  have hu : Odd.translations F ≤ borel F := by rintro _ ⟨a,rfl⟩; exact ⟨1,a,rfl⟩
  have he := sup_translations hu le_rfl
  rw [inf_eq_right.mpr ht] at he
  have hf := mult_identity (torus F) (Odd.translations F) ⊥ (torus F ⊔ Odd.translations F)
    (Nat.card (torus F)) 1 1 (Nat.card (torus F)) (fun g => by
      simpa only [one_mul] using frobenius.relation g) i
  rw [he,card_torus] at hf
  rw [card_field F,add_mul] at hm
  omega

theorem translation_mult (i : Irr ℂ SL(2,F)) :
    (cosetRep (Odd.translations F)).mult i ≤ 2 := by
  have := dihedral_mult i
  have := twice_dihedral i
  omega

theorem degree_le (i : Irr ℂ SL(2,F)) : i.rep.dim ≤ Fintype.card F + 1 := by
  rw [card_field]
  have := translation_mult i
  have := translation_degree i
  omega

theorem degree_model (i : Irr ℂ SL(2,F)) :
    (cosetRep (⊤ : Subgroup SL(2,F))).mult i = i.rep.dim ∨
    i.rep.dim = Fintype.card Fˣ + (cosetRep (Odd.translations F)).mult i := by
  by_cases he : (cosetRep (Odd.translations F)).mult i = (cosetRep (⊥ : Subgroup SL(2,F))).mult i
  · exact Or.inl ((top_mult i he).trans (regular_mult i))
  have hl := coset_antitone (show ⊥ ≤ Odd.translations F from bot_le) i
  have hd := Int.le_of_dvd (sub_pos.mpr (Int.ofNat_lt.mpr (lt_of_le_of_ne hl he)))
    (frobenius.divides_mult i)
  rw [card_torus, regular_mult] at hd
  have := translation_degree i
  right
  omega

end TruthMines.ZetaMultiplicity.Split
