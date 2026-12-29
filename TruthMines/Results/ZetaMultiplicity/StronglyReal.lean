module

public import TruthMines.Results.ZetaMultiplicity.Involutions
public import TruthMines.Results.ZetaMultiplicity.Affine
public import TruthMines.Results.ZetaMultiplicity.Unipotent
import all TruthMines.Results.ZetaMultiplicity.SplitTorus

/-!
# Involutions in SL₂ in characteristic two

The conjugator that reverses a matrix can be chosen to be an upper
or lower translation unless the matrix is diagonal. In the diagonal
case one uses the nontrivial Weyl element.
-/

@[expose] public noncomputable section

open Matrix
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Split

open TruthMines.ZetaMultiplicity.Odd

variable {F : Type} [Field F] [CharP F 2]

private theorem involution_iff (g : SL(2,F)) : g*g = 1 ↔ g 0 0 = g 1 1 := by
  rw [mul_eq_one_iff_eq_inv]
  constructor
  · intro h
    have := congrArg (fun m : SL(2,F) => m.val 0 0) h
    simpa [SpecialLinearGroup.coe_inv, adjugate_fin_two] using this
  · intro h
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [SpecialLinearGroup.coe_inv, adjugate_fin_two, CharTwo.neg_eq, h]

private theorem reverse (g : SL(2,F)) : ∃ j : SL(2,F), j*j = 1 ∧ j*g = g⁻¹*j := by
  suffices ∃ j : SL(2,F), j 0 0 = j 1 1 ∧ (j*g) 0 0 = (j*g) 1 1 by
    obtain ⟨j, hj, hjg⟩ := this
    have h := (involution_iff j).mpr hj
    refine ⟨j, h, ?_⟩
    rw [mul_eq_one_iff_eq_inv] at h
    have he := mul_eq_one_iff_eq_inv.mp ((involution_iff _).mpr hjg)
    rwa [_root_.mul_inv_rev, ← h] at he
  by_cases hc : g 1 0 = 0
  · by_cases hb : g 0 1 = 0
    · refine ⟨anti 1, rfl, ?_⟩
      simp only [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
      simp [anti, hc, hb]
    let j : SL(2,F) := ⟨!![1, 0; (g 0 0 - g 1 1) / g 0 1, 1], by simp⟩
    refine ⟨j, rfl, ?_⟩
    simp only [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    simp [j, div_mul_cancel₀ _ hb]
  refine ⟨upper 1 ((g 1 1 - g 0 0) / g 1 0), rfl, ?_⟩
  simp only [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  simp [upper, div_mul_cancel₀ _ hc]

variable [Fintype F]

private theorem single {g : SL(2,F)} (hn : g ≠ 1) (hg : g*g = 1) :
    IsConj (upper 1 1) g := by
  have ht : g.val.trace = 2 := by
    rw [trace_fin_two, (involution_iff g).mp hg, CharTwo.add_self_eq_zero, CharTwo.two_eq_zero]
  obtain ⟨Q, b, he⟩ := conjugate_translation ht
  have hb : b ≠ 0 := by
    rintro rfl
    simp [upper_one] at he
    exact hn he.symm
  have hs : Function.Surjective (fun x : F => x^2) := by
    apply Finite.surjective_of_injective
    intro x y he
    exact (eq_or_eq_neg_of_sq_eq_sq x y he).elim id (fun e => e.trans (CharTwo.neg_eq _))
  obtain ⟨a, ha⟩ := hs b
  change a^2 = b at ha
  have hna : a ≠ 0 := fun h => hb (by rw [← ha, h, zero_pow (by decide : 2 ≠ 0)])
  let t : Fˣ := Units.mk0 a hna
  refine IsConj.trans (b := upper 1 b) (isConj_iff.mpr ⟨upper t 0, ?_⟩)
    (isConj_iff.mpr ⟨Q, he⟩)
  rw [upper_inv, upper_mul, upper_mul, inv_inv, mul_one, mul_inv_cancel]
  simp [t, ← sq, ha]

theorem involutions : Involutions (translations F) where
  nontrivial := by rw [card_translations]; exact Fintype.one_lt_card
  square := by
    rintro _ ⟨b, rfl⟩
    exact (involution_iff _).mpr rfl
  single := fun h₁ h₂ h₃ h₄ => (single h₁ h₂).symm.trans (single h₃ h₄)
  reverse := fun g _ => reverse g

end TruthMines.ZetaMultiplicity.Split
