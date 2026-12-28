module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import TruthMines.Results.ZetaMultiplicity.Affine

/-!
# An affine subgroup of the projective general linear group

The projective classes of diag(a,1) act on the translations with
multiplier a. This supplies a complement of order q − 1 even in
odd characteristic.
-/

@[expose] public noncomputable section

open Matrix
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Odd

open Split

variable {F : Type} [Field F]

variable (F) in
abbrev embed : PSL(2,F) →* PGL(2,F) := ProjectiveSpecialLinearGroup.toPGL

theorem embed_injective : Function.Injective (embed F) :=
  ProjectiveSpecialLinearGroup.toPGL_injective

variable (F) in
def additive : Subgroup PGL(2,F) := (U F).map (embed F)

def dilateGL (a : Fˣ) : GL (Fin 2) F :=
  GeneralLinearGroup.mkOfDetNeZero !![(a : F),0;0,1] (by simp)

variable (F) in
def dilate : Fˣ →* PGL(2,F) where
  toFun a := ProjGenLinGroup.mk (dilateGL a)
  map_one' := by
    refine (congrArg ProjGenLinGroup.mk ?_).trans ProjGenLinGroup.mk_one
    apply GeneralLinearGroup.ext
    intro i j
    change !![((1 : Fˣ) : F), 0;0,1] i j = (1 : Matrix (Fin 2) (Fin 2) F) i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' := by
    intro a b
    rw [← map_mul]
    apply congrArg
    apply GeneralLinearGroup.ext
    intro i j
    change !![((a*b : Fˣ) : F),0;0,1] i j =
      (!![(a : F),0;0,1] * !![(b : F),0;0,1]) i j
    fin_cases i <;> fin_cases j <;> simp

theorem dilate_tr (a : Fˣ) (b : F) :
    dilate F a * embed F (tr b) = embed F (tr ((a : F)*b)) * dilate F a := by
  change ProjGenLinGroup.mk (dilateGL a) * ProjGenLinGroup.mk
    (SpecialLinearGroup.toGL (upper 1 b)) =
    ProjGenLinGroup.mk (SpecialLinearGroup.toGL (upper 1 ((a : F)*b))) * ProjGenLinGroup.mk (dilateGL a)
  rw [← map_mul, ← map_mul]
  apply congrArg
  apply GeneralLinearGroup.ext
  intro i j
  change (!![(a : F),0;0,1] * (upper 1 b).val) i j =
    ((upper 1 ((a : F)*b)).val * !![(a : F),0;0,1]) i j
  fin_cases i <;> fin_cases j <;> simp [upper]

theorem dilate_injective : Function.Injective (dilate F) := by
  intro a b he
  have ht := dilate_tr a 1
  rw [he, dilate_tr, mul_one, mul_one] at ht
  exact Units.ext (tr_injective (embed_injective (mul_right_cancel ht).symm))

theorem mem_additive {z : PGL(2,F)} :
    z ∈ additive F ↔ ∃ x : F, embed F (tr x) = z := by
  constructor
  · rintro ⟨_,⟨_,⟨x,rfl⟩,rfl⟩,rfl⟩
    exact ⟨x,rfl⟩
  · rintro ⟨x,rfl⟩
    exact ⟨tr x,(trEquiv F x).property,rfl⟩

theorem dilate_pair : FrobeniusPair (dilate F).range (additive F) := by
  have act {a : Fˣ} {z : PGL(2,F)} (hz : z ∈ additive F) :
      dilate F a * z * (dilate F a)⁻¹ ∈ additive F := by
    obtain ⟨x,rfl⟩ := mem_additive.mp hz
    rw [dilate_tr,mul_inv_cancel_right]
    exact mem_additive.mpr ⟨_,rfl⟩
  constructor
  · rintro _ ⟨a,rfl⟩
    apply Subgroup.mem_normalizer_iff.mpr
    intro z
    refine ⟨act,fun hz => ?_⟩
    simpa [mul_assoc] using act (a := a⁻¹) hz
  · rintro _ z ⟨a,rfl⟩ hn hz he
    obtain ⟨x,rfl⟩ := mem_additive.mp hz
    rw [dilate_tr] at he
    have hax := tr_injective (embed_injective (mul_right_cancel he))
    by_cases hx : x = 0
    · rw [hx,tr_zero,map_one]
    · have ha : a = 1 := Units.ext (mul_right_cancel₀ hx (hax.trans (one_mul _).symm))
      exact (hn (ha ▸ map_one _)).elim

variable [Fintype F]

theorem card_dilate : Nat.card (dilate F).range = Fintype.card F - 1 := by
  rw [← Nat.card_congr (MonoidHom.ofInjective dilate_injective).toEquiv,
    Nat.card_units,Nat.card_eq_fintype_card]

theorem card_additive : Nat.card (additive F) = Fintype.card F := by
  rw [additive,Subgroup.card_map_of_injective embed_injective,card_translations_image]

end TruthMines.ZetaMultiplicity.Odd
