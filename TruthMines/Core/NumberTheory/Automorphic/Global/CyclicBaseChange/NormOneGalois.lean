/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.CuspidalQuotient
public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.AdelicOrbit

/-! # Galois action on the canonical norm-one adelic group -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange

section
open Matrix NumberField Topology Set _root_.MeasureTheory
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Global
open TruthMines.Core.NumberTheory.Automorphic.Shintani
open TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange

variable {E F : Type*} [Field E] [NumberField E] [Field F] [Algebra F E]
private theorem detIdele_eval (n : ℕ) (v : Place E) (g : AdelicGL n E) :
    (Idele.unitsEquiv.symm (GeneralLinearGroup.det g)) v =
      GeneralLinearGroup.det (adelicGLEval n v g) := by
  rw [adelicGLEval,GeneralLinearGroup.map_det]
  rfl

/-- Galois merely permutes the actual module-character factors. -/
theorem determinantModulus_galois (σ : Gal(E/F)) (n : ℕ) (g : AdelicGL n E) :
    determinantModulus n E (adelicGalois n σ g) = determinantModulus n E g := by
  change (∏ᶠ v : Place E, v.moduleCharacter
    ((Idele.unitsEquiv.symm (GeneralLinearGroup.det (adelicGalois n σ g))) v)) =
    ∏ᶠ v : Place E, v.moduleCharacter ((Idele.unitsEquiv.symm (GeneralLinearGroup.det g)) v)
  simp_rw [detIdele_eval,adelicGalois_eval,GeneralLinearGroup.map_det]
  let e : Equiv.Perm (Place E) := MulAction.toPerm σ⁻¹
  have hev (v : Place E) : e v = v.comap σ.toRingHom := by
    change v.comap (σ⁻¹).symm.toRingHom = _
    exact congrArg (fun τ : Gal(E/F) => v.comap τ.toRingHom) (inv_inv σ)
  calc
    _ = ∏ᶠ v : Place E, (e v).moduleCharacter (GeneralLinearGroup.det (adelicGLEval n (e v) g)) := by
      apply finprod_congr
      intro v
      have hdeg : (e v).deg = v.deg := Place.deg_smul σ⁻¹ v
      have hdeg' : (v.comap σ.toRingHom).deg = v.deg := by rw [← hev]; exact hdeg
      rw [hev,Place.moduleCharacter_def,Place.moduleCharacter_def]
      change ‖Place.map (w:=v) σ.toRingHom rfl
        (↑(GeneralLinearGroup.det (adelicGLEval n (v.comap σ.toRingHom) g)) : (v.comap σ.toRingHom).Completion)‖ ^ v.deg = _
      rw [Place.norm_map,hdeg']
    _ = _ := finprod_comp_equiv e (f:=fun v => v.moduleCharacter (GeneralLinearGroup.det (adelicGLEval n v g)))

/-- Actual Galois action restricted to the true module-one subgroup. -/
def galNormOne (σ : Gal(E/F)) (n : ℕ) : MulAut (normOneGL n E) where
  toFun g := ⟨adelicGalois n σ g.val,by
    change determinantModulus n E (adelicGalois n σ g.val) = 1
    rw [determinantModulus_galois]
    exact g.property⟩
  invFun g := ⟨adelicGalois n σ⁻¹ g.val,by
    change determinantModulus n E (adelicGalois n σ⁻¹ g.val) = 1
    rw [determinantModulus_galois]
    exact g.property⟩
  left_inv g := by
    apply Subtype.ext
    change adelicGalois n σ⁻¹ (adelicGalois n σ g.val) = g.val
    rw [← MulAut.mul_apply,← map_mul,inv_mul_cancel,map_one,MulAut.one_apply]
  right_inv g := by
    apply Subtype.ext
    change adelicGalois n σ (adelicGalois n σ⁻¹ g.val) = g.val
    rw [← MulAut.mul_apply,← map_mul,mul_inv_cancel,map_one,MulAut.one_apply]
  map_mul' a b := Subtype.ext (map_mul _ _ _)

theorem continuous_galNormOne (σ : Gal(E/F)) (n : ℕ) :
    Continuous (galNormOne σ n) :=
  ((continuous_adelicGalois σ n).comp continuous_subtype_val).subtype_mk _

theorem galNormOne_rational (σ : Gal(E/F)) (n : ℕ) (g : GeneralLinearGroup (Fin n) E) :
    galNormOne σ n (rationalNormOneGL n E g) = rationalNormOneGL n E (glCoefficients n σ g) :=
  Subtype.ext (adelicGalois_rationalGL σ n g)
end

end TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange
