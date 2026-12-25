module

public import TruthMines.Core.NumberTheory.Automorphic.Shintani.FiniteNormValue
public import TruthMines.Core.NumberTheory.Automorphic.Shintani.CommutingLang

/-!
# The norm conjugator descends to the extension field

Correct a geometric Lang witness by a commuting Lang solution for the
inverse of the base norm. The product is already fixed by the extension
Frobenius and hence comes from a matrix over the original finite field.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Matrix

namespace TruthMines.Core.NumberTheory.Automorphic.Shintani

variable {k K E : Type*} [Field k] [Fintype k] [Field K] [Finite K] [Field E]
variable [Algebra k K] [Algebra k E] [Algebra.IsAlgebraic k E] [IsAlgClosed E]

/-- The ordered norm product is conjugate to the indicated base
representative already in the original finite matrix group, not just
after passing to the algebraic closure. -/
theorem isConj_twistedNorm_lang_over_extension (e : K →ₐ[k] E) (n : ℕ)
    (X : GeneralLinearGroup (Fin n) K) (a : GeneralLinearGroup (Fin n) E)
    (ha : glFrobenius k E n a = a * finiteExtensionGLFixedEquiv e n X) :
    IsConj (twistedNorm (glFrobenius k K n) (Module.finrank k K) X)
      (GeneralLinearGroup.map (algebraMap k K) ((baseGLFixedEquiv k E n).symm
        (normRepresentative (glFrobenius k E n) (Module.finrank k K)
          (finiteExtensionGLFixedEquiv e n X) a ha))) := by
  let j := finiteExtensionGLFixedEquiv e n
  let f := glFrobenius k E n
  let d := Module.finrank k K
  have hd : 0 < d := Module.finrank_pos
  let x := j X
  let y := normRepresentative f d x a ha
  let Y := (baseGLFixedEquiv k E n).symm y
  let T := frobFixedField k E d
  let : Finite T := finite_frobFixedField k E d hd
  let : Fintype T := Fintype.ofFinite _
  have hy : f (y : GeneralLinearGroup (Fin n) E) = y := y.property
  have hyd : (f ^ d) (y : GeneralLinearGroup (Fin n) E) = y :=
    apply_pow_of_fixed f hy d
  let jT := matrixFixedGroupEquiv k E n d
  let yT := jT.symm ⟨y, hyd⟩
  have hyT : GeneralLinearGroup.map (algebraMap T E) yT = (y : GeneralLinearGroup (Fin n) E) :=
    (matrixFixedGroupEquiv_apply k E n d yT).symm.trans
      (congrArg Subtype.val (jT.apply_symm_apply ⟨y, hyd⟩))
  have hf : glFrobenius T E n = f ^ d := glFrobenius_fixedField_eq_pow n d hd
  obtain ⟨c, hc, hcComm⟩ := lang_glFrobenius_commuting (k := T) (E := E) yT⁻¹
  rw [hf, map_inv, hyT] at hc
  rw [map_inv, hyT] at hcComm
  have hcComm' : Commute c (y : GeneralLinearGroup (Fin n) E) := by
    simpa only [inv_inv] using hcComm.inv_right
  have hEnd : (f ^ d) a = (y : GeneralLinearGroup (Fin n) E) * a := by
    change (f ^ d) a = ((f ^ d) a * a⁻¹) * a
    group
  have hb : (f ^ d) (c * a) = c * a := by
    rw [map_mul, hc, hEnd]
    group
  let b := j.symm ⟨c * a, hb⟩
  have hbK : GeneralLinearGroup.map e.toRingHom b = c * a :=
    (finiteExtensionGLFixedEquiv_coe e n b).symm.trans
      (congrArg Subtype.val (j.apply_symm_apply ⟨c * a, hb⟩))
  let i : GeneralLinearGroup (Fin n) K →* GeneralLinearGroup (Fin n) E :=
    GeneralLinearGroup.map e.toRingHom
  have hY : i (GeneralLinearGroup.map (algebraMap k K) Y) = y := by
    have he : e.toRingHom.comp (algebraMap k K) = algebraMap k E := RingHom.ext e.commutes
    dsimp only [i]
    rw [← GeneralLinearGroup.map_comp_apply, ← GeneralLinearGroup.map_comp, he, ← baseGLFixedEquiv_coe (E := E)]
    exact congrArg Subtype.val ((baseGLFixedEquiv k E n).apply_symm_apply y)
  have hP : i (twistedNorm (glFrobenius k K n) d X) =
      twistedNorm f d (x : GeneralLinearGroup (Fin n) E) := by
    dsimp only [i]
    rw [map_twistedNorm_glFrobenius (k := k), ← finiteExtensionGLFixedEquiv_coe e n]
  have hbConj : (c * a) * twistedNorm f d (x : GeneralLinearGroup (Fin n) E) * (c * a)⁻¹ = y := by
    calc
      _ = c * (a * twistedNorm f d (x : GeneralLinearGroup (Fin n) E) * a⁻¹) * c⁻¹ := by group
      _ = c * (y : GeneralLinearGroup (Fin n) E) * c⁻¹ := by
        rw [← norm_of_lang_equation f ha]
        rfl
      _ = y := by rw [hcComm'.eq, mul_inv_cancel_right]
  refine isConj_iff.mpr ⟨b, ?_⟩
  have hi : Function.Injective i := Units.map_injective (Matrix.map_injective e.injective)
  apply hi
  change i (b * twistedNorm (glFrobenius k K n) d X * b⁻¹) =
    i (GeneralLinearGroup.map (algebraMap k K) Y)
  rw [map_mul, map_mul, map_inv, hP, hY, show i b = c * a from hbK]
  exact hbConj

end TruthMines.Core.NumberTheory.Automorphic.Shintani
