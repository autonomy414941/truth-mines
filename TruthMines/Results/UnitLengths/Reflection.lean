module

public import TruthMines.Results.UnitLengths.Recognition
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Algebra.Module.LinearMap.Rat

/-!
# Transport of relations between archimedean logarithms

A vanishing logarithm of the modulus means that z times its
complex conjugate is one. Apply a Galois automorphism to this
multiplicative relation before taking logarithms again. This is
why the argument works also with nonreal embeddings.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.UnitLengths
open scoped ComplexConjugate

/-- The real logarithm of the modulus, in the ambient field. -/
def logMag (z : ℂ) : ℂ := (Real.log ‖z‖ : ℂ)

lemma logMag_mul {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    logMag (z*w) = logMag z + logMag w := by
  simp [logMag,Real.log_mul (norm_ne_zero_iff.mpr hz) (norm_ne_zero_iff.mpr hw)]

namespace Envelope

variable (E : IntermediateField ℚ ℂ) [Normal ℚ E]

def reflection : E ≃ₐ[ℚ] E := (starRingEnd ℂ).toRatAlgHom.restrictNormal' E

lemma reflection_apply (x : E) : (reflection E x : ℂ) = conj (x : ℂ) :=
  (starRingEnd ℂ).toRatAlgHom.restrictNormal_commutes E x

def infinity (i : Bool) : E ≃ₐ[ℚ] E := if i then reflection E else 1

variable {E}

def atLog (g : E ≃ₐ[ℚ] E) : Additive Eˣ →+ ℂ where
  toFun x := logMag (g (x.toMul : E) : ℂ)
  map_zero' := by simp [logMag]
  map_add' x y := by
    change logMag (g ((x.toMul : E) * y.toMul) : ℂ) = _
    rw [map_mul, IntermediateField.coe_mul,logMag_mul]
    · exact_mod_cast (map_ne_zero g).mpr x.toMul.ne_zero
    · exact_mod_cast (map_ne_zero g).mpr y.toMul.ne_zero

lemma kernel_reflect (x : Additive Eˣ) (hx : atLog 1 x = 0) :
    (x.toMul : E) * reflection E x.toMul = 1 := by
  have he : Real.log ‖((x.toMul : E) : ℂ)‖ = 0 := by
    exact_mod_cast (show (Real.log ‖((x.toMul : E) : ℂ)‖ : ℂ) = 0 from hx)
  have hn := Real.exp_log (norm_pos_iff.mpr
    (show ((x.toMul : E) : ℂ) ≠ 0 from by exact_mod_cast x.toMul.ne_zero))
  rw [he, Real.exp_zero] at hn
  apply E.val.injective
  change ((x.toMul : E) : ℂ) * (reflection E x.toMul : ℂ) = 1
  rw [reflection_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq,← hn]
  simp

/-- The sum over the two local symmetries descends through the logarithm.
Extend the resulting additive map from the image to the ambient field. -/
lemma reflect_linear (g : E ≃ₐ[ℚ] E) :
    ∃ r : ℂ →ₗ[ℚ] ℂ, ∀ z : E, z ≠ 0 →
      r (logMag (z : ℂ)) = ∑ i, logMag (g (infinity E i z) : ℂ) := by
  let L : Additive Eˣ →+ ℂ := atLog 1
  let R := atLog g + atLog (g * reflection E)
  have hc : L.rangeRestrict.ker ≤ R.ker := by
    intro x hx
    have hz : L x = 0 := congrArg Subtype.val (show L.rangeRestrict x = 0 from hx)
    change logMag (g x.toMul : ℂ) + logMag (g (reflection E x.toMul) : ℂ) = 0
    rw [← logMag_mul, ← IntermediateField.coe_mul, ← map_mul, kernel_reflect x hz]
    · simp [logMag]
    · exact_mod_cast (map_ne_zero g).mpr x.toMul.ne_zero
    · exact_mod_cast (map_ne_zero g).mpr ((map_ne_zero (reflection E)).mpr x.toMul.ne_zero)
  let t := L.rangeRestrict.liftOfSurjective L.rangeRestrict_surjective ⟨R,hc⟩
  obtain ⟨r,hr⟩ := (Module.Baer.of_divisible ℂ).extension_property_addMonoidHom
    L.range.subtype Subtype.val_injective t
  refine ⟨r.toRatLinearMap,fun z hz => ?_⟩
  let x := Additive.ofMul (Units.mk0 z hz)
  have h : r (L x) = R x := by
    change r.comp L.range.subtype (L.rangeRestrict x) = _
    simp [hr,t]
  rw [Fintype.sum_bool,add_comm]
  exact h

end Envelope
end TruthMines.Results.UnitLengths
