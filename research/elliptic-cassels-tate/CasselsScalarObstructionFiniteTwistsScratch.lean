import CasselsCasselsTateScalarObstructionScratch
import CasselsWeierstrassCompletionTwistScratch

set_option autoImplicit false
noncomputable section

namespace CasselsScalarObstructionFiniteTwistsScratch

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.CFT
open WeierstrassCurve Affine
open CasselsWeierstrassRestrictedTwistScratch CasselsWeierstrassCompletionTwistScratch
open CasselsCasselsTateScalarObstructionScratch CasselsNativeUnitPrimitiveScratch
open scoped Classical

variable {K C : IntermediateField ℚ ℂ} [NumberField K] [NumberField C]
variable (W : WeierstrassCurve.Affine K) [W.IsElliptic]

/-- For the actual twisted elliptic curve at a finite number-field
stage, local rational points give a single arithmetic lift that
removes the scalar boundary of the actual rational-unit cochains.
The only local point input is one completion above each base place. -/
theorem scalar_primitive_of_finite_locally_trivial_twist
    (h : K ≤ C) [(GKrel K C).Normal] :
    letI := incAlg h
    letI := galoisRel h
    ∀ (a : PointCocycle W (MonoidHom.id Gal(C/K)))
      (r : ∀ v : Place K, Place.Above (algebraMap K C) v),
      (∀ v : Place K, hasLocalTwistedPoint W a (r v).val) →
    letI := twistedUnits W a
    ∀ (f : Gal(C/K) → Gal(C/K) → ((W.baseChange C).FunctionField)ˣ)
      (u : Gal(C/K) → Gal(C/K) → Gal(C/K) → Cˣ),
      (∀ g h k, differential2 (MulDistribMulAction.toMulAut Gal(C/K) ((W.baseChange C).FunctionField)ˣ)
        f g h k = Units.map (algebraMap C (W.baseChange C).FunctionField).toMonoidHom (u g h k)) →
      ∃ χ : GalChar K,
        let W' := (χ.baseChange h).H
        letI := incAlg (h.trans (χ.baseChange h).le_H)
        letI := tower_inc h (χ.baseChange h).le_H
        letI := auxiliaryNormal h χ
        letI := galoisRel (h.trans (χ.baseChange h).le_H)
        ScalarInflationIsExact K C W' (fun g j k => Additive.ofMul (u g j k)) := by
  letI := incAlg h
  letI := galoisRel h
  intro a r hR
  letI := twistedUnits W a
  intro f u hf
  obtain ⟨J,hJ⟩ := exists_idele_primitive_of_twisted_points W a r hR f u hf
  exact scalar_primitive_after_cyclic_compositum h (fun g j k => Additive.ofMul (u g j k)) J hJ

#print axioms scalar_primitive_of_finite_locally_trivial_twist

end CasselsScalarObstructionFiniteTwistsScratch
