import CasselsWeierstrassFunctionFieldMapScratch
import CasselsNormalEmbeddingComparisonScratch

set_option autoImplicit false
noncomputable section

namespace CasselsRationalConstantsDescentScratch

open WeierstrassCurve Affine
open CasselsWeierstrassFunctionFieldMapScratch CasselsNormalEmbeddingComparisonScratch

variable {K F T : Type} [Field K] [Field F] [Field T] [Algebra K F] [Algebra K T]
variable [IsGalois K F] [IsGalois K T]
variable (W : WeierstrassCurve.Affine K)

local notation "L" => Affine.FunctionField (W.baseChange F)
local notation "M" => Affine.FunctionField (W.baseChange T)

/-- A rational function defined over a finite stage which becomes
scalar after passage to a Galois overfield is already scalar over
that stage. The proof uses fixed fields on its actual coefficients. -/
theorem scalar_descends (ν : F →ₐ[K] T) (f : L) (c : T)
    (h : functionFieldMap W ν f = algebraMap T M c) :
    ∃ a : F, algebraMap F L a = f := by
  have hFix (s : Gal(T/K)) (hs : restrictAlong ν s = 1) : s c = c := by
    have he : s.toAlgHom.comp ν = ν := AlgHom.ext fun v => (restrictAlong_one_iff ν s).1 hs v
    have hh : (functionFieldMap W s.toAlgHom).comp (functionFieldMap W ν) = functionFieldMap W ν :=
      (functionFieldMap_comp W ν s.toAlgHom).symm.trans (congrArg (functionFieldMap W) he)
    apply (algebraMap T M).injective
    calc
      _ = (functionFieldMap W s.toAlgHom) (algebraMap T M c) :=
        (functionFieldMap_coefficient W s.toAlgHom c).symm
      _ = (functionFieldMap W s.toAlgHom) (functionFieldMap W ν f) := congrArg _ h.symm
      _ = functionFieldMap W ν f := DFunLike.congr_fun hh f
      _ = _ := h
  obtain ⟨a,ha⟩ := exists_preimage_of_restriction_fixed ν c hFix
  refine ⟨a,(functionFieldMap W ν).injective ?_⟩
  rw [functionFieldMap_coefficient,ha,h]

/-- The same comparison on actual function-field and field units. -/
theorem scalarUnit_descends (ν : F →ₐ[K] T) (f : Lˣ) (c : Tˣ)
    (h : Units.map (functionFieldMap W ν).toMonoidHom f =
      Units.map (algebraMap T M).toMonoidHom c) :
    ∃ a : Fˣ, Units.map (algebraMap F L).toMonoidHom a = f := by
  obtain ⟨a,ha⟩ := scalar_descends W ν f.val c.val (congrArg Units.val h)
  have ha' : a ≠ 0 := by
    intro hz
    rw [hz,map_zero] at ha
    exact f.ne_zero ha.symm
  exact ⟨Units.mk0 a ha',Units.ext ha⟩

#print axioms scalarUnit_descends

end CasselsRationalConstantsDescentScratch
