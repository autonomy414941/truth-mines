module

public import TruthMines.Core.Geometry.EtaleMotives.DominantFunctionField

public import TruthMines.Core.Geometry.EtaleMotives.PrincipalDivisor
public import TruthMines.Core.Geometry.EtaleMotives.LocalOrderTransport

/-!
# Principal divisors on open subschemes

An open immersion of integral schemes identifies their function fields. This
identification preserves the multiplicity at every point, with no normality
assumption: the one-dimensional local rings on the two sides are isomorphic.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Order WithZero
open scoped Topology

namespace TruthMines.Core.Geometry.EtaleMotives

universe u

variable {V X : Scheme.{u}} (j : V ⟶ X) [IsOpenImmersion j] [IsIntegral V] [IsIntegral X]

/-- Restriction of rational functions to a nonempty open subscheme. -/
def openFunctionFieldIso : X.functionField ≅ V.functionField :=
  X.presheaf.stalkCongr (.of_eq (genericPoint_eq_of_isOpenImmersion j).symm) ≪≫
    asIso (j.stalkMap (genericPoint V))

/-- The restriction on function fields agrees with the map of local rings. -/
theorem openFunctionFieldIso_algebraMap (v : V) (a : X.presheaf.stalk (j v)) :
    (openFunctionFieldIso j).hom (algebraMap (X.presheaf.stalk (j v)) X.functionField a) =
      algebraMap (V.presheaf.stalk v) V.functionField (j.stalkMap v a) :=
  functionFieldMapOfGeneric_algebraMap j (genericPoint_eq_of_isOpenImmersion j) v a

variable [IsLocallyNoetherian V] [IsLocallyNoetherian X]

/-- The length-valued order of a rational function is local for the open topology. -/
theorem order_restrict_open (f : X.functionField) (v : V) :
    V.ord ((openFunctionFieldIso j).hom f) v = X.ord f (j v) := by
  have hc : coheight (j v) = coheight v := j.isOpenEmbedding.coheight_eq j
  by_cases hv : coheight v = 1
  · have hx := hc.trans hv
    have : Ring.KrullDimLE 1 (V.presheaf.stalk v) := krullDimLE_of_coheight_le hv.le
    have : Ring.KrullDimLE 1 (X.presheaf.stalk (j v)) := krullDimLE_of_coheight_le hx.le
    rw [Scheme.ord_eq_ordHom_of_coheight_eq_one hv, Scheme.ord_eq_ordHom_of_coheight_eq_one hx]
    exact congrArg (fun t : ℤᵐ⁰ => Multiplicative.toAdd (t.unzeroD 1))
      (order_fraction_map (asIso (j.stalkMap v)).commRingCatIsoToRingEquiv
        (openFunctionFieldIso j).hom.hom (openFunctionFieldIso_algebraMap j v) f)
  · rw [Scheme.ord_eq_zero_of_coheight_neq_one hv,
      Scheme.ord_eq_zero_of_coheight_neq_one (fun h => hv (hc.symm.trans h))]

/-- Equality of the actual cycle coefficients after restriction. -/
theorem principalCycle_restrict_open [NoetherianSpace X] [NoetherianSpace V]
    (f : X.functionField) (v : V) :
    principalCycle ((openFunctionFieldIso j).hom f) v = principalCycle f (j v) :=
  order_restrict_open j f v

end TruthMines.Core.Geometry.EtaleMotives
