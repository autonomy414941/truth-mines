/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.StalkComponents
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.PointClosureCycle
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.LocalOrderTransport

/-! # Orders on the component rings of a local scheme

For a given integral closed component, the local quotient by its generic
prime is identified with its actual stalk at the given point. Thus the
ordinary orders arising in local divisor associativity are precisely the
orders in the geometric component, not orders in an auxiliary affine proxy.
-/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace Set Order Module
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
universe u
variable {X Y : Scheme.{u}}

/-- On an integral scheme the zero prime of every local ring represents
the scheme's generic point in the ambient scheme. -/
theorem fromSpecStalk_bot [IsIntegral Y] (y : Y) :
    Y.fromSpecStalk y (⟨⊥,Ideal.isPrime_bot⟩ : PrimeSpectrum (Y.presheaf.stalk y)) = genericPoint Y := by
  let p : PrimeSpectrum (Y.presheaf.stalk y) := ⟨⊥,Ideal.isPrime_bot⟩
  have hm : p.asIdeal ∈ minimalPrimes (Y.presheaf.stalk y) := by
    simp [IsDomain.minimalPrimes_eq_singleton_bot,p]
  simpa [genericPoints_eq_singleton,p] using (fromSpecStalk_generic_iff y p).mpr hm

/-- At a point in any integral source, the prime selecting its generic
image inside the local spectrum is the kernel of the actual stalk map. -/
def stalkKernelPrime (i : Y ⟶ X) [IsIntegral Y] (y : Y) : PrimeSpectrum (X.presheaf.stalk (i y)) :=
  ⟨RingHom.ker (i.stalkMap y).hom, RingHom.ker_isPrime _⟩

theorem stalkKernelPrime_point [IsIntegral Y] (i : Y ⟶ X) (y : Y) :
    X.fromSpecStalk (i y) (stalkKernelPrime i y) = i (genericPoint Y) := by
  let p : PrimeSpectrum (Y.presheaf.stalk y) := ⟨⊥,Ideal.isPrime_bot⟩
  have h : Spec.map (i.stalkMap y) p = stalkKernelPrime i y := by
    apply PrimeSpectrum.ext
    change Ideal.comap (i.stalkMap y).hom ⊥ = RingHom.ker (i.stalkMap y).hom
    rw [RingHom.ker_eq_comap_bot]
  rw [← h]
  change (Spec.map (i.stalkMap y) ≫ X.fromSpecStalk (i y)) p = _
  rw [Scheme.SpecMap_stalkMap_fromSpecStalk]
  exact congrArg i (fromSpecStalk_bot y)

/-- Image of the generic point determines the actual local prime of the
given component. Closed immersion is not required for this identification. -/
theorem stalkKernelPrime_eq_of_generic [IsIntegral Y] (i : Y ⟶ X) (y : Y)
    (p : PrimeSpectrum (X.presheaf.stalk (i y))) (hp : X.fromSpecStalk (i y) p = i (genericPoint Y)) :
    stalkKernelPrime i y = p :=
  (X.fromSpecStalk (i y)).isEmbedding.injective ((stalkKernelPrime_point i y).trans hp.symm)

/-- The local quotient ring of the ambient scheme is the component stalk;
it is not merely birationally equivalent to it. -/
def closedComponentStalkEquiv (W : IntegralSubscheme X) (w : W.carrier) :
    (X.presheaf.stalk (W.inclusion w) ⧸ (stalkKernelPrime W.inclusion w).asIdeal) ≃+*
      W.carrier.presheaf.stalk w :=
  RingHom.quotientKerEquivOfSurjective (W.inclusion.stalkMap_surjective w)

theorem component_stalk_order (W : IntegralSubscheme X) (w : W.carrier)
    (p : PrimeSpectrum (X.presheaf.stalk (W.inclusion w)))
    (hp : X.fromSpecStalk (W.inclusion w) p = W.inclusion (genericPoint W.carrier))
    (a : X.presheaf.stalk (W.inclusion w)) :
    Ring.ord (X.presheaf.stalk (W.inclusion w) ⧸ p.asIdeal) (Ideal.Quotient.mk p.asIdeal a) =
      Ring.ord (W.carrier.presheaf.stalk w) ((W.inclusion.stalkMap w) a) := by
  rw [← stalkKernelPrime_eq_of_generic W.inclusion w p hp]
  exact (order_ringEquiv (closedComponentStalkEquiv W w) _).symm

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
