import CasselsTransportedSubgroupEvenScratch
import CasselsRelativeLocalCharacterScratch

open CategoryTheory Rep groupCohomology
open CasselsTransportedSubgroupEvenScratch CasselsRelativeLocalCharacterScratch

set_option autoImplicit false
noncomputable section

namespace CasselsNativeCyclicBaseChangeScratch

variable {B T V W : Type} [Field B] [Field T] [Field V] [Field W]
variable [Algebra B T] [Algebra V W]

def coefficientUnitMap (f : Gal(W/V) →* Gal(T/B)) (ι : T →+* W)
    (hι : ∀ s a, ι (f s a) = s (ι a)) :
    res f (Rep.ofAlgebraAutOnUnits B T) ⟶ Rep.ofAlgebraAutOnUnits V W :=
  Rep.ofHom
    { toLinearMap := (Units.map ι.toMonoidHom).toAdditive.toIntLinearMap
      isIntertwining' := fun s => by
        apply LinearMap.ext
        intro x
        apply congrArg Additive.ofMul
        apply Units.ext
        exact hι s x.toMul.val }

variable [FiniteDimensional B T] [IsGalois B T] [IsCyclic Gal(T/B)]
variable [FiniteDimensional V W] [IsGalois V W] [IsCyclic Gal(W/V)]

/-- The native H² map along an actual injective map of cyclic Galois
groups sends cyclic norm-quotient coordinates to the base field image
when the upstairs generator maps to the index power. -/
theorem native_cyclic_class_map_indexPower (f : Gal(W/V) →* Gal(T/B)) (hf : Function.Injective f)
    (ι : T →+* W) (β : B →+* V)
    (hι : ∀ s a, ι (f s a) = s (ι a))
    (hβ : ∀ b, ι (algebraMap B T b) = algebraMap V W (β b))
    (g : Gal(T/B)) (hg : ∀ s, s ∈ Subgroup.zpowers g)
    (g' : Gal(W/V)) (hg' : ∀ s, s ∈ Subgroup.zpowers g')
    (hpow : f g' = g ^ f.range.index) (a : Bˣ) :
    Multiplicative.ofAdd ((groupCohomology.map f (coefficientUnitMap f ι hι) 2)
      ((relativeClassMul B T g hg a).toAdd)) =
      relativeClassMul V W g' hg' (Units.map β.toMonoidHom a) := by
  let : CommGroup Gal(T/B) := IsCyclic.commGroup
  let : CommGroup Gal(W/V) := IsCyclic.commGroup
  let S := f.range
  let e : Gal(W/V) ≃* S := MonoidHom.ofInjective hf
  let h := alongGenerator S e g
  have heq : alongInclusion S e = f := rfl
  have hgg : h = g' := hf ((congrArg (fun i => i h) heq).symm.trans
    ((alongGenerator_pow S e g).trans hpow.symm))
  subst g'
  let z := CasselsUnitInflationScratch.baseCycle B T g (Additive.ofMul a)
  let w := CasselsUnitInflationScratch.baseCycle V W h (Additive.ofMul (Units.map β.toMonoidHom a))
  let φ := coefficientUnitMap (alongInclusion S e) ι hι
  have hw : w.val = φ.hom z.val := by
    apply congrArg Additive.ofMul
    apply Units.ext
    exact (hβ a.val).symm
  exact congrArg Multiplicative.ofAdd
    (native_map_along_index_power_even_cycle S e φ g hg z w hw)

#print axioms native_cyclic_class_map_indexPower

end CasselsNativeCyclicBaseChangeScratch
