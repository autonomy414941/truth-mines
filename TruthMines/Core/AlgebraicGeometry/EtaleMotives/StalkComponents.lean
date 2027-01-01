/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FundamentalCycle
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FlatPrincipalDivisor
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.PrimeComponentLength
public import Mathlib.AlgebraicGeometry.Stalk

/-! # Generic components through a point and the minimal primes of the stalk

The spectrum of the local ring sees exactly the generalizations of the point.
It preserves their local rings, which identifies the algebraic lengths in
the local divisor formula with geometric multiplicities of the ambient scheme.
-/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace Set Order Module
open scoped Classical
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
universe u
variable {X : Scheme.{u}}

/-- The local spectrum is flat over its ambient scheme; on an affine
neighbourhood of the point it is a localization followed by an open immersion. -/
theorem fromSpecStalk_flat (x : X) : _root_.AlgebraicGeometry.Flat (X.fromSpecStalk x) := by
  obtain ⟨_,⟨U,hU,rfl⟩,hx,_⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  rw [← hU.fromSpecStalk_eq_fromSpecStalk hx]
  let := (X.presheaf.germ U x hx).hom.toAlgebra
  have := hU.isLocalization_stalk ⟨x,hx⟩
  have hf : _root_.AlgebraicGeometry.Flat (Spec.map (X.presheaf.germ U x hx)) := by
    apply Flat.SpecMap_iff.mpr
    exact IsLocalization.flat (X.presheaf.stalk x) (hU.primeIdealOf ⟨x,hx⟩).asIdeal.primeCompl
  exact @Flat.comp _ _ _ (Spec.map (X.presheaf.germ U x hx)) hU.fromSpec hf
    (by let : IsOpenImmersion hU.fromSpec := IsAffineOpen.isOpenImmersion_fromSpec hU; infer_instance)

/-- A flat preimmersion induces isomorphisms on every stalk. -/
theorem isIso_stalkMap_flat_preimmersion {V Y : Scheme.{u}} (f : V ⟶ Y)
    [_root_.AlgebraicGeometry.Flat f] [IsPreimmersion f] (v : V) : IsIso (f.stalkMap v) := by
  let A := Y.presheaf.stalk (f v)
  let B := V.presheaf.stalk v
  let := (f.stalkMap v).hom.toAlgebra
  let : IsLocalHom (algebraMap A B) := f.toLRSHom.prop v
  have : Module.Flat A B := Flat.stalkMap f v
  have : Module.FaithfullyFlat A B := .of_flat_of_isLocalHom
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  exact ⟨FaithfulSMul.algebraMap_injective A B,f.stalkMap_surjective v⟩

theorem mem_genericPoints_iff_coheight_zero (x : X) :
    x ∈ genericPoints X ↔ coheight x = 0 := by
  refine ⟨coheight_eq_zero_of_component_generic,fun h ↦ ?_⟩
  let C : irreducibleComponents X := ⟨irreducibleComponent x,irreducibleComponent_mem_irreducibleComponents x⟩
  let y := genericPoints.ofComponent C
  have hxy : x ≤ y := Scheme.le_iff_specializes.mpr
    ((genericPoints.isGenericPoint_ofComponent C).specializes mem_irreducibleComponent)
  have he : x = (y : X) := ((Scheme.le_iff_specializes.mp (coheight_eq_zero.mp h hxy)).antisymm (Scheme.le_iff_specializes.mp hxy)).eq
  exact he ▸ y.2

/-- An embedding of scheme points reflects being generic in a component
at every point whose image is already component-generic. No flatness is needed. -/
theorem coheight_zero_of_image {V Y : Scheme.{u}} (f : V ⟶ Y)
    [IsPreimmersion f] (z : V) (h : coheight (f z) = 0) : coheight z = 0 := by
  apply coheight_eq_zero.mpr
  intro t ht
  have hl := Scheme.le_iff_specializes.mpr ((Scheme.le_iff_specializes.mp ht).map f.continuous)
  have he := ((Scheme.le_iff_specializes.mp (coheight_eq_zero.mp h hl)).antisymm (Scheme.le_iff_specializes.mp hl)).eq
  exact (f.isEmbedding.injective he).ge

theorem coheight_zero_image_iff {V Y : Scheme.{u}} (f : V ⟶ Y)
    [_root_.AlgebraicGeometry.Flat f] [IsPreimmersion f] (z : V) :
    coheight (f z) = 0 ↔ coheight z = 0 := by
  constructor
  · exact coheight_zero_of_image f z
  · intro h
    exact le_antisymm ((image_coheight_le_of_flat f z).trans h.le) bot_le

/-- A prime of the stalk is a minimal prime precisely when its point in the
ambient scheme is generic in an irreducible component. -/
theorem fromSpecStalk_generic_iff (x : X) (p : PrimeSpectrum (X.presheaf.stalk x)) :
    X.fromSpecStalk x p ∈ genericPoints X ↔ p.asIdeal ∈ minimalPrimes (X.presheaf.stalk x) := by
  have := fromSpecStalk_flat x
  rw [mem_genericPoints_iff_coheight_zero,coheight_zero_image_iff (X.fromSpecStalk x) (p : Spec (X.presheaf.stalk x)),
    ← idealHeight_eq_coheight (X.presheaf.stalk x) p,Ideal.height_eq_zero_iff]

/-- Minimal primes of the actual local ring correspond to all the ambient
irreducible components passing through the point, without an equidimensionality assumption. -/
def stalkMinimalComponents (x : X) :
    minimalPrimes (X.presheaf.stalk x) ≃ {η : genericPoints X // (η : X) ⤳ x} := by
  let F : minimalPrimes (X.presheaf.stalk x) → {η : genericPoints X // (η : X) ⤳ x} :=
    fun p ↦ ⟨⟨(X.fromSpecStalk x) (componentPrime p),(fromSpecStalk_generic_iff x _).mpr p.2⟩,
      (show (X.fromSpecStalk x) (componentPrime p) ∈ {y : X | y ⤳ x} from
        Scheme.range_fromSpecStalk (X := X) ▸ Set.mem_range_self _)⟩
  apply Equiv.ofBijective F
  constructor
  · intro p q h
    have he : X.fromSpecStalk x (componentPrime p) = X.fromSpecStalk x (componentPrime q) :=
      congrArg (fun t : {η : genericPoints X // (η : X) ⤳ x} ↦ (t.1 : X)) h
    exact Subtype.ext (congrArg PrimeSpectrum.asIdeal ((X.fromSpecStalk x).isEmbedding.injective he))
  · intro η
    have hx : (η.1 : X) ∈ Set.range (X.fromSpecStalk x) := by rw [Scheme.range_fromSpecStalk]; exact η.2
    obtain ⟨p,hp⟩ := hx
    have hm : p.asIdeal ∈ minimalPrimes (X.presheaf.stalk x) :=
      (fromSpecStalk_generic_iff x p).mp (hp ▸ η.1.2)
    exact ⟨⟨p.asIdeal,hm⟩,Subtype.ext (Subtype.ext hp)⟩

theorem length_of_ringEquiv {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B) :
    length A A = length B B := by
  let := e.toRingHom.toAlgebra
  exact (LinearEquiv.ofBijective (Algebra.linearMap A B) e.bijective).length_eq.trans
    (Module.length_eq_of_surjective (R := B) (S := A) (M := B) e.surjective)

/-- Identifies the actual (untruncated) local ring lengths, also for
nonreduced schemes. -/
theorem localRingMultiplicity_eq_length_stalk (x : X) (p : PrimeSpectrum (X.presheaf.stalk x)) :
    localRingMultiplicity p = length (X.presheaf.stalk (X.fromSpecStalk x p))
      (X.presheaf.stalk (X.fromSpecStalk x p)) := by
  have := fromSpecStalk_flat x
  have := isIso_stalkMap_flat_preimmersion (X.fromSpecStalk x) p
  exact length_of_ringEquiv ((Spec.stalkIso (X.presheaf.stalk x) p).symm ≪≫
    (asIso ((X.fromSpecStalk x).stalkMap p)).symm).commRingCatIsoToRingEquiv

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
