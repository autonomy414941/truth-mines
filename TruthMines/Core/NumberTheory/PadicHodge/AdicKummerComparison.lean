module

public import TruthMines.Core.NumberTheory.PadicHodge.TateIntegralScalars

/-!
# Kummer isomorphism with actual ℓ-adic-linear coefficients

Degree-one continuous cohomology as an additive group depends only on the
topological additive coefficient group and its action. In particular,
restricting the actual ℓ-adic scalar action to integers leaves the
continuous cohomology group unchanged.
-/

@[expose] public noncomputable section

namespace TruthMines.Core.NumberTheory.PadicHodge

open scoped Padic
open CategoryTheory groupCohomology
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

section AdditiveTransport

variable {R S G : Type} [CommRing R] [TopologicalSpace R] [CommRing S] [TopologicalSpace S]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {X : TopRep R G} {Y : TopRep S G}
variable (e : X →+ Y) (hc : Continuous e)
  (he : ∀ (g : G) (x : X), e (X.ρ g x) = Y.ρ g (e x))

/-- Transport a continuous inhomogeneous cocycle along an equivariant
continuous additive homomorphism, without equating the scalar rings. -/
def additiveCocycleMap (z : topologicalCocycles X) : topologicalCocycles Y :=
  ⟨⟨fun g => e (z.val g), by
    rw [mem_cocycles₁_iff]
    intro g h
    have hz := (mem_cocycles₁_iff _).1 z.val.prop g h
    change z.val (g*h) = X.ρ g (z.val h) + z.val g at hz
    change e (z.val (g*h)) = Y.ρ g (e (z.val h)) + e (z.val g)
    rw [hz, map_add, he]⟩, hc.comp z.prop⟩

omit [IsTopologicalGroup G] in
@[simp] theorem additiveCocycleMap_apply (z : topologicalCocycles X) (g : G) :
    (additiveCocycleMap e hc he z).val g = e (z.val g) := rfl

omit [IsTopologicalGroup G] in
theorem additiveCocycleMap_class_eq {z w : topologicalCocycles X}
    (h : topologicalClassMk X z = topologicalClassMk X w) :
    topologicalClassMk Y (additiveCocycleMap e hc he z) =
      topologicalClassMk Y (additiveCocycleMap e hc he w) := by
  obtain ⟨a,ha⟩ := (topologicalClassMk_eq_iff _ _).1 h
  apply (topologicalClassMk_eq_iff _ _).2
  refine ⟨e a, fun g => ?_⟩
  change e (z.val g) - e (w.val g) = Y.ρ g (e a) - e a
  rw [← map_sub, ha, map_sub, he]

/-- Map on continuous classes, defined using any representative. -/
def additiveClassMapFun (x : topologicalClasses X) : topologicalClasses Y :=
  topologicalClassMk Y (additiveCocycleMap e hc he (topologicalClassMk_surjective X x).choose)

omit [IsTopologicalGroup G] in
theorem additiveClassMapFun_classMk (z : topologicalCocycles X) :
    additiveClassMapFun e hc he (topologicalClassMk X z) =
      topologicalClassMk Y (additiveCocycleMap e hc he z) :=
  additiveCocycleMap_class_eq e hc he
    (topologicalClassMk_surjective X (topologicalClassMk X z)).choose_spec

/-- The additive map on continuous classes for an equivariant continuous
additive homomorphism, possibly between different scalar rings. -/
def additiveClassMap : topologicalClasses X →+ topologicalClasses Y where
  toFun := additiveClassMapFun e hc he
  map_zero' := by
    rw [← map_zero (topologicalClassMk X), additiveClassMapFun_classMk, ← map_zero (topologicalClassMk Y)]
    apply congrArg (topologicalClassMk Y)
    apply Subtype.ext
    apply Subtype.ext
    funext g
    exact map_zero e
  map_add' x y := by
    obtain ⟨z,rfl⟩ := topologicalClassMk_surjective X x
    obtain ⟨w,rfl⟩ := topologicalClassMk_surjective X y
    rw [← map_add, additiveClassMapFun_classMk,
      additiveClassMapFun_classMk, additiveClassMapFun_classMk, ← map_add]
    apply congrArg (topologicalClassMk Y)
    apply Subtype.ext
    apply Subtype.ext
    funext g
    exact map_add e (z.val g) (w.val g)

omit [IsTopologicalGroup G] in
theorem additiveClassMap_classMk (z : topologicalCocycles X) :
    additiveClassMap e hc he (topologicalClassMk X z) =
      topologicalClassMk Y (additiveCocycleMap e hc he z) :=
  additiveClassMapFun_classMk e hc he z

end AdditiveTransport

section AdditiveEquivalence

variable {R S G : Type} [CommRing R] [TopologicalSpace R] [CommRing S] [TopologicalSpace S]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {X : TopRep R G} {Y : TopRep S G}
variable (e : X ≃+ Y) (hc : Continuous e)
  (he : ∀ (g : G) (x : X), e (X.ρ g x) = Y.ρ g (e x))

/-- Transport a continuous cocycle along a continuous equivariant additive
equivalence. -/
def additiveCocycleTransport (z : topologicalCocycles X) : topologicalCocycles Y :=
  additiveCocycleMap e.toAddMonoidHom hc he z

omit [IsTopologicalGroup G] in
@[simp] theorem additiveCocycleTransport_apply (z : topologicalCocycles X) (g : G) :
    (additiveCocycleTransport e hc he z).val g = e (z.val g) := rfl

omit [IsTopologicalGroup G] in
theorem additiveCocycleTransport_class_eq {z w : topologicalCocycles X}
    (h : topologicalClassMk X z = topologicalClassMk X w) :
    topologicalClassMk Y (additiveCocycleTransport e hc he z) =
      topologicalClassMk Y (additiveCocycleTransport e hc he w) :=
  additiveCocycleMap_class_eq e.toAddMonoidHom hc he h

/-- Map on classes induced by a continuous equivariant additive
equivalence. -/
def additiveClassTransport (x : topologicalClasses X) : topologicalClasses Y :=
  additiveClassMap e.toAddMonoidHom hc he x

omit [IsTopologicalGroup G] in
theorem additiveClassTransport_classMk (z : topologicalCocycles X) :
    additiveClassTransport e hc he (topologicalClassMk X z) =
      topologicalClassMk Y (additiveCocycleTransport e hc he z) :=
  additiveClassMap_classMk e.toAddMonoidHom hc he z

omit [TopologicalSpace G] [IsTopologicalGroup G] in
include he in
theorem additiveTransport_symm_equivariant (g : G) (y : Y) :
    e.symm (Y.ρ g y) = X.ρ g (e.symm y) := by
  apply e.injective
  rw [AddEquiv.apply_symm_apply, he, AddEquiv.apply_symm_apply]

/-- The cohomology classes are unchanged under an equivariant homeomorphic
isomorphism of coefficient groups, allowing different scalar rings. -/
def additiveClassEquiv (hc' : Continuous e.symm) :
    topologicalClasses X ≃+ topologicalClasses Y where
  toFun := additiveClassTransport e hc he
  invFun := additiveClassTransport e.symm hc' (additiveTransport_symm_equivariant e he)
  left_inv x := by
    obtain ⟨z,rfl⟩ := topologicalClassMk_surjective X x
    rw [additiveClassTransport_classMk, additiveClassTransport_classMk]
    apply congrArg (topologicalClassMk X)
    apply Subtype.ext
    apply Subtype.ext
    funext g
    exact e.symm_apply_apply (z.val g)
  right_inv x := by
    obtain ⟨z,rfl⟩ := topologicalClassMk_surjective Y x
    rw [additiveClassTransport_classMk, additiveClassTransport_classMk]
    apply congrArg (topologicalClassMk Y)
    apply Subtype.ext
    apply Subtype.ext
    funext g
    exact e.apply_symm_apply (z.val g)
  map_add' := map_add (additiveClassMap e.toAddMonoidHom hc he)

/-- Native continuous H¹ is naturally invariant under this additive
transport of the actual continuous representation. -/
def nativeAdditiveH1Equiv (hc' : Continuous e.symm)
    (hx : Continuous (fun z : G × X => X.ρ z.1 z.2))
    (hy : Continuous (fun z : G × Y => Y.ρ z.1 z.2)) :
    continuousCohomology 1 X ≃+ continuousCohomology 1 Y :=
  (topologicalH1Comparison X hx).toAddEquiv.trans
    ((additiveClassEquiv e hc he hc').trans (topologicalH1Comparison Y hy).symm.toAddEquiv)

end AdditiveEquivalence

section Adic

variable (K L : Type) [Field K] [Field L] [Algebra K L] [IsGalois K L] [IsSepClosed L]
variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- The change of scalar ring from ℤ to ℤ_[ℓ] on the actual Tate module
does not change its native continuous H¹ as an additive group. -/
def integralTateChangeScalars :
    continuousCohomology 1 (integralTateModule K L ℓ) ≃+
      continuousCohomology 1 (integralTateAdicRep K L ℓ) :=
  nativeAdditiveH1Equiv (X := integralTateModule K L ℓ) (Y := integralTateAdicRep K L ℓ)
    (AddEquiv.refl _) continuous_id (fun _ _ => rfl) continuous_id
    (limitTopRep_action_continuous _ _ (tateStage_orbit_locallyConstant K L ℓ))
    (integralTateAdicRep_action_continuous K L ℓ)

/-- Integral Kummer theory on the actual ℓ-adic-linear topological Tate
representation and Mathlib's native continuous cohomology. -/
def adicKummerEquiv (hℓ : (ℓ : L) ≠ 0) :
    unitPowerCompletion K ℓ ≃+ continuousCohomology 1 (integralTateAdicRep K L ℓ) :=
  (integralKummerEquiv K L ℓ hℓ).toAddEquiv.trans (integralTateChangeScalars K L ℓ)

/-- Integral Kummer theory for the absolute Galois group, with actual
ℓ-adic scalar coefficients. -/
def absoluteAdicKummerEquiv (K : Type) [Field K] (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : K) ≠ 0) :
    unitPowerCompletion K ℓ ≃+
      continuousCohomology 1 (integralTateAdicRep K (SeparableClosure K) ℓ) :=
  adicKummerEquiv K (SeparableClosure K) ℓ (fun h => hℓ <|
    (algebraMap K (SeparableClosure K)).injective (by simpa using h))

end Adic

end TruthMines.Core.NumberTheory.PadicHodge
