module

public import Mathlib.RepresentationTheory.Homological.ContCohomology.Basic
public import Mathlib.Algebra.Algebra.RestrictScalars
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Scalar comparison of native continuous cochains

An equivariant continuous linear map into a representation over a
larger scalar ring induces maps on every term of Mathlib's actual
iterated continuous-function resolution. The maps commute with the
native recursive differentials, and preserve the actual Galois
invariants. These are the maps needed for scalar localization of
continuous cohomology.
-/

@[expose] public noncomputable section

namespace TruthMines.Core.NumberTheory.PadicHodge

open CategoryTheory TopRep ContRepresentation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {R S G : Type} [CommRing R] [CommRing S] [Algebra R S]
  [TopologicalSpace R] [TopologicalSpace S] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G]
variable {A : TopRep R G} {B : TopRep S G}

variable (i : (A : Type) →+ B) (hc : Continuous i)

/-- Postcomposition on the actual iterated continuous function
resolution, allowing different scalar rings. -/
def resolutionScalarMap : (n : ℕ) →
    {f : (resolutionX A n : Type) →+ resolutionX B n // Continuous f}
  | 0 => ⟨i,hc⟩
  | n+1 =>
      ⟨{ toFun := fun f => (⟨(resolutionScalarMap n).val, (resolutionScalarMap n).prop⟩ :
          C(resolutionX A n, resolutionX B n)).comp f
         map_zero' := by
           ext g
           exact map_zero (resolutionScalarMap n).val
         map_add' := by
           intro f h
           apply ContinuousMap.ext
           intro g
           exact map_add (resolutionScalarMap n).val (f g) (h g) },
        ContinuousMap.continuous_postcomp _⟩

@[simp] theorem resolutionScalarMap_succ_apply (n : ℕ) (f : resolutionX A (n+1))
    (g : G) : (resolutionScalarMap i hc (n+1)).val f g =
      (resolutionScalarMap i hc n).val (f g) := rfl

theorem resolutionScalarMap_smul (hs : ∀ (a : R) (x : A),
    i (a • x) = (algebraMap R S a) • i x) (n : ℕ) (a : R) (x : resolutionX A n) :
    (resolutionScalarMap i hc n).val (a • x) =
      (algebraMap R S a) • (resolutionScalarMap i hc n).val x := by
  induction n with
  | zero => exact hs a x
  | succ n ih =>
    apply ContinuousMap.ext
    intro h
    exact ih (x h)

variable (he : ∀ g x, i (A.ρ g x) = B.ρ g (i x))

include he in
theorem resolutionScalarMap_equivariant (n : ℕ) (g : G) (x : resolutionX A n) :
    (resolutionScalarMap i hc n).val ((resolutionX A n).ρ g x) =
      (resolutionX B n).ρ g ((resolutionScalarMap i hc n).val x) := by
  induction n with
  | zero => exact he g x
  | succ n ih =>
    apply ContinuousMap.ext
    intro h
    exact ih (x (g⁻¹ * h))

/-- Scalar comparison commutes with the native resolution differential
in every degree (including the map from the original representation
into its constant continuous functions). -/
theorem resolutionScalarMap_d (n : ℕ) (x : resolutionX A n) :
    (resolutionScalarMap i hc (n+1)).val ((d A n).hom x) =
      (d B n).hom ((resolutionScalarMap i hc n).val x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [hom_d_succ, hom_d_succ]
    apply ContinuousMap.ext
    intro g
    change (resolutionScalarMap i hc (n+1)).val (x - (d A n).hom (x g)) =
      (resolutionScalarMap i hc (n+1)).val x - (d B n).hom ((resolutionScalarMap i hc n).val (x g))
    rw [map_sub, ih]

/-- The corresponding map on the actual homogeneous cochains, which
are the invariant submodules of the shifted native resolution. -/
def homogeneousScalarMap (n : ℕ) :
    ((homogeneousCochains A).X n : Type) →+ (homogeneousCochains B).X n where
  toFun x := ⟨(resolutionScalarMap i hc (n+1)).val x.val, by
    intro g
    rw [← resolutionScalarMap_equivariant i hc he (n+1) g, x.prop g]⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add _ _ _)

theorem homogeneousScalarMap_continuous (n : ℕ) :
    Continuous (homogeneousScalarMap i hc he n) :=
  Continuous.subtype_mk ((resolutionScalarMap i hc (n+1)).prop.comp continuous_subtype_val) _

@[simp] theorem homogeneousScalarMap_apply (n : ℕ) (x : (homogeneousCochains A).X n) :
    (homogeneousScalarMap i hc he n x).val =
      (resolutionScalarMap i hc (n+1)).val x.val := rfl

theorem homogeneousScalarMap_smul (hs : ∀ (a : R) (x : A),
    i (a • x) = (algebraMap R S a) • i x) (n : ℕ) (a : R)
    (x : (homogeneousCochains A).X n) :
    homogeneousScalarMap i hc he n (a • x) =
      (algebraMap R S a) • homogeneousScalarMap i hc he n x :=
  Subtype.ext (resolutionScalarMap_smul i hc hs (n+1) a x.val)

theorem homogeneousScalarMap_d (n : ℕ) (x : (homogeneousCochains A).X n) :
    homogeneousScalarMap i hc he (n+1) (((homogeneousCochains A).d n (n+1)).hom x) =
      ((homogeneousCochains B).d n (n+1)).hom (homogeneousScalarMap i hc he n x) := by
  apply Subtype.ext
  rw [homogeneousScalarMap_apply, homogeneousCochains.d_apply, homogeneousCochains.d_apply]
  exact resolutionScalarMap_d i hc (n+1) x.val

/-- The underlying algebraic complex of native continuous cochains.
Forgetting the topology preserves homology, since the forgetful
functor has both adjoints. -/
abbrev algebraicContinuousCochains {k : Type} [CommRing k] [TopologicalSpace k]
    (X : TopRep k G) : CochainComplex (ModuleCat k) ℕ :=
  ((forget₂ (TopModuleCat k) (ModuleCat k)).mapHomologicalComplex _).obj (homogeneousCochains X)

/-- The actual homogeneous complex of the target, with its scalars
restricted to the source ring. -/
abbrev restrictedContinuousCochains : CochainComplex (ModuleCat R) ℕ :=
  ((ModuleCat.restrictScalars (algebraMap R S)).mapHomologicalComplex _).obj
    (algebraicContinuousCochains B)

variable (hs : ∀ (a : R) (x : A), i (a • x) = (algebraMap R S a) • i x)

/-- The equivariant scalar map defines a genuine map of native cochain
complexes after forgetting topology and restricting scalars. -/
def continuousCochainScalarMap : algebraicContinuousCochains A ⟶ restrictedContinuousCochains (R := R) (B := B) where
  f n := by
    let M := (algebraicContinuousCochains A).X n
    let N := (restrictedContinuousCochains (R := R) (B := B)).X n
    let f : M →ₗ[R] N :=
      { toFun := fun x => homogeneousScalarMap i hc he n x
        map_add' x y := map_add (homogeneousScalarMap i hc he n) x y
        map_smul' a x := homogeneousScalarMap_smul i hc he hs n a x }
    exact @ModuleCat.ofHom R _ M N M.isAddCommGroup M.isModule N.isAddCommGroup N.isModule f
  comm' n m hrel := by
    have h : m = n+1 := hrel.symm
    subst m
    ext x
    exact (homogeneousScalarMap_d i hc he n x).symm


end TruthMines.Core.NumberTheory.PadicHodge
