module

public import TruthMines.Core.Geometry.EtaleMotives.AdicCupNaturality
public import TruthMines.Core.Geometry.EtaleMotives.AdicCupScalars
public import TruthMines.Core.Geometry.EtaleMotives.AdicCupDegreeZero
public import TruthMines.Core.Geometry.EtaleMotives.AdicGeometricGalois

/-!
# Cup products and geometric Tate weights

Actual geometric Galois automorphisms act on the native cohomology
by pullback. Their action respects the Yoneda product under the
ringed-site comparison. Coefficient bilinearity then combines the
two genuine cyclotomic twists into the sum of their integer weights;
in particular the product restricts to the existing invariant submodules.
-/

@[expose] public section

open CategoryTheory Limits Opposite Abelian AlgebraicGeometry
universe u
noncomputable section
namespace TruthMines.Core.Geometry.EtaleMotives

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (K Ω : Type u) [Field K] [Field Ω] [Algebra K Ω]
variable {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of K))

instance (σ : Ω ≃ₐ[K] Ω) : IsIso (geometricAutomorphism K Ω f σ) :=
  ⟨geometricAutomorphism K Ω f σ⁻¹, by
    rw [← geometricAutomorphism_mul, mul_inv_cancel, geometricAutomorphism_one],
    by rw [← geometricAutomorphism_mul, inv_mul_cancel, geometricAutomorphism_one]⟩

variable (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  [Module.IsTorsionFree ℤ R]

/-- Every geometric automorphism respects the native cohomological product. -/
theorem geometricCohomology_cup {m n k : ℕ} (h : m+n=k) (σ : Ω ≃ₐ[K] Ω)
    (x : CoeffCohomology R (geometricScheme K Ω f) m)
    (y : CoeffCohomology R (geometricScheme K Ω f) n) :
    geometricCohomologyRepresentation K Ω f R k σ
      (adicCupAt R (geometricScheme K Ω f) h x y) =
    adicCupAt R (geometricScheme K Ω f) h
      (geometricCohomologyRepresentation K Ω f R m σ x)
      (geometricCohomologyRepresentation K Ω f R n σ y) :=
  cohomPullback_adicCup R (geometricAutomorphism K Ω f σ) h x y

variable (l : ℕ) [Fact l.Prime] [IsSepClosure K Ω] [NeZero (l : Ω)]

/-- Tate-twisted equivariance of the actual product in all cohomological
degrees and for all (positive or negative) integer weights. -/
theorem twistedGeometricCohomology_cup {m n k : ℕ} (h : m+n=k)
    (r s : ℤ) (σ : Ω ≃ₐ[K] Ω)
    (x : RationalEllAdicCohomology (geometricScheme K Ω f) l m)
    (y : RationalEllAdicCohomology (geometricScheme K Ω f) l n) :
    twistedGeometricCohomology K Ω f l k (r+s) σ
      (adicCupAt ℚ_[l] (geometricScheme K Ω f) h x y) =
    adicCupAt ℚ_[l] (geometricScheme K Ω f) h
      (twistedGeometricCohomology K Ω f l m r σ x)
      (twistedGeometricCohomology K Ω f l n s σ y) := by
  change (((rationalCyclotomicCharacter K Ω l σ) ^ (r+s) : ℚ_[l]ˣ) : ℚ_[l]) •
    geometricCohomologyRepresentation K Ω f ℚ_[l] k σ
      (adicCupAt ℚ_[l] (geometricScheme K Ω f) h x y) =
    adicCupAt ℚ_[l] (geometricScheme K Ω f) h
      ((((rationalCyclotomicCharacter K Ω l σ) ^ r : ℚ_[l]ˣ) : ℚ_[l]) •
        geometricCohomologyRepresentation K Ω f ℚ_[l] m σ x)
      ((((rationalCyclotomicCharacter K Ω l σ) ^ s : ℚ_[l]ˣ) : ℚ_[l]) •
        geometricCohomologyRepresentation K Ω f ℚ_[l] n σ y)
  rw [geometricCohomology_cup, adicCup_smul_left, adicCup_smul_right,
    zpow_add, Units.val_mul, mul_smul]

/-- The Yoneda cup product of two Tate classes lies in the native
invariant module of the sum of their weights. -/
def geometricTateCup {m n k : ℕ} (h : m+n=k) (r s : ℤ)
    (x : geometricTateInvariants K Ω f l m r) (y : geometricTateInvariants K Ω f l n s) :
    geometricTateInvariants K Ω f l k (r+s) :=
  ⟨adicCupAt ℚ_[l] (geometricScheme K Ω f) h x.1 y.1, by
    intro σ
    rw [twistedGeometricCohomology_cup,
      (Representation.mem_invariants _ _).mp x.2 σ, (Representation.mem_invariants _ _).mp y.2 σ]⟩

/-- Bilinear pairing of the actual invariant submodules. -/
def geometricTateCupLinear {m n k : ℕ} (h : m+n=k) (r s : ℤ) :
    geometricTateInvariants K Ω f l m r →ₗ[ℚ_[l]]
      geometricTateInvariants K Ω f l n s →ₗ[ℚ_[l]]
        geometricTateInvariants K Ω f l k (r+s) where
  toFun x := {
    toFun := geometricTateCup K Ω f l h r s x
    map_add' y z := by
      apply Subtype.ext
      exact adicCup_add_right _ _ h x.1 y.1 z.1
    map_smul' a y := by
      apply Subtype.ext
      exact adicCup_smul_right _ _ h a x.1 y.1 }
  map_add' := by
    intro x y
    ext z
    exact adicCup_add_left _ _ h x.1 y.1 z.1
  map_smul' := by
    intro a x
    ext y
    exact adicCup_smul_left _ _ h a x.1 y.1

/-- The unit is a genuine Tate-invariant cohomology class of degree and weight zero. -/
def geometricTateCupUnit : geometricTateInvariants K Ω f l 0 0 :=
  ⟨adicCupUnit ℚ_[l] (geometricScheme K Ω f), by
    intro σ
    rw [twistedGeometricCohomology_zero]
    exact cohomPullback_adicCupUnit ℚ_[l] (geometricScheme K Ω f)
      (geometricAutomorphism K Ω f σ)⟩

end TruthMines.Core.Geometry.EtaleMotives
