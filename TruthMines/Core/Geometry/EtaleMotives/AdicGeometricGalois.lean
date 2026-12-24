module

public import TruthMines.Core.Geometry.EtaleMotives.AdicCohomologyFunctor
public import TruthMines.Core.Geometry.EtaleMotives.FiniteEtaleSchemes
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Geometric Galois actions on adic cohomology

The geometric base-change scheme is the categorical fibre product over
the spectrum of the ground field. Field automorphisms act by their
actual contravariant spectrum maps on the second factor. Pullback in
cohomology yields the algebraic Galois representation in each degree.
For a prime different from the characteristic, the native cyclotomic
character gives the usual Tate-twisted representation. No continuity
or finite-dimensionality of higher cohomology is assumed or asserted.
-/

@[expose] public section

open CategoryTheory Limits Opposite
open AlgebraicGeometry

universe u
noncomputable section
namespace TruthMines.Core.Geometry.EtaleMotives

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (K Ω : Type u) [Field K] [Field Ω] [Algebra K Ω]

abbrev fieldSpecMap : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of K) :=
  (geometricPoint K Ω).hom

/-- Geometric base change of the native scheme, with no proxy for its geometry. -/
abbrev geometricScheme {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of K)) : Scheme.{u} :=
  pullback f (fieldSpecMap K Ω)

abbrev specAutomorphism (σ : Ω ≃ₐ[K] Ω) :
    Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of Ω) :=
  (geometricPointMap K Ω σ).left

lemma specAutomorphism_over (σ : Ω ≃ₐ[K] Ω) :
    specAutomorphism K Ω σ ≫ fieldSpecMap K Ω = fieldSpecMap K Ω :=
  Over.w (geometricPointMap K Ω σ)

@[simp]
lemma specAutomorphism_one :
    specAutomorphism K Ω (1 : Ω ≃ₐ[K] Ω) = 𝟙 _ := by
  change Spec.map (𝟙 (CommRingCat.of Ω)) = _
  exact Spec.map_id _

lemma specAutomorphism_mul (σ τ : Ω ≃ₐ[K] Ω) :
    specAutomorphism K Ω (σ*τ) = specAutomorphism K Ω σ ≫ specAutomorphism K Ω τ := by
  change Spec.map (CommRingCat.ofHom (σ*τ).toRingHom) =
    Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ Spec.map (CommRingCat.ofHom τ.toRingHom)
  rw [← Spec.map_comp]
  rfl

variable {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of K))

/-- The action on the second factor of the geometric fibre product. -/
def geometricAutomorphism (σ : Ω ≃ₐ[K] Ω) :
    geometricScheme K Ω f ⟶ geometricScheme K Ω f :=
  pullback.map f (fieldSpecMap K Ω) f (fieldSpecMap K Ω)
    (𝟙 X) (specAutomorphism K Ω σ) (𝟙 _)
    (by simp) (by rw [Category.comp_id]; exact (specAutomorphism_over K Ω σ).symm)

@[reassoc (attr := simp)]
lemma geometricAutomorphism_fst (σ : Ω ≃ₐ[K] Ω) :
    geometricAutomorphism K Ω f σ ≫ pullback.fst f (fieldSpecMap K Ω) =
      pullback.fst f (fieldSpecMap K Ω) := by
  simp [geometricAutomorphism]

@[reassoc (attr := simp)]
lemma geometricAutomorphism_snd (σ : Ω ≃ₐ[K] Ω) :
    geometricAutomorphism K Ω f σ ≫ pullback.snd f (fieldSpecMap K Ω) =
      pullback.snd f (fieldSpecMap K Ω) ≫ specAutomorphism K Ω σ := by
  simp [geometricAutomorphism]

@[simp]
lemma geometricAutomorphism_one :
    geometricAutomorphism K Ω f (1 : Ω ≃ₐ[K] Ω) = 𝟙 _ := by
  apply pullback.hom_ext
  · change geometricAutomorphism K Ω f 1 ≫ pullback.fst f (fieldSpecMap K Ω) =
      𝟙 _ ≫ pullback.fst f (fieldSpecMap K Ω)
    simp only [geometricAutomorphism_fst, Category.id_comp]
  · change geometricAutomorphism K Ω f 1 ≫ pullback.snd f (fieldSpecMap K Ω) =
      𝟙 _ ≫ pullback.snd f (fieldSpecMap K Ω)
    simp only [geometricAutomorphism_snd, specAutomorphism_one, Category.id_comp, Category.comp_id]

lemma geometricAutomorphism_mul (σ τ : Ω ≃ₐ[K] Ω) :
    geometricAutomorphism K Ω f (σ*τ) =
      geometricAutomorphism K Ω f σ ≫ geometricAutomorphism K Ω f τ := by
  apply pullback.hom_ext
  · change geometricAutomorphism K Ω f (σ*τ) ≫ pullback.fst f (fieldSpecMap K Ω) =
      (geometricAutomorphism K Ω f σ ≫ geometricAutomorphism K Ω f τ) ≫
        pullback.fst f (fieldSpecMap K Ω)
    simp only [Category.assoc, geometricAutomorphism_fst]
  · change geometricAutomorphism K Ω f (σ*τ) ≫ pullback.snd f (fieldSpecMap K Ω) =
      (geometricAutomorphism K Ω f σ ≫ geometricAutomorphism K Ω f τ) ≫
        pullback.snd f (fieldSpecMap K Ω)
    simp only [Category.assoc, geometricAutomorphism_snd, geometricAutomorphism_snd_assoc,
      specAutomorphism_mul]

instance (σ : Ω ≃ₐ[K] Ω) : IsIso (geometricAutomorphism K Ω f σ) := by
  refine ⟨⟨geometricAutomorphism K Ω f σ⁻¹, ?_, ?_⟩⟩
  · rw [← geometricAutomorphism_mul, mul_inv_cancel, geometricAutomorphism_one]
  · rw [← geometricAutomorphism_mul, inv_mul_cancel, geometricAutomorphism_one]

/-- A geometric point over the ground field has a unique lift over the
separable-closure factor of the actual fibre product. -/
def liftGeometricPoint {A : Over (Spec (CommRingCat.of K))}
    (x : geometricPoint K Ω ⟶ A) : Spec (CommRingCat.of Ω) ⟶ geometricScheme K Ω A.hom :=
  pullback.lift x.left (𝟙 _) (by simp)

lemma liftGeometricPoint_action {A : Over (Spec (CommRingCat.of K))}
    (x : geometricPoint K Ω ⟶ A) (σ : Ω ≃ₐ[K] Ω) :
    specAutomorphism K Ω σ ≫ liftGeometricPoint K Ω x =
      liftGeometricPoint K Ω (geometricPointMap K Ω σ ≫ x) ≫
        geometricAutomorphism K Ω A.hom σ := by
  apply pullback.hom_ext
  · change (specAutomorphism K Ω σ ≫ liftGeometricPoint K Ω x) ≫
      pullback.fst A.hom (fieldSpecMap K Ω) =
      (liftGeometricPoint K Ω (geometricPointMap K Ω σ ≫ x) ≫
        geometricAutomorphism K Ω A.hom σ) ≫ pullback.fst A.hom (fieldSpecMap K Ω)
    simp only [Category.assoc, geometricAutomorphism_fst, liftGeometricPoint,
      pullback.lift_fst, Over.comp_left, specAutomorphism]
  · change (specAutomorphism K Ω σ ≫ liftGeometricPoint K Ω x) ≫
      pullback.snd A.hom (fieldSpecMap K Ω) =
      (liftGeometricPoint K Ω (geometricPointMap K Ω σ ≫ x) ≫
        geometricAutomorphism K Ω A.hom σ) ≫ pullback.snd A.hom (fieldSpecMap K Ω)
    simp only [Category.assoc, geometricAutomorphism_snd, liftGeometricPoint,
      pullback.lift_snd, pullback.lift_snd_assoc, Category.id_comp, Category.comp_id]

/-- The same geometric action used in the native finite étale Galois equivalence
is compatible with the semilinear action on the geometric base-change scheme. -/
theorem finiteGaloisFiber_baseChange [IsSepClosure K Ω] (A : FiniteEtaleScheme K)
    (σ : Ω ≃ₐ[K] Ω)
    (b : ((finiteEtaleSchemeGaloisEquivalence K Ω).functor.obj A).obj.V) :
    specAutomorphism K Ω σ ≫ liftGeometricPoint K Ω (schemePointsEquiv K Ω A b) =
      liftGeometricPoint K Ω (schemePointsEquiv K Ω A (σ • b)) ≫
        geometricAutomorphism K Ω A.obj.hom σ := by
  rw [schemePointsEquiv_smul]
  exact liftGeometricPoint_action K Ω (schemePointsEquiv K Ω A b) σ

variable (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]

/-- Algebraic Galois representation on the actual geometric adic cohomology.
For a separable closure this is the absolute Galois action. -/
def geometricCohomologyRepresentation (n : ℕ) :
    Representation R (Ω ≃ₐ[K] Ω) (CoeffCohomology R (geometricScheme K Ω f) n) where
  toFun σ := cohomPullback R (geometricAutomorphism K Ω f σ) n
  map_one' := by ext x; simp
  map_mul' σ τ := by
    ext x
    change cohomPullback R (geometricAutomorphism K Ω f (σ*τ)) n x =
      cohomPullback R (geometricAutomorphism K Ω f σ) n
        (cohomPullback R (geometricAutomorphism K Ω f τ) n x)
    rw [geometricAutomorphism_mul, cohomPullback_comp]

variable (l : ℕ) [Fact l.Prime]

/-- The native cyclotomic character restricted to the algebra automorphism group. -/
def geometricCyclotomicCharacter : (Ω ≃ₐ[K] Ω) →* ℤ_[l]ˣ :=
  (cyclotomicCharacter Ω l).comp (MulSemiringAction.toRingAut (Ω ≃ₐ[K] Ω) Ω)

theorem geometricCyclotomicCharacter_continuous :
    Continuous (geometricCyclotomicCharacter K Ω l) :=
  cyclotomicCharacter.continuous l K Ω

lemma geometricCyclotomicCharacter_spec [IsSepClosure K Ω] [NeZero (l : Ω)]
    (σ : Ω ≃ₐ[K] Ω) {n : ℕ} (ζ : Ω) (hζ : ζ ^ l ^ n = 1) :
    σ ζ = ζ ^ ((geometricCyclotomicCharacter K Ω l σ).val.toZModPow n).val := by
  have : IsSepClosed Ω := IsSepClosure.sep_closed K
  have : ∀ i : ℕ, HasEnoughRootsOfUnity Ω (l ^ i) :=
    fun i => IsSepClosed.hasEnoughRootsOfUnity_pow Ω l i
  exact cyclotomicCharacter.spec l σ.toRingEquiv ζ hζ

/-- Rational scalar form of the cyclotomic character. -/
def rationalCyclotomicCharacter : (Ω ≃ₐ[K] Ω) →* ℚ_[l]ˣ :=
  (Units.map (algebraMap ℤ_[l] ℚ_[l]).toMonoidHom).comp
    (geometricCyclotomicCharacter K Ω l)

/-- The action on cohomology twisted by the integer power of the cyclotomic
character, i.e. the usual representation model using a generator of the
one-dimensional Tate coefficient. -/
def twistedGeometricCohomology [IsSepClosure K Ω] [NeZero (l : Ω)] (n : ℕ) (r : ℤ) :
    Representation ℚ_[l] (Ω ≃ₐ[K] Ω)
      (RationalEllAdicCohomology (geometricScheme K Ω f) l n) where
  toFun σ := (((rationalCyclotomicCharacter K Ω l σ) ^ r : ℚ_[l]ˣ) : ℚ_[l]) •
    geometricCohomologyRepresentation K Ω f ℚ_[l] n σ
  map_one' := by simp
  map_mul' σ τ := by
    ext x
    simp [mul_zpow, mul_smul]
    exact smul_comm _ _ _

/-- The fixed submodule of the Tate-twisted action, the target in geometric
cycle-class problems. This does not assert a cycle-class comparison. -/
def geometricTateInvariants [IsSepClosure K Ω] [NeZero (l : Ω)] (n : ℕ) (r : ℤ) :
    Submodule ℚ_[l] (RationalEllAdicCohomology (geometricScheme K Ω f) l n) where
  carrier := { x | ∀ σ : Ω ≃ₐ[K] Ω, twistedGeometricCohomology K Ω f l n r σ x = x }
  zero_mem' := by intro σ; simp
  add_mem' := by intro x y hx hy σ; rw [map_add, hx σ, hy σ]
  smul_mem' := by intro s x hx σ; rw [map_smul, hx σ]

end TruthMines.Core.Geometry.EtaleMotives
