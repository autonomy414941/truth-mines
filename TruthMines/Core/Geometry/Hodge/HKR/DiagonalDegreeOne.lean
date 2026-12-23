module

public import TruthMines.Core.Geometry.Hodge.HKR.RelativeHochschild
public import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Canonical degree-one classes on the diagonal

The native short exact sequence of the diagonal identifies Ext in
degree one with derivations into an arbitrary symmetric coefficient.
The ideal maps kill products, so the identification factors through
the existing Kähler differentials.
-/

@[expose] public section

noncomputable section
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open scoped TensorProduct ChangeOfRings ModuleCat.Algebra
namespace TruthMines.Core.Geometry.Hodge.Hochschild

universe u

namespace DiagonalDegreeOne
variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]

/-- Diagonal multiplication as a morphism of modules over the envelope. -/
def multiplicationHom :
    ModuleCat.of (Envelope R A) (Envelope R A) ⟶ diagonal R A :=
  ModuleCat.ofHom (X := ModuleCat.of (Envelope R A) (Envelope R A)) (Y := diagonal R A)
    { toFun := multiplication R A
      map_add' := map_add _
      map_smul' := fun b x => map_mul (multiplication R A) b x }

/-- The diagonal-ideal short complex with its actual enveloping scalar action. -/
def diagonalSES : ShortComplex (ModuleCat.{u} (Envelope R A)) :=
  ShortComplex.mk (ModuleCat.ofHom (KaehlerDifferential.ideal R A).subtype)
    (multiplicationHom R A) (by
      ext x
      change multiplication R A x.1 = 0
      exact x.2)

set_option backward.isDefEq.respectTransparency false in
/-- The diagonal-ideal sequence is short exact. -/
theorem diagonalSES_exact : (diagonalSES R A).ShortExact where
  exact := (ShortComplex.moduleCat_exact_iff _).2 (fun x hx => ⟨⟨x, hx⟩, rfl⟩)
  mono_f := (ModuleCat.mono_iff_injective _).2 Subtype.val_injective
  epi_g := (ModuleCat.epi_iff_surjective _).2 (multiplication_surjective R A)

/-- A symmetric coefficient, restricted along diagonal multiplication. -/
abbrev symmCoefficient (M : ModuleCat.{u} A) :=
  (ModuleCat.restrictScalars (multiplication R A)).obj M

set_option backward.isDefEq.respectTransparency false in
/-- Every map from the regular envelope to a symmetric coefficient vanishes on the diagonal ideal. -/
theorem diagonalSES_restrict_zero (M : ModuleCat.{u} A)
    (f : (diagonalSES R A).X₂ ⟶ symmCoefficient R A M) :
    (diagonalSES R A).f ≫ f = 0 := by
  ext x
  let y : KaehlerDifferential.ideal R A := x
  change f.hom y.1 = 0
  have hμ : multiplication R A y.1 = 0 := y.2
  calc
    f.hom y.1 = f.hom (y.1 • (1 : Envelope R A)) := by simp [smul_eq_mul]
    _ = y.1 • f.hom (1 : Envelope R A) := map_smul _ _ _
    _ = 0 := by change (multiplication R A y.1) • _ = (0 : M); rw [hμ, zero_smul]

set_option backward.isDefEq.respectTransparency false in
/-- The native connecting isomorphism from ideal morphisms to diagonal Ext in degree one. -/
def diagonalConnecting (M : ModuleCat.{u} A) :
    ((diagonalSES R A).X₁ ⟶ symmCoefficient R A M) ≃+ relativeCohomology R A M 1 := by
  let h := diagonalSES_exact R A
  let D : ((diagonalSES R A).X₁ ⟶ symmCoefficient R A M) →+ relativeCohomology R A M 1 :=
    { toFun := fun f => h.extClass.comp (Ext.mk₀ f) (add_zero 1)
      map_zero' := by simp
      map_add' := fun f g => by rw [Ext.mk₀_add, Ext.comp_add] }
  let e₁ : Ext (diagonalSES R A).X₁ (symmCoefficient R A M) 0 ≃+
      ((diagonalSES R A).X₁ ⟶ symmCoefficient R A M) := Ext.addEquiv₀
  refine AddEquiv.ofBijective D ⟨?_, ?_⟩
  · intro f g hfg
    have hz : D (f - g) = 0 := by rw [map_sub, hfg, sub_self]
    obtain ⟨z, hz⟩ := Ext.contravariant_sequence_exact₁ h _ (Ext.mk₀ (f - g)) (add_zero 1) hz
    have hz' : Ext.mk₀ (f - g) = 0 := by
      rw [← Ext.mk₀_addEquiv₀_apply z, Ext.mk₀_comp_mk₀, diagonalSES_restrict_zero R A M] at hz
      simpa only [Ext.mk₀_zero] using hz.symm
    exact sub_eq_zero.mp ((Ext.mk₀_eq_zero_iff (f - g)).mp hz')
  · intro x
    let : Projective (diagonalSES R A).X₂ := by
      change Projective (ModuleCat.of (Envelope R A) (Envelope R A))
      infer_instance
    obtain ⟨z, hz⟩ := Ext.contravariant_sequence_exact₃ h _ x (Ext.eq_zero_of_projective _) (add_zero 1)
    refine ⟨e₁ z, ?_⟩
    change h.extClass.comp (Ext.mk₀ (e₁ z)) (add_zero 1) = x
    simpa only [e₁, Ext.mk₀_addEquiv₀_apply] using hz


/-- Multiplication retracts the left scalar embedding. -/
theorem multiplication_algebraMap (a : A) :
    multiplication R A (algebraMap A (Envelope R A) a) = a := by
  change multiplication R A (a ⊗ₜ[R] (1 : A)) = a
  change Algebra.TensorProduct.lmul' R (a ⊗ₜ[R] (1 : A)) = a
  rw [Algebra.TensorProduct.lmul'_apply_tmul, mul_one]

/-- The enveloping action on the conormal module factors through multiplication. -/
theorem envelope_smul_kaehler (s : Envelope R A) (v : Ω[A⁄R]) :
    s • v = multiplication R A s • v := by
  let d := s - algebraMap A (Envelope R A) (multiplication R A s)
  have hd : d ∈ KaehlerDifferential.ideal R A := by
    change multiplication R A d = 0
    rw [map_sub, multiplication_algebraMap, sub_self]
  have hz : d • v = 0 := Ideal.Cotangent.smul_eq_zero_of_mem hd v
  change (s - algebraMap A (Envelope R A) (multiplication R A s)) • v = 0 at hz
  rw [sub_smul, IsScalarTower.algebraMap_smul, sub_eq_zero] at hz
  exact hz

set_option backward.isDefEq.respectTransparency false in
/-- Precompose a Kähler functional with the actual conormal quotient. -/
def intoIdealHom (M : ModuleCat.{u} A) (f : Ω[A⁄R] →ₗ[A] M) :
    (diagonalSES R A).X₁ ⟶ symmCoefficient R A M :=
  ModuleCat.ofHom (X := (diagonalSES R A).X₁) (Y := symmCoefficient R A M)
    { toFun := fun x => f (KaehlerDifferential.fromIdeal R A x)
      map_add' := fun x y => by simp
      map_smul' := fun s x => by
        change f (KaehlerDifferential.fromIdeal R A (s • x)) =
          multiplication R A s • f (KaehlerDifferential.fromIdeal R A x)
        rw [map_smul, envelope_smul_kaehler, map_smul] }

set_option backward.isDefEq.respectTransparency false in
/-- An enveloping-linear map from the ideal to a symmetric coefficient descends to the conormal quotient. -/
def liftIdealHom (M : ModuleCat.{u} A)
    (f : (diagonalSES R A).X₁ ⟶ symmCoefficient R A M) : Ω[A⁄R] →ₗ[A] M := by
  let I := KaehlerDifferential.ideal R A
  let b : I →ₗ[Envelope R A] symmCoefficient R A M := f.hom
  have h : ∀ x y : I, b (x * y) = 0 := by
    intro x y
    change b ((x : Envelope R A) • y) = 0
    rw [map_smul]
    change multiplication R A x.1 • (b y : M) = 0
    rw [show multiplication R A x.1 = 0 from x.2, zero_smul]
  let F := Ideal.Cotangent.lift b h
  exact
    { toFun := F
      map_add' := map_add F
      map_smul' := fun a v => by
        change F (a • v) = a • (F v : M)
        rw [← IsScalarTower.algebraMap_smul (Envelope R A) a v]
        change F (algebraMap A (Envelope R A) a • v) = _
        rw [map_smul]
        change multiplication R A (algebraMap A (Envelope R A) a) • (F v : M) = _
        rw [multiplication_algebraMap] }

set_option backward.isDefEq.respectTransparency false in
/-- Precomposition with the conormal quotient is bijective for symmetric coefficients. -/
def conormalHomEquiv (M : ModuleCat.{u} A) :
    (Ω[A⁄R] →ₗ[A] M) ≃+ ((diagonalSES R A).X₁ ⟶ symmCoefficient R A M) where
  toFun := intoIdealHom R A M
  invFun := liftIdealHom R A M
  left_inv f := by
    apply LinearMap.ext
    intro v
    obtain ⟨v, rfl⟩ := KaehlerDifferential.fromIdeal_surjective R A v
    rfl
  right_inv f := by ext v; rfl
  map_add' f g := by ext v; rfl

end DiagonalDegreeOne

open DiagonalDegreeOne

variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]

/-- The canonical degree-one Hochschild class of a derivation, computed by
the native connecting map for the diagonal exact sequence. -/
def derivationExtOne (M : ModuleCat.{u} A) :
    Derivation R A M ≃+ relativeCohomology R A M 1 :=
  (KaehlerDifferential.linearMapEquivDerivation R A).symm.toAddEquiv.trans
    ((conormalHomEquiv R A M).trans (diagonalConnecting R A M))

end TruthMines.Core.Geometry.Hodge.Hochschild
