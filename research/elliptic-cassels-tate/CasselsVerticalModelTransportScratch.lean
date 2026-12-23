import CasselsWeierstrassVerticalCoefficientActionScratch

set_option autoImplicit false
noncomputable section

namespace CasselsVerticalModelTransportScratch

open WeierstrassCurve Affine Polynomial
open CasselsWeierstrassVerticalTranslationValuationScratch CasselsWeierstrassVerticalPrimitiveBasisScratch
open CasselsWeierstrassVerticalCoefficientActionScratch CasselsWeierstrassGoodReductionRingScratch
open CasselsWeierstrassGenericPointScratch CasselsWeierstrassAnyTranslationScratch
open scoped WithZero Polynomial.Bivariate

variable {R F k : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R]
variable [Field F] [Field k] [Algebra R F] [IsFractionRing R F]
variable (W : WeierstrassCurve.Affine R) (C : WeierstrassCurve.Affine F)
variable (hC : W.map (algebraMap R F) = C)
variable (φ : R →+* k) (π : R) (hπ : π ≠ 0) (hker : RingHom.ker φ = Ideal.span {π})
local notation "A" => W.CoordinateRing
local notation "L" => C.FunctionField

/-- Transport along equality of the two Weierstrass equations, with
the same function field; no approximation or model-type bijection. -/
def modelValuation : Valuation L ℤᵐ⁰ := hC ▸ genericVerticalValuation (K := F) W φ π hπ hker

def modelCoordinate : A →+* L := hC ▸ genericCoordinate (K := F) W

@[simp] theorem modelValuation_coordinate_eq_one (a : A) :
    modelValuation W C hC φ π hπ hker (modelCoordinate W C hC a) = 1 ↔
      specializeCoordinate W φ a ≠ 0 := by
  subst C
  exact genericVerticalValuation_coordinate_eq_one W φ π hπ hker a

@[simp] theorem modelCoordinate_scalar (a : R) :
    modelCoordinate W C hC (algebraMap R A a) = algebraMap F L (algebraMap R F a) := by
  subst C
  exact genericCoordinate_scalar W a

@[simp] theorem modelCoordinate_poly (p : R[X]) :
    modelCoordinate W C hC (algebraMap R[X] A p) =
      p.eval₂ ((algebraMap F L).comp (algebraMap R F)) (genericX C) := by
  subst C
  exact genericCoordinate_poly W p

@[simp] theorem modelCoordinate_Y :
    modelCoordinate W C hC (AdjoinRoot.root W.polynomial) = genericY C := by
  subst C
  exact genericCoordinate_Y W

/-- Semilinearity in genuine coordinates preserves the valuation
even when the generic curve is written over a different base. -/
theorem modelValuation_coefficient (τ : R →+* R) (σ : L →+* L)
    (hσ : ∀ a : R, σ (algebraMap F L (algebraMap R F a)) =
      algebraMap F L (algebraMap R F (τ a)))
    (hX : σ (genericX C) = genericX C) (hY : σ (genericY C) = genericY C)
    (hφ : ∀ x, φ (τ x) = 0 ↔ φ x = 0) (hτ : τ π = π) (z : Lˣ) :
    modelValuation W C hC φ π hπ hker (σ z.val) = modelValuation W C hC φ π hπ hker z.val := by
  subst C
  exact genericVerticalValuation_coeff_action W φ π hπ hker τ σ hσ hX hY hφ hτ z

variable [WeierstrassCurve.IsElliptic C] [WeierstrassCurve.IsElliptic (W.map φ)]

theorem modelValuation_translate_some (hφ : Function.Surjective φ)
    (a b : R) (hg : C.Nonsingular (algebraMap R F a) (algebraMap R F b))
    (hr : (W.map φ).Nonsingular (φ a) (φ b)) (z : Lˣ) :
    modelValuation W C hC φ π hπ hker
      (translationHom C (Affine.Point.some _ _ hg) z.val) =
      modelValuation W C hC φ π hπ hker z.val := by
  subst C
  exact genericVerticalValuation_translation W φ π hπ hker hφ a b hg hr z

theorem modelValuation_translate_zero (z : Lˣ) :
    modelValuation W C hC φ π hπ hker (translationHom C 0 z.val) =
      modelValuation W C hC φ π hπ hker z.val := by
  rw [translationHom_zero]
  rfl

#print axioms modelValuation_coefficient
#print axioms modelValuation_translate_some

end CasselsVerticalModelTransportScratch
