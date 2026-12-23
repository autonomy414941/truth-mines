module

public import TruthMines.OddRamifiedKugaSatake.Differential
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Kaehler.Polynomial
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.LinearAlgebra.ExteriorAlgebra.OfAlternating
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# The geometric generic point of a plane

In the algebraic closure of the two-variable function field in characteristic
zero the ordered coordinate differentials form a basis. The top form is
nonzero, as witnessed by its determinant functional on the exterior algebra.
-/

@[expose] public section
noncomputable section

namespace TruthMines.OddRamifiedKugaSatake

open KaehlerDifferential Module ExteriorAlgebra
open scoped nonZeroDivisors

theorem wedge_basis_ne {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (b : Basis (Fin 2) K M) : ι K (b 0) * ι K (b 1) ≠ 0 := by
  let f : ∀ i : ℕ, M [⋀^Fin i]→ₗ[K] K := fun i =>
    if h : i = 2 then h.symm ▸ b.det else 0
  have hf : f 2 = b.det := by simp [f]
  have h := liftAlternating_apply_ιMulti f (n := 2) b
  rw [hf, Basis.det_self, ιMulti_succ_apply, ιMulti_succ_apply,
    ιMulti_zero_apply, mul_one] at h
  change liftAlternating f (ι K (b 0) * ι K (b 1)) = 1 at h
  intro he
  rw [he, map_zero] at h
  exact zero_ne_one h

variable (B : Type*) [Field B]

/-- The polynomial algebra on the two affine coordinates. -/
abbrev Chart := MvPolynomial (Fin 2) B

/-- An algebraic closure of the function field of the base plane. -/
abbrev GeometricField := AlgebraicClosure (FractionRing (Chart B))

/-- The horizontal coordinate of the generic geometric point. -/
def horizontal : GeometricField B :=
  algebraMap (Chart B) (GeometricField B) (MvPolynomial.X 0)

/-- The coordinate of the pencil. -/
def pencil : GeometricField B :=
  algebraMap (Chart B) (GeometricField B) (MvPolynomial.X 1)

theorem polynomial_basis_ne {K : Type*} [Field K] [Algebra B K] [Algebra (Chart B) K]
    [IsScalarTower B (Chart B) K] [Algebra.FormallyEtale (Chart B) K] :
    wedgeBase B (algebraMap (Chart B) K (MvPolynomial.X 1))
      (algebraMap (Chart B) K (MvPolynomial.X 0)) ≠ 0 := by
  let b := ((mvPolynomialBasis B (Fin 2)).baseChange K).map
    (tensorKaehlerEquivOfFormallyEtale B (Chart B) K)
  have he (i : Fin 2) : b i = D B K (algebraMap (Chart B) K (MvPolynomial.X i)) := by
    unfold b
    rw [Basis.map_apply, Basis.baseChange_apply, mvPolynomialBasis_apply,
      tensorKaehlerEquivOfFormallyEtale_apply, mapBaseChange_tmul, one_smul, map_D]
  rw [wedgeBase_apply, ← he, ← he]
  exact wedge_basis_ne b

theorem geometric_wedge_ne [CharZero B] :
    wedgeBase B (pencil B) (horizontal B) ≠ 0 := by
  have : Algebra.FormallyEtale (Chart B) (FractionRing (Chart B)) :=
    Algebra.FormallyEtale.of_isLocalization (Chart B)⁰
  have : Algebra.FormallyEtale (FractionRing (Chart B)) (GeometricField B) :=
    Algebra.FormallyEtale.of_isSeparable _ _
  have := Algebra.FormallyEtale.comp (Chart B) (FractionRing (Chart B)) (GeometricField B)
  exact polynomial_basis_ne B (K := GeometricField B)

end TruthMines.OddRamifiedKugaSatake
