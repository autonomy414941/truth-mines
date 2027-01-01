module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.LocalizedDiagonal
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.ScalarKoszul
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.CovectorResolution

/-!
# The actual localized polynomial covector

The scalar extension of the polynomial diagonal resolution has the
ordinary Koszul form over the localization of the new enveloping
algebra. Its augmentation is the localized multiplication map.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped TensorProduct ChangeOfRings
open TruthMines.Core.AlgebraicGeometry.Hodge.PolynomialHKR.Koszul

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild

universe u

variable (R : Type u) [CommRing R] (m : ℕ)
  (B : Type u) [CommRing B] [Algebra R B]
  [Algebra (PolynomialHKR.Poly R m) B]
  [IsScalarTower R (PolynomialHKR.Poly R m) B]

/-- The actual images of the polynomial differences in the localized envelope. -/
def localizedChartCovector (t : Envelope R B) : (Fin m → Localization.Away t) →ₗ[Localization.Away t]
    Localization.Away t :=
  coordinateCovector (fun i => localizedEnvelopeMap R (PolynomialHKR.Poly R m) B t
    (PolynomialHKR.difference R m i))

variable [hEt : Algebra.Etale (PolynomialHKR.Poly R m) B]
  (t : Envelope R B)
  (h : letI : Algebra (Envelope (PolynomialHKR.Poly R m) B) B :=
        diagonalAlgebra (PolynomialHKR.Poly R m) B
       IsLocalization.Away (balance R (PolynomialHKR.Poly R m) B t) B)

/-- The native localized polynomial resolution is genuinely the Koszul
complex on the displayed differences over the new coefficient ring. -/
def localizedChartKoszulIso :
    (localizedChartResolution R m B t h).complex ≅
      covectorComplex (localizedChartCovector R m B t) := by
  let A := PolynomialHKR.Poly R m
  let S := PolynomialHKR.Envelope R m
  let U := Localization.Away t
  let f := localizedEnvelopeMap R A B t
  letI aS : Algebra A S := inferInstance
  letI sU : Algebra S U := f.toAlgebra
  letI aU : Algebra A U := (f.comp (algebraMap A S)).toAlgebra
  let hT : @IsScalarTower A S U aS.toSMul sU.toSMul aU.toSMul :=
    @IsScalarTower.of_algebraMap_eq' A S U _ _ _ aS sU aU rfl
  exact @extendCoordinateComplex A S U (Fin m) _ _ _ aS sU aU hT _ _
    (PolynomialHKR.difference R m)

include hEt h in
/-- The localized Koszul complex is positively exact. -/
theorem exact_localizedChartCovector (n : ℕ) :
    Function.Exact (contract (localizedChartCovector R m B t) (n + 1))
      (contract (localizedChartCovector R m B t) n) := by
  let P := localizedChartResolution R m B t h
  let K := covectorComplex (localizedChartCovector R m B t)
  let e := localizedChartKoszulIso R m B t h
  have hp : P.complex.ExactAt (n + 1) := by
    rw [HomologicalComplex.exactAt_iff' _ (n + 2) (n + 1) n (by simp) (by simp)]
    exact P.exact_succ n
  have he := hp.of_iso e
  change K.ExactAt (n + 1) at he
  rw [HomologicalComplex.exactAt_iff' _ (n + 2) (n + 1) n (by simp) (by simp),
    ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at he
  change Function.Exact (K.d ((n + 1) + 1) (n + 1)) (K.d (n + 1) n) at he
  dsimp only [K] at he
  rw [covectorComplex_d, covectorComplex_d] at he
  exact he

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild
