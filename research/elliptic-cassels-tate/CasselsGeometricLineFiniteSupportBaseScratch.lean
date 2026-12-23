import CasselsGeometricLineFiniteSupportScratch

set_option autoImplicit false
noncomputable section

namespace CasselsGeometricLineFiniteSupportBaseScratch

open TruthMines.Core.NumberTheory.Arith
open WeierstrassCurve Affine CategoryTheory Rep groupCohomology MulAction Filter
open CasselsWeierstrassCompletionTwistScratch CasselsWeierstrassRestrictedTwistScratch
open CasselsGeometricLocalResidualScratch CasselsActualCompletionLineClassScratch
open CasselsCompletionScalarInflationScratch CasselsGeometricLineFiniteSupportScratch

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable [Algebra K L] [IsGalois K L]
variable (W : WeierstrassCurve.Affine K) [W.IsElliptic]
local notation "G" => Gal(L/K)

section Places

variable (w : FinPlace L)
local notation "P" => Place.fin w

attribute [local instance] completionAlg

def LocalLineRelativeVanishes (a : PointCocycle W (MonoidHom.id G))
    (f : cocycles₂ (twistUnitRep W (MonoidHom.id G) a)) : Prop :=
  ∀ z : placeScalarSource (K := K) (w := P),
    ((groupCohomology.functor ℤ (stabilizer G P) 2).map
      (scalarCoefficient W (completionAutHom P) (localCocycle W a P))) z =
      H2π _ (completionLineCocycle W P a f) → z = 0

theorem LocalLineVanishes.relative_zero (a : PointCocycle W (MonoidHom.id G))
    (f : cocycles₂ (twistUnitRep W (MonoidHom.id G) a))
    (h : LocalLineVanishes W w a f) : LocalLineRelativeVanishes W w a f := by
  intro z hz
  let m : (P).comap (algebraMap K L) = Place.fin (w.comap (algebraMap K L)) :=
    FinPlace.over (i := algebraMap K L) (w := w) rfl
  let j := completionAbsoluteInflation m
  have hz₀ : j z = 0 := h z hz
  exact (completionAbsoluteInflation_injective m) (hz₀.trans (map_zero j).symm)

end Places

/-- The class is already zero as a relative class above all but
finitely many base finite places, for every selection of an upper
place. Thus every normalized local evaluation has finite support. -/
theorem geometric_line_eventually_base_relative_zero
    (a : PointCocycle W (MonoidHom.id G))
    (f : cocycles₂ (twistUnitRep W (MonoidHom.id G) a)) :
    ∀ᶠ v : FinPlace K in cofinite, ∀ w : FinPlace.Above (algebraMap K L) v,
      LocalLineRelativeVanishes W w.val a f := by
  have h : ∀ᶠ w : FinPlace L in cofinite, LocalLineRelativeVanishes W w a f :=
    (geometric_line_eventually_absolute_zero W a f).mono
      (fun w h => LocalLineVanishes.relative_zero W w a f h)
  exact FinPlace.eventually_above (i := algebraMap K L) h

#print axioms geometric_line_eventually_base_relative_zero

end CasselsGeometricLineFiniteSupportBaseScratch
