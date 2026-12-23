import CasselsFiniteCompletionTwistVerticalScratch
import CasselsCompletionScalarPreimageVanishingScratch

set_option autoImplicit false
noncomputable section

namespace CasselsGoodCompletionLineClassVanishingScratch

open TruthMines.Core.NumberTheory.Arith
open WeierstrassCurve Affine CategoryTheory Rep groupCohomology MulAction
open CasselsWeierstrassCompletionTwistScratch CasselsGeometricLocalResidualScratch
open CasselsWeierstrassRestrictedTwistScratch CasselsCompletionScalarInflationScratch
open CasselsFiniteCompletionVerticalOrderScratch CasselsFiniteCompletionTwistVerticalScratch
open CasselsIntegralCompletionModelScratch CasselsIntegralCompletionPointScratch
open CasselsCompletionScalarPreimageVanishingScratch

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable [Algebra K L] [IsGalois K L]
variable (w : FinPlace L) (W : WeierstrassCurve.Affine K) [W.IsElliptic]

local notation "P" => Place.fin w
local notation "F" => Place.Completion (Place.fin w)
local notation "v" => FinPlace.comap (algebraMap K L) w

attribute [local instance] completionAlg

private abbrev over : (P).comap (algebraMap K L) = Place.fin v :=
  FinPlace.over (i := algebraMap K L) (w := w) rfl

local notation "V" => WeierstrassCurve.baseChange W F
local notation "LF" => Affine.FunctionField V
local notation "A" => scalarUnitRep (completionAutHom (K := K) P)
local notation "D" => stabilizer Gal(L/K) P

set_option maxHeartbeats 95000 in
/-- The absolute class of the genuine scalar preimage is zero at
an unramified good place where the given finite rational values
are vertical units and the actual translating points are integral. -/
theorem goodCompletion_line_preimage_vanishes
    (hI : IntegralCoefficients V) (hΔ : ‖(V).Δ‖ = 1) (he : w.relE (algebraMap K L) = 1)
    (a : PointCocycle W (completionAutHom (K := K) P))
    (ha : ∀ s, IntegralPoint V (-a.toFun s))
    (f : cocycles₂ (twistUnitRep W (completionAutHom P) a))
    (hf : ∀ s t, completionVerticalValue w W hI he
      (show Additive LFˣ from f (s,t)).toMul.val = 1)
    (z : H2 A)
    (hz : ((groupCohomology.functor ℤ D 2).map
      (scalarCoefficient W (completionAutHom P) a)) z = H2π _ f) :
    completionAbsoluteInflation (over (K := K) w) z = 0 := by
  let B := twistUnitRep W (completionAutHom (K := K) P) a
  let Vν := completionVerticalValue w W hI he
  let μ : B →+ ℤ := additiveOrder Vν
  have hc (x : A) : μ ((scalarCoefficient W (completionAutHom P) a).hom x) =
      w.ord (show Additive Fˣ from x).toMul := by
    change -WithZero.log (Vν (algebraMap F LF (show Additive Fˣ from x).toMul.val)) = _
    exact (congrArg (fun a => -WithZero.log a)
      (completionVerticalValue_scalar w W hI he (show Additive Fˣ from x).toMul)).trans
      (by rw [WithZero.log_exp,neg_neg])
  have hm (s : D) (x : B) : μ (B.ρ s x) = μ x := by
    change -WithZero.log (Vν (twistMap W (completionAutHom P) a s
      (show Additive LFˣ from x).toMul.val)) = _
    exact congrArg (fun a => -WithZero.log a)
      (completionVerticalValue_twist w W hI hΔ he a s (ha s) (show Additive LFˣ from x).toMul)
  have hv (s t : D) : μ (f (s,t)) = 0 := by
    change -WithZero.log (Vν (show Additive LFˣ from f (s,t)).toMul.val) = 0
    exact (congrArg (fun a => -WithZero.log a) (hf s t)).trans (by rw [WithZero.log_one,neg_zero])
  exact completionAbsoluteInflation_zero_of_rational_units w W he a μ hc hm f hv z hz

#print axioms goodCompletion_line_preimage_vanishes

end CasselsGoodCompletionLineClassVanishingScratch
