import CasselsCompletionScalarUnitVanishingScratch
import CasselsScalarPreimageUnitRepresentativeScratch

set_option autoImplicit false
noncomputable section

namespace CasselsCompletionScalarPreimageVanishingScratch

open TruthMines.Core.NumberTheory.Arith
open WeierstrassCurve Affine CategoryTheory Rep groupCohomology MulAction
open CasselsWeierstrassCompletionTwistScratch CasselsGeometricLocalResidualScratch
open CasselsWeierstrassRestrictedTwistScratch CasselsCompletionScalarInflationScratch
open CasselsCompletionScalarUnitVanishingScratch CasselsScalarPreimageUnitRepresentativeScratch
open CasselsUnitInflationScratch CasselsResidualValuationCoboundaryScratch

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable [Algebra K L] [IsGalois K L]
variable (w : FinPlace L) (W : WeierstrassCurve.Affine K) [W.IsElliptic]

local notation "P" => Place.fin w
local notation "F" => Place.Completion (Place.fin w)
local notation "v" => FinPlace.comap (algebraMap K L) w
local notation "B" => Place.Completion (Place.fin v)

private abbrev over : (P).comap (algebraMap K L) = Place.fin v :=
  FinPlace.over (i := algebraMap K L) (w := w) rfl

attribute [local instance] completionAlg

private abbrev D := stabilizer Gal(L/K) P
private abbrev S := scalarUnitRep (completionAutHom (K := K) P)

private theorem scalarOrder_action (s : D (K := K) w) (x : S (K := K) w) :
    w.ord (show Additive Fˣ from (S (K := K) w).ρ s x).toMul =
      w.ord (show Additive Fˣ from x).toMul := by
  let h := over (K := K) w
  letI := Place.mapAlgebra (algebraMap K L) h
  let e := Place.stabilizerEquiv h
  let a : Fˣ := (show Additive Fˣ from x).toMul
  have hA : (show Additive Fˣ from (S (K := K) w).ρ s x).toMul =
      MAction.field B F (e s) a := by
    apply Units.ext
    change completionAutHom P s a.val = e s a.val
    exact (Place.stabilizerEquiv_apply h s a.val).symm
  rw [hA]
  exact ord_galois_action h (e s) a

/-- The value-zero criterion for a genuine geometric scalar
preimage at an unramified completion; the underlying class and its
inflation are the true arithmetic types. -/
theorem completionAbsoluteInflation_zero_of_rational_units
    (he : w.relE (algebraMap K L) = 1)
    (a : PointCocycle W (completionAutHom (K := K) P))
    (μ : twistUnitRep W (completionAutHom (K := K) P) a →+ ℤ)
    (hconst : ∀ x : S (K := K) w, μ (scalarCoefficient W (completionAutHom P) a |>.hom x) =
      w.ord (show Additive Fˣ from x).toMul)
    (hμ : ∀ s x, μ ((twistUnitRep W (completionAutHom P) a).ρ s x) = μ x)
    (f : cocycles₂ (twistUnitRep W (completionAutHom P) a)) (hf : ∀ s t, μ (f (s,t)) = 0)
    (z : H2 (S (K := K) w))
    (hz : ((groupCohomology.functor ℤ (D (K := K) w) 2).map
      (scalarCoefficient W (completionAutHom P) a)) z = H2π _ f) :
    completionAbsoluteInflation (over (K := K) w) z = 0 := by
  let A := S (K := K) w
  let i := scalarCoefficient W (completionAutHom (K := K) P) a
  let ν : A →+ ℤ := w.ordHom.toAdditive
  let j : ℤ →+ A :=
    { toFun := fun n => Additive.ofMul (w.uniformizer ^ n)
      map_zero' := by change Additive.ofMul (w.uniformizer ^ (0 : ℤ)) = _; rw [zpow_zero]; rfl
      map_add' := fun n m => congrArg Additive.ofMul (zpow_add w.uniformizer n m) }
  have hj (n : ℤ) : ν (j n) = n := by
    change w.ord (w.uniformizer ^ n) = n
    rw [FinPlace.ord_zpow,FinPlace.ord_uniformizer,mul_one]
  have hν (s : D (K := K) w) (x : A) : ν (A.ρ s x) = ν x := scalarOrder_action w s x
  have hzi : groupCohomology.map (MonoidHom.id (D (K := K) w)) i 2 z = H2π _ f := hz
  obtain ⟨zz,hh,hv⟩ := exists_unit_representative_of_rational_preimage i ν μ j hj hconst hν hμ f hf z hzi
  rw [← hh]
  exact completionAbsoluteInflation_unit_zero w he zz hv

#print axioms completionAbsoluteInflation_zero_of_rational_units

end CasselsCompletionScalarPreimageVanishingScratch
