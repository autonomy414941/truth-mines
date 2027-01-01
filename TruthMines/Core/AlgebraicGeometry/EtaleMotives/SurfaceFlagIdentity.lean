/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FlagOrderTransport
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalSurfaceTameReciprocity

/-! # The individual two-dimensional flag is the same in both indexings -/
@[expose] public noncomputable section
open WithZero IsLocalRing
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.SingularTame
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
variable {B : Type u} [CommRing B] [IsDomain B] [IsNoetherianRing B] [IsIntegrallyClosed B]
variable {F : Type v} [Field F] [Algebra B F] [IsFractionRing B F]

private theorem symbol_samePoint {q r : PrimeSpectrum B} (e : q = r)
    (hq : q.asIdeal.height = 1) (hr : r.asIdeal.height = 1) (x y : Fˣ) :
    Units.map (samePointResidue e).toMonoidHom (DivisorTame.symbol q hq x y) =
      DivisorTame.symbol r hr x y := by
  subst r; rfl

variable (q : PrimeSpectrum B) (m : MaximalSpectrum (B ⧸ q.asIdeal))

/-- The symbol calculated on a prime curve before localizing at its closed
point maps to the signed local surface symbol, on the identical functions. -/
theorem flag_symbol (hq : q.asIdeal.height = 1) (x y : Fˣ) :
    let P := (⟨(closedPointsOn q.asIdeal m).1.asIdeal, inferInstance⟩ : PrimeSpectrum B)
    letI : Algebra (flagSurface q m) F := DivisorTame.fieldAlgebra (F := F) P
    letI : IsFractionRing (flagSurface q m) F := DivisorTame.tameFraction (F := F) P
    letI : IsNoetherianRing (flagSurface q m) := IsLocalization.isNoetherianRing P.asIdeal.primeCompl _ inferInstance
    letI : IsIntegrallyClosed (flagSurface q m) := isIntegrallyClosed_of_isLocalization _ _ P.asIdeal.primeCompl_le_nonZeroDivisors
    Units.map (curveResidueEquiv q m).toMonoidHom (DivisorTame.symbol q hq x y) =
      DivisorTame.symbol (onLocalSurface q m) ((onLocalSurface_height q m).trans hq) x y := by
  let P := (⟨(closedPointsOn q.asIdeal m).1.asIdeal, inferInstance⟩ : PrimeSpectrum B)
  let r := onLocalSurface q m
  letI : Algebra (flagSurface q m) F := DivisorTame.fieldAlgebra (F := F) P
  letI : IsFractionRing (flagSurface q m) F := DivisorTame.tameFraction (F := F) P
  letI : IsScalarTower B (flagSurface q m) F := DivisorTame.tameTower (F := F) P
  letI : IsNoetherianRing (flagSurface q m) := IsLocalization.isNoetherianRing P.asIdeal.primeCompl _ inferInstance
  letI : IsIntegrallyClosed (flagSurface q m) := isIntegrallyClosed_of_isLocalization _ _ P.asIdeal.primeCompl_le_nonZeroDivisors
  have hr := (onLocalSurface_height q m).trans hq
  have eq := (onLocalSurface_under q m).symm
  have hqr := (IsLocalization.height_under P.asIdeal.primeCompl r.asIdeal).trans hr
  change Units.map (DivisorTame.localizationResidueEquiv P.asIdeal.primeCompl r).toMonoidHom
    (Units.map (samePointResidue eq).toMonoidHom (DivisorTame.symbol q hq x y)) = _
  rw [symbol_samePoint eq hq hqr x y]
  exact DivisorTame.localization_symbol P.asIdeal.primeCompl r hr x y

variable {A : Type u} [CommRing A] [IsDomain A] [IsNoetherianRing A]
  [Algebra A B] [Module.Finite A B] [FaithfulSMul A B] [IsLocalRing A]

/-- The contribution of one closed point of a normalized prime component
is the normal-surface flag term, with no degree weight hidden in the equality. -/
theorem branchFlag_eq_local (hd : ringKrullDim A = 2) (p : PrimeSpectrum A) (hp : p.asIdeal.height = 1)
    (w : p.asIdeal.primesOver B) (m : MaximalSpectrum (B ⧸ w.1))
    (hl : w.1 < (closedPointsOn w.1 m).1.asIdeal) (x y : Fˣ) :
    let q : PrimeSpectrum B := ⟨w.1,w.property.1⟩
    let P := (⟨(closedPointsOn w.1 m).1.asIdeal, inferInstance⟩ : PrimeSpectrum B)
    letI := Ideal.primesOver.liesOver p.asIdeal w
    letI := surfacePrimeQuotient_krullDimLE hd p hp
    letI : IsLocalRing (A ⧸ p.asIdeal) := IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
    letI : Algebra (flagSurface q m) F := DivisorTame.fieldAlgebra (F := F) P
    letI : IsFractionRing (flagSurface q m) F := DivisorTame.tameFraction (F := F) P
    letI : IsNoetherianRing (flagSurface q m) := IsLocalization.isNoetherianRing P.asIdeal.primeCompl _ inferInstance
    letI : IsIntegrallyClosed (flagSurface q m) := isIntegrallyClosed_of_isLocalization _ _ P.asIdeal.primeCompl_le_nonZeroDivisors
    WithZero.log (ChowPush.branchOrder (R := A ⧸ p.asIdeal) m
      ((FractionRing.algEquiv (B ⧸ w.1) q.asIdeal.ResidueField).symm (DivisorTame.symbol q (branchHeight p hp w) x y))) =
      DivisorTame.flagTerm (onLocalSurface q m) (localSurfaceDimension p hd w hp _ hl) x y := by
  let q : PrimeSpectrum B := ⟨w.1,w.property.1⟩
  let P := (⟨(closedPointsOn w.1 m).1.asIdeal, inferInstance⟩ : PrimeSpectrum B)
  let r := onLocalSurface q m
  letI := Ideal.primesOver.liesOver p.asIdeal w
  letI := surfacePrimeQuotient_krullDimLE hd p hp
  letI : IsLocalRing (A ⧸ p.asIdeal) := IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  letI : Algebra (flagSurface q m) F := DivisorTame.fieldAlgebra (F := F) P
  letI : IsFractionRing (flagSurface q m) F := DivisorTame.tameFraction (F := F) P
  letI : IsNoetherianRing (flagSurface q m) := IsLocalization.isNoetherianRing P.asIdeal.primeCompl _ inferInstance
  letI : IsIntegrallyClosed (flagSurface q m) := isIntegrallyClosed_of_isLocalization _ _ P.asIdeal.primeCompl_le_nonZeroDivisors
  have hs := localSurfaceDimension p hd w hp (closedPointsOn w.1 m).1 hl
  have hq := branchHeight p hp w
  have hr := (onLocalSurface_height q m).trans hq
  letI := ChowPush.branchDim (R := A ⧸ p.asIdeal) m
  letI := surfacePrimeQuotient_krullDimLE hs r hr
  let z := DivisorTame.symbol q hq x y
  have he := flagCurve_order q m (z : q.asIdeal.ResidueField)
  have hv := flag_symbol q m hq x y
  change _ = DivisorTame.flagTerm r hs x y
  rw [DivisorTame.flagTerm, dif_pos hr]
  change _ = WithZero.log (Ring.ordFrac (flagCurve q m) ((DivisorTame.symbol r hr x y) : r.asIdeal.ResidueField))
  rw [← hv]
  exact congrArg WithZero.log he.symm

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.SingularTame
