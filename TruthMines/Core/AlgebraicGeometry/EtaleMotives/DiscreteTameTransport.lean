/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.DiscreteTameSymbol
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.LocalOrderTransport

/-! # Transport of the signed DVR boundary, including the residue-field identification -/
@[expose] public noncomputable section
open IsLocalRing
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.DiscreteTame

variable {R S K : Type*} [CommRing R] [CommRing S] [IsDomain R] [IsDomain S]
  [IsDiscreteValuationRing R] [IsDiscreteValuationRing S] [Field K]
  [Algebra R K] [IsFractionRing R K] [Algebra S K] [IsFractionRing S K]

/-- Change both the DVR and its fraction-field model compatibly. This identifies
the signed residue itself, including the residue-field map on its unit part. -/
theorem map_symbol_models {L : Type*} [Field L] [Algebra S L] [IsFractionRing S L]
    (e : R ≃+* S) (j : K →+* L)
    (he : ∀ a : R, j (algebraMap R K a) = algebraMap S L (e a)) (x y : Kˣ) :
    Units.map (ResidueField.mapEquiv e).toMonoidHom (symbol R x y) =
      symbol S (Units.map j.toMonoidHom x) (Units.map j.toMonoidHom y) := by
  let J := Units.map j.toMonoidHom
  have ho (z : Kˣ) : order S (J z) = order R z :=
    congrArg WithZero.log (order_fraction_map e j he (z : K))
  have hc : crossPower S (J x) (J y) = J (crossPower R x y) := by
    simp only [crossPower,ho,map_div,map_zpow]
  let u := localUnit R (crossPower R x y) (order_crossPower R x y)
  let v := localUnit S (crossPower S (J x) (J y)) (order_crossPower S _ _)
  have huv : Units.map e.toMonoidHom u = v := by
    apply Units.ext
    apply IsFractionRing.injective S L
    change algebraMap S L (e (u : R)) = algebraMap S L (v : S)
    rw [← he]
    have hu : algebraMap R K (u : R) = (crossPower R x y : Kˣ) :=
      congrArg Units.val (localUnit_map R (crossPower R x y) _)
    have hv : algebraMap S L (v : S) = (crossPower S (J x) (J y) : Lˣ) :=
      congrArg Units.val (localUnit_map S (crossPower S (J x) (J y)) _)
    rw [hu, hv,hc]
    rfl
  have hres : Units.map (ResidueField.mapEquiv e).toMonoidHom (Units.map (residue R).toMonoidHom u) =
      Units.map (residue S).toMonoidHom v := by
    rw [← huv]
    apply Units.ext
    exact ResidueField.map_residue (e : R →+* S) (u : R)
  have hsign : Units.map (ResidueField.mapEquiv e).toMonoidHom (-1 : (ResidueField R)ˣ) = -1 := by
    apply Units.ext
    simp
  change Units.map (ResidueField.mapEquiv e).toMonoidHom
    ((-1) ^ (order R x * order R y) * Units.map (residue R).toMonoidHom u) =
    (-1) ^ (order S (J x) * order S (J y)) * Units.map (residue S).toMonoidHom v
  rw [map_mul, map_zpow, hsign, hres, ho x, ho y]

/-- The common fraction-field case. -/
theorem map_symbol_equiv (e : R ≃+* S)
    (he : ∀ a : R, algebraMap R K a = algebraMap S K (e a)) (x y : Kˣ) :
    Units.map (ResidueField.mapEquiv e).toMonoidHom (symbol R x y) = symbol S x y := by
  simpa using (map_symbol_models e (RingHom.id K) he x y)

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.DiscreteTame
