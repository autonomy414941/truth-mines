/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.DiscreteTameSymbol
public import TruthMines.Core.Geometry.EtaleMotives.LocalOrderTransport

/-! # Transport of the signed DVR boundary, including the residue-field identification -/
@[expose] public noncomputable section
open IsLocalRing
namespace TruthMines.Core.Geometry.EtaleMotives.DiscreteTame

variable {R S K : Type*} [CommRing R] [CommRing S] [IsDomain R] [IsDomain S]
  [IsDiscreteValuationRing R] [IsDiscreteValuationRing S] [Field K]
  [Algebra R K] [IsFractionRing R K] [Algebra S K] [IsFractionRing S K]

/-- Changing the local-ring model inside a common fraction field transports
the actual tame value by the induced residue-field isomorphism. -/
theorem map_symbol_equiv (e : R ≃+* S)
    (he : ∀ a : R, algebraMap R K a = algebraMap S K (e a)) (x y : Kˣ) :
    Units.map (ResidueField.mapEquiv e).toMonoidHom (symbol R x y) = symbol S x y := by
  have ho (z : Kˣ) : order S z = order R z :=
    congrArg WithZero.log (order_fraction_map e (RingHom.id K) he (z : K))
  have hc : crossPower S x y = crossPower R x y := by simp only [crossPower, ho]
  let u := localUnit R (crossPower R x y) (order_crossPower R x y)
  let v := localUnit S (crossPower S x y) (order_crossPower S x y)
  have huv : Units.map e.toMonoidHom u = v := by
    apply Units.ext
    apply IsFractionRing.injective S K
    change algebraMap S K (e (u : R)) = algebraMap S K (v : S)
    rw [← he]
    exact ((congrArg Units.val (localUnit_map R (crossPower R x y) _)).trans
      ((congrArg Units.val hc).symm.trans (congrArg Units.val (localUnit_map S (crossPower S x y) _)).symm))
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
    (-1) ^ (order S x * order S y) * Units.map (residue S).toMonoidHom v
  rw [map_mul, map_zpow, hsign, hres, ho x, ho y]

end TruthMines.Core.Geometry.EtaleMotives.DiscreteTame
