/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.B1GlobalEndgame
public import TruthMines.Results.KerrDeSitterUniqueness.NativeTranslationStrict
import Mathlib.Tactic

/-! # Equal-area classification and off-family horizon ordering

The area argument uses the actual native twist. Its derivative agrees
with the twist in every package produced by the Ricci reduction, so
the exact type-D classification, rather than a new model predicate,
applies in the equal-area sector.
-/

@[expose] public noncomputable section
open Set
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular

namespace TruthMines.Results.KerrDeSitterUniqueness

theorem package_nativeTwist_dx (S:Space)(P:ReducedConformalRouthianPackage S)
    (Q:GlobalTwist S){p:OrbitPlane}(hp:p∈Exterior):
    dxConformal P.Y p=dxConformal Q.Y p:=by
  have h:=P.twist_dx p hp
  have hQ:=twist_dx_eq S Q hp
  change dxConformal Q.Y p=S.μ*(S.V p^3/S.U p)*dyConformal S.drag p at hQ
  calc
    dxConformal P.Y p=S.μ*(S.μ⁻¹*dxConformal P.Y p):=by field_simp [S.μ_pos.ne']
    _=S.μ*((S.V p^3/S.U p)*dyConformal S.drag p):=by rw [h]
    _=dxConformal Q.Y p:=by rw [hQ]; ring

theorem model_of_equal_horizon_areas (S:Space)
    (h:S.horizonAreaLeft=S.horizonAreaRight):IsModel S:=by
  obtain ⟨P⟩:=ricci_to_reducedConformalRouthianPackage S
  obtain ⟨Q⟩:=globalTwist_exists S
  have e:∀p∈Exterior,dxConformal S.V p=0∧dxConformal S.a p=0∧dxConformal Q.Y p=0:=by
    by_contra hn
    rcases BulkVariation.nativeTranslation_strict_area_order S Q hn with L|R
    · exact (ne_of_lt L.1) h
    · exact (ne_of_lt R.1) h.symm
  apply model_of_longitudinal_independence S P
  intro p hp
  rw [package_nativeTwist_dx S P Q hp]
  exact e p hp

theorem nonmodel_strict_area_order (S:Space)(h:¬IsModel S):
    (S.horizonAreaLeft<S.horizonAreaRight∧horizonGraphIndex S Real.pi (fun _=>1)<0)∨
      (S.horizonAreaRight<S.horizonAreaLeft∧horizonGraphIndex S 0 (fun _=>1)<0):=by
  obtain ⟨P⟩:=ricci_to_reducedConformalRouthianPackage S
  obtain ⟨Q⟩:=globalTwist_exists S
  apply BulkVariation.nativeTranslation_strict_area_order S Q
  intro H
  apply h
  apply model_of_longitudinal_independence S P
  intro p hp
  rw [package_nativeTwist_dx S P Q hp]
  exact H p hp

theorem nonmodel_smaller_lt_larger (S:Space)(h:¬IsModel S):
    smallerArea S<largerArea S:=by
  rcases nonmodel_strict_area_order S h with L|R
  · simpa [smallerArea,largerArea,min_eq_left L.1.le,max_eq_right L.1.le] using L.1
  · simpa [smallerArea,largerArea,min_eq_right R.1.le,max_eq_left R.1.le] using R.1

end TruthMines.Results.KerrDeSitterUniqueness
