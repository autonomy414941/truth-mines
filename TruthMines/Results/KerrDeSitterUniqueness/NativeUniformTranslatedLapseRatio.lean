/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeActualAxialValueCover
public import TruthMines.Results.KerrDeSitterUniqueness.NativeTranslatedLapseHarnack
import Mathlib.Tactic

/-! The explicit axial caps required by the true translated belt
density comparison are now available uniformly. This is the actual
lapse ratio of the original spaces, including the two polar axes. -/
@[expose] public noncomputable section
set_option autoImplicit false
open Set
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

theorem fixedSpin_translated_lapse_ratio {Λ J A δ K:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2)(hK:0≤K):
    ∃margin>0,∃C≥1,∀(S:Space)(T:GlobalTwist S),
      S.Λ=Λ→T.J=J→S.horizonAreaLeft≤A→S.horizonAreaRight≤A→
      ∀t:ℝ,margin≤t-K→t+K+margin≤S.μ*Real.pi→
      ∀x∈Icc (t-K) (t+K),∀y∈Icc (0:ℝ) Real.pi,
        S.U (t/S.μ,Real.pi/2)/C≤S.U (x/S.μ,y)∧
        S.U (x/S.μ,y)≤C*S.U (t/S.μ,Real.pi/2):=by
  obtain ⟨M,hM,HM⟩:=fixedSpin_regularLogV_uniform_bound (A:=A) hΛ hJ hδ hδπ
  obtain ⟨margin,hmargin,C,hC,HC⟩:=fixedSpin_translated_lapse_ratio_of_axial_caps
    (A:=A) hΛ hJ hδ hδπ hK (m:=Real.exp (-M)) (M:=Real.exp M)
      (Real.exp_pos _) (Real.exp_le_exp.mpr (by linarith))
  refine ⟨margin,hmargin,C,hC,?_⟩
  intro S T hS hT hAl hAr t ht ht' x hx y hy
  refine HC S T hS hT hAl hAr t ht ht' ?_ x hx y hy
  intro z hz a ha
  have hp:(z/S.μ,a)∈Icc 0 Real.pi×ˢIcc 0 Real.pi:=
    ⟨⟨div_nonneg (by linarith [hz.1]) S.μ_pos.le,
      (div_le_iff₀ S.μ_pos).mpr (by linarith [hz.2])⟩,ha⟩
  have H:=abs_le.mp (HM S T hS hT hAl hAr _ hp)
  have H₁:=Real.exp_le_exp.mpr H.1
  have H₂:=Real.exp_le_exp.mpr H.2
  rw [regularLogV,Real.exp_log (vProfile_pos S _)] at H₁ H₂
  exact ⟨H₁,H₂⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
