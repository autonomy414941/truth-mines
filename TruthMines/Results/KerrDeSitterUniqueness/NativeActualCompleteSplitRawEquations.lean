/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeActualCompleteSplitColdRadius
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.NativeSplitDiagonalRawEquations
import Mathlib.Tactic

/-! The actual raw split equations follow from the covariant scalar
and substatic equations of the same represented complete product.
The diagonal coefficient computation uses true derivatives of
the same metric and fields. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.ModelRealization
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

variable {η Λ J a0 A:ℝ}{H:ActualTranslatedCylinderOpenMinimumMeridian η Λ J a0 A}
variable {N:ActualTranslatedCylinderNativeMinimumFlow H}
local notation "I" => (Ioo (-1:ℝ) 1)
local notation "K₀" => (Icc (-1:ℝ) 1)
local notation "R₂" => H.minimum.splitR2
local notation "u" => N.completeLapse

theorem ActualCompleteSplitProfiles.raw_equations
    (D:ActualCompleteSplitProfiles N)(hη:0<η)(ha0:0≤a0):
    (∀z∈I,deriv (fun x=>D.α x^2*deriv D.Y x/D.f x) z=0)∧
    (∀z∈I,deriv (deriv D.α) z/D.α z=(deriv D.Y z)^2/(4*R₂^2*(D.f z)^2))∧
    (∀z∈I,(D.f z*deriv (deriv D.α) z+deriv D.f z*deriv D.α z/2)/D.α z=
      -deriv (deriv D.f) z/4-Λ*R₂/2)∧
    (∀z∈I,∀x:ℝ,R₂*(deriv (deriv u) x/u x)=
      (deriv D.Y z)^2*D.α z^2/(2*R₂^2*D.f z)-Λ*R₂*(D.α z^2)-
        deriv (fun y=>D.f y*deriv (fun t=>D.α t^2) y) z/2):=by
  let M:=H.minimum
  let Φ:=N.completeSpatialMap
  let g:=M.transverseSplitMetric
  let U:=transversePackedPull Φ (M.v 0)
  let V:=transversePackedPull Φ (translatedCylinderAxial M.v)
  let Yphys:=transversePackedPull Φ (translatedCylinderTwist J M.v)
  let ρ:=transversePackedPull Φ (translatedCylinderRho M.v)
  let P:=transversePackedPull Φ (translatedCylinderP M.v)
  let O:=I×ˢ(univ:Set ℝ)
  have Oo:IsOpen O:=isOpen_Ioo.prod isOpen_univ
  have hα:ContDiffOn ℝ ∞ D.α I:=fun z hz=>(D.smooth z (Ioo_subset_Icc_self hz)).1.contDiffWithinAt
  have hf:ContDiffOn ℝ ∞ D.f I:=fun z hz=>(D.smooth z (Ioo_subset_Icc_self hz)).2.1.contDiffWithinAt
  have hY:ContDiffOn ℝ ∞ D.Y I:=fun z hz=>(D.smooth z (Ioo_subset_Icc_self hz)).2.2.contDiffWithinAt
  have Apos:∀z∈I,0 < D.α z:=fun z hz=>D.α_positive z (Ioo_subset_Icc_self hz)
  have hg:EqOn g (splitDiagonalMetric R₂ D.α D.f) O:=D.metric
  have hU:EqOn U (fun w=>D.α w.1*u w.2) O:=D.lapse
  have hV:EqOn V (fun w=>Real.sqrt (R₂*D.f w.1)) O:=D.axial
  have eY:EqOn Yphys (fun w=>-D.Y w.1) O:=D.twist
  have eρ:EqOn ρ (fun w=>D.α w.1*Real.sqrt (R₂*D.f w.1)*u w.2) O:=by
    intro p hp
    change ρ p=D.α p.1*Real.sqrt (R₂*D.f p.1)*u p.2
    have E:ρ p=U p*V p:=D.density hp
    rw [E,hU hp,hV hp]
    ring
  have eP:EqOn P (fun w=>Real.log (Real.sqrt (R₂*D.f w.1))) O:=by
    intro p hp
    have E:P p=Real.log (V p):=D.log_axial hp
    rw [E,hV hp]
  have point(p:OrbitPlane)(hp:p∈O):
      deriv (fun x=>D.α x^2*deriv D.Y x/D.f x) p.1=0∧
      deriv (deriv D.α) p.1/D.α p.1=(deriv D.Y p.1)^2/(4*R₂^2*(D.f p.1)^2)∧
      (D.f p.1*deriv (deriv D.α) p.1+deriv D.f p.1*deriv D.α p.1/2)/D.α p.1=
        -deriv (deriv D.f) p.1/4-Λ*R₂/2∧
      R₂*(deriv (deriv u) p.2/u p.2)=
        (deriv D.Y p.1)^2*D.α p.1^2/(2*R₂^2*D.f p.1)-Λ*R₂*(D.α p.1^2)-
          deriv (fun y=>D.f y*deriv (fun t=>D.α t^2) y) p.1/2:=by
    obtain ⟨_,_,_,_,htwi,hlapse,hbase,hang⟩:=ActualCompleteSplitProfiles.equations N D hη ha0 hp
    exact splitDiagonal_raw_equations Oo (show O⊆I×ˢ(univ:Set ℝ) from subset_rfl)
      M.splitR2_pos hα hf D.u_smooth hY Apos D.f_positive D.u_positive hg hU hV eY eρ eP hp
      (hbase 0 0) hang hlapse htwi
  exact ⟨fun z hz=>(point (z,0) ⟨hz,mem_univ _⟩).1,
    fun z hz=>(point (z,0) ⟨hz,mem_univ _⟩).2.1,
    fun z hz=>(point (z,0) ⟨hz,mem_univ _⟩).2.2.1,
    fun z hz x=>(point (z,x) ⟨hz,mem_univ _⟩).2.2.2⟩

theorem ActualCompleteSplitProfiles.cold_radius
    (D:ActualCompleteSplitProfiles N)(K:FixedSpinAreaLevels Λ J)(hη:0<η)(ha0:0≤a0):
    R₂=K.c:=by
  obtain ⟨a,b,c,d⟩:=D.raw_equations hη ha0
  exact D.cold_radius_of_raw K a b c d

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
