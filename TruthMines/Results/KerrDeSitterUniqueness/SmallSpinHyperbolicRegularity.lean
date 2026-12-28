/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.UltracoldHyperbolicSupport
public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.GeodesicSmooth
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Tactic

/-! Identify the ultracold supporting displacement with the
previously established smooth canonical hyperbolic logarithm. This
reuses the prior endpoint regularity also at equal points. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Real
open scoped ContDiff Topology
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Routhian.Radial
namespace TruthMines.Results.KerrDeSitterUniqueness.UltracoldComparison.Hyperbolic

theorem length_eq_gamma {z v:ℝ}(hz:0<z) :
    lengthFactor (hc z v) = gamma (radius z v) := by
  let C:=hc z v
  let R:=radius z v
  have hc0:1≤C:=hc_ge_one hz
  obtain ⟨hC,hF⟩:=endpoint_factors hc0
  by_cases h:R=0
  · obtain ⟨e,f⟩:=coords_zero hz h
    have hc1:C=1:=by unfold C hc;rw [e,f];norm_num
    have he:squaredLength C=0:=by rw [hc1];simp [squaredLength,disk]
    rw [he] at hF
    have ho:oddFlow 0 1=1:=by norm_num [oddFlow,ec]
    rw [ho,mul_one] at hF
    change lengthFactor C=gamma R
    rw [h,gamma_zero,hF]
  let s:=sqrt (squaredLength C)
  have s0:0≤s:=sqrt_nonneg _
  have sq:s^2=squaredLength C:=sq_sqrt (squaredLength_nonneg hc0)
  have ce:cosh s=C:=by
    have e:=evenFlow_square s 1
    rw [sq,one_mul,hC] at e
    exact e.symm
  have a0:0≤arsinh R:=arsinh_nonneg_iff.mpr (sqrt_nonneg _)
  have se:s=arsinh R:=Real.cosh_injOn s0 a0 (ce.trans (hc_cosh hz).symm)
  have E:=oddFlow_square s 1
  rw [sq,one_mul,se,sinh_arsinh] at E
  have A:lengthFactor C * R=s:=by
    calc
      _=lengthFactor C*(arsinh R*oddFlow (squaredLength C) 1):=by rw [E]
      _=arsinh R*(lengthFactor C*oddFlow (squaredLength C) 1):=by ring
      _=s:=by rw [hF,mul_one,se]
  change lengthFactor C=gamma R
  rw [gamma_formula h,←se,←A]
  field_simp

theorem displacement_eq_radial {z v:ℝ}(hz:0<z) :
    ξa z v=rr z v ∧ ξb z v=bb z v:=by
  have E:hc z v=ch z v:=by unfold hc ch;ring
  have A:ha z v=qr z v:=by unfold ha qr;rw [E];ring
  have B:hb z v=qb z v:=rfl
  unfold ξa ξb rr bb
  rw [←length_eq_gamma hz,E,A,B]
  exact ⟨rfl,rfl⟩

theorem displacement_smoothAt {z v : ℝ×ℝ→ℝ} {p:ℝ×ℝ}
    (hz:ContDiffAt ℝ ∞ z p)(hv:ContDiffAt ℝ ∞ v p)(h0:0<z p) :
    ContDiffAt ℝ ∞ (fun q=>ξa (z q) (v q)) p ∧
      ContDiffAt ℝ ∞ (fun q=>ξb (z q) (v q)) p := by
  obtain ⟨_,ha,hb⟩:=frame_smooth hz hv h0
  have E:∀ᶠ q in 𝓝 p,0<z q:=hz.continuousAt.eventually (lt_mem_nhds h0)
  exact ⟨ha.congr_of_eventuallyEq (E.mono fun q hq=>(displacement_eq_radial hq).1),
    hb.congr_of_eventuallyEq (E.mono fun q hq=>(displacement_eq_radial hq).2)⟩

end TruthMines.Results.KerrDeSitterUniqueness.UltracoldComparison.Hyperbolic
