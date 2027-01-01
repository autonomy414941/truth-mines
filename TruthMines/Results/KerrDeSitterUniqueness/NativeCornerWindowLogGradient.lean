/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerWindowDensityBounds

/-! # The actual distance-weighted logarithmic density derivative -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory Function
open scoped Topology ContDiff ENNReal Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private theorem currentNorm_log_eq {f:OrbitPlane→ℝ}{z:OrbitPlane}
    (hf:DifferentiableAt ℝ f z)(hp:0<f z):
    currentNorm (fun i=>orbD i (fun w=>Real.log (f w))) z=
      (f z)⁻¹*currentNorm (fun i=>orbD i f) z:=by
  have D(i:Fin 2):orbD i (fun w=>Real.log (f w)) z=(f z)⁻¹*orbD i f z:=by
    unfold orbD
    rw [(hf.hasFDerivAt.log hp.ne').fderiv]
    rfl
  rw [currentNorm_eq,currentNorm_eq,Fin.sum_univ_two,Fin.sum_univ_two,D 0,D 1]
  rw [show ((f z)⁻¹*orbD 0 f z)^2+((f z)⁻¹*orbD 1 f z)^2=
    ((f z)⁻¹)^2*((orbD 0 f z)^2+(orbD 1 f z)^2) by ring,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs,abs_of_pos (inv_pos.mpr hp)]

/-- The true logarithmic density gradient is bounded after multiplication
by angular distance to the closer physical edge. No density-gradient
direction or nonvanishing-gradient hypothesis is used. -/
theorem nativeCornerMatchedWindow_logDensity_distance_bound {Λ r0 δ B d Mmax:ℝ}
    (hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)(hδ:0<δ)
    (hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax)(left north:Bool):
    ∃tmin≥2,∃C≥0,
      ∀(S:Space)(T:GlobalTwist S)(t:ℝ),
      tmin≤t → S.Λ=Λ → r0≤S.μ*Real.pi/2 →
      (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist S T north p|≤B) →
      nativePolarNormalization S T r0 δ B d≤Mmax →
      ∀s∈Icc (-1/2:ℝ) (1/2),∀θ∈Ioo (0:ℝ) (Real.pi/2),
      let p:OrbitPlane:=(t+s,θ)
      let f:=fun z=>Real.log (logCornerR S T left north r0 z)
      cornerAngularDistance θ*currentNorm (fun i=>orbD i f) p≤C:=by
  obtain ⟨tmin,htmin,c,hc,D,hD,H⟩:=nativeCornerMatchedWindow_density_distance_bound hΛ hr hry hrδ hδ hδπ hB hd hMmax left north
  refine ⟨tmin,htmin,D/c,by positivity,?_⟩
  intro S T t ht hS hrx hb hM s hs θ hθ p f
  let m:=nativeCornerRetainedReference S T left north r0 t
  let u:=logCornerMatchedR S T left north r0 m
  let R:=logCornerR S T left north r0
  let x:=cornerAngularDistance θ
  have hx:0<x:=lt_min hθ.1 (sub_pos.mpr hθ.2)
  obtain ⟨hlo,_,hgrad⟩:=H S T t ht hS hrx hb hM s hs θ ⟨hθ.1.le,hθ.2.le⟩
  change c*x≤u p at hlo
  have hu:0<u p:=(mul_pos hc hx).trans_le hlo
  have hRval:R p=Real.exp m*u p:=by
    unfold u logCornerMatchedR R
    field_simp [Real.exp_ne_zero]
  have hRpos:0<R p:=by rw [hRval];positivity
  have hNorm:=logCornerMatchedR_currentNorm_shift S T left north r0 m 0 p
  have E:logCornerMatchedR S T left north r0 0=R:=by
    funext z;unfold R logCornerMatchedR;simp
  rw [E,sub_zero] at hNorm
  have hEq:currentNorm (fun i=>orbD i f) p=(u p)⁻¹*currentNorm (fun i=>orbD i u) p:=by
    change currentNorm (fun i=>orbD i (fun z=>Real.log (R z))) p=_
    rw [currentNorm_log_eq ((logCornerR_smooth S T left north r0).differentiable (by simp) p) hRpos,
      hNorm]
    change (R p)⁻¹*(Real.exp m*currentNorm (fun i=>orbD i u) p) = _
    rw [hRval]
    change (Real.exp m*u p)⁻¹*(Real.exp m*currentNorm (fun i=>orbD i u) p)=_
    field_simp [Real.exp_ne_zero,hu.ne']
  have hdiv:x/u p≤1/c:=(div_le_div_iff₀ hu hc).2 (by simpa [mul_comm] using hlo)
  change x*currentNorm (fun i=>orbD i f) p≤D/c
  rw [hEq]
  calc
    _=(x/u p)*currentNorm (fun i=>orbD i u) p:=by ring
    _≤(1/c)*D:=mul_le_mul hdiv hgrad (norm_nonneg _) (by positivity)
    _=D/c:=by ring

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
