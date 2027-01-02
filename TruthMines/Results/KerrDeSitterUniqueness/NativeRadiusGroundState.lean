/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeGaugeVanishing
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-! # The genuine radius ground-state kernel

After eliminating the four Dirichlet boundary values of the radius
variation, its quotient by the positive background radius extends
smoothly through the corners. The weighted ground-state identity
then proves proportionality with the actual radius.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff BigOperators Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private def radialDividerCut (x:ℝ):ℝ:=
  Real.smoothTransition (x+1)*Real.smoothTransition (Real.pi+1-x)

private theorem radialDividerCut_smooth:ContDiff ℝ ∞ radialDividerCut:=by
  unfold radialDividerCut
  exact (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

private theorem radialDividerCut_one {x:ℝ}(hx:x∈Icc (0:ℝ) Real.pi):
    radialDividerCut x=1:=by
  unfold radialDividerCut
  rw [Real.smoothTransition.one_of_one_le (by linarith [hx.1]),
    Real.smoothTransition.one_of_one_le (by linarith [hx.2]),one_mul]

private theorem radialDividerCut_zero {x:ℝ}(hx:x≤ -1∨Real.pi+1≤x):
    radialDividerCut x=0:=by
  unfold radialDividerCut
  rcases hx with h|h
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith),zero_mul]
  · rw [show Real.smoothTransition (Real.pi+1-x)=0 from Real.smoothTransition.zero_of_nonpos (by linarith),mul_zero]

/-- A smooth ratio on the actual closed rectangle. The auxiliary
cutoff/subtraction only extends the factored variation beyond the
rectangle; it never changes its physical values. -/
theorem exists_nativeRadiusRatio (S:Space)(Q:GlobalTwist S)(L:RegularVariation)
    (hBoundary:∀y∈Icc (0:ℝ) Real.pi,L.v (0,y)=0∧L.v (Real.pi,y)=0):
    ∃h:OrbitPlane→ℝ,ContDiff ℝ ∞ h∧
      ∀p∈closedOrbitRect2,L.v p=(nativeRegularFields S Q).rho p*h p:=by
  let F:=nativeRegularFields S Q
  have b0:∀y∈Icc (0:ℝ) Real.pi,L.vRad (0,y)=0∧L.vRad (Real.pi,y)=0:=by
    have E(x:ℝ)(hx:x=0∨x=Real.pi):EqOn (fun y=>L.vRad (x,y)) (fun _=>0) (Ioo (0:ℝ) Real.pi):=by
      intro y hy
      have H:=hBoundary y (Ioo_subset_Icc_self hy)
      have Hz:L.v (x,y)=0:=by
        rcases hx with rfl|rfl
        · exact H.1
        · exact H.2
      exact (mul_eq_zero.mp Hz).resolve_left (Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2).ne'
    intro y hy
    have ext(x:ℝ)(hx:x=0∨x=Real.pi):L.vRad (x,y)=0:=by
      have H:=(E x hx).closure (L.vRad_smooth.comp (contDiff_const.prodMk contDiff_id)).continuous
        continuous_const
      rw [closure_Ioo Real.pi_pos.ne] at H
      exact H hy
    exact ⟨ext 0 (Or.inl rfl),ext Real.pi (Or.inr rfl)⟩
  let G:=fun p:OrbitPlane=>radialDividerCut p.1*
    (L.vRad p-((1-p.1/Real.pi)*L.vRad (0,p.2)+(p.1/Real.pi)*L.vRad (Real.pi,p.2)))
  have Gs:ContDiff ℝ ∞ G:=by
    unfold G
    exact (radialDividerCut_smooth.comp contDiff_fst).mul
      (L.vRad_smooth.sub
        (((contDiff_const.sub (contDiff_fst.div_const _)).mul
          (L.vRad_smooth.comp (contDiff_const.prodMk contDiff_snd))).add
          ((contDiff_fst.div_const _).mul (L.vRad_smooth.comp (contDiff_const.prodMk contDiff_snd)))))
  have G0(p:OrbitPlane)(hp:Real.sin p.1=0):G p=0:=by
    obtain ⟨n,hn⟩:=Real.sin_eq_zero_iff.mp hp
    by_cases n0:n=0
    · have h:p.1=0:=by simpa [n0] using hn.symm
      rw [show p=(0,p.2) from Prod.ext h rfl]
      simp [G]
    by_cases n1:n=1
    · have h:p.1=Real.pi:=by simpa [n1] using hn.symm
      rw [show p=(Real.pi,p.2) from Prod.ext h rfl]
      simp [G,Real.pi_ne_zero]
    have H:n≤ -1∨2≤n:=by omega
    have out:p.1≤ -1∨Real.pi+1≤p.1:=by
      rcases H with l|r
      · left
        rw [←hn]
        have hn':(n:ℝ)≤ -1:=by exact_mod_cast l
        nlinarith [Real.pi_gt_three,mul_nonneg (sub_nonneg.mpr hn') Real.pi_pos.le]
      · right
        rw [←hn]
        have hn':(2:ℝ)≤n:=by exact_mod_cast r
        nlinarith [Real.pi_gt_three,mul_nonneg (sub_nonneg.mpr hn') Real.pi_pos.le]
    unfold G
    rw [radialDividerCut_zero out,zero_mul]
  obtain ⟨B,Bs,Bf⟩:=smooth_divideX Gs G0
  let h:=fun p=>B p/Real.exp (F.r p)
  have hs:ContDiff ℝ ∞ h:=Bs.div (Real.contDiff_exp.comp F.r_smooth) (fun p=>Real.exp_ne_zero _)
  refine ⟨h,hs,fun p hp=>?_⟩
  have H:G p=L.vRad p:=by
    have bv:=b0 p.2 hp.2
    simp [G,radialDividerCut_one hp.1,bv.1,bv.2]
  have E:L.vRad p=Real.sin p.1*B p:=H.symm.trans (Bf p)
  unfold RegularVariation.v
  change Real.sin p.2*L.vRad p=F.rho p*h p
  rw [E]
  unfold RegularTrialFields.rho RegularTrialFields.H h
  field_simp [Real.exp_ne_zero _]

variable (μ:ℝ)

def radiusGreenFlux (ρ v:OrbitPlane→ℝ)(i:Fin 2)(p:OrbitPlane):ℝ:=
  ρ p*d μ i v p-v p*d μ i ρ p

theorem radiusGreenFlux_smooth {ρ v:OrbitPlane→ℝ}(rs:ContDiff ℝ ∞ ρ)(vs:ContDiff ℝ ∞ v)(i:Fin 2):
    ContDiff ℝ ∞ (radiusGreenFlux μ ρ v i):=
  (rs.mul (regularVariation_d_smooth μ i vs)).sub (vs.mul (regularVariation_d_smooth μ i rs))

theorem radiusGreen_div {ρ v:OrbitPlane→ℝ}(rs:ContDiff ℝ ∞ ρ)(vs:ContDiff ℝ ∞ v)(p:OrbitPlane):
    divergence μ (radiusGreenFlux μ ρ v) p=ρ p*laplacian μ v p-v p*laplacian μ ρ p:=by
  have H(i:Fin 2):
    d μ i (radiusGreenFlux μ ρ v i) p=ρ p*d μ i (d μ i v) p-v p*d μ i (d μ i ρ) p:=by
    unfold radiusGreenFlux
    have hr:=rs.differentiable (by simp) p
    have hv:=vs.differentiable (by simp) p
    have hrd: DifferentiableAt ℝ (d μ i ρ) p:=(regularVariation_d_smooth μ i rs).differentiable (by simp) p
    have hvd: DifferentiableAt ℝ (d μ i v) p:=(regularVariation_d_smooth μ i vs).differentiable (by simp) p
    rw [d_difference μ i (f:=fun q=>ρ q*d μ i v q) (g:=fun q=>v q*d μ i ρ q) (hr.mul hvd) (hv.mul hrd),
      d_product μ i (f:=ρ) (g:=d μ i v) hr hvd,d_product μ i (f:=v) (g:=d μ i ρ) hv hrd]
    ring
  unfold laplacian divergence
  simp only [Fin.sum_univ_two,H]
  ring

theorem radiusGreen_ratio {ρ v h:OrbitPlane→ℝ}(rs:ContDiff ℝ ∞ ρ)(hs:ContDiff ℝ ∞ h)
    {p:OrbitPlane}(hp:p∈Exterior)(E:∀q∈Exterior,v q=ρ q*h q)(i:Fin 2):
    radiusGreenFlux μ ρ v i p=ρ p^2*d μ i h p:=by
  have eq:v=ᶠ[𝓝 p] fun q=>ρ q*h q:=by
    filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp] with q hq
    exact E q hq
  unfold radiusGreenFlux
  rw [d_local_eq μ i eq,d_product μ i (rs.differentiable (by simp) p) (hs.differentiable (by simp) p),E p hp]
  ring

theorem radiusRatio_energy_div {ρ v h:OrbitPlane→ℝ}(rs:ContDiff ℝ ∞ ρ)(vs:ContDiff ℝ ∞ v)
    (hs:ContDiff ℝ ∞ h){p:OrbitPlane}(hp:p∈Exterior)
    (E:∀q∈Exterior,v q=ρ q*h q)(hdiv:divergence μ (radiusGreenFlux μ ρ v) p=0):
    divergence μ (fun i q=>h q*radiusGreenFlux μ ρ v i q) p=
      ρ p^2*(∑i,(d μ i h p)^2):=by
  have D(i:Fin 2):d μ i (fun q=>h q*radiusGreenFlux μ ρ v i q) p=
      ρ p^2*(d μ i h p)^2+h p*d μ i (radiusGreenFlux μ ρ v i) p:=by
    rw [d_product μ i (f:=h) (g:=radiusGreenFlux μ ρ v i) (hs.differentiable (by simp) p)
        ((radiusGreenFlux_smooth μ rs vs i).differentiable (by simp) p),
      radiusGreen_ratio μ rs hs hp E]
    ring
  unfold divergence at hdiv ⊢
  simp only [Fin.sum_univ_two,D] at *
  linear_combination h p*hdiv

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
