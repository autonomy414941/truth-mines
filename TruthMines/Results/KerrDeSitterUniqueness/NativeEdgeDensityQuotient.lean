/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerScalarProductGeometry
import all TruthMines.Results.KerrDeSitterUniqueness.LocalDiskSemilinearInitial
import Mathlib.Tactic

/-! # Actual Hölder normal quotient at a signed edge

The integral of the actual normal derivative gives the normal
factorization across the closed edge, including at the zero coordinate.
Normal contraction preserves the Hölder bound. A stipulated sine
comparison on the positive half yields the actual coefficient bounds
there and at the edge by continuity. No edge elliptic regularity is
inferred.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff NNReal Interval
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- Contraction of the actual normal coordinate about the edge. -/
def edgeNormalScale (θ:ℝ)(z:E₂):E₂ :=
  microscopicEuclidean (z 0,θ*z 1)

/-- The true first-order normal coefficient, using an actual
integral along the normal segment rather than assigning a value to
a singular quotient. -/
def edgeDensityQuotient (f:E₂→ℝ)(z:E₂):ℝ :=
  ∫θ in (0:ℝ)..1,partialDeriv 1 f (edgeNormalScale θ z)

private theorem edgeNormalScale_mem {a b r:ℝ}{z:E₂}(hz:z∈cornerPackedRect a b (-r) r)
    {θ:ℝ}(hθ:θ∈Icc (0:ℝ) 1):
    edgeNormalScale θ z∈cornerPackedRect a b (-r) r:=by
  have h : |θ*z 1|≤r:=by
    rw [abs_mul,abs_of_nonneg hθ.1]
    exact (mul_le_mul_of_nonneg_right hθ.2 (abs_nonneg _)).trans
      (by simpa using (abs_le.mpr hz.2))
  exact ⟨hz.1,abs_le.mp h⟩

private theorem edgeNormalScale_dist_le {θ:ℝ}(hθ:θ∈Icc (0:ℝ) 1)(x y:E₂):
    dist (edgeNormalScale θ x) (edgeNormalScale θ y)≤dist x y:=by
  rw [dist_eq_norm,dist_eq_norm]
  have h : ‖edgeNormalScale θ x-edgeNormalScale θ y‖^2≤‖x-y‖^2:=by
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two,PiLp.sub_apply,Real.norm_eq_abs,sq_abs]
    change (x 0-y 0)^2+(θ*x 1-θ*y 1)^2≤(x 0-y 0)^2+(x 1-y 1)^2
    rw [show θ*x 1-θ*y 1=θ*(x 1-y 1) by ring,mul_pow]
    have H:θ^2*(x 1-y 1)^2≤1*(x 1-y 1)^2:=
      mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hθ.1 (sub_nonneg.mpr hθ.2)]) (sq_nonneg _)
    linarith
  nlinarith [norm_nonneg (edgeNormalScale θ x-edgeNormalScale θ y),norm_nonneg (x-y)]

private theorem edgeNormalScale_continuous (z:E₂):Continuous (fun θ:ℝ=>edgeNormalScale θ z):=
  microscopicEuclidean_smooth.continuous.comp
    (continuous_const.prodMk (continuous_id.mul continuous_const))

private theorem edgeNormalScale_hasDerivAt (z:E₂)(θ:ℝ):
    HasDerivAt (fun θ:ℝ=>edgeNormalScale θ z) (z 1 • stdBasis 1) θ:=by
  have hp : HasDerivAt (fun s:ℝ=>(z 0,s*z 1)) ((0:ℝ),z 1) θ:=
    (hasDerivAt_const θ (z 0)).prodMk (by simpa using (hasDerivAt_id θ).mul_const (z 1))
  have he:microscopicEuclideanCLM ((0:ℝ),z 1)=z 1 • stdBasis 1:=by
    ext i;fin_cases i <;> simp [microscopicEuclideanCLM,stdBasis]
  simpa only [edgeNormalScale,he,Function.comp_def,microscopicEuclideanCLM_apply] using
    (microscopicEuclideanCLM.hasFDerivAt.comp_hasDerivAt θ hp)

private theorem edgeDensityQuotient_integrable {Ω:Set E₂}(hΩ:IsOpen Ω)
    {f:E₂→ℝ}(hf:ContDiffOn ℝ 1 f Ω){a b r:ℝ}
    (hsub:cornerPackedRect a b (-r) r⊆Ω){z:E₂}(hz:z∈cornerPackedRect a b (-r) r):
    IntervalIntegrable (fun θ:ℝ=>partialDeriv 1 f (edgeNormalScale θ z)) volume 0 1:=by
  have hc:ContinuousOn (partialDeriv 1 f) Ω:=
    (hf.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply continuousOn_const
  exact (hc.comp (edgeNormalScale_continuous z).continuousOn
    (fun θ hθ=>hsub (edgeNormalScale_mem hz hθ))).intervalIntegrable_of_Icc zero_le_one

/-- True normal factorization on the whole signed closed chart and
the actual Holder coefficient with the unchanged derivative constant.
The zero-coordinate value is the actual normal derivative. -/
theorem edgeDensityQuotient_factor_holder {Ω:Set E₂}(hΩ:IsOpen Ω)
    {f:E₂→ℝ}(hf:ContDiffOn ℝ 1 f Ω){a b r:ℝ}
    (hsub:cornerPackedRect a b (-r) r⊆Ω)
    (hzero:∀t∈Icc a b,f (microscopicEuclidean (t,0))=0)
    {H:ℝ≥0}(hH:HolderOnWith H (1/3:ℝ≥0) (fderiv ℝ f) (cornerPackedRect a b (-r) r)):
    let K:=cornerPackedRect a b (-r) r
    (∀z∈K,f z=z 1*edgeDensityQuotient f z)∧
    (∀z∈K,z 1=0→edgeDensityQuotient f z=partialDeriv 1 f z)∧
    HolderOnWith H (1/3:ℝ≥0) (edgeDensityQuotient f) K∧
    ContinuousOn (edgeDensityQuotient f) K:=by
  intro K
  have hfactor(z:E₂)(hz:z∈K):f z=z 1*edgeDensityQuotient f z:=by
    have hi:=edgeDensityQuotient_integrable hΩ hf hsub hz
    have hder(θ:ℝ)(hθ:θ∈uIcc (0:ℝ) 1):
        HasDerivAt (fun θ=>f (edgeNormalScale θ z)) (z 1*partialDeriv 1 f (edgeNormalScale θ z)) θ:=by
      rw [uIcc_of_le zero_le_one] at hθ
      have hzΩ:=hsub (edgeNormalScale_mem hz hθ)
      have A:=((hf.contDiffAt (hΩ.mem_nhds hzΩ)).differentiableAt (by norm_num)).hasFDerivAt
        |>.comp_hasDerivAt θ (edgeNormalScale_hasDerivAt z θ)
      simpa only [Function.comp_def,partialDeriv,map_smul,smul_eq_mul] using A
    have F:=intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hi.const_mul (z 1))
    rw [intervalIntegral.integral_const_mul] at F
    have he:edgeNormalScale 1 z=z:=by
      change microscopicEuclidean (z 0,1*z 1)=z
      rw [one_mul]
      exact microscopicEuclidean_leftInv z
    rw [he,show edgeNormalScale 0 z=microscopicEuclidean (z 0,0) by simp [edgeNormalScale],
      hzero (z 0) hz.1,sub_zero] at F
    exact F.symm
  have haxis(z:E₂)(_hz:z∈K)(h:z 1=0):edgeDensityQuotient f z=partialDeriv 1 f z:=by
    have he(θ:ℝ):edgeNormalScale θ z=z:=by
      change microscopicEuclidean (z 0,θ*z 1)=z
      rw [h,mul_zero]
      rw [←h]
      exact microscopicEuclidean_leftInv z
    simp [edgeDensityQuotient,he]
  have hg:HolderOnWith H (1/3:ℝ≥0) (edgeDensityQuotient f) K:=by
    apply holder_from_dist
    intro x hx y hy
    have hi:=edgeDensityQuotient_integrable hΩ hf hsub hx
    have hj:=edgeDensityQuotient_integrable hΩ hf hsub hy
    let A:=fun θ=>partialDeriv 1 f (edgeNormalScale θ x)
    let B:=fun θ=>partialDeriv 1 f (edgeNormalScale θ y)
    let C:ℝ:=(H:ℝ)*dist x y^((1/3:ℝ≥0):ℝ)
    have hbound(θ:ℝ)(hθ:θ∈Icc (0:ℝ) 1):|A θ-B θ|≤C:=by
      have dd:=hH.dist_le (edgeNormalScale_mem hx hθ) (edgeNormalScale_mem hy hθ)
      rw [dist_eq_norm] at dd
      have hb:|A θ-B θ|≤‖fderiv ℝ f (edgeNormalScale θ x)-fderiv ℝ f (edgeNormalScale θ y)‖:=by
        have E:=ContinuousLinearMap.le_opNorm
          (fderiv ℝ f (edgeNormalScale θ x)-fderiv ℝ f (edgeNormalScale θ y)) (stdBasis 1)
        simpa only [A,B,partialDeriv,sub_apply,Real.norm_eq_abs,norm_stdBasis,mul_one] using E
      exact hb.trans (dd.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow dist_nonneg (edgeNormalScale_dist_le hθ x y) (by positivity))
        H.coe_nonneg))
    rw [Real.dist_eq]
    change |(∫θ in (0:ℝ)..1,A θ)-∫θ in (0:ℝ)..1,B θ|≤C
    rw [←intervalIntegral.integral_sub hi hj]
    calc
      _≤∫θ in (0:ℝ)..1,|A θ-B θ|:=
        intervalIntegral.abs_integral_le_integral_abs zero_le_one
      _≤∫_θ in (0:ℝ)..1,C:=
        intervalIntegral.integral_mono_on zero_le_one (hi.sub hj).abs intervalIntegrable_const hbound
      _=C:=by simp
  exact ⟨hfactor,haxis,hg,hg.continuousOn (by norm_num)⟩

/-- A genuine positive-half sine bound gives the normal coefficient's
positive lower and finite upper bound, also at the actual edge.
No division by the zero normal coordinate occurs in the edge case. -/
theorem edgeDensityQuotient_sine_bounds {Ω:Set E₂}(hΩ:IsOpen Ω)
    {f:E₂→ℝ}(hf:ContDiffOn ℝ 1 f Ω){a b r:ℝ}(hr:0<r)(hrπ:r≤Real.pi/4)
    (hsub:cornerPackedRect a b (-r) r⊆Ω)
    (hzero:∀t∈Icc a b,f (microscopicEuclidean (t,0))=0)
    {H:ℝ≥0}(hH:HolderOnWith H (1/3:ℝ≥0) (fderiv ℝ f) (cornerPackedRect a b (-r) r))
    {c C:ℝ}(hc:0<c)(hC:0≤C)
    (hsine:∀z∈cornerPackedRect a b (-r) r,0≤z 1→
      c*Real.sin (2*z 1)≤f z∧f z≤C*Real.sin (2*z 1)):
    ∀z∈cornerPackedRect a b (-r) r,0≤z 1→
      4*c/Real.pi≤edgeDensityQuotient f z∧edgeDensityQuotient f z≤2*C:=by
  let K:=cornerPackedRect a b (-r) r
  obtain ⟨hfac,_,_,hcont⟩:=edgeDensityQuotient_factor_holder hΩ hf hsub hzero hH
  have hpos(z:E₂)(hz:z∈K)(hd:0<z 1):
      4*c/Real.pi≤edgeDensityQuotient f z∧edgeDensityQuotient f z≤2*C:=by
    have hθ:2*z 1≤Real.pi/2:=by linarith [hz.2.2]
    have hlo:(4/Real.pi)*z 1≤Real.sin (2*z 1):=by
      convert Real.mul_le_sin (show 0≤2*z 1 by positivity) hθ using 1
      ring
    have hhi:Real.sin (2*z 1)≤2*z 1:=Real.sin_le (by positivity)
    obtain ⟨hsl,hsu⟩:=hsine z hz hd.le
    rw [hfac z hz] at hsl hsu
    constructor
    · apply (mul_le_mul_iff_right₀ hd).mp
      calc
        _=c*((4/Real.pi)*z 1):=by ring
        _≤c*Real.sin (2*z 1):=mul_le_mul_of_nonneg_left hlo hc.le
        _≤z 1*edgeDensityQuotient f z:=hsl
        _=_:=by ring
    · apply (mul_le_mul_iff_right₀ hd).mp
      calc
        _=z 1*edgeDensityQuotient f z:=by ring
        _≤C*Real.sin (2*z 1):=hsu
        _≤C*(2*z 1):=mul_le_mul_of_nonneg_left hhi hC
        _=_:=by ring
  intro z hz hd
  rcases lt_or_eq_of_le hd with hp|he
  · exact hpos z hz hp
  · have e:z 1=0:=he.symm
    let x(n:ℕ):E₂:=microscopicEuclidean (z 0,r*(1/((n:ℝ)+1)))
    have hxn(n:ℕ):x n∈K∧0<x n 1:=by
      have h0:0<r*(1/((n:ℝ)+1)):=by positivity
      have h1:1/((n:ℝ)+1)≤1:=(div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) n])
      have h2:r*(1/((n:ℝ)+1))≤r:=mul_le_of_le_one_right hr.le h1
      refine ⟨?_,h0⟩
      change z 0∈Icc a b ∧ r*(1/((n:ℝ)+1))∈Icc (-r) r
      exact ⟨hz.1,⟨by linarith,h2⟩⟩
    have hlim:Tendsto x atTop (𝓝 z):=by
      have hT:Tendsto (fun n:ℕ=>r*(1/((n:ℝ)+1))) atTop (𝓝 0):=by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul r
      have Ht:Tendsto x atTop (𝓝 (microscopicEuclidean (z 0,0))):=
        microscopicEuclidean_smooth.continuous.continuousAt.tendsto.comp
          ((tendsto_const_nhds (x:=z 0)).prodMk_nhds hT)
      have ez:microscopicEuclidean (z 0,0)=z:=by rw [←e];exact microscopicEuclidean_leftInv z
      rw [ez] at Ht
      exact Ht
    have hwithin:Tendsto x atTop (𝓝[K] z):=
      tendsto_nhdsWithin_iff.mpr ⟨hlim,Eventually.of_forall fun n=>(hxn n).1⟩
    have hglim:=((hcont z hz).tendsto).comp hwithin
    exact ⟨le_of_tendsto_of_tendsto tendsto_const_nhds hglim
      (Eventually.of_forall fun n=>(hpos (x n) (hxn n).1 (hxn n).2).1),
      le_of_tendsto hglim (Eventually.of_forall fun n=>(hpos (x n) (hxn n).1 (hxn n).2).2)⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
