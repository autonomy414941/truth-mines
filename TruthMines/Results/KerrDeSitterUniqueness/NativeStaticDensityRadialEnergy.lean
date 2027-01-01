/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeStaticOffAxisDensityLift
public import TruthMines.Results.KerrDeSitterUniqueness.NativeHorizonNewtonMeasure
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerScalarProductGeometry
import all TruthMines.Results.KerrDeSitterUniqueness.NativeStaticOffAxisDensityLift
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerLaplacian
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Tactic

/-! # Finite energy of the actual divided edge density

The normal coordinate is first. The signed C¹ Holder estimate of
the undivided density gives the elementary quotient derivative
bounds on its positive side. The actual three-dimensional radial
Haar factor in four dimensions makes these classical off-axis
gradient squares integrable. No weak derivative across the radial
axis is established by this argument.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric Function
open scoped Topology ContDiff BigOperators ENNReal NNReal
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

private theorem static_density_normal_dist (x y t:ℝ):
    dist (microscopicEuclidean (x,t)) (microscopicEuclidean (y,t))=|x-y|:=by
  rw [dist_eq_norm]
  have E:microscopicEuclidean (x,t)-microscopicEuclidean (y,t)=(x-y)•stdBasis 0:=by
    ext i
    fin_cases i <;> simp [microscopicEuclidean,stdBasis]
  rw [E,norm_smul,norm_stdBasis,mul_one,Real.norm_eq_abs]

/-- True quotient first derivatives from the signed C¹ Holder
density estimate. The bound is on strictly positive radii only. -/
theorem staticDensity_normal_quotient_derivative_bound
    {R a b:ℝ}(hR:0<R){Ω:Set E₂}(hΩ:IsOpen Ω)
    (hK:cornerPackedRect (-R) R a b⊆Ω)
    {f:E₂→ℝ}(hf:ContDiffOn ℝ 1 f Ω)
    {H α:ℝ≥0}(hh:HolderOnWith H α (fderiv ℝ f) (cornerPackedRect (-R) R a b))
    (hzero:∀t∈Icc a b,f (microscopicEuclidean (0,t))=0):
    let g:=fun p:OrbitPlane=>f (microscopicEuclidean p)/p.1
    ∀p∈Ioo 0 R×ˢIoo a b,∀i:Fin 2,
      |orbD i g p|≤(H:ℝ)*p.1^((α:ℝ)-1):=by
  let F:=f∘microscopicEuclidean
  let g:=fun p:OrbitPlane=>F p/p.1
  let K:=cornerPackedRect (-R) R a b
  have hmem {x t:ℝ}(hx:x∈Icc (-R) R)(ht:t∈Icc a b):
      microscopicEuclidean (x,t)∈K:=⟨hx,ht⟩
  have hfd {p:OrbitPlane}(hp:microscopicEuclidean p∈K):DifferentiableAt ℝ f (microscopicEuclidean p):=
    (hf.contDiffAt (hΩ.mem_nhds (hK hp))).differentiableAt (by norm_num)
  have hFd {p:OrbitPlane}(hp:microscopicEuclidean p∈K):DifferentiableAt ℝ F p:=
    (hfd hp).comp p (microscopicEuclidean_smooth.differentiable (by simp) p)
  have hD (i:Fin 2){x y t:ℝ}(hx:x∈Icc (-R) R)(hy:y∈Icc (-R) R)(ht:t∈Icc a b):
      |orbD i F (x,t)-orbD i F (y,t)|≤(H:ℝ)*|x-y|^(α:ℝ):=by
    have J:=hh.dist_le (hmem hx ht) (hmem hy ht)
    change dist (fderiv ℝ f (microscopicEuclidean (x,t))) (fderiv ℝ f (microscopicEuclidean (y,t)))≤
      (H:ℝ)*(dist (microscopicEuclidean (x,t)) (microscopicEuclidean (y,t)))^(α:ℝ) at J
    rw [dist_eq_norm,static_density_normal_dist] at J
    rw [retainedPacked_orbD_at (hfd (hmem hx ht)) i,retainedPacked_orbD_at (hfd (hmem hy ht)) i]
    have L:=ContinuousLinearMap.le_opNorm
      (fderiv ℝ f (microscopicEuclidean (x,t))-fderiv ℝ f (microscopicEuclidean (y,t))) (stdBasis i)
    rw [norm_stdBasis,mul_one] at L
    exact L.trans J
  change ∀p∈Ioo 0 R×ˢIoo a b,∀i:Fin 2, |orbD i g p|≤(H:ℝ)*p.1^((α:ℝ)-1)
  intro p hp i
  let x:=p.1
  let t:=p.2
  have hx:0<x:=hp.1.1
  have hxR:x<R:=hp.1.2
  have ht:t∈Ioo a b:=hp.2
  have htC:=Ioo_subset_Icc_self ht
  have hxC:x∈Icc (-R) R:=⟨by linarith,hxR.le⟩
  have h0C:(0:ℝ)∈Icc (-R) R:=⟨by linarith,hR.le⟩
  have hzeroD:orbD 1 F (0,t)=0:=by
    have D:HasDerivAt (fun y=>F (0,y)) (orbD 1 F (0,t)) t:=
      (hFd (hmem h0C htC)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t (0:ℝ)).prodMk (hasDerivAt_id t))
    have E:(fun y=>F (0,y))=ᶠ[𝓝 t] fun _=>0:=by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
      exact hzero y (Ioo_subset_Icc_self hy)
    rw [←D.deriv,E.deriv_eq,deriv_const]
  have hN:|F (x,t)-x*orbD 0 F (x,t)|≤(H:ℝ)*x^(α:ℝ)*x:=by
    let u:=fun s:ℝ=>F (s,t)-s*orbD 0 F (x,t)
    have hder(s:ℝ)(hs:s∈Icc 0 x):
        HasDerivAt u (orbD 0 F (s,t)-orbD 0 F (x,t)) s:=by
      have hsc:s∈Icc (-R) R:=⟨by linarith [hs.1],hs.2.trans hxR.le⟩
      have D:HasDerivAt (fun y=>F (y,t)) (orbD 0 F (s,t)) s:=
        (hFd (hmem hsc htC)).hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s t))
      simpa only [u,Pi.sub_apply,id_eq,one_mul] using D.sub ((hasDerivAt_id s).mul_const (orbD 0 F (x,t)))
    have hbound(s:ℝ)(hs:s∈Icc 0 x):‖deriv u s‖≤(H:ℝ)*x^(α:ℝ):=by
      have hsc:s∈Icc (-R) R:=⟨by linarith [hs.1],hs.2.trans hxR.le⟩
      rw [(hder s hs).deriv,Real.norm_eq_abs]
      apply (hD 0 hsc hxC htC).trans
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (abs_nonneg _) (abs_le.mpr ⟨by linarith [hs.1],by linarith [hs.2,hx]⟩) α.coe_nonneg)
        H.coe_nonneg
    have E:‖u x-u 0‖≤(H:ℝ)*x^(α:ℝ)*‖x-0‖:=
      (convex_Icc (0:ℝ) x).norm_image_sub_le_of_norm_deriv_le
        (fun s hs=>(hder s hs).differentiableAt) hbound ⟨le_rfl,hx.le⟩ ⟨hx.le,le_rfl⟩
    have H0:F (0,t)=0:=hzero t htC
    simpa [u,H0,Real.norm_eq_abs,abs_of_pos hx] using E
  have hT:|orbD 1 F (x,t)|≤(H:ℝ)*x^(α:ℝ):=by
    have E:=hD 1 hxC h0C htC
    rw [hzeroD,sub_zero,sub_zero,abs_of_pos hx] at E
    exact E
  have hF':DifferentiableAt ℝ F p:=hFd (hmem hxC htC)
  have D0:orbD 0 (Prod.fst:OrbitPlane→ℝ) p=1:=by
    change fderiv ℝ (ContinuousLinearMap.fst ℝ ℝ ℝ) p (planarBasis 0)=_
    rw [ContinuousLinearMap.fderiv];rfl
  have D1:orbD 1 (Prod.fst:OrbitPlane→ℝ) p=0:=by
    change fderiv ℝ (ContinuousLinearMap.fst ℝ ℝ ℝ) p (planarBasis 1)=_
    rw [ContinuousLinearMap.fderiv];rfl
  change |orbD i g p|≤(H:ℝ)*x^((α:ℝ)-1)
  have hpE:p=(x,t):=Prod.ext rfl rfl
  fin_cases i
  · change |orbD 0 g p|≤(H:ℝ)*x^((α:ℝ)-1)
    rw [show g=fun p=>F p/p.1 from rfl,orbD_div_at hF' differentiableAt_fst hx.ne',D0,mul_one,hpE]
    change |(orbD 0 F (x,t)*x-F (x,t))/x^2|≤_
    rw [abs_div,abs_of_nonneg (sq_nonneg x),abs_sub_comm,mul_comm (orbD 0 F (x,t)) x]
    apply (div_le_div_of_nonneg_right hN (sq_nonneg x)).trans
    apply le_of_eq
    rw [Real.rpow_sub hx,Real.rpow_one]
    field_simp [hx.ne'] <;> ring
  · change |orbD 1 g p|≤(H:ℝ)*x^((α:ℝ)-1)
    rw [show g=fun p=>F p/p.1 from rfl,orbD_div_at hF' differentiableAt_fst hx.ne',D1,mul_zero,sub_zero,hpE]
    change |(orbD 1 F (x,t)*x)/x^2|≤_
    rw [abs_div,abs_mul,abs_of_pos hx,abs_of_nonneg (sq_nonneg x)]
    apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hT hx.le) (sq_nonneg x)).trans
    apply le_of_eq
    rw [Real.rpow_sub hx,Real.rpow_one]
    field_simp [hx.ne'] <;> ring

/-- The true gradient squared of the four-dimensional radial lift at
positive radial distance is the sum of the two planar squares. -/
theorem lift4_gradSq_off_axis {V:Set OrbitPlane}(hV:IsOpen V)
    (hpositive:∀p∈V,0<p.1){g:OrbitPlane→ℝ}(hg:ContDiffOn ℝ ∞ g V)
    {z:E₄}(hz:radialPoint4 z∈V):
    gradSq (lift4 g) z=(orbD 0 g (radialPoint4 z))^2+(orbD 1 g (radialPoint4 z))^2:=by
  let p:=radialPoint4 z
  obtain ⟨w,hw,he,hwg⟩:=positive_point_even_germ hV hpositive hg hz
  obtain ⟨a,ha,hae,hfac⟩:=even_normal_derivative_quotient hw he
  have hEg:lift4 w=ᶠ[𝓝 z]lift4 g:=
    hwg.comp_tendsto radialPoint4_continuous.continuousAt.tendsto
  have D(i:Fin 4):partialDeriv i (lift4 g) z=partialDeriv i (lift4 w) z:=
    congrArg (fun L:E₄→L[ℝ]ℝ=>L (stdBasis i)) hEg.symm.fderiv_eq
  rw [←corner_orbD_germ hwg 0,←corner_orbD_germ hwg 1]
  unfold gradSq
  simp only [Fin.sum_univ_four,D,lift4_partial hw hfac]
  norm_num
  change (z 0*a p)^2+(z 1*a p)^2+(z 2*a p)^2+(orbD 1 w p)^2=
    (orbD 0 w p)^2+(orbD 1 w p)^2
  rw [hfac]
  have J:=radialNorm4_sq z
  change p.1^2=z 0^2+z 1^2+z 2^2 at J
  linear_combination -a p^2*J

/-- The actual open four-dimensional cylinder, including zero radius. -/
def radialOpenCylinder4 (R a b:ℝ):Set E₄ :=
  {z|‖radialProj4 z‖<R∧z 3∈Ioo a b}

theorem radialOpenCylinder4_open (R a b:ℝ):IsOpen (radialOpenCylinder4 R a b):=
  (isOpen_Iio.prod isOpen_Ioo).preimage radialPoint4_continuous

/-- The true radial axis is null under the split Euclidean Haar measure. -/
theorem radialProj4_ae_ne_zero:∀ᵐ z:E₄ ∂volume,radialProj4 z≠0:=by
  rw [ae_iff]
  simp only [not_not]
  have E:{z:E₄|radialProj4 z=0}=
      radialSplit4 ⁻¹' (({0}:Set E₃)×ˢ (univ:Set ℝ)):=by
    ext z
    simp [radialSplit4]
  rw [E,radialSplit4_volume.measure_preimage
    ((measurableSet_singleton (0:E₃)).prod MeasurableSet.univ).nullMeasurableSet,
    Measure.prod_prod,measure_singleton,zero_mul]

/-- A radial power is integrable with the actual three-dimensional
radial Haar weight r² over a finite four-dimensional cylinder. -/
theorem radialOpenCylinder4_rpow_integrable {R a b β:ℝ}(hR:0<R)(hβ:-3<β):
    IntegrableOn (fun z:E₄=>‖radialProj4 z‖^β) (radialOpenCylinder4 R a b) volume:=by
  let D:=ball (0:E₃) R
  let I:=Ioo a b
  let Z:=radialOpenCylinder4 R a b
  have hrad:IntegrableOn (fun x:E₃=>‖x‖^β) D:=by
    unfold D
    rw [integrableOn_fun_norm_addHaar (volume:Measure E₃) (f:=fun t:ℝ=>t^β)]
    simp only [show Module.finrank ℝ E₃=3 by simp,Nat.reduceSubDiff,smul_eq_mul]
    have hi:IntegrableOn (fun t:ℝ=>t^(2+β)) (Ioo 0 R):=
      (intervalIntegral.integrableOn_Ioo_rpow_iff hR).mpr (by linarith)
    apply hi.congr_fun _ measurableSet_Ioo
    intro t ht
    change t^(2+β)=t^2*t^β
    rw [←Real.rpow_natCast,←Real.rpow_add ht.1]
    norm_num
  let g₀:=D.indicator (fun x:E₃=>‖x‖^β)
  let g₁:=I.indicator (fun _:ℝ=>(1:ℝ))
  let G:=fun z:E₃×ℝ=>g₀ z.1*g₁ z.2
  have i₀:Integrable g₀ volume:=(integrable_indicator_iff measurableSet_ball).2 hrad
  have i₁:Integrable g₁ volume:=(integrable_indicator_iff measurableSet_Ioo).2
    (integrableOn_const (measure_Ioo_lt_top.ne))
  have iG:Integrable G ((volume:Measure E₃).prod (volume:Measure ℝ)):=i₀.mul_prod i₁
  have iC:Integrable (G∘radialSplit4) volume:=radialSplit4_volume.integrable_comp_of_integrable iG
  have E:EqOn (G∘radialSplit4) (fun z:E₄=>‖radialProj4 z‖^β) Z:=by
    intro z hz
    have hD:radialProj4 z∈D:=mem_ball_zero_iff.mpr hz.1
    change g₀ (radialProj4 z)*g₁ (z 3)=_
    rw [show g₀ (radialProj4 z)=‖radialProj4 z‖^β from indicator_of_mem hD _,
      show g₁ (z 3)=1 from indicator_of_mem hz.2 _,mul_one]
  exact iC.integrableOn.congr_fun E (radialOpenCylinder4_open _ _ _).measurableSet

/-- The classical positive-radius gradient and the value of the
actual divided density have ordinary square integrability on the
four-dimensional cylinder. The null axis is not assigned a weak
derivative or granted any regularity by this theorem. -/
theorem staticDensity_radialLift4_finite_energy {R a b:ℝ}(hR:0<R)
    {Ω:Set E₂}(hΩ:IsOpen Ω)(hK:cornerPackedRect (-R) R a b⊆Ω)
    {f:E₂→ℝ}(hf:ContDiffOn ℝ 1 f Ω)
    (hfpos:ContDiffOn ℝ ∞ f {z:E₂|z 0∈Ioo 0 R∧z 1∈Ioo a b})
    {H α:ℝ≥0}
    (hh:HolderOnWith H α (fderiv ℝ f) (cornerPackedRect (-R) R a b))
    (hzero:∀t∈Icc a b,f (microscopicEuclidean (0,t))=0)
    {M:ℝ}(_hM:0≤M)
    (hbound:∀p∈Ioo 0 R×ˢIoo a b,|f (microscopicEuclidean p)/p.1|≤M):
    let g:=fun p:OrbitPlane=>f (microscopicEuclidean p)/p.1
    let Z:=radialOpenCylinder4 R a b
    IntegrableOn (fun z=>(lift4 g z)^2) Z volume∧
      IntegrableOn (gradSq (lift4 g)) Z volume:=by
  let V:=Ioo (0:ℝ) R×ˢIoo a b
  let Z:=radialOpenCylinder4 R a b
  let Zp:=radialPoint4 ⁻¹' V
  let g:=fun p:OrbitPlane=>f (microscopicEuclidean p)/p.1
  have hV:IsOpen V:=isOpen_Ioo.prod isOpen_Ioo
  have hZp:IsOpen Zp:=hV.preimage radialPoint4_continuous
  have hZ:IsOpen Z:=radialOpenCylinder4_open _ _ _
  have hsub:Zp⊆Z:=fun _ h=>⟨h.1.2,h.2⟩
  have hg:ContDiffOn ℝ ∞ g V:=
    (hfpos.comp microscopicEuclidean_smooth.contDiffOn (fun _ hp=>hp)).div contDiff_fst.contDiffOn
      (fun p hp=>hp.1.1.ne')
  have hgc:ContinuousOn (lift4 g) Zp:=hg.continuousOn.comp radialPoint4_continuous.continuousOn (fun _ hp=>hp)
  have hgradc(i:Fin 2):ContinuousOn (orbD i g) V:=
    ((hg.fderiv_of_isOpen hV (m:=∞) (by simp)).clm_apply contDiffOn_const).continuousOn
  let Eg:=fun p:OrbitPlane=>(orbD 0 g p)^2+(orbD 1 g p)^2
  have hEg:ContinuousOn (lift4 Eg) Zp:=
    (((hgradc 0).pow 2).add ((hgradc 1).pow 2)).comp radialPoint4_continuous.continuousOn (fun _ hp=>hp)
  have he:Z=ᵐ[volume] Zp:=by
    filter_upwards [radialProj4_ae_ne_zero] with z hz
    exact propext ⟨fun H=>⟨⟨norm_pos_iff.mpr hz,H.1⟩,H.2⟩,fun H=>hsub H⟩
  have hRstr:(volume:Measure E₄).restrict Z=(volume:Measure E₄).restrict Zp:=
    Measure.restrict_congr_set he
  have hZfin:volume Z<(⊤:ℝ≥0∞):=by
    have E:Z=radialSplit4 ⁻¹' (ball (0:E₃) R×ˢIoo a b):=by
      ext z
      simp [Z,radialOpenCylinder4,radialSplit4,mem_ball,dist_zero_right]
    rw [E,radialSplit4_volume.measure_preimage
      (measurableSet_ball.prod measurableSet_Ioo).nullMeasurableSet,Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_ball_lt_top measure_Ioo_lt_top
  have hval:IntegrableOn (fun z=>(lift4 g z)^2) Zp volume:=by
    have hconst:IntegrableOn (fun _:E₄=>M^2) Zp volume:=integrableOn_const ((measure_mono hsub).trans_lt hZfin).ne
    apply hconst.mono' ((hgc.pow 2).aestronglyMeasurable hZp.measurableSet)
    filter_upwards [ae_restrict_mem (μ:=(volume:Measure E₄)) hZp.measurableSet] with z hz
    change ‖(lift4 g z)^2‖≤M^2
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hbound (radialPoint4 z) hz) _
  have HP:=staticDensity_normal_quotient_derivative_bound hR hΩ hK hf hh hzero
  have hrpow:IntegrableOn (fun z:E₄=>‖radialProj4 z‖^(2*(α:ℝ)-2)) Zp volume:=
    (radialOpenCylinder4_rpow_integrable (a:=a) (b:=b) hR
      (show -3<2*(α:ℝ)-2 by linarith [α.coe_nonneg])).mono_set hsub
  have hEgi:IntegrableOn (lift4 Eg) Zp volume:=by
    apply (hrpow.const_mul (2*(H:ℝ)^2)).mono' (hEg.aestronglyMeasurable hZp.measurableSet)
    filter_upwards [ae_restrict_mem (μ:=(volume:Measure E₄)) hZp.measurableSet] with z hz
    let p:=radialPoint4 z
    have hpos:0<p.1:=hz.1.1
    have W(i:Fin 2):(orbD i g p)^2≤((H:ℝ)*p.1^((α:ℝ)-1))^2:=by
      rw [←sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (HP p hz i) _
    rw [Real.norm_eq_abs,show lift4 Eg z=(orbD 0 g p)^2+(orbD 1 g p)^2 from rfl,
      abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    calc
      _≤((H:ℝ)*p.1^((α:ℝ)-1))^2+((H:ℝ)*p.1^((α:ℝ)-1))^2:=add_le_add (W 0) (W 1)
      _=2*(H:ℝ)^2*‖radialProj4 z‖^(2*(α:ℝ)-2):=by
        have E:(p.1^((α:ℝ)-1))^2=p.1^(2*(α:ℝ)-2):=by
          rw [←Real.rpow_natCast,←Real.rpow_mul hpos.le]
          congr 1
          norm_num
          ring
        change _=2*(H:ℝ)^2*p.1^(2*(α:ℝ)-2)
        rw [mul_pow,E]
        ring
  have hEq:lift4 Eg=ᵐ[volume.restrict Zp]gradSq (lift4 g):=by
    filter_upwards [ae_restrict_mem (μ:=(volume:Measure E₄)) hZp.measurableSet] with z hz
    exact (lift4_gradSq_off_axis hV (fun _ hp=>hp.1.1) hg hz).symm
  have hgrad:IntegrableOn (gradSq (lift4 g)) Zp volume:=hEgi.congr hEq
  change Integrable (fun z=>(lift4 g z)^2) (volume.restrict Z)∧
    Integrable (gradSq (lift4 g)) (volume.restrict Z)
  rw [hRstr]
  exact ⟨hval,hgrad⟩

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
