/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerStaticRegularRadialC1
import all TruthMines.Results.KerrDeSitterUniqueness.LocalDiskSemilinearInitial
import Mathlib.Tactic

/-! # The signed meridional classical representative of the regular field

The true Euclidean section (d,s) ↦ (d,0,s) preserves norms and
has radial point (|d|,s). Restriction of the new radial C¹
representative to this section preserves the derivative Hölder
constant. Positive normal coordinates identify it with the
original field; radial symmetry makes the new signed profile
even and gives its vanishing normal derivative. The original
field's totalized value on the null axis is not identified. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric Function
open scoped Topology ContDiff NNReal ENNReal BigOperators
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- Actual signed normal/time Euclidean section of the regular-field lift. -/
def staticRegularSection3:E₂→L[ℝ]E₃:=
  ({toFun:=fun z=>WithLp.toLp 2 ![z 0,0,z 1]
    map_add':=by intro x y;ext i;fin_cases i <;> simp
    map_smul':=by intro a z;ext i;fin_cases i <;> simp}:E₂→ₗ[ℝ]E₃).toContinuousLinearMap

theorem staticRegularSection3_norm (z:E₂):‖staticRegularSection3 z‖=‖z‖:=by
  have E:‖staticRegularSection3 z‖^2=‖z‖^2:=by
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Fin.sum_univ_three,Fin.sum_univ_two]
    simp [staticRegularSection3,Real.norm_eq_abs,sq_abs]
  nlinarith [norm_nonneg (staticRegularSection3 z),norm_nonneg z]

theorem staticRegularSection3_radialPoint (z:E₂):
    radialPoint (staticRegularSection3 z)=(|z 0|,z 1):=by
  have h:=radialNorm_sq (staticRegularSection3 z)
  have he:‖radialProj (staticRegularSection3 z)‖^2=(z 0)^2:=by
    simpa [staticRegularSection3] using h
  apply Prod.ext
  · change ‖radialProj (staticRegularSection3 z)‖=|z 0|
    nlinarith [he,sq_abs (z 0),abs_nonneg (z 0),norm_nonneg (radialProj (staticRegularSection3 z))]
  · rfl

private theorem signedMeridian_reflect_norm (d s:ℝ):
    ‖microscopicEuclidean (-d,s)‖=‖microscopicEuclidean (d,s)‖:=by
  have E:‖microscopicEuclidean (-d,s)‖^2=‖microscopicEuclidean (d,s)‖^2:=by
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,Fin.sum_univ_two]
    simp [microscopicEuclidean,Real.norm_eq_abs,sq_abs]
  nlinarith [norm_nonneg (microscopicEuclidean (-d,s)),norm_nonneg (microscopicEuclidean (d,s))]

theorem signedRadialRegular_C1_holder_of_rep {ρ:ℝ}
    (h:OrbitPlane→ℝ)(w:E₃→ℝ)(K:ℝ≥0)
    (hwc:ContDiffOn ℝ 1 w (ball (0:E₃) ρ))
    (hwH:HolderOnWith K (1/3:ℝ≥0) (fderiv ℝ w) (ball (0:E₃) ρ))
    (heq:EqOn w (lift3 h) (ball (0:E₃) ρ∩{z|radialProj z≠0}))
    (hrad:∀z∈ball (0:E₃) ρ,∀z'∈ball (0:E₃) ρ,radialPoint z=radialPoint z'→w z=w z'):
    let f:=w∘staticRegularSection3
    ContDiffOn ℝ 1 f (ball (0:E₂) ρ)∧
    HolderOnWith K (1/3:ℝ≥0) (fderiv ℝ f) (ball (0:E₂) ρ)∧
    (∀z∈ball (0:E₂) ρ,0<z 0→f z=h (z 0,z 1))∧
    (∀d s:ℝ,microscopicEuclidean (d,s)∈ball (0:E₂) ρ→
      f (microscopicEuclidean (-d,s))=f (microscopicEuclidean (d,s)))∧
    (∀s:ℝ,|s|<ρ→partialDeriv 0 f (microscopicEuclidean (0,s))=0):=by
  intro f
  let J:=staticRegularSection3
  let U:=ball (0:E₂) ρ
  have hJ:‖J‖≤1:=by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro z;rw [one_mul,staticRegularSection3_norm]
  have hdist(x y:E₂):dist (J x) (J y)=dist x y:=by
    rw [dist_eq_norm,dist_eq_norm,←map_sub,staticRegularSection3_norm]
  have hU:MapsTo J U (ball (0:E₃) ρ):=by
    intro z hz
    change dist (J z) 0<ρ
    rw [←map_zero J,hdist]
    exact hz
  have hfc:ContDiffOn ℝ 1 f U:=hwc.comp J.contDiff.contDiffOn hU
  have hD(z:E₂)(hz:z∈U):fderiv ℝ f z=(fderiv ℝ w (J z)).comp J:=by
    change fderiv ℝ (w∘J) z=_
    rw [fderiv_comp z ((hwc.contDiffAt (isOpen_ball.mem_nhds (hU hz))).differentiableAt one_ne_zero) J.differentiableAt,J.fderiv]
  have hHolder:HolderOnWith K (1/3:ℝ≥0) (fderiv ℝ f) U:=by
    apply holder_from_dist
    intro x hx y hy
    have H:=hwH.dist_le (hU hx) (hU hy)
    rw [hdist,dist_eq_norm] at H
    rw [dist_eq_norm,hD x hx,hD y hy,
      show ((fderiv ℝ w (J x)).comp J)-((fderiv ℝ w (J y)).comp J)=
        (fderiv ℝ w (J x)-fderiv ℝ w (J y)).comp J by ext z;rfl]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hJ).trans H)
  have hpos(z:E₂)(hz:z∈U)(hd:0<z 0):f z=h (z 0,z 1):=by
    have J0:=staticRegularSection3_radialPoint z
    have hn:radialProj (J z)≠0:=by
      intro hzero
      have H:=congrArg Prod.fst J0
      change ‖radialProj (J z)‖=|z 0| at H
      rw [hzero,norm_zero,abs_of_pos hd] at H
      linarith
    change w (J z)=h (z 0,z 1)
    rw [heq ⟨hU hz,hn⟩]
    change h (radialPoint (J z))=_
    rw [J0,abs_of_pos hd]
  have hEven(d s:ℝ)(hz:microscopicEuclidean (d,s)∈U):
      f (microscopicEuclidean (-d,s))=f (microscopicEuclidean (d,s)):=by
    have hn:microscopicEuclidean (-d,s)∈U:=by
      change dist (microscopicEuclidean (-d,s)) 0<ρ
      rw [dist_zero_right,signedMeridian_reflect_norm]
      exact mem_ball_zero_iff.mp hz
    change w (J (microscopicEuclidean (-d,s)))=w (J (microscopicEuclidean (d,s)))
    apply hrad _ (hU hn) _ (hU hz)
    rw [staticRegularSection3_radialPoint,staticRegularSection3_radialPoint]
    change (|-d|,s)=(|d|,s)
    rw [abs_neg]
  refine ⟨hfc,hHolder,hpos,hEven,?_⟩
  intro s hs
  let z:=microscopicEuclidean (0,s)
  have hz:z∈U:=by
    change dist z 0<ρ
    rw [dist_zero_right]
    exact (microscopicEuclidean_norm_le (0,s)).trans_lt (by simpa using hs)
  let p:=fun x:ℝ=>microscopicEuclidean (x,s)
  have hp:HasDerivAt p (stdBasis 0) 0:=by
    have hX:HasDerivAt (fun x:ℝ=>(x,s)) ((1:ℝ),0) 0:=(hasDerivAt_id 0).prodMk (hasDerivAt_const 0 s)
    have hZ:microscopicEuclideanCLM ((1:ℝ),0)=stdBasis 0:=by
      ext i;fin_cases i <;> simp [microscopicEuclideanCLM,stdBasis]
    simpa only [p,hZ,Function.comp_def,microscopicEuclideanCLM_apply] using
      (microscopicEuclideanCLM.hasFDerivAt.comp_hasDerivAt 0 hX)
  let q:=f∘p
  have hq:HasDerivAt q (partialDeriv 0 f z) 0:=
    ((hfc.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt 0 hp
  have hpar:(fun x=>q (-x))=ᶠ[𝓝 (0:ℝ)]q:=by
    have hn:∀ᶠ x in 𝓝 (0:ℝ),p x∈U:=
      hp.continuousAt.tendsto (isOpen_ball.mem_nhds hz)
    filter_upwards [hn] with d hd
    exact hEven d s hd
  have hNeg:HasDerivAt (fun x:ℝ=>q (-x)) (-(partialDeriv 0 f z)) 0:=by
    have hq' :HasDerivAt q (partialDeriv 0 f z) ((-id) (0:ℝ)):=by simpa using hq
    have H:=hq'.comp (0:ℝ) ((hasDerivAt_id (0:ℝ)).neg)
    have e:q∘(-id)=(fun x:ℝ=>q (-x)):=by
      funext x
      change q (-(id x))=q (-x)
      rfl
    rw [e] at H
    simpa only [neg_zero,id_eq,mul_neg,mul_one] using H
  have H:=hpar.deriv_eq
  rw [hNeg.deriv,hq.deriv] at H
  change partialDeriv 0 f z=0
  linarith

/-- Actual fixed valid weak radial cylinder gives the signed regular field
representative with the genuine vanishing normal derivative. -/
theorem cornerStatic_regular_signed_C1_rep
    {r c C Λ Dstar:ℝ}(hr:0<r)(hrπ:r≤Real.pi/8)(hc:0<c)(hC:0≤C)
    (v p σ:E₂→ℝ)(t0:ℝ)(upper:Bool)(H:ℝ≥0)
    (hv:ContDiffOn ℝ ∞ v (nativeCornerStrip 0 (Real.pi/2)))
    (hp:ContDiffOn ℝ ∞ p (nativeCornerStrip 0 (Real.pi/2)))
    (hpos:∀z∈nativeCornerStrip 0 (Real.pi/2),0<v z):
    let E:=staticEdgeOrbitChart t0 upper
    let h:=cornerStaticRegularField v p upper∘E
    let gp:=staticEdgeCoefficient v t0 upper
    let Qe:=cornerStaticPotential Λ Dstar σ∘E
    let Z:=radialOpenCylinder r (-r) r
    let u:=lift3 h
    let coeff:=lift3 gp
    let F3:=lift3 (fun w=>gp w*Qe w/2)
    (∀z∈Z,4*c/Real.pi≤coeff z∧coeff z≤2*C)→
    HolderOnWith H (1/3:ℝ≥0) coeff Z→IntegrableOn F3 Z→
    HasH1GradOn Z u (fun i=>partialDeriv i u)→
    (scalarConductivityOperator coeff).IsWeakSolutionWithGradOn Z F3 u (fun i=>partialDeriv i u)→
    MemLp F3 (ENNReal.ofReal (9/2:ℝ)) (volume.restrict Z)→
    ∃ρ∈Ioo (0:ℝ) (r/2),∃(w:E₃→ℝ)(K:ℝ≥0),
      let f:=w∘staticRegularSection3
      w=ᵐ[volume.restrict (closedBall (0:E₃) ρ)]u ∧
      ContDiffOn ℝ 1 f (ball (0:E₂) ρ) ∧
      HolderOnWith K (1/3:ℝ≥0) (fderiv ℝ f) (ball (0:E₂) ρ) ∧
      (∀z∈ball (0:E₂) ρ,0<z 0→f z=h (z 0,z 1)) ∧
      (∀d s:ℝ,microscopicEuclidean (d,s)∈ball (0:E₂) ρ→
        f (microscopicEuclidean (-d,s))=f (microscopicEuclidean (d,s))) ∧
      (∀s:ℝ,|s|<ρ→partialDeriv 0 f (microscopicEuclidean (0,s))=0):=by
  intro E h gp Qe Z u coeff F3 hb hH hFI hH1 hweak hF3
  obtain ⟨ρ,hρ,w,K,hae,hwc,hwH,heq,hrad⟩:=
    cornerStatic_regular_radial_C1_rep_at_radius hr hrπ hc hC v p σ t0 upper H hv hp hpos
      hb hH hFI hH1 hweak hF3
  exact ⟨ρ,hρ,w,K,hae,signedRadialRegular_C1_holder_of_rep h w K hwc hwH heq hrad⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
