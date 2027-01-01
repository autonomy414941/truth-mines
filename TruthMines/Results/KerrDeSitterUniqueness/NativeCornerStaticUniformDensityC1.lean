/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerStaticSignedDensityC1
public import TruthMines.Results.KerrDeSitterUniqueness.NativeQuantitativeWeakPoissonHolder
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerStaticDensityC1Holder
import Mathlib.Tactic

/-! # Uniform actual static density C¹,α bounds on signed edge windows

The genuine fixed-cylinder forcing moments give the local L¹ and
L²⁰ inputs of the quantitative weak Poisson theorem. The continuous
actual radial field agrees with its representative, and the native
linear section transfers the same gradient ceiling to the signed
quotient. All constants precede the time center and edge choice.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric Function
open scoped Topology ContDiff NNReal ENNReal Laplacian BigOperators
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.MeasureTheory.SphereMeasure
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private theorem signed_density_section_grad_bound {r:ℝ}(hr:0<r)
    (g:OrbitPlane→ℝ)
    (heven:∀s∈Icc (-r) r,∀d∈Icc (-r) r,g (-d,s)=g (d,s))
    (hu:ContDiffOn ℝ 1 (lift4 g) (ball (0:E₄) (r/8)))
    {K:ℝ}(hb:∀z∈closedBall (0:E₄) (r/16),‖fderiv ℝ (lift4 g) z‖≤K):
    ∀z∈closedBall (0:E₂) (r/16),‖fderiv ℝ (signedRadialDensity g) z‖≤K:=by
  let J:=staticDensitySection4
  let f:=signedRadialDensity g
  let u:=lift4 g
  let U:=ball (0:E₂) (r/8)
  have hJ:‖J‖≤1:=by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro z;rw [one_mul,staticDensitySection4_norm]
  have hJU:MapsTo J U (ball (0:E₄) (r/8)):=by
    intro z hz
    change dist (J z) 0<r/8
    rw [dist_zero_right,staticDensitySection4_norm]
    change z∈ball (0:E₂) (r/8) at hz
    simpa only [mem_ball,dist_zero_right] using hz
  have he:EqOn f (u∘J) U:=by
    intro z hz
    have hn:‖z‖<r/8:=by
      change z∈ball (0:E₂) (r/8) at hz
      simpa only [mem_ball,dist_zero_right] using hz
    have hC(i:Fin 2):z i∈Icc (-r) r:=abs_le.mp ((microscopic_coordinate_abs_le z i).trans (by linarith))
    change g (z 0,z 1)=g (radialPoint4 (J z))
    rw [staticDensitySection4_radialPoint]
    by_cases h:0≤z 0
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg (lt_of_not_ge h)]
      exact (heven (z 1) (hC 1) (z 0) (hC 0)).symm
  intro z hz
  have hzU:z∈U:=closedBall_subset_ball (by linarith : r/16<r/8) hz
  have hzJ:J z∈closedBall (0:E₄) (r/16):=by
    change dist (J z) 0≤r/16
    rw [dist_zero_right,staticDensitySection4_norm]
    simpa only [mem_closedBall,dist_zero_right] using hz
  have E:f=ᶠ[𝓝 z]u∘J:=he.eventuallyEq_of_mem (isOpen_ball.mem_nhds hzU)
  change ‖fderiv ℝ f z‖≤K
  rw [E.fderiv_eq,fderiv_comp z ((hu.contDiffAt (isOpen_ball.mem_nhds (hJU hzU))).differentiableAt one_ne_zero) J.differentiableAt,J.fderiv]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hJ).trans (hb _ hzJ))

/-- The true normalized limiting density has uniform value,
derivative, and derivative Hölder bounds at both actual edges.
The fixed radius and constants precede all time centers. -/
theorem nativeCornerD0Normalized_positive_limit_uniform_density_C1_holder
    {Λ r0 δ B d Mmax dstar Dstar:ℝ}(hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)
    (hrδ:r0≤δ)(hδ:0<δ)(hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax)
    (hdstar:0<dstar)(hDstar:0<Dstar)(left north:Bool)
    (S:ℕ→Space)(T:∀n,GlobalTwist (S n))(t:ℕ→ℝ)(ht:Tendsto t atTop atTop)
    (hclass:∀ᶠ n in atTop,(S n).Λ=Λ∧r0≤(S n).μ*Real.pi/2∧
      (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist (S n) (T n) north p|≤B)∧
      nativePolarNormalization (S n) (T n) r0 δ B d≤Mmax)
    (hwin:∀R:ℝ,0≤R→∀ᶠ n in atTop,∀s∈Icc (-R) R,
      dstar≤nativeCornerDensityMoment (S n) (T n) left north r0 (t n+s))
    (v p σ:E₂→ℝ)
    (hlim:∀K:Set E₂,IsCompact K→K⊆nativeCornerStrip (-(Real.pi/2)) Real.pi→
      TendstoUniformlyOn (fun n=>fderiv ℝ (nativeCornerD0NormalizedDensity (S n) (T n) left north r0 (t n)))
        (fderiv ℝ v) atTop K)
    (hv1:ContDiffOn ℝ 1 v (nativeCornerStrip (-(Real.pi/2)) Real.pi))
    (hv:ContDiffOn ℝ ∞ v (nativeCornerStrip 0 (Real.pi/2)))
    (hp:ContDiffOn ℝ ∞ p (nativeCornerStrip 0 (Real.pi/2)))
    (hσ:ContDiffOn ℝ ∞ σ (nativeCornerStrip 0 (Real.pi/2)))
    (hpos:∀z∈nativeCornerStrip 0 (Real.pi/2),0<v z)
    (hzero:∀s:ℝ,v (microscopicEuclidean (s,0))=0∧v (microscopicEuclidean (s,Real.pi/2))=0)
    (hodd₀:∀s θ:ℝ,microscopicEuclidean (s,θ)∈nativeCornerStrip (-(Real.pi/2)) Real.pi→
      microscopicEuclidean (s,-θ)∈nativeCornerStrip (-(Real.pi/2)) Real.pi→
      v (microscopicEuclidean (s,-θ))= -v (microscopicEuclidean (s,θ)))
    (hodd₁:∀s θ:ℝ,microscopicEuclidean (s,θ)∈nativeCornerStrip (-(Real.pi/2)) Real.pi→
      microscopicEuclidean (s,Real.pi-θ)∈nativeCornerStrip (-(Real.pi/2)) Real.pi→
      v (microscopicEuclidean (s,Real.pi-θ))= -v (microscopicEuclidean (s,θ)))
    {c C:ℝ}(hc:0<c)(hC:0≤C)
    (hsine:∀s θ:ℝ,θ∈Icc 0 (Real.pi/2)→
      c*Real.sin (2*θ)≤v (microscopicEuclidean (s,θ))∧v (microscopicEuclidean (s,θ))≤C*Real.sin (2*θ))
    (hQ:∀z∈nativeCornerStrip 0 (Real.pi/2),Δ v z= -cornerStaticPotential Λ Dstar σ z*v z)
    (hP:∀z∈nativeCornerStrip 0 (Real.pi/2),Δ p z=cornerStaticDrift v p z-cornerStaticPotential Λ Dstar σ z/2)
    (hE:∀a b:ℝ,∀upper:Bool,a<b→
      let K:=cornerPackedRect a b (if upper then Real.pi/4 else 0) (if upper then Real.pi/2 else Real.pi/4)
      let h:=cornerStaticRegularField v p upper
      IntegrableOn (fun z=>(h z)^2) K∧IntegrableOn (fun z=>‖planarGradient h z‖^2) K)
    (hQmom:∀k:ℝ,0<k→∀a b:ℝ,IntegrableOn (fun z=>|cornerStaticPotential Λ Dstar σ z|^k)
      (cornerPackedRect a b 0 (Real.pi/2)))
    (hQUniform:∀k:ℝ,0<k→∃N≥0,∀s:ℝ,let K:=cornerPackedRect s (s+1) 0 (Real.pi/2)
      IntegrableOn (fun z=>|cornerStaticPotential Λ Dstar σ z|^k) K∧
      (∫z in K,|cornerStaticPotential Λ Dstar σ z|^k)≤N):
    ∃r>0,r≤Real.pi/8∧∃K:ℝ≥0,∀t0:ℝ,∀upper:Bool,
      let gp:=staticEdgeCoefficient v t0 upper
      let u4:=lift4 gp
      let f:=signedRadialDensity gp
      ContDiffOn ℝ 1 u4 (ball (0:E₄) (r/8))∧
      (∀z∈closedBall (0:E₄) (r/16),|u4 z|≤K∧‖fderiv ℝ u4 z‖≤K)∧
      HolderOnWith K (4/5:ℝ≥0) (fderiv ℝ u4) (closedBall (0:E₄) (r/16))∧
      ContDiffOn ℝ 1 f (ball (0:E₂) (r/8))∧
      (∀z∈closedBall (0:E₂) (r/16),4*c/Real.pi≤f z∧f z≤2*C∧‖fderiv ℝ f z‖≤K)∧
      HolderOnWith K (4/5:ℝ≥0) (fderiv ℝ f) (closedBall (0:E₂) (r/16))∧
      (∀s:ℝ,|s|≤r/16→partialDeriv 0 f (microscopicEuclidean (0,s))=0):=by
  obtain ⟨rA,hrA,hA,H,HA⟩:=nativeCornerD0Normalized_positive_limit_uniform_radial_weak
    hΛ hr hry hrδ hδ hδπ hB hd hMmax hdstar hDstar left north S T t ht hclass hwin
    v p σ hlim hv1 hv hp hσ hpos hzero hodd₀ hodd₁ hc hC hsine hQ hP hE hQmom
  have H0:=nativeCornerD0Normalized_positive_limit_uniform_edge_holder
    hΛ hr hry hrδ hδ hδπ hB hd hMmax hdstar left north S T t ht hclass hwin v hlim
  obtain ⟨rB,hrB,hB',H',HB⟩:=cornerStatic_edge_density_quotient_uniform v hv1 H0 hzero hodd₀ hodd₁ hc hC hsine
  let r:=min (rA/2) rB
  have hr':0<r:=lt_min (by positivity) hrB
  have hAr:r≤rA/2:=min_le_left _ _
  have hBr:r≤rB:=min_le_right _ _
  let R:=rA/16
  have hR:0<R:=by dsimp [R];positivity
  let Z:=radialOpenCylinder4 rA (-rA) rA
  let U:=ball (0:E₄) (8*R)
  have hUZ:U⊆Z:=by
    have h:=density_ball_in_cylinder hrA
    change ball (0:E₄) (8*(rA/16))⊆radialOpenCylinder4 rA (-rA) rA
    rwa [show 8*(rA/16)=rA/2 by ring]
  have hCoeff:∀t0:ℝ,∀upper:Bool,let g:=staticEdgeCoefficient v t0 upper
      let A:=Icc (-rA) rA×ˢIcc (-rA) rA
      ContinuousOn g A∧∀w∈A,0≤g w∧g w≤2*C:=by
    intro t0 upper g A
    obtain ⟨_,_,_,_,_,_,hg,hgB,_,_,_,_,_,_⟩:=HA t0 upper
    exact ⟨hg,fun w hw=>⟨(by positivity : 0≤4*c/Real.pi).trans (hgB w hw).1,(hgB w hw).2⟩⟩
  obtain ⟨N1,hN1,hm1⟩:=hQUniform 1 one_pos
  obtain ⟨N20,hN20,hm20⟩:=hQUniform 20 (by norm_num)
  have HF1:=cornerStatic_radial_uniform_force_bounds v σ hrA hA hC hσ.continuousOn hCoeff one_pos hN1 hm1
  have HF20:=cornerStatic_radial_uniform_force_bounds v σ hrA hA hC hσ.continuousOn hCoeff (by norm_num:0<(20:ℝ)) hN20 hm20
  let M:=volume.real Z*(2*C)
  let J:=rA^2*(surfaceMeasure 3).real univ*(2*C)^(1:ℝ)*N1
  let P0:=rA^2*(surfaceMeasure 3).real univ*(2*C)^(20:ℝ)*N20
  let P:=P0^(1/20:ℝ)
  have hM:0≤M:=by dsimp [M];positivity
  have hJ:0≤J:=by dsimp [J];positivity
  have hP0:0≤P0:=by dsimp [P0];positivity
  have hP:0≤P:=Real.rpow_nonneg hP0 _
  have hpq:(20:ℝ).HolderConjugate (20/19:ℝ):=Real.holderConjugate_iff.mpr (by norm_num)
  obtain ⟨K,HK⟩:=weak_poisson_local_C1_holder_uniform (n:=4) (by norm_num)
    (by norm_num : (4:ℝ)<20) hpq hR hM hP hJ
  refine ⟨r,hr', (show r≤rA by linarith).trans hA,K,?_⟩
  intro t0 upper gp u4 f
  let Qe:=cornerStaticPotential Λ Dstar σ∘staticEdgeOrbitChart t0 upper
  let F:=lift4 (fun w=>Qe w*gp w)
  let A:=Icc (-rA) rA×ˢIcc (-rA) rA
  obtain ⟨_,_,_,_,_,_,hg,hgB,_,_,hFI,hH1,hsol,hFM⟩:=HA t0 upper
  have hmap:MapsTo radialPoint4 Z A:=by
    intro z hz
    change ‖radialProj4 z‖<rA∧z 3∈Ioo (-rA) rA at hz
    exact ⟨⟨by change -rA≤‖radialProj4 z‖;linarith [norm_nonneg (radialProj4 z)],hz.1.le⟩,
      ⟨hz.2.1.le,hz.2.2.le⟩⟩
  have huC:ContinuousOn u4 Z:=hg.comp radialPoint4_continuous.continuousOn hmap
  have huI:IntegrableOn u4 U:=by
    have :IsFiniteMeasure (volume.restrict U):=isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
    exact (hH1.1.mono_measure (Measure.restrict_mono hUZ le_rfl)).integrable (by norm_num)
  have hFb:IntegrableOn (fun z=>-F z) U:=(hFI.mono_set hUZ).neg
  have hFL:MemLp (fun z=>-F z) (ENNReal.ofReal 20) (volume.restrict U):=
    ((hFM 20 (by norm_num)).2.mono_measure (Measure.restrict_mono hUZ le_rfl)).neg
  have hF20:IntegrableOn (fun z=>|F z|^(20:ℝ)) Z∧
      (∫z in Z,|F z|^(20:ℝ))≤P0:=(HF20 t0 upper).2.2
  have hF1:IntegrableOn (fun z=>|F z|^(1:ℝ)) Z∧
      (∫z in Z,|F z|^(1:ℝ))≤J:=(HF1 t0 upper).2.2
  have hIU:IntegrableOn (fun _:E₄=>2*C) U:=integrableOn_const measure_ball_lt_top.ne
  have hIZ:IntegrableOn (fun _:E₄=>2*C) Z:=integrableOn_const (radialOpenCylinder4_measure_ne_top _ _ _)
  have hUM:(∫z in U,|u4 z|)≤M:=by
    calc
      _≤∫z in U,2*C:=setIntegral_mono_on huI.abs hIU measurableSet_ball (fun z hz=>by
        have H:=hgB (radialPoint4 z) (hmap (hUZ hz))
        change |gp (radialPoint4 z)|≤2*C
        rw [abs_of_nonneg ((by positivity : 0≤4*c/Real.pi).trans H.1)]
        exact H.2)
      _≤∫z in Z,2*C:=setIntegral_mono_set hIZ (Eventually.of_forall fun _=>mul_nonneg (by norm_num) hC) hUZ.eventuallySubset
      _=M:=by rw [setIntegral_const];rfl
  have hFP:(∫z in U,|-F z|^(20:ℝ))^(1/20:ℝ)≤P:=by
    simp only [abs_neg]
    apply Real.rpow_le_rpow (integral_nonneg fun _=>Real.rpow_nonneg (abs_nonneg _) _) _ (by norm_num)
    exact (setIntegral_mono_set hF20.1 (Eventually.of_forall fun _=>Real.rpow_nonneg (abs_nonneg _) _)
      hUZ.eventuallySubset).trans hF20.2
  have hFJ:(∫z in U,|-F z|)≤J:=by
    simp only [abs_neg]
    have hF1':IntegrableOn (fun z=>|F z|) Z∧(∫z in Z,|F z|)≤J:=by simpa only [Real.rpow_one] using hF1
    exact (setIntegral_mono_set hF1'.1 (Eventually.of_forall fun _=>abs_nonneg _) hUZ.eventuallySubset).trans hF1'.2
  have hw:∀φ,IsSmoothTestOn U φ→(∫z,u4 z*Δ φ z)=∫z,(-F z)*φ z:=by
    intro φ hφ
    exact scalar_one_weak_poisson hsol φ ⟨hφ.1,hφ.2.1,hφ.2.2.trans hUZ⟩
  obtain ⟨w,hwc,hwAE,hwB,hwH⟩:=HK (0:E₄) u4 (fun z=>-F z) huI hFb hFL hUM hFP hFJ hw
  have hBZ:ball (0:E₄) R⊆Z:=(ball_subset_ball (by linarith)).trans hUZ
  have he:EqOn u4 w (ball (0:E₄) R):=
    Measure.eqOn_open_of_ae_eq hwAE isOpen_ball (huC.mono hBZ) hwc.continuous.continuousOn
  have hUC:ContDiffOn ℝ 1 u4 (ball (0:E₄) (r/8)):=
    (hwc.contDiffOn.congr he).mono (ball_subset_ball (by dsimp [R];linarith))
  have hsub:closedBall (0:E₄) (r/16)⊆ball (0:E₄) R:=closedBall_subset_ball (by dsimp [R];linarith)
  have hD(z:E₄)(hz:z∈closedBall (0:E₄) (r/16)):fderiv ℝ u4 z=fderiv ℝ w z:=
    (he.eventuallyEq_of_mem (isOpen_ball.mem_nhds (hsub hz))).fderiv_eq
  have hUB:∀z∈closedBall (0:E₄) (r/16),|u4 z|≤K∧‖fderiv ℝ u4 z‖≤K:=by
    intro z hz
    rw [he (hsub hz),hD z hz]
    simpa only [Real.norm_eq_abs] using hwB z (ball_subset_closedBall (hsub hz))
  have hUH:HolderOnWith K (4/5:ℝ≥0) (fderiv ℝ u4) (closedBall (0:E₄) (r/16)):=by
    have Hexp:Real.toNNReal (1-(4:ℝ)/20)=(4/5:ℝ≥0):=by ext;norm_num
    change HolderOnWith K (Real.toNNReal (1-(4:ℝ)/20)) (fderiv ℝ w) (closedBall (0:E₄) R) at hwH
    rw [Hexp] at hwH
    intro x hx y hy
    rw [hD x hx,hD y hy]
    exact hwH x (ball_subset_closedBall (hsub hx)) y (ball_subset_closedBall (hsub hy))
  obtain ⟨_,_,_,_,_,heven,hposg⟩:=HB t0 upper
  have hBsub:Icc (-r) r⊆Icc (-rB) rB:=fun x hx=>⟨by linarith [hx.1],hx.2.trans hBr⟩
  have hEV:∀s∈Icc (-r) r,∀d∈Icc (-r) r,gp (-d,s)=gp (d,s):=
    fun s hs d hd=>heven s (hBsub hs) d (hBsub hd)
  have hs:=signedRadialDensity_C1_holder_of_lift4 hr' gp hEV hUC hUH
  have hGrad:=signed_density_section_grad_bound hr' gp hEV hUC (fun z hz=>(hUB z hz).2)
  refine ⟨hUC,hUB,hUH,hs.1,?_,hs.2.1,hs.2.2⟩
  intro z hz
  have hn:‖z‖≤r/16:=by simpa only [mem_closedBall,dist_zero_right] using hz
  have hCz(i:Fin 2):z i∈Icc (-rB) rB:=abs_le.mp ((microscopic_coordinate_abs_le z i).trans (by linarith))
  have hG:=hposg (microscopicEuclidean (z 1,z 0)) ⟨hCz 1,hCz 0⟩
  exact ⟨hG.1,hG.2,hGrad z hz⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
