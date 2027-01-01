/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerPositiveLimitConformalOddWeak
public import TruthMines.Results.KerrDeSitterUniqueness.NativePlanarProductWeakPoisson
import Mathlib.Tactic

/-! # Quantitative local representatives of the actual scalar difference

The genuine signed weak equation with fourth source moments gives a
C¹ representative with derivative exponent 1/4 on each fixed-radius
ball. On the positive side the representative agrees with the actual
smooth difference and its derivative. In particular the original
conformal field has a genuine two-sided value bound and gradient bound
in the positive inward strip. No original boundary value is identified.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric Function
open scoped Topology ContDiff ENNReal NNReal Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- Actual common-radius local quantitative representatives. The
pointwise identification is only made on the genuine positive strip. -/
theorem staticCornerConformalDifference_odd_local_rep
    {r R N₁ N₄:ℝ}(hr:0<r)(hR:0<R)(hRr:8*R≤r)(hN₁:0≤N₁)(hN₄:0≤N₄)
    (u:E₂→ℝ)(hu:ContDiffOn ℝ ∞ u (nativeCornerStrip 0 r))
    (hweak:∀φ:E₂→ℝ,IsSmoothTestOn (nativeCornerStrip (-r) r) φ→
      (∫z,zeroTraceOddExtension r u z*Δ φ z)=∫z,zeroTraceOddExtension r (Δ u) z*φ z)
    (hMom:∀t:ℝ,let A:=ball (microscopicEuclidean (t,0)) (8*R)
      let w:=zeroTraceOddExtension r u
      let f:=zeroTraceOddExtension r (Δ u)
      IntegrableOn w A∧(∫z in A,|w z|)≤2*N₁∧
      IntegrableOn f A∧(∫z in A,|f z|)≤2*(r+N₄)∧
      MemLp f (ENNReal.ofReal 4) (volume.restrict A)∧
      (∫z in A,|f z|^(4:ℝ))≤2*N₄):
    ∃C:ℝ≥0,∀t:ℝ,
      let c:=microscopicEuclidean (t,0)
      let O:=ball c (3*R/4)∩nativeCornerStrip 0 r
      ∃v:E₂→ℝ,ContDiff ℝ 1 v∧
        zeroTraceOddExtension r u=ᵐ[volume.restrict (ball c (3*R/4))]v∧
        (∀z∈closedBall c (R/2),|v z|≤(C:ℝ)∧‖fderiv ℝ v z‖≤(C:ℝ))∧
        HolderOnWith C (1/4:ℝ≥0) (fderiv ℝ v) (closedBall c (R/2))∧
        EqOn u v O∧(∀z∈O,fderiv ℝ u z=fderiv ℝ v z):=by
  let w:=zeroTraceOddExtension r u
  let f:=zeroTraceOddExtension r (Δ u)
  let P:ℝ:=(2*N₄)^(1/4:ℝ)
  have hP:0≤P:=Real.rpow_nonneg (by positivity) _
  obtain ⟨C,HC⟩:=ClassicalPoisson.planar_weak_poisson_C1_holder_uniform
    (p:=4) (q:=4/3) (R:=R) (M:=2*N₁) (P:=P) (J:=2*(r+N₄))
    (by norm_num) (Real.holderConjugate_iff.mpr (by norm_num)) hR
    (by positivity) hP (by positivity)
  refine ⟨C,?_⟩
  intro t c O
  let A:=ball c (8*R)
  have hs:A⊆nativeCornerStrip (-r) r:=by
    intro z hz
    have hd:‖z-c‖<8*R:=hz
    have H:=microscopic_coordinate_abs_le (z-c) 1
    change |z 1-0|≤‖z-c‖ at H
    rw [sub_zero] at H
    have J:=abs_lt.mp (H.trans_lt hd)
    exact ⟨by linarith [J.1],by linarith [J.2]⟩
  obtain ⟨hw,hwb,hf,hfb,hfm,hf4⟩:=hMom t
  have hweakA(φ:E₂→ℝ)(hφ:IsSmoothTestOn A φ):
      (∫z,w z*Δ φ z)=∫z,f z*φ z:=
    hweak φ ⟨hφ.1,hφ.2.1,hφ.2.2.trans hs⟩
  have hpBound:(∫z in A,|f z|^(4:ℝ))^(1/(4:ℝ))≤P:=
    Real.rpow_le_rpow (setIntegral_nonneg measurableSet_ball (fun _ _=>Real.rpow_nonneg (abs_nonneg _) _)) hf4 (by norm_num)
  obtain ⟨v,hv,hae,hvb,hH,hLocal⟩:=HC c w f hw hf hfm hwb hpBound hfb hweakA
  have hO:IsOpen O:=isOpen_ball.inter (nativeCornerStrip_open _ _)
  have hEq:EqOn w u O:=fun z hz=>zeroTraceOddExtension_positive u hz.2
  have hc:ContinuousOn w O:=(hu.continuousOn.mono inter_subset_right).congr hEq
  obtain ⟨hEqv,_,hDv⟩:=hLocal O hO inter_subset_left hc
  have hh:HolderOnWith C (1/4:ℝ≥0) (fderiv ℝ v) (closedBall c (R/2)):=by
    have E:Real.toNNReal (1-3/(4:ℝ))=(1/4:ℝ≥0):=by ext;norm_num
    simpa only [E] using hH
  refine ⟨v,hv,hae,fun z hz=>⟨by simpa [Real.norm_eq_abs] using (hvb z hz).1,(hvb z hz).2⟩,hh,?_ ,?_⟩
  · exact hEq.symm.trans hEqv
  · intro z hz
    have H:w=ᶠ[𝓝 z] u:=by filter_upwards [hO.mem_nhds hz] with y hy;exact hEq hy
    rw [←H.fderiv_eq]
    exact hDv z hz

/-- Actual original conformal field bounds on the positive strip,
without assigning any new value to that field on the edge. -/
theorem staticCornerConformalDifference_sigma_bounds_of_local_rep
    {r R M W L D:ℝ}(hR:0<R)(hRr:R/2<r)
    (v σ h:E₂→ℝ)(upper:Bool)(C:ℝ≥0)
    (hσ:ContDiffOn ℝ ∞ σ (nativeCornerStrip 0 (Real.pi/2)))
    (hrπ:r≤Real.pi/8)
    (hh:ContDiffOn ℝ 1 h (nativeCornerStrip (-(2*r)) (2*r)))
    (hG:ContDiffOn ℝ 1 (staticEdgeGlobalLogDensity v upper) (nativeCornerStrip (-(2*r)) (2*r)))
    (hB:∀z:E₂,|z 1|≤2*r→|h z|≤M∧‖fderiv ℝ h z‖≤W)
    (hBG:∀z:E₂,|z 1|≤2*r→|staticEdgeGlobalLogDensity v upper z|≤L∧‖fderiv ℝ (staticEdgeGlobalLogDensity v upper) z‖≤D)
    (hu:ContDiffOn ℝ ∞ (staticCornerConformalDifference v σ h upper) (nativeCornerStrip 0 r))
    (hLocal:∀t:ℝ,
      let c:=microscopicEuclidean (t,0)
      let O:=ball c (3*R/4)∩nativeCornerStrip 0 r
      let u:=staticCornerConformalDifference v σ h upper
      ∃w:E₂→ℝ,(∀z∈closedBall c (R/2),|w z|≤(C:ℝ)∧‖fderiv ℝ w z‖≤(C:ℝ))∧
        EqOn u w O∧(∀z∈O,fderiv ℝ u z=fderiv ℝ w z)):
    ∀z∈nativeCornerStrip 0 (R/2),
      let E:=polarAffine 0 (cornerNormalOffset upper) upper
      |σ (E z)|≤(C:ℝ)+L+M∧‖fderiv ℝ σ (E z)‖≤(C:ℝ)+D+W:=by
  intro z hz E
  let c:=microscopicEuclidean (z 0,0)
  let u:=staticCornerConformalDifference v σ h upper
  let G:=staticEdgeGlobalLogDensity v upper
  let U:=nativeCornerStrip 0 r
  let V:=nativeCornerStrip (-(2*r)) (2*r)
  have he:z-c=microscopicEuclidean (0,z 1):=by
    ext i
    fin_cases i <;> simp [c,microscopicEuclidean]
  have hd:dist z c≤z 1:=by
    rw [dist_eq_norm,he]
    exact (microscopicEuclidean_norm_le (0,z 1)).trans_eq (by simp [abs_of_pos hz.1])
  have hzB:z∈closedBall c (R/2):=hd.trans hz.2.le
  have hzU:z∈U:=⟨hz.1,hz.2.trans hRr⟩
  have hzV:z∈V:=⟨by linarith [hz.1],by linarith [hz.2]⟩
  have hzO:z∈ball c (3*R/4)∩U:=⟨by change dist z c<3*R/4;linarith [hz.2],hzU⟩
  have hd':|z 1|≤2*r:=by rw [abs_of_pos hz.1];linarith [hz.2]
  obtain ⟨w,hBw,hEq,hDer⟩:=hLocal (z 0)
  have hval:|u z|≤(C:ℝ):=by
    change |staticCornerConformalDifference v σ h upper z|≤(C:ℝ)
    rw [hEq hzO]
    exact (hBw z hzB).1
  have hgrad:‖fderiv ℝ u z‖≤(C:ℝ):=by rw [hDer z hzO];exact (hBw z hzB).2
  have hE:z∈U→E z∈nativeCornerStrip 0 (Real.pi/2):=by
    intro hz'
    change 0<E z 1∧E z 1<Real.pi/2
    rw [(polarAffine_coords 0 (cornerNormalOffset upper) upper z).2]
    cases upper <;> simp [cornerNormalOffset] <;> constructor <;> linarith [hz'.1,hz'.2,Real.pi_pos]
  have hσa:=hσ.contDiffAt ((nativeCornerStrip_open _ _).mem_nhds (hE hzU))
  have hua:ContDiffAt ℝ ∞ u z:=hu.contDiffAt ((nativeCornerStrip_open _ _).mem_nhds hzU)
  have hha:ContDiffAt ℝ 1 h z:=hh.contDiffAt ((nativeCornerStrip_open _ _).mem_nhds hzV)
  have hGa:ContDiffAt ℝ 1 G z:=hG.contDiffAt ((nativeCornerStrip_open _ _).mem_nhds hzV)
  have hId:σ∘E=u+G-h:=by
    funext x
    change σ (E x)=(σ (E x)+h x-G x)+G x-h x
    ring
  have hIdD:fderiv ℝ (σ∘E) z=fderiv ℝ u z+fderiv ℝ G z-fderiv ℝ h z:=by
    rw [hId]
    exact (((hua.differentiableAt (by simp)).hasFDerivAt.add
      (hGa.differentiableAt (by simp)).hasFDerivAt).sub
      (hha.differentiableAt (by simp)).hasFDerivAt).fderiv
  have hIdN:‖fderiv ℝ σ (E z)‖=‖fderiv ℝ (σ∘E) z‖:=
    (polarAffine_fderiv_norm _ _ _ (hσa.differentiableAt (by simp))).symm
  refine ⟨?_,?_⟩
  · have H:σ (E z)=u z+G z-h z:=congrFun hId z
    rw [H]
    calc
      _≤|u z+G z|+|h z|:=abs_sub _ _
      _≤(C:ℝ)+L+M:=by linarith [abs_add_le (u z) (G z),(hBG z hd').1,(hB z hd').1]
  · rw [hIdN,hIdD]
    calc
      _≤‖fderiv ℝ u z+fderiv ℝ G z‖+‖fderiv ℝ h z‖:=norm_sub_le _ _
      _≤(C:ℝ)+D+W:=by linarith [norm_add_le (fderiv ℝ u z) (fderiv ℝ G z),(hBG z hd').2,(hB z hd').2]

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
