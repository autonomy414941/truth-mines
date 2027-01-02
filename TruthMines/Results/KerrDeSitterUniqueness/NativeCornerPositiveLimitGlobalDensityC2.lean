/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerStaticGlobalDensityC2
import Mathlib.Tactic

/-! # Actual selected conformal field and global C² density

The original limit supplies the verified uniform weak equations
and first-derivative estimates. The selected new conformal field
is used without any change to it. The genuine quotient is C²,
its radial PDE holds through the axis, and the actual density
factor and positive bounded coefficient persist on one strip. -/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric Function
open scoped Topology ContDiff NNReal ENNReal Laplacian
open TruthMines.Core.Analysis
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Analysis.EllipticRegularity.DivergenceEllipticOp
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

set_option maxHeartbeats 1000000 in
theorem nativeCornerD0Normalized_positive_limit_global_density_C2_of_selected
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
    (hlimq:∀K:Set E₂,IsCompact K→K⊆nativeCornerStrip (-(Real.pi/2)) Real.pi→
      TendstoUniformlyOn (fun n=>nativeCornerD0NormalizedDensity (S n) (T n) left north r0 (t n)) v atTop K∧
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
    (hD:Tendsto (fun n=>nativeCornerDensityMoment (S n) (T n) left north r0 (t n)) atTop (𝓝 Dstar))
    (hlimp:∀K:Set E₂,IsCompact K→K⊆nativeCornerStrip 0 (Real.pi/2)→
      TendstoUniformlyOn (fun n=>nativeCornerD0NormalizedP (S n) (T n) left north r0 (t n)) p atTop K∧
      TendstoUniformlyOn (fun n=>fderiv ℝ (nativeCornerD0NormalizedP (S n) (T n) left north r0 (t n))) (fderiv ℝ p) atTop K∧
      TendstoUniformlyOn (fun n=>nativeCornerD0NormalizedSigma (S n) (T n) left north r0 (t n)) σ atTop K∧
      TendstoUniformlyOn (fun n=>fderiv ℝ (nativeCornerD0NormalizedSigma (S n) (T n) left north r0 (t n))) (fderiv ℝ σ) atTop K)
    {R M W:ℝ}(hR:0<R)(hM:0≤M)(hW:0≤W)
    (conf:Bool→E₂→ℝ)
    (hSc:∀upper:Bool,ContDiffOn ℝ 1 (conf upper) (nativeCornerStrip (-R/2) (R/2)))
    (hBSc:∀upper:Bool,∀z:E₂,|z 1|≤R/4→|conf upper z|≤M∧‖fderiv ℝ (conf upper) z‖≤W)
    (heSc:∀upper:Bool,∀z∈nativeCornerStrip 0 (R/2),
      conf upper z=σ (polarAffine 0 (cornerNormalOffset upper) upper z)):
    ∃a>0,a≤Real.pi/8∧∀upper:Bool,
      let g:=staticEdgeGlobalCoefficient v upper
      let V:=nativeCornerStrip (-a/2) (a/2)
      ContDiffOn ℝ 2 g V∧
      (∀s:ℝ,∃K:ℝ≥0,HolderOnWith K (1/4:ℝ≥0) (iteratedFDeriv ℝ 2 g)
        (closedBall (microscopicEuclidean (s,0)) (a/2)))∧
      (∀z∈V,g (microscopicEuclidean (z 0,-z 1))=g z)∧
      (∀z∈V,4*c/Real.pi≤g z∧g z≤2*C)∧
      (∀z∈V,v (polarAffine 0 (cornerNormalOffset upper) upper z)=z 1*g z)∧
      (∀s:ℝ,g (microscopicEuclidean (s,0))=cornerInwardDerivative v upper s)∧
      (∀t0:ℝ,let u:=staticCornerGlobalDensityRadial4 v upper t0
        ContDiffOn ℝ 2 u (ball (0:E₄) a)∧
        (∃U:BoundedHolder E₄ ℝ 2 (1/4:ℝ≥0),EqOn U u (ball (0:E₄) a))∧
        (∀z∈ball (0:E₄) a,Δ u z= -staticCornerEvenPotential4 Λ Dstar t0 (conf upper) z*u z)):=by
  let U:=nativeCornerStrip 0 (Real.pi/2)
  let V:=nativeCornerStrip (-(Real.pi/2)) Real.pi
  have hUV:U⊆V:=fun z hz=>⟨by linarith [hz.1,Real.pi_pos],by linarith [hz.2,Real.pi_pos]⟩
  have hlim:=fun K hK hKV=>(hlimq K hK hKV).2
  have hlimReg(K:Set E₂)(hK:IsCompact K)(hKU:K⊆U):
      TendstoUniformlyOn (fun n=>nativeCornerD0NormalizedDensity (S n) (T n) left north r0 (t n)) v atTop K∧
      TendstoUniformlyOn (fun n=>fderiv ℝ (nativeCornerD0NormalizedDensity (S n) (T n) left north r0 (t n))) (fderiv ℝ v) atTop K∧
      TendstoUniformlyOn (fun n=>nativeCornerD0NormalizedP (S n) (T n) left north r0 (t n)) p atTop K∧
      TendstoUniformlyOn (fun n=>fderiv ℝ (nativeCornerD0NormalizedP (S n) (T n) left north r0 (t n))) (fderiv ℝ p) atTop K:=
    ⟨(hlimq K hK (hKU.trans hUV)).1,(hlimq K hK (hKU.trans hUV)).2,
      (hlimp K hK hKU).1,(hlimp K hK hKU).2.1⟩
  have hlimσ:=fun K hK hKU=>(hlimp K hK hKU).2.2.1
  have hE(a b:ℝ)(upper:Bool)(_hab:a<b):
      let K:=cornerPackedRect a b (if upper then Real.pi/4 else 0) (if upper then Real.pi/2 else Real.pi/4)
      let h:=cornerStaticRegularField v p upper
      IntegrableOn (fun z=>(h z)^2) K∧IntegrableOn (fun z=>‖planarGradient h z‖^2) K:=by
    have H:=nativeCornerD0Normalized_regular_limit_finite_energy hΛ hr hry hrδ hδ hδπ hB hd hMmax
      left north S T t ht hclass v p (hv.of_le (by simp)) (hp.of_le (by simp)) hpos hlimReg a b upper
    exact ⟨H.1,H.2.1⟩
  have hQall(k:ℝ)(hk:0<k):=
    nativeCorner_positive_limit_potential_moments hΛ hr hry hrδ hδ hδπ hB hd hMmax hDstar hk
      left north S T t ht hclass hD σ hσ.continuousOn hlimσ
  obtain ⟨rA,hrA,hA,HA,HWeak⟩:=nativeCornerD0Normalized_positive_limit_uniform_radial_weak
    hΛ hr hry hrδ hδ hδπ hB hd hMmax hdstar hDstar left north S T t ht hclass hwin v p σ hlim
    hv1 hv hp hσ hpos hzero hodd₀ hodd₁ hc hC hsine hQ hP hE (fun k hk=>(hQall k hk).2)
  obtain ⟨rC,hrC,hCπ,K,HC⟩:=nativeCornerD0Normalized_positive_limit_uniform_density_C1_holder
    hΛ hr hry hrδ hδ hδπ hB hd hMmax hdstar hDstar left north S T t ht hclass hwin v p σ hlim
    hv1 hv hp hσ hpos hzero hodd₀ hodd₁ hc hC hsine hQ hP hE
    (fun k hk=>(hQall k hk).2) (fun k hk=>(hQall k hk).1)
  have H0:=nativeCornerD0Normalized_positive_limit_uniform_edge_holder
    hΛ hr hry hrδ hδ hδπ hB hd hMmax hdstar left north S T t ht hclass hwin v hlim
  obtain ⟨rB,hrB,hBπ,HB,HEven⟩:=cornerStatic_edge_density_quotient_uniform v hv1 H0 hzero hodd₀ hodd₁ hc hC hsine
  let a:=min (rA/8) (min (rC/64) (min rB (min (R/64) (1/8))))
  have ha:0<a:=lt_min (by positivity) (lt_min (by positivity) (lt_min hrB (lt_min (by positivity) (by norm_num))))
  have haA:a≤rA/8:=min_le_left _ _
  have haC:a≤rC/64:=(min_le_right _ _).trans (min_le_left _ _)
  have haB:a≤rB:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have haR:a≤R/64:=(min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ha1:a≤1/8:=(min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have haπ:a≤Real.pi/8:=haB.trans hBπ
  refine ⟨a,ha,haπ,?_⟩
  intro upper g V
  have hLoc(t0:ℝ):
      let u:=lift4 (staticEdgeCoefficient v t0 upper)
      ContDiffOn ℝ 2 u (ball (0:E₄) a)∧
      (∃U:BoundedHolder E₄ ℝ 2 (1/4:ℝ≥0),EqOn U u (ball (0:E₄) a))∧
      (∀z∈ball (0:E₄) a,Δ u z= -staticCornerEvenPotential4 Λ Dstar t0 (conf upper) z*u z):=by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hsol,_⟩:=HWeak t0 upper
    obtain ⟨hu,hBu,hHu,_,_,_,_⟩:=HC t0 upper
    exact staticCorner_density_radial_C2_at_radius hΛ hDstar hR hrA ha
      (by linarith:8*a≤R/4) (by linarith:2*a≤rA/2) (by linarith:4*a≤1)
      hM hW v σ (conf upper) t0 upper K (hSc upper) (hBSc upper) (heSc upper)
      (hu.mono (ball_subset_ball (by linarith))) (fun z hz=>hBu z (closedBall_subset_closedBall (by linarith) hz))
      (hHu.mono (closedBall_subset_closedBall (by linarith))) hsol
  have hBsub:Icc (-a) a⊆Icc (-rB) rB:=fun x hx=>⟨by linarith [hx.1],hx.2.trans haB⟩
  have hEV(t0 s:ℝ)(hs:s∈Icc (-a) a)(d:ℝ)(hd:d∈Icc (-a) a):
      staticEdgeCoefficient v t0 upper (-d,s)=staticEdgeCoefficient v t0 upper (d,s):=
    (HEven t0 upper).2.2.2.2.2.1 s (hBsub hs) d (hBsub hd)
  obtain ⟨hG,hGH,hGE⟩:=staticEdgeGlobalCoefficient_C2_of_local v hv1 upper ha
    (haπ.trans (by linarith [Real.pi_pos])) hEV (fun t0=>(hLoc t0).2.1)
  have hcoord(z:E₂)(hz:z∈V):|z 1|≤a:=by
    have J:=abs_lt.mpr ⟨by linarith [hz.1],hz.2⟩
    linarith
  have hshift(z:E₂)(hz:z∈V):staticEdgeCoefficient v (z 0) upper (z 1,0)=g z:=by
    change staticEdgeCoefficient v (z 0) upper (z 1,0)=staticEdgeCoefficient v 0 upper (z 1,z 0)
    simpa only [add_zero] using staticEdgeCoefficient_time_shift v hv1 (z 0) 0 (z 1) upper
      ((hcoord z hz).trans (haπ.trans (by linarith [Real.pi_pos])))
  have hmem(z:E₂)(hz:z∈V):(z 1,0)∈Icc (-rA) rA×ˢIcc (-rA) rA:=
    ⟨abs_le.mp ((hcoord z hz).trans (by linarith)),⟨by linarith,hrA.le⟩⟩
  refine ⟨hG,hGH,hGE,?_,?_,?_,?_⟩
  · intro z hz
    rw [←hshift z hz]
    exact (HWeak (z 0) upper).2.2.2.2.2.2.2.1 _ (hmem z hz)
  · intro z hz
    rw [←hshift z hz]
    have hE:polarAffine 0 (cornerNormalOffset upper) upper z=
        staticEdgeOrbitChart (z 0) upper (z 1,0):=by
      rw [staticEdgeOrbitChart_coords]
      ext i;fin_cases i
      · change (polarAffine 0 (cornerNormalOffset upper) upper z) 0=z 0+0
        rw [(polarAffine_coords _ _ _ _).1];ring
      · change (polarAffine 0 (cornerNormalOffset upper) upper z) 1=(if upper then Real.pi/2-z 1 else z 1)
        rw [(polarAffine_coords _ _ _ _).2]
        cases upper <;> simp [cornerNormalOffset,sub_eq_add_neg]
    rw [hE]
    exact (HWeak (z 0) upper).2.2.2.2.2.2.2.2.1 _ (hmem z hz)
  · intro s
    change staticEdgeCoefficient v 0 upper (0,s)=cornerInwardDerivative v upper s
    rw [staticEdgeCoefficient_axis_eq v hv1 0 s upper,zero_add]
  · intro t0 u
    let u₀:=lift4 (staticEdgeCoefficient v t0 upper)
    have hEq:EqOn u u₀ (ball (0:E₄) a):=staticCornerGlobalDensityRadial4_eq v hv1 upper t0
      (haπ.trans (by linarith [Real.pi_pos]))
    obtain ⟨hU,⟨U,hUeq⟩,hPDE⟩:=hLoc t0
    refine ⟨hU.congr hEq,⟨U,hUeq.trans hEq.symm⟩,?_⟩
    intro z hz
    rw [(InnerProductSpace.laplacian_congr_nhds (hEq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz))).eq_of_nhds,hEq hz]
    exact hPDE z hz

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
