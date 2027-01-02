/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerStaticDensityC1Holder
import all TruthMines.Results.KerrDeSitterUniqueness.LocalDiskSemilinearInitial
import Mathlib.Tactic

/-! # The signed regular density profile at the collapsed edge

The true linear isometric section of the four-dimensional radial
lift identifies its C¹ field with the original even signed density
quotient. The actual normal derivative vanishes by differentiating
the evenness identity at the edge. No higher boundary regularity or
uniform derivative constant is concluded.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric Function
open scoped Topology ContDiff NNReal ENNReal Laplacian BigOperators
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- The actual signed normal and time section of the radial lift. -/
def staticDensitySection4:E₂→L[ℝ]E₄:=
  ({toFun:=fun z=>WithLp.toLp 2 ![z 0,0,0,z 1]
    map_add':=by intro x y;ext i;fin_cases i <;> simp
    map_smul':=by intro a z;ext i;fin_cases i <;> simp}:E₂→ₗ[ℝ]E₄).toContinuousLinearMap

theorem staticDensitySection4_norm (z:E₂):‖staticDensitySection4 z‖=‖z‖:=by
  have E:‖staticDensitySection4 z‖^2=‖z‖^2:=by
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Fin.sum_univ_four,Fin.sum_univ_two]
    simp [staticDensitySection4,Real.norm_eq_abs,sq_abs]
  nlinarith [norm_nonneg (staticDensitySection4 z),norm_nonneg z]

theorem staticDensitySection4_radialPoint (z:E₂):
    radialPoint4 (staticDensitySection4 z)=(|z 0|,z 1):=by
  have h:=radialNorm4_sq (staticDensitySection4 z)
  have he:‖radialProj4 (staticDensitySection4 z)‖^2=(z 0)^2:=by
    simpa [staticDensitySection4] using h
  apply Prod.ext
  · change ‖radialProj4 (staticDensitySection4 z)‖=|z 0|
    nlinarith [he,sq_abs (z 0),abs_nonneg (z 0),norm_nonneg (radialProj4 (staticDensitySection4 z))]
  · rfl

/-- The genuine signed Euclidean profile in normal-first coordinates. -/
def signedRadialDensity (g:OrbitPlane→ℝ)(z:E₂):ℝ:=g (z 0,z 1)

/-- A C¹ radial lift and the original even signed coefficient
give a C¹ signed field by the actual linear isometric section.
The true normal derivative vanishes at the fixed edge. -/
theorem signedRadialDensity_C1_holder_of_lift4 {r:ℝ}(hr:0<r)
    (g:OrbitPlane→ℝ)
    (heven:∀s∈Icc (-r) r,∀d∈Icc (-r) r,g (-d,s)=g (d,s))
    (hl:ContDiffOn ℝ 1 (lift4 g) (ball (0:E₄) (r/8)))
    {K:ℝ≥0}(hH:HolderOnWith K (4/5:ℝ≥0) (fderiv ℝ (lift4 g)) (closedBall (0:E₄) (r/16))):
    ContDiffOn ℝ 1 (signedRadialDensity g) (ball (0:E₂) (r/8))∧
    HolderOnWith K (4/5:ℝ≥0) (fderiv ℝ (signedRadialDensity g)) (closedBall (0:E₂) (r/16))∧
    ∀s:ℝ,|s|≤r/16→partialDeriv 0 (signedRadialDensity g) (microscopicEuclidean (0,s))=0:=by
  let J:=staticDensitySection4
  let u:=lift4 g
  let f:=signedRadialDensity g
  let U:=ball (0:E₂) (r/8)
  let W:=closedBall (0:E₂) (r/16)
  have hJ:‖J‖≤1:=by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro z;rw [one_mul,staticDensitySection4_norm]
  have hdist(x y:E₂):dist (J x) (J y)=dist x y:=by
    rw [dist_eq_norm,dist_eq_norm,←map_sub,staticDensitySection4_norm]
  have hU:MapsTo J U (ball (0:E₄) (r/8)):=by
    intro z hz
    change dist (J z) 0<r/8
    rw [←map_zero J,hdist]
    exact hz
  have hW:MapsTo J W (closedBall (0:E₄) (r/16)):=by
    intro z hz
    change dist (J z) 0≤r/16
    rw [←map_zero J,hdist]
    exact hz
  have hWU:W⊆U:=closedBall_subset_ball (by linarith)
  have hcoords(z:E₂)(hz:z∈U)(i:Fin 2):z i∈Icc (-r) r:=by
    have H:=microscopic_coordinate_abs_le z i
    have hn:‖z‖<r/8:=by
      change z∈ball (0:E₂) (r/8) at hz
      simpa only [mem_ball,dist_zero_right] using hz
    exact abs_le.mp (H.trans (by linarith))
  have he:EqOn f (u∘J) U:=by
    intro z hz
    change g (z 0,z 1)=g (radialPoint4 (J z))
    rw [staticDensitySection4_radialPoint]
    by_cases h:0≤z 0
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg (lt_of_not_ge h)]
      exact (heven (z 1) (hcoords z hz 1) (z 0) (hcoords z hz 0)).symm
  have hfc:ContDiffOn ℝ 1 f U:=(hl.comp J.contDiff.contDiffOn hU).congr he
  have hD(z:E₂)(hz:z∈U):fderiv ℝ f z=(fderiv ℝ u (J z)).comp J:=by
    have Nh:f=ᶠ[𝓝 z]u∘J:=he.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)
    rw [Nh.fderiv_eq,fderiv_comp z ((hl.contDiffAt (isOpen_ball.mem_nhds (hU hz))).differentiableAt one_ne_zero) J.differentiableAt,J.fderiv]
  refine ⟨hfc,?_,?_⟩
  · apply holder_from_dist
    intro x hx y hy
    have H:=hH.dist_le (hW hx) (hW hy)
    rw [hdist,dist_eq_norm] at H
    rw [dist_eq_norm,hD x (hWU hx),hD y (hWU hy),
      show ((fderiv ℝ u (J x)).comp J)-((fderiv ℝ u (J y)).comp J)=
        (fderiv ℝ u (J x)-fderiv ℝ u (J y)).comp J by ext w;rfl]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hJ).trans H)
  · intro s hs
    let z:=microscopicEuclidean (0,s)
    have hz:z∈U:=by
      change dist z 0<r/8
      rw [dist_zero_right]
      exact (microscopicEuclidean_norm_le (0,s)).trans_lt (by simp;linarith)
    have hs':s∈Icc (-r) r:=abs_le.mp (hs.trans (by linarith))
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
      filter_upwards [Ioo_mem_nhds (by linarith: -r<0) hr] with d hd
      change g (-d,s)=g (d,s)
      exact heven s hs' d ⟨hd.1.le,hd.2.le⟩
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

/-- Actual positive-window signed density quotient at the two true
edges, including its vanishing normal derivative. The radius is
uniform; the derivative Hölder constants remain local. -/
theorem nativeCornerD0Normalized_positive_limit_signed_density_C1_holder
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
      (cornerPackedRect a b 0 (Real.pi/2))):
    ∃r>0,r≤Real.pi/8∧∀t0:ℝ,∀upper:Bool,
      let gp:=staticEdgeCoefficient v t0 upper
      let f:=signedRadialDensity gp
      ContDiffOn ℝ 1 f (ball (0:E₂) (r/8))∧
      (∀z∈closedBall (0:E₂) (r/16),4*c/Real.pi≤f z∧f z≤2*C)∧
      (∀s:ℝ,|s|≤r/16→partialDeriv 0 f (microscopicEuclidean (0,s))=0)∧
      ∃K:ℝ≥0,HolderOnWith K (4/5:ℝ≥0) (fderiv ℝ f) (closedBall (0:E₂) (r/16)):=by
  obtain ⟨rA,hrA,hA,HA⟩:=nativeCornerD0Normalized_positive_limit_density_radial_C1_holder
    hΛ hr hry hrδ hδ hδπ hB hd hMmax hdstar hDstar left north S T t ht hclass hwin
      v p σ hlim hv1 hv hp hσ hpos hzero hodd₀ hodd₁ hc hC hsine hQ hP hE hQmom
  have H0:=nativeCornerD0Normalized_positive_limit_uniform_edge_holder
    hΛ hr hry hrδ hδ hδπ hB hd hMmax hdstar left north S T t ht hclass hwin v hlim
  obtain ⟨rB,hrB,hB',H,HB⟩:=cornerStatic_edge_density_quotient_uniform v hv1 H0 hzero hodd₀ hodd₁ hc hC hsine
  let r:=min rA rB
  have hr':0<r:=lt_min hrA hrB
  have hAr:r≤rA:=min_le_left _ _
  have hBr:r≤rB:=min_le_right _ _
  refine ⟨r,hr',hAr.trans hA,?_⟩
  intro t0 upper gp f
  obtain ⟨_,_,_,_,_,heven,hposg⟩:=HB t0 upper
  obtain ⟨hAC,K,hAH⟩:=HA t0 upper
  have hsub:Icc (-r) r⊆Icc (-rB) rB:=fun x hx=>⟨by linarith [hx.1],hx.2.trans hBr⟩
  have hEV:∀s∈Icc (-r) r,∀d∈Icc (-r) r,gp (-d,s)=gp (d,s):=by
    intro s hs d hd
    exact heven s (hsub hs) d (hsub hd)
  have hs:=signedRadialDensity_C1_holder_of_lift4 hr' gp hEV (hAC.mono (ball_subset_ball (by linarith)))
    (hAH.mono (closedBall_subset_closedBall (by linarith)))
  refine ⟨hs.1,?_,hs.2.2,K,hs.2.1⟩
  intro z hz
  have hn:‖z‖≤r/16:=by simpa only [mem_closedBall,dist_zero_right] using hz
  have hCz(i:Fin 2):z i∈Icc (-rB) rB:=abs_le.mp ((microscopic_coordinate_abs_le z i).trans (by linarith))
  exact hposg (microscopicEuclidean (z 1,z 0)) ⟨hCz 1,hCz 0⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
