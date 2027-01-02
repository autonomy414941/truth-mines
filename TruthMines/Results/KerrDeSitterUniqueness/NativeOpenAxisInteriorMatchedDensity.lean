/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeOpenAxisReferenceDensityAnchor
public import TruthMines.Results.KerrDeSitterUniqueness.NativeOpenAxisCurrentGeometry

/-! # Actual matched density and first jet away from the ordinary axis

On a fixed positive inward band the physical logarithmic density
gradient has the existing uniform interior bound. Its integral along
a genuine segment to an already matched interior anchor controls
the actual density ratio. A true local exponential chain rule then
bounds its first derivative in precisely the same reference gauge.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory Function
open scoped Topology ContDiff
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- Uniform literal matched density and its Euclidean derivative on
the fixed positive interior band of the ordinary-axis chart. -/
theorem nativeOpenAxis_matched_interior_density_bounds {Λ J r0 d_in : ℝ}
    (hΛ : 0<Λ) (hJ : J≠0) (hr : 0<r0) (hry : r0≤Real.pi/2)
    (hd : 0<d_in) (hdR : d_in≤r0/2048) :
    ∃D≥0,∀ (S : Space) (T : GlobalTwist S) (north : Bool) (c : ℝ),
      S.Λ=Λ → T.J=J → r0≤S.μ*Real.pi/2 → r0/4≤c → c≤S.μ*Real.pi-r0/4 →
      let R:=r0/2048
      let Dref:=nativeOpenAxisReferenceDisk (r0/4)
      let f:=(fun p=>Real.log (S.U p*S.V p))∘nativeOpenAxisChart S north c
      let m:=(∫z in Dref,f z)/volume.real Dref
      let u:=nativeOpenAxisMatchedDensity S north c m
      ∀z:E₂,z 0∈Icc (-2*R) (2*R) → z 1∈Icc d_in (2*R) →
        u z≤D∧‖fderiv ℝ u z‖≤D := by
  let R:=r0/2048
  let ε:=min (d_in/2) (r0/8192)
  have hR:0<R:=by positivity
  have hε:0<ε:=lt_min (by positivity) (by positivity)
  have hεd:ε≤d_in/2:=min_le_left _ _
  have hεr:ε≤r0/8192:=min_le_right _ _
  have hεπ:ε<Real.pi/2:=by linarith [Real.pi_pos,hry]
  obtain ⟨C,hC,H⟩:=nativeInterior_density_harnack_gradient hΛ hJ hε hεπ
    (show 0<ε/16 by positivity) (show 4*(ε/16)≤ε/2 by linarith)
  obtain ⟨L,hL,Hanchor⟩:=nativeOpenAxis_reference_density_anchor_bounds hΛ hJ hr hry hd hdR
  let K₀:=8*R*C+L
  let D:=Real.exp K₀*(1+C)
  refine ⟨D,by dsimp [D];positivity,?_⟩
  intro S T north c hS hT hrx hc hc' R' Dref f m u z hz0 hz1
  let A:=nativeOpenAxisAffine north c
  let g:=fun p:E₂=>Real.log (physicalCoord S T 0 p)
  let K:=euclideanPlane ⁻¹' (Icc (-2*R) (2*R)×ˢIcc d_in (2*R))
  have hKc:Convex ℝ K:=((convex_Icc _ _).prod (convex_Icc _ _)).linear_preimage euclideanPlane.toLinearMap
  have hKm(p:E₂)(hp:p∈K):p 0∈Icc (-2*R) (2*R)∧p 1∈Icc d_in (2*R):=hp
  have hAw(p:E₂)(hp:p∈K): A p 0∈Icc ε (S.μ*Real.pi-ε)∧A p 1∈Icc ε (Real.pi-ε):=by
    have h:=hKm p hp
    obtain ⟨h0,h1⟩:=polarAffine_coords c (if north then 0 else Real.pi) (!north) p
    change (polarAffine c (if north then 0 else Real.pi) (!north) p) 0∈_∧
      (polarAffine c (if north then 0 else Real.pi) (!north) p) 1∈_
    rw [h0,h1]
    dsimp [R] at h
    constructor
    · exact ⟨by linarith [hc,h.1.1],by linarith [hc',h.1.2]⟩
    · cases north <;> simp <;> constructor <;> linarith [h.2.1,h.2.2,Real.pi_pos]
  have hAi(p:E₂)(hp:p∈K):A p∈interiorDomain2 S:=by
    have h:=hAw p hp
    change (A p 0,A p 1)∈Ioo (0:ℝ) (S.μ*Real.pi)×ˢIoo (0:ℝ) Real.pi
    exact ⟨⟨by linarith [h.1.1],by linarith [h.1.2]⟩,⟨by linarith [h.2.1],by linarith [h.2.2]⟩⟩
  have hf:f=g∘A:=by
    funext p
    change Real.log (S.U (physicalTargetPoint S (A p))*S.V (physicalTargetPoint S (A p)))=
      Real.log ((actualTargetBackground S T).ρ (physicalTargetPoint S (A p)))
    exact congrArg Real.log (congrFun (nativeRegularFields_rho S T) (physicalTargetPoint S (A p))).symm
  have hgD(p:E₂)(hp:p∈K):ContDiffAt ℝ ∞ g (A p):=
    ((physicalCoord_smoothOn S T 0).contDiffAt ((interiorDomain2_open S).mem_nhds (hAi p hp))).log
      (physicalCoord_rho_pos S T (hAi p hp)).ne'
  have hfs(p:E₂)(hp:p∈K):ContDiffAt ℝ ∞ f p:=by
    rw [hf]
    exact (hgD p hp).comp p (polarAffine_smooth c (if north then 0 else Real.pi) (!north)).contDiffAt
  have hfg(p:E₂)(hp:p∈K):‖fderiv ℝ f p‖≤C:=by
    rw [hf]
    change ‖fderiv ℝ (g∘polarAffine c (if north then 0 else Real.pi) (!north)) p‖≤C
    rw [polarAffine_fderiv_norm c (if north then 0 else Real.pi) (!north)
      ((hgD p hp).differentiableAt (by simp))]
    exact ((H S T (A p) hS hT (hAw p hp).1 (hAw p hp).2).2
      (A p) (mem_closedBall_self (by positivity))).2.2
  have hn(p:E₂)(hp:p∈K):‖p‖≤4*R:=by
    have h:=hKm p hp
    have E:p=microscopicEuclidean (p 0,p 1):=by ext i;fin_cases i<;>rfl
    conv_lhs=>rw [E]
    have Q:=microscopicEuclidean_norm_le ((p 0,p 1):OrbitPlane)
    change ‖microscopicEuclidean (p 0,p 1)‖≤|p 0|+|p 1| at Q
    rw [abs_of_pos (hd.trans_le h.2.1)] at Q
    exact Q.trans (by have h0:|p 0|≤2*R:=abs_le.mpr ⟨by linarith [h.1.1],h.1.2⟩;linarith [h.2.2])
  have hzK:z∈K:=⟨hz0,hz1⟩
  let w:=microscopicEuclidean (z 0,d_in)
  have hwK:w∈K:=by
    change (z 0,d_in)∈Icc (-2*R) (2*R)×ˢIcc d_in (2*R)
    exact ⟨hz0,le_rfl,by change d_in≤2*R;dsimp [R];linarith [hdR,hr]⟩
  have hanchor:=Hanchor S T north c hS hT hrx ⟨hc,hc'⟩ (z 0) hz0
  have hmean:|f w-m|≤L:=hanchor.1
  have hdiff:|f z-f w|≤C*(8*R):=by
    have H:=hKc.norm_image_sub_le_of_norm_fderiv_le
      (fun p hp=>(hfs p hp).differentiableAt (by simp)) hfg hwK hzK
    have hd':‖z-w‖≤8*R:=(norm_sub_le _ _).trans (by linarith [hn z hzK,hn w hwK])
    simpa only [Real.norm_eq_abs] using H.trans (mul_le_mul_of_nonneg_left hd' (by linarith:C≥0))
  have hb:|f z-m|≤K₀:=by
    calc
      _=|(f z-f w)+(f w-m)|:=by congr 1;ring
      _≤|f z-f w|+|f w-m|:=abs_add_le _ _
      _≤_:=by dsimp [K₀];linarith [hdiff,hmean]
  have hpos:0<nativeCurrentDensity S (nativeOpenAxisChart S north c z):=
    mul_pos (U_pos S (physicalTargetPoint_mem_exterior S (hAi z hzK)))
      (V_pos S (physicalTargetPoint_mem_exterior S (hAi z hzK)))
  have hρc:Continuous (nativeCurrentDensity S∘nativeOpenAxisChart S north c):=
    (nativeCurrentDensity_smooth S).continuous.comp (nativeOpenAxisChart_smooth S north c).continuous
  have heq(p:E₂)(hp:0<nativeCurrentDensity S (nativeOpenAxisChart S north c p)):
      u p=Real.exp (f p-m):=by
    change (Real.exp m)⁻¹*nativeCurrentDensity S (nativeOpenAxisChart S north c p)=
      Real.exp (Real.log (nativeCurrentDensity S (nativeOpenAxisChart S north c p))-m)
    rw [Real.exp_sub,Real.exp_log hp,div_eq_mul_inv,mul_comm]
  have hE:u=ᶠ[𝓝 z] fun p=>Real.exp (f p-m):=by
    filter_upwards [((isOpen_lt continuous_const hρc).mem_nhds hpos)] with p hp
    exact heq p hp
  have hV:Real.exp (f z-m)≤Real.exp K₀:=Real.exp_le_exp.mpr ((le_abs_self _).trans hb)
  have hder:‖fderiv ℝ u z‖≤Real.exp K₀*C:=by
    rw [hE.fderiv_eq,((hfs z hzK).differentiableAt (by simp)).hasFDerivAt.sub_const m |>.exp.fderiv]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul hV (hfg z hzK) (norm_nonneg _) (Real.exp_pos _).le
  refine ⟨?_,?_⟩
  · rw [heq z hpos]
    exact hV.trans (by dsimp [D];nlinarith [Real.exp_pos K₀,hC])
  · exact hder.trans (by dsimp [D];nlinarith [Real.exp_pos K₀])

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
