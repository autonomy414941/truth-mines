/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeDilationJetExtension5
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

@[expose] public noncomputable section

open Filter Finset Function Set Matrix
open scoped ContDiff InnerProductSpace Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

def nativeDilationSpatialCLM5 (S : CompactT2HorizonShell3) (h : ℝ) (x : Vec5) : Vec5→L[ℝ] Vec4 :=
  (fderiv ℝ (nativeDilation4 S h) (proj4 x)).comp spatialProj45CLM

lemma nativeDilationSpatialCLM_apply5 (S : CompactT2HorizonShell3) (h : ℝ) (x w : Vec5) :
    nativeDilationSpatialCLM5 S h x w=nativeDilationSpatialDerivative5 S h x w := by
  unfold nativeDilationSpatialCLM5 nativeDilationSpatialDerivative5
  rw [ContinuousLinearMap.comp_apply,spatialProj45CLM_apply]

def nativeDilationTangentCLM5 (S : CompactT2HorizonShell3) (h : ℝ) (x : Vec5) : Vec5→L[ℝ] Vec5 :=
  embed04CLM.comp ((tangentProj4CLM S (nativeDilation4 S h (proj4 x))).comp (nativeDilationSpatialCLM5 S h x))

lemma nativeDilationTangentCLM_apply5 (S : CompactT2HorizonShell3) (h : ℝ) (x w : Vec5) :
    nativeDilationTangentCLM5 S h x w=embed4_5 0 (nativeDilationTangent5 S h x w) := by
  unfold nativeDilationTangentCLM5 nativeDilationTangent5
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,embed04CLM_apply,
    tangentProj4CLM_apply,nativeDilationSpatialCLM_apply5]

def nativeDilationNormalCLM5 (S : CompactT2HorizonShell3) (x : Vec5) : Vec5→L[ℝ] ℝ :=
  (innerSL ℝ (S.gradR4 (proj4 x))).comp spatialProj45CLM

lemma nativeDilationNormalCLM_apply5 (S : CompactT2HorizonShell3) (x w : Vec5) :
    nativeDilationNormalCLM5 S x w=⟪S.gradR4 (proj4 x),proj4 w⟫_ℝ := by
  unfold nativeDilationNormalCLM5
  rw [ContinuousLinearMap.comp_apply,spatialProj45CLM_apply,innerSL_apply_apply]

def nativeDilationCrossCLM5 (S : CompactT2HorizonShell3) (g : Sym2Field5)
    (B : Fin 4→Vec5→ℝ) (h : ℝ) (x : Vec5) : Vec5→L[ℝ] ℝ :=
  calR5 S g x • ((∑ i : Fin 4,B i (nativeDilationProfilePoint5 S h x) • proj4CLM i).comp
    (nativeDilationSpatialCLM5 S h x))+nativeDilationNormalCLM5 S x

lemma nativeDilationCrossCLM_apply5 (S : CompactT2HorizonShell3) (g : Sym2Field5)
    (B : Fin 4→Vec5→ℝ) (h : ℝ) (x w : Vec5) :
    nativeDilationCrossCLM5 S g B h x w=
      calR5 S g x*boostMixedCoeff5 B (nativeDilationProfilePoint5 S h x)
        (embed4_5 0 (nativeDilationSpatialDerivative5 S h x w))+
        ⟪S.gradR4 (proj4 x),proj4 w⟫_ℝ := by
  unfold nativeDilationCrossCLM5 boostMixedCoeff5
  rw [_root_.add_apply,_root_.smul_apply,ContinuousLinearMap.comp_apply,
    nativeDilationNormalCLM_apply5,nativeDilationSpatialCLM_apply5,proj4_embed4_5]
  congr 2
  simp [Fin.sum_univ_four,proj4CLM,mul_comm]

lemma nativeDilationProfilePair_linear5 (S : CompactT2HorizonShell3) (g : Sym2Field5)
    (A : Vec5→ℝ) (B : Fin 4→Vec5→ℝ) (h : ℝ) (x u v : Vec5) :
    nativeDilationProfilePair5 S g A B h x u v=
      u 0*v 0*(calR5 S g x)^2*A (nativeDilationProfilePoint5 S h x)+
      u 0*nativeDilationCrossCLM5 S g B h x v+
      v 0*nativeDilationCrossCLM5 S g B h x u+
      bilinForm5 (g (nativeDilationProfilePoint5 S h x))
        (nativeDilationTangentCLM5 S h x u) (nativeDilationTangentCLM5 S h x v) := by
  unfold nativeDilationProfilePair5
  rw [nativeDilationCrossCLM_apply5,nativeDilationCrossCLM_apply5,
    nativeDilationTangentCLM_apply5,nativeDilationTangentCLM_apply5]

def nativeDilationBilin5 (S : CompactT2HorizonShell3) (g : Sym2Field5)
    (A : Vec5→ℝ) (B : Fin 4→Vec5→ℝ) (h : ℝ) (x : Vec5) : Vec5→ₗ[ℝ] Vec5→ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (nativeDilationProfilePair5 S g A B h x)
    (by
      intro a b c
      simp only [nativeDilationProfilePair_linear5,map_add,PiLp.add_apply,bilinForm5_add_left]
      ring)
    (by
      intro t a b
      simp only [nativeDilationProfilePair_linear5,map_smul,PiLp.smul_apply,smul_eq_mul,bilinForm5_smul_left]
      ring)
    (by
      intro a b c
      simp only [nativeDilationProfilePair_linear5,map_add,PiLp.add_apply,bilinForm5_add_right]
      ring)
    (by
      intro t a b
      simp only [nativeDilationProfilePair_linear5,map_smul,PiLp.smul_apply,smul_eq_mul,bilinForm5_smul_right]
      ring)

lemma nativeDilationProfilePair_matrix5 (S : CompactT2HorizonShell3) (g : Sym2Field5)
    (A : Vec5→ℝ) (B : Fin 4→Vec5→ℝ) (h : ℝ) (x u v : Vec5) :
    bilinForm5 (nativeDilationProfileMetric5 S g A B h x) u v=
      nativeDilationProfilePair5 S g A B h x u v := by
  let F := nativeDilationBilin5 S g A B h x
  change _=F u v
  conv_rhs => arg 1; rw [vec5_eq_sum_basis u]
  rw [map_sum]
  simp only [LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
  conv_rhs => arg 2; ext i; arg 2; arg 2; rw [vec5_eq_sum_basis v]
  simp only [map_sum,map_smul,smul_eq_mul,Finset.mul_sum]
  unfold bilinForm5 nativeDilationProfileMetric5
  refine Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>?_
  change _=u i*(v j*nativeDilationProfilePair5 S g A B h x (basisVec5 i) (basisVec5 j))
  ring

lemma nativeDilation4_zero_eq5 (S : CompactT2HorizonShell3) :
    nativeDilation4 S 0=retractSection S := by
  funext X; unfold nativeDilation4 retractSection
  simp [sub_eq_add_neg,neg_smul]

lemma nativeDilation4_zero_normal5 (S : CompactT2HorizonShell3) {X : Vec4}
    (hx : X∈S.U_shell) :
    fderiv ℝ (nativeDilation4 S 0) X (S.gradR4 X)=0 := by
  let q := retractSection S X
  let r := S.r_fn X
  have hq := retractSection_mem S hx
  have hr := abs_lt.mp (S.r_bounds X hx)
  have hY : radialRay S r q=X := S.retract_ray_eq X hx
  have hc : HasDerivAt (fun t : ℝ=>radialRay S t q) (S.gradR4 q) r := by
    simpa [radialRay] using (((hasDerivAt_id r).smul_const (S.gradR4 q)).const_add q)
  have hD' : DifferentiableAt ℝ (retractSection S) (radialRay S r q) := by
    rw [hY]; exact ((retractSection_smooth S).contDiffAt (S.isOpen_shell.mem_nhds hx)).differentiableAt (by simp)
  have hd := hD'.hasFDerivAt.comp_hasDerivAt r hc
  have he : (fun t=>retractSection S (radialRay S t q))=ᶠ[𝓝 r] fun _=>q := by
    filter_upwards [isOpen_Ioo.mem_nhds hr] with t ht
    exact retractSection_radialRay S hq ht
  have hh := (hd.congr_of_eventuallyEq he.symm).unique (hasDerivAt_const r q)
  have hν : S.gradR4 q=S.gradR4 X := (gradR4_retract_eq S hx).symm
  rw [hY,hν] at hh
  simpa [nativeDilation4_zero_eq5] using hh

lemma nativeDilation4_zero_kernel5 (S : CompactT2HorizonShell3) {X : Vec4}
    (hx : X∈S.U_shell) {w : Vec4}
    (hR : fderiv ℝ (nativeDilation4 S 0) X w=0)
    (hr : ⟪S.gradR4 X,w⟫_ℝ=0) : w=0 := by
  rw [nativeDilation4_zero_eq5] at hR
  have hq := retractSection_mem S hx
  have hr' := ((S.smooth_r.contDiffAt (S.isOpen_shell.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hQ := ((retractSection_smooth S).contDiffAt (S.isOpen_shell.mem_nhds hx)).differentiableAt (by simp)
  have hν := ((S.contDiffOn_gradR4.contDiffAt (S.isOpen_shell.mem_nhds hq.1)).differentiableAt (by simp)).hasFDerivAt
  have hνQ := hν.comp X hQ.hasFDerivAt
  have h := hQ.hasFDerivAt.add (hr'.smul hνQ)
  have he : (fun z=>retractSection S z+S.r_fn z • S.gradR4 (retractSection S z))=ᶠ[𝓝 X] id := by
    filter_upwards [S.isOpen_shell.mem_nhds hx] with z hz
    exact S.retract_ray_eq z hz
  change HasFDerivAt (fun z=>retractSection S z+S.r_fn z • S.gradR4 (retractSection S z)) _ X at h
  have hh := DFunLike.congr_fun ((h.congr_of_eventuallyEq he.symm).unique (hasFDerivAt_id X)) w
  have hdr : fderiv ℝ S.r_fn X w=0 := (radialGradient_dot S X w).trans hr
  simp only [_root_.add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.smulRight_apply,
    _root_.smul_apply,hR,hdr,map_zero,zero_smul,smul_zero,add_zero,ContinuousLinearMap.id_apply] at hh
  exact hh.symm

/-- At zero dilation scale, the metric profile is a nonsingular
bilinear form. The proof uses the native null pair and the genuine
positive section tangent metric, also at collapsed torus orbits. -/
theorem nativeDilationProfile_nonsing_zero5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    (A : Vec5→ℝ) (B : Fin 4→Vec5→ℝ)
    {x : Vec5} (hx : x∈S.collarDomain5) (ht : x 0=0) :
    (nativeDilationProfileMetric5 S g A B 0 x).det≠0 := by
  let X := proj4 x
  let q := retractSection S X
  let y := nativeDilationProfilePoint5 S 0 x
  let T := nativeDilationTangentCLM5 S 0 x
  let C := nativeDilationCrossCLM5 S g B 0 x
  have hq := retractSection_mem S hx
  have hy : y=embed4_5 0 q := by unfold y nativeDilationProfilePoint5; rw [ht,nativeDilation4_zero_eq5]
  have hsep (u : Vec5) (h : ∀ v : Vec5,nativeDilationProfilePair5 S g A B 0 x u v=0) : u=0 := by
    let n := embed4_5 0 (S.gradR4 X)
    have hn0 : n 0=0 := rfl
    have hnX : proj4 n=S.gradR4 X := proj4_embed4_5 _ _
    have hnD : nativeDilationSpatialDerivative5 S 0 x n=0 := by
      unfold nativeDilationSpatialDerivative5; rw [hnX]
      exact nativeDilation4_zero_normal5 S hx
    have hnT : T n=0 := by
      unfold T; rw [nativeDilationTangentCLM_apply5]
      unfold nativeDilationTangent5
      rw [hnD]; simp [CompactT2HorizonShell3.tangentProj4,embed4_5,mkVec5]
    have hnC : C n=1 := by
      unfold C; rw [nativeDilationCrossCLM_apply5,hnD,hnX,S.inner_gradR4_self hx]
      simp [boostMixedCoeff5,proj4_embed4_5]
    have hu0 : u 0=0 := by
      have hn := h n
      rw [nativeDilationProfilePair_linear5] at hn
      change u 0*n 0*(calR5 S g x)^2*A y+u 0*C n+n 0*C u+bilinForm5 (g y) (T u) (T n)=0 at hn
      rw [hn0,hnC,hnT] at hn
      simpa [bilinForm5] using hn
    have hTu : T u=0 := by
      have he := h u
      rw [nativeDilationProfilePair_linear5,hu0] at he
      change 0*0*(calR5 S g x)^2*A y+0*C u+0*C u+bilinForm5 (g y) (T u) (T u)=0 at he
      simp only [zero_mul,zero_add] at he
      let w := nativeDilationSpatialDerivative5 S 0 x u
      have hw : ⟪S.gradR4 q,w⟫_ℝ=0 := by
        have hh := nativeDilation4_deriv_normal S (h:=0) (by norm_num) hx (proj4 u)
        rw [zero_mul] at hh
        change ⟪S.gradR4 (nativeDilation4 S 0 X),w⟫_ℝ=0 at hh
        rw [nativeDilation4_zero_eq5] at hh
        exact hh
      have htU : T u=embed4_5 0 w := by
        unfold T; rw [nativeDilationTangentCLM_apply5]
        unfold nativeDilationTangent5; rw [nativeDilation4_zero_eq5]
        change embed4_5 0 (S.tangentProj4 q w)=embed4_5 0 w
        simp [CompactT2HorizonShell3.tangentProj4,hw]
      by_contra hn
      have hwne : w≠0 := fun hz=>hn (by rw [htU,hz]; ext i; fin_cases i <;> simp [embed4_5,mkVec5])
      have hpos := D.section_spacelike q hq w hw hwne
      rw [hy,htU] at he
      exact hpos.ne' he
    have hDu : nativeDilationSpatialDerivative5 S 0 x u=0 := by
      let w := nativeDilationSpatialDerivative5 S 0 x u
      have hw : ⟪S.gradR4 q,w⟫_ℝ=0 := by
        have hh := nativeDilation4_deriv_normal S (h:=0) (by norm_num) hx (proj4 u)
        rw [zero_mul] at hh
        change ⟪S.gradR4 (nativeDilation4 S 0 X),w⟫_ℝ=0 at hh
        rw [nativeDilation4_zero_eq5] at hh
        exact hh
      have hTu' := hTu
      unfold T at hTu'
      rw [nativeDilationTangentCLM_apply5] at hTu'
      unfold nativeDilationTangent5 at hTu'
      rw [nativeDilation4_zero_eq5] at hTu'
      change embed4_5 0 (S.tangentProj4 q w)=0 at hTu'
      have he := congrArg proj4 hTu'
      rw [proj4_embed4_5,show proj4 (0:Vec5)=0 by ext i; fin_cases i <;> simp [proj4,mkVec4]] at he
      simpa [CompactT2HorizonShell3.tangentProj4,hw] using he
    have huC : C u=0 := by
      have he := h (basisVec5 0)
      rw [nativeDilationProfilePair_linear5,hu0] at he
      change 0*(basisVec5 0) 0*(calR5 S g x)^2*A y+0*C (basisVec5 0)+
        (basisVec5 0) 0*C u+bilinForm5 (g y) (T u) (T (basisVec5 0))=0 at he
      rw [hTu] at he
      simpa [basisVec5,EuclideanSpace.single,bilinForm5] using he
    have huN : ⟪S.gradR4 X,proj4 u⟫_ℝ=0 := by
      unfold C at huC
      rw [nativeDilationCrossCLM_apply5,hDu] at huC
      simpa [boostMixedCoeff5,proj4_embed4_5] using huC
    have huX := nativeDilation4_zero_kernel5 S hx hDu huN
    ext i; fin_cases i
    · exact hu0
    · exact congrFun (congrArg WithLp.ofLp huX) (0:Fin 4)
    · exact congrFun (congrArg WithLp.ofLp huX) (1:Fin 4)
    · exact congrFun (congrArg WithLp.ofLp huX) (2:Fin 4)
    · exact congrFun (congrArg WithLp.ofLp huX) (3:Fin 4)
  apply (Matrix.separatingLeft_iff_det_ne_zero).mp
  rw [Matrix.separatingLeft_def]
  intro u hu
  let U : Vec5 := (WithLp.equiv 2 (Fin 5→ℝ)).symm u
  have hU : U=0 := hsep U fun v=>by
    rw [←nativeDilationProfilePair_matrix5]
    have he := hu v.ofLp
    simp [bilinForm5,dotProduct,Matrix.mulVec,Finset.mul_sum,U] at he ⊢
    calc
      _ = ∑ i : Fin 5,∑ j : Fin 5,u i*(nativeDilationProfileMetric5 S g A B 0 x i j*v j) :=
        Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>by ring
      _ = 0 := he
  exact congrArg WithLp.ofLp hU

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
