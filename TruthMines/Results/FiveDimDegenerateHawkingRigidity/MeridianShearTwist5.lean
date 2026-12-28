/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.MeridianShearAngularDeriv5

@[expose] public noncomputable section

open Filter Finset Function Matrix Metric Real Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

/-- The true extension of the horizon torus generator, fixed on every
radial level by the global ambient circle actions. -/
def nativeTorusField5 (Ω₁ Ω₂ : ℝ) (x : Vec5) : Vec5 :=
  embed4_5 0 (stationaryTorusGen4 Ω₁ Ω₂ (proj4 x))

lemma nativeTorusField5_smooth (Ω₁ Ω₂ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (nativeTorusField5 Ω₁ Ω₂) := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 5=>ℝ)
  have h : ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec5 => fun i => nativeTorusField5 Ω₁ Ω₂ x i) := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i
    · exact contDiff_const
    · exact (contDiff_const.mul (proj5CLM 2).contDiff).neg
    · exact contDiff_const.mul (proj5CLM 1).contDiff
    · exact (contDiff_const.mul (proj5CLM 4).contDiff).neg
    · exact contDiff_const.mul (proj5CLM 3).contDiff
  exact e.symm.contDiff.comp h

lemma nativeTorusField5_deriv (Ω₁ Ω₂ : ℝ) (x v : Vec5) :
    fderiv ℝ (nativeTorusField5 Ω₁ Ω₂) x v=nativeTorusField5 Ω₁ Ω₂ v := by
  have hd := (nativeTorusField5_smooth Ω₁ Ω₂).differentiable (by simp) x
  ext i
  have he := DFunLike.congr_fun
    ((proj5CLM i).hasFDerivAt.comp x hd.hasFDerivAt).fderiv v
  change fderiv ℝ (fun z => nativeTorusField5 Ω₁ Ω₂ z i) x v=
    fderiv ℝ (nativeTorusField5 Ω₁ Ω₂) x v i at he
  rw [←he]
  fin_cases i <;>
    simp [nativeTorusField5,stationaryTorusGen4,proj4,mkVec4,embed4_5,mkVec5,
      fderiv_const_mul,fderiv_neg,ContinuousLinearMap.fderiv,proj5CLM]

lemma nativeTorusField5_radial_deriv_tangent (S : CompactT2HorizonShell3) (Ω₁ Ω₂ : ℝ) (x : Vec5) :
    @inner ℝ Vec4 _ (S.gradR4 (proj4 x))
      (proj4 (fderiv ℝ (nativeTorusField5 Ω₁ Ω₂) x (S.radialDir5 x)))=0 := by
  rw [nativeTorusField5_deriv,nativeTorusField5,proj4_embed4_5,CompactT2HorizonShell3.radialDir5,proj4_embed4_5]
  simp [stationaryTorusGen4,PiLp.inner_apply,Fin.sum_univ_four,mkVec4]
  ring

def torusTwistPairScalar (g : Sym2Field5) (Ω₁ Ω₂ : ℝ) (x : Vec5) : ℝ :=
  bilinForm5 (g x) (horizonNullGen5 x) (nativeTorusField5 Ω₁ Ω₂ x)

lemma torusTwistPairScalar_smooth {S : CompactT2HorizonShell3} {g : Sym2Field5}
    (hg : SatisfiesEinsteinVacuum5 g S.collarDomain5) (Ω₁ Ω₂ : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (torusTwistPairScalar g Ω₁ Ω₂) S.collarDomain5 := by
  have he : torusTwistPairScalar g Ω₁ Ω₂=fun x => ∑ i : Fin 5,g x 0 i*nativeTorusField5 Ω₁ Ω₂ x i := by
    funext x
    simp [torusTwistPairScalar,bilinForm5,horizonNullGen5,basisVec5,EuclideanSpace.single,Fin.sum_univ_five]
  rw [he]
  exact ContDiffOn.sum fun i _ => (hg.smooth 0 i).mul
    (((proj5CLM i).contDiff.comp (nativeTorusField5_smooth Ω₁ Ω₂)).contDiffOn)

lemma horizon_twist_torus_eq_radialScalar
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimJetHorizonCollarData S g Ω₁ Ω₂) {x : Vec5} (hx : x∈S.horizonSet5) :
    S.horizonTwistForm5 g x (nativeTorusField5 Ω₁ Ω₂ x)=
      -S.radialDeriv5 (torusTwistPairScalar g Ω₁ Ω₂) x := by
  let s := nativeTorusField5 Ω₁ Ω₂
  let L := S.radialDir5 x
  let w := fderiv ℝ s x L
  have hz : bilinForm5 (g x) (horizonNullGen5 x) w=0 := by
    apply D.horizon_null_normal _ hx
    · unfold w s
      rw [nativeTorusField5_deriv]
      simp [nativeTorusField5,embed4_5,mkVec5]
    · exact nativeTorusField5_radial_deriv_tangent S Ω₁ Ω₂ x
  have hcomp (i : Fin 5) : fderiv ℝ (fun z => s z i) x L=w i := by
    rw [show (fun z => s z i)=(proj5CLM i) ∘ s from rfl,fderiv_comp x (proj5CLM i).differentiableAt
      ((nativeTorusField5_smooth Ω₁ Ω₂).differentiable (by simp) x),ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.fderiv]
    rfl
  have he : torusTwistPairScalar g Ω₁ Ω₂=fun z => ∑ i : Fin 5,g z 0 i*s z i := by
    funext z
    simp [torusTwistPairScalar,s,bilinForm5,horizonNullGen5,basisVec5,EuclideanSpace.single,Fin.sum_univ_five]
  rw [MeridianShear5.radialDeriv5_eq_fderiv,he,fderiv_fun_sum]
  · rw [ContinuousLinearMap.sum_apply]
    have hterm (i : Fin 5) :
        fderiv ℝ (fun z => g z 0 i*s z i) x L =
          fderiv ℝ (fun z => g z 0 i) x L*s x i+g x 0 i*w i := by
      have hdg := ((D.vacuum.smooth 0 i).contDiffAt (S.isOpen_collarDomain5.mem_nhds hx.1)).differentiableAt (by simp)
      have hds := ((proj5CLM i).contDiff.comp (nativeTorusField5_smooth Ω₁ Ω₂)).differentiable (by simp) x
      rw [fderiv_mul hdg hds,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.smul_apply,hcomp]
      simp [mul_comm,add_comm]
    simp_rw [hterm]
    rw [sum_add_distrib]
    have hw : ∑ i : Fin 5,g x 0 i*w i=0 := by
      simpa [bilinForm5,horizonNullGen5,basisVec5,EuclideanSpace.single,Fin.sum_univ_five] using hz
    rw [hw,add_zero,horizonTwistForm_coeff D.vacuum hx.1]
    have hfd (i : Fin 5) :
        fderiv ℝ (fun z => g z 0 i) x L=∑ j : Fin 5,L j*pderiv5 j (fun z => g z 0 i) x := by
      conv_lhs => rw [vec5_eq_sum_proj_basis L]
      simp [map_sum,map_smul,smul_eq_mul,pderiv5,Coordinate.partialAlong]
    simp_rw [hfd,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    rfl
  · intro i _
    exact (((D.vacuum.smooth 0 i).contDiffAt (S.isOpen_collarDomain5.mem_nhds hx.1)).differentiableAt (by simp)).mul
      (((proj5CLM i).contDiff.comp (nativeTorusField5_smooth Ω₁ Ω₂)).differentiable (by simp) x)

namespace MeridianShear5

variable {S : CompactT2HorizonShell3} (Q : MeridianShear5 S)

lemma metric_torus_twist {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimJetHorizonCollarData S g Ω₁ Ω₂) (hΩ₁ : Ω₁≠0) (hIrr : Irrational (Ω₂/Ω₁))
    (hκ : ∀ x∈S.horizonSet5,S.horizonSurfaceGravity5 g x=0)
    {x : Vec5} (hx : x∈S.horizonSet5) :
    S.horizonTwistForm5 (Q.metric g) x (nativeTorusField5 Ω₁ Ω₂ x)=
      S.horizonTwistForm5 g (Q.forward x) (nativeTorusField5 Ω₁ Ω₂ (Q.forward x)) := by
  have D' := Q.metric_jet_data D hΩ₁ hIrr hκ
  rw [horizon_twist_torus_eq_radialScalar D' hx,
    horizon_twist_torus_eq_radialScalar D (Q.forward_horizon hx)]
  congr 1
  apply Q.radialDeriv5_pullback_scalar (torusTwistPairScalar_smooth D.vacuum Ω₁ Ω₂) _ hx.1
  intro z hz
  have hd := ((Q.forward_smooth.contDiffAt (S.isOpen_collarDomain5.mem_nhds hz)).differentiableAt (by simp))
  unfold torusTwistPairScalar metric nativeTorusField5
  rw [bilinForm5_pullback hd,Q.forward_deriv_K hz,Q.forward_deriv_torusLin Ω₁ Ω₂ hz]

lemma metric_subcritical {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimJetHorizonCollarData S g Ω₁ Ω₂) (hΩ₁ : Ω₁≠0) (hIrr : Irrational (Ω₂/Ω₁))
    (hκ : ∀ x∈S.horizonSet5,S.horizonSurfaceGravity5 g x=0)
    (hsub : IsSubcriticalTwistHorizon5 S g Ω₁ Ω₂) :
    IsSubcriticalTwistHorizon5 S (Q.metric g) Ω₁ Ω₂ := by
  intro q hq
  let x := embed4_5 0 q
  let y := Q.forward x
  have hx : x∈S.horizonSet5 := by change proj4 x∈S.crossSectionSet3; rw [show proj4 x=q from proj4_embed4_5 _ _]; exact hq
  have hy := Q.forward_horizon hx
  have hye : embed4_5 0 (proj4 y)=y := by
    have hy0 : y 0=0 := by simp [y,x,embed4_5,mkVec5]
    rw [←hy0,embed4_5_proj4]
  have hs := hsub (proj4 y) hy
  rw [hye] at hs
  have hd := ((Q.forward_smooth.contDiffAt (S.isOpen_collarDomain5.mem_nhds hx.1)).differentiableAt (by simp))
  have hQ : quadForm5 (Q.metric g x) (nativeTorusField5 Ω₁ Ω₂ x)=
      quadForm5 (g y) (nativeTorusField5 Ω₁ Ω₂ y) := by
    unfold quadForm5 metric nativeTorusField5 y
    rw [bilinForm5_pullback hd,Q.forward_deriv_torusLin Ω₁ Ω₂ hx.1,Q.forward_deriv_torusLin Ω₁ Ω₂ hx.1]
  change S.horizonLapseQuad5 g y*quadForm5 (g y) (nativeTorusField5 Ω₁ Ω₂ y)<
    (S.horizonTwistForm5 g y (nativeTorusField5 Ω₁ Ω₂ y))^2 at hs
  have he : nativeTorusField5 Ω₁ Ω₂ x=embed4_5 0 (stationaryTorusGen4 Ω₁ Ω₂ q) := by
    unfold nativeTorusField5 x; rw [proj4_embed4_5]
  rw [←he,Q.metric_lapseQuad D.vacuum hx.1,hQ,Q.metric_torus_twist D hΩ₁ hIrr hκ hx]
  exact hs

end MeridianShear5
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
