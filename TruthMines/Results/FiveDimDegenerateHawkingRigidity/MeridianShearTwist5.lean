/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.MeridianShearAngularDeriv5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ExitPackaging5

@[expose] public noncomputable section

open Filter Finset Function Matrix Metric Real Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

/-- Existing torus generator written in the native ambient spatial coordinates. -/
lemma torusLinGen5_eq_embed (Ω₁ Ω₂ : ℝ) (x : Vec5) :
    torusLinGen5 Ω₁ Ω₂ x=embed4_5 0 (stationaryTorusGen4 Ω₁ Ω₂ (proj4 x)) := by
  ext i
  fin_cases i <;> simp [torusLinGen5,torusGen1_5,torusGen2_5,stationaryTorusGen4,proj4,mkVec4,mkVec5,embed4_5]

lemma torusLinGen5_deriv (Ω₁ Ω₂ : ℝ) (x v : Vec5) :
    fderiv ℝ (torusLinGen5 Ω₁ Ω₂) x v=torusLinGen5 Ω₁ Ω₂ v := by
  have hd := (contDiff_torusLinGen5 Ω₁ Ω₂).differentiable (by simp) x
  ext i
  have he := DFunLike.congr_fun
    ((proj5CLM i).hasFDerivAt.comp x hd.hasFDerivAt).fderiv v
  change fderiv ℝ (fun z => torusLinGen5 Ω₁ Ω₂ z i) x v=
    fderiv ℝ (torusLinGen5 Ω₁ Ω₂) x v i at he
  rw [←he]
  have hDF (c : ℝ) (j : Fin 5) :
      fderiv ℝ (fun z : Vec5=>c*z j) x v=c*v j := by
    have h := ((proj5CLM j).hasFDerivAt (x:=x)).const_mul c
    exact DFunLike.congr_fun h.fderiv v
  fin_cases i <;>
    simp [torusLinGen5_eq_embed,stationaryTorusGen4,proj4,mkVec4,embed4_5,mkVec5,hDF]

lemma torusLinGen5_radial_deriv_tangent (S : CompactT2HorizonShell3) (Ω₁ Ω₂ : ℝ) (x : Vec5) :
    @inner ℝ Vec4 _ (S.gradR4 (proj4 x))
      (proj4 (fderiv ℝ (torusLinGen5 Ω₁ Ω₂) x (S.radialDir5 x)))=0 := by
  rw [torusLinGen5_deriv,torusLinGen5_eq_embed,proj4_embed4_5,CompactT2HorizonShell3.radialDir5,proj4_embed4_5]
  simp [stationaryTorusGen4,PiLp.inner_apply,Fin.sum_univ_four,mkVec4]
  ring

def torusTwistPairScalar (g : Sym2Field5) (Ω₁ Ω₂ : ℝ) (x : Vec5) : ℝ :=
  bilinForm5 (g x) (horizonNullGen5 x) (torusLinGen5 Ω₁ Ω₂ x)

lemma torusTwistPairScalar_smooth {S : CompactT2HorizonShell3} {g : Sym2Field5}
    (hg : SatisfiesEinsteinVacuum5 g S.collarDomain5) (Ω₁ Ω₂ : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (torusTwistPairScalar g Ω₁ Ω₂) S.collarDomain5 := by
  have he : torusTwistPairScalar g Ω₁ Ω₂=fun x => ∑ i : Fin 5,g x 0 i*torusLinGen5 Ω₁ Ω₂ x i := by
    funext x
    simp [torusTwistPairScalar,bilinForm5,horizonNullGen5,basisVec5,EuclideanSpace.single,Fin.sum_univ_five]
  rw [he]
  exact ContDiffOn.sum fun i _ => (hg.smooth 0 i).mul
    (((proj5CLM i).contDiff.comp (contDiff_torusLinGen5 Ω₁ Ω₂)).contDiffOn)

lemma horizon_twist_torus_eq_radialScalar
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimJetHorizonCollarData S g Ω₁ Ω₂) {x : Vec5} (hx : x∈S.horizonSet5) :
    S.horizonTwistForm5 g x (torusLinGen5 Ω₁ Ω₂ x)=
      -S.radialDeriv5 (torusTwistPairScalar g Ω₁ Ω₂) x := by
  let s := torusLinGen5 Ω₁ Ω₂
  let L := S.radialDir5 x
  let w := fderiv ℝ s x L
  have hz : bilinForm5 (g x) (horizonNullGen5 x) w=0 := by
    apply D.horizon_null_normal _ hx
    · unfold w s
      rw [torusLinGen5_deriv]
      simp [torusLinGen5_eq_embed,embed4_5,mkVec5]
    · exact torusLinGen5_radial_deriv_tangent S Ω₁ Ω₂ x
  have hcomp (i : Fin 5) : fderiv ℝ (fun z => s z i) x L=w i := by
    rw [show (fun z => s z i)=(proj5CLM i) ∘ s from rfl,fderiv_comp x (proj5CLM i).differentiableAt
      ((contDiff_torusLinGen5 Ω₁ Ω₂).differentiable (by simp) x),ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.fderiv]
    rfl
  have he : torusTwistPairScalar g Ω₁ Ω₂=fun z => ∑ i : Fin 5,g z 0 i*s z i := by
    funext z
    simp [torusTwistPairScalar,s,bilinForm5,horizonNullGen5,basisVec5,EuclideanSpace.single,Fin.sum_univ_five]
  rw [MeridianShear5.radialDeriv5_eq_fderiv,he,fderiv_fun_sum]
  · rw [_root_.sum_apply]
    have hterm (i : Fin 5) :
        fderiv ℝ (fun z => g z 0 i*s z i) x L =
          fderiv ℝ (fun z => g z 0 i) x L*s x i+g x 0 i*w i := by
      have hdg := ((D.vacuum.smooth 0 i).contDiffAt (S.isOpen_collarDomain5.mem_nhds hx.1)).differentiableAt (by simp)
      have hds := ((proj5CLM i).contDiff.comp (contDiff_torusLinGen5 Ω₁ Ω₂)).differentiable (by simp) x
      change DifferentiableAt ℝ (fun z=>s z i) x at hds
      change fderiv ℝ ((fun z=>g z 0 i)*(fun z=>s z i)) x L=_
      rw [fderiv_mul hdg hds,_root_.add_apply,_root_.smul_apply,
        _root_.smul_apply,hcomp]
      ring
    change S.horizonTwistForm5 g x (s x)=-(∑ i : Fin 5,fderiv ℝ (fun z=>g z 0 i*s z i) x L)
    rw [Finset.sum_congr rfl (fun i _=>hterm i),sum_add_distrib]
    have hw : ∑ i : Fin 5,g x 0 i*w i=0 := by
      simpa [bilinForm5,horizonNullGen5,basisVec5,EuclideanSpace.single,Fin.sum_univ_five] using hz
    rw [hw,add_zero,horizonTwistForm_coeff D.vacuum hx.1]
    have hfd (i : Fin 5) :
        fderiv ℝ (fun z => g z 0 i) x L=∑ j : Fin 5,L j*pderiv5 j (fun z => g z 0 i) x := by
      conv_lhs => rw [vec5_eq_sum_proj_basis L]
      simp [map_sum,map_smul,smul_eq_mul,pderiv5,Coordinate.partialAlong]
      rfl
    simp_rw [hfd,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    congr 1
    exact Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>by ring
  · intro i _
    exact (((D.vacuum.smooth 0 i).contDiffAt (S.isOpen_collarDomain5.mem_nhds hx.1)).differentiableAt (by simp)).mul
      (((proj5CLM i).contDiff.comp (contDiff_torusLinGen5 Ω₁ Ω₂)).differentiable (by simp) x)

namespace MeridianShear5

variable {S : CompactT2HorizonShell3} (Q : MeridianShear5 S)

lemma metric_torus_twist {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimJetHorizonCollarData S g Ω₁ Ω₂) (hΩ₁ : Ω₁≠0) (hIrr : Irrational (Ω₂/Ω₁))
    (hκ : ∀ x∈S.horizonSet5,S.horizonSurfaceGravity5 g x=0)
    {x : Vec5} (hx : x∈S.horizonSet5) :
    S.horizonTwistForm5 (Q.metric g) x (torusLinGen5 Ω₁ Ω₂ x)=
      S.horizonTwistForm5 g (Q.forward x) (torusLinGen5 Ω₁ Ω₂ (Q.forward x)) := by
  have D' := Q.metric_jet_data D hΩ₁ hIrr hκ
  rw [horizon_twist_torus_eq_radialScalar D' hx,
    horizon_twist_torus_eq_radialScalar D (Q.forward_horizon hx)]
  congr 1
  apply Q.radialDeriv5_pullback_scalar (torusTwistPairScalar_smooth D.vacuum Ω₁ Ω₂) _ hx.1
  intro z hz
  have hd := ((Q.forward_smooth.contDiffAt (S.isOpen_collarDomain5.mem_nhds hz)).differentiableAt (by simp))
  unfold torusTwistPairScalar metric
  simp_rw [torusLinGen5_eq_embed]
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
  rw [hye,←torusLinGen5_eq_embed Ω₁ Ω₂ y] at hs
  have hd := ((Q.forward_smooth.contDiffAt (S.isOpen_collarDomain5.mem_nhds hx.1)).differentiableAt (by simp))
  have hQ : quadForm5 (Q.metric g x) (torusLinGen5 Ω₁ Ω₂ x)=
      quadForm5 (g y) (torusLinGen5 Ω₁ Ω₂ y) := by
    unfold quadForm5 metric y
    simp_rw [torusLinGen5_eq_embed]
    rw [bilinForm5_pullback hd,Q.forward_deriv_torusLin Ω₁ Ω₂ hx.1]
  change S.horizonLapseQuad5 g y*quadForm5 (g y) (torusLinGen5 Ω₁ Ω₂ y)<
    (S.horizonTwistForm5 g y (torusLinGen5 Ω₁ Ω₂ y))^2 at hs
  have he : torusLinGen5 Ω₁ Ω₂ x=embed4_5 0 (stationaryTorusGen4 Ω₁ Ω₂ q) := by
    rw [torusLinGen5_eq_embed]; unfold x; rw [proj4_embed4_5]
  rw [←he,Q.metric_lapseQuad D.vacuum hx.1,hQ,Q.metric_torus_twist D hΩ₁ hIrr hκ hx]
  exact hs

end MeridianShear5
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
