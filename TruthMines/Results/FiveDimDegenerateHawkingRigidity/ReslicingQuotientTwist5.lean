/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingStationaryTwist5

@[expose] public noncomputable section

open Filter Finset Function Matrix Metric Real Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing

variable {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}

lemma stationaryQuotient_deriv_spatial_atZero (Ω₁ Ω₂ : ℝ) (q v : Vec4) :
    fderiv ℝ (stationaryQuotient5 Ω₁ Ω₂) (embed4_5 0 q) (embed4_5 0 v)=v := by
  let E := fun q : Vec4 => embed4_5 0 q
  let Q := stationaryQuotient5 Ω₁ Ω₂
  let γ := fun t : ℝ => embed4_5 0 (q+t • v)
  have hγ0 : γ 0=E q := by simp [γ,E]
  have hγ : HasDerivAt γ (E v) 0 := by
    have he : γ=fun s => E q+s • E v := by
      funext s; ext i; fin_cases i <;> simp [γ,E,embed4_5,mkVec5,PiLp.add_apply,PiLp.smul_apply]
    rw [he]
    have h := (hasDerivAt_id (0:ℝ)).smul_const (E v)
    rw [one_smul] at h
    exact h.const_add (E q)
  have h := ((stationaryQuotient5_smooth Ω₁ Ω₂).differentiable (by simp) (γ 0)).hasFDerivAt.comp_hasDerivAt 0 hγ
  have he : (Q ∘ γ)=fun t => q+t • v := by
    funext t
    simp [Q,γ,stationaryQuotient5,rotT2_4_zero]
  rw [he,hγ0] at h
  have hh := (hasDerivAt_id (0:ℝ)).smul_const v
  rw [one_smul] at hh
  exact h.unique (hh.const_add q)

lemma stationaryQuotient_deriv_atZero (Ω₁ Ω₂ : ℝ) (q : Vec4) (v : Vec5) :
    fderiv ℝ (stationaryQuotient5 Ω₁ Ω₂) (embed4_5 0 q) v=
      proj4 v-v 0 • stationaryTorusGen4 Ω₁ Ω₂ q := by
  let x := embed4_5 0 q
  let K := stationaryGen5 Ω₁ Ω₂ x
  let w := proj4 v-v 0 • stationaryTorusGen4 Ω₁ Ω₂ q
  have he : v=v 0 • K+embed4_5 0 w := by
    ext i
    fin_cases i <;> simp [K,x,w,stationaryGen5,stationaryTorusGen4,torusGen1_5,torusGen2_5,
      horizonNullGen5,basisVec5,EuclideanSpace.single,embed4_5,mkVec5,proj4,mkVec4]
  conv_lhs => rw [he,map_add,map_smul,stationaryQuotient_deriv_stationary,smul_zero,zero_add,
    stationaryQuotient_deriv_spatial_atZero]

lemma stationaryQuotient5_toZero (Ω₁ Ω₂ : ℝ) (y : Vec5) :
    stationaryFlow5 Ω₁ Ω₂ (-(y 0)) y=embed4_5 0 (stationaryQuotient5 Ω₁ Ω₂ y) := by
  unfold stationaryFlow5 stationaryQuotient5
  rw [add_neg_cancel]

lemma stationaryQuotient_deriv (Ω₁ Ω₂ : ℝ) (y v : Vec5) :
    fderiv ℝ (stationaryQuotient5 Ω₁ Ω₂) y v=
      rotT2_4 (-(y 0)*Ω₁) (-(y 0)*Ω₂) (proj4 v)-
        v 0 • stationaryTorusGen4 Ω₁ Ω₂ (stationaryQuotient5 Ω₁ Ω₂ y) := by
  let Q := stationaryQuotient5 Ω₁ Ω₂
  let F := stationaryFlow5 Ω₁ Ω₂ (-(y 0))
  have hF : ContDiff ℝ (⊤ : ℕ∞) F :=
    (stationaryFlow5_joint_smooth Ω₁ Ω₂).comp (contDiff_const.prodMk contDiff_id)
  have he : Q ∘ F=Q := funext fun z => stationaryQuotient5_invariant Ω₁ Ω₂ (-(y 0)) z
  have hd := fderiv_comp y ((stationaryQuotient5_smooth Ω₁ Ω₂).differentiable (by simp) (F y))
    (hF.differentiable (by simp) y)
  rw [he] at hd
  have h := DFunLike.congr_fun hd v
  change fderiv ℝ Q y v=fderiv ℝ Q (F y) (fderiv ℝ F y v) at h
  rw [h,show F y=embed4_5 0 (Q y) from stationaryQuotient5_toZero Ω₁ Ω₂ y,
    stationaryQuotient_deriv_atZero,stationaryFlow_derivative,proj4_embed4_5,embed4_5_zero]

lemma horizonTwist_K_eq_two_alpha (S : CompactT2HorizonShell3) (g : Sym2Field5) (x : Vec5) :
    S.horizonTwistForm5 g x (horizonNullGen5 x)=2*S.horizonSurfaceGravity5 g x := by
  unfold CompactT2HorizonShell3.horizonTwistForm5 CompactT2HorizonShell3.horizonSurfaceGravity5
  have he : (fun z => bilinForm5 (g z) (horizonNullGen5 z) (horizonNullGen5 x))=fun z => g z 0 0 := by
    funext z
    simp [bilinForm5,horizonNullGen5,basisVec5,EuclideanSpace.single]
  rw [he]
  ring

lemma horizonTwist_split_time (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {q : Vec4} (hq : q∈S.crossSectionSet3) (t : ℝ) (w : Vec4) :
    S.horizonTwistForm5 g (embed4_5 0 q) (embed4_5 t w)=
      S.horizonTwistForm5 g (embed4_5 0 q) (embed4_5 0 w)+2*t*ambientAlpha S g q := by
  let x := embed4_5 0 q
  have hx : x∈S.collarDomain5 := embedSection_maps S hq.1
  have hK := horizonTwist_K_eq_two_alpha S g x
  have hs : S.horizonTwistForm5 g x (embed4_5 t w)=
      t*S.horizonTwistForm5 g x (horizonNullGen5 x)+S.horizonTwistForm5 g x (embed4_5 0 w) := by
    simp only [horizonTwistForm_coeff D.vacuum hx]
    simp [horizonNullGen5,basisVec5,EuclideanSpace.single,embed4_5,mkVec5,Fin.sum_univ_five]
    ring
  rw [hs,hK]
  unfold ambientAlpha
  ring

lemma logarithmicScale_deriv (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {y : Vec5} (hy : y∈S.horizonSet5) (v : Vec5) :
    fderiv ℝ (ReslicingOrbitChart.logarithmicScale5 S g Ω₁ Ω₂) y v=
      fderiv ℝ (ambientNormalizedF S g) (stationaryQuotient5 Ω₁ Ω₂ y)
        (rotT2_4 (-(y 0)*Ω₁) (-(y 0)*Ω₂) (proj4 v))-
      v 0*ambientAlpha S g (stationaryQuotient5 Ω₁ Ω₂ y) := by
  let p := stationaryQuotient5 Ω₁ Ω₂ y
  have hp : p∈S.crossSectionSet3 := crossSection_rot S hy _ _
  unfold ReslicingOrbitChart.logarithmicScale5
  rw [fderiv_comp y (((ambientNormalizedF_smooth D.vacuum).contDiffAt (S.isOpen_shell.mem_nhds hp.1)).differentiableAt
    (by simp)) ((stationaryQuotient5_smooth Ω₁ Ω₂).differentiable (by simp) y),ContinuousLinearMap.comp_apply,
    stationaryQuotient_deriv,map_sub,map_smul,smul_eq_mul]
  have h := ambientNormalizedF_drift D hp
  exact congr_arg (fun a => fderiv ℝ (ambientNormalizedF S g) p
    (rotT2_4 (-(y 0)*Ω₁) (-(y 0)*Ω₂) (proj4 v))-v 0*a) h

namespace ReslicingOrbitChart

variable {C : AffineClockChart S g Ω₁ Ω₂} {T : ReslicingGeodesicTube C}
    (B : ReslicingOrbitChart T)

theorem adapted_twist_rescaled_at_quotient (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {x u : Vec5} (hx : x∈S.horizonSet5) (hu : radialCovector5 S x u=0) :
    S.horizonTwistForm5 B.adaptedMetric x u=
      ambientRescaledTwistPair S g (stationaryQuotient5 Ω₁ Ω₂ (B.forward x))
        (rotT2_4 (-(B.forward x 0)*Ω₁) (-(B.forward x 0)*Ω₂) (proj4 u)) := by
  let y := B.forward x
  let v := fderiv ℝ B.forward x u
  let p := stationaryQuotient5 Ω₁ Ω₂ y
  let w := rotT2_4 (-(y 0)*Ω₁) (-(y 0)*Ω₂) (proj4 v)
  have hy := B.forward_horizon hx
  have hv := B.forward_tangent_deriv D hx hu
  have hp : p∈S.crossSectionSet3 := B.quotient_horizon hy
  have hstat := stationary_twist_invariant D (-(y 0)) hy hv.2.1
  rw [stationaryQuotient5_toZero,stationaryFlow_derivative] at hstat
  change S.horizonTwistForm5 g (embed4_5 0 p) (embed4_5 (v 0) w)=S.horizonTwistForm5 g y v at hstat
  rw [horizonTwist_split_time D hp] at hstat
  have h := B.adapted_twist_transformation D hx hu
  rw [logarithmicScale_deriv D hy,←hstat] at h
  change S.horizonTwistForm5 B.adaptedMetric x u=
    (S.horizonTwistForm5 g (embed4_5 0 p) (embed4_5 0 w)+2*v 0*ambientAlpha S g p)+
      2*(fderiv ℝ (ambientNormalizedF S g) p w-v 0*ambientAlpha S g p) at h
  have hw : w=rotT2_4 (-(y 0)*Ω₁) (-(y 0)*Ω₂) (proj4 u) := by unfold w; rw [hv.1]
  rw [←hw]
  unfold ambientRescaledTwistPair
  change _=S.horizonTwistForm5 g (embed4_5 0 p) (embed4_5 0 w)+2*fderiv ℝ (ambientNormalizedF S g) p w
  linarith

end ReslicingOrbitChart
end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
