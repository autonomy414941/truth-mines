/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingTwistTransformation5

@[expose] public noncomputable section

open Filter Finset Function Matrix Metric Real Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing

variable {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}

lemma stationaryFlow_derivative (Ω₁ Ω₂ t : ℝ) (x v : Vec5) :
    fderiv ℝ (stationaryFlow5 Ω₁ Ω₂ t) x v=
      embed4_5 (v 0) (rotT2_4 (t*Ω₁) (t*Ω₂) (proj4 v)) := by
  let F := stationaryFlow5 Ω₁ Ω₂ t
  let γ := fun s : ℝ => x+s • v
  let w := embed4_5 (v 0) (rotT2_4 (t*Ω₁) (t*Ω₂) (proj4 v))
  have hγ0 : γ 0=x := by simp [γ]
  have hγ : HasDerivAt γ v 0 := by
    have h := (hasDerivAt_id (0:ℝ)).smul_const v
    rw [one_smul] at h
    exact h.const_add x
  have hF : DifferentiableAt ℝ F (γ 0) :=
    ((stationaryFlow5_joint_smooth Ω₁ Ω₂).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) _
  have h := hF.hasFDerivAt.comp_hasDerivAt 0 hγ
  have he : (F ∘ γ)=fun s => F x+s • w := by
    funext s
    have hp : proj4 (γ s)=proj4 x+s • proj4 v := by
      unfold γ
      rw [←spatialProj45CLM_apply,map_add,map_smul,spatialProj45CLM_apply,spatialProj45CLM_apply]
    have ht : γ s 0=x 0+s*v 0 := by simp [γ,PiLp.smul_apply]
    change stationaryFlow5 Ω₁ Ω₂ t (γ s)=F x+s • w
    unfold stationaryFlow5
    rw [hp,ht,rotT2_4_linear_add,rotT2_4_linear_smul]
    ext i
    fin_cases i <;> simp [F,w,stationaryFlow5,embed4_5,mkVec5,PiLp.add_apply,PiLp.smul_apply]; ring
  rw [he,hγ0] at h
  have hh := (hasDerivAt_id (0:ℝ)).smul_const w
  rw [one_smul] at hh
  exact h.unique (hh.const_add (F x))

lemma stationaryFlow_derivative_K (Ω₁ Ω₂ t : ℝ) (x : Vec5) :
    fderiv ℝ (stationaryFlow5 Ω₁ Ω₂ t) x (horizonNullGen5 x)=horizonNullGen5 x := by
  rw [stationaryFlow_derivative]
  have h : proj4 (horizonNullGen5 x)=0 := by
    ext i; fin_cases i <;> simp [horizonNullGen5,basisVec5,EuclideanSpace.single,proj4]
  rw [h]
  have hz : rotT2_4 (t*Ω₁) (t*Ω₂) 0=0 := by
    ext i; fin_cases i <;> simp [rotT2_4,mkVec4]
  rw [hz]
  ext i; fin_cases i <;> simp [horizonNullGen5,basisVec5,EuclideanSpace.single,embed4_5,mkVec5]

lemma connectionVector5_congr_nhds {g h : Sym2Field5} {x : Vec5}
    (he : g=ᶠ[𝓝 x] h) (u v : Vec5) :
    connectionVector5 g x u v=connectionVector5 h x u v := by
  have h0 := he.eq_of_nhds
  have hd (i j k : Fin 5) :
      pderiv5 i (fun z => g z j k) x=pderiv5 i (fun z => h z j k) x :=
    partialAlong_congr_nhds basisVec5 (by filter_upwards [he] with y hy; rw [hy]) i
  unfold connectionVector5 christoffel5 Coordinate.christoffel
  simp only [h0,hd]

lemma stationary_twist_invariant (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    (t : ℝ) {x v : Vec5} (hx : x∈S.horizonSet5) (hv : radialCovector5 S x v=0) :
    S.horizonTwistForm5 g (stationaryFlow5 Ω₁ Ω₂ t x)
      (fderiv ℝ (stationaryFlow5 Ω₁ Ω₂ t) x v)=S.horizonTwistForm5 g x v := by
  let F := stationaryFlow5 Ω₁ Ω₂ t
  let y := F x
  let w := fderiv ℝ F x v
  have hF : ContDiff ℝ (⊤ : ℕ∞) F :=
    (stationaryFlow5_joint_smooth Ω₁ Ω₂).comp (contDiff_const.prodMk contDiff_id)
  have hm : MapsTo F S.collarDomain5 S.collarDomain5 := fun _ h => S.rot_invariant_shell _ _ h
  have hy : y∈S.horizonSet5 := crossSection_rot S hx _ _
  have hw : w=embed4_5 (v 0) (rotT2_4 (t*Ω₁) (t*Ω₂) (proj4 v)) := stationaryFlow_derivative Ω₁ Ω₂ t x v
  have hW : radialCovector5 S y w=0 := by
    rw [radialCovector5_eval hy.1,hw,proj4_embed4_5,
      show proj4 y=rotT2_4 (t*Ω₁) (t*Ω₂) (proj4 x) from proj4_embed4_5 _ _,
      S.gradR4_rotT2_4 _ _ hx.1,rotT2_4_inner]
    rwa [radialCovector5_eval hx.1] at hv
  have hIso := pullbackSym2_5_stationaryFlow5_eq S S.isOpen_collarDomain5 D.vacuum.smooth D.killing_T t
  have he : pullbackSym2_5 F g=ᶠ[𝓝 x] g := by
    filter_upwards [S.isOpen_collarDomain5.mem_nhds hx.1] with z hz
    exact hIso z hz
  let γ := fun s : ℝ => x+s • v
  have hγ0 : γ 0=x := by simp [γ]
  have hγ : HasDerivAt γ v 0 := by
    have h := (hasDerivAt_id (0:ℝ)).smul_const v
    rw [one_smul] at h
    exact h.const_add x
  have hD : HasDerivAt (fun s => fderiv ℝ F (γ s) (horizonNullGen5 x)) 0 0 := by
    have hh : (fun s => fderiv ℝ F (γ s) (horizonNullGen5 x))=fun _ => horizonNullGen5 x :=
      funext fun s => stationaryFlow_derivative_K Ω₁ Ω₂ t (γ s)
    rw [hh]
    exact hasDerivAt_const _ _
  have hn : (pullbackSym2_5 F g (γ 0)).det≠0 := by
    rw [hγ0,hIso x hx.1]
    exact (D.vacuum.lorentzian _ hx.1).det_neg.ne
  have hCV := connection_pullback_velocity D.vacuum S.isOpen_collarDomain5 hF.contDiffOn hm
    (show γ 0∈S.collarDomain5 by rw [hγ0]; exact hx.1) hn hγ hD
  rw [hγ0,connectionVector5_congr_nhds he,stationaryFlow_derivative_K,zero_add] at hCV
  have hOld := horizonK_connection D.vacuum (fun _ h => h.1) D.gaussian_null_gauge
    (fun _ h w => horizon_null_covector D h w) D.non_expanding hx hv
  have hNew := horizonK_connection D.vacuum (fun _ h => h.1) D.gaussian_null_gauge
    (fun _ h w => horizon_null_covector D h w) D.non_expanding hy hW
  rw [hOld,map_smul,stationaryFlow_derivative_K] at hCV
  change _=connectionVector5 g y w (horizonNullGen5 y) at hCV
  rw [hNew] at hCV
  have hh := congr_arg (fun z : Vec5 => z 0) hCV
  simp [horizonNullGen5,basisVec5,EuclideanSpace.single,PiLp.smul_apply,smul_eq_mul] at hh
  linarith

end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
