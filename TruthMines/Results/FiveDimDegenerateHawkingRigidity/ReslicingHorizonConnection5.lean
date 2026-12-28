/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingHorizonPairDeriv5

@[expose] public noncomputable section

open Filter Finset Function Matrix Metric Real Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing

variable {S : CompactT2HorizonShell3} {g : Sym2Field5} {U : Set Vec5}

lemma radialCovector_normal {x : Vec5} (hx : x∈S.collarDomain5) :
    radialCovector5 S x (S.radialDir5 x)=1 := by
  rw [radialCovector5_eval hx,CompactT2HorizonShell3.radialDir5,proj4_embed4_5,S.inner_gradR4_self hx]

lemma radialCovector_generator {x : Vec5} (hx : x∈S.collarDomain5) :
    radialCovector5 S x (horizonNullGen5 x)=0 := by
  rw [radialCovector5_eval hx]
  have h : proj4 (horizonNullGen5 x)=0 := by
    ext i; fin_cases i <;> simp [horizonNullGen5,basisVec5,EuclideanSpace.single,proj4]
  rw [h,inner_zero_right]

lemma metricDirectional_radial_twist (hg : SatisfiesEinsteinVacuum5 g U)
    {x : Vec5} (hx : x∈U) (v : Vec5) :
    metricDirectional5 g x (S.radialDir5 x) (horizonNullGen5 x) v= -S.horizonTwistForm5 g x v := by
  rw [metricDirectional_eq_fderiv hg hx]
  unfold CompactT2HorizonShell3.horizonTwistForm5 horizonNullGen5
  rw [neg_neg,covector5_expand]
  rfl

lemma metricDirectional_gauge_time (hg : SatisfiesEinsteinVacuum5 g U)
    (hU : S.horizonSet5⊆U)
    (hGauge : ∀ x∈U, ∀ v : Vec5, bilinForm5 (g x) (S.radialDir5 x) v=v 0)
    {x : Vec5} (hx : x∈S.horizonSet5) (v : Vec5) :
    metricDirectional5 g x (horizonNullGen5 x) v (S.radialDir5 x)=0 := by
  let γ := fun t : ℝ => x+t • basisVec5 0
  let L := S.radialDir5 x
  have hγ0 : γ 0=x := by simp [γ]
  have hγ : HasDerivAt γ (horizonNullGen5 x) 0 := by
    have h := (hasDerivAt_id (0:ℝ)).smul_const (basisVec5 0)
    rw [one_smul] at h
    exact h.const_add x
  have hproj (t : ℝ) : proj4 (γ t)=proj4 x := by
    unfold γ
    rw [←spatialProj45CLM_apply,map_add,map_smul,spatialProj45CLM_apply,spatialProj45CLM_apply]
    have h : proj4 (basisVec5 0)=0 := by ext i; fin_cases i <;> simp [basisVec5,EuclideanSpace.single,proj4]
    rw [h,smul_zero,add_zero]
  have hγH (t : ℝ) : γ t∈S.horizonSet5 := by change proj4 (γ t)∈S.crossSectionSet3; rw [hproj]; exact hx
  have he : (fun t => bilinForm5 (g (γ t)) v L)=fun _ => v 0 := by
    funext t
    have hL : S.radialDir5 (γ t)=L := by unfold L CompactT2HorizonShell3.radialDir5; rw [hproj]
    rw [bilinForm5_symm (hg.lorentzian _ (hU (hγH t))).isSymm,←hL,hGauge _ (hU (hγH t))]
  have hd : DifferentiableAt ℝ (fun z => bilinForm5 (g z) v L) (γ 0) := by
    rw [hγ0]
    exact (((metricPair_smooth hg v L).contDiffAt (hg.isOpen_domain.mem_nhds (hU hx))).differentiableAt (by simp))
  have hh := hd.hasFDerivAt.comp_hasDerivAt 0 hγ
  rw [hγ0] at hh
  change HasDerivAt (fun t => bilinForm5 (g (γ t)) v L) _ 0 at hh
  rw [he] at hh
  rw [metricDirectional_eq_fderiv hg (hU hx)]
  exact hh.unique (hasDerivAt_const _ _)

lemma metricDirectional_nonexpanding_tangent (hg : SatisfiesEinsteinVacuum5 g U)
    (hU : S.horizonSet5⊆U)
    (hK : ∀ x∈S.horizonSet5, ∀ v : Vec5, bilinForm5 (g x) (horizonNullGen5 x) v=radialCovector5 S x v)
    (hNonexp : ∀ x∈S.horizonSet5, ∀ v w : Vec4,
      @inner ℝ Vec4 _ (S.gradR4 (proj4 x)) v=0 →
      @inner ℝ Vec4 _ (S.gradR4 (proj4 x)) w=0 →
      pderiv5 0 (fun z => bilinForm5 (g z) (embed4_5 0 v) (embed4_5 0 w)) x=0)
    {x u v : Vec5} (hx : x∈S.horizonSet5) (hu : radialCovector5 S x u=0)
    (hv : radialCovector5 S x v=0) :
    metricDirectional5 g x (horizonNullGen5 x) u v=0 := by
  let K := horizonNullGen5 x
  let a := embed4_5 0 (proj4 u)
  let b := embed4_5 0 (proj4 v)
  have hKt (w : Vec5) : metricDirectional5 g x K K w=0 := by
    rw [horizonKPair_deriv_tangent hg hU hK hx (radialCovector_generator hx.1)]
    exact radialCovector_time_deriv_zero hx.1 w
  have hKt' (w : Vec5) : metricDirectional5 g x K w K=0 := by
    rw [metricDirectional_symm hg (hU hx),hKt]
  have hA : metricDirectional5 g x K a b=0 := by
    rw [metricDirectional_eq_fderiv hg (hU hx)]
    rw [radialCovector5_eval hx.1] at hu hv
    exact hNonexp x hx (proj4 u) (proj4 v) hu hv
  have he : metricDirectional5 g x K u v =
      u 0*v 0*metricDirectional5 g x K K K+u 0*metricDirectional5 g x K K b+
      v 0*metricDirectional5 g x K a K+metricDirectional5 g x K a b := by
    simp [metricDirectional5,K,a,b,horizonNullGen5,basisVec5,EuclideanSpace.single,
      embed4_5,mkVec5,proj4,mkVec4,Fin.sum_univ_five]
    ring
  rw [he,hKt,hKt,hKt',hA]
  ring

lemma bilinForm5_ext_by_sharp {g : Sym2Field5} {x u v : Vec5}
    (hs : (g x).IsSymm) (hn : (g x).det≠0)
    (h : ∀ w, bilinForm5 (g x) u w=bilinForm5 (g x) v w) : u=v := by
  ext i
  have he := h (sharp5 g x (proj5CLM i))
  rw [bilinForm5_symm hs u,bilinForm5_symm hs v] at he
  rw [sharp5_pair hs hn,sharp5_pair hs hn] at he
  exact he

/-- On any nonexpanding Gaussian-null horizon the connection of the
fixed null generator along every tangent is exactly the true horizon
rotation 1-form times that generator. No adapted torus invariance is used. -/
theorem horizonK_connection (hg : SatisfiesEinsteinVacuum5 g U)
    (hU : S.horizonSet5⊆U)
    (hGauge : ∀ x∈U, ∀ v : Vec5, bilinForm5 (g x) (S.radialDir5 x) v=v 0)
    (hK : ∀ x∈S.horizonSet5, ∀ v : Vec5, bilinForm5 (g x) (horizonNullGen5 x) v=radialCovector5 S x v)
    (hNonexp : ∀ x∈S.horizonSet5, ∀ v w : Vec4,
      @inner ℝ Vec4 _ (S.gradR4 (proj4 x)) v=0 →
      @inner ℝ Vec4 _ (S.gradR4 (proj4 x)) w=0 →
      pderiv5 0 (fun z => bilinForm5 (g z) (embed4_5 0 v) (embed4_5 0 w)) x=0)
    {x u : Vec5} (hx : x∈S.horizonSet5) (hu : radialCovector5 S x u=0) :
    connectionVector5 g x u (horizonNullGen5 x)=
      (S.horizonTwistForm5 g x u/2) • horizonNullGen5 x := by
  let K := horizonNullGen5 x
  let L := S.radialDir5 x
  let N := connectionVector5 g x u K
  let θ := S.horizonTwistForm5 g x u/2
  have hs := (hg.lorentzian _ (hU hx)).isSymm
  have htan (v : Vec5) (hv : radialCovector5 S x v=0) : bilinForm5 (g x) N v=0 := by
    rw [connectionVector5_lowered hg (hU hx),horizonKPair_deriv_tangent hg hU hK hx hu,
      metricDirectional_nonexpanding_tangent hg hU hK hNonexp hx hu hv,
      metricDirectional_symm hg (hU hx) v u K,horizonKPair_deriv_tangent hg hU hK hx hv,
      radialCovector_hessian_symm hx.1 u v]
    ring
  have hL : bilinForm5 (g x) N L=θ := by
    rw [connectionVector5_lowered hg (hU hx),horizonKPair_deriv_tangent hg hU hK hx hu,
      radialCovector_hessian_symm hx.1 u L,radialCovector_radial_deriv_zero hx,
      metricDirectional_gauge_time hg hU hGauge hx u,
      metricDirectional_symm hg (hU hx) L u K,metricDirectional_radial_twist hg (hU hx)]
    dsimp [θ]
    ring
  apply bilinForm5_ext_by_sharp hs (hg.lorentzian _ (hU hx)).det_neg.ne
  intro v
  let c := radialCovector5 S x v
  let w := v-c • L
  have hw : radialCovector5 S x w=0 := by
    unfold w
    rw [map_sub,map_smul,radialCovector_normal hx.1,smul_eq_mul,mul_one,sub_self]
  have hd : v=w+c • L := by unfold w; abel
  change bilinForm5 (g x) N v=bilinForm5 (g x) (θ • K) v
  rw [bilinForm5_symm hs N v,hd,bilinForm5_add_left,bilinForm5_smul_left,
    bilinForm5_symm hs w N,bilinForm5_symm hs L N,htan w hw,hL,
    bilinForm5_smul_left,hK x hx,map_add,map_smul,hw,radialCovector_normal hx.1]
  ring

end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
