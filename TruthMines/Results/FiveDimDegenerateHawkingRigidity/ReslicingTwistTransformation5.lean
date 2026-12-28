/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingHorizonConnection5

@[expose] public noncomputable section

open Filter Finset Function Matrix Metric Real Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing
namespace ReslicingOrbitChart

variable {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    {C : AffineClockChart S g Ω₁ Ω₂} {T : ReslicingGeodesicTube C}
    (B : ReslicingOrbitChart T)

lemma adapted_horizon_null_covector (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {x : Vec5} (hx : x∈S.horizonSet5) (v : Vec5) :
    bilinForm5 (B.adaptedMetric x) (horizonNullGen5 x) v=radialCovector5 S x v := by
  let K := horizonNullGen5 x
  let L := S.radialDir5 x
  let a := radialCovector5 S x v
  let w := v-a • L
  have hw : radialCovector5 S x w=0 := by
    unfold w
    rw [map_sub,map_smul,radialCovector_normal hx.1,smul_eq_mul,mul_one,sub_self]
  have hK0 : embed4_5 0 (proj4 K)=0 := by
    ext i; fin_cases i <;> simp [K,horizonNullGen5,basisVec5,EuclideanSpace.single,embed4_5,mkVec5,proj4]
  have hW : bilinForm5 (B.adaptedMetric x) K w=0 := by
    rw [B.forward_tangent_metric D hx (radialCovector_generator hx.1) hw,hK0]
    simp [bilinForm5]
  have hs := ((B.adaptedVacuum D).lorentzian _ (B.horizon_subset_source hx)).isSymm
  have hL : bilinForm5 (B.adaptedMetric x) K L=1 := by
    rw [bilinForm5_symm hs,B.adaptedGaussianNullGauge D _ (B.horizon_subset_source hx)]
    simp [K,horizonNullGen5,basisVec5,EuclideanSpace.single]
  have hd : v=w+a • L := by unfold w; abel
  change bilinForm5 (B.adaptedMetric x) K v=a
  rw [bilinForm5_symm hs,hd,bilinForm5_add_left,bilinForm5_smul_left,bilinForm5_symm hs w K,
    bilinForm5_symm hs L K,hW,hL,mul_one,zero_add]

def logarithmicScale5 (S : CompactT2HorizonShell3) (g : Sym2Field5) (Ω₁ Ω₂ : ℝ) : Vec5→ℝ :=
  ambientNormalizedF S g ∘ stationaryQuotient5 Ω₁ Ω₂

lemma logarithmicScale5_smooth (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂) :
    ContDiffOn ℝ (⊤ : ℕ∞) (logarithmicScale5 S g Ω₁ Ω₂) S.collarDomain5 :=
  (ambientNormalizedF_smooth D.vacuum).comp (stationaryQuotient5_smooth Ω₁ Ω₂).contDiffOn
    (fun _ hx => S.rot_invariant_shell _ _ hx)

lemma forward_generator_scale_exp (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {x : Vec5} (hx : x∈S.horizonSet5) :
    fderiv ℝ B.forward x (horizonNullGen5 x)=
      Real.exp (logarithmicScale5 S g Ω₁ Ω₂ (B.forward x)) • horizonNullGen5 (B.forward x) := by
  rw [B.forward_generator_deriv D hx]
  have hy := B.forward_horizon hx
  have hq := B.quotient_horizon hy
  have hy' : B.forward x∈clockDomain5 S := section_subset_smallerNativeShell S hy
  unfold clockScale
  rw [clockCovector5_gen C.w_smooth C.w_radial C.w_drift hy']
  change (radialConstantA S g (stationaryQuotient5 Ω₁ Ω₂ (B.forward x)))⁻¹ • _=_
  unfold radialConstantA
  rw [retractSection_eq_self S hq]
  simp [ambientNormalizedA,logarithmicScale5,Real.exp_neg]

lemma forward_path_deriv (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {x u : Vec5} (hx : x∈S.horizonSet5) {γ : ℝ→Vec5} (hγ0 : γ 0=x)
    (hγ : HasDerivAt γ u 0) :
    HasDerivAt (fun t => B.forward (γ t)) (fderiv ℝ B.forward x u) 0 := by
  have hdF : DifferentiableAt ℝ B.forward (γ 0) := by
    rw [hγ0]
    exact ((B.forward_smooth D).contDiffAt
      (B.source_open.mem_nhds (B.horizon_subset_source hx))).differentiableAt (by simp)
  have h := hdF.hasFDerivAt.comp_hasDerivAt 0 hγ
  rw [hγ0] at h
  exact h

lemma logarithmicScale_exp_path_deriv (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {y v : Vec5} (hy : y∈S.horizonSet5) {γ : ℝ→Vec5} (hγ0 : γ 0=y)
    (hγ : HasDerivAt γ v 0) :
    HasDerivAt (fun t => Real.exp (logarithmicScale5 S g Ω₁ Ω₂ (γ t)))
      (Real.exp (logarithmicScale5 S g Ω₁ Ω₂ y)*fderiv ℝ (logarithmicScale5 S g Ω₁ Ω₂) y v) 0 := by
  let f := logarithmicScale5 S g Ω₁ Ω₂
  have hd : HasFDerivAt f (fderiv ℝ f y) (γ 0) := by
    rw [hγ0]
    exact (((logarithmicScale5_smooth D).contDiffAt
      (S.isOpen_collarDomain5.mem_nhds hy.1)).differentiableAt (by simp)).hasFDerivAt
  have hh : HasDerivAt (fun t => f (γ t)) (fderiv ℝ f y v) 0 := hd.comp_hasDerivAt 0 hγ
  have hExp := hh.exp
  rw [hγ0] at hExp
  exact hExp

lemma generator_pushforward_path_deriv (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {x u : Vec5} (hx : x∈S.horizonSet5) {γ : ℝ→Vec5} (hγ0 : γ 0=x)
    (hγ : HasDerivAt γ u 0) (hH : ∀ᶠ t in 𝓝 (0:ℝ), γ t∈S.horizonSet5) :
    let y := B.forward x
    let v := fderiv ℝ B.forward x u
    let ℓ := logarithmicScale5 S g Ω₁ Ω₂
    HasDerivAt (fun t => fderiv ℝ B.forward (γ t) (horizonNullGen5 x))
      ((Real.exp (ℓ y)*fderiv ℝ ℓ y v) • horizonNullGen5 y) 0 := by
  let y := B.forward x
  let v := fderiv ℝ B.forward x u
  let ℓ := logarithmicScale5 S g Ω₁ Ω₂
  let k := horizonNullGen5 y
  have hF : HasDerivAt (fun t => B.forward (γ t)) v 0 := B.forward_path_deriv D hx hγ0 hγ
  have h0 : B.forward (γ 0)=y := congr_arg B.forward hγ0
  have hh : HasDerivAt (fun t => Real.exp (ℓ (B.forward (γ t)))) (Real.exp (ℓ y)*fderiv ℝ ℓ y v) 0 :=
    logarithmicScale_exp_path_deriv D (B.forward_horizon hx) h0 hF
  have he : (fun t => fderiv ℝ B.forward (γ t) (horizonNullGen5 x))=ᶠ[𝓝 (0:ℝ)]
      fun t => Real.exp (ℓ (B.forward (γ t))) • k := by
    filter_upwards [hH] with t ht
    exact B.forward_generator_scale_exp D ht
  exact (hh.smul_const k).congr_of_eventuallyEq he

/-- Exact rotation-form transformation under the nonconstant affine
generator rescaling. The logarithmic derivative is computed from the
actual spatial clock, not inserted as a premise. -/
theorem adapted_twist_transformation (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {x u : Vec5} (hx : x∈S.horizonSet5) (hu : radialCovector5 S x u=0) :
    S.horizonTwistForm5 B.adaptedMetric x u=
      S.horizonTwistForm5 g (B.forward x) (fderiv ℝ B.forward x u)+
      2*fderiv ℝ (logarithmicScale5 S g Ω₁ Ω₂) (B.forward x) (fderiv ℝ B.forward x u) := by
  let y := B.forward x
  let v := fderiv ℝ B.forward x u
  let ℓ := logarithmicScale5 S g Ω₁ Ω₂
  let a := Real.exp (ℓ y)
  let k := horizonNullGen5 y
  let b := fderiv ℝ ℓ y v
  have hy : y∈S.horizonSet5 := B.forward_horizon hx
  have hv : radialCovector5 S y v=0 := (B.forward_tangent_deriv D hx hu).2.1
  have hA : 0<a := Real.exp_pos _
  have hscale : fderiv ℝ B.forward x (horizonNullGen5 x)=a • k := B.forward_generator_scale_exp D hx
  have hOld : connectionVector5 g y v k=(S.horizonTwistForm5 g y v/2) • k := horizonK_connection D.vacuum (fun _ h => h.1) D.gaussian_null_gauge
    (fun _ h w => horizon_null_covector D h w) D.non_expanding hy hv
  have hNew : connectionVector5 B.adaptedMetric x u (horizonNullGen5 x)=
      (S.horizonTwistForm5 B.adaptedMetric x u/2) • horizonNullGen5 x := horizonK_connection (B.adaptedVacuum D) B.horizon_subset_source (B.adaptedGaussianNullGauge D)
    (fun _ h w => B.adapted_horizon_null_covector D h w)
    (fun _ h _ _ h1 h2 => B.adapted_nonexpanding D h h1 h2) hx hu
  obtain ⟨γ,hγ0,hγ,hH⟩ := exists_horizon_tangent_path hx hu
  have hder := B.generator_pushforward_path_deriv D hx hγ0 hγ hH
  have hnd : (pullbackSym2_5 B.forward g (γ 0)).det≠0 := by
    rw [hγ0]
    exact ((B.adaptedVacuum D).lorentzian _ (B.horizon_subset_source hx)).det_neg.ne
  have ht : γ 0∈B.source := by rw [hγ0]; exact B.horizon_subset_source hx
  have hCV := connection_pullback_velocity (F:=B.forward) (γ:=γ) (t:=0) (u:=u)
    (v:=horizonNullGen5 x) (a:=(a*b) • k) D.vacuum B.source_open (B.forward_smooth D)
    (fun _ h => (B.forward_maps h).1) ht hnd hγ hder
  rw [hγ0] at hCV
  change fderiv ℝ B.forward x (connectionVector5 B.adaptedMetric x u (horizonNullGen5 x))=
    (a*b) • k+connectionVector5 g y v (fderiv ℝ B.forward x (horizonNullGen5 x)) at hCV
  rw [hNew,map_smul,hscale] at hCV
  have hmul : connectionVector5 g y v (a • k)=a • connectionVector5 g y v k := by
    ext i
    simp [connectionVector5,PiLp.smul_apply,Fin.sum_univ_five]
    ring
  rw [hmul,hOld] at hCV
  have hVal := congr_arg (fun w : Vec5 => w 0) hCV
  simp [k,horizonNullGen5,basisVec5,EuclideanSpace.single,PiLp.add_apply,PiLp.smul_apply] at hVal
  change S.horizonTwistForm5 B.adaptedMetric x u=S.horizonTwistForm5 g y v+2*b
  have hEq : a*(S.horizonTwistForm5 B.adaptedMetric x u-
      (S.horizonTwistForm5 g y v+2*b))=0 := by linear_combination 2*hVal
  exact sub_eq_zero.mp ((mul_eq_zero.mp hEq).resolve_left hA.ne')

end ReslicingOrbitChart
end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
