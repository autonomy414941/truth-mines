/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingFullTorusTensors5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.HorizonJetInduction5

@[expose] public noncomputable section

open Filter Finset Function Matrix Metric Real Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing

variable {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}

/-- A collar admitting affine Gaussian-null coordinates with zero surface
gravity needs no further generator normalization. This is essential when
the subcritical inequality was specified in a particular adapted chart. -/
lemma normalizedBeltF_eq_zero_of_affine (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    (hΩ₁ : Ω₁≠0) (hIrr : Irrational (Ω₂/Ω₁))
    (hκ : ∀ x∈S.horizonSet5,S.horizonSurfaceGravity5 g x=0)
    {x : Vec3} (hx : x∈beltDomain3) :
    normalizedBeltF S g x=0 := by
  have hα : ∀ y∈beltDomain3,beltAlpha S g y=0 := by
    intro y hy
    rw [beltAlpha_eq_ambient D hy]
    apply hκ
    change proj4 (embed4_5 0 (S.chart (y 0) (y 1) (y 2)))∈S.crossSectionSet3
    rw [proj4_embed4_5]
    exact sectionChartPoint_mem S hy
  have hInv : beltAngularInvariant (normalizedBeltF S g) :=
    beltAngularInvariant_of_lie_zero hΩ₁ hIrr (normalizedBeltF_smooth D)
      (normalizedBeltF_periodic D) (fun y hy => (normalizedBeltF_drift D hy).trans (hα y hy))
  have hOne := normalizedBeltA_average_eq_one D hx
  unfold averageBelt normalizedBeltA at hOne
  simp_rw [hInv x hx,boxAverage_const] at hOne
  have hzero := Real.exp_injective (hOne.trans Real.exp_zero.symm)
  linarith

/-- The full tangent differential vanishes, including at the polar axes;
the argument uses the dense belt only for the local derivative and
extends the genuine ambient tangent covector by continuity. -/
lemma normalizedF_tangent_eq_zero_of_affine (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    (hΩ₁ : Ω₁≠0) (hIrr : Irrational (Ω₂/Ω₁))
    (hκ : ∀ x∈S.horizonSet5,S.horizonSurfaceGravity5 g x=0)
    {q : Vec4} (hq : q∈S.crossSectionSet3) {v : Vec4}
    (hv : @inner ℝ Vec4 _ (S.gradR4 q) v=0) :
    fderiv ℝ (ambientNormalizedF S g) q v=0 := by
  let F := fun q => (fderiv ℝ (ambientNormalizedF S g) q).comp (tangentProj4CLM S q)
  have hF : ContDiffOn ℝ (⊤ : ℕ∞) F S.U_shell :=
    ((ambientNormalizedF_smooth D.vacuum).fderiv_of_isOpen S.isOpen_shell (by simp)).clm_comp
      (tangentProj4CLM_smooth S)
  have hB : ∀ x∈beltDomain3,F (sectionChartPoint S x)=0 := by
    intro x hx
    apply tangentCovector_ext_belt D hx
    · unfold F
      rw [ContinuousLinearMap.comp_apply,tangentProj4CLM_normal S (sectionChartPoint_mem S hx).1,map_zero]
    · simp
    · intro i
      unfold F
      rw [ContinuousLinearMap.comp_apply,tangentProj4CLM_fixed S (sectionChartTangent_orth S hx i)]
      have hev : (fun y => ambientNormalizedF S g (sectionChartPoint S y))=ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [isOpen_beltDomain3.mem_nhds hx] with y hy
        exact (ambientNormalizedF_eq_belt D hy).trans (normalizedBeltF_eq_zero_of_affine D hΩ₁ hIrr hκ hy)
      have hdF := ((ambientNormalizedF_smooth D.vacuum).contDiffAt
        (S.isOpen_shell.mem_nhds (sectionChartPoint_mem S hx).1)).differentiableAt (by simp)
      have hdX := ((sectionChartPoint_smooth S).contDiffAt
        (isOpen_beltDomain3.mem_nhds hx)).differentiableAt (by simp)
      have hh := hdF.hasFDerivAt.comp x hdX.hasFDerivAt
      change HasFDerivAt (fun y => ambientNormalizedF S g (sectionChartPoint S y)) _ x at hh
      have he := congr_arg (fun L : Vec3→L[ℝ] ℝ => L (basisVec3 i))
        (hev.fderiv_eq (𝕜:=ℝ))
      rw [hh.fderiv] at he
      simpa [sectionChartTangent,ContinuousLinearMap.comp_apply] using he
  have heq := eqOn_section_of_belt (F := F)
    (H := fun _ => (0:Grad4)) hF.continuousOn continuousOn_const hB q hq
  have he := DFunLike.congr_fun heq v
  unfold F at he
  rw [ContinuousLinearMap.comp_apply,tangentProj4CLM_fixed S hv] at he
  exact he

lemma affine_twist_torus_invariant (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    (hΩ₁ : Ω₁≠0) (hIrr : Irrational (Ω₂/Ω₁))
    (hκ : ∀ x∈S.horizonSet5,S.horizonSurfaceGravity5 g x=0)
    {q : Vec4} (hq : q∈S.crossSectionSet3) (a b : ℝ) {v : Vec4}
    (hv : @inner ℝ Vec4 _ (S.gradR4 q) v=0) :
    S.horizonTwistForm5 g (embed4_5 0 (rotT2_4 a b q)) (embed4_5 0 (rotT2_4 a b v))=
    S.horizonTwistForm5 g (embed4_5 0 q) (embed4_5 0 v) := by
  have hv' : @inner ℝ Vec4 _ (S.gradR4 (rotT2_4 a b q)) (rotT2_4 a b v)=0 := by
    rw [S.gradR4_rotT2_4 a b hq.1,rotT2_4_inner]; exact hv
  have he := ambientRescaledTwist_torus_invariant D hΩ₁ hIrr hq a b hv
  unfold ambientRescaledTwistPair at he
  rw [normalizedF_tangent_eq_zero_of_affine D hΩ₁ hIrr hκ hq hv,
    normalizedF_tangent_eq_zero_of_affine D hΩ₁ hIrr hκ (crossSection_rot S hq a b) hv'] at he
  simpa using he

/-- No further coordinate normalization is needed to deduce all-order
horizon jets in an arbitrary adapted affine chart. -/
theorem jet_data_of_affine (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    (hΩ₁ : Ω₁≠0) (hIrr : Irrational (Ω₂/Ω₁))
    (hκ : ∀ x∈S.horizonSet5,S.horizonSurfaceGravity5 g x=0) :
    FiveDimJetHorizonCollarData S g Ω₁ Ω₂ where
  vacuum := D.vacuum
  nonzero_angular_velocity := D.nonzero_angular_velocity
  killing_T := D.killing_T
  gaussian_null_gauge := D.gaussian_null_gauge
  horizon_generator_null := D.horizon_generator_null
  horizon_null_normal := D.horizon_null_normal
  section_spacelike := D.section_spacelike
  non_expanding := D.non_expanding
  section_metric_torus_invariant := by
    intro q hq a b u v hu hv
    exact old_sectionMetric_torus_invariant D hΩ₁ hIrr hq a b hu hv
  horizon_twist_torus_invariant := by
    intro q hq a b v hv
    exact affine_twist_torus_invariant D hΩ₁ hIrr hκ hq a b hv
  zero_mean_surface_gravity := D.zero_mean_surface_gravity

end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
