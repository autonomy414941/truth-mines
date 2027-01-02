/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeFrozenHolderGradient
public import TruthMines.Results.KerrDeSitterUniqueness.NativeContinuousWeakGradientRepresentative
import Mathlib.Tactic

/-! # Local scalar divergence-form weak Schauder representative in E3

The genuine weak H¹ solution of the uniformly elliptic scalar
divergence equation with Hölder coefficient and flux has a local
C^{1,α} representative. The gradient Hölder representative is
derived by frozen comparison and two Campanato improvements,
not assumed as an input. Local mollification then reconstructs
the classical function representative; the ordinary weak
partials agree a.e. with its actual partial derivatives.
This is the scalar three-dimensional instance of Ambrosio's
weak regularity argument (2009–2010 lectures, Theorem 10.5). -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory MeasureTheory.Measure Metric Function
open scoped Topology ContDiff BigOperators ENNReal NNReal
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.MeasureTheory.SphereMeasure
open TruthMines.Results.KerrDeSitterUniqueness.Campanato
namespace TruthMines.Results.KerrDeSitterUniqueness.FrozenComparison

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem scalar_divergence_C1_holder_local_three {R0 α lam M:ℝ}
    (hR0:0<R0)(hα:0<α)(hα1:α<1)(hlam:0<lam)(hM:0≤M)(c:E3)(A B:ℝ≥0):
    ∃R∈Ioo (0:ℝ) R0,∀(a u:E3→ℝ)(Du F:Fin 3→E3→ℝ),
      let U:=ball c R0
      AEStronglyMeasurable a (volume.restrict U)→
      (∀z∈U,|a z|≤M)→(∀z∈U,lam≤a z)→
      HolderOnWith A ⟨α,hα.le⟩ a U→
      HolderOnWith B ⟨α,hα.le⟩ (weakGradientVector3 F) U→
      HasH1GradOn U u Du→(∀i,MemLp (F i) 2 (volume.restrict U))→
      (∀φ:E3→ℝ,IsSmoothTestOn U φ→
        (∫z in U,∑i:Fin 3,a z*Du i z*partialDeriv i φ z)=
          ∫z in U,∑i:Fin 3,F i z*partialDeriv i φ z)→
      ∃(v:E3→ℝ)(H:ℝ≥0),
        v=ᵐ[volume.restrict (closedBall c R)]u ∧
        ContDiffOn ℝ 1 v (ball c R) ∧
        HolderOnWith H ⟨α,hα.le⟩ (fderiv ℝ v) (ball c R) ∧
        (∀i,Du i=ᵐ[volume.restrict (ball c R)] partialDeriv i v):=by
  obtain ⟨τ,hτ,hmain⟩:=scalar_divergence_gradient_holder_local_three hR0 hα hα1 hlam hM c A B
  refine ⟨τ/2,⟨by linarith [hτ.1],by linarith [hτ.2,hτ.1]⟩,?_⟩
  intro a u Du F U ha hab ha0 haH hFH hu hF hweak
  obtain ⟨g,hg,H,hH⟩:=hmain a u Du F ha hab ha0 haH hFH hu hF hweak
  let R:=τ/2
  have hR:0<R:=by dsimp [R];linarith [hτ.1]
  have h2R:2*R=τ:=by dsimp [R];ring
  have hBsub:ball c (2*R)⊆U:=ball_subset_ball (by rw [h2R];exact hτ.2.le)
  have hCsub:ball c (2*R)⊆closedBall c τ:=by rw [h2R];exact ball_subset_closedBall
  have hRep(i:Fin 3):Du i=ᵐ[volume.restrict (ball c (2*R))] (fun z=>g z i):=
    by
      have hg' : g=ᵐ[volume.restrict (ball c (2*R))] weakGradientVector3 Du :=
        hg.filter_mono (ae_mono (Measure.restrict_mono hCsub le_rfl))
      exact hg'.mono (fun z hz=>by
        change g z=weakGradientVector3 Du z at hz
        simpa [weakGradientVector3] using (congrArg (fun w:E3=>w i) hz).symm)
  have hHolder:HolderOnWith H ⟨α,hα.le⟩ g (closedBall c (2*R)):=by rw [h2R];exact hH
  have hgc:ContinuousOn g (closedBall c (2*R)):=hHolder.continuousOn (show 0<(⟨α,hα.le⟩:ℝ≥0) from hα)
  obtain ⟨v,hv,hvc,hder,hVH⟩:=continuous_weak_gradient_C1_representative hR c u Du
    (hu.mono hBsub) g hgc hRep
  refine ⟨v,H,hv,hvc,hVH H ⟨α,hα.le⟩ hHolder,?_⟩
  intro i
  have hsub:ball c R⊆ball c (2*R):=ball_subset_ball (by linarith)
  filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) (hRep i),
    ae_restrict_mem measurableSet_ball] with z hz hzU
  rw [partialDeriv,(hder z hzU).fderiv,hz]
  simp [stdBasis,EuclideanSpace.inner_single_right]

end TruthMines.Results.KerrDeSitterUniqueness.FrozenComparison
