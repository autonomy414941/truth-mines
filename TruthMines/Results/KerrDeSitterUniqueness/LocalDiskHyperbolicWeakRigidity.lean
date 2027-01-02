/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskHyperbolicWeakSystem
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskSemilinearBootstrap
import Mathlib.Tactic

/-! # Weak second-scale hyperbolic harmonic rigidity

Actual weak C¹ limits with locally Hölder first derivatives satisfy a
smooth semilinear system in the genuine finite-vector jet domain.
The verified local Schauder bootstrap yields smoothness. The weak
equations become pointwise, so the classical finite-energy Bochner
argument applies to the same real coordinate fields.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff BigOperators Laplacian NNReal
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

theorem hyperbolicPair_weak_smooth {p Y : Plane→ℝ}
    (hp : ContDiff ℝ 1 p) (hY : ContDiff ℝ 1 Y)
    {α : ℝ≥0} (hα : 0<α) (hα' : α<1)
    (hlocal : ∀R>0,∃ Cp CY : ℝ≥0,
      HolderOnWith Cp α (fderiv ℝ p) (closedBall 0 R) ∧
      HolderOnWith CY α (fderiv ℝ Y) (closedBall 0 R))
    (hpw : ∀φ,IsSmoothTestOn (univ:Set Plane) φ→
      (∫ x,p x*Δ φ x)=∫ x,(-2*∑ i : Fin 2,(hyperbolicZ p Y i x)^2)*φ x)
    (hYw : ∀φ,IsSmoothTestOn (univ:Set Plane) φ→
      (∫ x,Y x*Δ φ x)=∫ x,(4*physicalGradientDot p Y x)*φ x) :
    ContDiff ℝ ∞ p ∧ ContDiff ℝ ∞ Y := by
  have hpack : ContDiff ℝ ∞ (hyperbolicPair p Y) := by
    apply contDiffOn_univ.mp
    apply local_semilinear_weak_contDiffOn (n:=2) (V:=univ)
      (F:=hyperbolicJetRHS) isOpen_univ isOpen_univ
      hyperbolicJetRHS_smooth.contDiffOn hα hα'
      (hyperbolicPair_contDiff hp hY).contDiffOn
    · intro z _
      let R := ‖z‖+2
      have hR : 0<R := by dsimp [R]; positivity
      obtain ⟨Cp,CY,hCp,hCY⟩ := hlocal R hR
      have hsub : closedBall z (1:ℝ)⊆closedBall 0 R := by
        intro y hy
        have H := mem_closedBall.mp hy
        dsimp [R]
        rw [mem_closedBall,dist_zero_right]
        linarith [dist_triangle y z (0:Plane),dist_zero_right y,dist_zero_right z]
      exact ⟨1,by norm_num,subset_univ _,Cp+CY,
        (hyperbolicPair_fderiv_holder hp hY hCp hCY).mono hsub⟩
    · exact fun _ _=>mem_univ _
    · exact hyperbolicPair_weak hp hY hpw hYw
  constructor
  · have H := (EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 2)).contDiff.comp hpack
    have he : (EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 2))∘hyperbolicPair p Y=p :=
      funext (hyperbolicPair_apply_zero p Y)
    rw [he] at H
    exact H
  · have H := (EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 2)).contDiff.comp hpack
    have he : (EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 2))∘hyperbolicPair p Y=Y :=
      funext (hyperbolicPair_apply_one p Y)
    rw [he] at H
    exact H

theorem hyperbolic_weak_finite_energy_zero {p Y : Plane→ℝ}
    (hp : ContDiff ℝ 1 p) (hY : ContDiff ℝ 1 Y)
    {α : ℝ≥0} (hα : 0<α) (hα' : α<1)
    (hlocal : ∀R>0,∃ Cp CY : ℝ≥0,
      HolderOnWith Cp α (fderiv ℝ p) (closedBall 0 R) ∧
      HolderOnWith CY α (fderiv ℝ Y) (closedBall 0 R))
    (hpw : ∀φ,IsSmoothTestOn (univ:Set Plane) φ→
      (∫ x,p x*Δ φ x)=∫ x,(-2*∑ i : Fin 2,(hyperbolicZ p Y i x)^2)*φ x)
    (hYw : ∀φ,IsSmoothTestOn (univ:Set Plane) φ→
      (∫ x,Y x*Δ φ x)=∫ x,(4*physicalGradientDot p Y x)*φ x)
    (hI : Integrable (hyperbolicEnergy p Y) volume) :
    ∀x,hyperbolicEnergy p Y x=0 := by
  obtain ⟨hs,ht⟩ := hyperbolicPair_weak_smooth hp hY hα hα' hlocal hpw hYw
  have hc : Continuous (fun x=> -2*∑ i : Fin 2,(hyperbolicZ p Y i x)^2) :=
    continuous_const.mul (continuous_finsetSum _ fun i _=>(hyperbolicZ_smooth hs ht i).continuous.pow 2)
  have hcy : Continuous (fun x=>4*physicalGradientDot p Y x) := by
    unfold physicalGradientDot
    exact continuous_const.mul (continuous_finsetSum _
      fun i _=>(partialDeriv_smooth hs i).continuous.mul (partialDeriv_smooth ht i).continuous)
  have hP := smooth_weak_poisson_pointwise hs hc hpw
  have hY := smooth_weak_poisson_pointwise ht hcy hYw
  exact integrable_nonnegative_subharmonic_zero (hyperbolicEnergy_smooth hs ht)
    (hyperbolicEnergy_nonneg p Y) (hyperbolic_harmonic_energy_subharmonic hs ht
      (congrFun hP) (congrFun hY)) hI

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
