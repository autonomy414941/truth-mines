/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.ActualHolonomyScalarIntegral
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.RegulatedNeutralPairing
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.ExternalPartitionMaximum
import Mathlib.Tactic.FunProp

/-!
# Actual continuous bounded half-minor amplitudes

The compact unit-link phase space controls each genuine minor,
including the fixed Wilson spin basis, uniformly in all real
half-link coordinates. There is no bound assumed on the noncompact
half itself.
-/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset Matrix
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

private def positiveHalfInjection (α : Fin 4) (M : ℕ) :
    CoulombHalfData L α M →ₗ[ℝ] CoulombHalfProduct L α M where
  toFun a := ((a,0),0)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

theorem continuous_positiveHalfExtension (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M) :
    Continuous (positiveHalfExtension (L := L) α M hL hM) := by
  let T : CoulombHalfData L α M →ₗ[ℝ] NoncompactGaugeConfig L :=
    (twoCutCoulomb (L := L) α M).subtype.comp
      ((halfCoulombEquiv α M hL hM).toLinearMap.comp (positiveHalfInjection α M))
  exact T.continuous_of_finiteDimensional

theorem continuous_halfBoundaryTrace (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M) :
    Continuous (halfBoundaryTrace (L := L) α M hL hM) := by
  apply continuous_pi
  intro p
  unfold halfBoundaryTrace
  exact (continuous_apply p.2).comp (continuous_subtype_val.comp ((continuous_apply _).comp continuous_fst))

omit [∀ μ, NeZero (L μ)] in
theorem continuous_periodicLinks (e₀ : ℝ) : Continuous (periodicLinks (L := L) e₀) :=
  continuous_pi fun p ↦ linkU1_continuous e₀ p.1 p.2

omit [∀ μ, NeZero (L μ)] in
theorem periodicLinks_mem_unitLinkSpace (e₀ : ℝ) (A : NoncompactGaugeConfig L) :
    periodicLinks e₀ A ∈ unitLinkSpace L := by
  intro p _
  change dist (periodicLinks e₀ A p) 0 = 1
  rw [dist_zero_right]
  exact linkU1_norm e₀ A p.1 p.2

omit [∀ μ, NeZero (L μ)] in
theorem continuous_wilsonSpinMatrix (G : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) (κ : ℝ) :
    Continuous (wilsonSpinMatrix (L := L) G κ) := by
  apply continuous_pi
  intro p
  apply continuous_pi
  intro q
  simp_rw [wilsonSpinMatrix_entry]
  refine continuous_const.sub (continuous_const.mul ?_)
  apply continuous_finsetSum
  intro μ _
  apply Continuous.add
  · by_cases h : q.1=shiftSite p.1 μ
    · simp only [h,ite_true]
      exact (continuous_apply (p.1,μ)).mul continuous_const
    · simp only [h,ite_false]
      exact continuous_const
  · by_cases h : p.1=shiftSite q.1 μ
    · simp only [h,ite_true]
      exact (continuous_star.comp (continuous_apply (q.1,μ))).mul continuous_const
    · simp only [h,ite_false]
      exact continuous_const

omit [∀ μ, NeZero (L μ)] in
theorem continuous_staggeredPositiveBlock (α : Fin 4) (M : ℕ) (m : ℝ) :
    Continuous (staggeredPositiveBlock (L := L) α M m) := by
  apply continuous_pi
  intro p
  apply continuous_pi
  intro q
  exact (continuous_apply q.val).comp
    ((continuous_apply p.val).comp (continuous_staggeredLinkMatrix m))

omit [∀ μ, NeZero (L μ)] in
theorem continuous_wilsonPositiveBlock (α : Fin 4) (M : ℕ) (κ : ℝ) :
    Continuous (wilsonPositiveBlock (L := L) α M κ) := by
  apply continuous_pi
  intro p
  apply continuous_pi
  intro q
  exact (continuous_apply (q.1.val,q.2)).comp
    ((continuous_apply (p.1.val,p.2)).comp (continuous_wilsonSpinMatrix (axisGamma α) κ))

section Minors

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace Ω]

theorem continuous_halfMinor (t : CutMinorIndex ι) :
    Continuous (t.halfMinor : Matrix ι ι ℂ → ℂ) := by
  unfold CutMinorIndex.halfMinor
  simp_rw [Matrix.compound_apply]
  apply Continuous.matrix_det
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  change Continuous (fun A : Matrix ι ι ℂ ↦ A _ _)
  exact (continuous_apply _).comp (continuous_apply _)

theorem continuous_tupleMinor (N : ℕ) (t : Fin N → CutMinorIndex ι)
    (A : Ω → Matrix ι ι ℂ) (hA : Continuous A) :
    Continuous (fun x ↦ ∏ j, (t j).halfMinor (A x)) :=
  continuous_finsetProd _ fun j _ ↦ (continuous_halfMinor (t j)).comp hA

end Minors

/-- Every tuple amplitude on the actual independent half is a
bounded continuous function. The uniform bound for the minor is
obtained on the compact link phase torus. -/
theorem actualHalfAmplitude_continuous_bounded {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M) (e₀ : ℝ)
    (h : NoncompactGaugeConfig L) (A : (Link4D L → ℂ) → Matrix ι ι ℂ) (hA : Continuous A)
    (N : ℕ) (t : Fin N → CutMinorIndex ι)
    (F : CoulombHalfData L α M → ℂ) (hF : Continuous F)
    (C : ℝ) (hC0 : 0≤C) (hC : ∀ a, ‖F a‖≤C) :
    let f (a : CoulombHalfData L α M) :=
      F a * ∏ j, (t j).halfMinor (A (periodicLinks e₀ (positiveHalfExtension α M hL hM a+h)))
    Continuous f ∧ ∃ D : ℝ, 0≤D ∧ ∀ a, ‖f a‖≤D := by
  dsimp only
  have hP : Continuous (fun a : CoulombHalfData L α M ↦
      periodicLinks e₀ (positiveHalfExtension α M hL hM a+h)) :=
    (continuous_periodicLinks e₀).comp ((continuous_positiveHalfExtension α M hL hM).add continuous_const)
  let Q (U : Link4D L → ℂ) := ∏ j, (t j).halfMinor (A U)
  have hQ : Continuous Q := continuous_tupleMinor N t A hA
  obtain ⟨D,hD⟩ := unitLinkSpace_continuous_bound (fun U ↦ ‖Q U‖) hQ.norm
  have hD0 : 0≤D := (abs_nonneg _).trans (hD _ (periodicLinks_mem_unitLinkSpace e₀ h))
  refine ⟨hF.mul (hQ.comp hP),C*D,mul_nonneg hC0 hD0,?_⟩
  intro a
  rw [norm_mul]
  apply mul_le_mul (hC a) _ (norm_nonneg _) hC0
  exact le_trans (le_abs_self _) (hD _ (periodicLinks_mem_unitLinkSpace _ _))

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
