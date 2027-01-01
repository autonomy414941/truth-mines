/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.ExternalPartitionContinuity
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Compact periodic external-field maximization

The actual finite determinant weights are continuous and uniformly
bounded on the genuine unit-link phase space. Integer link
periodicity transports every external field to the compact
fundamental cube; consequently each actual shifted partition has a
global maximizer.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset Matrix MeasureTheory
open scoped BigOperators
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

omit [∀ μ, NeZero (L μ)] in
theorem continuous_wilsonLinkMatrix (κ : ℝ) :
    Continuous (wilsonLinkMatrix (L := L) κ) := by
  apply continuous_pi
  intro p
  apply continuous_pi
  intro q
  unfold wilsonLinkMatrix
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
theorem continuous_staggeredLinkMatrix (m : ℝ) :
    Continuous (staggeredLinkMatrix (L := L) m) := by
  apply continuous_pi
  intro p
  apply continuous_pi
  intro q
  unfold staggeredLinkMatrix
  refine continuous_const.add (continuous_const.mul ?_)
  apply continuous_finsetSum
  intro μ _
  apply continuous_const.mul
  apply Continuous.sub
  · by_cases h : q=shiftSite p μ
    · simp only [h,ite_true]; exact continuous_apply (p,μ)
    · simp only [h,ite_false]; exact continuous_const
  · by_cases h : p=shiftSite q μ
    · simp only [h,ite_true]; exact continuous_star.comp (continuous_apply (q,μ))
    · simp only [h,ite_false]; exact continuous_const

omit [∀ μ, NeZero (L μ)] in
theorem continuous_antiperiodicLinks (e₀ : ℝ) :
    Continuous (antiperiodicLinks (L := L) e₀) := by
  apply continuous_pi
  intro p
  unfold antiperiodicLinks linkU1
  fun_prop

theorem continuous_wilsonFermionWeight (nf : ℕ) (κ e₀ : ℝ) :
    Continuous (wilsonFermionWeight (L := L) nf κ e₀) := by
  have hD := (continuous_wilsonLinkMatrix (L := L) κ).matrix_det
  have h := Complex.continuous_re.comp ((hD.comp (continuous_antiperiodicLinks e₀)).pow nf)
  change Continuous (fun A : NoncompactGaugeConfig L ↦ ((wilsonDiracMatrix L κ e₀ A).det^nf).re)
  simp_rw [wilsonDiracMatrix_eq_linkMatrix]
  exact h

theorem continuous_staggeredFermionWeight (nf : ℕ) (m e₀ : ℝ) :
    Continuous (staggeredFermionWeight (L := L) nf m e₀) := by
  have hD := (continuous_staggeredLinkMatrix (L := L) m).matrix_det
  have h := Complex.continuous_re.comp ((hD.comp (continuous_antiperiodicLinks e₀)).pow nf)
  change Continuous (fun A : NoncompactGaugeConfig L ↦ ((staggeredDiracMatrix L m e₀ A).det^nf).re)
  simp_rw [staggeredDiracMatrix_eq_linkMatrix]
  exact h

/-- Genuine compact phase space of all unit link values. -/
def unitLinkSpace (L : Fin 4 → ℕ) : Set (Link4D L → ℂ) :=
  Set.pi Set.univ fun _ ↦ Metric.sphere (0 : ℂ) 1

theorem unitLinkSpace_compact (L : Fin 4 → ℕ) : IsCompact (unitLinkSpace L) :=
  isCompact_univ_pi fun _ ↦ isCompact_sphere _ _

theorem unitLinkSpace_nonempty (L : Fin 4 → ℕ) : (unitLinkSpace L).Nonempty := by
  refine ⟨fun _ ↦ 1,?_⟩
  simp [unitLinkSpace]

omit [∀ μ, NeZero (L μ)] in
theorem antiperiodicLinks_mem_unitLinkSpace (e₀ : ℝ) (A : NoncompactGaugeConfig L) :
    antiperiodicLinks e₀ A ∈ unitLinkSpace L := by
  intro p _
  change dist (antiperiodicLinks e₀ A p) 0 = 1
  rw [dist_zero_right]
  unfold antiperiodicLinks
  rw [norm_mul,linkU1_norm,mul_one]
  unfold antiperiodicSign
  split_ifs <;> norm_num

omit [∀ μ, NeZero (L μ)] in
/-- The genuine compact phase space provides a uniform finite bound
for every continuous scalar function of the unit link values. -/
theorem unitLinkSpace_continuous_bound (f : (Link4D L → ℂ) → ℝ) (hf : Continuous f) :
    ∃ B : ℝ, ∀ U ∈ unitLinkSpace L, |f U| ≤ B := by
  obtain ⟨U0,hU0,hmax⟩ :=
    (unitLinkSpace_compact L).exists_isMaxOn (unitLinkSpace_nonempty L) hf.abs.continuousOn
  exact ⟨|f U0|,fun U hU ↦ hmax hU⟩

theorem wilsonFermionWeight_bounded (nf : ℕ) (κ e₀ : ℝ) :
    ∃ B : ℝ, ∀ A : NoncompactGaugeConfig L, |wilsonFermionWeight nf κ e₀ A| ≤ B := by
  let f : (Link4D L → ℂ) → ℝ := fun U ↦ ((wilsonLinkMatrix κ U).det ^ nf).re
  have hf : Continuous f :=
    Complex.continuous_re.comp ((continuous_wilsonLinkMatrix κ).matrix_det.pow nf)
  obtain ⟨B,hB⟩ := unitLinkSpace_continuous_bound f hf
  refine ⟨B,fun A ↦ ?_⟩
  rw [wilsonFermionWeight,wilsonDiracMatrix_eq_linkMatrix]
  exact hB _ (antiperiodicLinks_mem_unitLinkSpace e₀ A)

theorem staggeredFermionWeight_bounded (nf : ℕ) (m e₀ : ℝ) :
    ∃ B : ℝ, ∀ A : NoncompactGaugeConfig L, |staggeredFermionWeight nf m e₀ A| ≤ B := by
  let f : (Link4D L → ℂ) → ℝ := fun U ↦ ((staggeredLinkMatrix m U).det ^ nf).re
  have hf : Continuous f :=
    Complex.continuous_re.comp ((continuous_staggeredLinkMatrix m).matrix_det.pow nf)
  obtain ⟨B,hB⟩ := unitLinkSpace_continuous_bound f hf
  refine ⟨B,fun A ↦ ?_⟩
  rw [staggeredFermionWeight,staggeredDiracMatrix_eq_linkMatrix]
  exact hB _ (antiperiodicLinks_mem_unitLinkSpace e₀ A)

theorem wilsonShiftedPartitionFunction_continuous (nf : ℕ) (κ e₀ ξ : ℝ)
    (he : 0 < e₀) (hξ : 0 < ξ) :
    Continuous (wilsonShiftedPartitionFunction L nf κ e₀ ξ) := by
  obtain ⟨B,hB⟩ := wilsonFermionWeight_bounded (L := L) nf κ e₀
  exact shiftedFermionIntegral_continuous e₀ ξ he hξ (wilsonFermionWeight nf κ e₀)
    (continuous_wilsonFermionWeight nf κ e₀) B hB

theorem staggeredShiftedPartitionFunction_continuous (nf : ℕ) (m e₀ ξ : ℝ)
    (he : 0 < e₀) (hξ : 0 < ξ) :
    Continuous (staggeredShiftedPartitionFunction L nf m e₀ ξ) := by
  obtain ⟨B,hB⟩ := staggeredFermionWeight_bounded (L := L) nf m e₀
  exact shiftedFermionIntegral_continuous e₀ ξ he hξ (staggeredFermionWeight nf m e₀)
    (continuous_staggeredFermionWeight nf m e₀) B hB

theorem shiftedFermionIntegral_periodic (e₀ ξ : ℝ) (W : NoncompactGaugeConfig L → ℝ)
    (hW : ∀ A (k : Link4D L → ℤ), W (fun p ↦ A p + (2 * Real.pi/e₀) * (k p : ℝ)) = W A)
    (h : NoncompactGaugeConfig L) (k : Link4D L → ℤ) :
    shiftedFermionIntegral e₀ ξ W (fun p ↦ h p + (2 * Real.pi/e₀) * (k p : ℝ)) =
      shiftedFermionIntegral e₀ ξ W h := by
  unfold shiftedFermionIntegral
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro A
  have hh : A + (fun p ↦ h p + (2 * Real.pi/e₀) * (k p : ℝ)) =
      fun p ↦ (A+h) p + (2 * Real.pi/e₀) * (k p : ℝ) := by
    funext p; simp only [Pi.add_apply]; ring
  change freeMaxwellBoltzmannWeight L ξ A * W (A+fun p ↦ h p+2*Real.pi/e₀*(k p : ℝ)) =
    freeMaxwellBoltzmannWeight L ξ A * W (A+h)
  rw [hh,hW]

omit [∀ μ, NeZero (L μ)] in
/-- Existence of an exact global maximum from continuity and genuine
integer periodicity on the original link field. -/
theorem exists_globalMax_of_linkPeriod
    (e₀ : ℝ) (he : 0 < e₀) (Z : NoncompactGaugeConfig L → ℝ) (hZ : Continuous Z)
    (hP : ∀ h (k : Link4D L → ℤ), Z (fun p ↦ h p + (2 * Real.pi/e₀) * (k p : ℝ)) = Z h) :
    ∃ h, ∀ g, Z g ≤ Z h := by
  let P : ℝ := 2 * Real.pi / e₀
  have hPpos : 0 < P := div_pos (mul_pos two_pos Real.pi_pos) he
  let S : Set (NoncompactGaugeConfig L) := Set.pi Set.univ fun _ ↦ Set.Icc 0 P
  have hs : IsCompact S := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hne : S.Nonempty := ⟨0,fun p _ ↦ ⟨le_rfl,hPpos.le⟩⟩
  obtain ⟨h,hh,hmax⟩ := hs.exists_isMaxOn hne hZ.continuousOn
  refine ⟨h,fun g ↦ ?_⟩
  let k : Link4D L → ℤ := fun p ↦ -⌊g p / P⌋
  let g' : NoncompactGaugeConfig L := fun p ↦ g p + P * (k p : ℝ)
  have hg : g' ∈ S := by
    intro p _
    have hl := Int.floor_le (g p/P)
    have hu := Int.lt_floor_add_one (g p/P)
    rw [le_div_iff₀ hPpos] at hl
    rw [div_lt_iff₀ hPpos] at hu
    change 0 ≤ g p + P * (k p : ℝ) ∧ g p + P * (k p : ℝ) ≤ P
    dsimp [k]
    push_cast
    constructor <;> linarith
  have heq : Z g' = Z g := hP g k
  rw [← heq]
  exact hmax hg

theorem wilsonShiftedPartitionFunction_exists_max (nf : ℕ) (κ e₀ ξ : ℝ)
    (he : 0 < e₀) (hξ : 0 < ξ) :
    ∃ h, ∀ g, wilsonShiftedPartitionFunction L nf κ e₀ ξ g ≤
      wilsonShiftedPartitionFunction L nf κ e₀ ξ h :=
  exists_globalMax_of_linkPeriod e₀ he _ (wilsonShiftedPartitionFunction_continuous nf κ e₀ ξ he hξ)
    (shiftedFermionIntegral_periodic e₀ ξ (wilsonFermionWeight nf κ e₀)
      (wilsonFermionWeight_integerPeriod nf κ e₀ he))

theorem staggeredShiftedPartitionFunction_exists_max (nf : ℕ) (m e₀ ξ : ℝ)
    (he : 0 < e₀) (hξ : 0 < ξ) :
    ∃ h, ∀ g, staggeredShiftedPartitionFunction L nf m e₀ ξ g ≤
      staggeredShiftedPartitionFunction L nf m e₀ ξ h :=
  exists_globalMax_of_linkPeriod e₀ he _ (staggeredShiftedPartitionFunction_continuous nf m e₀ ξ he hξ)
    (shiftedFermionIntegral_periodic e₀ ξ (staggeredFermionWeight nf m e₀)
      (staggeredFermionWeight_integerPeriod nf m e₀ he))

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
