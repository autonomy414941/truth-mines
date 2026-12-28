module

public import TruthMines.Results.VacuumPastContinuation.KasnerChart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The compressed Kasner chart has the correct metric blocks and orientation -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumPastContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCurvatureContinuation
open TruthMines.Results.VacuumCurvatureContinuation.Fermi
open TruthMines.Results.VacuumCurvatureContinuation.Frame
open Travel
open Geometry
namespace Example

abbrev P := present kasnerDevelopment4
abbrev initial := kasnerDevelopment4.cauchySlice

theorem compatible_chart : compatible P chart := by
  intro e he
  have hh : e = OpenPartialHomeomorph.refl V := he
  subst e
  constructor
  · exact ⟨fun p hp => (smooth (esm (p := p) hp.2)).contDiffWithinAt,
      fun p hp => sign (esm (p := p) hp.2) (ed hp.2) (inv_pos.mpr (neg_pos.mpr hp.2))⟩
  exact ⟨fun p _ => (smooth (csm p)).contDiffWithinAt,
    fun p _ => sign (csm p) (cd p) (Real.exp_pos _)⟩

theorem selected (p : V) :
    Classical.choose (P.covers p) = OpenPartialHomeomorph.refl V :=
  Set.mem_singleton_iff.mp (Classical.choose_spec (singleChartAtlas4.covers p)).1

theorem entry {p : V} (hp : p ∈ chart.target) (i j : Idx) :
    form P chart.symm p i j = kasnerLogMetric4 (chart.symm p) i j *
      (if i = 0 then (-p 0)⁻¹ else 1) * (if j = 0 then (-p 0)⁻¹ else 1) := by
  have h := jac (ed (p := p) hp)
  dsimp only [form,pull,Matrix.of_apply]
  rw [selected]
  change (∑ a : Idx, ∑ b : Idx, kasnerLogMetric4 (chart.symm p) a b *
    pderivE4 i (fun q => mark expand q a) p * pderivE4 j (fun q => mark expand q b) p) = _
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp [h]
    · intro k _ hk
      simp [h,hk]
    · simp
  · intro k _ hk
    simp [h,hk]
  · simp

theorem no_cross {p : V} (hp : p ∈ chart.target) (j : Fin 3) :
    form P chart.symm p 0 j.succ = 0 := by
  rw [entry hp]
  simp [kasnerLogMetric4,diagonalTimeMetric4,Ne.symm (Fin.succ_ne_zero j)]

theorem positive {p : V} (hp : p ∈ chart.target) :
    (spatial (form P chart.symm p)).PosDef := by
  have he : spatial (form P chart.symm p) = admSpatialBlock4 kasnerLogMetric4 (chart.symm p) := by
    ext i j
    change form P _ _ i.succ j.succ = kasnerLogMetric4 _ i.succ j.succ
    rw [entry hp]
    simp
  rw [he]
  exact (diagonalTimeMetric4_adm_props kasnerScale4_pos _).2.1

theorem pairing_eq {p : V} (hp : p ∈ chart.target) (v : Col) :
    pairing P chart.symm p v = -(kasnerScale4 0 (chart.symm p 0))^2 * ((-p 0)⁻¹ * v 0) := by
  unfold pairing
  rw [selected]
  change (∑ a : Idx, ∑ b : Idx, kasnerLogMetric4 (chart.symm p) a b *
    (∑ i, pderivE4 i (fun q => mark expand q a) p * v i) * basisE4 0 b) = _
  simp [Fin.sum_univ_four,basisE4_apply,kasnerLogMetric4,diagonalTimeMetric4,Matrix.diagonal_apply,jac (ed (p := p) hp)]

theorem splitting : Splitting P initial chart := by
  refine ⟨compatible_chart,rfl,rfl,?_,fun _ hp => no_cross hp,fun _ hp => positive hp,?_⟩
  · intro p
    change p 0 = 0 ↔ -Real.exp (-p 0) = -1
    simp
  intro p hp
  have hn := kasnerScale4_pos 0 (chart.symm p 0)
  have ht : 0 < (-p 0)⁻¹ := inv_pos.mpr (neg_pos.mpr hp)
  have hc : 0 < lapse (form P chart.symm p) := by
    rw [lapse,clockSq (no_cross hp),entry hp]
    simp only [kasnerLogMetric4,diagonalTimeMetric4,Matrix.diagonal_apply_eq,ite_true,
      neg_mul,neg_neg]
    exact Real.sqrt_pos.mpr (by positivity)
  rw [pairing_eq hp]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos hn))
    (mul_pos ht (inv_pos.mpr hc))

end Example

end TruthMines.Results.VacuumPastContinuation
