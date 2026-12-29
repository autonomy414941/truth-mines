module

public import TruthMines.Results.VacuumPastContinuation.OpticalDerivative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An integrable spatial Lipschitz cost with a small terminal tail -/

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
namespace Geometry

def bill (K : ℝ) (A : ℝ → ℝ) (t : ℝ) := charge K * (A t + 1)

def Short (K : ℝ) (A : ℝ → ℝ) (T : ℝ) :=
  0 < T ∧ T < 1 ∧ ∀ a t : ℝ, 0 < a → a ≤ t → t ≤ T →
    32 * K^3 * (∫ r in a..t, bill K A r) ≤ 1

variable {X : Type*} [TopologicalSpace X] {P : Presentation X} {S₀ : Set X} {c : Chart X}
  {D : Set X} {A : ℝ → ℝ} {K : ℝ} (B : Buffer P S₀ c D A K)

include B

theorem Buffer.pos : 0 < K := zero_lt_one.trans_le B.large

theorem Buffer.bill_pos {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) : 0 < bill K A s := by
  have h := B.nn s hs
  have hk := B.pos
  unfold bill charge
  positivity

theorem Buffer.short : ∃ T, Short K A T := by
  have hi : IntervalIntegrable (bill K A) volume 0 1 :=
    (B.int01.add (intervalIntegrable_const (c := (1 : ℝ)))).const_mul _
  let f (t : ℝ) := ∫ r in (0 : ℝ)..t, bill K A r
  have hc : ContinuousOn f (Icc 0 1) := by
    rw [← uIcc_of_le zero_le_one]
    exact intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), 32*K^3*f t < 1 := by
    have h := (hc 0 (left_mem_Icc.mpr zero_le_one)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGT zero_lt_one)
    exact (continuousWithinAt_const.mul h).eventually
      (gt_mem_nhds (show 32*K^3*f 0 < 1 by simp [f]))
  obtain ⟨T,hT,ht,h⟩ := ((show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin).and (eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds zero_lt_one) |>.and he)).exists
  refine ⟨T,hT,ht,?_⟩
  intro a t ha hat ht'
  have hn : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) T)] bill K A :=
    (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun s hs =>
      (B.bill_pos ⟨hs.1,hs.2.trans ht.le⟩).le)
  have hi' := hi.mono_set (show uIcc 0 T ⊆ uIcc (0 : ℝ) 1 by
    rw [uIcc_of_le (show 0 ≤ T from ha.le.trans (hat.trans ht')),uIcc_of_le zero_le_one]
    exact Icc_subset_Icc le_rfl ht.le)
  have hk := B.pos
  exact (mul_le_mul_of_nonneg_left
    (intervalIntegral.integral_mono_interval ha.le hat ht' hn hi') (by positivity)).trans h.le

end Geometry

end TruthMines.Results.VacuumPastContinuation
