module

public import TruthMines.Results.VacuumPastContinuation.FlightCost
public import TruthMines.Results.VacuumPastContinuation.Guard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Realization of the optical hypotheses with no prior bounds off the past -/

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

variable {X : Type*} [TopologicalSpace X] {P : Presentation X} {S₀ : Set X} {c : Chart X}
  {D : Set X} {A : ℝ → ℝ} {K : ℝ} (B : Buffer P S₀ c D A K)
  {T : ℝ} {z : Space}

include B

theorem Buffer.safe {x : Space} {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hx : x ∈ labels c D t) :
    Safe (form P c.symm) A K t x := by
  obtain ⟨δ,hδ,hd⟩ := B.thick _ _ ht.1 ht.2
  exact hd t ⟨le_rfl,le_rfl⟩ x hx t x (by simpa) (by simpa)

theorem Buffer.collar (b : ℝ) (hb : b < 1) (z : Space) (a : ℝ) (ha : 0 < a) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ Icc a b, ∀ x, x+z ∈ labels c D r →
      ∀ y, ‖y-x‖ < δ → ∀ v : Space, ‖v‖ ≤ K →
        (B.sound z).F r y v ≤ (B.sound z).F r x v + bill K A r * ‖y-x‖ := by
  obtain ⟨δ,hδ,hd⟩ := B.thick a b ha hb
  refine ⟨δ,hδ,?_⟩
  intro r hr x hx y hy v hv
  have ht := ha.trans_le hr.1
  obtain ⟨s,hs,he⟩ := B.chord ht x y z v
  have hn : ‖x+s • (y-x)+z-(x+z)‖ < δ := by
    rw [add_sub_add_right_eq_sub,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs.2.le).trans_lt hy
  have hg := hd r hr _ hx r _ (by simpa) hn
  have hq := B.block (q := atLabel z r (x+s • (y-x))) (neg_lt_zero.mpr ht)
  have hm := opticalRate_bound B.large hq hg.metric
    (add_nonneg (B.nn _ ⟨ht,hr.2.trans hb.le⟩) zero_le_one) hg.variation (includeSpace (y-x)) hv
  rw [norm_includeSpace,← he] at hm
  exact sub_le_iff_le_add'.mp ((le_abs_self _).trans hm)

def Buffer.stage (hz : anchored c D z) (ht : Short K A T) : Stage (B.sound z) where
  T := T
  pos := ht.1
  K := K
  large := B.large
  cost := bill K A
  cts := continuousOn_const.mul ((B.cont.mono (Ioc_subset_Ioc le_rfl ht.2.1.le)).add
    continuousOn_const)
  nn r hr := (B.bill_pos ⟨hr.1,hr.2.trans ht.2.1.le⟩).le
  small := ht.2.2
  D t x := x+z ∈ labels c D t
  past := fun _ _ _ ha hb hv => B.captured hz ha (hb.trans ht.2.1.le) hv
  fast := by
    intro r hr x hx v hv
    have hs := B.safe ⟨hr.1,hr.2.trans_lt ht.2.1⟩ hx
    exact hs.metric.fast (B.block (neg_lt_zero.mpr hr.1)) B.large hv
  slow := by
    intro r hr x hx v hv
    have hs := B.safe ⟨hr.1,hr.2.trans_lt ht.2.1⟩ hx
    exact hs.metric.slow (B.block (neg_lt_zero.mpr hr.1)) B.large hv
  collar := fun a ha _ => B.collar _ ht.2.1 _ a ha

def Buffer.guard (hz : anchored c D z) (ht : Short K A T) : Guard (B.stage hz ht) where
  good s x := Safe (form P c.symm) A K s (x+z)
  fast := by
    intro s x h v hv
    exact h.metric.fast (B.block (neg_lt_zero.mpr h.time.1)) B.large hv
  reach := by
    intro a ha _
    obtain ⟨δ,hδ,hd⟩ := B.thick a _ ha ht.2.1
    exact ⟨δ/2,half_pos hδ,fun t hs _ hx s he =>
      hd t hs _ hx s _ (he.trans_lt (half_lt_self hδ)) (by simpa)⟩

end Geometry

end TruthMines.Results.VacuumPastContinuation
