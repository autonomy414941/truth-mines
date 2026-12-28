module

public import TruthMines.Results.VacuumPastContinuation.Delay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Topology.EMetricSpace.Paracompact

/-! # Selecting a continuous majorant by comparing two nearby times -/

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
namespace Geometry

abbrev early := Ioc (0 : ℝ) (1/4)
abbrev horizon := Ioc (0 : ℝ) 1

theorem early_tail : early ⊆ tail := Ioc_subset_Ioc le_rfl (by norm_num)
theorem early_horizon : early ⊆ horizon := Ioc_subset_Ioc le_rfl (by norm_num)

variable {f : ℝ → ℝ} (d : Delay f)

def Delay.band (s : horizon) := {z : ℝ | f s ≤ z ∧ (s.val ≤ 1/4 → z ≤ f (d.u s) + 2)}

theorem Delay.convex (s : horizon) : Convex ℝ (d.band s) := by
  by_cases h : s.val ≤ 1/4
  · simp only [Delay.band,h,true_implies]
    exact convex_Icc _ _
  simp only [Delay.band,h,false_implies,and_true]
  exact convex_Ici _

theorem Delay.local_choice (h : Rising f) (s : horizon) : ∃ C, ∀ᶠ y in 𝓝 s, C ∈ d.band y := by
  have hc : ContinuousAt (fun z : horizon => z.val) s := continuous_subtype_val.continuousAt
  by_cases h₁ : s.val ≤ 1/4
  · have h₂ : s.val < 1/2 := lt_of_le_of_lt h₁ (by norm_num)
    have ht : s.val ∈ tail := ⟨s.property.1,h₂.le⟩
    obtain ⟨r,hr,hr'⟩ := exists_between (d.forward s ht)
    have hu : ContinuousAt (fun y : horizon => d.u y) s :=
      (d.smooth _ ht).continuousAt.comp hc
    refine ⟨f r + 1,?_⟩
    filter_upwards [hc.eventually (gt_mem_nhds hr),hu.eventually (lt_mem_nhds hr'),
      hc.eventually (gt_mem_nhds h₂)] with y hy hr₁ hy'
    have hm : y.val ∈ tail := ⟨y.property.1,le_of_lt hy'⟩
    have he : r ∈ Icc y.val (d.u y) := ⟨le_of_lt hy,le_of_lt hr₁⟩
    refine ⟨d.control _ hm _ (left_mem_Icc.mpr (d.forward _ hm).le) _ he,fun _ => ?_⟩
    linarith [d.control _ hm _ he _ (right_mem_Icc.mpr he.2)]
  obtain ⟨C,hC⟩ := h.initial
  refine ⟨C,?_⟩
  filter_upwards [hc.eventually (lt_mem_nhds (lt_of_not_ge h₁))] with y hy
  exact ⟨hC _ ⟨le_of_lt hy,y.property.2⟩,fun h' => False.elim ((not_le.mpr hy) h')⟩

theorem Delay.select (h : Rising f) :
    ∃ A : ℝ → ℝ, ContinuousOn A horizon ∧ (∀ s ∈ horizon, f s ≤ A s) ∧
      ∀ s ∈ early, A s ≤ f (d.u s)+2 := by
  obtain ⟨g,hg⟩ := exists_continuous_forall_mem_convex_of_local_const d.convex (d.local_choice h)
  let A (s : ℝ) := if hs : s ∈ horizon then g ⟨s,hs⟩ else 0
  have he (s : ℝ) (hs : s ∈ horizon) : A s = g ⟨s,hs⟩ := dite_eq_left hs
  refine ⟨A,continuousOn_iff_continuous_domRestrict.mpr ?_,?_,?_⟩
  · exact g.continuous.congr (fun s => (he _ s.property).symm)
  · intro s hs
    rw [he s hs]
    exact (hg ⟨s,hs⟩).1
  intro s hs
  rw [he s (early_horizon hs)]
  exact (hg ⟨s,early_horizon hs⟩).2 hs.2

end Geometry

end TruthMines.Results.VacuumPastContinuation
