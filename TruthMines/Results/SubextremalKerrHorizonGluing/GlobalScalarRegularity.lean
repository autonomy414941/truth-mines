module

public import TruthMines.Results.SubextremalKerrHorizonGluing.DiskPasting

/-!
# Finite classical regularity of intrinsic sphere scalar evaluation

Every point of a stereographic plane is either in the regular
radius-two disk or maps into that disk under the opposite chart.
The genuine transition identity extends local Sobolev evaluation
regularity to the entire regular coordinate plane.
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Disk

open Superposition TruthMines.BlackHoleUniqueness

theorem eval_globally_regular {k s : ℕ} (hs : k+2≤s) (u : SphereH s) (c : Bool) :
    ContDiff ℝ (k : WithTop ℕ∞) (fun p=>eval (by omega) c p u) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  by_cases hp : normSq2 p<4
  · simpa only [eval_apply] using
      (contDiffOn_evalChartH_stereoDisk2_four hs u c).contDiffAt ((Disk.isOpen 4).mem_nhds hp)
  · have hp' : 0<normSq2 p := by linarith
    have hq : normSq2 (stereoTransition2 p)<4 := by
      rw [normSq2_stereoTransition2 hp'.ne',div_lt_iff₀ hp']
      linarith
    have hn : {q : Pt2|normSq2 q≠0}∈𝓝 p :=
      (isOpen_ne_fun Disk.norm_smooth.continuous continuous_const).mem_nhds hp'.ne'
    have ht : ContDiffAt ℝ (k:WithTop ℕ∞) stereoTransition2 p :=
      ((contDiffOn_stereoTransition2 (s:={q | normSq2 q≠0}) (fun _ h=>h)).of_le (by simp [smoothOrder])).contDiffAt hn
    have hf := (contDiffOn_evalChartH_stereoDisk2_four hs u (!c)).contDiffAt ((Disk.isOpen 4).mem_nhds hq)
    have he : (fun q=>eval (by omega) c q u)=ᶠ[𝓝 p]
        fun q=>evalChartH s (by omega) u (!c) (stereoTransition2 q) := by
      filter_upwards [hn] with q h
      rw [← Superposition.eval_apply (by omega : 2≤s) (!c) (stereoTransition2 q) u]
      exact (Disk.eval_switch (by omega : 2≤s) c u h).symm
    exact (hf.comp p ht).congr_of_eventuallyEq he

end TruthMines.SubextremalKerrHorizonGluing.Disk
