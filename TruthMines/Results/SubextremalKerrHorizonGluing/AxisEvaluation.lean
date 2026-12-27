module

public import TruthMines.Results.SubextremalKerrHorizonGluing.SphereSubstitution
public import TruthMines.Results.SubextremalKerrHorizonGluing.DiskCalculus

/-!
# Separation by evaluation away from the axis
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Correction


open Superposition

set_option backward.isDefEq.respectTransparency false


variable {s : ℕ}

lemma disk_of_nonzero {p : Pt2} (hp : p ≠ 0) : 0 < normSq2 p := by
  by_contra! h
  apply hp
  unfold normSq2 at h
  apply Prod.ext
  · change p.1 = 0
    nlinarith [sq_nonneg p.2]
  · change p.2 = 0
    nlinarith [sq_nonneg p.1]

lemma eval_continuous (hs : 2 ≤ s) (b : Bool) (u : SphereH s) {p : Pt2} (hp : normSq2 p < 4) :
    ContinuousAt (fun q => eval hs b q u) p := by
  simp only [eval_apply]
  exact ((contDiffOn_evalChartH_stereoDisk2_four (s := s) (k := 0) (by omega)
    u b).contDiffAt ((Disk.isOpen 4).mem_nhds hp)).continuousAt

lemma off_axis {f g : Pt2 → ℝ}
    (h : ∀ p, 0 < normSq2 p → normSq2 p < 4 → f p = g p) {p : Pt2} (hp : normSq2 p < 4)
    (hf : ContinuousAt f p) (hg : ContinuousAt g p) : f p = g p := by
  by_cases h₀ : p = 0
  · subst p
    apply tendsto_nhds_unique_of_eventuallyEq (hf.continuousWithinAt (s := {0}ᶜ))
      (hg.continuousWithinAt (s := {0}ᶜ))
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      ((Disk.isOpen 4).mem_nhds hp)] with q hq hd
    exact h q (disk_of_nonzero hq) hd
  · exact h p (disk_of_nonzero h₀) hp

lemma eval_ext_off_axis (hs : 2 ≤ s) {u v : SphereH s}
    (h : ∀ b p, 0 < normSq2 p → normSq2 p < 4 → eval hs b p u = eval hs b p v) :
    u = v := by
  apply sub_eq_zero.mp
  refine eq_zero_of_evalChartH_eq_zero hs (fun b p hp => ?_)
  rw [← eval_apply,map_sub,sub_eq_zero]
  exact off_axis (h b) (by linarith) (eval_continuous hs b u (by linarith))
    (eval_continuous hs b v (by linarith))

end TruthMines.SubextremalKerrHorizonGluing.Correction
