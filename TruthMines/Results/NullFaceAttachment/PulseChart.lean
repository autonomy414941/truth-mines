module

public import TruthMines.Results.NullFaceAttachment.Analytic
public import TruthMines.Results.WeakNullPatchEnergy.ContinuousPulse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # A continuous crossing for the concentrating example -/

@[expose] public noncomputable section

open Set Metric Filter MeasureTheory Function
open scoped ContDiff Topology
open TruthMines.Results.WeakNullPatchEnergy

namespace TruthMines.Results.NullFaceAttachment

namespace Pulse

open Concentration
attribute [local instance] Chart.formSpace Chart.formGroup

def Y : Chart :=
  ((chart.restrOpen interiorBox interior_open).symm.restrOpen (ball 0 1) isOpen_ball).symm

lemma src {p : Event} : p ∈ Y.source ↔ p ∈ interiorBox ∧ axes p ∈ ball 0 1 := by
  change ((p ∈ (univ : Set Event) ∧ p ∈ interiorBox) ∧ axes p ∈ ball 0 1) ↔ _
  simp

lemma dest {y : Event} : y ∈ Y.target ↔ axes.symm y ∈ interiorBox ∧ y ∈ ball 0 1 := by
  change ((y ∈ (univ : Set Event) ∧ axes.symm y ∈ interiorBox) ∧ y ∈ ball 0 1) ↔ _
  simp

def cap (p : Event) : Event := (min p.1 0,p.2)

def M (y : Event) : Chart.Form := target (chart (cap (axes.symm y)))

lemma image {y : Event} (hy : y ∈ Y.target) : y ∈ chart '' slab :=
  ⟨axes.symm y,Longitudinal.interior_slab (dest.mp hy).1,axes.apply_symm_apply _⟩

lemma orig {y : Event} (hy : y ∈ Y.target) : M y = target y := by
  have he : cap (axes.symm y) = axes.symm y := by
    unfold cap
    rw [min_eq_left (dest.mp hy).1.2.1.le]
  rw [M,he]
  exact congrArg target (axes.apply_symm_apply _)

lemma attached : Overlap pulse Y M := by
  refine ⟨fun _ hp => (src.mp hp).1,fun _ hy => (dest.mp hy).2,?_,
    fun _ _ => axes.contDiff.contDiffAt,fun _ _ => axes.symm.contDiff.contDiffAt,?_,?_,?_⟩
  · intro p hp y hy h
    have he : axes p = y := by
      apply tendsto_nhds_unique_of_frequently_eq
        (f := fun z : Event × Event => axes z.1) (g := Prod.snd)
        ((axes.continuous.comp continuous_fst).tendsto (p,y)) (continuous_snd.tendsto (p,y))
      exact (mem_closure_iff_frequently.mp h).mono fun _ hz => hz.2
    exact ⟨src.mpr ⟨hp,he.symm ▸ hy⟩,he⟩
  · intro y hy
    obtain ⟨p,hp,rfl⟩ := image hy
    apply (target_smooth hp).congr_of_eventuallyEq
    exact (Y.open_target.eventually_mem hy).mono fun _ h => orig h
  · intro p hp X Z
    rw [orig (Y.map_source hp)]
    exact target_iso p X Z
  constructor
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds
      (show (-1:ℝ) < 0 by norm_num)),eventually_mem_nhdsWithin] with t ht ht'
    have ht₁ : -1 < t := ht
    have ht₂ : t < 0 := ht'
    apply dest.mpr
    constructor
    · change ((t-0)/2,(0:Plane),(t+0)/2) ∈ interiorBox
      simp only [interiorBox,mem_ofPred_eq,norm_zero,abs_lt]
      constructor
      · linarith
      exact ⟨by linarith,zero_lt_one,by linarith,by linarith⟩
    rw [mem_ball_zero_iff,axis_norm,abs_lt]
    exact ⟨ht₁,ht₂.trans zero_lt_one⟩
  · have hh : Continuous (fun t => axes.symm (axis t)) :=
      axes.symm.continuous.comp (continuous_id.prodMk continuous_const)
    have hz : axes.symm (axis 0) = 0 := axes.symm.map_zero
    exact hz ▸ (hh.tendsto 0).mono_left nhdsWithin_le_nhds

end Pulse

end TruthMines.Results.NullFaceAttachment
