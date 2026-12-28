module

public import TruthMines.Results.NullFaceAttachment.PulseChart
public import TruthMines.Results.NullFaceAttachment.Weak
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Integrable first derivatives and exclusion of every weakly square-integrable crossing -/

@[expose] public noncomputable section

open Set Metric Filter MeasureTheory Function
open scoped ContDiff Topology
open TruthMines.Results.WeakNullPatchEnergy

namespace TruthMines.Results.NullFaceAttachment

namespace Pulse

open Concentration
attribute [local instance] Chart.formSpace Chart.formGroup

/-- Although only existence of a finite first-power representation was
needed in the patch theorem, that representation necessarily agrees
with the continuous crossing metric on the open original side. -/
lemma first : IntegrableOn (fun y => ‖fderiv ℝ M y‖) Y.target := by
  obtain ⟨hY,_,m,_,_,hm,hi⟩ := first_power
  have he : EqOn M m Y.target := by
    intro y hy
    rw [orig hy]
    obtain ⟨p,hp,rfl⟩ := image hy
    apply ContinuousLinearMap.ext
    intro X
    apply ContinuousLinearMap.ext
    intro Z
    obtain ⟨V,rfl⟩ := hY.surjective hp X
    obtain ⟨W,rfl⟩ := hY.surjective hp Z
    exact (target_iso p V W).symm.trans (hm.pull hp V W)
  simp only [pow_one] at hi
  apply (hi.mono_set (show Y.target ⊆ chart '' slab from fun _ hy => image hy)).congr_fun
    _ Y.open_target.measurableSet
  intro y hy
  have h : M =ᶠ[𝓝 y] m := (Y.open_target.eventually_mem hy).mono (fun _ hv => he hv)
  exact congrArg (fun L : Event →L[ℝ] Chart.Form => ‖L‖) (h.fderiv_eq (𝕜 := ℝ)).symm

lemma obstruction (Z : Chart) (m : Event → Chart.Form) (D : ℝ) (hD : 1 ≤ D)
    (ht : Target m D) (h : Overlap pulse Z m) : ¬ weakNear m := by
  intro hw
  exact infinite_patch ((patch_energy hD ht h Concentration.admissible).2
    (hw.one_sided h.metric))

end Pulse

end TruthMines.Results.NullFaceAttachment
