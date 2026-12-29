module

public import TruthMines.Results.NullFaceAttachment.PulseChart
public import TruthMines.Results.NullFaceAttachment.LightCone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Uniform cone estimates through the concentration point -/

@[expose] public noncomputable section

open Set Metric Filter MeasureTheory Function
open scoped ContDiff Topology
open TruthMines.Results.WeakNullPatchEnergy

namespace TruthMines.Results.NullFaceAttachment

namespace Pulse

open Concentration
attribute [local instance] Chart.formSpace Chart.formGroup

open Optical

variable {y : Event}

lemma cap_mem (hy : y ∈ ball 0 1) : cap (axes.symm y) ∈ capped := by
  let p := axes.symm y
  have hj : ‖jac p‖ ≤ 1 := by
    have he : jac p = y := axes.apply_symm_apply _
    rw [he]
    exact (mem_ball_zero_iff.mp hy).le
  have hv := abs_le.mp ((v_le p).trans hj)
  exact ⟨⟨le_min hv.1 (by norm_num),min_le_right _ _⟩,
    disc_iff.mpr ((x_le p).trans hj),seg_iff.mpr ((u_le p).trans hj)⟩

lemma same (hy : y ∈ ball 0 1) : ∃ p ∈ slab, ∀ Z,
    M y Z Z = -Z.1^2 + Z.2.2^2 + pulse.γ p Z.2.1 Z.2.1 := by
  let p := cap (axes.symm y)
  have hp : p ∈ capped := cap_mem hy
  have ht : ∃ q ∈ slab, w p = w q := by
    rcases hp.1.2.eq_or_lt with h|h
    · refine ⟨(-1,0,0),?_,?_⟩
      · rw [slab_side]
        constructor
        · simp
        norm_num
      simp [Concentration.w,h]
    exact ⟨p,⟨⟨hp.1.1,h⟩,hp.2⟩,rfl⟩
  obtain ⟨q,hq,he⟩ := ht
  refine ⟨q,hq,fun Z => ?_⟩
  change target (chart p) Z Z = _
  rw [target_eq,on_image,gamma_eq]
  simp only [B,he]
  ring

lemma control : Target M 10 := by
  refine ⟨?_,fun _ => target_symm _,?_,?_⟩
  · have h : Continuous (fun y => axes (cap (axes.symm y))) :=
      axes.continuous.comp (((continuous_fst.min continuous_const).prodMk
        continuous_snd).comp axes.symm.continuous)
    exact target_cont.comp h.continuousOn fun _ hy => mem_image_of_mem chart (cap_mem hy)
  · intro y hy Z
    obtain ⟨p,hp,hm⟩ := same hy
    rw [hm]
    have h₁ := Atlas.prod_square Z
    have h₂ := Atlas.prod_square Z.2
    simp only [Real.norm_eq_abs,sq_abs] at h₁ h₂
    linarith only [h₁,h₂,gamma_minor hp Z.2.1,sq_nonneg ‖Z.2.1‖,
      sq_nonneg Z.1,sq_nonneg Z.2.2]
  intro y hy Z
  obtain ⟨p,hp,hm⟩ := same hy
  rw [hm]
  have hx := pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le Z.2) 2
  have hu := pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le Z.2) 2
  rw [Real.norm_eq_abs,sq_abs] at hu
  linarith only [hx,hu,(le_abs_self _).trans (gamma_major hp Z.2.1 Z.2.1),
    sq_nonneg ‖Z.2‖,sq_nonneg Z.1]

end Pulse

end TruthMines.Results.NullFaceAttachment
