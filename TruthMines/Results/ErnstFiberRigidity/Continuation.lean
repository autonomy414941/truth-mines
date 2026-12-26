module

public import TruthMines.Results.ErnstFiberRigidity.FlatCenter
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section
open Filter Set Real
open scoped ContDiff Topology
open TruthMines.Results.SmoothExtremalKerrUniqueness
open TruthMines.Results.StationaryPrehorizonClosure

namespace TruthMines.Results.ErnstFiberRigidity

/-! # Prehorizons from one infinitely flat center -/

open HorizontalDisk

variable {D : Disk} {x : Base} {K : ℝ}

lemma Flat.center {E : Type} [NormedAddCommGroup E] {F : Plane → E}
    (h : Flat F) : F 0 = 0 := by
  obtain ⟨C,_,hs⟩ := h 1
  simpa using hs.self_of_nhds

lemma controls_exist (h : D.Smooth)
    (ht : ∀ᶠ y in 𝓝 (x,(0:Plane)), D.Tests K y) :
    ∃ T C B : ℝ, (D.cylinder x).Controls rot (2*π) T C B := by
  obtain ⟨M, hm, δ, hδ, hh⟩ := h.uniform_good ht
  let C := Disk.budget K M
  let B := 2 * (C + 1)
  obtain ⟨T,hT,hB,hR⟩ := Disk.terminal hδ B
  have hC := (Disk.budget_ge hm.le K).1
  have hf := hh.self_of_nhds
  have hs {t : ℝ} (ht : t ≤ T) : exp t ≤ δ := (exp_le_exp.mpr ht).trans hT
  refine ⟨T,C,B,?_,?_,?_,(by norm_num : (0:ℝ) ≤ 2).trans hC,le_rfl,hB,hR⟩
  · intro t ht θ hθ
    have hg := hf (exp t) ⟨(exp_pos _).le, hs ht⟩ θ hθ
    exact ⟨hg.lower, hg.upper.trans hC⟩
  · intro t ht θ hθ
    exact h.drift hm (fun s hy => hf s ⟨hy.1, hy.2.trans (hs ht)⟩ θ hθ)
  · intro t ht θ hθ
    exact h.residual hm (hf (exp t) ⟨(exp_pos _).le, hs ht⟩ θ hθ)

lemma flat_smooth_germ (h : D.Smooth) (hu : Flat (slice D.u x))
    (ht : ∀ᶠ y in 𝓝 (x,(0:Plane)), D.Tests K y) : D.Germ x := by
  have hz := flat_defect (Eventually.of_forall (Disk.smooth_iff.mp h)) ht hu
  obtain ⟨T,C,B,H⟩ := controls_exist h ht
  have hv : ‖D.inverse (x,0)‖ < exp T := by
    rw [Disk.inverse_zero, norm_zero]
    exact exp_pos _
  filter_upwards [near_slice (h.continuous_inverse.norm.continuousAt.eventually
    (gt_mem_nhds hv))] with v hs
  by_cases he : v = 0
  · subst v
    exact ⟨hu.center, hz.center⟩
  obtain ⟨θ,hθ,heq⟩ := h.polar_surj (y := (x,v)) he
  have hr : 0 < ‖D.inverse (x,v)‖ := norm_pos_iff.mpr fun hh => he (h.inverse_eq_zero hh)
  have hl := ((Real.log_lt_iff_lt_exp hr).mpr hs).le
  have hh : D.Zero (D.polar x (exp (Real.log ‖D.inverse (x,v)‖)) θ) :=
    circle_of_nonpos (h.regular x) H hl (fun _ hτ => flat_nonpos h hu hz H hτ hl) θ hθ
  rw [Real.exp_log hr] at hh
  exact heq ▸ hh

theorem flat_germ (hs : ∀ᶠ y in 𝓝 (x,(0:Plane)), D.SmoothAt y)
    (ht : ∀ᶠ y in 𝓝 (x,(0:Plane)), D.Tests K y) (hu : Flat (slice D.u x)) :
    D.Germ x := by
  obtain ⟨f,hf,hg,he⟩ := clip hs
  have hd : (D.extend f).Smooth := by
    apply Disk.smooth_iff.mpr
    intro y
    obtain ⟨hh,hz,hs',hd,hp⟩ := hg y
    exact ⟨hh.comp y hf.contDiffAt, hz.comp y hf.contDiffAt, hs'.comp y hf.contDiffAt,
      hd.comp y hf.contDiffAt, hp⟩
  have ht' : ∀ᶠ y in 𝓝 (x,(0:Plane)), (D.extend f).Tests K y :=
    (he.eventuallyEq_nhds.and ht).mono fun _ hh => (D.same hh.1 K).2.mpr hh.2
  have ha : slice D.u x =ᶠ[𝓝 0] slice (D.extend f).u x := by
    filter_upwards [near_slice he] with v hv
    exact congrArg D.u (Eq.symm hv)
  filter_upwards [near_slice he.eventuallyEq_nhds,
    flat_smooth_germ hd (fun n => (hu n).congr ha) ht'] with v hv hh
  exact (D.same hv K).1.mp hh

theorem prehorizon_of_flat {g : Sym2Field4} {U : Set Vec4} {p : Vec4}
    {k : ℝ} {Z : Height} (h : Stationary g U) (hr : Regular g U p)
    (hz : IsLift (A g 1) (A g 2) p Z) (hu : Flat (slice (onDisk g Z).u (k,p))) :
    PrehorizonAt g U p := by
  obtain ⟨K,_,ht⟩ := h.disk_tests hz hr k
  exact h.prehorizon_of_germ hr hz k (flat_germ (h.smooth_disks hz hr k) ht hu)

end TruthMines.Results.ErnstFiberRigidity
end
