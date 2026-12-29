module

public import TruthMines.Results.ErnstFiberRigidity.Bracket
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
open Filter Set Real
open scoped ContDiff Topology
open TruthMines.Results.SmoothExtremalKerrUniqueness
open TruthMines.Results.StationaryPrehorizonClosure

open TruthMines.Core.Analysis.VanishingOrder

namespace TruthMines.Results.ErnstFiberRigidity

/-! # Freezing the normal derivative

The coefficient of the normal derivative only needs to have zero
horizontal derivative on the residual set. It need not be constant
there. We obtain arbitrary order on a lift from the two first derivatives.
-/

variable {g : Sym2Field4} {U : Set Vec4} {p : Vec4} {ψ : Scalar} {t a : ℝ}
  {Z : Height}

lemma last_partial (h : Stationary g U) (hr : Regular g U p) (i : Jx) :
    part i (P g (gravity g p) 2) p = -c g p * part i (gravity g) p := by
  let k := gravity g p
  have he : P g (gravity g p) 2 =ᶠ[𝓝 p] fun q => (k - gravity g q) * c g q := by
    filter_upwards [h.regular_nhds hr] with q hq
    change Xd g 3 q + k * c g q = _
    rw [sub_mul, gravity_mul hq]
    ring
  have hg := (h.smoothGravity hr).differentiableAt (by simp)
  have hc : DifferentiableAt ℝ (c g) p := (h.smoothα hr.mem 3).differentiableAt (by simp)
  rw [part_eq he, part_mul (hg.const_sub k) hc, part_sub (differentiableAt_const k) hg]
  have hz : part i (fun _ => k) p = 0 := by simp [part,pderiv4]
  rw [hz, show k - gravity g p = 0 from sub_self _]
  ring

lemma last_row (h : Stationary g U) (hr : Regular g U p) (L : Rows) :
    act L (P g (gravity g p) 2) p = -c g p * act L (gravity g) p := by
  unfold act dot
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only
  rw [last_partial h hr]
  ring

namespace Chart

variable (h : Chart g U ψ)
include h

lemma gravity_horizontal (hp : p ∈ residual (level g U ψ t a)) :
    horizontal g 0 (gravity g) p = 0 ∧ horizontal g 1 (gravity g) p = 0 := by
  have hr := h.reg hp.1
  have hs := h.system_zero_of_zero hr (h.state_zero hp)
  obtain ⟨hu,hv⟩ := h.conormal hp (h.vanishes_W hp 2)
  have hr' := h.system_re hr.mem (gravity g p) 2
  have hi := h.system_im hr.mem (gravity g p) 2
  rw [hs, map_zero, hv, sub_zero, last_row h.toStationary hr] at hr'
  rw [hs, map_zero, hu, zero_add, last_row h.toStationary hr] at hi
  have hn := neg_ne_zero.mpr hr.trans.ne'
  have he := (mul_eq_zero.mp hr'.symm).resolve_left hn
  have hh := (mul_eq_zero.mp hi.symm).resolve_left hn
  obtain ⟨ha,hb⟩ := act_pair g p (gravity g)
  rw [ha] at he
  rw [hb] at hh
  have hy := (mul_eq_zero.mp hh).resolve_left hr.scale_pos.ne'
  rw [hy,mul_zero,add_zero] at he
  exact ⟨he,hy⟩

lemma gravity_flat (hp : p ∈ residual (level g U ψ t a))
    (hz : IsLift (A g 1) (A g 2) p Z) :
    Flat ((fun q => gravity g p - gravity g q) ∘ diskMap Z p) := by
  let S := level g U ψ t a
  let f := fun q => gravity g p - gravity g q
  have hr := h.regular_nhds (h.reg hp.1)
  have hf : SmoothGerm f p := hr.mono fun _ hq => contDiffAt_const.sub (h.smoothGravity hq)
  have hd (q) (hq : q ∈ residual S) (i : Jx) :
      horizontal g i f q = -horizontal g i (gravity g) q := by
    have hg := (h.smoothGravity (h.reg hq.1)).differentiableAt (by simp)
    have he (j) : part j f q = -part j (gravity g) q := by
      unfold f
      rw [part_sub (differentiableAt_const _) hg]
      simp [part, pderiv4]
    unfold horizontal
    rw [he, he]
    ring
  have hx (j) : SmoothGerm (horizontal g j f) p :=
    (hr.and hf).mono fun _ hh => horizontal_smooth h.toStationary hh.1 hh.2 j
  have hi := h.invariant hp
  intro n
  cases n with
  | zero =>
    apply order_zero
    rw [ContinuousAt, Function.comp_apply, disk_zero hz]
    exact hf.self_of_nhds.continuousAt.tendsto.comp (disk_limit hz)
  | succ n =>
    apply lift_raise hz hf (sub_self _)
    · apply hi.flat hz _ n
      exact ⟨hx 0, Eventually.of_forall fun q hq => by
        rw [hd q hq, (h.gravity_horizontal hq).1, neg_zero]⟩
    · apply hi.flat hz _ n
      exact ⟨hx 1, Eventually.of_forall fun q hq => by
        rw [hd q hq, (h.gravity_horizontal hq).2, neg_zero]⟩

theorem frozen_flat (hp : p ∈ residual (level g U ψ t a))
    (hz : IsLift (A g 1) (A g 2) p Z) : Flat (slice (onDisk g Z).u (gravity g p,p)) := by
  have hr := h.reg hp.1
  have hi := h.invariant hp
  apply flat_state
  · exact hi.flat hz (h.vanishes_X hp)
  · intro i n
    let f := fun q => P g (gravity g q) i q
    have hf : Vanishes (level g U ψ t a) p f := by
      refine ⟨?_, Eventually.of_forall fun q hq =>
        ((pack_zero_iff _ _ _).mp (h.state_zero hq)).2.1 i⟩
      filter_upwards [h.regular_nhds hr] with q hq
      exact (h.smoothPart hq.mem i.succ 0).add
        ((h.smoothGravity hq).mul (h.smoothα hq.mem i.succ))
    have ha : ContinuousAt (α g i.succ ∘ diskMap Z p) 0 := by
      rw [ContinuousAt, Function.comp_apply, disk_zero hz]
      exact (h.smoothα hr.mem i.succ).continuousAt.tendsto.comp (disk_limit hz)
    refine ((hi.flat hz hf n).add (order_mul_continuous_right (h.gravity_flat hp hz n) ha)).congr' ?_ Filter.EventuallyEq.rfl
    filter_upwards with w
    simp only [Function.comp_apply, f, P]
    ring
  · exact fun i => hi.flat hz (h.vanishes_W hp i)

end Chart

end TruthMines.Results.ErnstFiberRigidity
end
