module

public import TruthMines.Results.ErnstFiberRigidity.Characteristic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section
open Filter Set Real
open scoped ContDiff Topology
open TruthMines.Results.SmoothExtremalKerrUniqueness
open TruthMines.Results.StationaryPrehorizonClosure

namespace TruthMines.Results.ErnstFiberRigidity

/-! # The bracket and the transverse twist at characteristic points -/

variable {g : Sym2Field4} {U : Set Vec4} {p : Vec4} {ψ f : Scalar} {t a : ℝ}

lemma horizontal_part (h : Stationary g U) (hr : Regular g U p)
    (hf : ContDiffAt ℝ ∞ f p) (i j : Jx) :
    part j (horizontal g i f) p =
      part j (part i f) p + (part j (A g i.succ) p * part 2 f p +
        A g i.succ p * part j (part 2 f) p) := by
  have ha := (h.smoothA hr i.succ).differentiableAt (by simp)
  have hd := fun j => (part_smoothAt hf j).differentiableAt (by simp)
  unfold horizontal
  rw [part_add (hd i) (ha.fun_mul (hd 2)), part_mul ha (hd 2)]

lemma bracket_formula (h : Stationary g U) (hr : Regular g U p)
    (hf : ContDiffAt ℝ ∞ f p) :
    horizontal g 0 (horizontal g 1 f) p - horizontal g 1 (horizontal g 0 f) p =
      curvature g p * part 2 f p := by
  have he (i j : Jx) : part i (part j f) p = part j (part i f) p :=
    TruthMines.DegenerateErgoregionKillingExtension.pderiv4_comm i.succ j.succ (hf.of_le (by simp))
  change part 0 (horizontal g 1 f) p + A g 1 p * part 2 (horizontal g 1 f) p -
    (part 1 (horizontal g 0 f) p + A g 2 p * part 2 (horizontal g 0 f) p) = _
  simp_rw [horizontal_part h hr hf]
  rw [he 2 0, he 2 1, he 1 0]
  simp only [show (0:Jx).succ = (1:Ix) from rfl, show (1:Jx).succ = (2:Ix) from rfl]
  unfold curvature
  ring

namespace Chart

variable (h : Chart g U ψ)
include h

lemma vanishes_X (hp : p ∈ residual (level g U ψ t a)) :
    Vanishes (level g U ψ t a) p (X g) :=
  ⟨(h.regular_nhds (h.reg hp.1)).mono fun _ hq => h.smoothα hq.mem 0,
    Eventually.of_forall fun _ hq => hq.1.2.2.2.1⟩

lemma bracket_twist (hp : p ∈ residual (level g U ψ t a)) :
    curvature g p * W g 2 p = 0 := by
  have hr := h.reg hp.1
  have hf : Vanishes (level g U ψ t a) p (centered ψ a) :=
    ⟨(h.regular_nhds hr).mono fun _ hq => h.center_smooth hq.mem a,
      Eventually.of_forall fun _ hq => sub_eq_zero.mpr hq.1.2.2.2.2.1⟩
  have hi := h.invariant hp
  have he := bracket_formula h.toStationary hr hf.sm.self_of_nhds
  rw [hi.zero _ (hi.dx _ (hi.dy _ hf)), hi.zero _ (hi.dy _ (hi.dx _ hf)), sub_zero,
    h.deriv hr.mem] at he
  exact he.symm

theorem state_zero (hp : p ∈ residual (level g U ψ t a)) :
    state g (gravity g p) p = 0 := by
  have hr := h.reg hp.1
  have hx : X g p = 0 := hp.1.2.2.2.1
  have hu : u g 1 p = 0 ∧ u g 2 p = 0 := h.characteristic hp (h.vanishes_X hp)
  apply h.zero_on_null hr hx hu.1 hu.2
  rcases mul_eq_zero.mp (h.bracket_twist hp) with he | he
  · exact he
  rw [h.curvature_eq hr, h.twistScreen_eq hr]
  simp [he,hx,hu.1,hu.2]

lemma vanishes_W (hp : p ∈ residual (level g U ψ t a)) (i : Jx) :
    Vanishes (level g U ψ t a) p (W g i) :=
  ⟨(h.regular_nhds (h.reg hp.1)).mono fun _ hq => h.smoothW hq.mem i,
    Eventually.of_forall fun _ hq => ((pack_zero_iff _ _ _).mp (h.state_zero hq)).2.2 i⟩

end Chart

end TruthMines.Results.ErnstFiberRigidity
end
