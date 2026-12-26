module

public import TruthMines.Results.ErnstFiberRigidity.Rank

@[expose] public section

noncomputable section
open Filter Set Real
open scoped ContDiff Topology
open TruthMines.Results.SmoothExtremalKerrUniqueness
open TruthMines.Results.StationaryPrehorizonClosure

namespace TruthMines.Results.ErnstFiberRigidity

/-! # The ideal of vanishing spatial jets

Only coordinate spatial derivatives are taken. No regularity of the
underlying set, even as a topological manifold, is used.
-/

abbrev Scalar := Vec4 → ℝ

def Smooth (R : Set Vec4) (f : Scalar) : Prop :=
  ∀ p ∈ R, ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ f q

def Jets (R : Set Vec4) : ℕ → Scalar → Prop
  | 0, f => Smooth R f ∧ ∀ p ∈ R, f p = 0
  | n+1, f => (Smooth R f ∧ ∀ p ∈ R, f p = 0) ∧ ∀ i, Jets R n (part i f)

variable {R : Set Vec4} {f w : Scalar} {p : Vec4} {n : ℕ}

lemma part_smoothAt (h : ContDiffAt ℝ ∞ f p) (i : Jx) :
    ContDiffAt ℝ ∞ (part i f) p :=
  (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

lemma Smooth.lower (h : Smooth R f) (i : Jx) : Smooth R (part i f) :=
  fun p hp => (h p hp).mono fun _ hd => part_smoothAt hd i

lemma Smooth.eval (h : Smooth R f) (hp : p ∈ R) : ContDiffAt ℝ ∞ f p :=
  (h p hp).self_of_nhds

lemma Smooth.diff (h : Smooth R f) (hp : p ∈ R) : DifferentiableAt ℝ f p :=
  (h.eval hp).differentiableAt (by simp)

lemma Smooth.mul (h : Smooth R f) (h' : Smooth R w) : Smooth R (fun p => f p * w p) :=
  fun p hp => ((h p hp).and (h' p hp)).mono fun _ he => he.1.mul he.2

namespace Jets

lemma base (h : Jets R n f) : Smooth R f ∧ ∀ p ∈ R, f p = 0 := by
  cases n with
  | zero => exact h
  | succ => exact h.1

lemma sm (h : Jets R n f) : Smooth R f := h.base.1

lemma zero (h : Jets R n f) (hp : p ∈ R) : f p = 0 := h.base.2 p hp

lemma lower (h : Jets R (n+1) f) (j : Jx) : Jets R n (part j f) := h.2 j

lemma pred (h : Jets R (n+1) f) : Jets R n f := by
  induction n generalizing f with
  | zero => exact h.1
  | succ n ih => exact ⟨h.1, fun j => ih (h.lower j)⟩

lemma congr (h : Jets R n f) (he : ∀ p ∈ R, f =ᶠ[𝓝 p] w) : Jets R n w := by
  have hz : Smooth R w ∧ ∀ p ∈ R, w p = 0 := by
    refine ⟨fun p hp => ?_, fun p hp => (he p hp).self_of_nhds.symm.trans (h.zero hp)⟩
    filter_upwards [h.sm p hp, (he p hp).eventuallyEq_nhds] with q hq eq
    exact hq.congr_of_eventuallyEq eq.symm
  induction n generalizing f w with
  | zero => exact hz
  | succ n ih =>
    refine ⟨hz, fun j => ?_⟩
    have hd : ∀ p ∈ R, part j f =ᶠ[𝓝 p] part j w := fun p hp =>
      ((he p hp).eventuallyEq_nhds).mono fun _ hq => part_eq hq j
    apply ih (h.lower j) hd
    exact ⟨hz.1.lower j, fun p hp =>
      (hd p hp).self_of_nhds.symm.trans ((h.lower j).zero hp)⟩

lemma add (h : Jets R n f) (hw : Jets R n w) : Jets R n (fun p => f p + w p) := by
  induction n generalizing f w with
  | zero =>
    exact ⟨fun p hp => ((h.sm p hp).and (hw.sm p hp)).mono fun _ he => he.1.add he.2,
      fun p hp => by dsimp only; rw [h.zero hp, hw.zero hp, add_zero]⟩
  | succ n ih =>
    refine ⟨(ih h.pred hw.pred).base, fun j =>
      (ih (h.lower j) (hw.lower j)).congr ?_⟩
    intro p hp
    filter_upwards [h.sm p hp, hw.sm p hp] with q hq hq'
    exact (part_add (hq.differentiableAt (by simp)) (hq'.differentiableAt (by simp)) j).symm

lemma sub (h : Jets R n f) (hw : Jets R n w) : Jets R n (fun p => f p - w p) := by
  induction n generalizing f w with
  | zero =>
    exact ⟨fun p hp => ((h.sm p hp).and (hw.sm p hp)).mono fun _ he => he.1.sub he.2,
      fun p hp => by dsimp only; rw [h.zero hp, hw.zero hp, sub_zero]⟩
  | succ n ih =>
    refine ⟨(ih h.pred hw.pred).base, fun j =>
      (ih (h.lower j) (hw.lower j)).congr ?_⟩
    intro p hp
    filter_upwards [h.sm p hp, hw.sm p hp] with q hq hq'
    exact (part_sub (hq.differentiableAt (by simp)) (hq'.differentiableAt (by simp)) j).symm

lemma mul (hw : Jets R n w) (h : Smooth R f) : Jets R n (fun p => f p * w p) := by
  induction n generalizing f w with
  | zero =>
    exact ⟨h.mul hw.sm, fun p hp => by dsimp only; rw [hw.zero hp, mul_zero]⟩
  | succ n ih =>
    refine ⟨(ih hw.pred h).base, fun j => ?_⟩
    apply ((ih hw.pred (h.lower j)).add (ih (hw.lower j) h)).congr
    intro p hp
    filter_upwards [h p hp, hw.sm p hp] with q hq hq'
    exact (part_mul (hq.differentiableAt (by simp)) (hq'.differentiableAt (by simp)) j).symm

lemma action {L : Rows} (h : Jets R (n+1) f) (hl : ∀ i, Smooth R (L i)) :
    Jets R n (act L f) := by
  unfold act dot
  simp only [Fin.sum_univ_three]
  have hz := fun j => (h.lower j).mul (hl j)
  exact ((hz 0).add (hz 1)).add (hz 2)

end Jets

end TruthMines.Results.ErnstFiberRigidity
end
