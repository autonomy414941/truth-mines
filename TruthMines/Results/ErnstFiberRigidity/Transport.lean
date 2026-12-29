module

public import TruthMines.Results.ErnstFiberRigidity.Jets
import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section
open Filter Set Real
open scoped ContDiff Topology
open TruthMines.Results.SmoothExtremalKerrUniqueness
open TruthMines.Results.StationaryPrehorizonClosure

namespace TruthMines.Results.ErnstFiberRigidity

/-! # Vanishing of higher jets at a noncharacteristic conormal

The rank condition for the vanishing ideal is used again after
differentiating. The constants in the resulting linear equations
need not have any uniform lower bound along the set.
-/

variable {S R : Set Vec4} {t : ℝ} {v f w : Scalar} {L M : Rows} {n : ℕ}

def realRow (L M : Rows) (f w : Scalar) : Scalar :=
  fun p => act L f p - act M w p

def imagRow (L M : Rows) (f w : Scalar) : Scalar :=
  fun p => act L w p + act M f p

/-- A relatively open piece on which one element of the ideal has
noncharacteristic spatial conormal. -/
structure Transverse (R S : Set Vec4) (t : ℝ) (L M : Rows) (v : Scalar) : Prop where
  slice : ∀ p ∈ S, p 0 = t
  sub : R ⊆ residual S
  near : ∀ p ∈ R, ∀ᶠ q in 𝓝 p, q ∈ residual S → q ∈ R
  van : ∀ p ∈ R, Vanishes S p v
  pos : ∀ p ∈ R, act L v p ^ 2 + act M v p ^ 2 ≠ 0
  left : ∀ i, Smooth R (L i)
  right : ∀ i, Smooth R (M i)

lemma commuted {p : Vec4} (hf : ContDiffAt ℝ ∞ f p)
    (hl : ∀ i, ContDiffAt ℝ ∞ (L i) p) (j : Jx) :
    part j (act L f) p =
      act (fun i => part j (L i)) f p + act L (part j f) p := by
  have he (i : Jx) : part j (part i f) p = part i (part j f) p :=
    TruthMines.DegenerateErgoregionKillingExtension.pderiv4_comm j.succ i.succ
      (hf.of_le (by simp))
  unfold act
  rw [part_dot (fun i => (hl i).differentiableAt (by simp))
    (fun i => (part_smoothAt hf i).differentiableAt (by simp))]
  unfold dot
  simp_rw [he]
  rfl

lemma act_diff {p : Vec4} (hf : ContDiffAt ℝ ∞ f p)
    (hl : ∀ i, ContDiffAt ℝ ∞ (L i) p) :
    DifferentiableAt ℝ (act L f) p :=
  dot_diff (fun i => (hl i).differentiableAt (by simp))
    (fun i => (part_smoothAt hf i).differentiableAt (by simp))

lemma row_near {p : Vec4} (hl : ∀ i, Smooth R (L i)) (hp : p ∈ R) :
    ∀ᶠ q in 𝓝 p, ∀ i, ContDiffAt ℝ ∞ (L i) q :=
  eventually_all.mpr (fun i => hl i p hp)

lemma real_commute (hl : ∀ i, Smooth R (L i)) (hm : ∀ i, Smooth R (M i))
    (hf : Jets R (n+1) f) (hw : Jets R (n+1) w)
    (he : Jets R (n+1) (realRow L M f w)) (j : Jx) :
    Jets R n (realRow L M (part j f) (part j w)) := by
  apply ((he.lower j).sub ((hf.action (fun i => (hl i).lower j)).sub
    (hw.action (fun i => (hm i).lower j)))).congr
  intro p hp
  filter_upwards [row_near hl hp, row_near hm hp, hf.sm p hp, hw.sm p hp]
    with q hq hq' h₁ h₂
  unfold realRow
  rw [part_sub (act_diff h₁ hq) (act_diff h₂ hq'),
    commuted h₁ hq, commuted h₂ hq']
  ring

lemma imag_commute (hl : ∀ i, Smooth R (L i)) (hm : ∀ i, Smooth R (M i))
    (hf : Jets R (n+1) f) (hw : Jets R (n+1) w)
    (he : Jets R (n+1) (imagRow L M f w)) (j : Jx) :
    Jets R n (imagRow L M (part j f) (part j w)) := by
  apply ((he.lower j).sub ((hw.action (fun i => (hl i).lower j)).add
    (hf.action (fun i => (hm i).lower j)))).congr
  intro p hp
  filter_upwards [row_near hl hp, row_near hm hp, hf.sm p hp, hw.sm p hp]
    with q hq hq' h₁ h₂
  unfold imagRow
  rw [part_add (act_diff h₂ hq) (act_diff h₁ hq'),
    commuted h₂ hq, commuted h₁ hq']
  ring

namespace Transverse

variable (h : Transverse R S t L M v)
include h

lemma germ {p : Vec4} (hp : p ∈ R) (hf : Jets R n f) : Vanishes S p f :=
  ⟨hf.sm p hp, (h.near p hp).mono fun _ hq e => hf.zero (hq e)⟩

lemma force {p : Vec4} (hp : p ∈ R) (hf : Jets R 0 f) (hw : Jets R 0 w)
    (he : realRow L M f w p = 0) (hi : imagRow L M f w p = 0) (j : Jx) :
    part j f p = 0 ∧ part j w p = 0 := by
  have cf := residual_cross h.slice (h.sub hp) (h.van p hp) (h.germ hp hf)
  have cw := residual_cross h.slice (h.sub hp) (h.van p hp) (h.germ hp hw)
  unfold realRow at he
  unfold imagRow at hi
  have h₁ : act L v p * part j f p - act M v p * part j w p = 0 := by
    rw [cf L j, cw M j, ← mul_sub, he, mul_zero]
  have h₂ : act L v p * part j w p + act M v p * part j f p = 0 := by
    rw [cw L j, cf M j, ← mul_add, hi, mul_zero]
  constructor
  · apply (mul_eq_zero.mp (show (act L v p ^ 2 + act M v p ^ 2) * part j f p = 0 by
      linear_combination act L v p * h₁ + act M v p * h₂)).resolve_left (h.pos p hp)
  · apply (mul_eq_zero.mp (show (act L v p ^ 2 + act M v p ^ 2) * part j w p = 0 by
      linear_combination act L v p * h₂ - act M v p * h₁)).resolve_left (h.pos p hp)

lemma raise (hf : Jets R n f) (hw : Jets R n w)
    (he : Jets R n (realRow L M f w)) (hi : Jets R n (imagRow L M f w)) :
    Jets R (n+1) f ∧ Jets R (n+1) w := by
  induction n generalizing f w with
  | zero =>
    have hh := fun p hp => h.force (p := p) hp hf hw (he.zero hp) (hi.zero hp)
    exact ⟨⟨hf.base, fun j => ⟨hf.sm.lower j, fun p hp => (hh p hp j).1⟩⟩,
      ⟨hw.base, fun j => ⟨hw.sm.lower j, fun p hp => (hh p hp j).2⟩⟩⟩
  | succ n ih =>
    have hh := fun j => ih (hf.lower j) (hw.lower j)
      (real_commute h.left h.right hf hw he j) (imag_commute h.left h.right hf hw hi j)
    exact ⟨⟨hf.base, fun j => (hh j).1⟩, ⟨hw.base, fun j => (hh j).2⟩⟩

end Transverse

end TruthMines.Results.ErnstFiberRigidity
end
