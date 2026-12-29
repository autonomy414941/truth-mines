module
public import TruthMines.Results.MyersPerryRigidity.RadialZone
public import TruthMines.Results.MyersPerryRigidity.UniformFlow
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Extend a uniform local flow on compact initial data by time translation.
The second component may contain velocity or transported data. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFive
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity


open Matrix
open TruthMines.Core.Geometry.Lorentzian
open Filter Topology
open Multiplier
open Optics
open Radial
namespace Flow

variable {Y : Type}

def shiftPhase (s : ℝ) (p : Vec5 × Y) := (translate s p.1,p.2)
def resetPhase (p : Vec5 × Y) := (zeroTime p.1,p.2)

theorem phase_add (s t : ℝ) (p : Vec5 × Y) :
    shiftPhase s (shiftPhase t p) = shiftPhase (s+t) p := by
  simp only [shiftPhase,tr_add]

theorem reset_shift (s : ℝ) (p : Vec5 × Y) :
    resetPhase (shiftPhase s p) = resetPhase p := by
  simp only [shiftPhase,resetPhase,zero_tr]

variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem smooth_reset : ContDiff ℝ ∞ (resetPhase (Y := Y)) :=
  (smooth_zero.comp contDiff_fst).prodMk contDiff_snd

theorem shift_rate {f : ℝ → Vec5 × Y} {v : Vec5 × Y} {t : ℝ}
    (h : HasDerivAt f v t) (s : ℝ) :
    HasDerivAt (fun t => shiftPhase s (f t)) v t := by
  have he : (fun t => shiftPhase s (f t)) = fun t => f t + (s • basisVec5 0,0) := by
    ext t <;> simp [shiftPhase,translate]
  rw [he]
  exact h.add_const _

variable {V : Vec5 × Y → Vec5 × Y} {U W K : Set (Vec5 × Y)} {a : ℝ}

structure Invariant (V : Vec5 × Y → Vec5 × Y) (U : Set (Vec5 × Y))
    : Prop extends System V U where
  maps : ∀ s, MapsTo (shiftPhase s) U U
  at_shift : ∀ p ∈ U, ∀ s, V (shiftPhase s p) = V p

structure Local (V : Vec5 × Y → Vec5 × Y) (U W : Set (Vec5 × Y)) (a : ℝ) where
  flow : ℝ → Vec5 × Y → Vec5 × Y
  smooth : ContDiffOn ℝ ∞ (fun q : ℝ × Vec5 × Y => flow q.1 q.2) (Ioo (-a) a ×ˢ W)
  initial : ∀ x ∈ W, flow 0 x = x
  ode : ∀ x ∈ W, solution V U (fun t => flow t x) (Ioo (-a) a)
  equivariant : ∀ s t x, flow t (shiftPhase s x) = shiftPhase s (flow t x)

theorem Invariant.near [CompleteSpace Y] (h : Invariant V U) (hk : IsCompact K) (hi : K ⊆ U) :
    ∃ (a : ℝ) (W : Set (Vec5 × Y)), 0 < a ∧ IsOpen W ∧ K ⊆ W ∧
      Nonempty (Local V U (resetPhase ⁻¹' W) a) := by
  obtain ⟨a,W,ha,ho,hw,hd⟩ := h.uniform hk hi
  let F := fun t (p : Vec5 × Y) => shiftPhase (p.1 0) (run V U t (resetPhase p))
  have h₀ : (0:ℝ) ∈ Ioo (-a) a := ⟨neg_lt_zero.mpr ha,ha⟩
  have h₁ : ContDiffOn ℝ ∞ (fun z : ℝ × Vec5 × Y => run V U z.1 z.2)
      (Ioo (-a) a ×ˢ W) := fun _ hx => (hd hx).2.2.2.2.contDiffWithinAt
  refine ⟨a,W,ha,ho,hw,⟨F,?_,?_,?_,?_⟩⟩
  · have hs : ContDiffOn ℝ ∞ (fun z : ℝ × Vec5 × Y => run V U z.1 (resetPhase z.2))
        (Ioo (-a) a ×ˢ (resetPhase ⁻¹' W)) :=
      h₁.comp (contDiff_fst.prodMk (smooth_reset.comp contDiff_snd)).contDiffOn
        (fun _ hx => ⟨hx.1,hx.2⟩)
    have hc : ContDiff ℝ ∞ (fun z : ℝ × Vec5 × Y => z.2.1 0) :=
      (proj5CLM 0).contDiff.comp contDiff_snd.fst
    exact (hs.fst.add (hc.contDiffOn.smul contDiffOn_const)).prodMk hs.snd
  · intro p hp
    have he := (hd (show (0,resetPhase p) ∈ Ioo (-a) a ×ˢ W from ⟨h₀,hp⟩)).2.1
    unfold F
    rw [he]
    simp only [shiftPhase,resetPhase,undo]
  · intro p hp t ht
    have he := hd (show (t,resetPhase p) ∈ Ioo (-a) a ×ˢ W from ⟨ht,hp⟩)
    have hm := he.2.2.1
    refine ⟨?_,h.maps _ hm⟩
    unfold F
    rw [h.at_shift _ hm]
    exact shift_rate he.2.2.2.1 _
  · intro s t p
    unfold F
    rw [reset_shift,phase_add]
    simp [shiftPhase,tr_time,add_comm]

end Flow

end TruthMines.Results.MyersPerryRigidity
