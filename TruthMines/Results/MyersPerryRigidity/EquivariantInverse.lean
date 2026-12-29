module
public import TruthMines.Results.MyersPerryRigidity.RadialLabels
public import TruthMines.Results.MyersPerryRigidity.SectionInverse
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Extend a local inverse near a compact section along the entire time axis. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFive
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity

open Matrix
open TruthMines.Core.Geometry.Lorentzian
open Filter Topology
open Multiplier Optics Radial
open Congruence
namespace Tube
variable {F : VecField5} {b : ℝ}

/-- An inverse for all times. Its domain contains the image of a uniform band. -/
structure Inverse (F : VecField5) (b : ℝ) where
  width : ℝ
  pos : 0 < width
  small : width ≤ b
  domain : Set Vec5
  inverse : VecField5
  isOpen : IsOpen domain
  smooth : ContDiffOn ℝ ∞ inverse domain
  inside : MapsTo F (zone 1 width) domain
  left : LeftInvOn inverse F (zone 1 width)
  right : RightInvOn inverse F domain

theorem inverse (hb : 0 < b) (hs : ContDiffOn ℝ ∞ F (zone 1 b))
    (he : EqOn F id horizon) (ht : ∀ y ∈ zone 1 b, ∀ t, F (translate t y) = translate t (F y))
    (hd : ∀ y ∈ horizon, (fderiv ℝ F y).IsInvertible) :
    Nonempty (Inverse F b) := by
  obtain ⟨V,H,ho,hv,hi,hl,ho',hs'⟩ := inverse_of_regular
    (Section.compact_level 1) (fun _ hx => center hb hx.2) (open_zone _ _) hs
    (fun _ hx => he hx.2) (fun _ hx => hd _ hx.2)
  let G := fun y : Vec5 => translate (y 0) (H (zeroTime y))
  let W := zeroTime ⁻¹' (F '' V)
  have hr : RightInvOn G F W := by
    intro y hy
    obtain ⟨z,hz,he'⟩ := (show zeroTime y ∈ F '' V from hy)
    rw [show G y = translate (y 0) (H (zeroTime y)) from rfl,← he',hl hz,ht _ (hi hz),
      he',undo]
  have hc : ContDiffOn ℝ ∞ G W :=
    (hs'.comp smooth_zero.contDiffOn (fun _ hy => hy)).add
      (((proj5CLM 0).contDiff.contDiffOn).smul contDiffOn_const)
  let J := fun y : Vec5 => translate (-(F y 0)) y
  have hj : ContinuousOn J (zone 1 b) :=
    continuousOn_id.add ((((proj5CLM 0).continuous.comp_continuousOn hs.continuousOn).neg).smul
      continuousOn_const)
  have hk : Section.level 1 ⊆ zone 1 b ∩ J ⁻¹' V := by
    intro y hy
    refine ⟨center hb hy.2,?_⟩
    change translate (-(F y 0)) y ∈ V
    simpa [he hy.2,hy.1,translate] using hv hy
  have hi' (t : ℝ) : MapsTo (translate t) (zone 1 b ∩ J ⁻¹' V) (zone 1 b ∩ J ⁻¹' V) := by
    intro y hy
    refine ⟨Sweep.translated hy.1 t,?_⟩
    change translate (-(F (translate t y) 0)) (translate t y) ∈ V
    rw [ht y hy.1,tr_time,tr_add,neg_add,add_assoc,neg_add_cancel,add_zero]
    exact hy.2
  obtain ⟨a,ha,hh⟩ := Radial.expand (hj.isOpen_inter_preimage (open_zone _ _) ho) hk hi'
  have hm (y : Vec5) (hy : y ∈ zone 1 (min a b)) : J y ∈ V :=
    (hh (Radial.sub (min_le_left _ _) hy)).2
  have hf (y : Vec5) (hy : y ∈ zone 1 (min a b)) : F (J y) = zeroTime (F y) :=
    ht y (Radial.sub (min_le_right _ _) hy) _
  refine ⟨⟨min a b,lt_min ha hb,min_le_right _ _,W,G,ho'.preimage smooth_zero.continuous,hc,
    fun y hy => ⟨J y,hm y hy,hf y hy⟩,?_,hr⟩⟩
  intro y hy
  change translate (F y 0) (H (zeroTime (F y))) = y
  rw [← hf _ hy,hl (hm y hy)]
  unfold J
  rw [tr_add,add_neg_cancel]
  simp [translate]

end Tube

end TruthMines.Results.MyersPerryRigidity
