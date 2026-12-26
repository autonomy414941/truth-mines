module

public import TruthMines.Results.NullFaceAttachment.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # A smaller chart whose total map agrees with the continuous attachment -/

@[expose] public noncomputable section

open Set Metric Filter MeasureTheory Function
open scoped ContDiff Topology
open TruthMines.Results.WeakNullPatchEnergy

namespace TruthMines.Results.NullFaceAttachment

open Chart

variable {Y : Chart} {ε : ℝ}

structure Collar (Y : Chart) (ε : ℝ) where
  r : ℝ
  hr : r ∈ Ioc (0:ℝ) 1
  src : side r ⊆ Y.source
  label : Event → Event
  eqn : EqOn label Y (side r)
  zero : label 0 = 0
  cont : ContinuousOn label (closedSide r)
  inj : InjOn label (closedSide r)
  small : MapsTo label (closedSide r) (ball 0 ε)

lemma attaches.collar (h : attaches Y) (hε : 0 < ε) : Nonempty (Collar Y ε) := by
  obtain ⟨r,hr,hs,F,he,h0,hc,hi⟩ := h
  have ho : (0:Event) ∈ closedSide r := ⟨by simpa using hr.1.le,le_rfl⟩
  have hy : F 0 ∈ ball 0 ε := by rw [h0]; exact mem_ball_self hε
  obtain ⟨δ,hδ,hδ'⟩ :=
    Metric.mem_nhdsWithin_iff.mp ((hc _ ho).preimage_mem_nhdsWithin (isOpen_ball.mem_nhds hy))
  let a := min (δ/2) r
  have ha : 0 < a := lt_min (half_pos hδ) hr.1
  have hb : a < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hd : a ≤ r := min_le_right _ _
  have hm : closedSide a ⊆ closedSide r := fun _ hh => ⟨hh.1.trans hd,hh.2⟩
  have hn : side a ⊆ side r := fun _ hh => ⟨hh.1.trans hd,hh.2⟩
  exact ⟨⟨a,⟨ha,hd.trans hr.2.le⟩,hn.trans hs,F,he.mono hn,h0,hc.mono hm,hi.mono hm,
    fun p hp => hδ' ⟨mem_ball_zero_iff.mpr (hp.1.trans_lt hb),hm hp⟩⟩⟩

namespace Collar

variable (A : Collar Y ε) {p : Event}

open Classical in
def f (p : Event) : Event :=
  A.r⁻¹ • (if A.r • p ∈ Y.source then Y (A.r • p) else A.label (A.r • p))

def back (y : Event) : Event := A.r⁻¹ • Y.symm (A.r • y)

lemma orig (h : A.r • p ∈ Y.source) :
    A.f p = A.r⁻¹ • Y (A.r • p) := by simp [f,h]

lemma orig_near (h : A.r • p ∈ Y.source) :
    A.f =ᶠ[𝓝 p] (fun x => A.r⁻¹ • Y (A.r • x)) := by
  filter_upwards [(scale_smooth A.r p).continuousAt.eventually
    (Y.open_source.eventually_mem h)] with x hx
  exact A.orig hx

lemma label_eq (hsrc : Y.source ⊆ interiorBox) (hp : p ∈ capped) : A.f p = A.r⁻¹ • A.label (A.r • p) := by
  have hh := scale_capped A.hr.1 hp
  unfold f
  split
  · rename_i hs
    rw [A.eqn (show A.r • p ∈ side A.r from ⟨hh.1,(hsrc hs).2.1⟩)]
  rfl

lemma scale_f (h : A.r • p ∈ Y.source) : A.r • A.f p = Y (A.r • p) := by
  rw [A.orig h,smul_inv_smul₀ A.hr.1.ne']

lemma scale_back (p : Event) : A.r • A.back p = Y.symm (A.r • p) :=
  smul_inv_smul₀ A.hr.1.ne' _

def chart : Chart where
  toFun := A.f
  invFun := A.back
  source := (fun p => A.r • p) ⁻¹' Y.source
  target := (fun y => A.r • y) ⁻¹' Y.target
  map_source' := by
    intro p hp
    change A.r • A.f p ∈ Y.target
    rw [A.scale_f hp];exact Y.map_source hp
  map_target' := by
    intro y hy
    change A.r • A.back y ∈ Y.source
    rw [A.scale_back];exact Y.map_target hy
  left_inv' := by
    intro p hp
    rw [back,A.scale_f hp,Y.left_inv hp,inv_smul_smul₀ A.hr.1.ne']
  right_inv' := by
    intro y hy
    rw [A.orig (by rw [A.scale_back];exact Y.map_target hy),A.scale_back,
      Y.right_inv hy,inv_smul_smul₀ A.hr.1.ne']
  open_source := Y.open_source.preimage (continuous_const_smul _)
  open_target := Y.open_target.preimage (continuous_const_smul _)
  continuousOn_toFun := by
    intro p hp
    have h : A.r • p ∈ Y.source := hp
    have hh := ((Y.continuousAt h).comp (scale_smooth A.r p).continuousAt).const_smul A.r⁻¹
    exact (hh.congr (A.orig_near h).symm).continuousWithinAt
  continuousOn_invFun := by
    intro y hy
    have h : A.r • y ∈ Y.target := hy
    exact (((Y.symm.continuousAt h).comp (scale_smooth A.r y).continuousAt).const_smul
      A.r⁻¹).continuousWithinAt

end Collar

end TruthMines.Results.NullFaceAttachment
