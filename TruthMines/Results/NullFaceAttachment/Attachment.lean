module

public import TruthMines.Results.NullFaceAttachment.Cover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Attachment from one crossing -/

@[expose] public noncomputable section

open Set Metric Filter MeasureTheory Function
open scoped ContDiff Topology
open TruthMines.Results.WeakNullPatchEnergy

namespace TruthMines.Results.NullFaceAttachment

open Chart

variable {g : Optical} {Y : Chart} {m : Event → Form} {d : Crossing g Y m} {F : Floor d}

lemma Sheet.attach (S : Sheet F) : attaches Y := by
  obtain ⟨r,hr,hsub⟩ := S.covers
  have hm : MapsTo S.invP (closedSide r) (closedSide (S.r/2)) :=
    fun _ hp => invFunOn_mem (hsub hp)
  have he : LeftInvOn S.P S.invP (closedSide r) :=
    fun _ hp => invFunOn_eq (hsub hp)
  have hs (p : Event) (hp : p ∈ side r) :
      p ∈ Y.source ∧ S.Zbar (S.invP p) = Y p := by
    have hh := mem_closedSide hp
    have hv : (S.invP p).1 = p.1 := by have hv := congrArg Prod.fst (he hh);exact hv
    have hi : S.invP p ∈ side S.r := ⟨(S.shrink (hm hh)).le,hv.trans_lt hp.2⟩
    have hq : S.q (S.invP p) = p := (S.P_eq hi).symm.trans (he hh)
    rw [S.labels_eq hi,Sheet.Z,hq]
    exact ⟨hq ▸ S.src hi,rfl⟩
  have hx : MapsTo S.invP (closedSide r) (closedSide S.r) :=
    fun _ hp => S.wider (hm hp)
  have hz : S.invP 0 = 0 := by
    have h0 : S.invP (S.P 0) = 0 := S.P_inj.leftInvOn_invFunOn S.small_zero
    rwa [S.P_zero] at h0
  exact ⟨r,hr,fun p hp => (hs p hp).1,S.Zbar ∘ S.invP,fun p hp => (hs p hp).2,
    by rw [comp_apply,hz,S.labels_zero],
    S.labels_cont.comp (S.invP_cont.mono hsub) hx,S.labels_inj.comp he.injOn hx⟩

/-- A single smooth timelike approach in a continuous target chart
forces an injective continuous attachment on a whole neighborhood.
No derivative assumptions on the optical coefficients are needed. -/
theorem Crossing.attachment (d : Crossing g Y m) : attaches Y := by
  obtain ⟨F⟩ := d.has_floor
  obtain ⟨A⟩ := F.has_start
  obtain ⟨S⟩ := A.has_sheet
  exact S.attach

end TruthMines.Results.NullFaceAttachment
