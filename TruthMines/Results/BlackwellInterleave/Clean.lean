module

public import TruthMines.Results.BlackwellInterleave.Trio
public import TruthMines.Results.BlackwellInterleave.Stake

/-!
# What the terminals see after gap success

The two central letters at each terminal can be stored in physical
order. Besides these letters and the heavy, the right knows the tag.
Only a tag placing the heavy in the pair reveals the orientation.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Corner.Interleave

open Finset Filter Real
open scoped Classical

abbrev Extras := (Hub × Hub) × Big × Hub × Hub
abbrev Clean := Extras × Tag × Big

def leftClean (w : Clean) := (w.2.2,w.1.1)

def rightClean (w : Clean) :=
  (w.2.1,w.2.1.isRight && w.2.2.isRight,w.1.2)

private def restore (w : Clean) : Trio :=
  let d := w.2.2
  let e := w.1.2.1
  let z := w.1.1
  let t := w.1.2.2
  let b := order d.isRight t
  if w.2.1.isRight then (w.2.1,((d,t.1),(z.1,e)),.inl (z.2,t.2))
  else (w.2.1,((d,b.1),(z.2,e)),.inl (z.1,b.2))

private theorem left_restore (w : Clean) :
    tx (restore w) = ((w.2.2,Sum.inr w.1.1.1),Sum.inr w.1.1.2) := by
  rcases w with ⟨z,t|t,d⟩ <;> rfl

private def exhibit (z : Tag × Bool × Big × Hub × Hub) : Tag × (Glyph × Glyph) × Glyph :=
  let t := z.1
  let d := z.2.2.1
  let u := z.2.2.2.1
  let v := z.2.2.2.2
  if t.isRight then (t,order z.2.1 (middle u,Sum.inl d),middle v)
  else (t,(middle u,middle v),Sum.inl d)

private theorem right_restore (w : Clean) :
    ty (restore w) = exhibit (rightClean w) := by
  rcases w with ⟨z,t|t,d|d⟩ <;> rfl

theorem joint_clean : Joint leftClean rightClean := by
  rintro ⟨⟨a,b⟩,s,d⟩ ⟨⟨c,e⟩,t,f⟩ h
  simp only [both,leftClean,rightClean,Prod.mk.injEq] at h ⊢
  tauto

private theorem left_iff (w v : Clean) :
    leftClean w = leftClean v ↔ tx (restore w) = tx (restore v) := by
  rw [left_restore,left_restore]
  simp [leftClean,Prod.ext_iff,and_assoc]

private theorem right_iff (w v : Clean) :
    rightClean w = rightClean v ↔ ty (restore w) = ty (restore v) := by
  rw [right_restore,right_restore]
  refine ⟨congrArg exhibit,?_⟩
  rcases w with ⟨z,t|t,d⟩ <;> rcases v with ⟨z',t'|t',d'⟩ <;>
    simp [rightClean,exhibit,middle,Prod.ext_iff]
  · tauto
  · cases d.isRight <;> cases d'.isRight <;> simp [order] <;> tauto

private theorem restore_inj : Function.Injective restore := by
  intro w v hw
  exact joint_clean (Prod.ext ((left_iff w v).mpr (by rw [hw]))
    ((right_iff w v).mpr (by rw [hw])))

private theorem restore_covers (w : Trio) (h : test w = true) : ∃ v, restore v = w := by
  rcases w with ⟨t,⟨⟨d,u⟩,v,e⟩,⟨r,s⟩|g⟩
  · cases t with
    | inl j =>
      exact ⟨(((r,v),e,order d.isRight (u,s)),.inl j,d),by simp [restore]⟩
    | inr j => exact ⟨(((v,r),e,u,s),.inr j,d),rfl⟩
  · contradiction

private def cleanEquiv : Clean ≃ {w // test w = true} :=
  branchEquiv restore restore_inj (by rintro ⟨z,t|t,d⟩ <;> rfl) restore_covers

private theorem same_left_clean : Same cleanEquiv leftClean (piece test true tx) := left_iff
private theorem same_right_clean : Same cleanEquiv rightClean (piece test true ty) := right_iff

theorem clean_stake {d : ℝ} (h : Stake leftClean rightClean d) :
    Stake (piece test true tx) (piece test true ty) d :=
  h.relabel same_left_clean.symm same_right_clean.symm

def keep (w : Clean) := w.2.1.isLeft || w.2.2.isRight

theorem local_keep : Local rightClean keep := by
  have he (w : Clean) : keep w = ((rightClean w).1.isLeft || (rightClean w).2.1) := by
    rcases w with ⟨z,t|t,d⟩ <;> rfl
  intro w v h
  rw [he,he v,h]

end TruthMines.BMC.Corner.Interleave
