module

public import TruthMines.Results.KerrDeSitterContact.Statement
import TruthMines.Results.KerrDeSitterContact.Minimum
import TruthMines.Results.KerrDeSitterContact.Support
import TruthMines.Results.KerrDeSitterContact.Wall
import Mathlib.Tactic.Linarith

open Set

namespace TruthMines.Results.KerrDeSitterContact

public theorem classification : Claim.classification := by
  intro k h
  by_cases sphere : ∃ r ∈ Ioo k.b k.c, ∀ x ∈ Ioo (-1) 1, k.norm r x < 0
  · left
    refine ⟨sphere,?_⟩
    obtain ⟨z,hz,time⟩ := sphere
    intro S hs
    have sub : S ⊆ k.wall z := by
      apply h.confine hs hz
      intro q hq hb
      have hx := (hs.2.1 hq).2
      have neg : k.B z q.2.1 < 0 := lt_of_not_ge fun a =>
        (time _ hx).not_ge ((h.normSign hz).mpr a)
      have hj := h.angular hx
      unfold Model.B at neg hb
      exact le_of_not_gt fun lt => by linarith [mul_lt_mul_of_pos_left lt hj]
    obtain ⟨q,hq⟩ := hs.1
    exact (time q.2.1 (hs.2.1 hq).2).not_ge (sub hq).2.2
  · right
    push Not at sphere
    have same : ∀ r ∈ Ioo k.b k.c, ∃ x ∈ Ioo (-1) 1, 0 ≤ k.B r x := by
      intro r hr
      obtain ⟨x,hx,he⟩ := sphere r hr
      exact ⟨x,hx,(h.normSign hr).mp he⟩
    obtain ⟨z,hz,dz,least⟩ := h.center same
    exact ⟨z,hz,h.obstruction hz dz (same z hz),fun _ hs =>
      h.confine hs hz (fun _ hq _ => least (hs.2.1 hq).1)⟩

end TruthMines.Results.KerrDeSitterContact
