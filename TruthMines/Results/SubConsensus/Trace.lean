module

public import TruthMines.Results.SubConsensus.Flow

/-!
# Marks, pulses and reads of each participant
-/

@[expose] public section

namespace TruthMines.Results.SubConsensus

open Function
open scoped Classical
open Core.Distributed.SharedMemory

variable {P D : Type}

namespace Reduce

variable {L : Log P D} {p : P} {g : Triple P} {a b k : ℕ}

variable {v : Letter} {i j : P}

/-- Every participant marks before both pulses and observes a live answer.
The call times may be spaced arbitrarily far apart. -/
theorem local_result (h : L.Did p (test g v) a b j) :
    ∃ k, a ≤ k ∧ k < b ∧ k < L.len ∧ 3 ≤ phase (atTime L g k) ∧
      j = g (atTime L g k).read := by
  obtain ⟨r,hr,_,hm,_,h₁⟩ := h.step
  obtain ⟨s,hs,_,hu,_,h₂⟩ := h₁.step
  obtain ⟨t,ht,_,hw,_,h₃⟩ := h₂.step
  obtain ⟨k,hk,hb,hd,_,h₄⟩ := h₃.step
  have one := marked hm hs hu.1.le
  have two := pulsed hu ht hw.1.le one (by decide)
  exact ⟨k,by omega,hb,hd.1,pulsed hw hk hd.1.le two (by decide),h₄.ret.1.symm⟩

theorem same_action {z w : Op} (h : L.At p k (act g z)) (h' : L.At p k (act g w)) :
    z = w :=
  eq_of_heq (Call.use.inj (h.unique h').2).2

def allowed (L : Log P D) (g : Triple P) (i : P) (k : ℕ) : Op → Prop
  | .read => True
  | .mark v => g v = i
  | .pulse v => g v = i ∧ 1 ≤ phase (atTime L g k)

theorem local_action {z : Op} (h : L.Did p (test g v) a b j)
    (e : L.At p k (act g z)) (ha : a ≤ k) (hb : k < b) :
    allowed L g (g v) k z := by
  obtain ⟨r,_,_,hm,qr,h₁⟩ := h.step
  obtain ⟨s,_,_,hu,qs,h₂⟩ := h₁.step
  obtain ⟨t,_,_,hw,qt,h₃⟩ := h₂.step
  obtain ⟨u,_,_,hd,qu,h₄⟩ := h₃.step
  rcases lt_trichotomy k r with a₁ | rfl | a₁
  · exact (qr k ha a₁ _ e).elim
  · rw [same_action e hm]; exact rfl
  rcases lt_trichotomy k s with a₂ | rfl | a₂
  · exact (qs k a₁ a₂ _ e).elim
  · rw [same_action e hu]; exact ⟨rfl,marked hm a₁ e.1.le⟩
  rcases lt_trichotomy k t with a₃ | rfl | a₃
  · exact (qt k a₂ a₃ _ e).elim
  · rw [same_action e hw]; exact ⟨rfl,marked hm a₁ e.1.le⟩
  rcases lt_trichotomy k u with a₄ | rfl | a₄
  · exact (qu k a₃ a₄ _ e).elim
  · rw [same_action e hd]; exact trivial
  · exact (h₄.ret.2 k a₄ hb _ e).elim

abbrev Player (L : Log P D) (g : Triple P) (p : P) (a b : ℕ) (i j : P) :=
  L.Part p tag (· = .race g) (play g i) a b j

theorem action {z : Op} (h : Player L g p a b i j) (e : L.At p k (act g z)) :
    a ≤ k ∧ allowed L g i k z := by
  obtain ⟨ha,hb⟩ := h.own k _ e (.race g) rfl rfl
  refine ⟨ha,?_⟩
  have hh := h.did
  unfold play at hh
  split at hh
  · rename_i h
    rw [← Classical.choose_spec h]
    exact local_action hh e ha hb
  · exact (hh.ret.2 k ha hb _ e).elim

theorem result (h : Player L g p a b i j) :
    (i = j ∧ j ∉ Set.range g) ∨ (∃ t, a ≤ t ∧ t < b ∧ t < L.len ∧
      3 ≤ phase (atTime L g t) ∧ j = g (atTime L g t).read) := by
  have hh := h.did
  unfold play at hh
  split at hh
  · exact .inr (local_result hh)
  · rename_i hs
    exact .inl ⟨hh.ret.1,hh.ret.1 ▸ hs⟩

end Reduce

end TruthMines.Results.SubConsensus
