module

public import TruthMines.Results.CodedConsensus.Algorithm

/-!
# Announced proposals

Every true presence bit comes from a participant's first step. A
process poised to confirm a decision has already established that
this bit is set, even if it fell back to its own input.
-/

@[expose] public section

namespace TruthMines.Results.CodedConsensus

open Finset Function

variable {n : ℕ} {X : Type} [Fintype X] [DecidableEq X]

variable {C : Code n X} {a : Input n} {c : Config n X} {i j v : Fin n}

namespace Config

theorem keep (h : c.present v = true) (C : Code n X) (a : Input n) (i : Fin n) :
    (c.step C a i).present v = true := by
  unfold step
  split <;> try exact h
  by_cases e : v = a i <;> simp [announce,set,e,h]

theorem participant (C : Code n X) (a : Input n) (w : List (Fin n))
    (h : (play C a w).present v = true) : ∃ j ∈ w, a j = v := by
  induction w using List.reverseRecOn with
  | nil => simp [play,init] at h
  | append_singleton w i ih =>
    by_cases e : v = a i
    · exact ⟨i,by simp,e.symm⟩
    rw [append] at h
    have H : (play C a w).present v = true := by
      unfold step at h
      split at h <;> try exact h
      simpa [announce,set,e] using h
    obtain ⟨j,hj,hv⟩ := ih H
    exact ⟨j,List.mem_append_left _ hj,hv⟩

omit [DecidableEq X] in
theorem pick_present (C : Code n X) (d : Fin n) (u : Bits X)
    (h : c.present d = true) : c.present (c.pick C d u) = true := by
  unfold pick Code.target
  split
  · assumption
  exact h

structure Announced (c : Config n X) (a : Input n) : Prop where
  own : ∀ i, c.pc i ≠ .start → c.present (a i) = true
  confirm : ∀ i d, c.pc i = .confirm d → c.present d = true

theorem Announced.step (h : c.Announced a) (C : Code n X) (i : Fin n) :
    (c.step C a i).Announced a := by
  constructor
  · intro j hj
    by_cases e : j = i
    · subst j
      by_cases hs : c.pc i = .start
      · simp [Config.step,hs,announce]
      exact keep (h.own i hs) _ _ _
    rw [other _ _ _ e] at hj
    exact keep (h.own _ hj) _ _ _
  intro j d hp
  by_cases e : j = i
  · subst j
    apply keep _ C a i
    unfold Config.step at hp
    split at hp <;> rename_i hs
    · simp [announce,set] at hp
    · simp [notify,set] at hp
    · simp [clear,set] at hp
    · simp [set] at hp
    · split at hp <;> simp [set] at hp
    · rename_i u
      rw [set_self] at hp
      have own := h.own i (by simp [hs])
      rcases C.plan_cases u (c.pick C (a i) u) with ⟨_,he⟩ | ⟨x,_,he⟩
      · rw [he] at hp
        cases hp
        exact pick_present C _ _ own
      rw [he] at hp
      contradiction
    · simp [store,set] at hp
    · split at hp <;> simp [set] at hp
    · rw [hs] at hp; contradiction
  rw [other _ _ _ e] at hp
  exact keep (h.confirm _ _ hp) _ _ _

theorem announced (C : Code n X) (a : Input n) (w : List (Fin n)) :
    (play C a w).Announced a := by
  induction w using List.reverseRecOn with
  | nil => constructor <;> simp [play,init]
  | append_singleton w i ih => rw [append]; exact ih.step C i

theorem persist (h : c.pc i = .done v) (C : Code n X) (a : Input n) (j : Fin n) :
    (c.step C a j).pc i = .done v := by
  by_cases e : i = j
  · subst j; simp [step,h]
  rw [other _ _ _ e,h]

theorem suffix {u : List (Fin n)} (h : (play C a u).pc i = .done v) (w : List (Fin n)) :
    (play C a (u ++ w)).pc i = .done v := by
  induction w using List.reverseRecOn with
  | nil => simpa
  | append_singleton w j ih =>
    rw [← List.append_assoc,append]
    exact persist ih C a j

end Config

end TruthMines.Results.CodedConsensus
