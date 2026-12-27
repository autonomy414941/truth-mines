module

public import TruthMines.Results.CodedConsensus.Clean
public import TruthMines.Results.CodedConsensus.Validity

/-!
# Charging stale writes

After a decision v the potential is the distance from v plus the
number of processes able to make a stale repair. A process can hold
a stale decoding between validation and its test of the proposal flag,
or a pending write for another word. Each harmful write spends one
such charge. A new successful validation can no longer create one.
-/

@[expose] public section

namespace TruthMines.Results.CodedConsensus

open Finset Function

variable {n : ℕ} {X : Type} [Fintype X] [DecidableEq X]

variable {C : Code n X} {a : Input n} {c : Config n X} {i j v : Fin n}

noncomputable section

def Phase.stale (C : Code n X) (v d : Fin n) : Phase n X → Bool
  | .consult u => decide (C.decode d u ≠ v)
  | .store e _ => decide (e ≠ v)
  | _ => false

namespace Config

def risks (c : Config n X) (C : Code n X) (a : Input n) (v : Fin n) :=
  univ.filter (fun j => (c.pc j).stale C v (a j))

omit [DecidableEq X] in
@[simp] theorem mem_risks :
    i ∈ c.risks C a v ↔ (c.pc i).stale C v (a i) = true := by simp [risks]

structure Locked (c : Config n X) (C : Code n X) (a : Input n) (v : Fin n) : Prop where
  valid : c.present v = true
  cost : gap c.data (C.word v) + (c.risks C a v).card ≤ 2*n

theorem Locked.decode (h : c.Locked C a v) (d : Fin n) {u : Bits X}
    (hu : gap u c.data ≤ n) : C.decode d u = v := by
  apply C.unique
  have := gap_triangle u c.data (C.word v)
  have := h.cost
  omega

omit [DecidableEq X] in
theorem Locked.consult (h : c.Locked C a v) (d : Fin n) (u : Bits X)
    (he : C.decode d u = v) :
    (C.plan u (c.pick C d u)).stale C v d = false := by
  have hp : c.pick C d u = v := by simp [pick,Code.target,he,h.valid]
  rw [hp]
  rcases C.plan_cases u v with ⟨_,H⟩ | ⟨x,_,H⟩ <;> simp [H,Phase.stale]

theorem Locked.fresh (h : c.Locked C a v) (acc : c.Accurate C)
    (good : (c.pc i).stale C v (a i) = false) :
    ((c.step C a i).pc i).stale C v (a i) = false := by
  unfold Config.step
  split <;> rename_i hp
  · simp [announce,set,Phase.stale]
  · simp [notify,set,Phase.stale]
  · simp [clear,set,Phase.stale]
  · simp [set,Phase.stale]
  · rename_i u
    cases e : c.dirty i with
    | true => simp [set,Phase.stale]
    | false =>
      have near := acc.bound e
      rw [hp,Phase.slip,observed_nil] at near
      have hd := h.decode (a i) (u := u) near
      simp [set,Phase.stale,hd]
  · rw [set_self]
    exact h.consult _ _ (by simpa [hp,Phase.stale] using good)
  · simp [store,set,Phase.stale]
  · split <;> simp [set,Phase.stale]
  · exact good

theorem Locked.sub (h : c.Locked C a v) (acc : c.Accurate C) (i : Fin n) :
    (c.step C a i).risks C a v ⊆ c.risks C a v := by
  intro j hj
  rw [mem_risks] at hj ⊢
  by_cases e : j = i
  · subst j
    cases hs : (c.pc i).stale C v (a i) with
    | true => rfl
    | false => rw [h.fresh acc hs] at hj; contradiction
  rwa [other _ _ _ e] at hj

theorem Locked.step (h : c.Locked C a v) (acc : c.Accurate C) (i : Fin n) :
    (c.step C a i).Locked C a v := by
  have sub := h.sub acc i
  have le := card_le_card sub
  have old := h.cost
  refine ⟨keep h.valid _ _ _,?_⟩
  by_cases ok : gap (c.step C a i).data (C.word v) ≤ gap c.data (C.word v)
  · omega
  have bad : i ∈ c.risks C a v ∧ i ∉ (c.step C a i).risks C a v := by
    unfold Config.step at ok ⊢
    split at ok <;> try exact (ok le_rfl).elim
    rename_i d x hp
    have e : d ≠ v := by
      intro he
      subst d
      exact ok (gap_copy c.data (C.word v) x)
    simp [hp,store,set,Phase.stale,e]
  have lt := card_lt_card (show (c.step C a i).risks C a v ⊂ c.risks C a v from
    ⟨sub,fun e => bad.2 (e bad.1)⟩)
  rcases changed_once c C a i with he|⟨x,b,hx⟩
  · rw [he]; omega
  rw [hx]
  have := gap_change c.data (C.word v) x b
  omega

theorem Locked.unique {d : Fin n} (h : c.Locked C a v) (k : c.Locked C a d) : v = d := by
  by_contra e
  have H := gap_triangle (C.word v) c.data (C.word d)
  rw [gap_comm (C.word v) c.data] at H
  have := h.cost
  have := k.cost
  have := C.apart v d e
  omega

end Config

end

end TruthMines.Results.CodedConsensus
