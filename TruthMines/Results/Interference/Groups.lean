module

public import TruthMines.Results.Interference.RMW

/-!
# Protocols attaining the bound

Assign at most L processes to each of k locations. Use swap when L
is at most two and first-writer-wins otherwise. A process takes just
one step. The invariant remembers the first proposal per group, even
after the second swap has destroyed it.
-/

@[expose] public section

namespace TruthMines.Results.Interference

open Finset Function

namespace RMW

namespace Groups

inductive Phase (D : Type)
  | ready (proposal : D)
  | result (answer : D)

variable {P D : Type} [DecidableEq P] {k L : ℕ}
  {g : P ↪ Fin k × Fin L}
  {x : State P D (Phase D) (Fin k → Option D)}
  {winner : Fin k → Option D}
  {i j : P} {d : D}

def site (g : P ↪ Fin k × Fin L) (i : P) := (g i).1

def call (g : P ↪ Fin k × Fin L) (i : P) (d : D) : Request (Phase D) (Fin k) (Option D) where
  addr := site g i
  post v := if L ≤ 2 then some d else some (v.getD d)
  reply v := .result (v.getD d)

def program (D : Type) (g : P ↪ Fin k × Fin L) :
    Program P D (Phase D) (Fin k) (Option D) where
  initial _ := none
  start _ d := .ready d
  op i s := match s with
    | .ready d => .call (call g i d)
    | .result d => .done d

structure Valid (g : P ↪ Fin k × Fin L) (x : State P D (Phase D) (Fin k → Option D))
    (winner : Fin k → Option D) : Prop where
  waiting : ∀ i d, x.pc i = .ready d →
    x.input i = d ∧ x.mem (site g i) = winner (site g i)
  done : ∀ i d, x.pc i = .result d → winner (site g i) = some d
  origin : ∀ a d, winner a = some d →
    ∃ i, site g i = a ∧ x.input i = d ∧ x.pc i = .result d

omit [DecidableEq P] in
theorem different (eq : site g i = site g j) (ne : i ≠ j) :
    (g i).2.val ≠ (g j).2.val :=
  fun h => ne (g.injective (Prod.ext eq (Fin.ext h)))

omit [DecidableEq P] in
private theorem fresh (h : Valid g x winner) (hi : x.pc i = .ready d)
    {u : D} (hj : x.pc j = .ready u) (ne : j ≠ i) (eq : site g j = site g i)
    (size : L ≤ 2) : winner (site g i) = none := by
  cases hw : winner (site g i) with
  | none => rfl
  | some v =>
    obtain ⟨p,hp,_,hd⟩ := h.origin _ _ hw
    have pi : p ≠ i := fun e => by rw [e,hi] at hd; contradiction
    have pj : p ≠ j := fun e => by rw [e,hj] at hd; contradiction
    have := different hp pi
    have := different (hp.trans eq.symm) pj
    have := different eq ne
    omega

private theorem update_valid (h : Valid g x winner) (hi : x.pc i = .ready d) :
    ∃ w, Valid g ((program D g).step i x) w := by
  obtain ⟨prop,mem⟩ := h.waiting i d hi
  let v := (winner (site g i)).getD d
  let w := update winner (site g i) (some v)
  have old {a : Fin k} {b : D} (hw : winner a = some b) : w a = some b := by
    by_cases e : a = site g i
    · subst a; simp [w,v,hw]
    simp [w,e,hw]
  rw [Program.step]
  simp only [program,hi,call,mem]
  refine ⟨w,?_⟩
  constructor
  · intro j u hj
    by_cases ji : j = i
    · subst j; simp at hj
    simp only [update_of_ne ji] at hj
    obtain ⟨hju,hmem⟩ := h.waiting j u hj
    refine ⟨hju,?_⟩
    dsimp only
    by_cases eq : site g j = site g i
    · rw [eq,update_self]
      by_cases size : L ≤ 2
      · have he := fresh h hi hj ji eq size
        simp [size,w,v,he]
      simp [size,w,v]
    rw [update_of_ne eq]
    exact hmem.trans (update_of_ne eq _ _).symm
  · intro j u hj
    by_cases ji : j = i
    · subst j
      simp only [update_self,Phase.result.injEq] at hj
      rw [← hj]
      exact update_self _ _ _
    simp only [update_of_ne ji] at hj
    exact old (h.done j u hj)
  · intro a b hb
    by_cases ho : winner a = some b
    · obtain ⟨p,hp,hb',hd⟩ := h.origin a b ho
      have ne : p ≠ i := fun e => by rw [e,hi] at hd; contradiction
      exact ⟨p,hp,hb',by simp [ne,hd]⟩
    have eq : a = site g i := by
      by_contra e
      exact ho (by simpa [w,e] using hb)
    subst a
    simp only [w,update_self,Option.some.injEq] at hb
    have he : winner (site g i) = none := by
      cases hg : winner (site g i) with
      | none => rfl
      | some u =>
        have hu : u = b := by simpa [v,hg] using hb
        exact (ho (hu ▸ hg)).elim
    have eq : d = b := by simpa [v,he] using hb
    exact ⟨i,rfl,prop.trans eq,by simp [he,eq]⟩

theorem valid (hr : (program D g).Reach x) : ∃ w, Valid g x w := by
  induction hr with
  | init u =>
    refine ⟨fun _ => none,?_⟩
    constructor <;> simp [Program.init,program]
  | @step x i _ ih =>
    obtain ⟨w,h⟩ := ih
    cases e : x.pc i with
    | ready d => exact update_valid h e
    | result d =>
      have he : (program D g).step i x = x := by simp [Program.step,program,e]
      rw [he]; exact ⟨w,h⟩

theorem waitFree (D : Type) (g : P ↪ Fin k × Fin L) : (program D g).WaitFree := by
  intro u s x _ ht i hi
  obtain ⟨n,_,hn⟩ := hi 0
  cases e : (x n).pc i with
  | result d => exact ⟨n,d,by simp [program,e]⟩
  | ready d =>
    refine ⟨n+1,((x n).mem (site g i)).getD d,?_⟩
    rw [ht,hn]
    simp [Program.step,program,call,e]

theorem safe (D : Type) (g : P ↪ Fin k × Fin L) : (program D g).Safe k := by
  classical
  intro x hr O ho
  obtain ⟨w,h⟩ := valid hr
  have answer (d) (hd : d ∈ O) : ∃ a, w a = some d := by
    obtain ⟨i,hi⟩ := ho d hd
    refine ⟨site g i,h.done i d ?_⟩
    simp only [program] at hi
    split at hi
    · contradiction
    next e => exact (Instruction.done.inj hi) ▸ e
  constructor
  · have sub : O.image some ⊆ univ.image w := by
      intro a ha
      obtain ⟨d,hd,rfl⟩ := mem_image.mp ha
      obtain ⟨i,hi⟩ := answer d hd
      exact mem_image.mpr ⟨i,mem_univ _,hi⟩
    have le := le_trans (card_le_card sub) card_image_le
    rwa [card_image_of_injective _ (Option.some_injective D),card_univ,Fintype.card_fin] at le
  intro d hd
  obtain ⟨a,ha⟩ := answer d hd
  obtain ⟨i,_,hi,_⟩ := h.origin _ _ ha
  exact ⟨i,hi⟩

end Groups

end RMW

end TruthMines.Results.Interference
