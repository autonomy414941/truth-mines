module

public import TruthMines.Results.TwoShot.Route

/-!
# Choosing a side of one edge of a walk
-/

@[expose] public section

namespace TruthMines.Results.TwoShot

open Function

open scoped Classical

variable {P : Type} {T : Object}

namespace Wire
variable {L : Log P T} {a b : P → ℕ} {U : Set P} {j : ℕ}

def goes (j k : ℕ) : Bool := decide (k = j+1)

noncomputable def insist (j k : ℕ) (B : Board P T) : ℕ :=
  if ∃ p, (B (p,.side j)).2 = .bit (!(goes j k)) then j else k

/-- Only one side can retain a strict preference. Others use the vertex
where the last edge meets the shorter walk. -/
noncomputable def splitEdge (p e : P) (j k : ℕ) : Program P T (ℕ × Bool) :=
  (publish p (.side j) (.bit (goes j k))).bind fun _ =>
    look.bind fun B =>
      let z := insist j k B
      (choose e (.edge j) (.bit (goes j z))).bind fun w =>
        .done (min z j,decide (p ≠ e ∧ w = .bit true))

def forks (j : ℕ) (s : Tag P) : Prop :=
  Only (.side j) s ∨ (False ∨ (Only (.edge j) s ∨ False))

theorem ret_cost {D : Type} (d : D) : Budget (P := P) (T := T) (fun _ => False) 0 0 (.done d) :=
  Tree.Cost.ret _

theorem splitEdge_cost (p e : P) (j k : ℕ) :
    Budget (T := T) (forks j) 3 0 (splitEdge p e j k) :=
  (pub_cost _ _ _).bind fun _ => look_cost.bind fun _ =>
    (vote_cost _ _ _).bind fun _ => ret_cost _

structure Shift (U : Set P) (j : ℕ) (k z : P → ℕ) : Prop where
  retain : ∀ l, (∀ p ∈ U, k p = l) → ∀ p ∈ U, z p = l
  reduce : ∀ p ∈ U, z p = j+1 → ∀ q ∈ U, j ≤ z q

theorem shifting {t s : P → ℕ} {k : P → ℕ} {B : P → Board P T}
    (h : Posted L U (.side j) (fun p => .bit (goes j (k p))) t)
    (ht : ∀ p ∈ U, t p < s p) (hs : ∀ p ∈ U, s p ≤ L.len)
    (hb : ∀ p ∈ U, B p = (L.mem (s p)).regs) :
    Shift U j k (fun p => insist j (k p) (B p)) := by
  constructor
  · intro l hk p hp
    simp only [hb p hp,hk p hp,insist]
    refine ite_eq_right ?_
    rintro ⟨q,hq⟩
    rw [h q _ (hs p hp)] at hq
    split at hq
    next hc => simp [hk q hc.1] at hq
    next => contradiction
  · intro p hp z q hq
    simp only [hb p hp,insist] at z
    simp only [hb q hq,insist]
    split at z
    · omega
    next hz =>
      split
      · exact le_rfl
      next hq' =>
        by_contra ht'
        have e : goes j (k q) = false := by simp [goes,show k q ≠ j+1 by omega]
        have e' : goes j (k p) = true := by simp [goes,z]
        by_cases hlt : t q < s p
        · apply hz
          exact ⟨q,by rw [h q _ (hs _ hp),ite_eq_left ⟨hq,hlt⟩]; simp [e,e']⟩
        · have hv := ht _ hp
          have hw := ht _ hq
          apply hq'
          exact ⟨p,by rw [h p _ (hs _ hq),ite_eq_left ⟨hp,by omega⟩]; simp [e,e']⟩

structure EdgeResult (U : Set P) (e : P) (j : ℕ) (k : P → ℕ)
    (out : P → ℕ × Bool) (win : Bool) : Prop where
  le : ∀ p ∈ U, (out p).1 ≤ j
  same : ∀ p ∈ U, p ≠ e → (out p).2 = win
  left : ∀ p ∈ U, p = e → (out p).2 = false
  jump : win = true → ∀ p ∈ U, (out p).1 = j
  keep : ∀ l ≤ j+1, (∀ p ∈ U, k p = l) →
    win = goes j l ∧ ∀ p ∈ U, (out p).1 = min l j

theorem edge_result {k z t : P → ℕ} {e : P} {out : P → ℕ × Bool}
    {d : P → Data P T} (hu : U.Nonempty) (sh : Shift U j k z)
    (vote : Vote U e (fun p => .bit (goes j (z p))) d t)
    (res : ∀ p ∈ U, out p = (min (z p) j,decide (p ≠ e ∧ d p = .bit true))) :
    ∃ win, EdgeResult U e j k out win := by
  have hw : ∃ q ∈ U, ∀ p ∈ U, p ≠ e → d p = .bit (goes j (z q)) := by
    by_cases h : ∃ p ∈ U, p ≠ e
    · obtain ⟨p,hp,hne⟩ := h
      obtain ⟨q,hq,_,_,he⟩ := vote.source _ hp hne
      exact ⟨q,hq,fun i hi hi' => (vote.same i hi hi' p hp hne).trans he⟩
    · obtain ⟨q,hq⟩ := hu
      exact ⟨q,hq,fun p hp hne => (h ⟨p,hp,hne⟩).elim⟩
  obtain ⟨q,hq,hw⟩ := hw
  refine ⟨goes j (z q),?_,?_,?_,?_,?_⟩
  · intro p hp; simp [res p hp]
  · intro p hp he; simp [res p hp,he,hw p hp he]
  · intro p hp he; rw [res p hp]; simp [he]
  · intro hh p hp
    have e : z q = j+1 := of_decide_eq_true hh
    simp [res p hp,min_eq_right (sh.reduce q hq e p hp)]
  · intro l _ hl
    have h := sh.retain l hl
    exact ⟨by rw [h q hq],fun p hp => by simp [res p hp,h p hp]⟩

theorem splitEdge_spec {k : P → ℕ} {e : P} {out : P → ℕ × Bool}
    (hL : Start L) (hu : U.Nonempty)
    (h : Batch L U (forks j) (fun p => splitEdge p e j (k p)) a b out) :
    ∃ win, EdgeResult U e j k out win := by
  let : Nonempty (Data P T) := ⟨.blank⟩
  let : Nonempty (Board P T) := ⟨fun _ => (.object,.blank)⟩
  unfold splitEdge forks at h
  obtain ⟨_,u,h₁,h⟩ := h.split (fun _ => (pub_cost _ _ _).uses)
    (fun _ _ => (look_cost.bind fun _ => (vote_cost _ _ _).bind fun _ => ret_cost _).uses)
    (by simp [Only])
  obtain ⟨B,m,h₂,h⟩ := h.split (fun _ => look_cost.uses)
    (fun _ _ => ((vote_cost _ _ _).bind fun _ => ret_cost _).uses) (by simp)
  obtain ⟨d,w,h₃,h⟩ := h.split (fun _ => (vote_cost _ _ _).uses)
    (fun _ _ => trivial) (by simp)
  obtain ⟨t,ht,post⟩ := publishing hL h₁
  obtain ⟨s,hs,hB⟩ := looking h₂
  obtain ⟨_,_,vote⟩ := voting hL h₃
  have sh := shifting post (fun p hp => lt_of_lt_of_le (ht.time p hp).2 (hs.time p hp).1)
    (fun p hp => (hs.len p hp).le) hB
  exact edge_result hu sh vote fun p hp => (h.run p hp).ret.1.symm

end Wire

end TruthMines.Results.TwoShot
