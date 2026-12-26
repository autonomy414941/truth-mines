module

public import TruthMines.Results.TwoShot.Batch

/-!
# Each publication has one time, each vote has one winner
-/

@[expose] public section

namespace TruthMines.Results.TwoShot

open Function

open scoped Classical

variable {P : Type} {T : Object}

namespace Wire
variable {L : Log P T} {p q e : P} {t s : ℕ} {a b : P → ℕ} {U : Set P}
    {j : Tag P} {v : P → Data P T} {d : P → Unit} {out : P → Data P T}

def Only (j : Tag P) : Tag P → Prop := (· = j)

theorem pub_cost (p : P) (j : Tag P) (v : Data P T) :
    Budget (Only j) 1 0 (publish p j v) :=
  send_cost rfl (m := 0) Nat.zero_lt_one (fun _ => Tree.Cost.ret _)

theorem look_cost : Budget (P := P) (T := T) (fun _ => False) 1 0 look :=
  read_cost (m := 0) Nat.zero_lt_one (fun _ => Tree.Cost.ret _)

theorem vote_cost (e : P) (j : Tag P) (v : Data P T) :
    Budget (Only j) 1 0 (choose e j v) :=
  submit_cost rfl (m := 0) Nat.zero_lt_one (fun _ => Tree.Cost.ret _)

structure During (L : Log P T) (U : Set P) (a t b : P → ℕ) : Prop where
  time : ∀ p ∈ U, a p ≤ t p ∧ t p < b p
  len : ∀ p ∈ U, t p < L.len

def Posted (L : Log P T) (U : Set P) (j : Tag P) (v : P → Data P T) (t : P → ℕ) : Prop :=
  ∀ p r, r ≤ L.len → ((L.mem r).regs (p,j)).2 =
    if p ∈ U ∧ t p < r then v p else Data.blank

theorem publishing (hL : Start L)
    (h : Batch L U (Only j) (fun p => publish p j (v p)) a b d) :
    ∃ t, During L U a t b ∧ Posted L U j v t := by
  have hh (p : P) : ∃ t, p ∈ U → (a p ≤ t ∧ t < b p) ∧ L.At p t (send p j (v p)) ∧
      L.Quiet p (a p) t ∧ L.Quiet p (t+1) (b p) := by
    by_cases hp : p ∈ U
    · obtain ⟨t,g,l,ht,q,r⟩ := (h.run p hp).step
      exact ⟨t,fun _ => ⟨⟨g,l⟩,ht,q,r.ret.2⟩⟩
    · exact ⟨0,fun h => (hp h).elim⟩
  choose t ht using hh
  have uniq {i : P} {s : ℕ} {p : P} {w : (device P T).Msg}
      (hw : L.At i s (.write (p,j) w)) :
      p ∈ U ∧ s = t p ∧ w = (j,v p) := by
    obtain ⟨hi,g,l⟩ := h.cover i s _ hw j rfl rfl
    obtain ⟨_,he,q,q'⟩ := ht i hi
    obtain ⟨et,ew⟩ := one he q q' hw g l
    obtain ⟨hp,hv⟩ := write_eq ew
    obtain rfl : p = i := (Prod.mk.inj hp).1
    exact ⟨hi,et,hv⟩
  refine ⟨t,⟨fun p hp => (ht p hp).1,fun p hp => (ht p hp).2.1.1⟩,?_⟩
  intro p r hr
  split
  next hw =>
    have hv := stored (ht p hw.1).2.1
      (fun _ _ _ he => (uniq he).2.2) hw.2 hr
    rw [hv]
  next hw =>
    by_contra hn
    obtain ⟨i,s,hs,w⟩ := past hL hr hn
    obtain ⟨hp,rfl,_⟩ := uniq w
    exact hw ⟨hp,hs⟩

theorem looking {z : P → Board P T}
    (h : Batch L U (fun _ => False) (fun _ => look) a b z) :
    ∃ t, During L U a t b ∧ ∀ p ∈ U, z p = (L.mem (t p)).regs := by
  have hh (p : P) : ∃ t, p ∈ U → (a p ≤ t ∧ t < b p) ∧ t < L.len ∧
      z p = (L.mem t).regs := by
    by_cases hp : p ∈ U
    · obtain ⟨t,g,l,ht,_,r⟩ := seen (h.run p hp)
      exact ⟨t,fun _ => ⟨⟨g,l⟩,ht.1,r.ret.1.symm⟩⟩
    · exact ⟨0,fun h => (hp h).elim⟩
  choose t ht using hh
  exact ⟨t,⟨fun p hp => (ht p hp).1,fun p hp => (ht p hp).2.1⟩,
    fun p hp => (ht p hp).2.2⟩

structure Vote (U : Set P) (e : P) (v out : P → Data P T) (t : P → ℕ) : Prop where
  same : ∀ p ∈ U, p ≠ e → ∀ q ∈ U, q ≠ e → out p = out q
  source : ∀ p ∈ U, p ≠ e → ∃ q ∈ U, q ≠ e ∧ t q ≤ t p ∧ out p = v q

theorem voting (hL : Start L)
    (h : Batch L U (Only j) (fun p => choose e j (v p)) a b out) :
    ∃ t, During L U a t b ∧ Vote U e v out t := by
  have hh (p : P) : ∃ t, p ∈ U → (a p ≤ t ∧ t < b p) ∧ L.At p t (submit e j (v p)) ∧
      L.Quiet p (a p) t ∧ L.Quiet p (t+1) (b p) ∧
      (p ≠ e → out p = electAt L e j (v p) t) := by
    by_cases hp : p ∈ U
    · obtain ⟨t,g,l,ht,q,r⟩ := seenLog (h.run p hp)
      refine ⟨t,fun _ => ⟨⟨g,l⟩,ht,q,r.ret.2,?_⟩⟩
      intro he
      have hh := r.ret.1.symm
      exact hh.trans (congrArg (elect j (v p)) (ite_eq_right he))
    · exact ⟨0,fun h => (hp h).elim⟩
  choose t ht using hh
  refine ⟨t,⟨fun p hp => (ht p hp).1,fun p hp => (ht p hp).2.1.1⟩,?_,?_⟩
  · intro p hp ep q hq eq
    rw [(ht p hp).2.2.2.2 ep,(ht q hq).2.2.2.2 eq]
    exact unanimous (ht p hp).2.1 ep (ht q hq).2.1 eq
  · intro p hp ep
    obtain ⟨q,s,eq,le,hs⟩ := elected hL (ht p hp).2.1 ep
    obtain ⟨hq,g,l⟩ := h.cover q s _ hs j rfl rfl
    obtain ⟨_,h',u,u',_⟩ := ht q hq
    obtain ⟨et,ew⟩ := one h' u u' hs g l
    exact ⟨q,hq,eq,et ▸ le,((ht p hp).2.2.2.2 ep).trans (submit_eq ew).2.2⟩

end Wire

end TruthMines.Results.TwoShot
