module

public import TruthMines.Results.TwoShot.Delivery

/-!
# Reasoning about a phase executed by a subset of processes
-/

@[expose] public section

namespace TruthMines.Results.TwoShot

open Function

open scoped Classical

variable {P : Type} {T : Object} {D E : Type}

namespace Wire
variable {L : Log P T} {p q e : P} {t a b s : ℕ}
    {j : Tag P} {v : Data P T} {R S : Tag P → Prop}

structure Batch (L : Log P T) (U : Set P) (R : Tag P → Prop)
    (x : P → Program P T D) (a b : P → ℕ) (d : P → D) : Prop where
  run : ∀ p ∈ U, L.Did p (x p) (a p) (b p) (d p)
  cover : ∀ p t c, L.At p t c → ∀ j, tag c = some j → R j →
      p ∈ U ∧ a p ≤ t ∧ t < b p

namespace Batch
variable {a b : P → ℕ} {U : Set P} {x : P → Program P T D} {d : P → D}

theorem split [Nonempty D] {y : P → D → Program P T E} {out : P → E}
    (h : Batch L U (fun j => R j ∨ S j) (fun p => (x p).bind (y p)) a b out)
    (hx : ∀ p, (x p).Uses tag R) (hy : ∀ p d, (y p d).Uses tag S)
    (hd : ∀ j, R j → S j → False) :
    ∃ d k, Batch L U R x a k d ∧ Batch L U S (fun p => y p (d p)) k b out := by
  have hh (p : P) : ∃ d k, p ∈ U →
      Running L p R (x p) (a p) k d ∧ Running L p S (y p d) k (b p) (out p) := by
    by_cases hp : p ∈ U
    · have hp' : Running L p (fun j => R j ∨ S j) ((x p).bind (y p)) (a p) (b p) (out p) :=
        ⟨h.run p hp,fun t c ht j e r => (h.cover p t c ht j e r).2⟩
      obtain ⟨d,k,g⟩ := hp'.split (hx p) (hy p) hd
      exact ⟨d,k,fun _ => g⟩
    · exact ⟨Classical.arbitrary _,0,fun h => (hp h).elim⟩
  choose d k hk using hh
  refine ⟨d,k,⟨fun p hp => (hk p hp).1.did,?_⟩,fun p hp => (hk p hp).2.did,?_⟩
  · intro p t c ht j e r
    have hp := (h.cover p t c ht j e (.inl r)).1
    exact ⟨hp,(hk p hp).1.own t c ht j e r⟩
  · intro p t c ht j e r
    have hp := (h.cover p t c ht j e (.inr r)).1
    exact ⟨hp,(hk p hp).2.own t c ht j e r⟩

theorem le (h : Batch L U R x a b d) (hp : p ∈ U) : a p ≤ b p := (h.run _ hp).le

end Batch

/-- An operation with a specified tag has exactly one possible position
in a local interval consisting of that operation and otherwise quiet time. -/
theorem one {c z : Call P (device P T)}
    (ht : L.At p t c) (h1 : L.Quiet p a t) (h2 : L.Quiet p (t+1) b)
    (hz : L.At p s z) (ha : a ≤ s) (hb : s < b) : s = t ∧ z = c := by
  rcases lt_trichotomy s t with h | rfl | h
  · exact (h1 s ha h z hz).elim
  · exact ⟨rfl,(hz.unique ht).2⟩
  · exact (h2 s h hb z hz).elim

theorem write_eq {k : (device P T).Key} {w : (device P T).Msg}
    (h : (Call.write (P := P) k w) = send p j v) : k = (p,j) ∧ w = (j,v) :=
  Call.write.inj h

theorem submit_eq {k : Tag P} {w : Data P T}
    (h : submit q k w = submit p j v) : q = p ∧ k = j ∧ w = v := by
  obtain ⟨e,g⟩ := Call.post.inj h
  exact ⟨e,(Prod.mk.inj g).1,(Prod.mk.inj g).2⟩

end Wire

end TruthMines.Results.TwoShot
