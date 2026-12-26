module

public import TruthMines.Results.CycleLibrary.Guesses

/-!
# Restricting to a private set of observers
-/

@[expose] public noncomputable section

namespace TruthMines.Results.CycleLibrary

open scoped Classical
open Finset Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems SubConsensus
open Core.Distributed.SharedMemory.Config

variable {I R V D E : Type} {S : Set ℕ} {x y : Run Reader S I R V D} {i : I} {p q : Reader}
  {A : Finset Reader} {F : Reader → D → E} {t : Pt → E} {v : E} {m : ℕ} {U : Set Pt}
  {c : Book} {s : Trials} {a r : Pt} {j d u : Hue} {k w : Keys} {g : Bool}

def Observes (x : Run Reader S I R V D) (A : Finset Reader) (F : Reader → D → E) (v : E) :=
  ∀ l, Only A l → ∀ p ∈ A, ∀ h, (x.run l).pc p = .done h → F p h = v

theorem Observes.step (h : Observes x A F v) (hp : p ∈ A) : Observes (x.move p) A F v :=
  fun l hl => h (p::l) (hl.cons hp)

theorem Observes.copy {B : Finset Reader} (h : Observes x A F v) (sub : B ⊆ A)
    (hm : x.mem = y.mem) (he : ∀ p ∈ B, x.pc p = y.pc p) : Observes y B F v := by
  intro l hl
  induction l generalizing x y with
  | nil => exact fun p hp d hd => h [] (.nil _) p (sub hp) d ((he _ hp).trans hd)
  | cons p l ih =>
    have hp := hl p (by simp)
    have h' := he p hp
    refine ih (h.step (sub hp)) ?_ ?_ (fun j hj => hl j (by simp [hj]))
    · cases e : x.pc p with
      | done => rwa [frozen e,frozen (h'.symm.trans e)]
      | ask => rw [moved e,moved (h'.symm.trans e),hm]
    · intro q hq
      by_cases e : q = p
      · subst q
        cases e : x.pc p with
        | done => rwa [frozen e,frozen (h'.symm.trans e)]
        | ask => rw [moved e,moved (h'.symm.trans e),hm]; simp
      · rw [other e,other e,he _ hq]

theorem Observes.unique {v' : E} (h : Observes x A F v) (h' : Observes x A F v')
    (hp : p ∈ A) (hx : (x.pc p).Short m) : v = v' := by
  obtain ⟨d,hd⟩ := solo x p hx
  have hl : Only A (List.replicate m p) := by
    intro q hq; obtain rfl : q = p := (List.mem_replicate.mp hq).2; exact hp
  exact (h _ hl p hp d hd).symm.trans (h' _ hl p hp d hd)

def missing (c : Book) := univ.filter (fun r => ¬Reserved c r)

theorem missing_drop {z : Tag} (h : ¬ Reserved c p) :
    (missing (insert (p,z) c)).card < (missing c).card := by
  apply card_lt_card
  constructor
  · intro j hj; simp [missing] at *; tauto
  · intro hn
    have := hn (x := p) (by simp [missing,h])
    simp [missing] at this

structure Focus (x : Run Reader S I R V D) (i : I) (c : Book) (s : Trials)
    (k : Keys) (a : Pt) (U : Set Pt) (A : Finset Reader) (F : Reader → D → E) (t : Pt → E) :
    Prop where
  denied : ∀ r, r ≠ a → Denied s k r
  spare : (missing c).card < A.card
  forces : ∀ l ∈ U, ∀ w, Agrees s k w → w a = k a →
    Observes (live x i ⟨l,w⟩ c s) A F (t l)

def CanUse (s : Trials) (a : Pt) (d : Hue) :=
  ∀ j e g, ((a,j),e,g) ∈ s → e = d

def Equivalent (s : Trials) (a : Pt) (u d : Hue) (l v : Pt) :=
  CanUse s a d → face (some a) u d l = face (some a) u d v

theorem reply {l v : Pt} (h : Color S c a u) (he : Equivalent s a u d l v) (hw : w a = k a)
    (j : Hue) (g : Bool) : answer S ⟨l,w⟩ c s a j d g = answer S ⟨v,k⟩ c s a j d g := by
  simp only [answer,hw]
  split
  next ok =>
    rw [h _ (Set.Subset.refl _) ok.1 _ ok.2.1,he (fun i e b hb => (ok.2.2.2 i e b hb).1)]
  · rfl

end TruthMines.Results.CycleLibrary
