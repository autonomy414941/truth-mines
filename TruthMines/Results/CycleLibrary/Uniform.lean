module

public import TruthMines.Results.CycleLibrary.Marks

/-!
# Uniqueness after one answer and after a last split
-/

@[expose] public noncomputable section

namespace TruthMines.Results.CycleLibrary

open scoped Classical
open Finset Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems SubConsensus
open Core.Distributed.SharedMemory.Config

variable {P I R V D E : Type} {S : Set ℕ} {x y : Run P S I R V D} {i j : I}
  {p q : P} {k m : ℕ} {A W : Finset P} {z z' : Page}
variable {F : P → D → E} {t u : E}

def Emits (x : Run P S I R V D) (W : Finset P) (F : P → D → E) (t : E) :=
  ∀ l p, p ∈ W → ∀ d, (x.run l).pc p = .done d → F p d = t

theorem Emits.next (h : Emits x W F t) (p : P) : Emits (x.move p) W F t :=
  fun l => h (p::l)

theorem Emits.run (h : Emits x W F t) (l : List P) : Emits (x.run l) W F t :=
  fun r p hp d e => h (l++r) p hp d (by rwa [run_append])

theorem Emits.dist (h : Emits x W F t) (b : Emits y W F u) (ne : t ≠ u) (A : Finset P) :
    Dist A W x y := fun l r _ _ p hp d hd he => ne ((h l p hp d hd).symm.trans (b r p hp d he))

theorem Emits.unique (h : Emits x W F t) (b : Emits x W F u) (hx : x.Bound k)
    (hp : p ∈ W) : t = u := by
  obtain ⟨d,e⟩ := solo x p (hx p)
  exact (h _ p hp d e).symm.trans (b _ p hp d e)

theorem Emits.align (h : Emits x W F t) (b : Emits y W F u) (hx : x.Bound k)
    (hp : p ∈ W) (hm : x.mem = y.mem) (he : x.pc p = y.pc p) : t = u := by
  by_contra ne
  exact (h.dist b ne {p}).same hp (mem_singleton_self _) (hx p) hm he

def Started (x : Run P S I R V D) := ∃ p d, x.pc p = .done d

theorem uniform [Fintype P] (big : n < Fintype.card P) (hw : 3 < W.card)
    (hx : x.Bound k) (start : ∀ l, Started (x.run l) → ∃ t, Emits (x.run l) W F t) :
    ∃ t, Emits x W F t := by
  obtain ⟨l,hl⟩ := budget hx
  clear hx
  induction l using Nat.strong_induction_on generalizing x with
  | h l ih =>
    by_cases h : Started x
    · exact start [] h
    have active (p : P) : ∃ c f, x.pc p = .ask c f := by
      cases e : x.pc p with
      | done d => exact (h ⟨_,_,e⟩).elim
      | ask => exact ⟨_,_,rfl⟩
    have child (p : P) : ∃ t, Emits (x.move p) W F t := by
      obtain ⟨c,f,e⟩ := active p
      obtain ⟨j,hj,b⟩ := hl.step e
      exact ih j hj (fun r => start (p::r)) b
    choose t ht using child
    obtain ⟨p,hp⟩ := card_pos.mp (lt_trans (by decide : 0 < 3) hw)
    have eq (q : P) : t q = t p := by
      by_contra hn
      have fork : Fork univ W x t := ⟨⟨subset_univ _,hw⟩,fun j _ => active j,
        fun _ _ _ _ _ _ => mem_univ _,⟨q,mem_univ _,p,mem_univ _,hn⟩,
        fun i _ j _ e => (ht i).dist (ht j) e _⟩
      exact (not_le.mpr big) (by simpa only [card_univ] using fork.small hl.bound)
    refine ⟨t p,?_⟩
    rintro (_|⟨q,r⟩) i hi d hd
    · exact (h ⟨i,d,hd⟩).elim
    · exact (ht q r i hi _ hd).trans (eq q)

theorem no_consensus [Fintype P] (big : n < Fintype.card P) {H : Type}
    (M : System P (kit S I R V) H Bool) (h : M.Solves) : False := by
  have large : 3 < Fintype.card P := lt_trans (lt_trans (by decide) plenty) big
  have : Nontrivial P := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨_,u⟩ := h.compile
  obtain ⟨y,k,t,hy,b⟩ := critical u
  obtain ⟨p,hp⟩ := b.onto false
  obtain ⟨q,hq⟩ := b.onto true
  have fork : Fork univ univ y t := by
    refine ⟨⟨Subset.rfl,by rw [card_univ]; exact large⟩,fun j _ => b.active j,
      fun _ _ _ _ _ _ => mem_univ _,⟨p,mem_univ _,q,mem_univ _,by rw [hp,hq]; decide⟩,?_⟩
    exact fun i _ j _ ne l r _ _ a _ d hd he =>
      ne ((b.fixed i d ⟨l,a,hd⟩).symm.trans (b.fixed j d ⟨r,a,he⟩))
  exact not_le.mpr big (by simpa only [card_univ] using fork.small hy.bound)

end TruthMines.Results.CycleLibrary
