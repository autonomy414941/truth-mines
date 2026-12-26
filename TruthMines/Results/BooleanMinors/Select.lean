module

public import TruthMines.Results.BooleanMinors.Stage

@[expose] public noncomputable section

namespace TruthMines.Results.BooleanMinors

variable {I : Type} {d b k : ℕ} {f : Op I}

theorem unused (y : Tree b (k+1) → Bit) (hy : (supp y).card < b) :
    ∃ i : Fin b, ∀ j : Tree b k, y (some (i,j)) = 0 := by
  classical
  by_contra! h
  choose j hj using h
  have he : Fintype.card (Fin b) ≤ (supp y).card := by
    rw [← Finset.card_univ]
    refine Finset.card_le_card_of_injOn (fun i => (some (i,j i) : Tree b (k+1))) ?_ ?_
    · intro i _; exact (mem_supp _ _).mpr (hj i)
    intro i _ i' _ hh
    exact (Prod.mk.inj (Option.some.inj hh)).1
  simp at he
  omega

def slot (i : Fin b) (x : Tree b (k+1)) : Option (Tree b k) :=
  match (x : Option (Fin b × Tree b k)) with
  | none => none
  | some (l,j) => if i = l then some j else none

theorem down (p : I → Option (Tree b (k+1))) (i : Fin b) (x : Tree b k → Bit) (t : Bit) :
    put (fun u => (p u).bind (slot i)) x t = put p (branch i x t) t := by
  ext u; unfold put
  change ((p u).bind (slot i)).elim t x = (p u).elim t (branch i x t)
  cases p u with
  | none => rfl
  | some v =>
    change Option (Fin b × Tree b k) at v
    rcases v with _|⟨l,j⟩
    · rfl
    change (if i = l then some j else none).elim t x = if i = l then x j else t
    split <;> rfl

theorem Stage.advance (s : Stage f b) (hd : Low (d+1) f)
    (hp : 0 < s.height) (hc : 1 + s.past.card * (d+1) < b) :
    ∃ r t, s.Next r t := by
  classical
  obtain ⟨h,p,hit,S⟩ := s
  cases h with
  | zero => exact (Nat.not_lt_zero _ hp).elim
  | succ k =>
    let s : Stage f b := ⟨k+1,p,hit,S⟩
    obtain ⟨y,hy,hs⟩ := s.pulse_exists hd
    change Tree b (k+1) → Bit at y
    obtain ⟨i,hi⟩ := unused y (hs.trans_lt hc)
    let q := fun u => (p u).bind (slot i)
    have hq : Hit f b k q := by
      obtain ⟨g,hg,hg'⟩ := hit
      obtain ⟨v,hv,hv'⟩ := hg i
      exact ⟨v,hv,fun x t => by unfold q; rw [down,hg',hv']⟩
    let r := put p y 0
    let t : Stage f b := ⟨k,q,hq,s.extend r⟩
    refine ⟨r,t,rfl,rfl,?_,⟨y,rfl⟩,?_,hy⟩
    · intro x hx
      obtain ⟨w,rfl⟩ := hx
      exact ⟨branch i w 0,(down p i w 0).symm⟩
    intro x hx u hu
    obtain ⟨w,rfl⟩ := hx
    change put q w 0 u ≠ 0 at hu
    unfold q at hu
    rw [down] at hu
    unfold r put at *
    cases he : p u with
    | none => rfl
    | some v =>
      rw [he] at hu
      change Option (Fin b × Tree b k) at v
      rcases v with _|⟨l,j⟩
      · exact (hu rfl).elim
      by_cases a : i = l
      · subst l; exact hi j
      · change (if i = l then w j else 0) ≠ 0 at hu
        simp [a] at hu

end TruthMines.Results.BooleanMinors
