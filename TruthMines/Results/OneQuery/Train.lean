-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.OneQuery.Teacher

/-!
# The finite learner

The state stores examples that defeated the current list. Once a list
covers, the state stays fixed. Otherwise on a good tape a step removes
at least half the remaining candidates. The examples are real positives
even on bad tapes.
-/

@[expose] public section
namespace TruthMines.Results.OneQuery
noncomputable section

open Classical Finset

namespace Learn

variable {A : Oracle} {X : Shape} {D : Lang (X ⊗ₛ X)} {K : Lang X}

def enter {n : ℕ} (s : El (state X) n) (i : Ix (rounds X) n)
    (w : El (.bit ⊗ₛ X) n) : El (state X) n :=
  fun j => @ite (El (.bit ⊗ₛ X) n) (w.1 ∧ j = i) (Classical.propDecidable _) w (s j)

theorem enter_eq {n} (s : El (state X) n) (i : Ix (rounds X) n)
    (w : El (.bit ⊗ₛ X) n) (h : w.1) : enter s i w i = w :=
  ite_eq_left ⟨h,rfl⟩

theorem enter_ne {n} (s : El (state X) n) (i : Ix (rounds X) n)
    (w : El (.bit ⊗ₛ X) n) {j} (h : j ≠ i) : enter s i w j = s j :=
  ite_eq_right (fun e => h e.2)

theorem enter_skip {n} (s : El (state X) n) (i : Ix (rounds X) n)
    (w : El (.bit ⊗ₛ X) n) (h : ¬w.1) : enter s i w = s :=
  funext fun _ => ite_eq_right (fun e => h e.1)

def clean (K : Lang X) (n : ℕ) (s : El (state X) n) :=
  ∀ i, (s i).1 → K n (s i).2

def emptySlot (X : Shape) (n : ℕ) (s : El (state X) n) (k : ℕ) :=
  ∀ i : Ix (rounds X) n, k ≤ i.val → ¬(s i).1

variable (b : Selector A D) (t : Teacher A K D)

def advance (n) (r : El (tape X) n) (i : Ix (rounds X) n) (s : El (state X) n) :=
  enter s i (t.give n (b.propose n (r,s)))

def train : Map (tape X) (state X) :=
  fun n r => run (blank (state X) n) (advance b t n r)

theorem train_fast (H : TwoToOne A) : Access A _ _ (train b t) := by
  let I := Shape.idx (rounds X)
  let U := tape X ⊗ₛ I ⊗ₛ state X
  let Y := U ⊗ₛ .bit ⊗ₛ X
  let V := Y ⊗ₛ I
  have w : Poly A V (.bit ⊗ₛ X) (fun _ u => u.1.2) := .snd (.fst .arg)
  have z : Poly A V I (fun _ u => u.1.1.2.1) := .fst (.snd (.fst (.fst .arg)))
  have s : Poly A V (state X) (fun _ u => u.1.1.2.2) := .snd (.snd (.fst (.fst .arg)))
  have put : Poly A Y (state X) (fun _ y => enter y.1.2.2 y.1.2.1 y.2) :=
    .vec (.branch (w.fst.both (.eq (.snd .arg) z)) w (s.get (.snd .arg)))
  have f := b.fast.pre (Z := U) (.pair (.fst .arg) (.snd (.snd .arg)))
  have g := (Poly.arg.access.pair H (t.fast.comp H f)).post H put
  exact Access.loop H .zero g

theorem train_clean (n) (r : El (tape X) n) : clean K n (train b t n r) := by
  let a := drive (blank (state X) n) (advance b t n r)
  have inv (k : ℕ) (hk : k ≤ (rounds X).val n) : clean K n (a k) := by
    induction k with
    | zero => exact fun _ e => False.elim e
    | succ k ih =>
      let i : Ix (rounds X) n := ⟨k,hk⟩
      let l := b.propose n (r,a k)
      let w := t.give n l
      have z : a (k+1) = enter (a k) i w := by
        unfold a
        rw [drive,dite_eq_left (show k < _ from hk)]
        rfl
      rw [z]
      intro j
      by_cases h : w.1 ∧ j = i
      · rw [h.2,enter_eq _ _ _ h.1]
        exact fun _ => (t.correct n l h.1).1
      · have e : enter (a k) i w j = a k j := ite_eq_right h
        rw [e]
        exact ih (Nat.le_of_succ_le hk) j
  exact inv _ le_rfl

theorem advance_shrink {n} {r : El (tape X) n} (luck : lucky D n r)
    (i : Ix (rounds X) n) (s : El (state X) n) (fresh : ¬(s i).1)
    (present : (t.give n (b.propose n (r,s))).1) :
    2 * (keep D n (advance b t n r i s)).card ≤ (keep D n s).card := by
  let l := b.propose n (r,s)
  let w := t.give n l
  have sub : keep D n (advance b t n r i s) ⊆ handle D n s w.2 := by
    intro x hx
    have c : fits D n (enter s i w,x) := in_keep.mp hx
    have u (j) : (enter s i w j).1 → D n (x,(enter s i w j).2) := c j
    refine mem_filter.mpr ⟨in_keep.mpr ?_,?_⟩
    · intro j
      by_cases e : j = i
      · subst j
        exact fun h => False.elim (fresh h)
      · have v := u j
        rw [enter_ne _ _ _ e] at v
        exact v
    · have v := u i
      rw [enter_eq _ _ _ present] at v
      exact v present
  have notHeavy : ¬heavy D n s w.2 :=
    fun h => (t.correct n l present).2 (b.hit n r luck s w.2 h)
  have e : handle D n s w.2 ⊆ keep D n s := filter_subset _ _
  have u := card_le_card sub
  have v := card_le_card e
  unfold heavy at notHeavy
  omega

theorem train_wins {n} {r : El (tape X) n} (luck : lucky D n r) :
    ¬project (counter K D) n (b.propose n (r,train b t n r)) ∨
      ¬∃ x, fits D n (train b t n r,x) := by
  let m := X.width.val n
  let a := drive (blank (state X) n) (advance b t n r)
  let lost := fun k => project (counter K D) n (b.propose n (r,a k))
  have inv (k) (hk : k ≤ (rounds X).val n) :
      emptySlot X n (a k) k ∧
      (lost k → 2^k * (keep D n (a k)).card ≤ 2^m) := by
    induction k with
    | zero =>
      refine ⟨fun _ _ h => h,fun _ => ?_⟩
      rw [pow_zero,one_mul]
      exact (card_le_univ _).trans (card_limit X n)
    | succ k ih =>
      obtain ⟨u,v⟩ := ih (Nat.le_of_succ_le hk)
      let i : Ix (rounds X) n := ⟨k,hk⟩
      let l := b.propose n (r,a k)
      let w := t.give n l
      have z : a (k+1) = advance b t n r i (a k) := by
        unfold a
        rw [drive,dite_eq_left (show k < _ from hk)]
      constructor
      · intro j hj
        have ne : j ≠ i := by intro h; subst j; change k+1 ≤ k at hj; omega
        rw [z,advance,enter_ne _ _ _ ne]
        exact u j (by omega)
      · intro now
        have rep : w.1 := by
          by_contra skip
          have eq : a (k+1) = a k := z.trans (enter_skip _ _ _ skip)
          unfold lost at now
          rw [eq] at now
          exact skip ((t.reports n l).mpr now)
        have shrink := advance_shrink b t luck i (a k) (u i le_rfl) rep
        rw [z,pow_succ,mul_assoc]
        exact (Nat.mul_le_mul_left _ shrink).trans (v ((t.reports n l).mp rep))
  refine or_iff_not_imp_left.mpr ?_
  intro hit
  have h := (inv _ le_rfl).2 (not_not.mp hit)
  rintro ⟨x,hx⟩
  have pos : 0 < (keep D n (train b t n r)).card := card_pos.mpr ⟨x,in_keep.mpr hx⟩
  have le : 2^(m+1) ≤ 2^m :=
    (Nat.le_mul_of_pos_right _ pos).trans h
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self m)).not_ge le

end Learn

end
end TruthMines.Results.OneQuery
