-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.OneQuery.Isolation
public import TruthMines.Results.OneQuery.Loop

/-!
# One tape for all possible histories

A training state is a polynomial list of examples. There are at most
exponentially many state-input pairs in the width. A union bound over
these pairs lets the learner reuse the entire random tape at each step.
-/

@[expose] public section
namespace TruthMines.Results.OneQuery
noncomputable section

open Classical Finset Sampling

namespace Learn

def two := Bound.one + Bound.one
def four := two + two
def sixteen := four * four
def rounds (X : Shape) := X.width + Bound.one
def levels (X : Shape) := X.width + two
def state (X : Shape) := Shape.vec (rounds X) (.bit ⊗ₛ X)
def tries (X : Shape) := sixteen * ((state X ⊗ₛ X).width + four)
def matrix (X : Shape) := Shape.vec (levels X) (bits X.width ⊗ₛ bits X.width)
def tape (X : Shape) := Shape.vec (tries X) (matrix X)
def slate (X : Shape) := Shape.vec (tries X) (.vec (levels X) X)

theorem fair (X : Shape) : Fair (tape X) :=
  .array (.array (.pair (.tape _) (.tape _)))

variable {A : Oracle} {X Y : Shape} {p : Bound}

/-- Consistency with all examples stored in a state. -/
def fits (D : Lang (X ⊗ₛ X)) : Lang (state X ⊗ₛ X) :=
  fun n t => ∀ i : Ix (rounds X) n, (t.1 i).1 → D n (t.2,(t.1 i).2)

/-- A positive search on the proposed candidate list. -/
def found (D : Lang (X ⊗ₛ X)) : Lang (slate X ⊗ₛ X) :=
  fun n t => ∃ i : Ix (tries X) n, ∃ j : Ix (levels X) n, D n (t.1 i j,t.2)

theorem fits_poly {D : Lang (X ⊗ₛ X)} (h : P A _ D) : P A _ (fits D) := by
  let U := (state X ⊗ₛ X) ⊗ₛ .idx (rounds X)
  have a : Poly A U (.bit ⊗ₛ X) (fun _ t => t.1.1 t.2) :=
    .get (.fst (.fst .arg)) (.snd .arg)
  exact .all (a.fst.imp (h.comp (.pair (.snd (.fst .arg)) a.snd)))

theorem found_poly {D : Lang (X ⊗ₛ X)} (h : P A _ D) : P A _ (found D) :=
  .any (.any (h.comp (.pair (.get (.get (.fst (.fst (.fst .arg)))
    (.snd (.fst .arg))) (.snd .arg)) (.snd (.fst (.fst .arg))))))

theorem pass_poly {x : Map Y (bits X.width)} {i : Map Y (.idx (levels X))}
    {r : Map Y (matrix X)} (hx : Poly A Y (bits X.width) x)
    (hi : Poly A Y (.idx (levels X)) i) (hr : Poly A Y (matrix X) r) :
    P A Y (fun n t => pass (m := X.width.val n) (k := (levels X).val n)
      (x n t) (i n t) (r n t)) := by
  let U := Y ⊗ₛ .idx (levels X)
  let V := U ⊗ₛ .idx X.width ⊗ₛ .bit
  have a : Poly A U (bits X.width ⊗ₛ bits X.width) (fun n t => r n t.1 t.2) :=
    .get hr.lift (.snd .arg)
  have j : Poly A V (.idx X.width) (fun _ t => t.2.1) := .fst (.snd .arg)
  have f := (hx.lift.lift.get j).branch (a.fst.lift.get j) (a.snd.lift.get j)
  have g : P A U (fun n t => toss (m := X.width.val n) (x n t.1) (r n t.1 t.2)) :=
    .loop (.lit False) (.iff (.snd (.snd .arg)) f.neg)
  exact .all ((hi.lift.lt (.snd .arg)).neg.imp g)

def keep (D : Lang (X ⊗ₛ X)) (n : ℕ) (s : El (state X) n) :=
  pool (fun x => fits D n (s,x))

def handle (D : Lang (X ⊗ₛ X)) (n : ℕ) (s : El (state X) n) (x : El X n) :=
  (keep D n s).filter (fun c => D n (c,x))

@[simp] theorem in_keep {D : Lang (X ⊗ₛ X)} {n} {s : El (state X) n} {x : El X n} :
    x ∈ keep D n s ↔ fits D n (s,x) := by simp [keep,pool]

def heavy (D : Lang (X ⊗ₛ X)) (n : ℕ) (s : El (state X) n) (x : El X n) :=
  0 < (keep D n s).card ∧ (keep D n s).card ≤ 2 * (handle D n s x).card

def helps (D : Lang (X ⊗ₛ X)) (n : ℕ) (u : El (state X ⊗ₛ X) n)
    (r : Matrix (X.width.val n)) :=
  heavy D n u.1 u.2 → isolated (pack X n) (keep D n u.1) (handle D n u.1 u.2) r

theorem helps_often (D : Lang (X ⊗ₛ X)) (n) (u : El (state X ⊗ₛ X) n) :
    Fintype.card (Matrix (X.width.val n)) ≤ 16 * Count (helps D n u) := by
  by_cases h : heavy D n u.1 u.2
  · have size : (keep D n u.1).card ≤ 2^X.width.val n :=
      (card_le_univ _).trans (card_limit X n)
    have inj := Function.LeftInverse.injective (unpack_pack X n)
    have z := isolate (X.width.pos n) (pack X n) inj
      (filter_subset (fun c => D n (c,u.2)) (keep D n u.1)) h.1 size h.2
    exact z.trans (Nat.mul_le_mul_left _ (Count.mono (fun _ y _ => y)))
  · have e : helps D n u = fun _ => True := by ext; simp [helps,h]
    rw [e,Count.total]
    omega

/-- A single sample table is good against every possible sequence of examples. -/
def lucky (D : Lang (X ⊗ₛ X)) (n : ℕ) (r : El (tape X) n) :=
  ∀ u : El (state X ⊗ₛ X) n, ∃ i : Ix (tries X) n, helps D n u (r i)

theorem unlucky (D : Lang (X ⊗ₛ X)) (n) : Rare 16 (fun r => ¬lucky D n r) := by
  have h := simultaneous (k := (tries X).val n) rfl
    (helps D n) (card_limit (state X ⊗ₛ X) n) (helps_often D n)
  exact h.mono fun _ bad => by simpa [lucky] using bad

end Learn

end
end TruthMines.Results.OneQuery
