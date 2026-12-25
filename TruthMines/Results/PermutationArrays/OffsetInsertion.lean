module

public import TruthMines.Results.PermutationArrays.ScaledDifferences
public import TruthMines.Results.PermutationArrays.Parallel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Simultaneously inserting several symbols in affine permutations

A candidate consists of a slope block, a translation and two indices per
new symbol. The first index selects a position, the second a value.
Independent scalings give the two kinds of columns. A common offset
vector translates the value columns onto their prescribed affine lines.

Separation is imposed only on the differences from each retained candidate.
No assumption on the difference set of a whole block is needed.
-/

@[expose] public section

open Function Sum Fintype

namespace TruthMines.Results.PermutationArrays.OffsetInsertion

variable {E : Type*} [Field E] {b k r : ℕ}

/-- The two columns for a symbol specify its position and displaced value. -/
abbrev Column (r : ℕ) := Fin r ⊕ Fin r

abbrev Candidate (E : Type*) (b k r : ℕ) := Fin b × E × (Column r → Fin k)

/-- Each block has a distinct slope and k labels used only in that block. -/
structure Blocks (E : Type*) [Field E] (b k : ℕ) where
  slope : Fin b ↪ Eˣ
  label : Fin b × Fin k ↪ Eˣ

namespace Blocks

variable (B : Blocks E b k) (w : Column r → Eˣ) (z : Candidate E b k r)

def line (x : E) := (B.slope z.1).val * x + z.2.1

def raw (c : Column r) := (w c).val * (B.label (z.1, z.2.2 c)).val

def pos (j : Fin r) := B.raw w z (inl j)

/-- Offsets required to put the chosen values on the line. -/
def offset (j : Fin r) := B.line z (B.pos w z j) - B.raw w z (inr j)

def coeff (c : Column r) : E := Sum.elim (fun _ => (B.slope z.1).val) (fun _ => 1) c

def weighted (c : Column r) : E := B.coeff z c * B.raw w z c

/-- Include both signs for comparing a position to a value, and zero as
a possible endpoint to detect repeated insertion positions within a row. -/
def diff (c : Column r) (u : Bool × Option (Fin k)) : E :=
  let v := (B.label (z.1, z.2.2 c)).val - u.2.elim 0 (fun x => (B.label (z.1, x)).val)
  if u.1 then -(B.coeff z c * v) else B.coeff z c * v

theorem distinct (clean : DisjointDifferences w (B.diff z)) : Injective (B.pos w z) := by
  intro i j eq
  by_contra ne
  have cmp : (w (inl i)).val * B.diff z (inl i) (false, none) =
      (w (inl j)).val * B.diff z (inl j) (false, none) := by
    simpa [pos, raw, diff, coeff, mul_left_comm] using
      congrArg (fun x => (B.slope z.1).val * x) eq
  have hz := clean (inl_injective.ne ne) _ _ cmp
  simp [diff, coeff] at hz

variable {w z} {t : Candidate E b k r}

private lemma recover {c : Column r} (eq : B.raw w z c = B.raw w t c) :
    z.1 = t.1 ∧ z.2.2 c = t.2.2 c :=
  Prod.ext_iff.mp (B.label.injective (Units.ext (mul_left_cancel₀ (w c).ne_zero eq)))

private lemma val_recover (off : B.offset w z = B.offset w t) {j : Fin r}
    (h : B.line z (B.pos w z j) = B.line t (B.pos w t j)) :
    B.raw w z (inr j) = B.raw w t (inr j) := by
  have e := congrFun off j
  unfold offset at e
  rw [h] at e
  exact sub_right_injective e

private lemma recover_weighted (same : z.1 = t.1) {c : Column r}
    (h : B.weighted w z c = B.weighted w t c) : z.2.2 c = t.2.2 c := by
  have nz : B.coeff t c ≠ 0 := by cases c <;> simp [coeff]
  have ce : B.coeff z c = B.coeff t c := by simp [coeff, same]
  rw [weighted, weighted, ce] at h
  exact (B.recover (mul_left_cancel₀ nz h)).2

/-- Compare two changes in weighted coordinates, allowing a sign reversal. -/
private lemma change_zero (clean : DisjointDifferences w (B.diff z)) (same : z.1 = t.1)
    {c d : Column r} (ne : c ≠ d)
    (eq : B.weighted w z c - B.weighted w t c = B.weighted w z d - B.weighted w t d ∨
          B.weighted w z c - B.weighted w t c = -(B.weighted w z d - B.weighted w t d)) :
    B.weighted w z c = B.weighted w t c := by
  have delta (j : Column r) :
      (w j).val * B.diff z j (false, some (t.2.2 j)) =
        B.weighted w z j - B.weighted w t j := by
    simp only [diff, weighted, raw, coeff, same, Option.elim_some, Bool.false_eq_true, ↓reduceIte]
    ring
  have zero : B.diff z c (false, some (t.2.2 c)) = 0 := by
    rcases eq with eq | eq
    · exact clean ne _ (false, some (t.2.2 d)) (by rw [delta, delta, eq])
    · apply clean ne _ (true, some (t.2.2 d))
      rw [delta, eq, ← delta]
      simp [diff]
  exact sub_eq_zero.mp (by rw [← delta, zero, mul_zero])

private lemma balance (same : z.1 = t.1) (off : B.offset w z = B.offset w t) (j : Fin r) :
    B.weighted w z (inl j) - B.weighted w t (inl j) + (z.2.1 - t.2.1) =
      B.weighted w z (inr j) - B.weighted w t (inr j) := by
  have eq := congrFun off j
  simp only [weighted, coeff, offset, line, pos, same, elim_inl, elim_inr, one_mul] at eq ⊢
  linear_combination eq

private lemma shift_ne (clean : DisjointDifferences w (B.diff z)) (same : z.1 = t.1)
    (off : B.offset w z = B.offset w t) (ne : z ≠ t) : z.2.1 ≠ t.2.1 := by
  intro eq
  apply ne
  refine Prod.ext same (Prod.ext eq (funext fun c => ?_))
  have delta (j) := B.balance same off j
  simp only [eq, sub_self, add_zero] at delta
  cases c with
  | inl j => exact B.recover_weighted same (B.change_zero clean same (inl_ne_inr) (.inl (delta j)))
  | inr j => exact B.recover_weighted same (B.change_zero clean same (inr_ne_inl) (.inl (delta j).symm))

private lemma pos_eq (same : z.1 = t.1) {j : Fin r}
    (h : B.pos w z j = B.pos w t j) :
    B.weighted w z (inl j) = B.weighted w t (inl j) := by
  simp only [weighted, coeff, elim_inl, same]
  rw [show B.raw w z (inl j) = B.raw w t (inl j) from h]

private lemma val_eq (off : B.offset w z = B.offset w t) {j : Fin r}
    (h : B.line z (B.pos w z j) = B.line t (B.pos w t j)) :
    B.weighted w z (inr j) = B.weighted w t (inr j) := by
  simp only [weighted, coeff, elim_inr, B.val_recover off h]

noncomputable def row (w : Column r → Eˣ) (z : Candidate E b k r) :=
  insertAll (B.line z) (B.pos w z)

theorem apart (clean : DisjointDifferences w (B.diff z)) (off : B.offset w z = B.offset w t)
    (ne : z ≠ t) : AtMostOne (B.row w z) (B.row w t) := by
  by_cases same : z.1 = t.1
  · have nz := sub_ne_zero.mpr (B.shift_ne clean same off ne)
    have active {i : Column r} (h : B.weighted w z i - B.weighted w t i = z.2.1 - t.2.1)
        {j : Column r} (h' : B.weighted w z j - B.weighted w t j = z.2.1 - t.2.1) : i = j := by
      by_contra hij
      exact nz (h.symm.trans (sub_eq_zero.mpr (B.change_zero clean same hij (.inl (h.trans h'.symm)))))
    have atPos {i} (h : B.pos w z i = B.pos w t i) :
        B.weighted w z (inr i) - B.weighted w t (inr i) = z.2.1 - t.2.1 := by
      simpa only [B.pos_eq same h, sub_self, zero_add] using (B.balance same off i).symm
    have atVal {i} (h : B.line z (B.pos w z i) = B.line t (B.pos w t i)) :
        B.weighted w z (inl i) - B.weighted w t (inl i) = -(z.2.1 - t.2.1) := by
      apply eq_neg_of_add_eq_zero_left
      rw [B.balance same off, B.val_eq off h, sub_self]
    apply insertAll_within
    · intro x h
      rw [line, line, same] at h
      exact nz (sub_eq_zero.mpr (add_left_cancel h))
    · exact fun _ _ h h' => inr.inj (active (atPos h) (atPos h'))
    · intro i j h h'
      by_contra ne'
      have e := B.change_zero clean same (inl_injective.ne ne') (.inl ((atVal h).trans (atVal h').symm))
      exact neg_ne_zero.mpr nz ((atVal h).symm.trans (sub_eq_zero.mpr e))
    · intro i j h h'
      have e := B.change_zero clean same inr_ne_inl (.inr (by rw [atPos h, atVal h', neg_neg]))
      exact nz ((atPos h).symm.trans (sub_eq_zero.mpr e))
  · refine insertAll_between (affine_apart (fun h => same (B.slope.injective (Units.ext h))) _ _) ?_ ?_
    · exact fun _ h => same (B.recover h).1
    · exact fun _ h => same (B.recover (B.val_recover off h)).1

/-- All the surviving rows in one fiber form a parallel insertion scheme. -/
theorem scheme {y : Fin r → E} {S : Finset (Candidate E b k r)}
    (h : ∀ z ∈ S, DisjointDifferences w (B.diff z) ∧ B.offset w z = y) :
    Nonempty (ParallelInsertion E (Fin b) S r) := by
  have off (x t : S) : B.offset w x.val = B.offset w t.val :=
    (h x.val x.property).2.trans (h t.val t.property).2.symm
  have clean (x : S) := (h x.val x.property).1
  refine ⟨{
    block := fun x => x.val.1
    base := fun i t => (B.slope i).val * t
    perm := fun i _ _ eq => mul_left_cancel₀ (B.slope i).ne_zero eq
    shift := fun x => x.val.2.1
    unique := fun x t same eq => Subtype.ext (by
      by_contra ne
      exact B.shift_ne (clean x) same (off x t) ne eq)
    pos := fun x => B.pos w x.val
    distinct := fun x => B.distinct w x.val (clean x)
    separate_pos := fun _ _ _ eq => (B.recover eq).1
    separate_val := fun x t _ eq => (B.recover (B.val_recover (off x t) eq)).1
    distance := fun x t ne => B.apart (clean x) (off x t) (mt Subtype.ext ne)
  }⟩

end Blocks

end TruthMines.Results.PermutationArrays.OffsetInsertion
