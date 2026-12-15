module

public import TruthMines.SampleCompression.Balance
import TruthMines.SampleCompression.Separation
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.Ring.Int

/-!
# A stationary obstruction to the coloring criterion

The encoder can maintain a finite state with a visible set of records.
Given a challenge, it may move to any prescribed multiset of new states
for the same input. A multiset describes rational transition probabilities
by listing destinations with repetition.

If no coloring works, *every* such update rule admits a nonzero circulation.
At each visible set, the challenges in this circulation are balanced. This
does not assert independence of the input, the visible set or the challenges.
The proof separates the balance and flow equations simultaneously. In the
absence of a circulation, a minimum-potential state for each input gives a
successful color.
-/

@[expose] public section

namespace TruthMines.SampleCompression

open Finset
open scoped Classical

variable {X ι : Type*} {H : Set (X → Bool)} {k t : ℕ}

/-- Only `view` will be transmitted. The state may also carry information
about the entire input that the decoder never sees. -/
structure Update (X ι : Type*) where
  input : ι → Sample X
  view : ι → Sample X
  next : ι → Sample X → Multiset ι

namespace Update

variable (R : Update X ι)

def Valid (H : Set (X → Bool)) (k : ℕ) (i : ι) : Prop :=
  Realizable H (R.input i) ∧ R.view i ⊆ R.input i ∧ (R.view i).card ≤ k

def Legal (H : Set (X → Bool)) (k t : ℕ) (r : ι × Sample X) : Prop :=
  R.Valid H k r.1 ∧ r.2 ⊆ R.input r.1 \ R.view r.1 ∧ r.2.card = t

/-- Every realizable input is represented. Moves preserve the input and
the legality of the visible records. -/
def Admissible (H : Set (X → Bool)) (k t : ℕ) : Prop :=
  (∀ S, Realizable H S → ∃ i, R.Valid H k i ∧ R.input i = S) ∧
  ∀ r, R.Legal H k t r → ∀ j ∈ R.next r.1 r.2,
    R.Valid H k j ∧ R.input j = R.input r.1

def sources (r : ι × Sample X) : Multiset ι :=
  Multiset.replicate (R.next r.1 r.2).card r.1

noncomputable def challenges (M : Multiset (ι × Sample X)) (U : Sample X) : Multiset (Sample X) :=
  (M.filter fun r => R.view r.1 = U).map Prod.snd

/-- Flow is conserved at each state. Balance is required after pooling
all states with the same visible records. -/
def Circulation (H : Set (X → Bool)) (k t : ℕ) (M : Multiset (ι × Sample X)) : Prop :=
  M ≠ 0 ∧ (∀ r ∈ M, R.Legal H k t r) ∧
  M.bind R.sources = M.bind (fun r => R.next r.1 r.2) ∧
  ∀ U, Balanced (R.challenges M U)

private abbrev Column (X ι : Type*) := (Sample X × (X → Bool)) ⊕ ι

private noncomputable def row (r : ι × Sample X) : Column X ι → ℤ
  | .inl (U, h) => if R.view r.1 = U then centered r.2 h else 0
  | .inr i => ((R.sources r).count i : ℤ) - (R.next r.1 r.2).count i

private theorem score_eq (M : Multiset (ι × Sample X)) (U : Sample X) (h : X → Bool) :
    (M.map fun r => R.row r (.inl (U, h))).sum =
      ((R.challenges M U).map fun B => centered B h).sum := by
  induction M using Multiset.induction_on with
  | empty => simp [challenges]
  | cons r M ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih]
    by_cases hr : R.view r.1 = U <;> simp [challenges, row, hr]

private theorem flow_eq (M : Multiset (ι × Sample X)) (i : ι) :
    (M.map fun r => R.row r (.inr i)).sum =
      ((M.bind R.sources).count i : ℤ) - (M.bind fun r => R.next r.1 r.2).count i := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons r M ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih]
    simp only [row, Multiset.cons_bind, Multiset.count_add, Nat.cast_add]
    omega

variable [Fintype X] [Fintype ι]

private theorem count_sum (f : ι → ℤ) (m : Multiset ι) :
    ∑ i, f i * (m.count i : ℤ) = (m.map f).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons i m ih =>
    simp [Multiset.count_cons, mul_add, sum_add_distrib, ih, add_comm]

private theorem dot_eq (w : Column X ι → ℤ) (r : ι × Sample X) :
    ∑ j, w j * R.row r j =
      (∑ h, w (.inl (R.view r.1, h)) * centered r.2 h) +
      ((R.sources r).map (fun i => w (.inr i))).sum -
      ((R.next r.1 r.2).map (fun i => w (.inr i))).sum := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, add_sub_assoc]
  simp only [row, mul_sub, sum_sub_distrib, count_sum (fun i => w (.inr i))]
  simp [mul_ite, sum_ite_irrel]

/-- Every admissible rule on a finite table has a stationary obstruction
if the table lacks a coloring avoiding balanced challenges. -/
theorem exists_circulation (ok : R.Admissible H k t) (bad : ¬ AvoidsBalance H k t) :
    ∃ M, R.Circulation H k t M := by
  by_contra fail
  let D := univ.filter (R.Legal H k t)
  have no (M : Multiset (ι × Sample X)) (ne : M ≠ 0) (hm : ∀ r ∈ M, r ∈ D) :
      ∃ j ∈ univ, (M.map fun r => R.row r j).sum ≠ 0 := by
    by_contra h
    have hz (j) : (M.map fun r => R.row r j).sum = 0 := by
      by_contra hne
      exact h ⟨j, mem_univ _, hne⟩
    refine fail ⟨M, ne, fun r hr => (mem_filter.mp (hm r hr)).2, ?_, ?_⟩
    · apply Multiset.ext.mpr
      intro i
      have eq := hz (.inr i)
      rw [R.flow_eq] at eq
      omega
    · intro U h
      rw [← R.score_eq]
      exact hz _
  obtain ⟨w, hw⟩ := separate_rows univ D R.row no
  let g (i) := w (.inr i)
  let fiber (S : Sample X) := univ.filter fun i => R.Valid H k i ∧ R.input i = S
  have pick (S : Sample X) : ∃ U, Realizable H S → U ⊆ S ∧ U.card ≤ k ∧
      ∀ B : Sample X, B ⊆ S \ U → B.card = t →
        0 < ∑ h, w (.inl (U, h)) * centered B h := by
    by_cases hs : Realizable H S
    · obtain ⟨a, ha⟩ := ok.1 _ hs
      obtain ⟨i, hi, least⟩ := exists_min_image (fiber S) g
        ⟨a, mem_filter.mpr ⟨mem_univ _, ha⟩⟩
      obtain ⟨vi, rfl⟩ := (mem_filter.mp hi).2
      refine ⟨R.view i, fun _ => ⟨vi.2.1, vi.2.2, ?_⟩⟩
      intro B sub len
      have legal : R.Legal H k t (i, B) := ⟨vi, sub, len⟩
      have bound : ((R.sources (i, B)).map g).sum ≤ ((R.next i B).map g).sum := by
        have le := Multiset.sum_map_le_sum_map (s := R.next i B) (fun _ => g i) g
          fun j hj => least j (mem_filter.mpr ⟨mem_univ _, ok.2 _ legal j hj⟩)
        simpa [sources, Multiset.map_const'] using le
      have pos := hw (i, B) (mem_filter.mpr ⟨mem_univ _, legal⟩)
      rw [R.dot_eq] at pos
      change 0 < (∑ h, w (.inl (R.view i, h)) * centered B h) +
        ((R.sources (i, B)).map g).sum - ((R.next i B).map g).sum at pos
      omega
    exact ⟨∅, fun h => (hs h).elim⟩
  obtain ⟨color, hc⟩ := Classical.axiomOfChoice pick
  refine bad ⟨color, fun S hs => ⟨(hc S hs).1, (hc S hs).2.1⟩, ?_⟩
  intro U M ne hm bal
  have pos (B) (hb : B ∈ M) : 0 < ∑ h, w (.inl (U, h)) * centered B h := by
    obtain ⟨len, S, hs, rfl, sub⟩ := hm B hb
    exact (hc S hs).2.2 B sub len
  have gt := Multiset.sum_lt_sum_of_nonempty (f := fun _ => (0 : ℤ)) ne pos
  rw [Multiset.sum_map_sum] at gt
  unfold Balanced at bal
  simp [Multiset.sum_map_mul_left, bal] at gt

universe u

/-- It suffices to find one admissible rule with no stationary obstruction.
Conversely a successful coloring gives such a rule with self-loops. -/
theorem avoidsBalance_iff {X : Type u} [Fintype X] {H : Set (X → Bool)} :
    AvoidsBalance H k t ↔ ∃ (ι : Type u) (_ : Fintype ι) (R : Update X ι),
      R.Admissible H k t ∧ ¬ ∃ M, R.Circulation H k t M := by
  constructor
  · rintro ⟨color, valid, nob⟩
    let R : Update X (Sample X) := ⟨id, color, fun S _ => {S}⟩
    refine ⟨Sample X, inferInstance, R, ⟨?_, ?_⟩, ?_⟩
    · exact fun S hs => ⟨S, ⟨hs, valid S hs⟩, rfl⟩
    · intro r legal j hj
      have : j = r.1 := Multiset.mem_singleton.mp hj
      subst j
      exact ⟨legal.1, rfl⟩
    · rintro ⟨M, ne, legal, _, bal⟩
      obtain ⟨r, hr⟩ := Multiset.exists_mem_of_ne_zero ne
      refine nob (R.view r.1) (R.challenges M (R.view r.1)) ?_ ?_ (bal _)
      · have mem : r.2 ∈ R.challenges M (R.view r.1) :=
          Multiset.mem_map.mpr ⟨r, Multiset.mem_filter.mpr ⟨hr, rfl⟩, rfl⟩
        intro empty
        simp [empty] at mem
      · intro B hb
        obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.mp hb
        obtain ⟨mem, eq⟩ := Multiset.mem_filter.mp hs
        refine ⟨(legal s mem).2.2, s.1, (legal s mem).1.1, eq, ?_⟩
        rw [← eq]
        exact (legal s mem).2.1
  · rintro ⟨ι, _, R, ok, no⟩
    exact of_not_not fun bad => no (R.exists_circulation ok bad)

end Update

end TruthMines.SampleCompression
