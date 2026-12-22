-- SPDX-License-Identifier: MIT
module

public import TruthMines.BooleanOracle.Tagged

/-!
# The tally language and its unambiguous witnesses

There is one suffix for the correct bit and none for the wrong bit. The
predicate to negate has its own unambiguous witnesses. Both statements
include the malformed inputs and the empty input.
-/

@[expose] public section
namespace TruthMines.BooleanOracle.Oracle
open Switch
noncomputable section

abbrev Language := Key → Bool

def tally (A : Table) (x : Key) := if unary x then target A x.1 else false

lemma tally_ones (A : Table) {n : ℕ} (hn : 1 ≤ n) :
    tally A (ones n) = target A n := ite_eq_left (unary_ones hn)

lemma pack_resize {y : Key} {m : ℕ} (h : y.1 = m) :
    (⟨m,resize y m⟩ : Key) = y := by
  subst m
  rw [resize_self]

lemma size_zero_iff (y : Key) : y.1 = 0 ↔ y = nilKey := by
  refine ⟨fun h ↦ bits_injective ?_,fun h ↦ by rw [h];rfl⟩
  simpa [nilKey] using List.length_eq_zero_iff.mp ((bits_length y).trans h)

/-- The fall-through paths are deterministic, using witness zero. -/
def rowAccept (b : Bool) (x y : Key) (A : Table) (l : ℕ) : Prop :=
  if unary x then
    if y.1 = x.1-1 then
      l < 2^x.1 ∧ A (raw x.1 (b,resize y (x.1-1)),l) = true
    else l = 0
  else l = 0 ∧ (b = true ∨ y.1 ≠ 0)

variable {P : Library} {A : Table}

lemma Valid.row_accept (ha : Valid P A) (b : Bool) (x y : Key) :
    (askRow b x y A = true ↔ ∃ l, rowAccept b x y A l) ∧
    (∀ l, rowAccept b x y A l → l < 2^x.1) ∧
    ∀ l m, rowAccept b x y A l → rowAccept b x y A m → l = m := by
  have hp : 0 < 2^x.1 := pow_pos (by decide) _
  by_cases hx : unary x
  · by_cases hy : y.1 = x.1-1
    · have hn : x.1 ≠ 0 := Nat.ne_of_gt hx.1
      simp only [askRow,rowAccept,ite_eq_left hx,ite_eq_left hy,mark_iff,raw,capacity,ite_eq_right hn]
      exact ⟨trivial,fun _ h ↦ h.1,fun l m h g ↦ (ha.orderly _).2 l m h.2 g.2⟩
    · simp [askRow,rowAccept,hx,hy,hp]
  · simp [askRow,rowAccept,hx,hp]
    exact fun _ _ hl _ hm _ ↦ hl.trans hm.symm

lemma Valid.no_mark (ha : Valid P A) {n : ℕ} {i : Row n} (hi : Missing A n i)
    (j : Row n) : mark (raw n j) A = false ↔ j = i := by
  rw [← Bool.not_eq_true,ha.marked,hi j,not_ne_iff]

lemma Valid.suffix (ha : Valid P A) (x : Key) :
    ∃ u : Key, u.1 ≤ x.1 ∧
      ∀ b y, askRow b x y A = false ↔ b = tally A x ∧ y = u := by
  by_cases hx : unary x
  · obtain ⟨⟨a,i⟩,hi⟩ := (ha (2*x.1+1)).rows x.1 hx.1 le_rfl
    refine ⟨⟨x.1-1,i⟩,Nat.sub_le _ _,fun b y ↦ ?_⟩
    simp only [askRow,tally,ite_eq_left hx,target_eq hi hx.1]
    by_cases hy : y.1 = x.1-1
    · rw [ite_eq_left hy,ha.no_mark hi,Prod.mk.injEq]
      exact and_congr_right fun _ ↦ ⟨fun h ↦ (pack_resize hy).symm.trans (by rw [h]),
        fun h ↦ by subst y; exact resize_self _⟩
    · rw [ite_eq_right hy]
      have hn : y ≠ ⟨x.1-1,i⟩ := fun h ↦ hy (congrArg Sigma.fst h)
      simp [hn]
  · refine ⟨nilKey,Nat.zero_le _,fun b y ↦ ?_⟩
    simp [askRow,tally,hx,size_zero_iff]

theorem Valid.tally_test (ha : Valid (tagged P) A) (x : Key) (b : Bool) :
    b = tally A x ↔ ∃ y : Key, y.1 ≤ x.1 ∧
      inner P (Request.row b x y).encode A = false := by
  obtain ⟨u,hu,h⟩ := ha.suffix x
  simp only [inner_row,h]
  exact ⟨fun he ↦ ⟨u,hu,he,rfl⟩,fun ⟨_,_,he,_⟩ ↦ he⟩

end
end TruthMines.BooleanOracle.Oracle
