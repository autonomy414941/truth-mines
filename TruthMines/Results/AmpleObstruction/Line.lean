module

public import TruthMines.Results.AmpleObstruction.Fibers
public import TruthMines.Results.AmpleObstruction.Supports
public import Mathlib.Data.Fintype.Prod

/-!
# Finding a line without a bad site

In the grid on an alphabet of size m with m+1 coordinate directions,
let each point forbid at most one direction. Some line has its own
direction allowed everywhere. We apply this to the smaller class's masks.
-/

@[expose] public section

namespace TruthMines.Results.AmpleObstruction

open Finset

open Function

theorem clean_line {B I : Type} [Fintype B] [Nonempty B] [Fintype I] [DecidableEq I]
    (hcard : Fintype.card B < Fintype.card I)
    (bad : (I → B) → I → Prop) (huniq : ∀ w i j, bad w i → bad w j → i = j) :
    ∃ (i : I) (w : I → B), ∀ b, ¬bad (update w i b) i := by
  by_contra! h
  choose pick hpick using h
  let f : I × (I → B) → B × (I → B) :=
    fun (i, w) => (w i, update w i (pick i w))
  have hf : Injective f := by
    rintro ⟨i, w⟩ ⟨j, v⟩ he
    have hu : update w i (pick i w) = update v j (pick j v) := congrArg Prod.snd he
    have hij := huniq _ i j (hpick i w) (hu.symm ▸ hpick j v)
    subst j
    have hw : w = v := by
      funext k
      by_cases hk : k = i
      · subst k
        exact congrArg Prod.fst he
      · simpa [update_of_ne hk] using congrFun hu k
    rw [hw]
  have hc := Fintype.card_le_of_injective f hf
  rw [Fintype.card_prod, Fintype.card_prod] at hc
  exact (not_lt_of_ge hc) (Nat.mul_lt_mul_of_pos_right hcard Fintype.card_pos)

variable {I X : Type} {A D : Family X}

/-- Use a word of shattered masks of `D` as the fixed coordinates of
a line, and let one mask vary. -/
abbrev Alphabet (D : Family X) := {s : Row X // Sh D s}

def lineMask [DecidableEq I] (w : I → Alphabet D) (i : I) (s : Row X) : Row (I × X) :=
  rows (update (fun j => (w j).val) i s)

theorem line_sh [DecidableEq I] (hsub : D ⊆ A) (w : I → Alphabet D)
    (i : I) {s : Row X} (hs : Sh A s) : Sh (fan I A D) (lineMask w i s) := by
  have good (j : I) (hj : j ≠ i) : Sh D (rowAt (lineMask w i s) j) := by
    simpa [lineMask, update_of_ne hj] using (w j).property
  rw [sh_fan_iff hsub]
  constructor
  · intro j
    by_cases hj : j = i
    · subst j
      simpa [lineMask] using hs
    · exact (good j hj).mono hsub
  · intro j k hj hk
    have hji : j = i := by_contra fun hn => hj (good j hn)
    have hki : k = i := by_contra fun hn => hk (good k hn)
    exact hji.trans hki.symm

theorem find_line [DecidableEq I] [Fintype I] [Fintype (Alphabet D)] [Nonempty (Alphabet D)]
    (hcard : Fintype.card (Alphabet D) < Fintype.card I)
    (hsub : D ⊆ A) {p : Row (I × X) → Row (I × X)} (h : Table (fan I A D) p) :
    ∃ (i : I) (w : I → Alphabet D), ∀ s, Sh D s → rowAt (p (lineMask w i s)) i ∈ D := by
  let fromWord := fun w : I → Alphabet D => rows fun i => (w i).val
  have ok (w : I → Alphabet D) : Sh (fan I A D) (fromWord w) := by
    rw [sh_fan_iff hsub]
    exact ⟨fun i => (w i).property.mono hsub, fun i _ hi _ => (hi (w i).property).elim⟩
  let bad := fun w i => rowAt (p (fromWord w)) i ∉ D
  obtain ⟨i, w, hw⟩ := clean_line hcard bad
    (fun z => (h.cube _ (ok z)).mem.2)
  refine ⟨i, w, fun s hs => ?_⟩
  have he : fromWord (update w i ⟨s, hs⟩) = lineMask w i s := by
    funext j
    rcases j with ⟨j, k⟩
    by_cases hj : j = i <;> simp [fromWord, lineMask, rows, hj]
  have hn := hw ⟨s, hs⟩
  unfold bad at hn
  rw [he] at hn
  exact not_not.mp hn

end TruthMines.Results.AmpleObstruction
