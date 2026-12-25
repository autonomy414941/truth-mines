module

public import TruthMines.Results.MissingSlot.Model
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Observability before the first of two proposals
-/

@[expose] public section


set_option autoImplicit false

namespace TruthMines.Results.MissingSlot

open Finset
open scoped Classical

variable {s : ℕ} {X W Ω : Type}

/-- Two runs with identical replies strictly before time i have
the same proposal at i. This follows from the transcript equations. -/
theorem same_move (S : Student s X W) (x : Board s X) (y z : Replies s W)
    (i : Candidate s) (h : ∀ c, S.rank x y c < i → y c = z c) :
    (S.rank x y).symm i = (S.rank x z).symm i := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rw [← S.plays x y i, ← S.plays x z i]
    congr 1
    funext j
    let t : Candidate s := ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩
    have ht : t < i := j.isLt
    have he := ih t ht (fun c hc => h c (lt_trans hc ht))
    have hz := h ((S.rank x y).symm t) (by rw [Equiv.apply_symm_apply]; exact ht)
    change ((S.rank x y).symm t, y ((S.rank x y).symm t)) =
      ((S.rank x z).symm t, z ((S.rank x z).symm t))
    rw [hz, he]

theorem same_time (S : Student s X W) (x : Board s X) (y z : Replies s W)
    (i : Candidate s) (h : ∀ c, S.rank x y c < i → y c = z c)
    (a : Candidate s) (ha : S.rank x y a = i) : S.rank x z a = i := by
  have e := same_move S x y z i h
  rw [← ha, Equiv.symm_apply_apply] at e
  exact (S.rank x z).eq_symm_apply.mp (by rw [← ha]; exact e)

theorem same_first (S : Student s X W) (x : Board s X) (y z : Replies s W)
    (a b : Candidate s) (hy : ∀ c, c ≠ a → c ≠ b → y c = z c)
    (hab : S.rank x y a < S.rank x y b) :
    S.rank x z a = S.rank x y a ∧ S.rank x z a < S.rank x z b := by
  have h : ∀ c, S.rank x y c < S.rank x y a → y c = z c := by
    intro c hc
    apply hy c
    · intro e; subst c; exact lt_irrefl _ hc
    · intro e; subst c; exact lt_asymm hc hab
  have he := same_time S x y z _ h a rfl
  refine ⟨he, ?_⟩
  rw [he]
  by_contra! hb
  have hi := same_move S x y z (S.rank x z b) (fun c hc => h c (lt_of_lt_of_le hc hb))
  rw [Equiv.symm_apply_apply] at hi
  have hbb := (S.rank x y).symm_apply_eq.mp hi
  exact (not_le_of_gt hab) (hbb ▸ hb : S.rank x y b ≤ S.rank x y a)

/-- Neither of the two private replies enters the race outcome. -/
theorem same_race (S : Student s X W) (x : Board s X) (y z : Replies s W)
    (a b : Candidate s) (hne : a ≠ b) (hy : ∀ c, c ≠ a → c ≠ b → y c = z c) :
    race (S.rank x y) a b = race (S.rank x z) a b := by
  rcases lt_or_gt_of_ne ((S.rank x y).injective.ne hne) with hab | hba
  · obtain ⟨he, h⟩ := same_first S x y z a b hy hab
    simp only [race, min_eq_left hab.le, min_eq_left h.le, decide_eq_true hab,
      decide_eq_true h]
    rw [he]
  · obtain ⟨he, h⟩ := same_first S x y z b a (fun c u v => hy c v u) hba
    simp only [race, min_eq_right hba.le, min_eq_right h.le,
      decide_eq_false (not_lt_of_ge hba.le), decide_eq_false (not_lt_of_ge h.le)]
    rw [he]

def switch (j : Fin s) (σ : Order s) : Order s :=
  (Equiv.swap 0 j.succ).trans σ

@[simp] theorem switch_zero (j : Fin s) (σ : Order s) :
    switch j σ 0 = σ j.succ := by simp [switch]

@[simp] theorem switch_succ (j : Fin s) (σ : Order s) :
    switch j σ j.succ = σ 0 := by simp [switch]

theorem switch_else (j : Fin s) (σ : Order s) (k : Fin s) (hk : k ≠ j) :
    switch j σ k.succ = σ k.succ := by
  have ne : k.succ ≠ j.succ := by simpa
  simp [switch, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero k) ne]

theorem switch_switch (j : Fin s) (σ : Order s) : switch j (switch j σ) = σ := by
  ext k
  simp [switch]

def switchPerm (j : Fin s) : Equiv.Perm (Order s) where
  toFun := switch j
  invFun := switch j
  left_inv := switch_switch j
  right_inv := switch_switch j

theorem owner_diff (j : Fin s) (σ : Order s) : σ 0 ≠ σ j.succ :=
  σ.injective.ne (Fin.succ_ne_zero j).symm

theorem by_owner (σ : Order s) {j : Fin s} {c : Candidate s}
    (ha : c ≠ σ 0) (hb : c ≠ σ j.succ) :
    ∃ k : Fin s, k ≠ j ∧ c = σ k.succ := by
  obtain ⟨i, hi⟩ := σ.surjective c
  revert hi
  refine Fin.cases ?_ ?_ i
  · exact fun hi => (ha hi.symm).elim
  · intro k hi
    refine ⟨k, ?_, hi.symm⟩
    intro e
    subst k
    exact hb hi.symm

@[simp] theorem replies_owner (σ : Order s) (w : X → W) (x : Board s X) (k : Fin s) :
    replies σ w x (σ k.succ) = some (k, w ∘ x k) := by simp [replies]

/-- Change one cell and keep the entire old reply vector. The two
contested replies are irrelevant and all other replies stay correct. -/
theorem race_put (S : Student s X W) (w : X → W) (σ : Order s) (j : Fin s)
    (x : Board s X) (v : X) :
    let y := put x j (σ j.succ) v
    race (S.rank y (replies σ w y)) (σ 0) (σ j.succ) =
      race (S.rank y (replies σ w x)) (σ 0) (σ j.succ) := by
  intro y
  apply same_race _ _ _ _ _ _ (owner_diff j σ)
  intro c ha hb
  obtain ⟨k, hk, rfl⟩ := by_owner σ ha hb
  rw [replies_owner, replies_owner]
  simp [y, put, Function.update_of_ne hk]

/-- Swapping the owner with the omitted candidate leaves the comparison
unchanged (before reversing the names of the two candidates). -/
theorem race_switch (S : Student s X W) (w : X → W) (σ : Order s) (j : Fin s)
    (x : Board s X) :
    race (S.rank x (replies (switch j σ) w x)) (σ 0) (σ j.succ) =
      race (S.rank x (replies σ w x)) (σ 0) (σ j.succ) := by
  apply same_race _ _ _ _ _ _ (owner_diff j σ)
  intro c ha hb
  obtain ⟨k, hk, rfl⟩ := by_owner σ ha hb
  rw [replies_owner σ, ← switch_else j σ k hk, replies_owner]

/-- The comparison board: row j contains only negative samples. -/
def blank (P : Ω → Bool → X) (σ : Order s) (j : Fin s) (z : Board s Ω) : Board s X :=
  fun k c => P (z k c) (decide (k ≠ j ∧ σ k.succ = c))

theorem blank_switch (P : Ω → Bool → X) (σ : Order s) (j : Fin s) (z : Board s Ω) :
    blank P (switch j σ) j z = blank P σ j z := by
  funext k c
  by_cases e : k = j
  · simp [blank, e]
  · simp [blank, switch_else j σ k e]

theorem draw_put (P : Ω → Bool → X) (σ : Order s) (j : Fin s)
    (z : Board s Ω) (u : Ω) :
    draw P σ (put z j (σ j.succ) u) =
      put (draw P σ z) j (σ j.succ) (P u true) := by
  funext k c
  by_cases e : k = j
  · subst k
    by_cases ec : c = σ j.succ
    · subst c; simp [draw, put]
    · simp [draw, put, Function.update_of_ne ec]
  · simp [draw, put, Function.update_of_ne e]

theorem blank_put (P : Ω → Bool → X) (σ : Order s) (j : Fin s)
    (z : Board s Ω) (u : Ω) :
    blank P σ j (put z j (σ j.succ) u) =
      put (draw P σ z) j (σ j.succ) (P u false) := by
  funext k c
  by_cases e : k = j
  · subst k
    by_cases ec : c = σ j.succ
    · subst c; simp [blank, put]
    · simp [blank, draw, put, Function.update_of_ne ec, Ne.symm ec]
  · simp [blank, draw, put, e]

end TruthMines.Results.MissingSlot
