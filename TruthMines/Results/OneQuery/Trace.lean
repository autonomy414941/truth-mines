-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.OneQuery.Access

/-!
# Traces for polynomial iteration

A trace stores the state after each step. The state before a given step
is obtained from the earlier part of the trace.
-/

@[expose] public section
namespace TruthMines.Results.OneQuery
noncomputable section

open Classical

variable {α : Type} {m : ℕ} {A : Oracle} {X Y Z : Shape} {p : Bound}

def prior (s : α) (a : Fin m → α) (i : Fin m) : α :=
  drive s (fun j _ => a j) i.val

def history (s : α) (f : Fin m → α → α) (i : Fin m) : α :=
  drive s f (i.val + 1)

theorem drive_congr (s : α) (f g : Fin m → α → α) (k : ℕ) (hk : k ≤ m)
    (h : ∀ j : Fin m, j.val < k → f j (drive s f j.val) = g j (drive s g j.val)) :
    drive s f k = drive s g k := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [drive,drive,dite_eq_left (show k < m from hk),dite_eq_left (show k < m from hk)]
    exact h ⟨k,hk⟩ (Nat.lt_succ_self _)

theorem prior_congr {s : α} {a b : Fin m → α} {i : Fin m}
    (h : ∀ j : Fin m, j.val < i.val → a j = b j) :
    prior s a i = prior s b i :=
  drive_congr s _ _ _ i.isLt.le h

theorem history_eq (s : α) (f : Fin m → α → α) (i : Fin m) :
    history s f i = f i (drive s f i.val) := by
  unfold history
  rw [drive,dite_eq_left i.isLt]

theorem replay (s : α) (f : Fin m → α → α) (k) (hk : k ≤ m) :
    drive s (fun j _ => history s f j) k = drive s f k :=
  drive_congr s _ _ k hk (fun j _ => history_eq s f j)

theorem history_prior (s : α) (f : Fin m → α → α) (i : Fin m) :
    history s f i = f i (prior s (history s f) i) :=
  (history_eq s f i).trans (congrArg (f i) (replay s f i.val i.isLt.le).symm)

theorem history_prefix {s : α} {f : Fin m → α → α} {a : Fin m → α}
    (k : ℕ) (h : ∀ i : Fin m, i.val < k → a i = f i (prior s a i)) :
    ∀ i : Fin m, i.val < k → a i = history s f i := by
  induction k with
  | zero => exact fun _ b => False.elim (Nat.not_lt_zero _ b)
  | succ k ih =>
    intro i hi
    have small (j : Fin m) (hj : j.val < i.val) : a j = history s f j :=
      ih (fun t ht => h t (by omega)) j (by omega)
    rw [h i hi,prior_congr small,← history_prior s f i]

/-- A loop truncated at a variable index uses an ordinary fixed loop. -/
theorem prior_scan (s : α) (a : Fin m → α) (i : Fin m) :
    run s (fun j y => @ite α (j.val < i.val) (Classical.propDecidable _) (a j) y) =
      prior s a i := by
  let f := fun (j : Fin m) (y : α) =>
    @ite α (j.val < i.val) (Classical.propDecidable _) (a j) y
  have h (k) (hk : k ≤ m) :
      drive s f k = drive s (fun j _ => a j) (min k i.val) := by
    induction k with
    | zero => simp [drive]
    | succ k ih =>
      rw [drive,dite_eq_left (show k < m from hk)]
      by_cases w : k < i.val
      · rw [min_eq_left (show k+1 ≤ i.val from w),drive,dite_eq_left (show k < m from hk)]
        dsimp only [f]
        rw [ite_eq_left w]
      · have u := Nat.le_of_not_gt w
        rw [min_eq_right (by omega : i.val ≤ k+1)]
        have e := ih (Nat.le_of_succ_le hk)
        rw [min_eq_right u] at e
        exact (ite_eq_right w).trans e
  exact (h m le_rfl).trans (by rw [min_eq_right i.isLt.le]; rfl)

theorem Poly.prior {s : Map X Y} {a : Map X (.vec p Y)} {i : Map X (.idx p)}
    (hs : Poly A X Y s) (ha : Poly A X (.vec p Y) a) (hi : Poly A X (.idx p) i) :
    Poly A X Y (fun n x => prior (s n x) (a n x) (i n x)) := by
  let U := X ⊗ₛ .idx p ⊗ₛ Y
  have j : Poly A U (.idx p) (fun _ x => x.2.1) := .fst (.snd .arg)
  have f := (j.lt hi.lift).branch (ha.lift.get j) (.snd (.snd .arg))
  exact (hs.loop f).change (fun n x => prior_scan (s n x) (a n x) (i n x))

namespace Trace

variable (s : α) (f : Fin m → α → α) (e : Fin m → α → Prop)

/-- A certified step has a checkable answer, consistent with the previous state. -/
def good (a : Fin m → α) (i : Fin m) :=
  e i (prior s a i) ∧ a i = f i (prior s a i)

def flag (i : Fin m) := ∃ a, ∀ j : Fin m, ¬ i.val < j.val → good s f e a j

def valid (guess : (Fin m → α) → Fin m → Prop) (a : Fin m → α) :=
  ∀ i, if flag s f e i then good s f e a i else guess a i

theorem flag_real {i : Fin m} (h : flag s f e i) : good s f e (history s f) i := by
  obtain ⟨a,w⟩ := h
  have small : ∀ j : Fin m, j.val < i.val → a j = history s f j :=
    history_prefix i.val (fun j hj => (w j (by omega)).2)
  have hi := (w i (by omega)).1
  rw [prior_congr small] at hi
  exact ⟨hi,history_prior s f i⟩

theorem no_missing {a : Fin m → α} (h : ∀ i, flag s f e i → good s f e a i)
    (all : ∀ i, e i (prior s a i)) : ∀ i, flag s f e i := by
  have inv (k) : ∀ i : Fin m, i.val < k → flag s f e i := by
    induction k with
    | zero => exact fun _ b => False.elim (Nat.not_lt_zero _ b)
    | succ k ih =>
      intro i hi
      refine ⟨history s f,fun j hj => ?_⟩
      have small : ∀ u : Fin m, u.val < j.val → a u = history s f u :=
        history_prefix j.val (fun u hu => (h u (ih u (by omega))).2)
      have v := all j
      rw [prior_congr small] at v
      exact ⟨v,history_prior s f j⟩
  exact fun i => inv m i i.isLt

theorem valid_iff {guess : (Fin m → α) → Fin m → Prop}
    (works : ∀ a, (¬∀ i, e i (prior s a i)) →
      ∀ j, guess a j ↔ a j = f j (prior s a j)) (a) :
    valid s f e guess a ↔ a = history s f := by
  constructor
  · intro g
    have h (i) (b : flag s f e i) : good s f e a i := by
      have r := g i
      rw [ite_eq_left b] at r
      exact r
    have step (i) : a i = f i (prior s a i) := by
      by_cases b : flag s f e i
      · exact (h i b).2
      · have r := g i
        rw [ite_eq_right b] at r
        exact (works a (fun v => b (no_missing s f e h v i)) i).mp r
    exact funext (fun i => history_prefix m (fun j _ => step j) i i.isLt)
  · rintro rfl i
    split
    · exact flag_real s f e (by assumption)
    · rename_i h
      refine (works _ (fun v => h ?_) i).mpr (history_prior s f i)
      exact ⟨history s f, fun j _ => ⟨v j,history_prior s f j⟩⟩

end Trace

end
end TruthMines.Results.OneQuery
