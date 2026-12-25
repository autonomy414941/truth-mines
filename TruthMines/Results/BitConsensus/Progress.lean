module

public import TruthMines.Results.BitConsensus.Solo

/-!
# Progress after arbitrary interference

An effective repair on the true word produces a strict majority
and decreases the number of minority bits. An interrupted scan
may still lead to an obsolete plan, but any swap starts the process
afresh. The proof works even with an arbitrary initial local state.
-/

@[expose] public section

namespace TruthMines.Results.BitConsensus

open Finset Function

variable {k : ℕ} {a b d l s t u : ℕ} {i j : Worker k} {x y : Bit k} {v z : Bool}

variable {E : Trace k} {P : Finset (Worker k)} {B : Finset (Bit k)} {w : Word k}

variable {hk : 0 < k} {n : ℕ} {ref buf : Word k}

theorem improves (hm : k ≤ (positions w v).card) (hx : x ∈ positions w (!v))
    (z : Bool) :
    (positions (update w x v) (!(majority (update w x v) z))).card <
      (positions w (!v)).card := by
  have eq : positions (update w x v) (!v) = (positions w (!v)).erase x := by
    ext y
    by_cases e : y = x
    · simp [e]
    simp [e]
  have drop : (positions (update w x v) (!v)).card < (positions w (!v)).card := by
    rw [eq]
    exact card_erase_lt_of_mem hx
  have sum := complementary w v
  have same : majority (update w x v) z = v := by
    by_contra ne
    have := (majority_spec (update w x v) z).1
    rw [Bool.eq_not_of_ne ne] at this
    omega
  rw [same]
  exact drop

theorem halts_fresh (hk : 0 < k) (w : Word k) (z : Bool) : Halts hk w (fresh k z) := by
  induction size : (positions w (!(majority w z))).card using
      Nat.strong_induction_on generalizing w z with
  | h d ih =>
    apply from_fresh
    unfold plan
    dsimp only
    split
    next e =>
      let x := (positions w (!(majority w z))).min' e
      have drop := improves (majority_spec w z).1 (min'_mem _ e) (w x)
      exact .later (ih _ (drop.trans_eq size) _ _ rfl)
    exact .now ..

theorem halts_plan (hk : 0 < k) (w ref : Word k) (z : Bool) :
    Halts hk w (plan z ref) := by
  unfold plan
  dsimp only
  split
  · exact .later (halts_fresh hk _ _)
  exact .now ..

theorem halts_collect (hk : 0 < k) (w ref : Word k) (z : Bool) (n : ℕ) :
    Halts hk w (collect z n ref) := by
  by_cases e : n = 0 ∨ ref = w
  · exact matching (halts_plan hk w w z) e
  apply collect_pass
  unfold finish
  rw [ite_eq_right e]
  exact halts_fresh hk w z

theorem halts_scan (hk : 0 < k) (w : Word k) (todo : List (Bit k)) :
    Halts hk w (.scan z n ref todo buf) := by
  induction todo generalizing buf with
  | nil =>
    apply Halts.later
    change Halts hk w (finish z n ref buf)
    unfold finish
    split
    · split
      · exact halts_plan ..
      exact halts_collect ..
    exact halts_fresh ..
  | cons x todo ih => exact .later (ih (buf := update buf x (w x)))

theorem halts (hk : 0 < k) (w : Word k) (c : Local k) : Halts hk w c := by
  cases c with
  | scan => exact halts_scan ..
  | put => exact .later (halts_fresh hk _ _)
  | done => exact .now ..

theorem obstructionFree (hk : 0 < k) : (protocol hk).ObstructionFree := by
  intro input σ t i solo
  exact (halts hk _ _).realize rfl rfl solo

end TruthMines.Results.BitConsensus
