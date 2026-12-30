module

public import TruthMines.Results.KoszulRestriction.Statement
import TruthMines.Results.KoszulRestriction.Lifts

/-! Regularity and the degree of homology killed by products of variables. -/

public section

namespace TruthMines.Results.KoszulRestriction

open Finset Module

universe u

variable {D e i j k n p q t u₀ : ℕ} {A B C : Strand.{u}}


namespace Regular

variable {X Y Z : Graded.{u}} {b c w : ℕ}

/-- Regularity of the subobject via cycles in the Tor strands. -/
theorem left (E : ∀ m, Short (X m) (Y m) (Z m)) (hy : Regular Y b)
    (hz : Regular Z c) (hb : b ≤ w) (hc : c + 1 ≤ w) : Regular X w := by
  intro m q h
  exact (E m).vanish_left (hy _ _ (by omega)) (hz _ _ (by omega))

/-- A quotient acquires no new generators in degrees beyond the bound. -/
theorem generators (E : ∀ m, Short (X m) (Y m) (Z m)) (hy : Regular Y b)
    (hn : b < n) : (Z n).Vanish 0 :=
  (E n).vanish_zero (hy n 0 hn)

end Regular

namespace Actions

variable {H : Graded.{u}} (a : Actions H) {b : ℕ} {G : Type u} [AddCommGroup G]

/-- If f kills all products of k variables, it is zero in degrees
at least b+k provided the generators have degree at most b. -/
theorem zero_of_kills (hgen : ∀ m, b < m → (H m).Vanish 0)
    (hn : b + k ≤ n) {f : (H n).C 0 →+ G} (hf : a.Kills k n f) :
    ∀ x, f x = 0 := by
  induction k generalizing n with
  | zero => exact hf
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      intro x
      obtain ⟨y, rfl⟩ := hgen (n + 1) (by omega) x trivial
      refine a.columns n (fun v => f v = 0) (map_zero f) ?_ ?_ y
      · intro v w hv hw
        exact (map_add f v w).trans (by rw [hv, hw, zero_add])
      · intro j z
        exact ih (by omega) (hf j) z

include a in
theorem regular (hzero : ∀ m, b < m → ∀ x : (H m).C 0, x = 0) : Regular H b := by
  intro m q hm x _
  obtain rfl := a.shift m q (by omega) (hzero _ (by omega)) x
  exact ⟨0, map_zero _⟩

end Actions

namespace Resolution

variable {K : Graded.{u}} (R : Resolution K e i)

/-- Bound all homology representatives in the auxiliary terms at index zero. -/
theorem degree {b : ℕ} (hz : Regular (R.Z p) b) (hn : b + i ≤ n) :
    ∀ x : (R.H p n).C 0, x = 0 := by
  exact (R.act p).zero_of_kills
    (fun _ hm => Regular.generators (R.quotient p) hz hm) hn (R.killed p n)

/-- Pass from cycles to boundaries and then to the next cycles. -/
theorem reg_cycles (hi : 0 < i) (p : ℕ) : Regular (R.Z p) (p * max e (i + 1)) := by
  induction p with
  | zero =>
    rw [Nat.zero_mul]
    exact R.base
  | succ p ih =>
    let u := max e (i + 1)
    have hh : Regular (R.H p) (p * u + i - 1) := by
      apply (R.act p).regular
      intro m h
      exact R.degree ih (by change p * u + i ≤ m; omega)
    have hb : Regular (R.B p) (p * u + i) := by
      apply Regular.left (R.quotient p) ih hh
      · exact Nat.le_add_right _ _
      · omega
    apply Regular.left (R.cycles p) (R.free (p + 1)) hb
    · exact Nat.mul_le_mul_left _ (le_max_left _ _)
    · change p * u + i + 1 ≤ (p + 1) * u
      have hu : i + 1 ≤ u := le_max_right _ _
      rw [Nat.succ_mul]
      omega

include R in
theorem end_bound (hi : 0 < i) (hn : p * max e (i + 1) + i ≤ n) :
    (K n).Vanish p :=
  R.identification p n (R.degree (R.reg_cycles hi p) hn)

end Resolution

end TruthMines.Results.KoszulRestriction
