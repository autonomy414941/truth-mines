module

public import TruthMines.Results.TriangularCapacity.Ordinary
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Accounting for the remaining sum labels

Complementary bit patterns use complementary sets of reserved labels.
This gives an exact count without estimating the distribution of sizes.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical
namespace TruthMines.Results.TriangularCapacity

variable {A G : Type} [Fintype A] [Fintype G]

def invert (A : Type) : Equiv.Perm (A → Bool) where
  toFun b a := !(b a)
  invFun b a := !(b a)
  left_inv _ := funext fun _ => Bool.not_not _
  right_inv _ := funext fun _ => Bool.not_not _

theorem pair_count (c : A ↪ G) (b : A → Bool) :
    #(available c b) + #(available c (invert A b)) + Fintype.card A =
      2 * Fintype.card G := by
  have aux : #{i | b i = false} + #{i | invert A b i = false} = Fintype.card A := by
    simpa [invert] using card_filter_add_card_filter_not (s := univ) (fun i => b i = false)
  have f := available_card c b
  have g := available_card c (invert A b)
  omega

theorem rate_sum [DecidableEq A] (c : A ↪ G) (e : ℝ) :
    ∑ b, ((#(available c b) : ℝ)/2 - e) =
      (2 : ℝ) ^ Fintype.card A * (Fintype.card G / 2 - Fintype.card A / 4 - e) := by
  let r := fun b => (#(available c b) : ℝ)/2 - e
  have pair (b) : r (invert A b) + r b =
      2 * (Fintype.card G / 2 - Fintype.card A / 4 - e) := by
    have p : (#(available c b) : ℝ) + #(available c (invert A b)) + Fintype.card A =
        2 * Fintype.card G := by exact_mod_cast pair_count c b
    dsimp [r]
    linarith
  have h := sum_congr (s₁ := univ) rfl (fun b _ => pair b)
  rw [sum_add_distrib, Equiv.sum_comp (invert A) r, sum_const, card_univ,
    Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul] at h
  push_cast at h
  change (∑ b, r b) = _
  linarith

variable [AddCommGroup G]

theorem summed_rate {k : ℕ} (char : ∀ a : G, a+a = 0) (c : Fin (k+1) ↪ G)
    (even : 2 * (Fintype.card G / 2) = Fintype.card G) (e : ℝ)
    (hr : ∀ b, Full ↥(available c b) ((#(available c b) : ℝ)/2 - e)) :
    Rate (A := Fin (k+1)) (X := Alpha G) (fun _ => True)
      ((Fintype.card G : ℝ)^k * (Fintype.card G + ((k : ℝ)+1)/2 - 2*e)) := by
  have out := outer_rate c
  have ins := inner_rate char c _ hr
  have both := plus_rates (R := fun _ => True) out ins (disjoint_parts c)
    (fun _ _ => trivial) (fun _ _ => trivial)
  have eq : (↑(Fintype.card G / 2) : ℝ) = Fintype.card G / 2 := by
    rw [eq_div_iff (by norm_num), mul_comm]
    exact_mod_cast even
  rw [rate_sum c e, Fintype.card_fin, eq, Nat.cast_add, Nat.cast_one, pow_succ] at both
  convert both using 1
  rw [div_pow]
  field_simp
  ring

end TruthMines.Results.TriangularCapacity
