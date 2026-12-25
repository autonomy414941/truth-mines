module

public import TruthMines.Results.MissingSlot.Model
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Elementary finite averaging and resampling
-/

@[expose] public section


set_option autoImplicit false

namespace TruthMines.Results.MissingSlot

open Finset
open scoped Classical

variable {I J : Type} [Fintype I] [Fintype J]

theorem avg_congr {f g : I → ℚ} (h : ∀ i, f i = g i) : avg f = avg g :=
  congrArg avg (funext h)

theorem avg_le {f g : I → ℚ} (h : ∀ i, f i ≤ g i) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (by positivity)

theorem avg_const [Nonempty I] (a : ℚ) : avg (fun _ : I => a) = a := by
  have hp : (0 : ℚ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  simp only [avg, sum_const, card_univ, nsmul_eq_mul]
  rw [mul_comm, mul_div_cancel_right₀ _ hp.ne']

theorem avg_sub (f g : I → ℚ) :
    avg (fun i => f i - g i) = avg f - avg g := by
  simp [avg, sum_sub_distrib, sub_div]

theorem avg_sub_const [Nonempty I] (f : I → ℚ) (z : ℚ) :
    avg (fun i => f i - z) = avg f - z := by
  rw [avg_sub, avg_const]

theorem avg_neg (f : I → ℚ) :
    avg (fun i => -f i) = -avg f := by simp [avg, sum_neg_distrib, neg_div]

theorem avg_add_const [Nonempty I] (f : I → ℚ) (z : ℚ) :
    avg (fun i => f i + z) = avg f + z := by
  simpa using avg_sub_const f (-z)

theorem avg_mul (f : I → ℚ) (c : ℚ) :
    avg (fun i => f i * c) = avg f * c := by
  simp only [avg, ← sum_mul, div_eq_mul_inv]
  ring

theorem avg_sum (f : I → J → ℚ) :
    avg (fun i => ∑ j, f i j) = ∑ j, avg fun i => f i j := by
  simp only [avg, div_eq_mul_inv, ← sum_mul]
  rw [sum_comm]

theorem avg_perm (e : Equiv.Perm I) (f : I → ℚ) :
    avg (fun i => f (e i)) = avg f := by
  unfold avg
  rw [Equiv.sum_comp e f]

theorem avg_prod (f : I → J → ℚ) :
    avg (fun i => avg fun j => f i j) = avg (fun p : I × J => f p.1 p.2) := by
  simp only [avg, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul,
    div_eq_mul_inv, ← sum_mul, mul_inv_rev, mul_assoc]

theorem avg_vanish (e : Equiv.Perm I) (f : I → ℚ) (h : ∀ i, f (e i) = -f i) :
    avg f = 0 := by
  have he := (avg_perm e f).symm.trans (avg_congr h)
  rw [avg_neg] at he
  linarith

/-- The mass at a specified outcome. -/
def freq [DecidableEq J] (f : I → J) (j : J) : ℚ :=
  avg fun i => if f i = j then 1 else 0

theorem by_freq [DecidableEq J] (f : I → J) (v : J → ℚ) :
    avg (fun i => v (f i)) = ∑ j, freq f j * v j := by
  unfold freq
  simp_rw [← avg_mul]
  rw [← avg_sum]
  apply avg_congr
  intro i
  simp

theorem freq_sum [Nonempty I] [DecidableEq J] (f : I → J) :
    ∑ j, freq f j = 1 := by
  simpa only [avg_const, mul_one] using (by_freq f (fun _ => 1)).symm

/-- A bound on all events controls all signed payoffs of range one. -/
theorem event_to_score [Nonempty I] [DecidableEq J] (f g : I → J)
    (v : J → ℚ) (hv : ∀ j, -(1/2 : ℚ) ≤ v j ∧ v j ≤ 1/2)
    (δ : ℚ) (he : ∀ D : Finset J,
      avg (fun i => if f i ∈ D then 1 else 0) ≤
      avg (fun i => if g i ∈ D then 1 else 0) + δ) :
    avg (fun i => v (f i)) ≤ avg (fun i => v (g i)) + δ := by
  let D := univ.filter fun j => freq g j ≤ freq f j
  let b : J → ℚ := fun j => if j ∈ D then 1 else 0
  have p (j : J) :
      freq f j * v j - freq g j * v j + (freq f j - freq g j) / 2 ≤
        freq f j * b j - freq g j * b j := by
    by_cases hj : freq g j ≤ freq f j
    · simp only [b, D, mem_filter, mem_univ, true_and, ite_eq_left hj]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hj) (sub_nonneg.mpr (hv j).2)]
    · simp only [b, D, mem_filter, mem_univ, true_and, ite_eq_right hj]
      nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge hj))
        (sub_nonneg.mpr (hv j).1)]
  have ht := sum_le_sum (s := univ) (fun j _ => p j)
  have hD : avg (fun i => b (f i)) ≤ avg (fun i => b (g i)) + δ := he D
  rw [by_freq f b, by_freq g b] at hD
  simp only [div_eq_mul_inv, sum_add_distrib, ← sum_mul, sum_sub_distrib,
    freq_sum] at ht
  rw [by_freq f v, by_freq g v]
  linarith

variable {s : ℕ} {Ω : Type}

def exchange (j : Fin s) (b : Candidate s) (p : Board s Ω × Ω) : Board s Ω × Ω :=
  (put p.1 j b p.2, p.1 j b)

theorem exchange_twice (j : Fin s) (b : Candidate s) (p : Board s Ω × Ω) :
    exchange j b (exchange j b p) = p := by
  rcases p with ⟨z,u⟩
  change (put (put z j b u) j b (z j b), put z j b u j b) = (z,u)
  simp [put]

def exchangePerm (j : Fin s) (b : Candidate s) : Equiv.Perm (Board s Ω × Ω) where
  toFun := exchange j b
  invFun := exchange j b
  left_inv := exchange_twice j b
  right_inv := exchange_twice j b

/-- Resampling one cell with a fresh independent seed preserves the
uniform product distribution. No counting over possible replies occurs. -/
theorem avg_put [Fintype Ω] [Nonempty Ω] (j : Fin s) (b : Candidate s)
    (f : Board s Ω → ℚ) :
    avg (fun z => avg fun u => f (put z j b u)) = avg f := by
  rw [avg_prod]
  refine (avg_perm (exchangePerm j b) (fun p : Board s Ω × Ω => f p.1)).trans ?_
  rw [← avg_prod (fun (z : Board s Ω) (_ : Ω) => f z)]
  simp only [avg_const]

end TruthMines.Results.MissingSlot
