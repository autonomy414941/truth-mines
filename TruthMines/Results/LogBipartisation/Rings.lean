module

public import TruthMines.Results.LogBipartisation.LocalBudget

/-!
# Quadrangulated rings with triple refinement

The bottom row runs twice around an odd cycle. On every subsequent row
the perimeter triples. A cap joins the final even positions to a pole.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Results.LogBipartisation

namespace Rings

open SimpleGraph

abbrev Site := ℕ × ℕ

def width (m j : ℕ) := m * 3^j

@[simp] lemma width_zero (m : ℕ) : width m 0 = m := by simp [width]

lemma width_succ (m j : ℕ) : width m (j+1) = 3 * width m j := by
  rw [width, width, pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ 3]

lemma width_ge (m j : ℕ) : m ≤ width m j :=
  Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))

def site (m j i : ℕ) : Site :=
  (j, if i = 2*width m j then 0 else if j = 0 ∧ width m j ≤ i then i-width m j else i)

@[simp] lemma row (m j i : ℕ) : (site m j i).1 = j := rfl

@[simp] lemma wrap (m j : ℕ) : site m j (2*width m j) = site m j 0 := by
  simp only [site, Prod.mk.injEq, true_and]
  split_ifs <;> omega

lemma bottom (m i : ℕ) (h : i ≤ m) : site m 0 (m+i) = site m 0 i := by
  simp only [site, width_zero, Prod.mk.injEq, true_and]
  split_ifs <;> omega

def pole (m : ℕ) : Site := (2^m+1, 0)

inductive Step (m : ℕ) : Site → Site → Prop where
  | along (j i : ℕ) (hj : j ≤ 2^m) (hi : i < 2*width m j) :
      Step m (site m j i) (site m j (i+1))
  | up (j i : ℕ) (hj : j < 2^m) (hi : i ≤ 2*width m j) :
      Step m (site m j i) (site m (j+1) (3*i))
  | across (j i : ℕ) (hj : j < 2^m) (hi : i < 2*width m j) :
      Step m (site m j i) (site m (j+1) (3*i+2))
  | cap (i : ℕ) (hi : i ≤ width m (2^m)) :
      Step m (site m (2^m) (2*i)) (pole m)

def block (m : ℕ) : SimpleGraph Site := fromRel (Step m)

lemma Step.adj {m : ℕ} (hm : 3 ≤ m) {u v : Site} (e : Step m u v) : (block m).Adj u v := by
  refine ⟨?_, Or.inl e⟩
  intro h
  have hh := congrArg Prod.fst h
  cases e with
  | along j i hj hi =>
    have := width_ge m j
    simp only [site, Prod.mk.injEq, true_and] at h
    split_ifs at h <;> omega
  | _ => simp [pole] at hh

end Rings
end TruthMines.Results.LogBipartisation
