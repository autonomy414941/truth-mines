module

public import TruthMines.Results.TriangularPacking.Faces
public import TruthMines.Results.TriangularPacking.Groups
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

open Finset
open scoped Classical
namespace TruthMines.Results.TriangularPacking

/-!
## Counting the external cells

First charge eight boxes to every triple and four more to each
marked triple, with the extra layers counted separately. Deduct
the charges on triples within groups. These number 1 + 8t, of
which only 1 + 2t are marked.
-/

variable {t d : ℕ}

def weight (d : ℕ) (i j k : Idx t) :=
  if remote i j k then
    if Mark i j k then 12 + bonus d j k + bonus d k i + bonus d i j else 8
  else 0

theorem weight_fits (hd : d = 0 ∨ d = 2) (i j k : Idx t) :
    Fits (Cell i j k : Region (Letter t d)) (weight d i j k) := by
  unfold weight
  split
  next r =>
    split
    · exact marked_fits hd r (by assumption)
    · exact ordinary_fits r
  · apply Fits.zero

private theorem account (d : ℕ) (i j k : Idx t) :
    weight d i j k + (if grp i = grp j ∧ grp i = grp k then 8 else 0) +
      (if i = j ∧ i = k then 4 else 0) =
    8 + (if Mark i j k then 4 + bonus d i j else 0) +
      (if Mark i j k then bonus d j k else 0) +
      (if Mark i j k then bonus d k i else 0) := by
  unfold weight
  by_cases r : remote i j k
  · have a : ¬(grp i = grp j ∧ grp i = grp k) := fun h =>
      r ⟨h.1, h.1.symm.trans h.2⟩
    have b : ¬(i = j ∧ i = k) := fun h =>
      a ⟨congrArg grp h.1, congrArg grp h.2⟩
    by_cases h : Mark i j k <;> simp [r, a, b, h]
    omega
  · have a : grp i = grp j ∧ grp i = grp k := by
      obtain ⟨p, q⟩ := not_not.mp (show ¬ ¬ _ from r)
      exact ⟨p, p.trans q⟩
    by_cases h : Mark i j k
    · obtain ⟨rfl, rfl⟩ := h.internal r
      simp [r, h, bonus]
    · have b : ¬(i = j ∧ i = k) := by
        rintro ⟨rfl, rfl⟩
        exact h (diagonal i)
      simp [r, a, b, h, a.1.symm.trans a.2]

private def mult (g : GroupId t) : ℕ := if g = none then 1 else 2

private theorem match_sum (g : GroupId t) (a : ℕ) :
    (∑ i : Idx t, if g = grp i then a else 0) = mult g * a := by
  cases g <;> simp [Idx, Fintype.sum_option, Fintype.sum_prod_type,
    grp, mult, two_mul, sum_add_distrib]

private theorem internal_charge (t : ℕ) :
    (∑ i : Idx t, ∑ j : Idx t, ∑ k : Idx t,
      if grp i = grp j ∧ grp i = grp k then 8 else 0) = 8 + 64*t := by
  have pair (i : Idx t) :
      (∑ j : Idx t, ∑ k : Idx t, if grp i = grp j ∧ grp i = grp k then 8 else 0) =
      mult (grp i) * (mult (grp i) * 8) := by
    rw [← match_sum (grp i) (mult (grp i) * 8)]
    apply sum_congr rfl
    intro j _
    by_cases h : grp i = grp j
    · simp only [h, true_and, ite_true, match_sum]
    · simp [h]
  simp only [pair]
  simp [Idx, Fintype.sum_option,
    grp, mult, Nat.mul_comm]
  ring

private theorem diagonal_charge (t : ℕ) :
    (∑ i : Idx t, ∑ j : Idx t, ∑ k : Idx t,
      if i = j ∧ i = k then 4 else 0) = (2*t+1)*4 := by
  have pair (i j : Idx t) : (∑ k : Idx t, if i = j ∧ i = k then 4 else 0) =
      if i = j then 4 else 0 := by
    by_cases h : i = j <;> simp [h]
  simp [pair, Nat.mul_comm]

private theorem bonus_charge (t d : ℕ) :
    (∑ i : Idx t, ∑ j : Idx t, bonus d i j) + (1 + 4*t)*(2*d) =
    (2*t+1)*((2*t+1)*(2*d)) := by
  have s : (∑ i : Idx t, ∑ j : Idx t, if grp i = grp j then 2*d else 0) =
      (1 + 4*t)*(2*d) := by
    simp only [match_sum]
    simp [Idx, Fintype.sum_option,
      grp, mult]
    ring
  rw [← s, ← sum_add_distrib]
  have term (i j : Idx t) :
      bonus d i j + (if grp i = grp j then 2*d else 0) = 2*d := by
    unfold bonus
    split <;> simp
  simp only [← sum_add_distrib, term]
  simp [Nat.mul_comm]

private theorem one_sum {A : Type} [Fintype A] (p : A → Prop) [DecidablePred p]
    (hp : ∃! a, p a) (b : ℕ) : (∑ a, if p a then b else 0) = b := by
  obtain ⟨a, ha, hu⟩ := hp
  have h : ∀ i, p i ↔ a = i := fun i =>
    ⟨fun hi => (hu i hi).symm, fun h => h ▸ ha⟩
  simp [h]

private theorem sumXY (t d : ℕ) :
    (∑ i : Idx t, ∑ j : Idx t, ∑ k : Idx t, if Mark i j k then 4 + bonus d i j else 0) =
      (2*t+1)*((2*t+1)*4) + ∑ i : Idx t, ∑ j : Idx t, bonus d i j := by
  simp only [one_sum _ (latinZ _ _), sum_add_distrib]
  simp [Nat.mul_comm]

private theorem sumYZ (t d : ℕ) :
    (∑ i : Idx t, ∑ j : Idx t, ∑ k : Idx t, if Mark i j k then bonus d j k else 0) =
      ∑ i : Idx t, ∑ j : Idx t, bonus d i j := by
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  apply sum_congr rfl
  exact fun k _ => one_sum _ (latinX j k) _

private theorem sumZX (t d : ℕ) :
    (∑ i : Idx t, ∑ j : Idx t, ∑ k : Idx t, if Mark i j k then bonus d k i else 0) =
      ∑ i : Idx t, ∑ j : Idx t, bonus d i j := by
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  exact sum_congr rfl fun k _ => one_sum _ (latinY i k) _

def total (t d : ℕ) :=
  (∑ g : GroupId t, localCount d g) +
    ∑ p : Idx t × Idx t × Idx t, weight d p.1 p.2.1 p.2.2

theorem total_formula (t d : ℕ) :
    total t d + (8 + 64*t) + (2*t+1)*4 + 3*((1+4*t)*(2*d)) =
      (if d = 0 then 12 else 35) + t*(73+33*d) +
      (2*t+1)*((2*t+1)*((2*t+1)*8)) + (2*t+1)*((2*t+1)*4) +
      3*((2*t+1)*((2*t+1)*(2*d))) := by
  have q := sum_congr (s₁ := (univ : Finset (Idx t))) rfl fun i _ =>
    sum_congr (s₁ := univ) rfl fun j _ => sum_congr (s₁ := univ) rfl fun k _ =>
      account d i j k
  simp only [sum_add_distrib, internal_charge, diagonal_charge, sumXY, sumYZ, sumZX] at q
  have e : (∑ _ : Idx t, ∑ _ : Idx t, ∑ _ : Idx t, 8 : ℕ) =
      (2*t+1)*((2*t+1)*((2*t+1)*8)) := by simp [Nat.mul_comm]
  rw [e] at q
  have l : (∑ g : GroupId t, localCount d g) =
      (if d = 0 then 12 else 35) + t*(73+33*d) := by
    simp [GroupId, Fintype.sum_option, localCount]
  unfold total
  simp only [l, Fintype.sum_prod_type]
  have := bonus_charge t d
  omega

end TruthMines.Results.TriangularPacking
