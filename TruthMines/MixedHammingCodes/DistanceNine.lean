module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators

/-!
# Four binary and ten ternary coordinates at minimum distance nine

Every binary half of a hypothetical twenty-word code attains the integral
Plotkin bound. This forces pairwise balance of the bits, ternary counts of
three or four inside each half, and exact distance nine between rows sharing
a bit. The integer certificate in `experiments/mixed-code-distance-nine`
checks the remaining hypothesis `NoBalancedArray`.
-/

@[expose] public section

namespace TruthMines.MixedHammingCodes.DistanceNine

open Finset

abbrev Word := (Fin 4 → Fin 2) × (Fin 10 → Fin 3)
abbrev Row := Fin 20

def distance (u v : Word) : ℕ :=
  (∑ k, if u.1 k = v.1 k then 0 else 1) + ∑ k, if u.2 k = v.2 k then 0 else 1

def fibre {q : ℕ} (s : Finset Row) (c : Row → Fin q) (a : Fin q) :=
  s.filter fun i => c i = a

def half (w : Row → Word) (k : Fin 4) (a : Fin 2) :=
  fibre univ (fun i => (w i).1 k) a

/-- Conditions inside a set of rows having a fixed bit at position k. -/
def Balanced (w : Row → Word) (k : Fin 4) (s : Finset Row) : Prop :=
  s.card = 10 ∧
  (∀ l, l ≠ k → ∀ b, (fibre s (fun i => (w i).1 l) b).card = 5) ∧
  (∀ l b, (fibre s (fun i => (w i).2 l) b).card ∈ ({3, 4} : Finset ℕ)) ∧
  (∀ i ∈ s, ∀ j ∈ s, i ≠ j → distance (w i) (w j) = 9)

/-- The finite statement checked by the column inequalities. -/
def NoBalancedArray : Prop :=
  ¬ ∃ w : Row → Word, ∀ k a, Balanced w k (half w k a)

private def score {q : ℕ} (s : Finset Row) (c : Row → Fin q) : ℕ :=
  ∑ i ∈ s, ∑ j ∈ s, if c i = c j then 0 else 1

private theorem sum_sizes {q : ℕ} (s : Finset Row) (c : Row → Fin q) :
    ∑ a, (fibre s c a).card = s.card := by
  simpa [fibre] using sum_fiberwise s c (fun _ => (1 : ℕ))

private theorem score_eq {q : ℕ} (s : Finset Row) (c : Row → Fin q) :
    score s c = ∑ a, (fibre s c a).card * (s.card - (fibre s c a).card) := by
  unfold score
  rw [← sum_fiberwise s c]
  refine sum_congr rfl fun a _ => sum_const_nat ?_
  intro i hi
  rw [(mem_filter.mp hi).2]
  have h := card_filter_add_card_filter_not (s := s) (fun j => c j = a)
  have he : (∑ j ∈ s, if a = c j then 0 else 1 : ℕ) =
      (s.filter fun j => ¬c j = a).card := by
    rw [card_filter]
    exact sum_congr rfl fun j _ => by simp only [show (a = c j) ↔ c j = a from eq_comm, ite_not]
  rw [he]
  unfold fibre
  omega

private def binMax (m : ℕ) := if m = 10 then 50 else 60
private def terMax (m : ℕ) := if m = 10 then 66 else 80

private theorem binary {s : Finset Row} (hs : s.card = 10 ∨ s.card = 11)
    (c : Row → Fin 2) :
    score s c ≤ binMax s.card ∧
      (s.card = 10 → score s c = binMax s.card → ∀ a, (fibre s c a).card = 5) := by
  have hc := sum_sizes s c
  rw [Fin.sum_univ_two] at hc
  have check : ∀ a b : Fin 12, ∀ m ∈ ({10, 11} : Finset ℕ), a.val + b.val = m →
      a.val * (m - a.val) + b.val * (m - b.val) ≤ binMax m ∧
      (m = 10 → a.val * (m - a.val) + b.val * (m - b.val) = binMax m →
        a.val = 5 ∧ b.val = 5) := by decide +kernel
  rw [score_eq, Fin.sum_univ_two]
  obtain ⟨le, eq⟩ := check ⟨(fibre s c 0).card, by omega⟩ ⟨(fibre s c 1).card, by omega⟩
    s.card (by simpa using hs) hc
  refine ⟨le, fun h e => ?_⟩
  rw [Fin.forall_fin_two]
  exact eq h e

private theorem ternary {s : Finset Row} (hs : s.card = 10 ∨ s.card = 11)
    (c : Row → Fin 3) :
    score s c ≤ terMax s.card ∧
      (s.card = 10 → score s c = terMax s.card →
        ∀ a, (fibre s c a).card ∈ ({3, 4} : Finset ℕ)) := by
  have hc := sum_sizes s c
  rw [Fin.sum_univ_three] at hc
  have check : ∀ a b d : Fin 12, ∀ m ∈ ({10, 11} : Finset ℕ), a.val + b.val + d.val = m →
      a.val * (m - a.val) + b.val * (m - b.val) + d.val * (m - d.val) ≤ terMax m ∧
      (m = 10 → a.val * (m - a.val) + b.val * (m - b.val) + d.val * (m - d.val) = terMax m →
        a.val ∈ ({3, 4} : Finset ℕ) ∧ b.val ∈ ({3, 4} : Finset ℕ) ∧
        d.val ∈ ({3, 4} : Finset ℕ)) := by decide +kernel
  rw [score_eq, Fin.sum_univ_three]
  obtain ⟨le, eq⟩ := check ⟨(fibre s c 0).card, by omega⟩ ⟨(fibre s c 1).card, by omega⟩
    ⟨(fibre s c 2).card, by omega⟩ s.card (by simpa using hs) hc
  refine ⟨le, fun h e => ?_⟩
  rw [Fin.forall_fin_succ, Fin.forall_fin_two]
  exact eq h e

private theorem exchange {n q : ℕ} (s : Finset Row) (c : Row → Fin n → Fin q) :
    (∑ i ∈ s, ∑ j ∈ s, ∑ k, if c i k = c j k then (0 : ℕ) else 1) =
      ∑ k, score s (fun i => c i k) := by
  unfold score
  rw [sum_comm (s := univ) (t := s) (f := fun k i =>
    ∑ j ∈ s, if c i k = c j k then (0 : ℕ) else 1)]
  exact sum_congr rfl fun _ _ => sum_comm

private theorem section_bound (w : Row → Word)
    (hd : ∀ i j, i ≠ j → 9 ≤ distance (w i) (w j))
    (k : Fin 4) (a : Fin 2) {s : Finset Row} (sub : s ⊆ half w k a)
    (hs : s.card = 10 ∨ s.card = 11) : Balanced w k s := by
  let lower (i j : Row) : ℕ := if i = j then 0 else 9
  let bin (l : Fin 4) := score s (fun i => (w i).1 l)
  let ter (l : Fin 10) := score s (fun i => (w i).2 l)
  let rest := univ.erase k
  have fixed (i) (hi : i ∈ s) : (w i).1 k = a := (mem_filter.mp (sub hi)).2
  have zero : bin k = 0 := by
    refine sum_eq_zero fun i hi => sum_eq_zero fun j hj => ?_
    simp only [fixed i hi, fixed j hj, ↓reduceIte]
  have total : (∑ i ∈ s, ∑ j ∈ s, distance (w i) (w j)) =
      (∑ l ∈ rest, bin l) + ∑ l, ter l := by
    simp only [distance, sum_add_distrib]
    rw [exchange s (fun i => (w i).1), exchange s (fun i => (w i).2)]
    have hb := sum_erase_add univ bin (mem_univ k)
    rw [zero, add_zero] at hb
    exact congrArg (· + ∑ l, ter l) hb.symm
  have row (i) (hi : i ∈ s) : ∑ j ∈ s, lower i j = (s.card - 1) * 9 := by
    rw [← sum_erase_add s (lower i) hi]
    have h : ∑ j ∈ s.erase i, lower i j = (s.erase i).card * 9 := by
      exact sum_const_nat fun j hj => ite_eq_right (mem_erase.mp hj).1.symm
    rw [h, card_erase_of_mem hi]
    simp [lower]
  have low : (∑ i ∈ s, ∑ j ∈ s, lower i j) = s.card * ((s.card - 1) * 9) :=
    sum_const_nat row
  have per (i j : Row) (_ : j ∈ s) : lower i j ≤ distance (w i) (w j) := by
    by_cases h : i = j
    · simp [lower, h]
    · simpa [lower, h] using hd i j h
  have rows (i : Row) (_ : i ∈ s) := sum_le_sum (per i)
  have hlo := sum_le_sum rows
  have bits (l) (_ : l ∈ rest) : bin l ≤ binMax s.card :=
    (binary hs (fun i => (w i).1 l)).1
  have trits (l) (_ : l ∈ univ) : ter l ≤ terMax s.card :=
    (ternary hs (fun i => (w i).2 l)).1
  have hb := sum_le_sum bits
  have ht := sum_le_sum trits
  have cap : (∑ _l ∈ rest, binMax s.card) + (∑ _l : Fin 10, terMax s.card) ≤
      s.card * ((s.card - 1) * 9) := by
    rcases hs with h | h <;> simp [h, rest, card_erase_of_mem, binMax, terMax]
  have size : s.card = 10 := by
    rcases hs with h | h
    · exact h
    · simp [h, rest, card_erase_of_mem, binMax, terMax] at hb ht low total
      omega
  have beq := (sum_eq_sum_iff_of_le bits).mp (by omega)
  have teq := (sum_eq_sum_iff_of_le trits).mp (by omega)
  have req := (sum_eq_sum_iff_of_le rows).mp (by omega)
  refine ⟨size, fun l h => ?_, fun l => ?_, ?_⟩
  · exact (binary hs (fun i => (w i).1 l)).2 size (beq l (mem_erase.mpr ⟨h, mem_univ l⟩))
  · exact (ternary hs (fun i => (w i).2 l)).2 size (teq l (mem_univ l))
  · intro i hi j hj h
    simpa [lower, h] using ((sum_eq_sum_iff_of_le (per i)).mp (req i hi) j hj).symm

/-- Each binary half has exactly ten rows and attains equality. -/
theorem balanced_halves (w : Row → Word)
    (hd : ∀ i j, i ≠ j → 9 ≤ distance (w i) (w j)) (k : Fin 4) (a : Fin 2) :
    Balanced w k (half w k a) := by
  have cap (b : Fin 2) : (half w k b).card ≤ 10 := by
    by_contra ht
    obtain ⟨s, sub, hs⟩ := exists_subset_card_eq (show 11 ≤ (half w k b).card by omega)
    have h := (section_bound w hd k b sub (.inr hs)).1
    omega
  have total : (half w k 0).card + (half w k 1).card = 20 := by
    simpa [half, Fin.sum_univ_two] using sum_sizes univ (fun i => (w i).1 k)
  have size : ∀ b, (half w k b).card = 10 := by
    have := cap 0
    have := cap 1
    rw [Fin.forall_fin_two]
    omega
  exact section_bound w hd k a (Subset.refl _) (.inl (size a))

/-- The remaining finite obstruction is certified by the integer column inequalities. -/
theorem upper_of_noBalancedArray (hno : NoBalancedArray) {m : ℕ}
    (w : Fin m → Word) (hd : ∀ i j, i ≠ j → 9 ≤ distance (w i) (w j)) : m ≤ 19 := by
  by_contra ht
  let e : Row ↪ Fin m := Fin.castLEEmb (by omega)
  exact hno ⟨fun i => w (e i), balanced_halves _ fun i j h => hd _ _ (e.injective.ne h)⟩

end TruthMines.MixedHammingCodes.DistanceNine
