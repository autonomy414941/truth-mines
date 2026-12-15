module

public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.List.Count

/-!
# Images of letters under substitution

The substitution may erase letters. Growth is measured from the
specified starting letter, so unused symbols have no effect.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Cobham.Morphism

open Filter Finset
open scoped Classical

variable {A : Type} (σ : A → List A)

/-- The nth iterate of a substitution on one letter. -/
def word : ℕ → A → List A
  | 0, a => [a]
  | n+1, a => (word n a).flatMap σ

@[simp] theorem word_zero (a : A) : word σ 0 a = [a] := rfl

theorem word_add (m n : ℕ) (a : A) :
    word σ (m+n) a = (word σ m a).flatMap (word σ n) := by
  induction n with
  | zero =>
    simp only [Nat.add_zero]
    suffices ∀ l : List A, l.flatMap (word σ 0) = l from (this _).symm
    intro l
    induction l <;> simp_all
  | succ n ih =>
    rw [← Nat.add_assoc, word, ih, List.flatMap_assoc]
    rfl

def len (a : A) (n : ℕ) := (word σ n a).length

@[simp] theorem len_zero (a : A) : len σ a 0 = 1 := rfl

/-- Some exponential lower bound on infinitely many iterates. -/
def Exponential (a : A) : Prop :=
  ∃ r : ℝ, 1 < r ∧ ∃ᶠ n in atTop, r ^ n ≤ (len σ a n : ℝ)

/-- The substitution words are prefixes, with the indicated letter coding. -/
def Generates {B : Type} (a : A) (code : A → B) (d : ℕ → B) : Prop :=
  ∀ n i (h : i < (word σ n a).length), code (word σ n a)[i] = d i

def Reach (a b : A) : Prop := ∃ n, b ∈ word σ n a

theorem reach_self (a : A) : Reach σ a a := ⟨0,by simp⟩

variable {σ} {a b c : A}

theorem Reach.trans (h : Reach σ a b) (h' : Reach σ b c) : Reach σ a c := by
  obtain ⟨m,hm⟩ := h
  obtain ⟨n,hn⟩ := h'
  exact ⟨m+n,by rw [word_add]; exact List.mem_flatMap.mpr ⟨b,hm,hn⟩⟩

variable (σ) [Fintype A]

private theorem weighted_count (l : List A) (w : A → ℕ) :
    (l.map w).sum = ∑ b, l.count b * w b := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.count_cons, beq_iff_eq,
      add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul]
    simp [add_comm]

theorem sum_count (l : List A) : ∑ b, l.count b = l.length := by
  rw [← List.sum_toFinset_count_eq_length]
  exact (Finset.sum_subset (Finset.subset_univ _) fun b _ h =>
    List.count_eq_zero.mpr (by simpa using h)).symm

theorem len_add (a : A) (m n : ℕ) :
    len σ a (m+n) = ∑ b, (word σ m a).count b * len σ b n := by
  rw [len,word_add,List.length_flatMap,weighted_count]
  rfl

theorem count_add (a c : A) (m n : ℕ) : (word σ (m+n) a).count c =
    ∑ b, (word σ m a).count b * (word σ n b).count c := by
  rw [word_add, List.count_flatMap,weighted_count]
  rfl

def bound : ℕ := 1 + ∑ a, (σ a).length

theorem one_le_bound : 1 ≤ bound σ := Nat.le_add_right ..

theorem len_step (a : A) (n : ℕ) : len σ a (n+1) ≤ len σ a n * bound σ := by
  rw [len_add, show len σ a n = _ from (sum_count (word σ n a)).symm, Finset.sum_mul]
  refine Finset.sum_le_sum fun b _ => Nat.mul_le_mul_left _ ?_
  have h : len σ b 1 = (σ b).length := by simp [len,word]
  rw [h]
  exact (Finset.single_le_sum (f := fun b => (σ b).length) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ _)).trans (Nat.le_add_left _ _)

theorem len_upper (a : A) (n k : ℕ) : len σ a (n+k) ≤ len σ a n * bound σ ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, pow_succ, ← mul_assoc]
    exact (len_step ..).trans (Nat.mul_le_mul_right _ ih)

theorem len_le (a : A) (n : ℕ) : len σ a n ≤ bound σ ^ n := by
  simpa using len_upper σ a 0 n

variable {σ}

/-- A reachable letter cannot outgrow the starting letter at the same scale. -/
theorem Reach.compare (h : Reach σ a b) :
    ∃ C : ℕ, ∀ n, len σ b n ≤ len σ a n * C := by
  obtain ⟨m,hm⟩ := h
  refine ⟨bound σ ^ m,fun n => le_trans ?_ (len_upper σ a n m)⟩
  rw [Nat.add_comm,len_add]
  exact (Nat.le_mul_of_pos_left _ (List.count_pos_iff.mpr hm)).trans
    (Finset.single_le_sum (f := fun b => (word σ m a).count b * len σ b n)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ b))

end TruthMines.Cobham.Morphism
