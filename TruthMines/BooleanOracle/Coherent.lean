-- SPDX-License-Identifier: MIT
module

public import TruthMines.BooleanOracle.Randomized

/-!
# Coherent membership queries

The query register has an address, one bit for the answer and arbitrary finite
workspace. Use real coordinates (real and imaginary parts can be separate
coordinates in the workspace). Between queries we require preservation of
length and distance. No uniformity hypothesis is needed for this finite result.
-/

@[expose] public section

namespace TruthMines.BooleanOracle
open Finset
open scoped BigOperators
noncomputable section

namespace Coherent
variable {U Z A I : Type}

abbrev Basis (U Z : Type) := U × Bool × Z
abbrev Vector (A : Type) := A → ℝ

def flip (b : U → Bool) (a : Basis U Z) : Basis U Z :=
  (a.1, a.2.1 ^^ b a.1, a.2.2)

lemma flip_twice (b : U → Bool) (a : Basis U Z) : flip b (flip b a) = a := by
  simp [flip]

def perm (b : U → Bool) : Basis U Z ≃ Basis U Z :=
  ⟨flip b, flip b, flip_twice b, flip_twice b⟩

def read (b : U → Bool) (x : Vector (Basis U Z)) : Vector (Basis U Z) :=
  fun a ↦ x (flip b a)

section Vectors
variable [Fintype A]

def weight (x : Vector A) : ℝ := ∑ a, (x a)^2
def sqDist (x y : Vector A) : ℝ := ∑ a, (x a - y a)^2

lemma weighted_triangle (x y z : Vector A) (t : ℝ) :
    t * sqDist x z ≤ (t+1) * (sqDist y z + t * sqDist x y) := by
  unfold sqDist
  rw [mul_sum, mul_sum, ← sum_add_distrib, mul_sum]
  apply sum_le_sum
  intro a _
  linarith only [sq_nonneg (t * (x a - y a) - (y a - z a))]

/-- Accept on a fixed subset of the final basis. -/
def measure (s : Finset A) (x : Vector A) : ℝ := ∑ a ∈ s, (x a)^2

lemma measure_bound (s : Finset A) {x y : Vector A} (hx : weight x = 1)
    (hy : weight y = 1) :
    (measure s x - measure s y)^2 ≤ 4 * sqDist x y := by
  have h1 : ∑ a ∈ s, (x a - y a)^2 ≤ sqDist x y :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ sq_nonneg _)
  have h2 : ∑ a ∈ s, (x a + y a)^2 ≤ 4 := by
    calc
      _ ≤ ∑ a, (x a + y a)^2 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ sq_nonneg _)
      _ ≤ ∑ a, (2 * (x a)^2 + 2 * (y a)^2) := by
        apply sum_le_sum
        intro a _
        linarith only [sq_nonneg (x a - y a)]
      _ = _ := by
        unfold weight at hx hy
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, hx, hy]
        norm_num
  have he : measure s x - measure s y = ∑ a ∈ s, (x a + y a) * (x a - y a) := by
    unfold measure
    rw [← sum_sub_distrib]
    exact sum_congr rfl (fun a _ ↦ by ring)
  rw [he]
  exact (sum_mul_sq_le_sq_mul_sq s (fun a ↦ x a + y a) (fun a ↦ x a - y a)).trans
    (mul_le_mul h2 h1 (sum_nonneg fun _ _ ↦ sq_nonneg _) (by norm_num))

end Vectors

variable [Fintype U] [Fintype Z]

lemma read_weight (b : U → Bool) (x : Vector (Basis U Z)) :
    weight (read b x) = weight x :=
  Fintype.sum_equiv (perm b) _ _ (fun _ ↦ rfl)

lemma read_dist (b : U → Bool) (x y : Vector (Basis U Z)) :
    sqDist (read b x) (read b y) = sqDist x y :=
  Fintype.sum_equiv (perm b) _ _ (fun _ ↦ rfl)

variable [Fintype I] {b : U → Bool} {v : I → U → Bool} {B : ℝ}

/-- Total displacement at one query, with the reference input vector fixed. -/
lemma one_query (hc : Close b v B) {x : Vector (Basis U Z)} (hx : weight x = 1) :
    ∑ i, sqDist (read b x) (read (v i) x) ≤ 4 * B := by
  have hterm (i : I) (a : Basis U Z) :
      (read b x a - read (v i) x a)^2 ≤
      miss (b a.1) (v i a.1) * (2 * (read b x a)^2 + 2 * (read (fun u ↦ !b u) x a)^2) := by
    by_cases he : b a.1 = v i a.1
    · simp [read, flip, he]
    · have hn : v i a.1 = !b a.1 := by
        cases h1 : b a.1 <;> cases h2 : v i a.1 <;> simp_all
      have hh : read (v i) x a = read (fun u ↦ !b u) x a := by simp [read,flip,hn]
      rw [hh, miss, ite_eq_right he, one_mul]
      linarith only [sq_nonneg (read b x a + read (fun u ↦ !b u) x a)]
  unfold sqDist
  rw [sum_comm]
  let w (a : Basis U Z) := 2 * (read b x a)^2 + 2 * (read (fun u ↦ !b u) x a)^2
  have hw : ∑ a, w a = 4 := by
    unfold w
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    change 2 * weight (read b x) + 2 * weight (read (fun u ↦ !b u) x) = 4
    rw [read_weight, read_weight, hx]; norm_num
  calc
    _ ≤ ∑ a, B * w a := by
      apply sum_le_sum
      intro a _
      refine (sum_le_sum (fun i _ ↦ hterm i a)).trans ?_
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (hc a.1) (by positivity)
    _ = _ := by rw [← mul_sum, hw, mul_comm]

structure Machine (U Z : Type) [Fintype U] [Fintype Z] where
  start : Vector (Basis U Z)
  unit : weight start = 1
  mix : ℕ → Vector (Basis U Z) → Vector (Basis U Z)
  length : ∀ t x, weight (mix t x) = weight x
  distance : ∀ t x y, sqDist (mix t x) (mix t y) = sqDist x y
  accept : Finset (Basis U Z)

namespace Machine
variable (M : Machine U Z)

def run (b : U → Bool) : ℕ → Vector (Basis U Z)
  | 0 => M.start
  | n+1 => M.mix n (read b (run b n))

lemma norm (b : U → Bool) (n : ℕ) : weight (M.run b n) = 1 := by
  induction n with
  | zero => exact M.unit
  | succ n ih => rw [run, M.length, read_weight, ih]

def probability (n : ℕ) (b : U → Bool) : ℝ := measure M.accept (M.run b n)

theorem hybrid (hc : Close b v B) (n : ℕ) :
    ∑ i, sqDist (M.run b n) (M.run (v i) n) ≤ (n : ℝ)^2 * (4 * B) := by
  induction n with
  | zero => simp [run, sqDist]
  | succ n ih =>
    simp only [run, M.distance, Nat.cast_succ]
    have h1 := one_query hc (M.norm b n)
    by_cases he : n = 0
    · subst n
      simpa [run] using h1
    have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero he
    have hv (i : I) := weighted_triangle (read b (M.run b n))
      (read (v i) (M.run b n)) (read (v i) (M.run (v i) n)) (n : ℝ)
    have h := sum_le_sum (s := univ) (fun i _ ↦ hv i)
    simp only [read_dist] at h
    rw [← mul_sum, ← mul_sum, sum_add_distrib, ← mul_sum] at h
    apply le_of_mul_le_mul_left _ hn
    refine h.trans ?_
    refine (mul_le_mul_of_nonneg_left
      (add_le_add ih (mul_le_mul_of_nonneg_left h1 hn.le)) (by positivity : 0 ≤ (n : ℝ)+1)).trans ?_
    exact le_of_eq (by ring)

/-- The sum of squared acceptance changes scales quadratically in the number
of queries but only linearly in the maximum exceptional set per address. -/
theorem probability_mass (hc : Close b v B) (n : ℕ) :
    ∑ i, (M.probability n (v i) - M.probability n b)^2 ≤ 16 * (n : ℝ)^2 * B := by
  calc
    _ ≤ ∑ i, 4 * sqDist (M.run b n) (M.run (v i) n) := by
      apply sum_le_sum
      intro i _
      unfold probability
      linarith only [measure_bound M.accept (M.norm b n) (M.norm (v i) n)]
    _ ≤ _ := by
      rw [← mul_sum]
      refine (mul_le_mul_of_nonneg_left (M.hybrid hc n) (by norm_num : (0:ℝ) ≤ 4)).trans ?_
      exact le_of_eq (by ring)

end Machine
end Coherent

end
end TruthMines.BooleanOracle
