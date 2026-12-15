module

public import TruthMines.CircleFillingArea.Collar
public import Mathlib.Data.Nat.Dist
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# An integer square counting problem for the circle

The vertices are words of length `n` on the alphabet `0,…,n`. A step changes
each letter by at most one. Boundary words list distances along a cycle to
the first half of its vertices. The perimeter identity counts signed copies
of every edge.

The proposed count is modeled on Cossarini's conjecture for square-celled
surfaces (arXiv:2009.02415, Conjecture 1.3). We use integral chains and allow
collapsed steps. We use the count only as a hypothesis.
-/

@[expose] public noncomputable section

open Finset Real

namespace TruthMines.CircleFillingArea.Rectangles

open Grid

abbrev Word (n : ℕ) := Fin n → Fin (n+1)

def cycleWord (n i : ℕ) : Word n := fun j ↦
  ⟨min (Nat.dist i j.val) (2 * n - Nat.dist i j.val), by omega⟩

variable {n : ℕ}

def Step (x y : Word n) : Prop :=
  ∀ j, (x j).val ≤ (y j).val + 1 ∧ (y j).val ≤ (x j).val + 1

def Quad.unit (q : Quad (Word n)) : Prop :=
  Step q.a q.b ∧ Step q.b q.c ∧ Step q.d q.c ∧ Step q.a q.d

/-- At least `n(n-1)/2` squares for a cycle of length `2n`. -/
def SharpSquares : Prop :=
  ∀ (n N : ℕ) (Q : Fin N → Quad (Word n)), (∀ i, (Q i).unit) →
    (∑ i, (Q i).rim) = path (cycleWord n) (2*n) → n ^ 2 ≤ 2 * N + n

def encode (x : Fin n → ℝ) : Word n := fun j ↦
  ⟨min n ⌊(π / 2 - x j) / (π / n)⌋₊, by omega⟩

private lemma floor_step {x y : ℝ} (h : x ≤ y + 1) : ⌊x⌋₊ ≤ ⌊y⌋₊ + 1 := by
  by_cases hx : 0 ≤ x
  · have hl := Nat.floor_le hx
    have hu := Nat.lt_floor_add_one y
    have : (⌊x⌋₊ : ℝ) < ↑(⌊y⌋₊ + 1 + 1 : ℕ) := by push_cast; linarith
    exact Nat.le_of_lt_succ (by exact_mod_cast this)
  · simp [Nat.floor_of_nonpos (not_le.mp hx).le]

lemma encode_step (hn : 0 < n) {x y : Fin n → ℝ} (h : dist x y ≤ π / n) :
    Step (encode x) (encode y) := by
  have hp : 0 < π / n := by positivity
  intro j
  have hj := (dist_le_pi_dist x y j).trans h
  rw [Real.dist_eq, abs_le] at hj
  have h₁ := floor_step (show (π / 2 - x j) / (π / n) ≤ (π / 2 - y j) / (π / n) + 1 by
    rw [← sub_le_iff_le_add', ← sub_div, div_le_iff₀ hp]; linarith)
  have h₂ := floor_step (show (π / 2 - y j) / (π / n) ≤ (π / 2 - x j) / (π / n) + 1 by
    rw [← sub_le_iff_le_add', ← sub_div, div_le_iff₀ hp]; linarith)
  simp only [encode]
  omega

lemma word_dist (hn : 0 < n) {i : ℕ} (hi : i ≤ 2*n) (j : Fin n) :
    (π / 2 - wave n (coord (2*n) i) j) / (π / n) = ↑(cycleWord n i j).val := by
  have hle : Nat.dist i j.val ≤ 2 * n := by unfold Nat.dist; omega
  have he : |(i : ℝ) - ↑j.val| = ↑(Nat.dist i j.val) := by
    rcases le_total i j.val with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h)), Nat.dist_eq_sub_of_le h,
        Nat.cast_sub h, neg_sub]
    · rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h)), Nat.dist_eq_sub_of_le_right h,
        Nat.cast_sub h]
  rw [wave, triangleWave, sub_sub_cancel, circleDist, regularAnchors, coord, coord,
    ← sub_div, abs_div, Nat.abs_cast, he]
  simp only [cycleWord, Nat.cast_min, Nat.cast_sub hle]
  have hpos : 0 < ((2*n : ℕ) : ℝ) := by positivity
  rw [← div_self hpos.ne', ← sub_div, min_div_div_right hpos.le]
  push_cast
  field_simp

lemma encode_wave (hn : 0 < n) {i : ℕ} (hi : i ≤ 2*n) :
    encode (wave n (coord (2*n) i)) = cycleWord n i := by
  ext j
  simp only [encode, word_dist hn hi, Nat.floor_natCast]
  exact min_eq_right (Nat.le_of_lt_succ (cycleWord n i j).isLt)

lemma push_wave (hn : 0 < n) :
    push encode (samples (wave n) (2*n)) = path (cycleWord n) (2*n) := by
  rw [push_samples, samples, path, path]
  apply sum_congr rfl
  intro i hi
  simp only [Function.comp_apply, encode_wave hn (mem_range.mp hi).le,
    encode_wave hn (Nat.succ_le_of_lt (mem_range.mp hi))]

open Filter

/-- Only an asymptotic square count is needed. -/
def SquareLimit : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ (N : ℕ) (Q : Fin N → Quad (Word n)),
    (∀ i, (Q i).unit) → (∑ i, (Q i).rim) = path (cycleWord n) (2*n) →
    (1 - ε) * n ^ 2 ≤ 2 * (N : ℝ)

theorem SharpSquares.limit (H : SharpSquares) : SquareLimit := by
  intro ε hε
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1 / ε))]
    with n hn
  intro N Q hQ he
  have hc : (n : ℝ) ^ 2 ≤ 2 * (N : ℝ) + n := by exact_mod_cast H _ _ Q hQ he
  have hh : 1 ≤ n * ε := (div_le_iff₀ hε).mp hn
  nlinarith [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) n)]

theorem SquareLimit.bound (H : SquareLimit) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℝ, Fills (π / n) (samples (wave n) (2*n)) r →
      π ^ 2 / 2 - ε ≤ r := by
  filter_upwards [H (2 * ε / π ^ 2) (by positivity), eventually_gt_atTop 0] with n hh hn
  rintro r ⟨N, Q, hQ, hz, hc⟩
  have h₁ (i : Fin N) : ((Q i).map encode).unit := by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hQ i
    exact ⟨encode_step hn h₁, encode_step hn h₂, encode_step hn h₃, encode_step hn h₄⟩
  have h₂ : (∑ i, ((Q i).map encode).rim) = path (cycleWord n) (2*n) := by
    simp only [← push_rim, ← map_sum, hz, push_wave hn]
  have h₃ := hh N _ h₁ h₂
  refine le_trans ?_ hc
  field_simp at h₃ ⊢
  nlinarith

end TruthMines.CircleFillingArea.Rectangles
