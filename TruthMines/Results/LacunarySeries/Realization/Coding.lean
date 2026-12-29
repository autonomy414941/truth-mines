module

public import TruthMines.Results.LacunarySeries.Realization.Scaled

/-!
# Recursive construction of the two supports

At stage `n` add a digit at position `N n` to the input selected by
`ν n`. Encode the resulting increment of the form by a single digit of
the output at a position `M n` slightly farther to the right. The next
pair starts arbitrarily far beyond this one in multiplicative scale.
-/

@[expose] public section
noncomputable section

namespace TruthMines.LacunarySeries.Realization

open Filter
open scoped Classical Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The two streams of exponents with their partial sums. -/
structure Coding (b : ℕ) (c : Finset ι → ℕ) (ν : ℕ → ι) where
  N : ℕ → ℕ
  M : ℕ → ℕ
  k : ℕ → ℕ
  X : ℕ → ι → ℝ
  base : 1 < b
  initial : X 0 = fun _ => 1
  update : ∀ n, X (n+1) = bump (X n) (ν n) ((b : ℝ)⁻¹ ^ N n)
  ge_one : ∀ n i, 1 ≤ X n i
  shift : ∀ n, n < k n
  short : ∀ n, k n ≤ N n
  pair : ∀ n, M n = N n + k n
  growth : ∀ n, b ^ k n ≤ M n
  gap : ∀ n, (n+2) * M n ≤ N (n+1)
  code : ∀ n, (M n : ℝ) = (b : ℝ) ^ k n * slope c (ν n) (X n)

private structure State (b : ℕ) (ι : Type) where
  prev : ℕ
  x : ι → ℝ
  mem : ∀ i, x i ∈ scaled b
  ge : ∀ i, 1 ≤ x i

variable {b : ℕ} {c : Finset ι → ℕ} {ν : ℕ → ι}

theorem exists_coding (hb : 1 < b) (hc : Essential c) (ν : ℕ → ι) :
    Nonempty (Coding b c ν) := by
  choose k N M h using fun (n : ℕ) (s : State b ι) =>
    encode hb (scaled_slope c s.mem (ν n)) (slope_ge_one hc s.ge (ν n))
      (n+1 + (n+1)*s.prev)
  let step (n : ℕ) (s : State b ι) : State b ι := {
    prev := M n s
    x := bump s.x (ν n) ((b : ℝ)⁻¹ ^ N n s)
    mem := fun i => by
      apply (scaled b).add_mem (s.mem i)
      split
      · exact scaled_digit hb _
      · exact (scaled b).zero_mem
    ge := fun i => by
      apply (s.ge i).trans
      apply le_add_of_nonneg_right
      split <;> positivity
  }
  let init : State b ι := ⟨0,fun _ => 1,fun _ => (scaled b).one_mem,fun _ => le_rfl⟩
  let seq : ℕ → State b ι := Nat.rec init step
  exact ⟨{
    N := fun n => N n (seq n)
    M := fun n => M n (seq n)
    k := fun n => k n (seq n)
    X := fun n => (seq n).x
    base := hb
    initial := rfl
    update := fun _ => rfl
    ge_one := fun n => (seq n).ge
    shift := fun n => (Nat.le_add_right _ _).trans (h n (seq n)).1
    short := fun n => (h n (seq n)).2.1
    pair := fun n => (h n (seq n)).2.2.1
    growth := fun n => (h n (seq n)).2.2.2.1
    gap := fun n => (Nat.le_add_left _ _).trans
      ((h (n+1) (seq (n+1))).1.trans (h (n+1) (seq (n+1))).2.1)
    code := fun n => (h n (seq n)).2.2.2.2
  }⟩

namespace Coding

variable (A : Coding b c ν)

theorem N_pos (n : ℕ) : 0 < A.N n :=
  lt_of_le_of_lt (Nat.zero_le n) ((A.shift n).trans_le (A.short n))

theorem lt (n : ℕ) : A.N n < A.M n := by
  rw [A.pair]
  exact Nat.lt_add_of_pos_right (lt_of_le_of_lt (Nat.zero_le n) (A.shift n))

theorem M_pos (n : ℕ) : 0 < A.M n := (A.N_pos n).trans (A.lt n)

theorem M_le (n : ℕ) : A.M n ≤ 2 * A.N n := by
  rw [A.pair,two_mul]
  exact Nat.add_le_add_left (A.short n) _

theorem hadamard_N : Hadamard A.N 2 := by
  refine ⟨by norm_num, A.N_pos, fun n => ?_⟩
  exact_mod_cast (Nat.mul_le_mul (Nat.le_add_left 2 n) (A.lt n).le).trans (A.gap n)

theorem hadamard_M : Hadamard A.M 2 := by
  refine ⟨by norm_num, A.M_pos, fun n => ?_⟩
  exact_mod_cast (Nat.mul_le_mul_right _ (Nat.le_add_left 2 n)).trans
    ((A.gap n).trans (A.lt (n+1)).le)

theorem k_grows : Tendsto A.k atTop atTop :=
  tendsto_atTop_mono (fun n => (A.shift n).le) tendsto_id

end Coding

end TruthMines.LacunarySeries.Realization
