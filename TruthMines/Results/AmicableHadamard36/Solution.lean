module

public import TruthMines.Results.AmicableHadamard36.Statement
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# An amicable Hadamard pair of order 36

Table 3 of Đoković, Kotsireas, Kumar, Ó Catháin and Seberry (arXiv:2612.12658)
lists 36 as the first open order for amicable pairs. We give both matrices and
prove the five matrix equalities by checking entries and row Hamming distances.
-/

namespace TruthMines.Results.AmicableHadamard36

open TruthMines.Results.SkewAndSymmetricHadamardOpenOrders

-- The least significant bit is column zero. A set bit represents a minus sign.
private def entry (x j : ℕ) : ℤ := if x.testBit j then -1 else 1

private def decode (r : Fin 36 → ℕ) : Matrix (Fin 36) (Fin 36) ℤ :=
  Matrix.of fun i j => entry (r i) j.val

private theorem signs (r : Fin 36 → ℕ) : IsPmOne (decode r) := by
  intro i j
  simp only [decode, Matrix.of_apply, entry]
  split <;> simp

private def weight (x : ℕ) : ℕ → ℕ :=
  Nat.rec 0 (fun n w => w + ((x >>> n) % 2))

private theorem weight_succ (x n : ℕ) :
    weight x (n + 1) = weight x n + if x.testBit n then 1 else 0 := by
  change weight x n + ((x >>> n) % 2) = _
  rw [Nat.testBit, Nat.one_and_eq_mod_two]
  rcases Nat.mod_two_eq_zero_or_one (x >>> n) with h | h <;> simp [h]

private theorem dot_eq (x y n : ℕ) :
    (∑ k : Fin n, entry x k.val * entry y k.val) = (n : ℤ) - 2 * weight (x ^^^ y) n := by
  induction n with
  | zero => simp [weight]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih, weight_succ, Nat.testBit_xor]
    have step (a b : Bool) :
        (if a then (-1 : ℤ) else 1) * (if b then -1 else 1) =
          1 - 2 * ((if a ^^ b then 1 else 0 : ℕ) : ℤ) := by
      cases a <;> cases b <;> decide
    unfold entry
    rw [step]
    push_cast
    ring

private theorem product (r s : Fin 36 → ℕ) (i j : Fin 36) :
    (decode r * (decode s).transpose) i j = 36 - 2 * (weight (r i ^^^ s j) 36 : ℤ) := by
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, decode, Matrix.of_apply, Nat.cast_ofNat]
    using dot_eq (r i) (s j) 36

-- The three groups of twelve rows in each matrix are cyclic shifts by twelve columns.
private def skewRows (i : Fin 36) : ℕ :=
  [0x6311008c0, 0xd9ff49481, 0x74bb35a23, 0xcd50e9a67, 0x0bb68420f, 0x8539ae193,
   0x475f93436, 0x5073e515c, 0x218d7905f, 0x5296fa1e3, 0xcad9303bd, 0xa993d57f2,
   0x1008c0631, 0xf49481d9f, 0xb35a2374b, 0x0e9a67cd5, 0x68420f0bb, 0x9ae193853,
   0xf93436475, 0x3e515c507, 0xd7905f218, 0x6fa1e3529, 0x9303bdcad, 0x3d57f2a99,
   0x8c0631100, 0x481d9ff49, 0xa2374bb35, 0xa67cd50e9, 0x20f0bb684, 0x1938539ae,
   0x436475f93, 0x15c5073e5, 0x05f218d79, 0x1e35296fa, 0x3bdcad930, 0x7f2a993d5].getD i.val 0

private def symRows (i : Fin 36) : ℕ :=
  [0xbc06f8629, 0x5dc8b44ca, 0x0b6b7e260, 0x52d4ea863, 0xde7286fa0, 0xfafc3c3fd,
   0x1cd7533ee, 0xe9b6f7572, 0xf4497bdf0, 0xcd51a1275, 0x8e9bba193, 0x5267b1118,
   0x6f8629bc0, 0x8b44ca5dc, 0xb7e2600b6, 0x4ea86352d, 0x286fa0de7, 0xc3c3fdfaf,
   0x7533ee1cd, 0x6f7572e9b, 0x97bdf0f44, 0x1a1275cd5, 0xbba1938e9, 0x7b1118526,
   0x629bc06f8, 0x4ca5dc8b4, 0x2600b6b7e, 0x86352d4ea, 0xfa0de7286, 0x3fdfafc3c,
   0x3ee1cd753, 0x572e9b6f7, 0xdf0f4497b, 0x275cd51a1, 0x1938e9bba, 0x1185267b1].getD i.val 0

set_option maxHeartbeats 4000000 in
private theorem checks : ∀ i j : Fin 36,
    entry (skewRows i) j.val + entry (skewRows j) i.val = (if i = j then 2 else 0) ∧
    entry (symRows j) i.val = entry (symRows i) j.val ∧
    weight (skewRows i ^^^ skewRows j) 36 = (if i = j then 0 else 18) ∧
    weight (symRows i ^^^ symRows j) 36 = (if i = j then 0 else 18) ∧
    weight (skewRows i ^^^ symRows j) 36 = weight (symRows i ^^^ skewRows j) 36 := by
  decide +kernel

/-- Order 36 of Problem 5 of Đoković et al., *Skew and symmetric Hadamard matrices*. -/
public theorem exists_amicable_hadamard_order_36 :
    Claim.exists_amicable_hadamard_order_36 := by
  refine ⟨decode skewRows, decode symRows, ⟨⟨signs _, ?_⟩, ?_⟩, ⟨⟨signs _, ?_⟩, ?_⟩, ?_⟩
  · ext i j
    rw [product, (checks i j).2.2.1]
    by_cases h : i = j <;> norm_num [Matrix.one_apply, h]
  · ext i j
    simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
      decode, Matrix.of_apply, (checks i j).1]
    split <;> norm_num
  · ext i j
    rw [product, (checks i j).2.2.2.1]
    by_cases h : i = j <;> norm_num [Matrix.one_apply, h]
  · ext i j
    exact (checks i j).2.1
  · ext i j
    rw [product, product, (checks i j).2.2.2.2]

end TruthMines.Results.AmicableHadamard36
