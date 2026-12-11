import TruthMines.ValiantMatrixRigidity.CircuitSeparatorAndProductReductions
import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.Positivity

/-!
# Walsh–Hadamard Orthogonality and Alman–Williams Polynomial Non-Rigidity over Every Field

This module formalizes the algebraic properties of the `2 ^ n × 2 ^ n` Walsh–Hadamard transform
`H_n[x, y] = (-1)^{|x ∧ y|}` and proves the **Alman–Williams Polynomial Non-Rigidity Theorem**
(J. Alman and R. Williams, *Probabilistic rank and matrix rigidity*, STOC 2017, `arXiv:1611.05558`,
Theorem 1.1 and Section 3) uniformly over **every** field `F` (characteristic zero and arbitrary
prime characteristic `p`, without factorial division):

1. **Orthogonality & Full Rank (`char F ≠ 2`) vs. Characteristic-Two Collapse (`char F = 2`)**:
   `H_n * H_n = 2 ^ n • 1` (`walshHadamard_mul_self`), `(walshHadamard F n).rank = 2 ^ n` whenever
   `(2 : F) ≠ 0` (`walshHadamard_rank_eq_two_pow`), and `matrixRigidity (walshHadamard F n) 1 = 0`
   when `(2 : F) = 0` (`walshHadamard_charTwo_matrixRigidity_one`).
2. **Division-Free Integer Polynomial Slice Factorization**: via Pascal-recurrence integer
   basis coefficients `shiftedChooseCoeff` and `sliceSignCoeff`, constructs for every interval
   `[a, a + d]` an explicit matrix `sliceApproxMatrix F n a d` of rank at most
   `∑ i ∈ Finset.range (d + 1), n.choose i` matching `walshHadamard F n` on every entry with
   `a ≤ hammingOverlap x y ≤ a + d` (`sliceApproxMatrix_eq_walshHadamard_on_band`).
3. **Full Alman–Williams Row-Column Correction & Sublinear-Rank Non-Rigidity (`Theorem 1.1`)**:
   combines the integer polynomial slice on `[bMin, n - low]` with rank-one corrections on
   unbalanced Hamming-weight rows and columns (`almanWilliams_walshHadamard_combinatorial_bound`),
   and proves via pure rational Chernoff/Bernoulli bounds that for every `q ≥ 1` and every field `F`,
   modifying at most `O_q(N ^ (1 / q))` entries per row (total `O_q(N ^ (1 + 1 / q))`) drops the
   rank of `H_n` exponentially below `N = 2 ^ n` (`almanWilliams_walshHadamard_sublinear_nonrigidity`),
   ruling out Valiant's `(Ω(N / log log N), N ^ (1 + ε))` matrix-rigidity program for `H_n` over
   every field.
-/

set_option autoImplicit false

open scoped BigOperators Matrix

namespace TruthMines.ValiantMatrixRigidity

/-- The `n`-dimensional Boolean hypercube `{false, true} ^ n` of cardinality `2 ^ n`. -/
abbrev BoolCube (n : ℕ) : Type := Fin n → Bool

/-- Coordinate support `{i : Fin n | x i = true}` of a Boolean vector `x`. -/
def boolSupport {n : ℕ} (x : BoolCube n) : Finset (Fin n) :=
  (Finset.univ : Finset (Fin n)).filter (fun i => x i = true)

/-- Hamming weight `|x|` of a Boolean vector `x`. -/
def hammingWeight {n : ℕ} (x : BoolCube n) : ℕ :=
  (boolSupport x).card

/-- Coordinate intersection count `|x ∧ y| = |{i : Fin n | x i = true ∧ y i = true}|`. -/
def hammingOverlap {n : ℕ} (x y : BoolCube n) : ℕ :=
  (boolSupport x ∩ boolSupport y).card

/-- The `2 ^ n × 2 ^ n` Walsh–Hadamard matrix `H_n[x, y] = (-1) ^ |x ∧ y|` over any ring `R`. -/
def walshHadamard (R : Type*) [Ring R] (n : ℕ) : Matrix (BoolCube n) (BoolCube n) R :=
  Matrix.of (fun x y => (-1 : R) ^ hammingOverlap x y)

theorem card_boolCube (n : ℕ) : Fintype.card (BoolCube n) = 2 ^ n := by
  simp [BoolCube]

theorem hammingOverlap_comm {n : ℕ} (x y : BoolCube n) :
    hammingOverlap x y = hammingOverlap y x := by
  unfold hammingOverlap
  rw [Finset.inter_comm]

theorem hammingOverlap_le_hammingWeight_left {n : ℕ} (x y : BoolCube n) :
    hammingOverlap x y ≤ hammingWeight x :=
  Finset.card_le_card Finset.inter_subset_left

theorem hammingOverlap_le_hammingWeight_right {n : ℕ} (x y : BoolCube n) :
    hammingOverlap x y ≤ hammingWeight y :=
  Finset.card_le_card Finset.inter_subset_right

theorem walshHadamard_transpose (R : Type*) [Ring R] (n : ℕ) :
    (walshHadamard R n)ᵀ = walshHadamard R n := by
  ext x y
  simp [walshHadamard, hammingOverlap_comm]

theorem walshHadamard_charTwo_rank_le_one {F : Type*} [Field F] (hchar : (2 : F) = 0) (n : ℕ) :
    (walshHadamard F n).rank ≤ 1 := by
  have hneg : (-1 : F) = 1 := by
    calc
      (-1 : F) = -1 + 2 := by rw [hchar, add_zero]
      _ = 1 := by norm_num
  refine rank_le_of_hasFactorRankLe
    ⟨Matrix.of (fun (_ : BoolCube n) (_ : Fin 1) => (1 : F)),
     Matrix.of (fun (_ : Fin 1) (_ : BoolCube n) => (1 : F)), ?_⟩
  ext x y
  simp [walshHadamard, hneg, Matrix.mul_apply]

theorem walshHadamard_charTwo_matrixRigidity_one {F : Type*} [Field F] [DecidableEq F]
    (hchar : (2 : F) = 0) (n : ℕ) :
    matrixRigidity (walshHadamard F n) 1 = 0 :=
  (matrixRigidity_eq_zero_iff_rank_le _ _).mpr (walshHadamard_charTwo_rank_le_one hchar n)

/-- Orthogonality of the Walsh–Hadamard matrix over any commutative ring `R`:
`H_n * H_n = (2 ^ n) • 1`. -/
theorem walshHadamard_mul_self (R : Type*) [CommRing R] (n : ℕ) :
    walshHadamard R n * walshHadamard R n = ((2 : R) ^ n) • (1 : Matrix (BoolCube n) (BoolCube n) R) := by
  ext x z
  simp only [walshHadamard, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  have hterm : ∀ y : BoolCube n,
      (-1 : R) ^ hammingOverlap x y * (-1 : R) ^ hammingOverlap y z =
        ∏ i : Fin n,
          ((if x i && y i then (-1 : R) else 1) * (if y i && z i then (-1 : R) else 1)) := by
    intro y
    have hprod_left :
        ∏ i : Fin n, (if x i && y i then (-1 : R) else 1) = (-1 : R) ^ hammingOverlap x y := by
      rw [Finset.prod_ite]
      simp only [Finset.prod_const_one, mul_one, Finset.prod_const]
      congr 1
      unfold hammingOverlap boolSupport
      congr 1
      ext i
      cases x i <;> cases y i <;> simp
    have hprod_right :
        ∏ i : Fin n, (if y i && z i then (-1 : R) else 1) = (-1 : R) ^ hammingOverlap y z := by
      rw [Finset.prod_ite]
      simp only [Finset.prod_const_one, mul_one, Finset.prod_const]
      congr 1
      unfold hammingOverlap boolSupport
      congr 1
      ext i
      cases y i <;> cases z i <;> simp
    rw [Finset.prod_mul_distrib, hprod_left, hprod_right]
  simp_rw [hterm]
  have hprod_sum :
      (∑ y : BoolCube n, ∏ i : Fin n,
          (if x i && y i then (-1 : R) else 1) * (if y i && z i then (-1 : R) else 1)) =
        ∏ i : Fin n, ∑ b : Bool,
          (if x i && b then (-1 : R) else 1) * (if b && z i then (-1 : R) else 1) :=
    (Fintype.prod_sum (fun (i : Fin n) (b : Bool) =>
      (if x i && b then (-1 : R) else 1) * (if b && z i then (-1 : R) else 1))).symm
  rw [hprod_sum]
  by_cases hxz : x = z
  · subst hxz
    simp only [↓reduceIte, mul_one]
    have hfac : ∀ i : Fin n,
        (∑ b : Bool, (if x i && b then (-1 : R) else 1) * (if b && x i then (-1 : R) else 1)) = 2 := by
      intro i
      rw [Fintype.sum_bool]
      cases x i <;> norm_num
    simp_rw [hfac]
    simp
  · simp only [hxz, ↓reduceIte, mul_zero]
    have hex : ∃ i : Fin n, x i ≠ z i := by
      by_contra hall
      push Not at hall
      exact hxz (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    rw [Fintype.sum_bool]
    cases hxi : x i₀ <;> cases hzi : z i₀
    · exact False.elim (hi₀ (by rw [hxi, hzi]))
    · simp
    · simp
    · exact False.elim (hi₀ (by rw [hxi, hzi]))

/-- Over every field `F` with `(2 : F) ≠ 0` (including `ℚ`, `ℝ`, `ℂ`, and `ZMod 3`),
`walshHadamard F n` has full rank `2 ^ n`. -/
theorem walshHadamard_rank_eq_two_pow {F : Type*} [Field F] (hchar : (2 : F) ≠ 0) (n : ℕ) :
    (walshHadamard F n).rank = 2 ^ n := by
  apply le_antisymm
  · calc
      (walshHadamard F n).rank ≤ Fintype.card (BoolCube n) :=
        Matrix.rank_le_card_height (walshHadamard F n)
      _ = 2 ^ n := card_boolCube n
  · have hpow : ((2 : F) ^ n) ≠ 0 := pow_ne_zero n hchar
    let M : Matrix (BoolCube n) (BoolCube n) F := walshHadamard F n
    let Minv : Matrix (BoolCube n) (BoolCube n) F := (((2 : F) ^ n)⁻¹) • M
    have hmul : M * Minv = 1 := by
      dsimp [Minv, M]
      rw [Matrix.mul_smul, walshHadamard_mul_self, smul_smul, inv_mul_cancel₀ hpow, one_smul]
    have hone : (1 : Matrix (BoolCube n) (BoolCube n) F).rank = 2 ^ n := by
      rw [Matrix.rank_one, card_boolCube]
    calc
      2 ^ n = (M * Minv).rank := by rw [hmul, hone]
      _ ≤ min M.rank Minv.rank := Matrix.rank_mul_le M Minv
      _ ≤ M.rank := min_le_left _ _

/-! ### Division-Free Integer Polynomial Slice Factorization -/

/-- Integer expansion coefficients expressing `((w - a).choose j : ℤ)` for `w ≥ a` as a `ℤ`-linear
combination of `(w.choose i : ℤ)` for `0 ≤ i ≤ j`, constructed by Pascal recursion without
division. -/
def shiftedChooseCoeff : ℕ → ℕ → ℕ → ℤ
  | 0, j, i => if i = j then 1 else 0
  | _ + 1, 0, i => if i = 0 then 1 else 0
  | a + 1, j + 1, i =>
      shiftedChooseCoeff a (j + 1) i - (if i ≤ j then shiftedChooseCoeff (a + 1) j i else 0)

theorem sum_shiftedChooseCoeff_mul_choose :
    ∀ (a j w : ℕ), a ≤ w →
      ∑ i ∈ Finset.range (j + 1), shiftedChooseCoeff a j i * (w.choose i : ℤ) =
        ((w - a).choose j : ℤ)
  | 0, j, w, _ => by
      simp [shiftedChooseCoeff]
  | a + 1, 0, w, haw => by
      simp [shiftedChooseCoeff]
  | a + 1, j + 1, w, haw => by
      have hsub_eq : w - a = (w - (a + 1)) + 1 := by omega
      have hpascal : ((w - a).choose (j + 1) : ℤ) =
          ((w - (a + 1)).choose (j + 1) : ℤ) + ((w - (a + 1)).choose j : ℤ) := by
        rw [hsub_eq, Nat.choose_succ_succ]
        push_cast
        ring
      have hprev_a := sum_shiftedChooseCoeff_mul_choose a (j + 1) w (by omega)
      have hprev_j := sum_shiftedChooseCoeff_mul_choose (a + 1) j w haw
      have hext_j :
          ∑ i ∈ Finset.range (j + 2),
              (if i ≤ j then shiftedChooseCoeff (a + 1) j i else 0) * (w.choose i : ℤ) =
            ∑ i ∈ Finset.range (j + 1), shiftedChooseCoeff (a + 1) j i * (w.choose i : ℤ) := by
        rw [Finset.sum_range_succ]
        have hlast : ¬ (j + 1 ≤ j) := by omega
        simp only [hlast, ↓reduceIte, zero_mul, add_zero]
        refine Finset.sum_congr rfl ?_
        intro i hi
        have hle : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        simp [hle]
      calc
        ∑ i ∈ Finset.range (j + 2), shiftedChooseCoeff (a + 1) (j + 1) i * (w.choose i : ℤ)
          = (∑ i ∈ Finset.range (j + 2), shiftedChooseCoeff a (j + 1) i * (w.choose i : ℤ)) -
              (∑ i ∈ Finset.range (j + 2),
                (if i ≤ j then shiftedChooseCoeff (a + 1) j i else 0) * (w.choose i : ℤ)) := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl ?_
              intro i _
              simp only [shiftedChooseCoeff, sub_mul]
        _ = ((w - a).choose (j + 1) : ℤ) - ((w - (a + 1)).choose j : ℤ) := by
              rw [hprev_a, hext_j, hprev_j]
        _ = ((w - (a + 1)).choose (j + 1) : ℤ) := by linarith

/-- Integer coefficient of `w.choose i` (`0 ≤ i ≤ d`) in the degree-`d` polynomial matching
`(-1) ^ w` for every integer `w ∈ [a, a + d]`. -/
def sliceSignCoeff (a d i : ℕ) : ℤ :=
  (-1 : ℤ) ^ a * ∑ j ∈ Finset.Ico i (d + 1), (-2 : ℤ) ^ j * shiftedChooseCoeff a j i

theorem sum_sliceSignCoeff_eq_neg_one_pow {a d w : ℕ} (hlow : a ≤ w) (hhigh : w ≤ a + d) :
    ∑ i ∈ Finset.range (d + 1), sliceSignCoeff a d i * (w.choose i : ℤ) = (-1 : ℤ) ^ w := by
  unfold sliceSignCoeff
  have hpull :
      ∑ i ∈ Finset.range (d + 1),
          ((-1 : ℤ) ^ a * ∑ j ∈ Finset.Ico i (d + 1), (-2 : ℤ) ^ j * shiftedChooseCoeff a j i) *
            (w.choose i : ℤ) =
        (-1 : ℤ) ^ a *
          ∑ j ∈ Finset.range (d + 1), (-2 : ℤ) ^ j *
            (∑ i ∈ Finset.range (j + 1), shiftedChooseCoeff a j i * (w.choose i : ℤ)) := by
    rw [Finset.mul_sum]
    -- Compare both sides as double sums over `0 ≤ i ≤ j ≤ d`:
    trans (∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1),
        if i ≤ j then (-1 : ℤ) ^ a * ((-2 : ℤ) ^ j * shiftedChooseCoeff a j i * (w.choose i : ℤ))
        else 0)
    · refine Finset.sum_congr rfl ?_
      intro i hi
      have hi_le : i < d + 1 := Finset.mem_range.mp hi
      rw [mul_assoc, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_filter]
      have hflt : (Finset.range (d + 1)).filter (fun j => i ≤ j) = Finset.Ico i (d + 1) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
        omega
      rw [hflt]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro j hj
      have hj_lt : j < d + 1 := Finset.mem_range.mp hj
      rw [← Finset.sum_filter]
      have hflt : (Finset.range (d + 1)).filter (fun i => i ≤ j) = Finset.range (j + 1) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      rw [hflt, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      ring
  rw [hpull]
  have hinner :
      ∑ j ∈ Finset.range (d + 1), (-2 : ℤ) ^ j *
          (∑ i ∈ Finset.range (j + 1), shiftedChooseCoeff a j i * (w.choose i : ℤ)) =
        ∑ j ∈ Finset.range (d + 1), (-2 : ℤ) ^ j * ((w - a).choose j : ℤ) := by
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [sum_shiftedChooseCoeff_mul_choose a j w hlow]
  rw [hinner]
  have hsub_le : w - a + 1 ≤ d + 1 := by omega
  have htrunc :
      ∑ j ∈ Finset.range (d + 1), (-2 : ℤ) ^ j * ((w - a).choose j : ℤ) =
        ∑ j ∈ Finset.range (w - a + 1), (-2 : ℤ) ^ j * ((w - a).choose j : ℤ) := by
    symm
    refine Finset.sum_subset (Finset.range_mono hsub_le) ?_
    intro j _ hj
    rw [Finset.mem_range] at hj
    have hgt : w - a < j := by omega
    simp [Nat.choose_eq_zero_of_lt hgt]
  rw [htrunc]
  have hbinom := add_pow (-2 : ℤ) (1 : ℤ) (w - a)
  have hbinom' : (-1 : ℤ) ^ (w - a) =
      ∑ j ∈ Finset.range (w - a + 1), (-2 : ℤ) ^ j * ((w - a).choose j : ℤ) := by
    calc
      (-1 : ℤ) ^ (w - a) = (-2 + 1 : ℤ) ^ (w - a) := by norm_num
      _ = ∑ j ∈ Finset.range (w - a + 1),
            (-2 : ℤ) ^ j * (1 : ℤ) ^ (w - a - j) * ((w - a).choose j : ℤ) := hbinom
      _ = ∑ j ∈ Finset.range (w - a + 1), (-2 : ℤ) ^ j * ((w - a).choose j : ℤ) := by simp
  rw [← hbinom', ← pow_add, Nat.add_sub_of_le hlow]

/-- Subsets of `Fin n` of cardinality at most `d`. -/
def lowDegreeSubsets (n d : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Fin n)).powerset.filter (fun S => S.card ≤ d)

/-- Volume `∑_{i = 0}^d n.choose i` of the radius-`d` Hamming ball in `{0, 1} ^ n`. -/
def hammingBallCard (n d : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (d + 1), n.choose i

theorem card_lowDegreeSubsets (n d : ℕ) :
    (lowDegreeSubsets n d).card = hammingBallCard n d := by
  unfold lowDegreeSubsets hammingBallCard
  have hpart :
      (Finset.univ : Finset (Fin n)).powerset.filter (fun S => S.card ≤ d) =
        (Finset.range (d + 1)).biUnion
          (fun i => (Finset.univ : Finset (Fin n)).powersetCard i) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
      Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
    constructor
    · intro hle
      exact ⟨S.card, Nat.lt_succ_of_le hle, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact Nat.lt_succ_iff.mp hi
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl ?_
    intro i _
    simp
  · intro i _ j _ hij
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro S hSi hSj
    rw [Finset.mem_powersetCard] at hSi hSj
    exact hij (hSi.2.symm.trans hSj.2)

/-- Explicit low-rank polynomial-slice matrix matching `walshHadamard F n` whenever
`a ≤ hammingOverlap x y ≤ a + d`, over **any** field `F`. -/
def sliceApproxMatrix (F : Type*) [Field F] (n a d : ℕ) :
    Matrix (BoolCube n) (BoolCube n) F :=
  let A : Matrix (BoolCube n) { S // S ∈ lowDegreeSubsets n d } F :=
    Matrix.of (fun x S =>
      (sliceSignCoeff a d S.1.card : F) * (if S.1 ⊆ boolSupport x then 1 else 0))
  let B : Matrix { S // S ∈ lowDegreeSubsets n d } (BoolCube n) F :=
    Matrix.of (fun S y => if S.1 ⊆ boolSupport y then 1 else 0)
  A * B

theorem sliceApproxMatrix_rank_le (F : Type*) [Field F] (n a d : ℕ) :
    (sliceApproxMatrix F n a d).rank ≤ hammingBallCard n d := by
  let A : Matrix (BoolCube n) { S // S ∈ lowDegreeSubsets n d } F :=
    Matrix.of (fun x S =>
      (sliceSignCoeff a d S.1.card : F) * (if S.1 ⊆ boolSupport x then 1 else 0))
  let B : Matrix { S // S ∈ lowDegreeSubsets n d } (BoolCube n) F :=
    Matrix.of (fun S y => if S.1 ⊆ boolSupport y then 1 else 0)
  calc
    (A * B).rank ≤ Fintype.card { S // S ∈ lowDegreeSubsets n d } :=
      rank_le_of_factor_through_fintype A B
    _ = (lowDegreeSubsets n d).card := Fintype.card_coe _
    _ = hammingBallCard n d := card_lowDegreeSubsets n d

theorem sliceApproxMatrix_eq_walshHadamard_on_band {F : Type*} [Field F]
    {n a d : ℕ} {x y : BoolCube n}
    (hlow : a ≤ hammingOverlap x y) (hhigh : hammingOverlap x y ≤ a + d) :
    sliceApproxMatrix F n a d x y = walshHadamard F n x y := by
  unfold sliceApproxMatrix walshHadamard
  simp only [Matrix.mul_apply, Matrix.of_apply]
  have hcoe := Finset.sum_coe_sort (lowDegreeSubsets n d)
    (fun S : Finset (Fin n) =>
      ((sliceSignCoeff a d S.card : F) * (if S ⊆ boolSupport x then 1 else 0)) *
        (if S ⊆ boolSupport y then 1 else 0))
  rw [hcoe]
  -- Group `S ∈ lowDegreeSubsets n d` by cardinality `i ∈ Finset.range (d + 1)`:
  have hpart :
      lowDegreeSubsets n d =
        (Finset.range (d + 1)).biUnion
          (fun i => (Finset.univ : Finset (Fin n)).powersetCard i) := by
    ext S
    simp only [lowDegreeSubsets, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ,
      true_and, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
    constructor
    · intro h
      exact ⟨S.card, Nat.lt_succ_of_le h, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact Nat.lt_succ_iff.mp hi
  rw [hpart, Finset.sum_biUnion]
  · have hlayer : ∀ i ∈ Finset.range (d + 1),
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard i,
            ((sliceSignCoeff a d S.card : F) * (if S ⊆ boolSupport x then 1 else 0)) *
              (if S ⊆ boolSupport y then 1 else 0) =
          (sliceSignCoeff a d i : F) * ((hammingOverlap x y).choose i : F) := by
      intro i _
      have hsimp :
          ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard i,
              ((sliceSignCoeff a d S.card : F) * (if S ⊆ boolSupport x then 1 else 0)) *
                (if S ⊆ boolSupport y then 1 else 0) =
            ∑ S ∈ ((Finset.univ : Finset (Fin n)).powersetCard i).filter
                (fun S => S ⊆ boolSupport x ∩ boolSupport y),
              (sliceSignCoeff a d i : F) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl ?_
        intro S hS
        have hcardS : S.card = i := (Finset.mem_powersetCard.mp hS).2
        rw [hcardS]
        have hxy : S ⊆ boolSupport x ∩ boolSupport y ↔ S ⊆ boolSupport x ∧ S ⊆ boolSupport y :=
          Finset.subset_inter_iff
        by_cases hx : S ⊆ boolSupport x <;> by_cases hy : S ⊆ boolSupport y <;>
          simp [hx, hy, hxy]
      rw [hsimp, Finset.sum_const, nsmul_eq_mul, mul_comm]
      congr 1
      have hflt_eq :
          ((Finset.univ : Finset (Fin n)).powersetCard i).filter
              (fun S => S ⊆ boolSupport x ∩ boolSupport y) =
            (boolSupport x ∩ boolSupport y).powersetCard i := by
        ext S
        simp [Finset.mem_powersetCard, and_comm]
      rw [hflt_eq, Finset.card_powersetCard]
      rfl
    rw [Finset.sum_congr rfl hlayer]
    have hcast :
        ∑ i ∈ Finset.range (d + 1),
            (sliceSignCoeff a d i : F) * ((hammingOverlap x y).choose i : F) =
          ((∑ i ∈ Finset.range (d + 1),
            sliceSignCoeff a d i * ((hammingOverlap x y).choose i : ℤ) : ℤ) : F) := by
      push_cast
      rfl
    rw [hcast, sum_sliceSignCoeff_eq_neg_one_pow hlow hhigh]
    push_cast
    rfl
  · intro i _ j _ hij
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro S hSi hSj
    rw [Finset.mem_powersetCard] at hSi hSj
    exact hij (hSi.2.symm.trans hSj.2)

/-- **Uniform Polynomial-Slice Non-Rigidity Inequality over Every Field**:
for any `a, d : ℕ` and any field `F`, `matrixRigidity (walshHadamard F n) (hammingBallCard n d)`
is bounded by the number of pairs `(x, y)` whose Hamming overlap lies outside `[a, a + d]`. -/
theorem walshHadamard_slice_matrixRigidity_le (F : Type*) [Field F] [DecidableEq F]
    (n a d : ℕ) :
    matrixRigidity (walshHadamard F n) (hammingBallCard n d) ≤
      ((Finset.univ : Finset (BoolCube n × BoolCube n)).filter
        (fun p => hammingOverlap p.1 p.2 < a ∨ a + d < hammingOverlap p.1 p.2)).card := by
  refine le_trans (matrixRigidity_le_of_rank_le (walshHadamard F n)
    (sliceApproxMatrix F n a d) (sliceApproxMatrix_rank_le F n a d)) ?_
  unfold matrixMismatchCard
  refine Finset.card_le_card ?_
  intro p hp
  have hne : walshHadamard F n p.1 p.2 ≠ sliceApproxMatrix F n a d p.1 p.2 :=
    (Finset.mem_filter.mp hp).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ p, ?_⟩
  by_contra hband
  push Not at hband
  exact hne (sliceApproxMatrix_eq_walshHadamard_on_band hband.1 hband.2).symm

/-! ### Row-Column Rank-One Correction & Alman–Williams Theorem 1.1 -/

/-- Matrix obtained from `L₀` by overwriting rows in `Rbad` and columns in `Cbad` with `M`. -/
def rowColCorrectedMatrix {I J F : Type*} [DecidableEq I] [DecidableEq J]
    (M Lbase : Matrix I J F) (Rbad : Finset I) (Cbad : Finset J) : Matrix I J F :=
  Matrix.of (fun i j => if i ∈ Rbad then M i j else if j ∈ Cbad then M i j else Lbase i j)

theorem rank_rowColCorrectedMatrix_le {I J F : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] [Field F]
    (M Lbase : Matrix I J F) (Rbad : Finset I) (Cbad : Finset J) :
    (rowColCorrectedMatrix M Lbase Rbad Cbad).rank ≤ Lbase.rank + Rbad.card + Cbad.card := by
  let rowFix : Matrix I J F :=
    Matrix.of (fun (i : I) (r : { i // i ∈ Rbad }) => if i = r.1 then (1 : F) else 0) *
      Matrix.of (fun (r : { i // i ∈ Rbad }) j => M r.1 j - Lbase r.1 j)
  let colFix : Matrix I J F :=
    Matrix.of (fun i (c : { j // j ∈ Cbad }) =>
      if i ∈ Rbad then 0 else M i c.1 - Lbase i c.1) *
      Matrix.of (fun (c : { j // j ∈ Cbad }) j => if c.1 = j then (1 : F) else 0)
  have hdecomp : rowColCorrectedMatrix M Lbase Rbad Cbad = Lbase + rowFix + colFix := by
    ext i j
    simp only [rowColCorrectedMatrix, Matrix.add_apply, Matrix.of_apply, rowFix, colFix,
      Matrix.mul_apply]
    have hcoeR := Finset.sum_coe_sort Rbad
      (fun r : I => (if i = r then (1 : F) else 0) * (M r j - Lbase r j))
    have hcoeC := Finset.sum_coe_sort Cbad
      (fun c : J => (if i ∈ Rbad then 0 else M i c - Lbase i c) * (if c = j then (1 : F) else 0))
    rw [hcoeR, hcoeC]
    by_cases hi : i ∈ Rbad
    · have hr : ∑ r ∈ Rbad, (if i = r then (1 : F) else 0) * (M r j - Lbase r j) =
          M i j - Lbase i j := by
        rw [← Finset.add_sum_erase Rbad _ hi]
        simp only [↓reduceIte, one_mul]
        have hz : ∑ x ∈ Rbad.erase i, (if i = x then (1 : F) else 0) * (M x j - Lbase x j) = 0 := by
          refine Finset.sum_eq_zero ?_
          intro x hx
          have hne : i ≠ x := (Finset.mem_erase.mp hx).1.symm
          simp [hne]
        rw [hz, add_zero]
      simp only [hi, ↓reduceIte, zero_mul, Finset.sum_const_zero, add_zero]
      rw [hr]
      ring
    · simp only [hi, ↓reduceIte]
      have hr : ∑ r ∈ Rbad, (if i = r then (1 : F) else 0) * (M r j - Lbase r j) = 0 := by
        refine Finset.sum_eq_zero ?_
        intro r hr_mem
        have hne : i ≠ r := fun h => hi (h ▸ hr_mem)
        simp [hne]
      by_cases hj : j ∈ Cbad
      · have hc : ∑ c ∈ Cbad, (M i c - Lbase i c) * (if c = j then (1 : F) else 0) =
            M i j - Lbase i j := by
          rw [← Finset.add_sum_erase Cbad _ hj]
          simp only [↓reduceIte, mul_one]
          have hz : ∑ x ∈ Cbad.erase j, (M i x - Lbase i x) * (if x = j then (1 : F) else 0) = 0 := by
            refine Finset.sum_eq_zero ?_
            intro x hx
            have hne : x ≠ j := (Finset.mem_erase.mp hx).1
            simp [hne]
          rw [hz, add_zero]
        simp only [hj, ↓reduceIte]
        rw [hr, hc]
        ring
      · have hc : ∑ c ∈ Cbad, (M i c - Lbase i c) * (if c = j then (1 : F) else 0) = 0 := by
          refine Finset.sum_eq_zero ?_
          intro c hc_mem
          have hne : c ≠ j := fun h => hj (h ▸ hc_mem)
          simp [hne]
        simp only [hj, ↓reduceIte]
        rw [hr, hc]
        ring
  rw [hdecomp]
  have hrow : rowFix.rank ≤ Rbad.card := by
    calc
      rowFix.rank ≤ Fintype.card { i // i ∈ Rbad } := rank_le_of_factor_through_fintype _ _
      _ = Rbad.card := Fintype.card_coe Rbad
  have hcol : colFix.rank ≤ Cbad.card := by
    calc
      colFix.rank ≤ Fintype.card { j // j ∈ Cbad } := rank_le_of_factor_through_fintype _ _
      _ = Cbad.card := Fintype.card_coe Cbad
  calc
    (Lbase + rowFix + colFix).rank ≤ (Lbase + rowFix).rank + colFix.rank :=
      rank_add_le_add (Lbase + rowFix) colFix
    _ ≤ Lbase.rank + rowFix.rank + colFix.rank :=
      Nat.add_le_add_right (rank_add_le_add Lbase rowFix) _
    _ ≤ Lbase.rank + Rbad.card + Cbad.card :=
      Nat.add_le_add (Nat.add_le_add_left hrow _) hcol

/-- Unbalanced vectors in `BoolCube n` whose Hamming weight lies outside `[low, n - low]`. -/
def unbalancedCubeVecs (n low : ℕ) : Finset (BoolCube n) :=
  (Finset.univ : Finset (BoolCube n)).filter
    (fun x => hammingWeight x < low ∨ n - low < hammingWeight x)

theorem card_hammingWeight_lt_le {n low : ℕ} (hpos : 1 ≤ low) :
    ((Finset.univ : Finset (BoolCube n)).filter (fun x => hammingWeight x < low)).card ≤
      hammingBallCard n (low - 1) := by
  have hbij :
      ((Finset.univ : Finset (BoolCube n)).filter (fun x => hammingWeight x < low)).card ≤
        (lowDegreeSubsets n (low - 1)).card := by
    refine Finset.card_le_card_of_injOn boolSupport ?_ ?_
    · intro x hx
      have hlt : (boolSupport x).card < low :=
        (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨?_, by omega⟩)
      exact Finset.mem_powerset.mpr (Finset.subset_univ _)
    · intro x _ y _ hxy
      funext i
      have hiff : i ∈ boolSupport x ↔ i ∈ boolSupport y := by rw [hxy]
      simp only [boolSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hiff
      cases hxi : x i <;> cases hyi : y i <;> simp_all
  rwa [card_lowDegreeSubsets] at hbij

theorem card_unbalancedCubeVecs_le {n low : ℕ} (hpos : 1 ≤ low) (hlow : low ≤ n) :
    (unbalancedCubeVecs n low).card ≤ 2 * hammingBallCard n (low - 1) := by
  let LowSet := (Finset.univ : Finset (BoolCube n)).filter (fun x => hammingWeight x < low)
  let HighSet := (Finset.univ : Finset (BoolCube n)).filter (fun x => n - low < hammingWeight x)
  have hsub : unbalancedCubeVecs n low ⊆ LowSet ∪ HighSet := by
    intro x hx
    rcases (Finset.mem_filter.mp hx).2 with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩)
  have hflip : HighSet.card ≤ LowSet.card := by
    refine Finset.card_le_card_of_injOn (fun x : BoolCube n => fun i => !x i) ?_ ?_
    · intro x hx
      have hgt : n - low < hammingWeight x :=
        (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
      have hcomp : boolSupport (fun i => !x i) = (Finset.univ : Finset (Fin n)) \ boolSupport x := by
        ext i
        cases x i <;> simp [boolSupport]
      have hw : hammingWeight (fun i => !x i) = n - hammingWeight x := by
        unfold hammingWeight
        rw [hcomp, Finset.card_sdiff_of_subset (Finset.subset_univ _),
          Finset.card_univ, Fintype.card_fin]
      have hle_n : hammingWeight x ≤ n := by
        unfold hammingWeight
        exact le_trans (Finset.card_le_univ _) (by simp)
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      change hammingWeight (fun i => !x i) < low
      rw [hw]
      omega
    · intro x _ y _ hxy
      funext i
      have hi : (!x i) = (!y i) := congrFun hxy i
      cases hxi : x i <;> cases hyi : y i <;> simp_all
  calc
    (unbalancedCubeVecs n low).card ≤ (LowSet ∪ HighSet).card := Finset.card_le_card hsub
    _ ≤ LowSet.card + HighSet.card := Finset.card_union_le _ _
    _ ≤ LowSet.card + LowSet.card := Nat.add_le_add_left hflip _
    _ = 2 * LowSet.card := by ring
    _ ≤ 2 * hammingBallCard n (low - 1) := Nat.mul_le_mul_left 2 (card_hammingWeight_lt_le hpos)

theorem hammingBallCard_mono_upper {m m' d : ℕ} (h : m ≤ m') :
    hammingBallCard m d ≤ hammingBallCard m' d :=
  Finset.sum_le_sum (fun i _ => Nat.choose_le_choose i h)

/-- Combinatorial injection bounding the number of balanced vectors `y` (`low ≤ |y|`) that have
small overlap `|x ∧ y| < bMin` with a fixed balanced vector `x` (`low ≤ |x| ≤ n - low`). -/
theorem balancedLowOverlap_card_le {n low bMin : ℕ}
    (hbPos : 1 ≤ bMin) (hbLe : 2 * low ≤ n + bMin - 1 → True)
    (hlow_le : 2 * low ≤ n) (_hbLow : bMin ≤ low)
    {x : BoolCube n} (hxLow : low ≤ hammingWeight x) (hxHigh : hammingWeight x ≤ n - low) :
    ((Finset.univ : Finset (BoolCube n)).filter
      (fun y => low ≤ hammingWeight y ∧ hammingOverlap x y < bMin)).card ≤
      hammingBallCard (n - low) (bMin - 1) *
        hammingBallCard (n - low) (n - 2 * low + bMin - 1) := by
  let _ := hbLe
  let Sx : Finset (Fin n) := boolSupport x
  let Sxc : Finset (Fin n) := (Finset.univ : Finset (Fin n)) \ Sx
  have hSx_card : Sx.card ≤ n - low := hxHigh
  have hSxc_card : Sxc.card ≤ n - low := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    change n - hammingWeight x ≤ n - low
    omega
  let BallU : Finset (Finset (Fin n)) := Sx.powerset.filter (fun U => U.card ≤ bMin - 1)
  let BallV : Finset (Finset (Fin n)) :=
    Sxc.powerset.filter (fun V => V.card ≤ n - 2 * low + bMin - 1)
  have hcardU : BallU.card ≤ hammingBallCard (n - low) (bMin - 1) := by
    have hpart : BallU.card = hammingBallCard Sx.card (bMin - 1) := by
      unfold hammingBallCard
      have hp : BallU = (Finset.range (bMin - 1 + 1)).biUnion (fun i => Sx.powersetCard i) := by
        ext U
        simp only [BallU, Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion,
          Finset.mem_range, Finset.mem_powersetCard]
        constructor
        · rintro ⟨hsub, hle⟩
          exact ⟨U.card, Nat.lt_succ_of_le hle, hsub, rfl⟩
        · rintro ⟨i, hi, hsub, rfl⟩
          exact ⟨hsub, Nat.lt_succ_iff.mp hi⟩
      rw [hp, Finset.card_biUnion]
      · refine Finset.sum_congr rfl ?_
        intro i _
        simp
      · intro i _ j _ hij
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro U hUi hUj
        rw [Finset.mem_powersetCard] at hUi hUj
        exact hij (hUi.2.symm.trans hUj.2)
    rw [hpart]
    exact hammingBallCard_mono_upper hSx_card
  have hcardV : BallV.card ≤ hammingBallCard (n - low) (n - 2 * low + bMin - 1) := by
    have hpart : BallV.card = hammingBallCard Sxc.card (n - 2 * low + bMin - 1) := by
      unfold hammingBallCard
      have hp : BallV =
          (Finset.range (n - 2 * low + bMin - 1 + 1)).biUnion (fun i => Sxc.powersetCard i) := by
        ext V
        simp only [BallV, Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion,
          Finset.mem_range, Finset.mem_powersetCard]
        constructor
        · rintro ⟨hsub, hle⟩
          exact ⟨V.card, Nat.lt_succ_of_le hle, hsub, rfl⟩
        · rintro ⟨i, hi, hsub, rfl⟩
          exact ⟨hsub, Nat.lt_succ_iff.mp hi⟩
      rw [hp, Finset.card_biUnion]
      · refine Finset.sum_congr rfl ?_
        intro i _
        simp
      · intro i _ j _ hij
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro V hVi hVj
        rw [Finset.mem_powersetCard] at hVi hVj
        exact hij (hVi.2.symm.trans hVj.2)
    rw [hpart]
    exact hammingBallCard_mono_upper hSxc_card
  have hinj :
      ((Finset.univ : Finset (BoolCube n)).filter
        (fun y => low ≤ hammingWeight y ∧ hammingOverlap x y < bMin)).card ≤
        (BallU ×ˢ BallV).card := by
    refine Finset.card_le_card_of_injOn
      (fun y : BoolCube n => (Sx ∩ boolSupport y, Sxc \ boolSupport y)) ?_ ?_
    · intro y hy
      obtain ⟨hyLow, hyOv⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
      refine Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨?_, ?_⟩)
      · refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_left, ?_⟩
        change hammingOverlap x y ≤ bMin - 1
        omega
      · refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.sdiff_subset, ?_⟩
        -- `|Sxc \ Sy| + |Sy| = |Sxc| + |Sx ∩ Sy|`!
        have hpart_y : (Sx ∩ boolSupport y).card + (Sxc ∩ boolSupport y).card = hammingWeight y := by
          have hunion : (Sx ∩ boolSupport y) ∪ (Sxc ∩ boolSupport y) = boolSupport y := by
            ext i
            simp only [Finset.mem_union, Finset.mem_inter, Sxc, Finset.mem_sdiff, Finset.mem_univ,
              true_and]
            by_cases hxi : i ∈ Sx <;> simp [hxi]
          have hdisj : Disjoint (Sx ∩ boolSupport y) (Sxc ∩ boolSupport y) := by
            rw [Finset.disjoint_left]
            intro i hi1 hi2
            simp only [Finset.mem_inter, Sxc, Finset.mem_sdiff] at hi1 hi2
            exact hi2.1.2 hi1.1
          rw [← Finset.card_union_of_disjoint hdisj, hunion]
          rfl
        have hsdiff_y : (Sxc \ boolSupport y).card + (Sxc ∩ boolSupport y).card = Sxc.card :=
          Finset.card_sdiff_add_card_inter Sxc (boolSupport y)
        have hov : (Sx ∩ boolSupport y).card = hammingOverlap x y := rfl
        change (Sxc \ boolSupport y).card ≤ n - 2 * low + bMin - 1
        omega
    · intro y₁ _ y₂ _ hpair
      have hU : Sx ∩ boolSupport y₁ = Sx ∩ boolSupport y₂ := congrArg Prod.fst hpair
      have hV : Sxc \ boolSupport y₁ = Sxc \ boolSupport y₂ := congrArg Prod.snd hpair
      funext i
      by_cases hxi : x i = true
      · have hiSx : i ∈ Sx := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi⟩
        have hiff : i ∈ Sx ∩ boolSupport y₁ ↔ i ∈ Sx ∩ boolSupport y₂ := by rw [hU]
        simp only [Finset.mem_inter, hiSx, true_and, boolSupport, Finset.mem_filter,
          Finset.mem_univ] at hiff
        cases hy₁ : y₁ i <;> cases hy₂ : y₂ i <;> simp_all
      · have hiSxc : i ∈ Sxc := by
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, ?_⟩
          simp [Sx, boolSupport, hxi]
        have hiff : i ∈ Sxc \ boolSupport y₁ ↔ i ∈ Sxc \ boolSupport y₂ := by rw [hV]
        simp only [Finset.mem_sdiff, hiSxc, true_and, boolSupport, Finset.mem_filter,
          Finset.mem_univ] at hiff
        cases hy₁ : y₁ i <;> cases hy₂ : y₂ i <;> simp_all
  calc
    ((Finset.univ : Finset (BoolCube n)).filter
        (fun y => low ≤ hammingWeight y ∧ hammingOverlap x y < bMin)).card
      ≤ (BallU ×ˢ BallV).card := hinj
    _ = BallU.card * BallV.card := Finset.card_product BallU BallV
    _ ≤ hammingBallCard (n - low) (bMin - 1) *
          hammingBallCard (n - low) (n - 2 * low + bMin - 1) :=
        Nat.mul_le_mul hcardU hcardV

/-- **Alman–Williams (STOC 2017) Combinatorial Master Decomposition over Every Field**:
for every field `F` and parameters `1 ≤ bMin ≤ low` with `2 * low ≤ n`, there exists a matrix
`L` over `F` of rank at most
`hammingBallCard n (n - low - bMin) + 4 * hammingBallCard n (low - 1)` such that every row of
`walshHadamard F n - L` has at most
`hammingBallCard (n - low) (bMin - 1) * hammingBallCard (n - low) (n - 2 * low + bMin - 1)`
nonzero entries. -/
theorem almanWilliams_walshHadamard_combinatorial_bound (F : Type*) [Field F] [DecidableEq F]
    {n low bMin : ℕ} (hbPos : 1 ≤ bMin) (hbLow : bMin ≤ low) (hlow : 2 * low ≤ n) :
    ∃ L : Matrix (BoolCube n) (BoolCube n) F,
      L.rank ≤ hammingBallCard n (n - low - bMin) + 4 * hammingBallCard n (low - 1) ∧
      HasRowSparsityLe
        (hammingBallCard (n - low) (bMin - 1) *
          hammingBallCard (n - low) (n - 2 * low + bMin - 1))
        (walshHadamard F n - L) := by
  let d := n - low - bMin
  let Lbase := sliceApproxMatrix F n bMin d
  let Bad := unbalancedCubeVecs n low
  let L := rowColCorrectedMatrix (walshHadamard F n) Lbase Bad Bad
  refine ⟨L, ?_, ?_⟩
  · have hr0 : Lbase.rank ≤ hammingBallCard n d := sliceApproxMatrix_rank_le F n bMin d
    have hbad : Bad.card ≤ 2 * hammingBallCard n (low - 1) :=
      card_unbalancedCubeVecs_le (le_trans hbPos hbLow) (by omega)
    have hrc := rank_rowColCorrectedMatrix_le (walshHadamard F n) Lbase Bad Bad
    change (rowColCorrectedMatrix (walshHadamard F n) Lbase Bad Bad).rank ≤
      hammingBallCard n d + 4 * hammingBallCard n (low - 1)
    omega
  · intro x
    by_cases hx : x ∈ Bad
    · have hemp :
          (Finset.univ : Finset (BoolCube n)).filter
            (fun y => (walshHadamard F n - L) x y ≠ 0) = ∅ := by
        ext y
        simp [L, rowColCorrectedMatrix, hx]
      rw [hemp]
      simp
    · simp only [Bad, unbalancedCubeVecs, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      push Not at hx
      have hsub :
          (Finset.univ : Finset (BoolCube n)).filter
              (fun y => (walshHadamard F n - L) x y ≠ 0) ⊆
            (Finset.univ : Finset (BoolCube n)).filter
              (fun y => low ≤ hammingWeight y ∧ hammingOverlap x y < bMin) := by
        intro y hy
        have hne : (walshHadamard F n - L) x y ≠ 0 := (Finset.mem_filter.mp hy).2
        have hy_not_bad : y ∉ Bad := by
          intro hyb
          have hz : (walshHadamard F n - L) x y = 0 := by
            have hx_not : x ∉ Bad := by
              simp [Bad, unbalancedCubeVecs, not_lt.mpr hx.1, not_lt.mpr hx.2]
            simp [L, rowColCorrectedMatrix, hx_not, hyb]
          exact hne hz
        have hy_bal : low ≤ hammingWeight y ∧ hammingWeight y ≤ n - low := by
          simp only [Bad, unbalancedCubeVecs, Finset.mem_filter, Finset.mem_univ,
            true_and] at hy_not_bad
          push Not at hy_not_bad
          exact hy_not_bad
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy_bal.1, ?_⟩
        by_contra hge
        push Not at hge
        have hov_le : hammingOverlap x y ≤ bMin + d := by
          have h1 : hammingOverlap x y ≤ hammingWeight x := hammingOverlap_le_hammingWeight_left x y
          have h2 : hammingWeight x ≤ n - low := hx.2
          have hd : bMin + d = n - low := by omega
          omega
        have hmatch := sliceApproxMatrix_eq_walshHadamard_on_band (F := F) hge hov_le
        have hx_not : x ∉ Bad := by
          simp [Bad, unbalancedCubeVecs, not_lt.mpr hx.1, not_lt.mpr hx.2]
        have hLy : L x y = Lbase x y := by
          simp [L, rowColCorrectedMatrix, hx_not, hy_not_bad]
        exact hne (by simp [hLy, Lbase, hmatch])
      exact le_trans (Finset.card_le_card hsub)
        (balancedLowOverlap_card_le hbPos (fun _ => trivial) hlow hbLow hx.1 hx.2)

/-! ### Pure-Rational Chernoff & Exponential Separation Theorem -/

/-- Rational Chernoff bound for Hamming-ball volumes: for `0 < u ≤ 1` and `d ≤ m`,
`hammingBallCard m d ≤ u ^ (-(d : ℤ)) * (1 + u) ^ m`, written division-freely as
`(hammingBallCard m d : ℝ) * u ^ d ≤ (1 + u) ^ m`. -/
theorem hammingBallCard_chernoff_le (m d : ℕ) {u : ℝ} (hu_pos : 0 < u) (hu_le : u ≤ 1) :
    (hammingBallCard m d : ℝ) * u ^ d ≤ (1 + u) ^ m := by
  by_cases hdm : d ≤ m
  · unfold hammingBallCard
    push_cast
    rw [Finset.sum_mul]
    have hsub : Finset.range (d + 1) ⊆ Finset.range (m + 1) :=
      Finset.range_mono (Nat.add_le_add_right hdm 1)
    have hbinom : (1 + u) ^ m = ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * u ^ i := by
      rw [add_comm, add_pow]
      refine Finset.sum_congr rfl ?_
      intro i _
      ring
    rw [hbinom]
    calc
      ∑ i ∈ Finset.range (d + 1), (m.choose i : ℝ) * u ^ d
        ≤ ∑ i ∈ Finset.range (d + 1), (m.choose i : ℝ) * u ^ i := by
            refine Finset.sum_le_sum ?_
            intro i hi
            have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            have hpow : u ^ d ≤ u ^ i := pow_le_pow_of_le_one hu_pos.le hu_le hid
            exact mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
      _ ≤ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * u ^ i :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub
              (fun i _ _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hu_pos.le i))
  · have hgt : m < d := Nat.lt_of_not_ge hdm
    have hball : hammingBallCard m d = 2 ^ m := by
      unfold hammingBallCard
      have htrunc :
          ∑ i ∈ Finset.range (d + 1), m.choose i =
            ∑ i ∈ Finset.range (m + 1), m.choose i := by
        symm
        refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
        intro i _ hi
        rw [Finset.mem_range] at hi
        exact Nat.choose_eq_zero_of_lt (by omega)
      rw [htrunc, Nat.sum_range_choose]
    rw [hball]
    calc
      ((2 ^ m : ℕ) : ℝ) * u ^ d = (2 : ℝ) ^ m * u ^ m * u ^ (d - m) := by
        push_cast
        rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hgt.le]
      _ ≤ (2 * u) ^ m * 1 := by
        rw [← mul_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_one₀ hu_pos.le hu_le) (by positivity)
      _ ≤ (1 + u) ^ m := by
        rw [mul_one]
        exact pow_le_pow_left₀ (by positivity) (by linarith) m

/-- Elementary upper bound `(1 + 1 / K) ^ K ≤ 3` for every `K ≥ 1` (hence `< 4 = 2 ^ 2`). -/
theorem one_add_inv_pow_le_three {K : ℕ} (hK : 1 ≤ K) :
    (1 + (1 : ℝ) / K) ^ K ≤ 3 := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  rw [add_comm, add_pow]
  have hfact : ∀ i : ℕ, 1 ≤ i → (2 : ℝ) ^ (i - 1) ≤ (i.factorial : ℝ) := by
    intro i hi
    induction i with
    | zero => omega
    | succ m ih =>
        cases m with
        | zero => simp
        | succ m' =>
            have hm1 : 1 ≤ m' + 1 := by omega
            have hstep := ih hm1
            simp only [Nat.add_sub_cancel] at hstep ⊢
            rw [pow_succ', Nat.factorial_succ]
            push_cast
            have h2 : (2 : ℝ) ≤ (m' : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m']
            nlinarith
  have hterm : ∀ i ∈ Finset.range (K + 1),
      ((1 : ℝ) / K) ^ i * 1 ^ (K - i) * (K.choose i : ℝ) ≤
        if i = 0 then 1 else ((1 : ℝ) / 2) ^ (i - 1) := by
    intro i hi
    by_cases hi0 : i = 0
    · subst hi0
      simp
    · simp only [hi0, ↓reduceIte, one_pow, mul_one]
      have hi1 : 1 ≤ i := by omega
      have hchoose_le : (K.choose i : ℝ) * (i.factorial : ℝ) ≤ (K : ℝ) ^ i := by
        have hnat : K.choose i * i.factorial ≤ K ^ i := by
          rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
          exact Nat.descFactorial_le_pow K i
        exact_mod_cast hnat
      have hfac_pos : (0 : ℝ) < (i.factorial : ℝ) :=
        Nat.cast_pos.mpr (Nat.factorial_pos i)
      calc
        ((1 : ℝ) / K) ^ i * (K.choose i : ℝ)
          = ((K.choose i : ℝ) * (i.factorial : ℝ)) / ((K : ℝ) ^ i * (i.factorial : ℝ)) := by
              rw [one_div, inv_pow]
              field_simp
        _ ≤ (K : ℝ) ^ i / ((K : ℝ) ^ i * (i.factorial : ℝ)) := by
              exact div_le_div_of_nonneg_right hchoose_le (by positivity)
        _ = 1 / (i.factorial : ℝ) := by field_simp
        _ ≤ 1 / (2 : ℝ) ^ (i - 1) :=
              one_div_le_one_div_of_le (by positivity) (hfact i hi1)
        _ = ((1 : ℝ) / 2) ^ (i - 1) := by rw [one_div, ← inv_pow, one_div]
  calc
    ∑ i ∈ Finset.range (K + 1), ((1 : ℝ) / K) ^ i * 1 ^ (K - i) * (K.choose i : ℝ)
      ≤ ∑ i ∈ Finset.range (K + 1), (if i = 0 then (1 : ℝ) else ((1 : ℝ) / 2) ^ (i - 1)) :=
        Finset.sum_le_sum hterm
    _ = 1 + ∑ j ∈ Finset.range K, ((1 : ℝ) / 2) ^ j := by
        rw [Finset.sum_range_succ']
        simp [add_comm]
    _ ≤ 1 + 2 := by
        have hgeom : ∀ t : ℕ,
            ∑ j ∈ Finset.range t, ((1 : ℝ) / 2) ^ j = 2 - 2 * ((1 : ℝ) / 2) ^ t := by
          intro t
          induction t with
          | zero => norm_num
          | succ t' ih =>
              rw [Finset.sum_range_succ, ih, pow_succ]
              ring
        rw [hgeom K]
        have hpow_nonneg : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ K := by positivity
        linarith
    _ = 3 := by norm_num

/-- **Alman–Williams Sublinear-Rank & Row-Sparse Non-Rigidity of Walsh–Hadamard (`Theorem 1.1`)**:
for every field `F` and every integer exponent precision `q ≥ 1`, there exist an integer power
`m ≥ 1`, a strict decay ratio `0 < ρ < 1`, and a constant `C > 0` such that for **every** dimension
`n : ℕ`, there exist a matrix `L : Matrix (BoolCube n) (BoolCube n) F`, a rank bound `r`, and a
row-sparsity bound `s` satisfying:
1. `L.rank ≤ r` and `(r : ℝ) ^ m ≤ C * ρ ^ n * ((2 : ℝ) ^ n) ^ m`
   (polynomial sublinear rank `r = O(N ^ (1 - δ))` with `N = 2 ^ n`);
2. `HasRowSparsityLe s (walshHadamard F n - L)` and `(s : ℝ) ^ q ≤ C * (2 : ℝ) ^ n`
   (per-row modifications `s = O(N ^ (1 / q))`);
3. `matrixRigidity (walshHadamard F n) r ≤ 2 ^ n * s`
   (total matrix rigidity `O(N ^ (1 + 1 / q))`, refuting Valiant's rigidity condition for `H_n`
   over every field `F`). -/
theorem almanWilliams_walshHadamard_sublinear_nonrigidity
    (F : Type*) [Field F] [DecidableEq F] (q : ℕ) (hq : 1 ≤ q) :
    ∃ (m : ℕ) (ρ C : ℝ),
      1 ≤ m ∧ 0 < ρ ∧ ρ < 1 ∧ 0 < C ∧
      ∀ n : ℕ, ∃ (r s : ℕ) (L : Matrix (BoolCube n) (BoolCube n) F),
        L.rank ≤ r ∧
        HasRowSparsityLe s (walshHadamard F n - L) ∧
        matrixRigidity (walshHadamard F n) r ≤ 2 ^ n * s ∧
        (r : ℝ) ^ m ≤ C * ρ ^ n * ((2 : ℝ) ^ n) ^ m ∧
        (s : ℝ) ^ q ≤ C * (2 : ℝ) ^ n := by
  -- Choose `e := q + 5`, `K := 2 ^ e`, `M := 6 * K`, `m := 2 * M`:
  let e : ℕ := q + 5
  let K : ℕ := 2 ^ e
  let M : ℕ := 6 * K
  let m : ℕ := 2 * M
  have hK_ge : 64 ≤ K := by
    dsimp [K, e]
    have : 2 ^ 6 ≤ 2 ^ (q + 5) := Nat.pow_le_pow_right (by norm_num) (by omega)
    norm_num at this
    exact this
  have hM_ge : 384 ≤ M := by dsimp [M]; omega
  have hM_real : (384 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge
  have hm_pos : 1 ≤ m := by dsimp [m]; omega
  let ρ : ℝ := (M : ℝ) / ((M : ℝ) + 1)
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hρ_pos : 0 < ρ := div_pos hM_pos (by linarith)
  have hρ_lt : ρ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  -- Universal constant covering both `n < 4 * M` and asymptotic prefactors for `n ≥ 4 * M`:
  let uRank : ℝ := ((M : ℝ) - 1) / ((M : ℝ) + 1)
  let C : ℝ :=
    max (((5 : ℝ) * (1 / uRank) ^ (2 : ℕ)) ^ m)
      (max (((2 : ℝ) ^ (4 * M)) ^ m / (ρ ^ (4 * M)))
        (((K : ℝ) ^ (3 : ℕ)) ^ q))
  have huRank_pos : 0 < uRank := by
    dsimp [uRank]
    exact div_pos (by linarith) (by linarith)
  have huRank_le : uRank ≤ 1 := by
    dsimp [uRank]
    exact (div_le_one (by linarith)).mpr (by linarith)
  have hC_pos : 0 < C := by
    refine lt_of_lt_of_le ?_ (le_max_left _ _)
    positivity
  refine ⟨m, ρ, C, hm_pos, hρ_pos, hρ_lt, hC_pos, ?_⟩
  intro n
  by_cases hsmall : n < 4 * M
  · -- Small `n < 4 * M`: trivial approximation `L = walshHadamard F n`? Wait: rank `2 ^ n` has
    -- `(2 ^ n) ^ m ≤ C * ρ ^ n * (2 ^ n) ^ m` when `1 ≤ C * ρ ^ n`, and `s = 0`!
    refine ⟨2 ^ n, 0, walshHadamard F n, ?_, ?_, ?_, ?_, ?_⟩
    · calc
        (walshHadamard F n).rank ≤ Fintype.card (BoolCube n) :=
          Matrix.rank_le_card_height _
        _ = 2 ^ n := card_boolCube n
    · intro x
      simp
    · simp only [mul_zero, nonpos_iff_eq_zero]
      rw [matrixRigidity_eq_zero_iff_rank_le]
      calc
        (walshHadamard F n).rank ≤ Fintype.card (BoolCube n) := Matrix.rank_le_card_height _
        _ = 2 ^ n := card_boolCube n
    · have hρ_pow : ρ ^ (4 * M) ≤ ρ ^ n :=
        pow_le_pow_of_le_one hρ_pos.le hρ_lt.le hsmall.le
      have hC_ge : 1 / ρ ^ (4 * M) ≤ C := by
        have h1 : (1 : ℝ) ≤ ((2 : ℝ) ^ (4 * M)) ^ m := one_le_pow₀ (one_le_pow₀ (by norm_num))
        calc
          1 / ρ ^ (4 * M) ≤ (((2 : ℝ) ^ (4 * M)) ^ m) / ρ ^ (4 * M) :=
            div_le_div_of_nonneg_right h1 (by positivity)
          _ ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
      have hone_le : 1 ≤ C * ρ ^ n := by
        calc
          (1 : ℝ) = (1 / ρ ^ (4 * M)) * ρ ^ (4 * M) := by
            field_simp [pow_ne_zero (4 * M) (ne_of_gt hρ_pos)]
          _ ≤ C * ρ ^ n := mul_le_mul hC_ge hρ_pow (by positivity) hC_pos.le
      push_cast
      have hpow_nn : (0 : ℝ) ≤ ((2 : ℝ) ^ n) ^ m := by positivity
      calc
        ((2 : ℝ) ^ n) ^ m = 1 * ((2 : ℝ) ^ n) ^ m := (one_mul _).symm
        _ ≤ (C * ρ ^ n) * ((2 : ℝ) ^ n) ^ m := mul_le_mul_of_nonneg_right hone_le hpow_nn
    · simp only [Nat.cast_zero, zero_pow (by omega : q ≠ 0)]
      positivity
  · -- Large `n ≥ 4 * M`: apply Alman–Williams combinatorial master theorem!
    push Not at hsmall
    let low : ℕ := ((M - 1) * n) / (2 * M) + 1
    let bMin : ℕ := (2 * n) / (2 * M) + 1
    have hbPos : 1 ≤ bMin := Nat.le_add_left 1 _
    have hbLow : bMin ≤ low := by
      dsimp [bMin, low]
      have hmul : 2 * n ≤ (M - 1) * n := Nat.mul_le_mul_right n (by omega)
      exact Nat.add_le_add_right (Nat.div_le_div_right hmul) 1
    have hlow_two : 2 * low ≤ n := by
      dsimp [low]
      have hdiv : (((M - 1) * n) / (2 * M)) * (2 * M) ≤ (M - 1) * n := Nat.div_mul_le_self _ _
      have hsubM : (M - 1) * n + n = M * n := by
        have hM1 : (M - 1) + 1 = M := Nat.sub_add_cancel (by linarith [hM_ge])
        calc
          (M - 1) * n + n = ((M - 1) + 1) * n := by ring
          _ = M * n := by rw [hM1]
      have hstep : 2 * M * (2 * (((M - 1) * n) / (2 * M) + 1)) ≤ 2 * M * n := by
        have hlin : 2 * (((M - 1) * n) / (2 * M) * (2 * M)) + 4 * M ≤ 2 * (M * n) := by
          linarith only [hdiv, hsubM, hsmall]
        calc
          2 * M * (2 * (((M - 1) * n) / (2 * M) + 1))
            = 2 * (((M - 1) * n) / (2 * M) * (2 * M)) + 4 * M := by ring
          _ ≤ 2 * (M * n) := hlin
          _ = 2 * M * n := by ring
      exact Nat.le_of_mul_le_mul_left hstep (by linarith [hM_ge] : 0 < 2 * M)
    obtain ⟨L, hLrank, hLrow⟩ :=
      almanWilliams_walshHadamard_combinatorial_bound F hbPos hbLow hlow_two
    let r : ℕ := hammingBallCard n (n - low - bMin) + 4 * hammingBallCard n (low - 1)
    let s : ℕ := hammingBallCard (n - low) (bMin - 1) *
      hammingBallCard (n - low) (n - 2 * low + bMin - 1)
    have hrig : matrixRigidity (walshHadamard F n) r ≤ 2 ^ n * s := by
      calc
        matrixRigidity (walshHadamard F n) r
          ≤ matrixMismatchCard (walshHadamard F n) L :=
            matrixRigidity_le_of_rank_le _ L hLrank
        _ = matrixSupportCard (walshHadamard F n - L) :=
            matrixMismatchCard_eq_support_sub _ _
        _ ≤ Fintype.card (BoolCube n) * s :=
            matrixSupportCard_le_card_mul_of_hasRowSparsityLe hLrow
        _ = 2 ^ n * s := by rw [card_boolCube]
    refine ⟨r, s, L, hLrank, hLrow, hrig, ?_, ?_⟩
    · -- Bound `r ^ m` via `hammingBallCard_chernoff_le` at `uRank = (M - 1) / (M + 1)`:
      let dMax : ℕ := ((M - 1) * n) / (2 * M) + 2
      have hd1 : n - low - bMin ≤ dMax := by
        have h2M_pos : 0 < 2 * M := by linarith [hM_ge]
        have hlt_low : (M - 1) * n < (((M - 1) * n) / (2 * M) + 1) * (2 * M) := by
          have := Nat.lt_div_mul_add (a := (M - 1) * n) h2M_pos
          linarith
        have hlt_b : 2 * n < ((2 * n) / (2 * M) + 1) * (2 * M) := by
          have := Nat.lt_div_mul_add (a := 2 * n) h2M_pos
          linarith
        have hsubM : (M - 1) * n + n = M * n := by
          have hM1 : (M - 1) + 1 = M := Nat.sub_add_cancel (by linarith [hM_ge])
          calc
            (M - 1) * n + n = ((M - 1) + 1) * n := by ring
            _ = M * n := by rw [hM1]
        have hmul_le : 2 * M * n ≤ 2 * M * (low + bMin + dMax) := by
          dsimp [low, bMin, dMax]
          have hlin : 2 * (M * n) ≤
              (((M - 1) * n) / (2 * M) + 1) * (2 * M) +
                ((2 * n) / (2 * M) + 1) * (2 * M) +
                (((M - 1) * n) / (2 * M) + 2) * (2 * M) := by
            linarith only [hlt_low, hlt_b, hsubM]
          calc
            2 * M * n = 2 * (M * n) := by ring
            _ ≤ (((M - 1) * n) / (2 * M) + 1) * (2 * M) +
                  ((2 * n) / (2 * M) + 1) * (2 * M) +
                  (((M - 1) * n) / (2 * M) + 2) * (2 * M) := hlin
            _ = 2 * M * ((((M - 1) * n) / (2 * M) + 1) +
                  ((2 * n) / (2 * M) + 1) + (((M - 1) * n) / (2 * M) + 2)) := by ring
        have hle_sum : n ≤ low + bMin + dMax :=
          Nat.le_of_mul_le_mul_left hmul_le h2M_pos
        omega
      have hd2 : low - 1 ≤ dMax := by
        dsimp [low, dMax]
        omega
      have hb1 : hammingBallCard n (n - low - bMin) ≤ hammingBallCard n dMax := by
        unfold hammingBallCard
        exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
      have hb2 : hammingBallCard n (low - 1) ≤ hammingBallCard n dMax := by
        unfold hammingBallCard
        exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
      have hr_le : (r : ℝ) ≤ 5 * (hammingBallCard n dMax : ℝ) := by
        dsimp [r]
        have : r ≤ 5 * hammingBallCard n dMax := by omega
        exact_mod_cast this
      have hchern := hammingBallCard_chernoff_le n dMax huRank_pos huRank_le
      have hball_le : (hammingBallCard n dMax : ℝ) ≤ (1 / uRank) ^ dMax * (1 + uRank) ^ n := by
        have hpos_pow : 0 < uRank ^ dMax := pow_pos huRank_pos dMax
        rw [one_div, inv_pow]
        exact (le_inv_mul_iff₀ hpos_pow).mpr (by linarith)
      -- Key Bernoulli inequality: `((1 / uRank) ^ (M - 1) * (1 + uRank) ^ (2 * M)) ≤ ρ * 2 ^ (2 * M)`!
      have hbernoulli_base :
          (1 / uRank) ^ (M - 1) * (1 + uRank) ^ m ≤ ρ * (2 : ℝ) ^ m := by
        have h1u : 1 + uRank = (2 * (M : ℝ)) / ((M : ℝ) + 1) := by
          dsimp [uRank]
          field_simp
          ring
        have hinvu : 1 / uRank = ((M : ℝ) + 1) / ((M : ℝ) - 1) := by
          dsimp [uRank]
          field_simp
        -- By Bernoulli: `(1 - 1 / M ^ 2) ^ M ≥ 1 - 1 / M = (M - 1) / M`:
        have hbern : ((M : ℝ) - 1) / (M : ℝ) ≤ (1 - 1 / (M : ℝ) ^ (2 : ℕ)) ^ M := by
          have ha : (-2 : ℝ) ≤ -(1 / (M : ℝ) ^ (2 : ℕ)) := by
            have h1 : 1 / (M : ℝ) ^ (2 : ℕ) ≤ 1 := by
              rw [div_le_one (by positivity)]
              nlinarith only [hM_real]
            linarith
          have hb := one_add_mul_le_pow ha M
          have hlhs : 1 + (M : ℝ) * -(1 / (M : ℝ) ^ (2 : ℕ)) = ((M : ℝ) - 1) / (M : ℝ) := by
            field_simp
            ring
          have hrhs : (1 + -(1 / (M : ℝ) ^ (2 : ℕ))) ^ M = (1 - 1 / (M : ℝ) ^ (2 : ℕ)) ^ M := by
            ring
          linarith
        -- Rewrite `1 - 1 / M ^ 2 = ((M - 1) * (M + 1)) / M ^ 2`:
        have hsq : 1 - 1 / (M : ℝ) ^ (2 : ℕ) = (((M : ℝ) - 1) * ((M : ℝ) + 1)) / (M : ℝ) ^ (2 : ℕ) := by
          field_simp
          ring
        rw [hsq, div_pow, mul_pow, ← pow_mul] at hbern
        have hM1_pos : (0 : ℝ) < (M : ℝ) - 1 := by linarith
        have hM_sub : (M - 1) + 1 = M := by omega
        -- Clear denominators: `M ^ m ≤ ρ * ((M - 1) ^ (M - 1) * (M + 1) ^ (M + 1))`:
        have hclear : ((M : ℝ) ^ m) ≤
            ρ * (((M : ℝ) - 1) ^ (M - 1) * ((M : ℝ) + 1) ^ (M + 1)) := by
          have h2M : 2 * M = m := rfl
          rw [h2M] at hbern
          have hpow_pos : (0 : ℝ) < (M : ℝ) ^ m := by positivity
          have hmul1 : (((M : ℝ) - 1) / (M : ℝ)) * (M : ℝ) ^ m ≤
              ((M : ℝ) - 1) ^ M * ((M : ℝ) + 1) ^ M :=
            (le_div_iff₀ hpow_pos).mp hbern
          -- Multiply both sides by `(M + 1) / (M - 1)` and divide by `(M + 1) / M`:
          dsimp [ρ]
          have hsplit_pow : ((M : ℝ) - 1) ^ M = ((M : ℝ) - 1) * ((M : ℝ) - 1) ^ (M - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel (by linarith [hM_ge])]
          have hsplit_plus : ((M : ℝ) + 1) ^ (M + 1) = ((M : ℝ) + 1) * ((M : ℝ) + 1) ^ M := by
            rw [pow_succ']
          rw [hsplit_pow] at hmul1
          have hcancel : (M : ℝ) ^ m / (M : ℝ) ≤ ((M : ℝ) - 1) ^ (M - 1) * ((M : ℝ) + 1) ^ M := by
            have : ((M : ℝ) - 1) * ((M : ℝ) ^ m / (M : ℝ)) ≤
                ((M : ℝ) - 1) * (((M : ℝ) - 1) ^ (M - 1) * ((M : ℝ) + 1) ^ M) := by
              calc
                ((M : ℝ) - 1) * ((M : ℝ) ^ m / (M : ℝ))
                  = (((M : ℝ) - 1) / (M : ℝ)) * (M : ℝ) ^ m := by ring
                _ ≤ ((M : ℝ) - 1) * ((M : ℝ) - 1) ^ (M - 1) * ((M : ℝ) + 1) ^ M := hmul1
                _ = ((M : ℝ) - 1) * (((M : ℝ) - 1) ^ (M - 1) * ((M : ℝ) + 1) ^ M) := by ring
            exact le_of_mul_le_mul_left this hM1_pos
          rw [hsplit_plus]
          calc
            (M : ℝ) ^ m = (M : ℝ) * ((M : ℝ) ^ m / (M : ℝ)) := by field_simp
            _ ≤ (M : ℝ) * (((M : ℝ) - 1) ^ (M - 1) * ((M : ℝ) + 1) ^ M) :=
                mul_le_mul_of_nonneg_left hcancel hM_pos.le
            _ = ((M : ℝ) / ((M : ℝ) + 1)) *
                  (((M : ℝ) - 1) ^ (M - 1) * (((M : ℝ) + 1) * ((M : ℝ) + 1) ^ M)) := by
                field_simp
        rw [hinvu, h1u, div_pow, div_pow, mul_pow]
        have hm_sub : (M - 1) + (M + 1) = m := by dsimp [m]; omega
        have hden_pos : (0 : ℝ) < ((M : ℝ) - 1) ^ (M - 1) * ((M : ℝ) + 1) ^ m := by positivity
        calc
          (((M : ℝ) + 1) ^ (M - 1) / ((M : ℝ) - 1) ^ (M - 1)) *
              (((2 : ℝ) ^ m * (M : ℝ) ^ m) / ((M : ℝ) + 1) ^ m)
            = ((2 : ℝ) ^ m * (M : ℝ) ^ m) /
                (((M : ℝ) - 1) ^ (M - 1) * ((M : ℝ) + 1) ^ (M + 1)) := by
                have hpow_m : ((M : ℝ) + 1) ^ m =
                    ((M : ℝ) + 1) ^ (M - 1) * ((M : ℝ) + 1) ^ (M + 1) := by
                  rw [← pow_add, hm_sub]
                rw [hpow_m]
                field_simp
          _ ≤ ((2 : ℝ) ^ m * (ρ * (((M : ℝ) - 1) ^ (M - 1) * ((M : ℝ) + 1) ^ (M + 1)))) /
                (((M : ℝ) - 1) ^ (M - 1) * ((M : ℝ) + 1) ^ (M + 1)) := by
                refine div_le_div_of_nonneg_right ?_ (by positivity)
                exact mul_le_mul_of_nonneg_left hclear (by positivity)
          _ = ρ * (2 : ℝ) ^ m := by
                field_simp
      -- Raise `r` to power `m = 2 * M`: note `m * dMax ≤ (M - 1) * n + 2 * m`!
      have hmd : m * dMax ≤ (M - 1) * n + 2 * m := by
        dsimp [m, dMax]
        have hdiv := Nat.div_mul_le_self ((M - 1) * n) (2 * M)
        linarith
      have hinv_ge_one : 1 ≤ 1 / uRank := one_le_one_div huRank_pos huRank_le
      calc
        (r : ℝ) ^ m ≤ (5 * (hammingBallCard n dMax : ℝ)) ^ m :=
          pow_le_pow_left₀ (Nat.cast_nonneg r) hr_le m
        _ ≤ (5 * ((1 / uRank) ^ dMax * (1 + uRank) ^ n)) ^ m :=
          pow_le_pow_left₀ (by positivity)
            (mul_le_mul_of_nonneg_left hball_le (by norm_num)) m
        _ = (5 : ℝ) ^ m * (1 / uRank) ^ (m * dMax) * ((1 + uRank) ^ m) ^ n := by
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm dMax m, mul_comm n m,
            ← pow_mul (1 + uRank) m n, ← mul_assoc]
        _ ≤ (5 : ℝ) ^ m * (1 / uRank) ^ ((M - 1) * n + 2 * m) * ((1 + uRank) ^ m) ^ n := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hinv_ge_one hmd) (by positivity))
            (by positivity)
        _ = ((5 : ℝ) * (1 / uRank) ^ (2 : ℕ)) ^ m *
              ((1 / uRank) ^ (M - 1) * (1 + uRank) ^ m) ^ n := by
          rw [pow_add, mul_pow, ← pow_mul, pow_mul (1 / uRank) (M - 1) n, mul_pow]
          ring
        _ ≤ C * (ρ * (2 : ℝ) ^ m) ^ n := by
          refine mul_le_mul (le_max_left _ _)
            (pow_le_pow_left₀ (by positivity) hbernoulli_base n)
            (by positivity) hC_pos.le
        _ = C * ρ ^ n * ((2 : ℝ) ^ n) ^ m := by
          rw [mul_pow, ← pow_mul, mul_comm m n, pow_mul, ← mul_assoc]
    · -- Bound `s ^ q` via `hammingBallCard_chernoff_le` at `u₂ = 1 / K`:
      let uSp : ℝ := 1 / (K : ℝ)
      have huSp_pos : 0 < uSp := by dsimp [uSp]; positivity
      have huSp_le : uSp ≤ 1 := by
        dsimp [uSp]
        rw [div_le_one (by positivity)]
        exact_mod_cast (by omega : 1 ≤ K)
      have hb1_le : bMin - 1 ≤ n / M := by
        have hEq_b : bMin - 1 = (2 * n) / (2 * M) := Nat.add_sub_cancel _ _
        rw [hEq_b, Nat.mul_div_mul_left n M (by norm_num)]
      have hb2_le : n - 2 * low + bMin - 1 ≤ (2 * n) / M + 2 := by
        have h2M_pos : 0 < 2 * M := by linarith [hM_ge]
        have hM_pos_nat : 0 < M := by linarith [hM_ge]
        have hdiv : (M - 1) * n < (((M - 1) * n) / (2 * M) + 1) * (2 * M) := by
          have := Nat.lt_div_mul_add (a := (M - 1) * n) h2M_pos
          linarith
        have hsubM : (M - 1) * n + n = M * n := by
          have hM1 : (M - 1) + 1 = M := Nat.sub_add_cancel (by linarith [hM_ge])
          calc
            (M - 1) * n + n = ((M - 1) + 1) * n := by ring
            _ = M * n := by rw [hM1]
        have h2 : n * M ≤ 2 * M * low + n := by
          dsimp [low]
          have hlin : M * n ≤ (((M - 1) * n) / (2 * M) + 1) * (2 * M) + n := by
            linarith only [hdiv, hsubM]
          calc
            n * M = M * n := by ring
            _ ≤ (((M - 1) * n) / (2 * M) + 1) * (2 * M) + n := hlin
            _ = 2 * M * (((M - 1) * n) / (2 * M) + 1) + n := by ring
        have h3 : n - 2 * low ≤ n / M + 1 := by
          rw [Nat.sub_le_iff_le_add]
          have hq_div : n ≤ (n / M + 1) * M := by
            have := Nat.lt_div_mul_add (a := n) hM_pos_nat
            linarith
          have hmul_M : n * M ≤ (n / M + 1 + 2 * low) * M := by
            have hlin : n * M ≤ 2 * M * low + (n / M + 1) * M :=
              le_trans h2 (Nat.add_le_add_left hq_div _)
            calc
              n * M ≤ 2 * M * low + (n / M + 1) * M := hlin
              _ = (n / M + 1 + 2 * low) * M := by ring
          exact Nat.le_of_mul_le_mul_right hmul_M hM_pos_nat
        have h1_le_2 : 2 * (n / M) ≤ (2 * n) / M := by
          refine (Nat.le_div_iff_mul_le hM_pos_nat).mpr ?_
          have hdm : (n / M) * M ≤ n := Nat.div_mul_le_self n M
          calc
            (2 * (n / M)) * M = 2 * ((n / M) * M) := by ring
            _ ≤ 2 * n := Nat.mul_le_mul_left 2 hdm
        have hb1_add : bMin - 1 ≤ n / M := hb1_le
        have hbm : bMin = (bMin - 1) + 1 := by omega
        omega
      have hs1 := hammingBallCard_chernoff_le (n - low) (bMin - 1) huSp_pos huSp_le
      have hs2 := hammingBallCard_chernoff_le (n - low) (n - 2 * low + bMin - 1) huSp_pos huSp_le
      have hK_ge1 : (1 : ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
      have hs1' : (hammingBallCard (n - low) (bMin - 1) : ℝ) ≤
          (K : ℝ) ^ (n / M) * (1 + uSp) ^ n := by
        have hinv : (hammingBallCard (n - low) (bMin - 1) : ℝ) ≤
            (K : ℝ) ^ (bMin - 1) * (1 + uSp) ^ (n - low) := by
          have hp : 0 < uSp ^ (bMin - 1) := pow_pos huSp_pos _
          have hEq : (1 / uSp) = (K : ℝ) := by dsimp [uSp]; field_simp
          have hmul : uSp ^ (bMin - 1) * (hammingBallCard (n - low) (bMin - 1) : ℝ) ≤
              (1 + uSp) ^ (n - low) := by
            rw [mul_comm]
            exact hs1
          have := (le_inv_mul_iff₀ hp).mpr hmul
          rwa [← inv_pow, ← one_div, hEq] at this
        calc
          (hammingBallCard (n - low) (bMin - 1) : ℝ)
            ≤ (K : ℝ) ^ (bMin - 1) * (1 + uSp) ^ (n - low) := hinv
          _ ≤ (K : ℝ) ^ (n / M) * (1 + uSp) ^ n :=
              mul_le_mul (pow_le_pow_right₀ hK_ge1 hb1_le)
                (pow_le_pow_right₀ (by linarith) (Nat.sub_le n low))
                (by positivity) (by positivity)
      have hs2' : (hammingBallCard (n - low) (n - 2 * low + bMin - 1) : ℝ) ≤
          (K : ℝ) ^ ((2 * n) / M + 2) * (1 + uSp) ^ n := by
        have hinv : (hammingBallCard (n - low) (n - 2 * low + bMin - 1) : ℝ) ≤
            (K : ℝ) ^ (n - 2 * low + bMin - 1) * (1 + uSp) ^ (n - low) := by
          have hp : 0 < uSp ^ (n - 2 * low + bMin - 1) := pow_pos huSp_pos _
          have hEq : (1 / uSp) = (K : ℝ) := by dsimp [uSp]; field_simp
          have hmul : uSp ^ (n - 2 * low + bMin - 1) *
              (hammingBallCard (n - low) (n - 2 * low + bMin - 1) : ℝ) ≤
              (1 + uSp) ^ (n - low) := by
            rw [mul_comm]
            exact hs2
          have := (le_inv_mul_iff₀ hp).mpr hmul
          rwa [← inv_pow, ← one_div, hEq] at this
        calc
          (hammingBallCard (n - low) (n - 2 * low + bMin - 1) : ℝ)
            ≤ (K : ℝ) ^ (n - 2 * low + bMin - 1) * (1 + uSp) ^ (n - low) := hinv
          _ ≤ (K : ℝ) ^ ((2 * n) / M + 2) * (1 + uSp) ^ n :=
              mul_le_mul (pow_le_pow_right₀ hK_ge1 hb2_le)
                (pow_le_pow_right₀ (by linarith) (Nat.sub_le n low))
                (by positivity) (by positivity)
      -- Combine `s ≤ K ^ 2 * K ^ (3 * n / M) * (1 + 1 / K) ^ (2 * n)`:
      have hexpK : n / M + ((2 * n) / M + 2) ≤ n / (2 * K) + 2 := by
        dsimp [M]
        have hsum_div : n / (6 * K) + (2 * n) / (6 * K) ≤ (3 * n) / (6 * K) := by
          have h1 := Nat.div_mul_le_self n (6 * K)
          have h2 := Nat.div_mul_le_self (2 * n) (6 * K)
          exact (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
        have hsimp_div : (3 * n) / (6 * K) = n / (2 * K) := by
          have : 6 * K = 3 * (2 * K) := by ring
          rw [this, Nat.mul_div_mul_left _ _ (by norm_num)]
        omega
      have hs_bound : (s : ℝ) ≤ (K : ℝ) ^ (2 : ℕ) * (2 : ℝ) ^ (e * (n / (2 * K)) + 4 * (n / K + 1)) := by
        have h13 : (1 + uSp) ^ K ≤ 4 :=
          le_trans (one_add_inv_pow_le_three (by omega)) (by norm_num)
        have hn_le : 2 * n ≤ K * (2 * (n / K + 1)) := by
          have := Nat.lt_div_mul_add (a := n) (b := K) (by omega)
          linarith
        have h1u_pow : (1 + uSp) ^ (2 * n) ≤ (2 : ℝ) ^ (4 * (n / K + 1)) := by
          calc
            (1 + uSp) ^ (2 * n) ≤ (1 + uSp) ^ (K * (2 * (n / K + 1))) :=
              pow_le_pow_right₀ (by linarith) hn_le
            _ = ((1 + uSp) ^ K) ^ (2 * (n / K + 1)) := pow_mul _ _ _
            _ ≤ (4 : ℝ) ^ (2 * (n / K + 1)) :=
              pow_le_pow_left₀ (by positivity) h13 _
            _ = ((2 : ℝ) ^ (2 : ℕ)) ^ (2 * (n / K + 1)) := by norm_num
            _ = (2 : ℝ) ^ (4 * (n / K + 1)) := by rw [← pow_mul]; ring_nf
        have hK_pow : (K : ℝ) ^ (n / M + ((2 * n) / M + 2)) ≤
            (K : ℝ) ^ (2 : ℕ) * (2 : ℝ) ^ (e * (n / (2 * K))) := by
          calc
            (K : ℝ) ^ (n / M + ((2 * n) / M + 2))
              ≤ (K : ℝ) ^ (n / (2 * K) + 2) := pow_le_pow_right₀ hK_ge1 hexpK
            _ = (K : ℝ) ^ (2 : ℕ) * ((2 : ℝ) ^ e) ^ (n / (2 * K)) := by
              rw [pow_add, mul_comm]
              dsimp [K]
              push_cast
              rfl
            _ = (K : ℝ) ^ (2 : ℕ) * (2 : ℝ) ^ (e * (n / (2 * K))) := by rw [← pow_mul]
        calc
          (s : ℝ) = (hammingBallCard (n - low) (bMin - 1) : ℝ) *
              (hammingBallCard (n - low) (n - 2 * low + bMin - 1) : ℝ) := by
                dsimp [s]; push_cast; rfl
          _ ≤ ((K : ℝ) ^ (n / M) * (1 + uSp) ^ n) *
                ((K : ℝ) ^ ((2 * n) / M + 2) * (1 + uSp) ^ n) :=
                mul_le_mul hs1' hs2' (by positivity) (by positivity)
          _ = (K : ℝ) ^ (n / M + ((2 * n) / M + 2)) * (1 + uSp) ^ (2 * n) := by
                rw [pow_add, two_mul, pow_add]; ring
          _ ≤ ((K : ℝ) ^ (2 : ℕ) * (2 : ℝ) ^ (e * (n / (2 * K)))) *
                (2 : ℝ) ^ (4 * (n / K + 1)) :=
                mul_le_mul hK_pow h1u_pow (by positivity) (by positivity)
          _ = (K : ℝ) ^ (2 : ℕ) * (2 : ℝ) ^ (e * (n / (2 * K)) + 4 * (n / K + 1)) := by
                rw [mul_assoc, ← pow_add]
      -- Check `q * (e * (n / (2 * K)) + 4 * (n / K)) ≤ n` since `K = 2 ^ (q + 5)`!
      have hexp_q : q * (e * (n / (2 * K)) + 4 * (n / K)) ≤ n := by
        -- Prove `q * (e + 8) ≤ K` by induction on `q`:
        have hqK : q * (e + 8) ≤ K := by
          dsimp [K, e]
          clear * - hq
          induction q with
          | zero => omega
          | succ q' ih =>
              by_cases hq0 : q' = 0
              · subst hq0; norm_num
              · have hprev := ih (by omega)
                have h2pow : 32 ≤ 2 ^ (q' + 5) := by
                  have := Nat.pow_le_pow_right (n := 2) (by norm_num) (show 5 ≤ q' + 5 by omega)
                  norm_num at this
                  exact this
                have hstep : 2 ^ (q' + 1 + 5) = 2 * 2 ^ (q' + 5) := by ring
                rw [hstep]
                nlinarith only [hprev, h2pow]
        have hdiv1 : n / (2 * K) ≤ n / K :=
          Nat.div_le_div_left (by omega : K ≤ 2 * K) (by omega)
        have hdiv2 : (n / K) * K ≤ n := Nat.div_mul_le_self n K
        calc
          q * (e * (n / (2 * K)) + 4 * (n / K))
            ≤ q * (e * (n / K) + 8 * (n / K)) :=
              Nat.mul_le_mul_left q
                (Nat.add_le_add (Nat.mul_le_mul_left e hdiv1) (by omega))
          _ = (n / K) * (q * (e + 8)) := by ring
          _ ≤ (n / K) * K := Nat.mul_le_mul_left _ hqK
          _ ≤ n := hdiv2
      have hC_sp : ((K : ℝ) ^ (2 : ℕ) * (2 : ℝ) ^ (4 : ℕ)) ^ q ≤ C := by
        have h16_le_K : (2 : ℝ) ^ (4 : ℕ) ≤ (K : ℝ) := by
          norm_num
          exact_mod_cast (by omega : 16 ≤ K)
        have hpow3 : (K : ℝ) ^ (2 : ℕ) * (2 : ℝ) ^ (4 : ℕ) ≤ (K : ℝ) ^ (3 : ℕ) := by
          have hsqK : (0 : ℝ) ≤ (K : ℝ) ^ (2 : ℕ) := by positivity
          calc
            (K : ℝ) ^ (2 : ℕ) * (2 : ℝ) ^ (4 : ℕ)
              ≤ (K : ℝ) ^ (2 : ℕ) * (K : ℝ) := mul_le_mul_of_nonneg_left h16_le_K hsqK
            _ = (K : ℝ) ^ (3 : ℕ) := by ring
        calc
          ((K : ℝ) ^ (2 : ℕ) * (2 : ℝ) ^ (4 : ℕ)) ^ q ≤ ((K : ℝ) ^ (3 : ℕ)) ^ q :=
            pow_le_pow_left₀ (by positivity) hpow3 q
          _ ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
      calc
        (s : ℝ) ^ q ≤ ((K : ℝ) ^ (2 : ℕ) * (2 : ℝ) ^ (e * (n / (2 * K)) + 4 * (n / K + 1))) ^ q :=
          pow_le_pow_left₀ (Nat.cast_nonneg s) hs_bound q
        _ = ((K : ℝ) ^ (2 : ℕ) * (2 : ℝ) ^ (4 : ℕ)) ^ q *
              (2 : ℝ) ^ (q * (e * (n / (2 * K)) + 4 * (n / K))) := by
          have hexp_split : e * (n / (2 * K)) + 4 * (n / K + 1) =
              4 + (e * (n / (2 * K)) + 4 * (n / K)) := by ring
          rw [hexp_split, pow_add, ← mul_assoc, mul_pow, ← pow_mul, mul_comm _ q]
        _ ≤ C * (2 : ℝ) ^ n :=
          mul_le_mul hC_sp (pow_le_pow_right₀ (by norm_num) hexp_q)
            (by positivity) hC_pos.le

end TruthMines.ValiantMatrixRigidity
