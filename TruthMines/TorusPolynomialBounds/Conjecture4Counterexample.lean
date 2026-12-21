module

public import Mathlib.Algebra.BigOperators.Fin
public import TruthMines.TorusPolynomialBounds.PolynomialNullspace

/-!
# Refutation of Krishan–Vishwanathan Conjecture 4 at `(n, d) = (33, 27)`

Proves that Conjecture 4 of Krishan and Vishwanathan (`arXiv:2607.12346`, Section 5.1, p. 22) —
and even its natural weakening from `ψ_n = 1` to `Odd ψ_n` — is **false** at `(n, d) = (33, 27)`:

1. The unique nonzero global `ℓ₁`-minimizers in `nullspace(M̂(33, 27)) ∩ ℤ^{34}` are
   `±optPsi33_27 = ±(1 - X)^28 (2 + 9 X + 17 X^2 + 17 X^3 + 9 X^4 + 2 X^5)`, which have **even**
   endpoint `optPsi33_27 33 = 2` and `‖optPsi33_27‖₁ = 10,022,580`.
2. Every other nonzero vector `ψ ∈ nullspace(M̂(33, 27)) ∩ ℤ^{34}` — and in particular **every**
   vector in `nullspace(M̂(33, 27)) ∩ ℤ^{34}` with `Odd (ψ 33)` (including `ψ 33 = 1`) — satisfies
   `‖ψ‖₁ ≥ 10,073,820` (attained at `monicPsi33_27 = (1 - X)^28 (1 + X)^5`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.TorusPolynomialBounds

open Polynomial

/-! ## Fast kernel-decidable list polynomial and LP-duality helpers -/

/-- Polynomial in `ℤ[X]` attached to a coefficient list `[a₀, a₁, ...]`. -/
noncomputable def polyOfList : List ℤ → Polynomial ℤ
  | [] => 0
  | c :: cs => C c + X * polyOfList cs

lemma coeff_polyOfList (xs : List ℤ) (k : ℕ) :
    (polyOfList xs).coeff k = xs.getD k 0 := by
  induction xs generalizing k with
  | nil => simp [polyOfList]
  | cons c cs ih =>
    cases k with
    | zero => simp [polyOfList]
    | succ k =>
      rw [polyOfList, coeff_add, coeff_C_succ, zero_add, mul_comm X (polyOfList cs),
        coeff_mul_X, ih k]
      rfl

lemma polyOfList_append_zero (xs : List ℤ) :
    polyOfList (xs ++ [0]) = polyOfList xs := by
  induction xs with
  | nil => simp [polyOfList]
  | cons c cs ih => simp [polyOfList, ih]

/-- Pointwise list subtraction representing `polyOfList xs - polyOfList ys`. -/
def zipSub : List ℤ → List ℤ → List ℤ
  | x :: xs, y :: ys => (x - y) :: zipSub xs ys
  | xs, [] => xs
  | [], ys => ys.map (- ·)

lemma polyOfList_map_neg (ys : List ℤ) :
    polyOfList (ys.map (- ·)) = -polyOfList ys := by
  induction ys with
  | nil => simp [polyOfList]
  | cons y ys ih =>
    simp [polyOfList, ih]
    ring

lemma polyOfList_zipSub (xs ys : List ℤ) :
    polyOfList (zipSub xs ys) = polyOfList xs - polyOfList ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp [zipSub, polyOfList]
    | cons y ys =>
      simp [zipSub, polyOfList, polyOfList_map_neg]
      ring
  | cons x xs ih =>
    cases ys with
    | nil => simp [zipSub, polyOfList]
    | cons y ys =>
      simp [zipSub, polyOfList, ih ys]
      ring

/-- Coefficient-list operator multiplying a polynomial by `1 - X`. -/
def stepOneSubX (xs : List ℤ) : List ℤ :=
  zipSub (xs ++ [0]) (0 :: xs)

lemma polyOfList_stepOneSubX (xs : List ℤ) :
    polyOfList (stepOneSubX xs) = (1 - X : Polynomial ℤ) * polyOfList xs := by
  simp only [stepOneSubX, polyOfList_zipSub, polyOfList_append_zero, polyOfList, map_zero, zero_add]
  ring

/-- `N`-fold iteration of multiplication by `1 - X` on coefficient lists. -/
def iterOneSubX : ℕ → List ℤ → List ℤ
  | 0, xs => xs
  | N + 1, xs => stepOneSubX (iterOneSubX N xs)

lemma polyOfList_iterOneSubX (N : ℕ) (xs : List ℤ) :
    polyOfList (iterOneSubX N xs) = (1 - X : Polynomial ℤ) ^ N * polyOfList xs := by
  induction N with
  | zero => simp [iterOneSubX]
  | succ N ih =>
    rw [iterOneSubX, polyOfList_stepOneSubX, ih, pow_succ']
    ring

/-- Primitive-recursive sum over `Fin m → ℤ` for fast kernel `decide` evaluation. -/
def fastSum : (m : ℕ) → (Fin m → ℤ) → ℤ
  | 0, _ => 0
  | m + 1, f => fastSum m (fun i => f i.castSucc) + f (Fin.last m)

lemma fastSum_eq_sum {m : ℕ} (f : Fin m → ℤ) :
    fastSum m f = ∑ i : Fin m, f i := by
  induction m with
  | zero => simp [fastSum]
  | succ m ih => rw [fastSum, ih, Fin.sum_univ_castSucc]

/-- Primitive-recursive universal quantifier over `Fin m → Bool` for fast kernel `decide`. -/
def fastAll : (m : ℕ) → (Fin m → Bool) → Bool
  | 0, _ => true
  | m + 1, p => fastAll m (fun i => p i.castSucc) && p (Fin.last m)

lemma fastAll_eq_true_iff {m : ℕ} (p : Fin m → Bool) :
    fastAll m p = true ↔ ∀ i : Fin m, p i = true := by
  induction m with
  | zero => simp [fastAll]
  | succ m ih =>
    simp only [fastAll, Bool.and_eq_true, ih]
    exact ⟨fun ⟨h1, h2⟩ i => Fin.lastCases h2 h1 i,
      fun h => ⟨fun i => h i.castSucc, h (Fin.last m)⟩⟩

/-- Core integer LP weak-duality inequality: if `-D ≤ y_i ≤ D` for all `i : Fin m`, then
`∑_i y_i v_i ≤ D * ∑_i |v_i|`. -/
lemma dual_dot_le_mul_l1Norm {m : ℕ} (D : ℤ) (y v : Fin m → ℤ)
    (hy : ∀ i : Fin m, -D ≤ y i ∧ y i ≤ D) :
    (∑ i : Fin m, y i * v i) ≤ D * l1Norm v := by
  unfold l1Norm
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun i _ => ?_)
  have habs : |y i| ≤ D := abs_le.mpr (hy i)
  calc
    y i * v i ≤ |y i * v i| := le_abs_self _
    _ = |y i| * |v i| := abs_mul (y i) (v i)
    _ ≤ D * |v i| := mul_le_mul_of_nonneg_right habs (abs_nonneg (v i))

/-! ## Centered unimodular bases of `(1 - X)^28 * ℤ[X]_{≤ 5}` and `(1 - X)^28 * ℤ[X]_{≤ 4}` -/

def e5InitList (r : Fin 6) : List ℤ :=
  match r.1 with
  | 0 => [0, 0, 1, 0, 0, 0]
  | 1 => [0, 0, 1, 1, 0, 0]
  | 2 => [0, 1, 2, 1, 0, 0]
  | 3 => [0, 1, 3, 3, 1, 0]
  | 4 => [1, 4, 6, 4, 1, 0]
  | _ => [1, 5, 10, 10, 5, 1]

def basis5List (r : Fin 6) : List ℤ :=
  match r.1 with
  | 0 => [0, 0, 1, -28, 378, -3276, 20475, -98280, 376740, -1184040, 3108105, -6906900, 13123110, -21474180, 30421755, -37442160, 40116600, -37442160, 30421755, -21474180, 13123110, -6906900, 3108105, -1184040, 376740, -98280, 20475, -3276, 378, -28, 1, 0, 0, 0]
  | 1 => [0, 0, 1, -27, 350, -2898, 17199, -77805, 278460, -807300, 1924065, -3798795, 6216210, -8351070, 8947575, -7020405, 2674440, 2674440, -7020405, 8947575, -8351070, 6216210, -3798795, 1924065, -807300, 278460, -77805, 17199, -2898, 350, -27, 1, 0, 0]
  | 2 => [0, 1, -26, 323, -2548, 14301, -60606, 200655, -528840, 1116765, -1874730, 2417415, -2134860, 596505, 1927170, -4345965, 5348880, -4345965, 1927170, 596505, -2134860, 2417415, -1874730, 1116765, -528840, 200655, -60606, 14301, -2548, 323, -26, 1, 0, 0]
  | 3 => [0, 1, -25, 297, -2225, 11753, -46305, 140049, -328185, 587925, -757965, 542685, 282555, -1538355, 2523675, -2418795, 1002915, 1002915, -2418795, 2523675, -1538355, 282555, 542685, -757965, 587925, -328185, 140049, -46305, 11753, -2225, 297, -25, 1, 0]
  | 4 => [1, -24, 272, -1928, 9528, -34552, 93744, -188136, 259740, -170040, -215280, 825240, -1255800, 985320, 104880, -1415880, 2005830, -1415880, 104880, 985320, -1255800, 825240, -215280, -170040, 259740, -188136, 93744, -34552, 9528, -1928, 272, -24, 1, 0]
  | _ => [1, -23, 248, -1656, 7600, -25024, 59192, -94392, 71604, 89700, -385320, 609960, -430560, -270480, 1090200, -1311000, 589950, 589950, -1311000, 1090200, -270480, -430560, 609960, -385320, 89700, 71604, -94392, 59192, -25024, 7600, -1656, 248, -23, 1]

lemma iterOneSubX_28_e5InitList :
    fastAll 6 (fun r => decide (iterOneSubX 28 (e5InitList r) = basis5List r)) = true := by
  decide

def basis5Vec (r : Fin 6) (i : Fin 34) : ℤ :=
  (basis5List r).getD i.1 0

def linComb5 (c : Fin 6 → ℤ) (i : Fin 34) : ℤ :=
  ∑ r : Fin 6, c r * basis5Vec r i

noncomputable def e5Poly (r : Fin 6) : Polynomial ℤ :=
  polyOfList (e5InitList r)

noncomputable def coords5 (P : Polynomial ℤ) (r : Fin 6) : ℤ :=
  match r.1 with
  | 0 => P.coeff 0 - P.coeff 1 + P.coeff 2 - P.coeff 3 + P.coeff 4 - P.coeff 5
  | 1 => 2 * P.coeff 0 - P.coeff 1 + P.coeff 3 - 2 * P.coeff 4 + 3 * P.coeff 5
  | 2 => -3 * P.coeff 0 + P.coeff 1 - P.coeff 4 + 3 * P.coeff 5
  | 3 => -P.coeff 0 + P.coeff 4 - 4 * P.coeff 5
  | 4 => P.coeff 0 - P.coeff 5
  | _ => P.coeff 5

lemma getD_eq_zero_of_length_le (xs : List ℤ) {k : ℕ} (hk : xs.length ≤ k) :
    xs.getD k 0 = 0 := by
  simp [List.getD, List.getElem?_eq_none hk]

lemma e5InitList_length_le (r : Fin 6) : (e5InitList r).length ≤ 6 := by
  have hall : fastAll 6 (fun s => decide ((e5InitList s).length ≤ 6)) = true := by decide
  have hr := (fastAll_eq_true_iff _).mp hall r
  simpa using hr

lemma poly_eq_sum_coords5 {P : Polynomial ℤ} (hP : ∀ k > 5, P.coeff k = 0) :
    P = ∑ r : Fin 6, C (coords5 P r) * e5Poly r := by
  ext k
  rw [finsetSum_coeff]
  simp_rw [coeff_C_mul, e5Poly, coeff_polyOfList]
  by_cases hk : 5 < k
  · rw [hP k hk]
    symm
    refine Finset.sum_eq_zero (fun r _ => ?_)
    rw [getD_eq_zero_of_length_le _ ((e5InitList_length_le r).trans (by omega)), mul_zero]
  · have hkcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
    rcases hkcases with rfl | rfl | rfl | rfl | rfl | rfl <;>
      · rw [Fin.sum_univ_six]
        simp only [coords5, e5InitList, List.getD, Fin.isValue, Fin.val_zero, Fin.val_one,
          Fin.val_two, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        norm_num
        try ring

lemma vecOfPoly_one_sub_X_28_mul_eq_linComb5 {P : Polynomial ℤ} (hP : ∀ k > 5, P.coeff k = 0) :
    vecOfPoly 33 ((1 - X : Polynomial ℤ) ^ 28 * P) = linComb5 (coords5 P) := by
  have hiter := (fastAll_eq_true_iff _).mp iterOneSubX_28_e5InitList
  funext i
  unfold vecOfPoly linComb5 basis5Vec
  conv_lhs => rw [poly_eq_sum_coords5 hP]
  rw [Finset.mul_sum, finsetSum_coeff]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  have hmul : (1 - X : Polynomial ℤ) ^ 28 * (C (coords5 P r) * e5Poly r) =
      C (coords5 P r) * ((1 - X : Polynomial ℤ) ^ 28 * e5Poly r) := by ring
  have hr : iterOneSubX 28 (e5InitList r) = basis5List r := by simpa using hiter r
  rw [hmul, coeff_C_mul, e5Poly, ← polyOfList_iterOneSubX, hr, coeff_polyOfList]

lemma polyL1Norm_one_sub_X_28_mul_eq_l1Norm_linComb5 {P : Polynomial ℤ}
    (hP : ∀ k > 5, P.coeff k = 0) :
    polyL1Norm ((1 - X : Polynomial ℤ) ^ 28 * P) = l1Norm (linComb5 (coords5 P)) := by
  have hdeg : ∀ k > 33, ((1 - X : Polynomial ℤ) ^ 28 * P).coeff k = 0 :=
    fun _ hk => coeff_one_sub_X_pow_mul_gt 28 5 hP hk
  rw [← l1Norm_vecOfPoly _ hdeg, vecOfPoly_one_sub_X_28_mul_eq_linComb5 hP]

def e4InitList (r : Fin 5) : List ℤ :=
  match r.1 with
  | 0 => [0, 0, 1, 0, 0]
  | 1 => [0, 1, 1, 0, 0]
  | 2 => [0, 1, 2, 1, 0]
  | 3 => [1, 3, 3, 1, 0]
  | _ => [1, 4, 6, 4, 1]

def basis4List (r : Fin 5) : List ℤ :=
  match r.1 with
  | 0 => [0, 0, 1, -28, 378, -3276, 20475, -98280, 376740, -1184040, 3108105, -6906900, 13123110, -21474180, 30421755, -37442160, 40116600, -37442160, 30421755, -21474180, 13123110, -6906900, 3108105, -1184040, 376740, -98280, 20475, -3276, 378, -28, 1, 0, 0]
  | 1 => [0, 1, -27, 350, -2898, 17199, -77805, 278460, -807300, 1924065, -3798795, 6216210, -8351070, 8947575, -7020405, 2674440, 2674440, -7020405, 8947575, -8351070, 6216210, -3798795, 1924065, -807300, 278460, -77805, 17199, -2898, 350, -27, 1, 0, 0]
  | 2 => [0, 1, -26, 323, -2548, 14301, -60606, 200655, -528840, 1116765, -1874730, 2417415, -2134860, 596505, 1927170, -4345965, 5348880, -4345965, 1927170, 596505, -2134860, 2417415, -1874730, 1116765, -528840, 200655, -60606, 14301, -2548, 323, -26, 1, 0]
  | 3 => [1, -25, 297, -2225, 11753, -46305, 140049, -328185, 587925, -757965, 542685, 282555, -1538355, 2523675, -2418795, 1002915, 1002915, -2418795, 2523675, -1538355, 282555, 542685, -757965, 587925, -328185, 140049, -46305, 11753, -2225, 297, -25, 1, 0]
  | _ => [1, -24, 272, -1928, 9528, -34552, 93744, -188136, 259740, -170040, -215280, 825240, -1255800, 985320, 104880, -1415880, 2005830, -1415880, 104880, 985320, -1255800, 825240, -215280, -170040, 259740, -188136, 93744, -34552, 9528, -1928, 272, -24, 1]

lemma iterOneSubX_28_e4InitList :
    fastAll 5 (fun r => decide (iterOneSubX 28 (e4InitList r) = basis4List r)) = true := by
  decide

def basis4Vec (r : Fin 5) (i : Fin 33) : ℤ :=
  (basis4List r).getD i.1 0

def linComb4 (c : Fin 5 → ℤ) (i : Fin 33) : ℤ :=
  ∑ r : Fin 5, c r * basis4Vec r i

noncomputable def e4Poly (r : Fin 5) : Polynomial ℤ :=
  polyOfList (e4InitList r)

noncomputable def coords4 (P : Polynomial ℤ) (r : Fin 5) : ℤ :=
  match r.1 with
  | 0 => P.coeff 0 - P.coeff 1 + P.coeff 2 - P.coeff 3 + P.coeff 4
  | 1 => -2 * P.coeff 0 + P.coeff 1 - P.coeff 3 + 2 * P.coeff 4
  | 2 => -P.coeff 0 + P.coeff 3 - 3 * P.coeff 4
  | 3 => P.coeff 0 - P.coeff 4
  | _ => P.coeff 4

lemma e4InitList_length_le (r : Fin 5) : (e4InitList r).length ≤ 5 := by
  have hall : fastAll 5 (fun s => decide ((e4InitList s).length ≤ 5)) = true := by decide
  have hr := (fastAll_eq_true_iff _).mp hall r
  simpa using hr

lemma poly_eq_sum_coords4 {P : Polynomial ℤ} (hP : ∀ k > 4, P.coeff k = 0) :
    P = ∑ r : Fin 5, C (coords4 P r) * e4Poly r := by
  ext k
  rw [finsetSum_coeff]
  simp_rw [coeff_C_mul, e4Poly, coeff_polyOfList]
  by_cases hk : 4 < k
  · rw [hP k hk]
    symm
    refine Finset.sum_eq_zero (fun r _ => ?_)
    rw [getD_eq_zero_of_length_le _ ((e4InitList_length_le r).trans (by omega)), mul_zero]
  · have hkcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases hkcases with rfl | rfl | rfl | rfl | rfl <;>
      · rw [Fin.sum_univ_five]
        simp only [coords4, e4InitList, List.getD, Fin.isValue, Fin.val_zero, Fin.val_one,
          Fin.val_two, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        norm_num
        try ring

lemma vecOfPoly_one_sub_X_28_mul_eq_linComb4 {P : Polynomial ℤ} (hP : ∀ k > 4, P.coeff k = 0) :
    vecOfPoly 32 ((1 - X : Polynomial ℤ) ^ 28 * P) = linComb4 (coords4 P) := by
  have hiter := (fastAll_eq_true_iff _).mp iterOneSubX_28_e4InitList
  funext i
  unfold vecOfPoly linComb4 basis4Vec
  conv_lhs => rw [poly_eq_sum_coords4 hP]
  rw [Finset.mul_sum, finsetSum_coeff]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  have hmul : (1 - X : Polynomial ℤ) ^ 28 * (C (coords4 P r) * e4Poly r) =
      C (coords4 P r) * ((1 - X : Polynomial ℤ) ^ 28 * e4Poly r) := by ring
  have hr : iterOneSubX 28 (e4InitList r) = basis4List r := by simpa using hiter r
  rw [hmul, coeff_C_mul, e4Poly, ← polyOfList_iterOneSubX, hr, coeff_polyOfList]

lemma polyL1Norm_one_sub_X_28_mul_eq_l1Norm_linComb4 {P : Polynomial ℤ}
    (hP : ∀ k > 4, P.coeff k = 0) :
    polyL1Norm ((1 - X : Polynomial ℤ) ^ 28 * P) = l1Norm (linComb4 (coords4 P)) := by
  have hdeg : ∀ k > 32, ((1 - X : Polynomial ℤ) ^ 28 * P).coeff k = 0 :=
    fun _ hk => coeff_one_sub_X_pow_mul_gt 28 4 hP hk
  rw [← l1Norm_vecOfPoly _ hdeg, vecOfPoly_one_sub_X_28_mul_eq_linComb4 hP]

/-! ## Certified integer LP-duality branch-and-bound verifier -/

def validDual5 (D : ℤ) (y γ : List ℤ) : Bool :=
  decide (0 < D) &&
  fastAll 34 (fun i => decide (-D ≤ y.getD i.1 0) && decide (y.getD i.1 0 ≤ D)) &&
  fastAll 6 (fun r =>
    decide (fastSum 34 (fun i => y.getD i.1 0 * basis5Vec r i) = γ.getD r.1 0))

lemma validDual5_sound {D : ℤ} {y γ : List ℤ}
    (hv : validDual5 D y γ = true) (c : Fin 6 → ℤ) :
    0 < D ∧
      (∑ r : Fin 6, γ.getD r.1 0 * c r) ≤ D * l1Norm (linComb5 c) := by
  unfold validDual5 at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq, fastAll_eq_true_iff] at hv
  rcases hv with ⟨⟨hD, hy⟩, hγ⟩
  refine ⟨hD, ?_⟩
  have hdot := dual_dot_le_mul_l1Norm D (fun i : Fin 34 => y.getD i.1 0) (linComb5 c) hy
  have hswap :
      (∑ i : Fin 34, y.getD i.1 0 * linComb5 c i) =
        ∑ r : Fin 6, γ.getD r.1 0 * c r := by
    unfold linComb5
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    have hEq : (∑ i : Fin 34, y.getD i.1 0 * basis5Vec r i) = γ.getD r.1 0 := by
      rw [← fastSum_eq_sum]
      exact hγ r
    calc
      (∑ i : Fin 34, y.getD i.1 0 * (c r * basis5Vec r i))
        = (∑ i : Fin 34, y.getD i.1 0 * basis5Vec r i) * c r := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            ring
      _ = γ.getD r.1 0 * c r := by rw [hEq]
  rwa [← hswap]

def validDual4 (D : ℤ) (y γ : List ℤ) : Bool :=
  decide (0 < D) &&
  fastAll 33 (fun i => decide (-D ≤ y.getD i.1 0) && decide (y.getD i.1 0 ≤ D)) &&
  fastAll 5 (fun r =>
    decide (fastSum 33 (fun i => y.getD i.1 0 * basis4Vec r i) = γ.getD r.1 0))

lemma validDual4_sound {D : ℤ} {y γ : List ℤ}
    (hv : validDual4 D y γ = true) (c : Fin 5 → ℤ) :
    0 < D ∧
      (∑ r : Fin 5, γ.getD r.1 0 * c r) ≤ D * l1Norm (linComb4 c) := by
  unfold validDual4 at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq, fastAll_eq_true_iff] at hv
  rcases hv with ⟨⟨hD, hy⟩, hγ⟩
  refine ⟨hD, ?_⟩
  have hdot := dual_dot_le_mul_l1Norm D (fun i : Fin 33 => y.getD i.1 0) (linComb4 c) hy
  have hswap :
      (∑ i : Fin 33, y.getD i.1 0 * linComb4 c i) =
        ∑ r : Fin 5, γ.getD r.1 0 * c r := by
    unfold linComb4
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    have hEq : (∑ i : Fin 33, y.getD i.1 0 * basis4Vec r i) = γ.getD r.1 0 := by
      rw [← fastSum_eq_sum]
      exact hγ r
    calc
      (∑ i : Fin 33, y.getD i.1 0 * (c r * basis4Vec r i))
        = (∑ i : Fin 33, y.getD i.1 0 * basis4Vec r i) * c r := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            ring
      _ = γ.getD r.1 0 * c r := by rw [hEq]
  rwa [← hswap]

inductive DualTree where
  | split (idx : Fin 5) (val : ℤ) (left right : DualTree)
  | dual (D : ℤ) (y γ : List ℤ)
  | point (pt : List ℤ)

def InBox (lb ub : Fin 5 → Option ℤ) (c : Fin 6 → ℤ) : Prop :=
  ∀ r : Fin 5,
    (∀ L, lb r = some L → L ≤ c r.castSucc) ∧
    (∀ U, ub r = some U → c r.castSucc ≤ U)

def termLowerBound (g : ℤ) (lo hi : Option ℤ) : Option ℤ :=
  if 0 < g then
    match lo with
    | some L => some (g * L)
    | none => none
  else if g < 0 then
    match hi with
    | some U => some (g * U)
    | none => none
  else
    some 0

lemma termLowerBound_sound {g x : ℤ} {lo hi : Option ℤ} {v : ℤ}
    (hlo : ∀ L, lo = some L → L ≤ x)
    (hhi : ∀ U, hi = some U → x ≤ U)
    (ht : termLowerBound g lo hi = some v) :
    v ≤ g * x := by
  unfold termLowerBound at ht
  split_ifs at ht with hpos hneg
  · cases hL : lo with
    | none => simp [hL] at ht
    | some L =>
      simp only [hL, Option.some.injEq] at ht
      have hx := hlo L hL
      nlinarith
  · cases hU : hi with
    | none => simp [hU] at ht
    | some U =>
      simp only [hU, Option.some.injEq] at ht
      have hx := hhi U hU
      nlinarith
  · have hg0 : g = 0 := by omega
    simp only [Option.some.injEq] at ht
    subst ht
    simp [hg0]

def sumLowerBounds5 (γ : List ℤ) (lb ub : Fin 5 → Option ℤ) : Option ℤ :=
  match termLowerBound (γ.getD 0 0) (lb 0) (ub 0),
        termLowerBound (γ.getD 1 0) (lb 1) (ub 1),
        termLowerBound (γ.getD 2 0) (lb 2) (ub 2),
        termLowerBound (γ.getD 3 0) (lb 3) (ub 3),
        termLowerBound (γ.getD 4 0) (lb 4) (ub 4) with
  | some v0, some v1, some v2, some v3, some v4 => some (v0 + v1 + v2 + v3 + v4)
  | _, _, _, _, _ => none

lemma sumLowerBounds5_sound {γ : List ℤ} {lb ub : Fin 5 → Option ℤ} {c : Fin 6 → ℤ} {s : ℤ}
    (hbox : InBox lb ub c) (hs : sumLowerBounds5 γ lb ub = some s) :
    s + γ.getD 5 0 * c 5 ≤ ∑ r : Fin 6, γ.getD r.1 0 * c r := by
  unfold sumLowerBounds5 at hs
  match h0 : termLowerBound (γ.getD 0 0) (lb 0) (ub 0),
        h1 : termLowerBound (γ.getD 1 0) (lb 1) (ub 1),
        h2 : termLowerBound (γ.getD 2 0) (lb 2) (ub 2),
        h3 : termLowerBound (γ.getD 3 0) (lb 3) (ub 3),
        h4 : termLowerBound (γ.getD 4 0) (lb 4) (ub 4), hs with
  | some v0, some v1, some v2, some v3, some v4, rfl =>
    have b0 := termLowerBound_sound (hbox 0).1 (hbox 0).2 h0
    have b1 := termLowerBound_sound (hbox 1).1 (hbox 1).2 h1
    have b2 := termLowerBound_sound (hbox 2).1 (hbox 2).2 h2
    have b3 := termLowerBound_sound (hbox 3).1 (hbox 3).2 h3
    have b4 := termLowerBound_sound (hbox 4).1 (hbox 4).2 h4
    rw [Fin.sum_univ_six]
    change v0 + v1 + v2 + v3 + v4 + γ.getD 5 0 * c 5 ≤
      γ.getD 0 0 * c (0 : Fin 5).castSucc +
      γ.getD 1 0 * c (1 : Fin 5).castSucc +
      γ.getD 2 0 * c (2 : Fin 5).castSucc +
      γ.getD 3 0 * c (3 : Fin 5).castSucc +
      γ.getD 4 0 * c (4 : Fin 5).castSucc +
      γ.getD 5 0 * c 5
    linarith

def checkTree (c5 T : ℤ) (lb ub : Fin 5 → Option ℤ) : DualTree → Bool
  | .split idx val left right =>
      checkTree c5 T lb (fun r => if r = idx then some val else ub r) left &&
      checkTree c5 T (fun r => if r = idx then some (val + 1) else lb r) ub right
  | .dual D y γ =>
      validDual5 D y γ &&
      match sumLowerBounds5 γ lb ub with
      | some s => decide (D * T ≤ s + γ.getD 5 0 * c5)
      | none => false
  | .point pt =>
      fastAll 5 (fun r =>
        decide (lb r = some (pt.getD r.1 0)) && decide (ub r = some (pt.getD r.1 0)))

def pointLeaves : DualTree → List (List ℤ)
  | .split _ _ left right => pointLeaves left ++ pointLeaves right
  | .dual _ _ _ => []
  | .point pt => [pt]

lemma checkTree_sound {c5 T : ℤ} {t : DualTree}
    {lb ub : Fin 5 → Option ℤ} {c : Fin 6 → ℤ}
    (hc5 : c 5 = c5)
    (hbox : InBox lb ub c)
    (hchk : checkTree c5 T lb ub t = true) :
    T ≤ l1Norm (linComb5 c) ∨
      ∃ pt ∈ pointLeaves t, ∀ r : Fin 5, c r.castSucc = pt.getD r.1 0 := by
  induction t generalizing lb ub with
  | split idx val left right ihL ihR =>
    simp only [checkTree, pointLeaves, Bool.and_eq_true] at hchk ⊢
    by_cases hle : c idx.castSucc ≤ val
    · rcases ihL (by
        intro r
        by_cases hr : r = idx
        · subst hr
          refine ⟨(hbox r).1, fun U hU => ?_⟩
          simp only [↓reduceIte, Option.some.injEq] at hU
          omega
        · simp only [hr, ↓reduceIte]
          exact hbox r) hchk.1 with hT | ⟨pt, hmem, hpt⟩
      · exact Or.inl hT
      · exact Or.inr ⟨pt, List.mem_append_left _ hmem, hpt⟩
    · rcases ihR (by
        intro r
        by_cases hr : r = idx
        · subst hr
          refine ⟨fun L hL => ?_, (hbox r).2⟩
          simp only [↓reduceIte, Option.some.injEq] at hL
          omega
        · simp only [hr, ↓reduceIte]
          exact hbox r) hchk.2 with hT | ⟨pt, hmem, hpt⟩
      · exact Or.inl hT
      · exact Or.inr ⟨pt, List.mem_append_right _ hmem, hpt⟩
  | dual D y γ =>
    refine Or.inl ?_
    simp only [checkTree, Bool.and_eq_true] at hchk
    rcases hchk with ⟨hv, hsum⟩
    cases hs : sumLowerBounds5 γ lb ub with
    | none => simp [hs] at hsum
    | some s =>
      simp only [hs, decide_eq_true_eq] at hsum
      obtain ⟨hD, _⟩ := validDual5_sound hv c
      have hlow := sumLowerBounds5_sound hbox hs
      rw [hc5] at hlow
      have hDT : D * T ≤ D * l1Norm (linComb5 c) := by linarith
      exact le_of_mul_le_mul_left hDT hD
  | point pt =>
    refine Or.inr ⟨pt, by simp [pointLeaves], ?_⟩
    simp only [checkTree, fastAll_eq_true_iff, Bool.and_eq_true, decide_eq_true_eq] at hchk
    intro r
    have hr := hchk r
    have hL := (hbox r).1 (pt.getD r.1 0) hr.1
    have hU := (hbox r).2 (pt.getD r.1 0) hr.2
    omega

/-! ## Concrete certificates for `(n, d) = (33, 27)` -/

def topDualY : List ℤ := [702, -702, 702, -702, 702, -702, 702, -702, 702, -702, 677, 702, -702, 442, 702, -702, 0, 702, -702, -442, 702, -702, -677, 702, -702, 702, -702, 702, -702, 702, -702, 702, -702, 702]
def topDualGamma : List ℤ := [0, 0, 0, 0, 0, 2555946900]
def deg4DualY : List ℤ := [43436897595, -43436897595, 43436897595, -43436897595, 43436897595, -43436897595, 43436897595, -43436897595, 43436897595, -43436897595, 43436897595, -2592267033, -43436897595, 43436897595, -5600802935, -43436897595, 43436897595, 5600802935, -43436897595, 43436897595, 2592267033, -43436897595, 43436897595, -43436897595, 43436897595, -43436897595, 43436897595, -43436897595, 43436897595, -43436897595, 43436897595, -43436897595, 43436897595]
def deg4DualGamma : List ℤ := [0, 0, 0, 0, 281606500640038080]

def treeC5Eq1 : DualTree :=
  (DualTree.split ⟨3, by decide⟩ (-1)
    (DualTree.split ⟨4, by decide⟩ (-1)
      (DualTree.split ⟨2, by decide⟩ (0)
        (DualTree.dual (88179) [-88179, -88179, 88179, -88179, 88179, -88179, 88179, -88179, 88179, -88179, 88179, -88179, 88179, -88179, 52666, 88179, -88179, 88179, 40066, -88179, 88179, -88179, -88179, 88179, -88179, 88179, -88179, 88179, -88179, 88179, -88179, 88179, -88179, 88179] [0, 0, -1967422799790, -826152109620, -957625409688, -352383319878])
        (DualTree.dual (26415030915) [-26415030915, 26415030915, -26415030915, 26415030915, -26415030915, 26415030915, -26415030915, 26415030915, -26415030915, 26415030915, -26415030915, 26415030915, -26415030915, -21082226193, 26415030915, 26026216762, -26415030915, -26415030915, 26415030915, -13808630964, -26415030915, 26415030915, -26415030915, 26415030915, -26415030915, 26415030915, -26415030915, 26415030915, -26415030915, 26415030915, -26415030915, 26415030915, -26415030915, 26415030915] [0, 0, 382586426094960360, -74946589780406400, 0, -73327015352003460]))
      (DualTree.split ⟨1, by decide⟩ (0)
        (DualTree.dual (1) [1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, 1, -1, 1, -1, 1, 0, -1, 1, -1, 1, -1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1] [0, -57528750, 0, -18279135, 0, -5502750])
        (DualTree.dual (26) [26, -26, 26, -26, 26, -26, 26, -26, 26, -26, 26, -26, 26, -26, 11, 26, 0, -26, -11, 26, -26, 26, -26, 26, -26, 26, -26, 26, -26, 26, -26, 26, -26, 26] [0, 1272876120, 0, 0, 0, -45902940])))
    (DualTree.split ⟨4, by decide⟩ (-1)
      (DualTree.split ⟨2, by decide⟩ (0)
        (DualTree.dual (9704539845) [-9704539845, 9704539845, -9704539845, 9704539845, -9704539845, 9704539845, -9704539845, 9704539845, -9704539845, 9704539845, -9704539845, -643758057, 9704539845, -9704539845, 9704539845, -517717057, -9704539845, 9704539845, -9704539845, -9704539845, 9704539845, -9704539845, 9704539845, -9704539845, -9704539845, 9704539845, -9704539845, 9704539845, -9704539845, 9704539845, -9704539845, 9704539845, -9704539845, 9704539845] [0, 0, -154194490870477200, 44354097335124720, -95922085018612320, 26406799844081280])
        (DualTree.dual (31739138678520) [-31739138678520, 31739138678520, -31739138678520, 31739138678520, -31739138678520, 31739138678520, -31739138678520, 31739138678520, -31739138678520, 31739138678520, -31739138678520, 31739138678520, -31739138678520, 17585653270341, 31739138678520, -31739138678520, 7121590090160, 31739138678520, -31739138678520, -31739138678520, 31739138678520, 9593954893467, -31739138678520, 31739138678520, -31739138678520, 31739138678520, -31739138678520, 31739138678520, -31739138678520, 31739138678520, -31739138678520, 31739138678520, -31739138678520, 31739138678520] [0, 0, 370710109017910926810, 110378674949986554930, 0, 102339369156326702400]))
      (DualTree.split ⟨2, by decide⟩ (-1)
        (DualTree.dual (147150028935) [147150028935, -147150028935, 147150028935, -147150028935, 147150028935, -147150028935, 147150028935, -147150028935, 147150028935, -147150028935, 147150028935, -147150028935, -96963848379, 147150028935, 147150028935, -147150028935, -10020338692, 147150028935, -147150028935, 25116608231, 147150028935, -147150028935, 147150028935, -147150028935, 147150028935, -147150028935, 147150028935, -147150028935, -147150028935, 147150028935, -147150028935, 147150028935, -147150028935, 147150028935] [0, 0, -1886558229406307730, 758203590058970055, 0, 690204171427963530])
        (DualTree.split ⟨1, by decide⟩ (-1)
          (DualTree.dual (287836605) [287836605, -287836605, 287836605, -287836605, 287836605, 287836605, -287836605, 287836605, -287836605, 287836605, -287836605, 287836605, -287836605, 287836605, -287836605, -216835819, 287836605, 287836605, -4349719, -287836605, 287836605, -287836605, 287836605, -287836605, 287836605, -287836605, 287836605, -287836605, 287836605, 287836605, -287836605, 287836605, -287836605, 287836605] [0, -14420138629081500, 666476995461750, 0, 451663217209230, 580186072982460])
          (DualTree.split ⟨0, by decide⟩ (-1)
            (DualTree.dual (935837685) [935837685, -935837685, -935837685, 935837685, -935837685, 935837685, -935837685, 935837685, -935837685, 935837685, -935837685, 935837685, -935837685, 935837685, -935837685, 935837204, -935837685, 935837685, -935837685, 935837685, -935837685, 935837685, -935837685, 935837685, -935837685, 935837685, -935837685, 935822390, -935837685, 935837685, -935837685, 935837685, -935837685, 935837685] [-251211997655173980, 3113756100, 0, 0, 48001395370, 44645458240])
            (DualTree.dual (1) [1, -1, 1, -1, 1, -1, 1, -1, 1, 1, -1, 1, -1, -1, 1, -1, 1, 1, -1, 1, -1, -1, 1, -1, 1, 1, -1, 1, -1, 1, -1, 1, -1, 1] [14623860, 29247720, 8560920, 17121840, 5036910, 10073820]))))))

def treeC5Eq2 : DualTree :=
  (DualTree.split ⟨4, by decide⟩ (-1)
    (DualTree.split ⟨3, by decide⟩ (-2)
      (DualTree.dual (116025) [116025, -116025, 116025, -116025, 116025, -116025, 116025, -116025, 116025, -116025, 116025, -116025, 116025, 116025, -108953, -19565, -116025, -116025, 116025, -86343, -116025, 116025, -116025, 116025, -116025, 116025, -116025, 116025, -116025, 116025, -116025, 116025, -116025, 116025] [0, 0, 0, -1454301287250, -10759276950, -767677046700])
      (DualTree.split ⟨2, by decide⟩ (0)
        (DualTree.dual (2462229) [2462229, -2462229, 2462229, -2462229, 2462229, -2462229, 2462229, -2462229, 2462229, -2462229, -2462229, -2186064, 2462229, -2462229, 2462229, 1059608, -2462229, 2462229, -1728133, -2462229, 2462229, -2462229, 2462229, -2462229, -2462229, 2462229, -2462229, 2462229, -2462229, 2462229, -2462229, 2462229, -2462229, 2462229] [0, 0, -57248027789040, 0, -23883223168110, 3779732873280])
        (DualTree.dual (4347701714475) [-4347701714475, 4347701714475, -4347701714475, 4347701714475, -4347701714475, 4347701714475, -4347701714475, 4347701714475, -4347701714475, 4347701714475, -4347701714475, 4347701714475, -4347701714475, 2287659852489, 4347701714475, -4347701714475, -334830019195, 4347701714475, -2016629737101, -4347701714475, 4347701714475, 4347701714475, -4347701714475, 4347701714475, -4347701714475, 4347701714475, -4347701714475, 4347701714475, -4347701714475, 4347701714475, -4347701714475, 4347701714475, -4347701714475, 4347701714475] [0, 0, 55525034867753420550, 9211040666339607900, 0, 8916299593014149280])))
    (DualTree.split ⟨3, by decide⟩ (-2)
      (DualTree.dual (116025) [116025, -116025, 116025, -116025, 116025, -116025, 116025, -116025, 116025, -116025, 116025, -116025, 116025, 86343, -116025, 116025, 116025, 19565, 108953, -116025, -116025, 116025, -116025, 116025, -116025, 116025, -116025, 116025, -116025, 116025, -116025, 116025, -116025, 116025] [0, 0, 0, -1443542010300, 10759276950, -751315750140])
      (DualTree.split ⟨2, by decide⟩ (-1)
        (DualTree.dual (12443094300) [12443094300, -12443094300, 12443094300, -12443094300, 12443094300, -12443094300, 12443094300, -12443094300, 12443094300, -12443094300, 12443094300, -12443094300, 12195375435, 12443094300, -10592711514, -12443094300, 12443094300, 12443094300, -12443094300, 6753975296, 12443094300, -12443094300, 12443094300, -12443094300, 12443094300, -12443094300, -12443094300, 12443094300, -12443094300, 12443094300, -12443094300, 12443094300, -12443094300, 12443094300] [0, 0, -171747335683465500, 32118272728358775, 0, 41179839514742400])
        (DualTree.split ⟨1, by decide⟩ (0)
          (DualTree.split ⟨3, by decide⟩ (-1)
            (DualTree.split ⟨0, by decide⟩ (0)
              (DualTree.split ⟨2, by decide⟩ (0)
                (DualTree.split ⟨0, by decide⟩ (-1)
                  (DualTree.dual (3289) [3289, -3289, 3289, -3289, 3289, -3289, 3289, -3289, -3289, 3289, -3289, 3289, -3289, 3289, -3289, 3289, -3289, 3289, -3289, 3289, -3289, 3289, -3289, 2953, -3289, 3289, -3289, 3289, -3289, 3289, -3289, 3289, -3289, 3289] [-881680980180, 0, -2206942920, -1065232350, 2215934370, 1367026128])
                  (DualTree.split ⟨1, by decide⟩ (-1)
                    (DualTree.dual (37145) [37145, -37145, 37145, -37145, 37145, -37145, 37145, -37145, 37145, 37145, -37145, 37145, -37145, 37145, -37145, 37145, -16588, -37145, 37145, -37145, 37145, -37145, 37145, -37145, 37145, -37145, -37145, 37145, -37145, 37145, -37145, 37145, -37145, 37145] [-630164925000, -2889994515120, -142921404990, -430945555095, 0, -103612800510])
                    (DualTree.split ⟨4, by decide⟩ (0)
                      (DualTree.point [0, 0, 0, -1, 0])
                      (DualTree.dual (1) [1, -1, 1, -1, 1, -1, 1, -1, 1, -1, -1, 1, -1, 1, -1, -1, 1, -1, -1, 1, -1, -1, 1, -1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1] [-12669090, -7469250, 13415670, 4640250, 9450150, 5813760]))))
                (DualTree.dual (156009) [156009, -156009, 156009, -156009, 156009, -156009, 156009, -156009, -156009, 156009, -156009, 156009, -156009, 156009, -156009, -101971, 156009, -156009, 106339, 156009, -156009, 156009, -156009, 156009, -156009, 156009, -156009, 156009, -156009, 156009, -156009, 156009, -156009, 156009] [0, 0, 4564842860790, -73173268350, 1562818518750, 52975370448]))
              (DualTree.dual (82524) [82524, -82524, 82524, -82524, 82524, -82524, 82524, -82524, 82524, -82524, 82524, -82079, 82524, -82524, 82524, -82524, 82524, -82524, 82524, -82524, 82524, -82524, 82524, -82524, 82524, -82524, 82524, -82524, 82524, 82524, -82524, 82524, -82524, 82524] [22149289214052, -1628075631, 1133516475, -179047479, 0, 1844009544]))
            (DualTree.dual (12103) [12103, -12103, 12103, -12103, 12103, -12103, 12103, -12103, 12103, 12103, -12103, 12103, -12103, 9091, 12103, -12103, 12103, 12103, -12103, 12103, 9091, -12103, 12103, -12103, 12103, 12103, -12103, 12103, -12103, 12103, -12103, 12103, -12103, 12103] [0, 0, 71008918890, 142017837780, 55229168610, 110458337220]))
          (DualTree.dual (1) [1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 0, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1] [0, 77558760, 0, 9694845, 0, 3421710])))))

lemma treeC5Eq1_valid :
    checkTree 1 10073820 (fun _ => none) (fun _ => none) treeC5Eq1 = true := by
  decide

lemma treeC5Eq1_pointLeaves : pointLeaves treeC5Eq1 = [] := by
  decide

lemma treeC5Eq2_valid :
    checkTree 2 10073820 (fun _ => none) (fun _ => none) treeC5Eq2 = true := by
  decide

lemma treeC5Eq2_pointLeaves : pointLeaves treeC5Eq2 = [[0, 0, 0, -1, 0]] := by
  decide

lemma topDual_valid :
    validDual5 702 topDualY topDualGamma = true := by
  decide

lemma deg4Dual_valid :
    validDual4 43436897595 deg4DualY deg4DualGamma = true := by
  decide

lemma inBox_empty (c : Fin 6 → ℤ) : InBox (fun _ => none) (fun _ => none) c := by
  intro r
  exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩

lemma l1Norm_linComb5_ge_of_c5_eq_one {c : Fin 6 → ℤ} (hc5 : c 5 = 1) :
    10073820 ≤ l1Norm (linComb5 c) := by
  rcases checkTree_sound hc5 (inBox_empty c) treeC5Eq1_valid with hge | ⟨pt, hmem, _⟩
  · exact hge
  · rw [treeC5Eq1_pointLeaves] at hmem
    simp at hmem

def optCoords5 (r : Fin 6) : ℤ :=
  match r.1 with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => -1
  | 4 => 0
  | _ => 2

def monicCoords5 (r : Fin 6) : ℤ :=
  match r.1 with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | _ => 1

lemma l1Norm_linComb5_c5_eq_two {c : Fin 6 → ℤ} (hc5 : c 5 = 2) :
    10073820 ≤ l1Norm (linComb5 c) ∨ c = optCoords5 := by
  rcases checkTree_sound hc5 (inBox_empty c) treeC5Eq2_valid with hge | ⟨pt, hmem, hpt⟩
  · exact Or.inl hge
  · rw [treeC5Eq2_pointLeaves, List.mem_singleton] at hmem
    subst hmem
    refine Or.inr ?_
    funext r
    have hrcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
    rcases hrcases with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hpt 0
    · exact hpt 1
    · exact hpt 2
    · exact hpt 3
    · exact hpt 4
    · exact hc5

lemma l1Norm_linComb5_ge_of_c5_ge_three {c : Fin 6 → ℤ} (hc5 : 3 ≤ c 5) :
    10073820 ≤ l1Norm (linComb5 c) := by
  obtain ⟨_, hdot⟩ := validDual5_sound topDual_valid c
  have hexp :
      (∑ r : Fin 6, topDualGamma.getD r.1 0 * c r) = 2555946900 * c 5 := by
    rw [Fin.sum_univ_six]
    have h0 : topDualGamma.getD (0 : Fin 6).1 0 = 0 := by decide
    have h1 : topDualGamma.getD (1 : Fin 6).1 0 = 0 := by decide
    have h2 : topDualGamma.getD (2 : Fin 6).1 0 = 0 := by decide
    have h3 : topDualGamma.getD (3 : Fin 6).1 0 = 0 := by decide
    have h4 : topDualGamma.getD (4 : Fin 6).1 0 = 0 := by decide
    have h5 : topDualGamma.getD (5 : Fin 6).1 0 = 2555946900 := by decide
    rw [h0, h1, h2, h3, h4, h5]
    ring
  rw [hexp] at hdot
  omega

lemma l1Norm_linComb4_ge_of_c4_ge_two {c : Fin 5 → ℤ} (hc4 : 2 ≤ c 4) :
    10073820 ≤ l1Norm (linComb4 c) := by
  obtain ⟨_, hdot⟩ := validDual4_sound deg4Dual_valid c
  have hexp :
      (∑ r : Fin 5, deg4DualGamma.getD r.1 0 * c r) = 281606500640038080 * c 4 := by
    rw [Fin.sum_univ_five]
    have h0 : deg4DualGamma.getD (0 : Fin 5).1 0 = 0 := by decide
    have h1 : deg4DualGamma.getD (1 : Fin 5).1 0 = 0 := by decide
    have h2 : deg4DualGamma.getD (2 : Fin 5).1 0 = 0 := by decide
    have h3 : deg4DualGamma.getD (3 : Fin 5).1 0 = 0 := by decide
    have h4 : deg4DualGamma.getD (4 : Fin 5).1 0 = 281606500640038080 := by decide
    rw [h0, h1, h2, h3, h4]
    ring
  rw [hexp] at hdot
  omega

/-! ## Explicit minimizer `optPsi33_27`, monic witness `monicPsi33_27`, and global classification -/

/-- The unique (up to sign) nonzero `ℓ₁`-minimizer in `nullspace(M̂(33, 27)) ∩ ℤ^{34}`,
corresponding to `(1 - X)^28 (2 (1 + X)^5 - X (1 + X)^3) = (1 - X)^28 (2 + 9 X + 17 X^2 + 17 X^3 + 9 X^4 + 2 X^5)`. -/
def optPsi33_27 : Fin 34 → ℤ :=
  linComb5 optCoords5

/-- The optimal odd-endpoint / `ψ_{33} = 1` vector `(1 - X)^28 (1 + X)^5` in
`nullspace(M̂(33, 27)) ∩ ℤ^{34}`. -/
def monicPsi33_27 : Fin 34 → ℤ :=
  linComb5 monicCoords5

noncomputable def optPoly5 : Polynomial ℤ :=
  C 2 * e5Poly 5 - e5Poly 3

noncomputable def monicPoly5 : Polynomial ℤ :=
  e5Poly 5

lemma optPoly5_deg : ∀ k > 5, optPoly5.coeff k = 0 := by
  intro k hk
  unfold optPoly5 e5Poly
  rw [coeff_sub, coeff_C_mul, coeff_polyOfList, coeff_polyOfList]
  rw [getD_eq_zero_of_length_le _ ((e5InitList_length_le _).trans (by omega)),
      getD_eq_zero_of_length_le _ ((e5InitList_length_le _).trans (by omega))]
  ring

lemma coords5_optPoly5 : coords5 optPoly5 = optCoords5 := by
  funext r
  have hcoeff : ∀ k : ℕ, optPoly5.coeff k =
      2 * (e5InitList 5).getD k 0 - (e5InitList 3).getD k 0 := by
    intro k
    unfold optPoly5 e5Poly
    rw [coeff_sub, coeff_C_mul, coeff_polyOfList, coeff_polyOfList]
  have hrcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
  rcases hrcases with rfl | rfl | rfl | rfl | rfl | rfl <;>
    · unfold coords5 optCoords5
      simp only [hcoeff]
      decide

lemma optPsi33_27_eq_vecOfPoly :
    optPsi33_27 = vecOfPoly 33 ((1 - X : Polynomial ℤ) ^ 28 * optPoly5) := by
  rw [vecOfPoly_one_sub_X_28_mul_eq_linComb5 optPoly5_deg, coords5_optPoly5]
  rfl

theorem inSymNullspace_optPsi33_27 : InSymNullspace 33 27 optPsi33_27 := by
  rw [optPsi33_27_eq_vecOfPoly]
  exact inSymNullspace_vecOfPoly_of_dvd (dvd_mul_right _ _)
    (fun _ hk => coeff_one_sub_X_pow_mul_gt 28 5 optPoly5_deg hk)

theorem optPsi33_27_last : optPsi33_27 ⟨33, by decide⟩ = 2 := by
  unfold optPsi33_27 linComb5
  rw [Fin.sum_univ_six]
  decide

theorem optPsi33_27_ne_zero : optPsi33_27 ≠ 0 := by
  intro h0
  have h := congrFun h0 ⟨33, by decide⟩
  rw [optPsi33_27_last] at h
  exact absurd h (by decide)

theorem l1Norm_optPsi33_27 : l1Norm optPsi33_27 = 10022580 := by
  have hfast :
      fastSum 34 (fun i =>
        (Int.natAbs
          (optCoords5 0 * basis5Vec 0 i +
           optCoords5 1 * basis5Vec 1 i +
           optCoords5 2 * basis5Vec 2 i +
           optCoords5 3 * basis5Vec 3 i +
           optCoords5 4 * basis5Vec 4 i +
           optCoords5 5 * basis5Vec 5 i) : ℤ)) = 10022580 := by
    decide
  rw [fastSum_eq_sum] at hfast
  unfold l1Norm optPsi33_27 linComb5
  rw [← hfast]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Int.natCast_natAbs, Fin.sum_univ_six]

lemma monicPoly5_deg : ∀ k > 5, monicPoly5.coeff k = 0 := by
  intro k hk
  unfold monicPoly5 e5Poly
  rw [coeff_polyOfList, getD_eq_zero_of_length_le _ ((e5InitList_length_le _).trans (by omega))]

lemma coords5_monicPoly5 : coords5 monicPoly5 = monicCoords5 := by
  funext r
  have hcoeff : ∀ k : ℕ, monicPoly5.coeff k = (e5InitList 5).getD k 0 := by
    intro k
    unfold monicPoly5 e5Poly
    rw [coeff_polyOfList]
  have hrcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
  rcases hrcases with rfl | rfl | rfl | rfl | rfl | rfl <;>
    · unfold coords5 monicCoords5
      simp only [hcoeff]
      decide

lemma monicPsi33_27_eq_vecOfPoly :
    monicPsi33_27 = vecOfPoly 33 ((1 - X : Polynomial ℤ) ^ 28 * monicPoly5) := by
  rw [vecOfPoly_one_sub_X_28_mul_eq_linComb5 monicPoly5_deg, coords5_monicPoly5]
  rfl

theorem inSymNullspace_monicPsi33_27 : InSymNullspace 33 27 monicPsi33_27 := by
  rw [monicPsi33_27_eq_vecOfPoly]
  exact inSymNullspace_vecOfPoly_of_dvd (dvd_mul_right _ _)
    (fun _ hk => coeff_one_sub_X_pow_mul_gt 28 5 monicPoly5_deg hk)

theorem monicPsi33_27_last : monicPsi33_27 ⟨33, by decide⟩ = 1 := by
  unfold monicPsi33_27 linComb5
  rw [Fin.sum_univ_six]
  decide

theorem l1Norm_monicPsi33_27 : l1Norm monicPsi33_27 = 10073820 := by
  have hfast :
      fastSum 34 (fun i => (Int.natAbs (basis5Vec 5 i) : ℤ)) = 10073820 := by
    decide
  rw [fastSum_eq_sum] at hfast
  unfold l1Norm monicPsi33_27 linComb5
  rw [← hfast]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Int.natCast_natAbs, Fin.sum_univ_six]
  congr 1
  have h0 : monicCoords5 0 = 0 := by decide
  have h1 : monicCoords5 1 = 0 := by decide
  have h2 : monicCoords5 2 = 0 := by decide
  have h3 : monicCoords5 3 = 0 := by decide
  have h4 : monicCoords5 4 = 0 := by decide
  have h5 : monicCoords5 5 = 1 := by decide
  rw [h0, h1, h2, h3, h4, h5]
  ring

/-! ## Complete classification of `nullspace(M̂(33, 27)) ∩ ℤ^{34} \ {0}` and refutation of Conjecture 4 -/

lemma poly_pos_coeff5_dichotomy {P : Polynomial ℤ}
    (hP : ∀ k > 5, P.coeff k = 0) (hpos : 1 ≤ P.coeff 5) :
    10073820 ≤ polyL1Norm ((1 - X : Polynomial ℤ) ^ 28 * P) ∨
      vecOfPoly 33 ((1 - X : Polynomial ℤ) ^ 28 * P) = optPsi33_27 := by
  rw [polyL1Norm_one_sub_X_28_mul_eq_l1Norm_linComb5 hP,
      vecOfPoly_one_sub_X_28_mul_eq_linComb5 hP]
  have hc5 : coords5 P 5 = P.coeff 5 := rfl
  by_cases h1 : P.coeff 5 = 1
  · exact Or.inl (l1Norm_linComb5_ge_of_c5_eq_one (hc5.trans h1))
  · by_cases h2 : P.coeff 5 = 2
    · rcases l1Norm_linComb5_c5_eq_two (hc5.trans h2) with hge | heq
      · exact Or.inl hge
      · exact Or.inr (by rw [heq]; rfl)
    · exact Or.inl (l1Norm_linComb5_ge_of_c5_ge_three (by omega))

lemma poly_coeff5_zero_ge {P : Polynomial ℤ}
    (hP0 : P ≠ 0) (hP : ∀ k > 5, P.coeff k = 0) (hz : P.coeff 5 = 0) :
    10073820 ≤ polyL1Norm ((1 - X : Polynomial ℤ) ^ 28 * P) := by
  let k : ℕ := P.natDegree
  have hck_ne : P.coeff k ≠ 0 := leadingCoeff_ne_zero.mpr hP0
  have hk_le4 : k ≤ 4 := by
    by_contra hgt
    have hk5 : k = 5 ∨ 5 < k := by omega
    rcases hk5 with heq | hlt
    · exact hck_ne (heq ▸ hz)
    · exact hck_ne (hP k hlt)
  let Ppos : Polynomial ℤ := if 0 ≤ P.coeff k then P else -P
  have hPpos_top : Ppos.coeff k = |P.coeff k| := by
    dsimp [Ppos]
    split_ifs with hnonneg
    · exact (abs_of_nonneg hnonneg).symm
    · rw [coeff_neg, abs_of_neg (by omega)]
  have hPpos_gt : ∀ j > k, Ppos.coeff j = 0 := by
    intro j hj
    dsimp [Ppos]
    have h0 : P.coeff j = 0 := coeff_eq_zero_of_natDegree_lt hj
    split_ifs <;> simp [h0]
  have hnorm_eq :
      polyL1Norm ((1 - X : Polynomial ℤ) ^ 28 * Ppos) =
        polyL1Norm ((1 - X : Polynomial ℤ) ^ 28 * P) := by
    dsimp [Ppos]
    split_ifs
    · rfl
    · rw [mul_neg, polyL1Norm_neg]
  have habs_ge1 : 1 ≤ |P.coeff k| := Int.one_le_abs hck_ne
  by_cases habs1 : |P.coeff k| = 1
  · let Pshift : Polynomial ℤ := Ppos * X ^ (5 - k)
    have hdeg5 : ∀ j > 5, Pshift.coeff j = 0 := by
      intro j hj
      dsimp [Pshift]
      rw [mul_comm, coeff_X_pow_mul']
      split_ifs with hle
      · exact hPpos_gt (j - (5 - k)) (by omega)
      · rfl
    have htop5 : Pshift.coeff 5 = 1 := by
      dsimp [Pshift]
      rw [mul_comm, coeff_X_pow_mul']
      have hle : 5 - k ≤ 5 := Nat.sub_le 5 k
      have hsub : 5 - (5 - k) = k := by omega
      simp [hle, hsub, hPpos_top, habs1]
    have hc5 : coords5 Pshift 5 = 1 := htop5
    have hge := l1Norm_linComb5_ge_of_c5_eq_one hc5
    rw [← polyL1Norm_one_sub_X_28_mul_eq_l1Norm_linComb5 hdeg5] at hge
    have hmulX : (1 - X : Polynomial ℤ) ^ 28 * Pshift =
        ((1 - X : Polynomial ℤ) ^ 28 * Ppos) * X ^ (5 - k) := by
      dsimp [Pshift]; ring
    rwa [hmulX, polyL1Norm_mul_X_pow, hnorm_eq] at hge
  · have habs_ge2 : 2 ≤ |P.coeff k| := by omega
    let Pshift4 : Polynomial ℤ := Ppos * X ^ (4 - k)
    have hdeg4 : ∀ j > 4, Pshift4.coeff j = 0 := by
      intro j hj
      dsimp [Pshift4]
      rw [mul_comm, coeff_X_pow_mul']
      split_ifs with hle
      · exact hPpos_gt (j - (4 - k)) (by omega)
      · rfl
    have htop4 : 2 ≤ Pshift4.coeff 4 := by
      dsimp [Pshift4]
      rw [mul_comm, coeff_X_pow_mul']
      have hle : 4 - k ≤ 4 := Nat.sub_le 4 k
      have hsub : 4 - (4 - k) = k := by omega
      simpa [hle, hsub, hPpos_top] using habs_ge2
    have hc4 : 2 ≤ coords4 Pshift4 4 := htop4
    have hge := l1Norm_linComb4_ge_of_c4_ge_two hc4
    rw [← polyL1Norm_one_sub_X_28_mul_eq_l1Norm_linComb4 hdeg4] at hge
    have hmulX : (1 - X : Polynomial ℤ) ^ 28 * Pshift4 =
        ((1 - X : Polynomial ℤ) ^ 28 * Ppos) * X ^ (4 - k) := by
      dsimp [Pshift4]; ring
    rwa [hmulX, polyL1Norm_mul_X_pow, hnorm_eq] at hge

/-- Exact classification of all nonzero vectors in `nullspace(M̂(33, 27)) ∩ ℤ^{34}`:
every nonzero `ψ` either equals `optPsi33_27` or `-optPsi33_27` (with `‖ψ‖₁ = 10,022,580` and
`ψ_{33} = ±2`) or has `ℓ₁`-norm at least `10,073,820`. -/
theorem nullspace_33_27_classification {ψ : Fin 34 → ℤ}
    (hψ0 : ψ ≠ 0) (hψ : InSymNullspace 33 27 ψ) :
    ψ = optPsi33_27 ∨ ψ = -optPsi33_27 ∨ 10073820 ≤ l1Norm ψ := by
  obtain ⟨P, hEq⟩ := (inSymNullspace_iff_one_sub_X_pow_dvd ψ).mp hψ
  have hEq' : (1 - X : Polynomial ℤ) ^ 28 * P = polyOfVec ψ := hEq.symm
  have hP0 : P ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hEq'
    exact hψ0 ((polyOfVec_eq_zero_iff ψ).mp hEq'.symm)
  have hPdeg : ∀ k > 5, P.coeff k = 0 :=
    quotient_coeff_gt_zero_of_one_sub_X_pow_mul (n := 33) (d := 27) (by decide) hEq'
  have hl1 : l1Norm ψ = polyL1Norm ((1 - X : Polynomial ℤ) ^ 28 * P) := by
    rw [hEq', polyL1Norm_polyOfVec]
  have hvec : ψ = vecOfPoly 33 ((1 - X : Polynomial ℤ) ^ 28 * P) := by
    rw [hEq', vecOfPoly_polyOfVec]
  by_cases hpos : 1 ≤ P.coeff 5
  · rcases poly_pos_coeff5_dichotomy hPdeg hpos with hge | hopt
    · exact Or.inr (Or.inr (hl1 ▸ hge))
    · exact Or.inl (hvec.trans hopt)
  · by_cases hneg : P.coeff 5 ≤ -1
    · have hneg_deg : ∀ k > 5, (-P).coeff k = 0 := fun k hk => by simp [hPdeg k hk]
      have hneg_pos : 1 ≤ (-P).coeff 5 := by rw [coeff_neg]; omega
      rcases poly_pos_coeff5_dichotomy hneg_deg hneg_pos with hge | hopt
      · rw [mul_neg, polyL1Norm_neg] at hge
        exact Or.inr (Or.inr (hl1 ▸ hge))
      · refine Or.inr (Or.inl ?_)
        funext i
        have hi := congrFun hopt i
        simp only [vecOfPoly, mul_neg, coeff_neg] at hi
        have hψi := congrFun hvec i
        simp only [vecOfPoly] at hψi
        change ψ i = -(optPsi33_27 i)
        omega
    · have hz : P.coeff 5 = 0 := by omega
      exact Or.inr (Or.inr (hl1 ▸ poly_coeff5_zero_ge hP0 hPdeg hz))

/-- Every vector in `nullspace(M̂(33, 27)) ∩ ℤ^{34}` with odd endpoint `ψ_{33}` (and in particular
every vector with `ψ_{33} = 1`) has `ℓ₁`-norm at least `10,073,820`, exceeding the global minimum
`10,022,580` by `51,240`. -/
theorem odd_last_l1Norm_ge_10073820_33_27 {ψ : Fin 34 → ℤ}
    (hψ : InSymNullspace 33 27 ψ) (hOdd : Odd (ψ ⟨33, by decide⟩)) :
    10073820 ≤ l1Norm ψ := by
  have hψ0 : ψ ≠ 0 := by
    intro h0
    rw [h0] at hOdd
    exact Int.not_odd_zero hOdd
  rcases nullspace_33_27_classification hψ0 hψ with rfl | rfl | hge
  · exfalso
    rw [optPsi33_27_last] at hOdd
    rcases hOdd with ⟨k, hk⟩
    omega
  · exfalso
    have hlast : (-optPsi33_27) ⟨33, by decide⟩ = -2 := by
      change -(optPsi33_27 ⟨33, by decide⟩) = -2
      rw [optPsi33_27_last]
    rw [hlast] at hOdd
    rcases hOdd with ⟨k, hk⟩
    omega
  · exact hge

/-- Exact odd-endpoint `ℓ₁`-minimum in `nullspace(M̂(33, 27)) ∩ ℤ^{34}`: `monicPsi33_27` belongs to
`nullspace(M̂(33, 27)) ∩ ℤ^{34}` with `monicPsi33_27 33 = 1` and `‖monicPsi33_27‖₁ = 10,073,820`,
attaining the minimum `ℓ₁`-norm over all odd-endpoint nullspace vectors. -/
theorem exact_min_odd_last_l1Norm_33_27 :
    InSymNullspace 33 27 monicPsi33_27 ∧
    monicPsi33_27 ⟨33, by decide⟩ = 1 ∧
    l1Norm monicPsi33_27 = 10073820 ∧
    ∀ ψ : Fin 34 → ℤ, InSymNullspace 33 27 ψ → Odd (ψ ⟨33, by decide⟩) →
      l1Norm monicPsi33_27 ≤ l1Norm ψ :=
  ⟨inSymNullspace_monicPsi33_27, monicPsi33_27_last, l1Norm_monicPsi33_27,
    fun _ hψ hOdd => l1Norm_monicPsi33_27.symm ▸ odd_last_l1Norm_ge_10073820_33_27 hψ hOdd⟩

/-- Refutation of Krishan and Vishwanathan's Conjecture 4 (`arXiv:2607.12346`, Section 5.1, p. 22). -/
theorem not_kvConjecture4 : ¬ KVConjecture4 := by
  intro hConj
  obtain ⟨ψ, _, hψ, hlast, hmin⟩ := hConj 33 27 (by decide) (by decide)
  have hOdd : Odd (ψ ⟨33, by decide⟩) := by
    rw [hlast]
    exact odd_one
  have hge : 10073820 ≤ l1Norm ψ := odd_last_l1Norm_ge_10073820_33_27 hψ hOdd
  have hle : l1Norm ψ ≤ l1Norm optPsi33_27 :=
    hmin optPsi33_27 optPsi33_27_ne_zero inSymNullspace_optPsi33_27
  rw [l1Norm_optPsi33_27] at hle
  omega

end TruthMines.TorusPolynomialBounds
