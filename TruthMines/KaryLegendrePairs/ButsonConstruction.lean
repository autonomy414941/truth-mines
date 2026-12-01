import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Tactic.LinearCombination
import TruthMines.KaryLegendrePairs.Defs

/-!
# Bordered Circulant Construction of Butson Hadamard Matrices (Theorem 5)

This module formalizes Theorem 5 (Parts I and II) of Kotsireas, Liu, and Winterhof,
*"$k$-ary Legendre pairs"* (`arXiv:2611.31067v1`, November 2026), together with the exact
algebraic characterization of the bordering root-of-unity conditions under root-of-unity
normalization of `(A, B)`:

- `circulant`: the `ℓ × ℓ` circulant matrix `C(A)` with `(u, v)` entry `A (v - u)`, together with
  commutativity, conjugate-transpose, PAF inner-product, and row-sum identities.
- `exists_butsonHadamard_of_border`: unified bordered block construction yielding a Butson Hadamard
  matrix `H(m, 2ℓ + 2)` for any even `m > 0` and any `m`-th root of unity `ζ`.
- `exists_butsonHadamard_odd_of_border` (Theorem 5, Part I): for odd `k`, a `k`-ary Legendre pair
  whose odd border coordinates are `(2k)`-th roots of unity gives `H(2k, 2ℓ + 2)`.
- `exists_butsonHadamard_even_of_border` (Theorem 5, Part II): for even `k`, a `k`-ary Legendre pair
  whose even border coordinates are `k`-th roots of unity gives `H(k, 2ℓ + 2)`.
- Exact algebraic characterization of the border conditions under `k`-ary scaling:
  - `exists_scale_borderOdd_of_roots`
  - `exists_scale_borderEven_of_roots`
  - `exists_scale_borderEven_of_zero_one_add_I`
  - `not_borderOdd_of_zero_left`
  - `not_borderEven_of_zero_left_of_not_dvd_four`
  - `borderEven_of_zero_left_iff`
-/

set_option autoImplicit false

namespace TruthMines.KaryLegendrePairs

open scoped BigOperators Matrix ComplexConjugate

/-! ## Circulant matrices and their PAF identities -/

/-- The `ℓ × ℓ` circulant matrix `C(A)` whose `(u, v)` entry is `A (v - u)`. -/
def circulant {ℓ : ℕ} [NeZero ℓ] (A : ZMod ℓ → ℂ) : Matrix (ZMod ℓ) (ZMod ℓ) ℂ :=
  fun u v => A (v - u)

lemma circulant_conjTranspose {ℓ : ℕ} [NeZero ℓ] (A : ZMod ℓ → ℂ) :
    (circulant A)ᴴ = circulant (fun x => star (A (-x))) := by
  ext u v
  simp [circulant, Matrix.conjTranspose_apply, neg_sub]

lemma circulant_mul_comm {ℓ : ℕ} [NeZero ℓ] (A B : ZMod ℓ → ℂ) :
    circulant A * circulant B = circulant B * circulant A := by
  ext u v
  simp only [Matrix.mul_apply, circulant]
  refine Fintype.sum_equiv (Equiv.subLeft (u + v)) _ _ fun w => ?_
  have hleft : u + v - w - u = v - w := by ring
  have hright : v - (u + v - w) = w - u := by ring
  change A (w - u) * B (v - w) = B (u + v - w - u) * A (v - (u + v - w))
  rw [hleft, hright, mul_comm]

lemma circulant_mul_conjTranspose {ℓ : ℕ} [NeZero ℓ] (A : ZMod ℓ → ℂ) (u v : ZMod ℓ) :
    (circulant A * (circulant A)ᴴ) u v = paf A (u - v) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, circulant, paf]
  refine Fintype.sum_equiv (Equiv.subRight u) _ _ fun w => ?_
  have hshift : w - u + (u - v) = w - v := by ring
  change A (w - u) * star (A (w - v)) = A (w - u) * star (A (w - u + (u - v)))
  rw [hshift]

lemma circulant_conjTranspose_mul {ℓ : ℕ} [NeZero ℓ] (A : ZMod ℓ → ℂ) (u v : ZMod ℓ) :
    ((circulant A)ᴴ * circulant A) u v = paf A (u - v) := by
  rw [circulant_conjTranspose, circulant_mul_comm, ← circulant_conjTranspose]
  exact circulant_mul_conjTranspose A u v

lemma circulant_rowSum {ℓ : ℕ} [NeZero ℓ] (A : ZMod ℓ → ℂ) (u : ZMod ℓ) :
    ∑ v : ZMod ℓ, circulant A u v = seqSum A := by
  unfold circulant seqSum
  exact Fintype.sum_equiv (Equiv.subRight u) _ _ fun _ => rfl

lemma circulant_colSum {ℓ : ℕ} [NeZero ℓ] (A : ZMod ℓ → ℂ) (u : ZMod ℓ) :
    ∑ v : ZMod ℓ, circulant A v u = seqSum A := by
  unfold circulant seqSum
  exact Fintype.sum_equiv (Equiv.subLeft u) _ _ fun _ => rfl

lemma circulant_star_rowSum {ℓ : ℕ} [NeZero ℓ] (A : ZMod ℓ → ℂ) (u : ZMod ℓ) :
    ∑ v : ZMod ℓ, star (circulant A u v) = star (seqSum A) := by
  rw [← star_sum, circulant_rowSum]

lemma circulant_conjTranspose_rowSum {ℓ : ℕ} [NeZero ℓ] (A : ZMod ℓ → ℂ) (u : ZMod ℓ) :
    ∑ v : ZMod ℓ, (circulant A)ᴴ u v = star (seqSum A) := by
  simp only [Matrix.conjTranspose_apply, circulant, seqSum]
  rw [← star_sum]
  congr 1
  exact Fintype.sum_equiv (Equiv.subLeft u) _ _ fun _ => rfl

lemma circulant_conjTranspose_star_rowSum {ℓ : ℕ} [NeZero ℓ] (A : ZMod ℓ → ℂ) (u : ZMod ℓ) :
    ∑ v : ZMod ℓ, star ((circulant A)ᴴ u v) = seqSum A := by
  rw [← star_sum, circulant_conjTranspose_rowSum, star_star]

/-! ## Unified bordered block matrix construction (Theorem 5) -/

/-- Block index type for the `(2ℓ + 2) × (2ℓ + 2)` bordered circulant matrix:
`inl false` and `inl true` are the two bordering rows/columns, while `inr (inl u)` and
`inr (inr u)` index the two `ℓ`-element circulant blocks. -/
private abbrev BorderIdx (ℓ : ℕ) := Bool ⊕ (ZMod ℓ ⊕ ZMod ℓ)

private lemma card_borderIdx (ℓ : ℕ) [NeZero ℓ] :
    Fintype.card (BorderIdx ℓ) = 2 * ℓ + 2 := by
  simp [BorderIdx, ZMod.card]
  ring

private lemma sum_borderIdx {ℓ : ℕ} [NeZero ℓ] (f : BorderIdx ℓ → ℂ) :
    ∑ c : BorderIdx ℓ, f c =
      f (Sum.inl false) + f (Sum.inl true) +
        (∑ v : ZMod ℓ, f (Sum.inr (Sum.inl v))) +
        (∑ v : ZMod ℓ, f (Sum.inr (Sum.inr v))) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_bool]
  ring

/-- The bordered block matrix of Theorem 5 in `arXiv:2611.31067v1`, parameterized by a unit-modulus
scalar `ζ` (taking `ζ = primRoot (2 * k)` in Part I and `ζ = 1` in Part II). -/
private noncomputable def borderMatrix {ℓ : ℕ} [NeZero ℓ] (ζ : ℂ) (A B : ZMod ℓ → ℂ) :
    Matrix (BorderIdx ℓ) (BorderIdx ℓ) ℂ
  | Sum.inl false, Sum.inl false => borderOddZ (seqSum A) (seqSum B)
  | Sum.inl false, Sum.inl true => borderOddW ζ (seqSum A) (seqSum B)
  | Sum.inl false, Sum.inr (Sum.inl _) => 1
  | Sum.inl false, Sum.inr (Sum.inr _) => 1
  | Sum.inl true, Sum.inl false => star (borderOddW ζ (seqSum A) (seqSum B))
  | Sum.inl true, Sum.inl true => -star (borderOddZ (seqSum A) (seqSum B))
  | Sum.inl true, Sum.inr (Sum.inl _) => ζ
  | Sum.inl true, Sum.inr (Sum.inr _) => -ζ
  | Sum.inr (Sum.inl _), Sum.inl false => 1
  | Sum.inr (Sum.inl _), Sum.inl true => star ζ
  | Sum.inr (Sum.inl u), Sum.inr (Sum.inl v) => circulant A u v
  | Sum.inr (Sum.inl u), Sum.inr (Sum.inr v) => circulant B u v
  | Sum.inr (Sum.inr _), Sum.inl false => 1
  | Sum.inr (Sum.inr _), Sum.inl true => -star ζ
  | Sum.inr (Sum.inr u), Sum.inr (Sum.inl v) => (circulant B)ᴴ u v
  | Sum.inr (Sum.inr u), Sum.inr (Sum.inr v) => -(circulant A)ᴴ u v

private lemma neg_pow_eq_one_of_even {m : ℕ} (hm : Even m) {x : ℂ} (hx : x ^ m = 1) :
    (-x) ^ m = 1 := by
  rw [hm.neg_pow, hx]

private lemma borderMatrix_entries_pow {m ℓ : ℕ} [NeZero ℓ] (hmEven : Even m)
    {ζ : ℂ} {A B : ZMod ℓ → ℂ}
    (hζ : ζ ^ m = 1) (hA : IsKary m A) (hB : IsKary m B)
    (hz : borderOddZ (seqSum A) (seqSum B) ^ m = 1)
    (hw : borderOddW ζ (seqSum A) (seqSum B) ^ m = 1)
    (r c : BorderIdx ℓ) :
    borderMatrix ζ A B r c ^ m = 1 := by
  rcases r with (false | true) | (u | u) <;> rcases c with (false | true) | (v | v)
  · exact hz
  · exact hw
  · exact one_pow m
  · exact one_pow m
  · exact star_pow_eq_one hw
  · exact neg_pow_eq_one_of_even hmEven (star_pow_eq_one hz)
  · exact hζ
  · exact neg_pow_eq_one_of_even hmEven hζ
  · exact one_pow m
  · exact star_pow_eq_one hζ
  · exact hA (v - u)
  · exact hB (v - u)
  · exact one_pow m
  · exact neg_pow_eq_one_of_even hmEven (star_pow_eq_one hζ)
  · exact star_pow_eq_one (hB (u - v))
  · exact neg_pow_eq_one_of_even hmEven (star_pow_eq_one (hA (u - v)))

private lemma borderOdd_sub_conj_mul (ζ α β : ℂ) (hζ : star ζ * ζ = 1) :
    star (borderOddW ζ α β) - star (borderOddZ α β) * ζ + ζ * star α - ζ * star β = 0 := by
  have hconj := congrArg star (borderOdd_sub ζ α β hζ)
  simp only [star_sub, star_mul] at hconj
  have hmul := congrArg (· * ζ) hconj
  calc
    star (borderOddW ζ α β) - star (borderOddZ α β) * ζ + ζ * star α - ζ * star β
        = (star ζ * ζ) * star (borderOddW ζ α β) - star (borderOddZ α β) * ζ +
            ζ * star α - ζ * star β := by rw [hζ, one_mul]
    _ = -((star (borderOddZ α β) - star ζ * star (borderOddW ζ α β)) * ζ -
            (star α - star β) * ζ) := by ring
    _ = 0 := by rw [hmul, sub_self, neg_zero]

private lemma borderOdd_add_conj_mul (ζ α β : ℂ) (hζ : star ζ * ζ = 1) :
    star (borderOddW ζ α β) + star (borderOddZ α β) * ζ + ζ * β + ζ * α = 0 := by
  have hconj := congrArg star (borderOdd_add ζ α β hζ)
  simp only [star_add, star_sub, star_neg, star_mul, star_star] at hconj
  have hmul := congrArg (· * ζ) hconj
  calc
    star (borderOddW ζ α β) + star (borderOddZ α β) * ζ + ζ * β + ζ * α
        = (star ζ * ζ) * star (borderOddW ζ α β) + star (borderOddZ α β) * ζ +
            ζ * β + ζ * α := by rw [hζ, one_mul]
    _ = (star (borderOddZ α β) + star ζ * star (borderOddW ζ α β)) * ζ - (-α - β) * ζ := by
          ring
    _ = 0 := by rw [hmul, sub_self]

private lemma mul_conjTranspose_symm {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) (r c : ι) :
    (M * Mᴴ) c r = star ((M * Mᴴ) r c) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_sum, star_mul, star_star]

private lemma borderMatrix_rowFirst_rowSecond {ℓ : ℕ} [NeZero ℓ] (ζ : ℂ) (A B : ZMod ℓ → ℂ) :
    (borderMatrix ζ A B * (borderMatrix ζ A B)ᴴ) (Sum.inl false) (Sum.inl true) = 0 := by
  rw [Matrix.mul_apply, sum_borderIdx]
  simp only [Matrix.conjTranspose_apply, borderMatrix, star_neg, star_star, one_mul,
    Finset.sum_neg_distrib]
  ring

private lemma borderMatrix_rowFirst_lowerLeft {ℓ : ℕ} [NeZero ℓ] (ζ : ℂ) (A B : ZMod ℓ → ℂ)
    (hζ : star ζ * ζ = 1) (u : ZMod ℓ) :
    (borderMatrix ζ A B * (borderMatrix ζ A B)ᴴ) (Sum.inl false) (Sum.inr (Sum.inl u)) = 0 := by
  rw [Matrix.mul_apply, sum_borderIdx]
  simp only [Matrix.conjTranspose_apply, borderMatrix, star_one, star_star, mul_one, one_mul,
    circulant_star_rowSum]
  have hadd := borderOdd_add ζ (seqSum A) (seqSum B) hζ
  linear_combination hadd

private lemma borderMatrix_rowFirst_lowerRight {ℓ : ℕ} [NeZero ℓ] (ζ : ℂ) (A B : ZMod ℓ → ℂ)
    (hζ : star ζ * ζ = 1) (u : ZMod ℓ) :
    (borderMatrix ζ A B * (borderMatrix ζ A B)ᴴ) (Sum.inl false) (Sum.inr (Sum.inr u)) = 0 := by
  rw [Matrix.mul_apply, sum_borderIdx]
  simp only [Matrix.conjTranspose_apply, borderMatrix, star_one, star_neg, star_star, mul_one,
    one_mul, Finset.sum_neg_distrib, circulant_colSum]
  have hsub := borderOdd_sub ζ (seqSum A) (seqSum B) hζ
  linear_combination hsub

private lemma borderMatrix_rowSecond_lowerLeft {ℓ : ℕ} [NeZero ℓ] (ζ : ℂ) (A B : ZMod ℓ → ℂ)
    (hζ : star ζ * ζ = 1) (u : ZMod ℓ) :
    (borderMatrix ζ A B * (borderMatrix ζ A B)ᴴ) (Sum.inl true) (Sum.inr (Sum.inl u)) = 0 := by
  rw [Matrix.mul_apply, sum_borderIdx]
  simp only [Matrix.conjTranspose_apply, borderMatrix, star_one, star_star, mul_one,
    neg_mul, Finset.sum_neg_distrib, ← Finset.mul_sum, circulant_star_rowSum]
  have h := borderOdd_sub_conj_mul ζ (seqSum A) (seqSum B) hζ
  linear_combination h

private lemma borderMatrix_rowSecond_lowerRight {ℓ : ℕ} [NeZero ℓ] (ζ : ℂ) (A B : ZMod ℓ → ℂ)
    (hζ : star ζ * ζ = 1) (u : ZMod ℓ) :
    (borderMatrix ζ A B * (borderMatrix ζ A B)ᴴ) (Sum.inl true) (Sum.inr (Sum.inr u)) = 0 := by
  rw [Matrix.mul_apply, sum_borderIdx]
  simp only [Matrix.conjTranspose_apply, borderMatrix, star_one, star_neg, star_star, mul_one,
    neg_mul, mul_neg, neg_neg, ← Finset.mul_sum, circulant_colSum]
  have h := borderOdd_add_conj_mul ζ (seqSum A) (seqSum B) hζ
  linear_combination h

private lemma borderMatrix_lowerLeft_lowerRight {ℓ : ℕ} [NeZero ℓ] (ζ : ℂ) (A B : ZMod ℓ → ℂ)
    (hζ : star ζ * ζ = 1) (u v : ZMod ℓ) :
    (borderMatrix ζ A B * (borderMatrix ζ A B)ᴴ) (Sum.inr (Sum.inl u)) (Sum.inr (Sum.inr v)) = 0 := by
  rw [Matrix.mul_apply, sum_borderIdx]
  simp only [Matrix.conjTranspose_apply, borderMatrix, star_one, star_neg, star_star, mul_one,
    mul_neg, Finset.sum_neg_distrib]
  have hcomm :
      ∑ c : ZMod ℓ, circulant A u c * circulant B c v =
        ∑ c : ZMod ℓ, circulant B u c * circulant A c v := by
    simpa [Matrix.mul_apply] using congrFun (congrFun (circulant_mul_comm A B) u) v
  rw [hcomm, hζ]
  ring

private lemma borderMatrix_mul_conjTranspose {k ℓ : ℕ} [NeZero ℓ] (hk : 0 < k)
    {ζ : ℂ} (hζ : star ζ * ζ = 1) {A B : ZMod ℓ → ℂ} (hLP : IsKaryLegendrePair k A B) :
    borderMatrix ζ A B * (borderMatrix ζ A B)ᴴ =
      ((2 * ℓ + 2 : ℕ) : ℂ) • (1 : Matrix (BorderIdx ℓ) (BorderIdx ℓ) ℂ) := by
  have hζMul : ζ * star ζ = 1 := by rw [mul_comm]; exact hζ
  have hzw :
      borderOddZ (seqSum A) (seqSum B) * star (borderOddZ (seqSum A) (seqSum B)) +
        borderOddW ζ (seqSum A) (seqSum B) * star (borderOddW ζ (seqSum A) (seqSum B)) = 2 := by
    rw [borderOdd_normSq ζ _ _ hζ, hLP.sum_normSq_eq_two hk]
  ext r c
  rcases r with (false | true) | (u | u) <;> rcases c with (false | true) | (v | v)
  · -- (rowFirst, rowFirst)
    rw [Matrix.mul_apply, sum_borderIdx]
    simp only [Matrix.conjTranspose_apply, borderMatrix, star_one, mul_one, Finset.sum_const,
      Finset.card_univ, ZMod.card, nsmul_eq_mul, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul]
    push_cast
    linear_combination hzw
  · -- (rowFirst, rowSecond)
    rw [borderMatrix_rowFirst_rowSecond]
    simp
  · -- (rowFirst, lowerLeft)
    rw [borderMatrix_rowFirst_lowerLeft ζ A B hζ v]
    simp
  · -- (rowFirst, lowerRight)
    rw [borderMatrix_rowFirst_lowerRight ζ A B hζ v]
    simp
  · -- (rowSecond, rowFirst)
    rw [mul_conjTranspose_symm, borderMatrix_rowFirst_rowSecond, star_zero]
    simp
  · -- (rowSecond, rowSecond)
    rw [Matrix.mul_apply, sum_borderIdx]
    simp only [Matrix.conjTranspose_apply, borderMatrix, star_neg, star_star, neg_mul, mul_neg,
      neg_neg, hζMul, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    push_cast
    linear_combination hzw
  · -- (rowSecond, lowerLeft)
    rw [borderMatrix_rowSecond_lowerLeft ζ A B hζ v]
    simp
  · -- (rowSecond, lowerRight)
    rw [borderMatrix_rowSecond_lowerRight ζ A B hζ v]
    simp
  · -- (lowerLeft, rowFirst)
    rw [mul_conjTranspose_symm, borderMatrix_rowFirst_lowerLeft ζ A B hζ u, star_zero]
    simp
  · -- (lowerLeft, rowSecond)
    rw [mul_conjTranspose_symm, borderMatrix_rowSecond_lowerLeft ζ A B hζ u, star_zero]
    simp
  · -- (lowerLeft, lowerLeft)
    rw [Matrix.mul_apply, sum_borderIdx]
    simp only [Matrix.conjTranspose_apply, borderMatrix, star_one, star_star, mul_one]
    have hA : ∑ w : ZMod ℓ, circulant A u w * star (circulant A v w) = paf A (u - v) := by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using circulant_mul_conjTranspose A u v
    have hB : ∑ w : ZMod ℓ, circulant B u w * star (circulant B v w) = paf B (u - v) := by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using circulant_mul_conjTranspose B u v
    rw [hζ, hA, hB]
    by_cases huv : u = v
    · subst huv
      simp only [sub_self, paf_zero hk hLP.1, paf_zero hk hLP.2.1, Matrix.smul_apply,
        Matrix.one_apply_eq, smul_eq_mul, mul_one]
      push_cast
      ring
    · have hne : (Sum.inr (Sum.inl u) : BorderIdx ℓ) ≠ Sum.inr (Sum.inl v) := by
        intro h
        exact huv (Sum.inl.inj (Sum.inr.inj h))
      rw [Matrix.smul_apply, Matrix.one_apply_ne hne, smul_zero]
      have hpaf := hLP.2.2 (u - v) (sub_ne_zero.mpr huv)
      linear_combination hpaf
  · -- (lowerLeft, lowerRight)
    rw [borderMatrix_lowerLeft_lowerRight ζ A B hζ u v]
    simp
  · -- (lowerRight, rowFirst)
    rw [mul_conjTranspose_symm, borderMatrix_rowFirst_lowerRight ζ A B hζ u, star_zero]
    simp
  · -- (lowerRight, rowSecond)
    rw [mul_conjTranspose_symm, borderMatrix_rowSecond_lowerRight ζ A B hζ u, star_zero]
    simp
  · -- (lowerRight, lowerLeft)
    rw [mul_conjTranspose_symm, borderMatrix_lowerLeft_lowerRight ζ A B hζ v u, star_zero]
    simp
  · -- (lowerRight, lowerRight)
    rw [Matrix.mul_apply, sum_borderIdx]
    simp only [Matrix.conjTranspose_apply, borderMatrix, star_one, star_neg, star_star, mul_one,
      neg_mul, mul_neg, neg_neg]
    have hB :
        ∑ w : ZMod ℓ, star (circulant B w u) * circulant B w v = paf B (u - v) := by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using circulant_conjTranspose_mul B u v
    have hA :
        ∑ w : ZMod ℓ, star (circulant A w u) * circulant A w v = paf A (u - v) := by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using circulant_conjTranspose_mul A u v
    rw [hζ, hB, hA]
    by_cases huv : u = v
    · subst huv
      simp only [sub_self, paf_zero hk hLP.1, paf_zero hk hLP.2.1, Matrix.smul_apply,
        Matrix.one_apply_eq, smul_eq_mul, mul_one]
      push_cast
      ring
    · have hne : (Sum.inr (Sum.inr u) : BorderIdx ℓ) ≠ Sum.inr (Sum.inr v) := by
        intro h
        exact huv (Sum.inr.inj (Sum.inr.inj h))
      rw [Matrix.smul_apply, Matrix.one_apply_ne hne, smul_zero]
      have hpaf := hLP.2.2 (u - v) (sub_ne_zero.mpr huv)
      linear_combination hpaf

/-- Unified bordered circulant construction of a Butson Hadamard matrix `H(m, 2ℓ + 2)` from a
`k`-ary Legendre pair `(A, B)`, given an even root-of-unity order `m > 0`, a scalar `ζ` with
`ζ ^ m = 1`, `A` and `B` being `m`-ary, and the border coordinates being `m`-th roots of unity. -/
theorem exists_butsonHadamard_of_border {k m ℓ : ℕ} [NeZero ℓ] (hk : 0 < k) (hm : 0 < m)
    (hmEven : Even m) {ζ : ℂ} (hζ : ζ ^ m = 1) {A B : ZMod ℓ → ℂ}
    (hLP : IsKaryLegendrePair k A B) (hAm : IsKary m A) (hBm : IsKary m B)
    (hz : borderOddZ (seqSum A) (seqSum B) ^ m = 1)
    (hw : borderOddW ζ (seqSum A) (seqSum B) ^ m = 1) :
    ∃ H : Matrix (Fin (2 * ℓ + 2)) (Fin (2 * ℓ + 2)) ℂ,
      IsButsonHadamard m (2 * ℓ + 2) H := by
  let e : BorderIdx ℓ ≃ Fin (2 * ℓ + 2) := Fintype.equivFinOfCardEq (card_borderIdx ℓ)
  let M : Matrix (BorderIdx ℓ) (BorderIdx ℓ) ℂ := borderMatrix ζ A B
  refine ⟨fun i j => M (e.symm i) (e.symm j), ?_, ?_⟩
  · intro i j
    exact borderMatrix_entries_pow hmEven hζ hAm hBm hz hw (e.symm i) (e.symm j)
  · have hM := borderMatrix_mul_conjTranspose hk (star_mul_eq_one_of_pow_eq_one hm hζ) hLP
    ext i j
    have hsum :
        ∑ c : Fin (2 * ℓ + 2), M (e.symm i) (e.symm c) * star (M (e.symm j) (e.symm c)) =
          (M * Mᴴ) (e.symm i) (e.symm j) := by
      rw [Matrix.mul_apply]
      refine Fintype.sum_equiv e.symm _ _ fun _ => ?_
      simp [Matrix.conjTranspose_apply]
    change ∑ c : Fin (2 * ℓ + 2), M (e.symm i) (e.symm c) * star (M (e.symm j) (e.symm c)) = _
    rw [hsum, hM]
    simp [Matrix.smul_apply, Matrix.one_apply, e.symm.injective.eq_iff]

/-- **Theorem 5 (Part I)** of Kotsireas–Liu–Winterhof (`arXiv:2611.31067v1`):
for odd `k > 0`, a `k`-ary Legendre pair `(A, B)` of length `ℓ` whose odd border coordinates are
`(2k)`-th roots of unity yields a Butson Hadamard matrix `H(2k, 2ℓ + 2)`. -/
theorem exists_butsonHadamard_odd_of_border {k ℓ : ℕ} [NeZero ℓ] (hk : 0 < k) (hodd : Odd k)
    {A B : ZMod ℓ → ℂ} (hLP : IsKaryLegendrePair k A B)
    (hz : borderOddZ (seqSum A) (seqSum B) ^ (2 * k) = 1)
    (hw : borderOddW (primRoot (2 * k)) (seqSum A) (seqSum B) ^ (2 * k) = 1) :
    ∃ H : Matrix (Fin (2 * ℓ + 2)) (Fin (2 * ℓ + 2)) ℂ,
      IsButsonHadamard (2 * k) (2 * ℓ + 2) H := by
  have _ := hodd
  have h2kPos : 0 < 2 * k := by omega
  have hA2k : IsKary (2 * k) A := fun j => by
    rw [mul_comm, pow_mul, hLP.1 j, one_pow]
  have hB2k : IsKary (2 * k) B := fun j => by
    rw [mul_comm, pow_mul, hLP.2.1 j, one_pow]
  exact exists_butsonHadamard_of_border hk h2kPos (even_two_mul k)
    (primRoot_pow h2kPos.ne') hLP hA2k hB2k hz hw

/-- **Theorem 5 (Part II)** of Kotsireas–Liu–Winterhof (`arXiv:2611.31067v1`):
for even `k > 0`, a `k`-ary Legendre pair `(A, B)` of length `ℓ` whose even border coordinates are
`k`-th roots of unity yields a Butson Hadamard matrix `H(k, 2ℓ + 2)`. -/
theorem exists_butsonHadamard_even_of_border {k ℓ : ℕ} [NeZero ℓ] (hk : 0 < k) (heven : Even k)
    {A B : ZMod ℓ → ℂ} (hLP : IsKaryLegendrePair k A B)
    (hx : borderEvenX (seqSum A) (seqSum B) ^ k = 1)
    (hy : borderEvenY (seqSum A) (seqSum B) ^ k = 1) :
    ∃ H : Matrix (Fin (2 * ℓ + 2)) (Fin (2 * ℓ + 2)) ℂ,
      IsButsonHadamard k (2 * ℓ + 2) H := by
  have hz : borderOddZ (seqSum A) (seqSum B) ^ k = 1 := hx
  have hw : borderOddW 1 (seqSum A) (seqSum B) ^ k = 1 := by
    simpa [borderOddW, borderEvenY] using hy
  exact exists_butsonHadamard_of_border hk hk heven (one_pow k) hLP hLP.1 hLP.2.1 hz hw

/-! ## Algebraic characterization of border conditions under normalization -/

private lemma exists_scale_to_pm_one_of_pow_two_mul {k : ℕ} (hk : 0 < k) (hodd : Odd k)
    {a : ℂ} (ha : a ^ (2 * k) = 1) :
    ∃ u : ℂ, u ^ k = 1 ∧ (u * a = 1 ∨ u * a = -1) := by
  have hsq : (a ^ k) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, ha]
  rcases sq_eq_one_iff.mp hsq with hak | hak
  · refine ⟨star a, star_pow_eq_one hak, Or.inl ?_⟩
    exact star_mul_eq_one_of_pow_eq_one hk hak
  · refine ⟨-star a, ?_, Or.inr ?_⟩
    · calc
        (-star a) ^ k = (-1 * star a) ^ k := by ring
        _ = (-1 : ℂ) ^ k * star a ^ k := mul_pow (-1) (star a) k
        _ = (-1) * star (a ^ k) := by rw [hodd.neg_one_pow, star_pow]
        _ = (-1) * star (-1 : ℂ) := by rw [hak]
        _ = 1 := by simp
    · have h2kPos : 0 < 2 * k := by omega
      rw [neg_mul, star_mul_eq_one_of_pow_eq_one h2kPos ha]

/-- For odd `k > 0`, whenever `seqSum A` and `seqSum B` are `(2k)`-th roots of unity, there exist
`k`-th roots of unity `u, v` scaling `(A, B)` so that both odd border coordinates are `(2k)`-th
roots of unity. -/
theorem exists_scale_borderOdd_of_roots {k ℓ : ℕ} [NeZero ℓ] (hk : 0 < k) (hodd : Odd k)
    {A B : ZMod ℓ → ℂ} (hα : seqSum A ^ (2 * k) = 1) (hβ : seqSum B ^ (2 * k) = 1) :
    ∃ u v : ℂ, u ^ k = 1 ∧ v ^ k = 1 ∧
      borderOddZ (seqSum (fun j => u * A j)) (seqSum (fun j => v * B j)) ^ (2 * k) = 1 ∧
      borderOddW (primRoot (2 * k))
        (seqSum (fun j => u * A j)) (seqSum (fun j => v * B j)) ^ (2 * k) = 1 := by
  rcases exists_scale_to_pm_one_of_pow_two_mul hk hodd hα with ⟨u, hu, huα⟩
  rcases exists_scale_to_pm_one_of_pow_two_mul hk hodd hβ with ⟨v, hv, hvβ⟩
  refine ⟨u, v, hu, hv, ?_, ?_⟩
  · rw [seqSum_scale, seqSum_scale]
    have hstarα : star (u * seqSum A) = u * seqSum A := by
      rcases huα with h | h <;> simp [h]
    have hstarβ : star (v * seqSum B) = v * seqSum B := by
      rcases hvβ with h | h <;> simp [h]
    have hval : borderOddZ (u * seqSum A) (v * seqSum B) = -(v * seqSum B) := by
      unfold borderOddZ
      rw [hstarα, hstarβ]
      ring
    rw [hval]
    rcases hvβ with h | h
    · rw [h]
      exact (even_two_mul k).neg_one_pow
    · rw [h, neg_neg, one_pow]
  · rw [seqSum_scale, seqSum_scale]
    have hstarα : star (u * seqSum A) = u * seqSum A := by
      rcases huα with h | h <;> simp [h]
    have hstarβ : star (v * seqSum B) = v * seqSum B := by
      rcases hvβ with h | h <;> simp [h]
    have hval :
        borderOddW (primRoot (2 * k)) (u * seqSum A) (v * seqSum B) =
          -(star (primRoot (2 * k)) * (u * seqSum A)) := by
      unfold borderOddW
      rw [hstarα, hstarβ]
      ring
    have h2kPos : 0 < 2 * k := by omega
    have hζstar : star (primRoot (2 * k)) ^ (2 * k) = 1 :=
      star_pow_eq_one (primRoot_pow h2kPos.ne')
    have hαpow : (u * seqSum A) ^ (2 * k) = 1 := by
      rcases huα with h | h
      · rw [h, one_pow]
      · rw [h]
        exact (even_two_mul k).neg_one_pow
    rw [hval, neg_pow_eq_one_of_even (even_two_mul k) (by rw [mul_pow, hζstar, hαpow, one_mul])]

/-- For even `k > 0`, whenever `seqSum A` and `seqSum B` are `k`-th roots of unity, there exist
`k`-th roots of unity `u, v` scaling `(A, B)` so that both even border coordinates are `k`-th roots
of unity. -/
theorem exists_scale_borderEven_of_roots {k ℓ : ℕ} [NeZero ℓ] (hk : 0 < k) (heven : Even k)
    {A B : ZMod ℓ → ℂ} (hα : seqSum A ^ k = 1) (hβ : seqSum B ^ k = 1) :
    ∃ u v : ℂ, u ^ k = 1 ∧ v ^ k = 1 ∧
      borderEvenX (seqSum (fun j => u * A j)) (seqSum (fun j => v * B j)) ^ k = 1 ∧
      borderEvenY (seqSum (fun j => u * A j)) (seqSum (fun j => v * B j)) ^ k = 1 := by
  refine ⟨star (seqSum A), star (seqSum B), star_pow_eq_one hα, star_pow_eq_one hβ, ?_, ?_⟩
  · rw [seqSum_scale, seqSum_scale, star_mul_eq_one_of_pow_eq_one hk hα,
      star_mul_eq_one_of_pow_eq_one hk hβ]
    have hval : borderEvenX 1 1 = -1 := by
      unfold borderEvenX
      simp
      ring
    rw [hval]
    exact heven.neg_one_pow
  · rw [seqSum_scale, seqSum_scale, star_mul_eq_one_of_pow_eq_one hk hα,
      star_mul_eq_one_of_pow_eq_one hk hβ]
    have hval : borderEvenY 1 1 = -1 := by
      unfold borderEvenY
      simp
      ring
    rw [hval]
    exact heven.neg_one_pow

private lemma pow_eq_one_of_pow_four_eq_one {k : ℕ} (h4 : 4 ∣ k) {c : ℂ} (hc : c ^ 4 = 1) :
    c ^ k = 1 := by
  rcases h4 with ⟨m, rfl⟩
  rw [pow_mul, hc, one_pow]

private lemma borderOddZ_zero_left (β : ℂ) : borderOddZ 0 β = -(β.re : ℂ) := by
  unfold borderOddZ
  apply Complex.ext
  · simp
    ring
  · simp

private lemma borderEvenX_zero_left (β : ℂ) : borderEvenX 0 β = -(β.re : ℂ) :=
  borderOddZ_zero_left β

private lemma borderEvenY_zero_left (β : ℂ) : borderEvenY 0 β = Complex.I * (β.im : ℂ) := by
  unfold borderEvenY
  apply Complex.ext <;> simp

private lemma borderOddW_mul_zero_left (ζ β : ℂ) (hζ : star ζ * ζ = 1) :
    borderOddW ζ 0 β * ζ = Complex.I * (β.im : ℂ) := by
  unfold borderOddW
  calc
    star ζ * (β - 0 - star 0 - star β) / 2 * ζ
        = (star ζ * ζ) * ((β - star β) / 2) := by simp; ring
    _ = (β - star β) / 2 := by rw [hζ, one_mul]
    _ = Complex.I * (β.im : ℂ) := by apply Complex.ext <;> simp

/-- When `4 ∣ k`, `seqSum A = 0`, and `seqSum B = (1 + I) * w` with `w ^ k = 1`, scaling `B` by
`star w` makes both even border coordinates `k`-th roots of unity. -/
theorem exists_scale_borderEven_of_zero_one_add_I {k ℓ : ℕ} [NeZero ℓ] (hk : 0 < k) (h4 : 4 ∣ k)
    {A B : ZMod ℓ → ℂ} (hα : seqSum A = 0) {w : ℂ} (hw : w ^ k = 1)
    (hβ : seqSum B = (1 + Complex.I) * w) :
    ∃ u v : ℂ, u ^ k = 1 ∧ v ^ k = 1 ∧
      borderEvenX (seqSum (fun j => u * A j)) (seqSum (fun j => v * B j)) ^ k = 1 ∧
      borderEvenY (seqSum (fun j => u * A j)) (seqSum (fun j => v * B j)) ^ k = 1 := by
  have hscaled : star w * seqSum B = 1 + Complex.I := by
    rw [hβ]
    calc
      star w * ((1 + Complex.I) * w) = (1 + Complex.I) * (star w * w) := by ring
      _ = 1 + Complex.I := by rw [star_mul_eq_one_of_pow_eq_one hk hw, mul_one]
  refine ⟨1, star w, one_pow k, star_pow_eq_one hw, ?_, ?_⟩
  · rw [seqSum_scale, seqSum_scale, hα, mul_zero, hscaled, borderEvenX_zero_left]
    simp only [Complex.add_re, Complex.one_re, Complex.I_re, add_zero, Complex.ofReal_one]
    exact pow_eq_one_of_pow_four_eq_one h4 (by norm_num)
  · rw [seqSum_scale, seqSum_scale, hα, mul_zero, hscaled, borderEvenY_zero_left]
    simp only [Complex.add_im, Complex.one_im, Complex.I_im, zero_add, Complex.ofReal_one, mul_one]
    exact pow_eq_one_of_pow_four_eq_one h4 (by simp [pow_succ])

/-- For odd `k > 0`, when `α = 0` and `|β|² = 2`, the odd border coordinates of Theorem 5 (I) can
never both be `(2k)`-th roots of unity. -/
theorem not_borderOdd_of_zero_left {k : ℕ} (hk : 0 < k) (hodd : Odd k) (β : ℂ)
    (hβ : β * star β = 2) :
    ¬ (borderOddZ 0 β ^ (2 * k) = 1 ∧ borderOddW (primRoot (2 * k)) 0 β ^ (2 * k) = 1) := by
  have _ := hβ
  rintro ⟨_, hw⟩
  have h2kPos : 0 < 2 * k := by omega
  have hζpow : primRoot (2 * k) ^ (2 * k) = 1 := primRoot_pow h2kPos.ne'
  have hζ : star (primRoot (2 * k)) * primRoot (2 * k) = 1 :=
    star_mul_eq_one_of_pow_eq_one h2kPos hζpow
  have hprodPow : (Complex.I * (β.im : ℂ)) ^ (2 * k) = 1 := by
    rw [← borderOddW_mul_zero_left (primRoot (2 * k)) β hζ, mul_pow, hw, hζpow, one_mul]
  have habs : |β.im| = 1 := by
    have hn := norm_eq_one_of_pow_eq_one h2kPos hprodPow
    simpa [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs] using hn
  have himSq : (β.im : ℂ) ^ 2 = 1 := by
    rcases abs_eq zero_le_one |>.mp habs with h | h <;> simp [h]
  have hsq : (Complex.I * (β.im : ℂ)) ^ 2 = -1 := by
    rw [mul_pow, Complex.I_sq, himSq, mul_one]
  have hnegOne : (-1 : ℂ) = 1 := by
    calc
      (-1 : ℂ) = (-1 : ℂ) ^ k := hodd.neg_one_pow.symm
      _ = ((Complex.I * (β.im : ℂ)) ^ 2) ^ k := by rw [hsq]
      _ = (Complex.I * (β.im : ℂ)) ^ (2 * k) := by rw [← pow_mul]
      _ = 1 := hprodPow
  norm_num at hnegOne

private lemma dvd_four_of_pm_I_pow_eq_one {k : ℕ} {c : ℂ}
    (hc : c = Complex.I ∨ c = -Complex.I) (hck : c ^ k = 1) : 4 ∣ k := by
  have hcFourth : c ^ 4 = 1 := by
    rcases hc with rfl | rfl <;> simp [pow_succ]
  have hmod : c ^ (k % 4) = 1 := by
    have hdiv : 4 * (k / 4) + k % 4 = k := Nat.div_add_mod k 4
    calc
      c ^ (k % 4) = (c ^ 4) ^ (k / 4) * c ^ (k % 4) := by rw [hcFourth, one_pow, one_mul]
      _ = c ^ (4 * (k / 4) + k % 4) := by rw [← pow_mul, ← pow_add]
      _ = c ^ k := by rw [hdiv]
      _ = 1 := hck
  have hlt : k % 4 < 4 := Nat.mod_lt k (by norm_num)
  have hcases : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hcases with hremZero | hremOne | hremTwo | hremThree
  · exact Nat.dvd_of_mod_eq_zero hremZero
  · rw [hremOne, pow_one] at hmod
    have him := congrArg Complex.im hmod
    rcases hc with rfl | rfl <;> norm_num at him
  · rw [hremTwo] at hmod
    rcases hc with rfl | rfl
    · simp [Complex.I_sq] at hmod
      norm_num at hmod
    · simp [sq, Complex.I_mul_I] at hmod
      norm_num at hmod
  · rw [hremThree] at hmod
    have him := congrArg Complex.im hmod
    rcases hc with rfl | rfl <;> simp [pow_succ] at him

/-- When `4 ∤ k`, `α = 0`, and `|β|² = 2`, the even border coordinates of Theorem 5 (II) can never
both be `k`-th roots of unity. -/
theorem not_borderEven_of_zero_left_of_not_dvd_four {k : ℕ} (hk : 0 < k) (h4 : ¬ 4 ∣ k) (β : ℂ)
    (hβ : β * star β = 2) :
    ¬ (borderEvenX 0 β ^ k = 1 ∧ borderEvenY 0 β ^ k = 1) := by
  have _ := hβ
  rintro ⟨_, hy⟩
  rw [borderEvenY_zero_left] at hy
  have habs : |β.im| = 1 := by
    have hn := norm_eq_one_of_pow_eq_one hk hy
    simpa [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs] using hn
  have hpm : Complex.I * (β.im : ℂ) = Complex.I ∨ Complex.I * (β.im : ℂ) = -Complex.I := by
    rcases (abs_eq zero_le_one).mp habs with h | h
    · left; simp [h]
    · right; simp [h]
  exact h4 (dvd_four_of_pm_I_pow_eq_one hpm hy)

/-- Exact characterization of the `α = 0` case when `4 ∣ k`: there exists a `k`-th root of unity
`v` making both even border coordinates of `(0, v * β)` into `k`-th roots of unity if and only if
`β = (1 + I) * w` for some `k`-th root of unity `w`. -/
theorem borderEven_of_zero_left_iff {k : ℕ} (hk : 0 < k) (h4 : 4 ∣ k) (β : ℂ)
    (hβ : β * star β = 2) :
    (∃ v : ℂ, v ^ k = 1 ∧ borderEvenX 0 (v * β) ^ k = 1 ∧ borderEvenY 0 (v * β) ^ k = 1) ↔
      ∃ w : ℂ, w ^ k = 1 ∧ β = (1 + Complex.I) * w := by
  have _ := hβ
  constructor
  · rintro ⟨v, hv, hx, hy⟩
    rw [borderEvenX_zero_left] at hx
    rw [borderEvenY_zero_left] at hy
    have hreAbs : |(v * β).re| = 1 := by
      have hn := norm_eq_one_of_pow_eq_one hk hx
      simpa only [norm_neg, Complex.norm_real, Real.norm_eq_abs] using hn
    have himAbs : |(v * β).im| = 1 := by
      have hn := norm_eq_one_of_pow_eq_one hk hy
      simpa only [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_mul] using hn
    have hdecomp : ∃ c : ℂ, c ^ 4 = 1 ∧ v * β = (1 + Complex.I) * c := by
      have hre : (v * β).re = 1 ∨ (v * β).re = -1 := (abs_eq zero_le_one).mp hreAbs
      have him : (v * β).im = 1 ∨ (v * β).im = -1 := (abs_eq zero_le_one).mp himAbs
      rcases hre with hre | hre <;> rcases him with him | him
      · refine ⟨1, one_pow 4, ?_⟩
        apply Complex.ext <;> simp [hre, him]
      · refine ⟨-Complex.I, by simp [pow_succ], ?_⟩
        apply Complex.ext <;> simp [hre, him]
      · refine ⟨Complex.I, by simp [pow_succ], ?_⟩
        apply Complex.ext <;> simp [hre, him]
      · refine ⟨-1, by norm_num, ?_⟩
        apply Complex.ext <;> simp [hre, him]
    rcases hdecomp with ⟨c, hc4, hvc⟩
    refine ⟨star v * c, ?_, ?_⟩
    · rw [mul_pow, star_pow_eq_one hv, pow_eq_one_of_pow_four_eq_one h4 hc4, one_mul]
    · calc
        β = (star v * v) * β := by rw [star_mul_eq_one_of_pow_eq_one hk hv, one_mul]
        _ = star v * (v * β) := by ring
        _ = star v * ((1 + Complex.I) * c) := by rw [hvc]
        _ = (1 + Complex.I) * (star v * c) := by ring
  · rintro ⟨w, hw, rfl⟩
    have hscaled : star w * ((1 + Complex.I) * w) = 1 + Complex.I := by
      calc
        star w * ((1 + Complex.I) * w) = (1 + Complex.I) * (star w * w) := by ring
        _ = 1 + Complex.I := by rw [star_mul_eq_one_of_pow_eq_one hk hw, mul_one]
    refine ⟨star w, star_pow_eq_one hw, ?_, ?_⟩
    · rw [hscaled, borderEvenX_zero_left]
      simp only [Complex.add_re, Complex.one_re, Complex.I_re, add_zero, Complex.ofReal_one]
      exact pow_eq_one_of_pow_four_eq_one h4 (by norm_num)
    · rw [hscaled, borderEvenY_zero_left]
      simp only [Complex.add_im, Complex.one_im, Complex.I_im, zero_add, Complex.ofReal_one, mul_one]
      exact pow_eq_one_of_pow_four_eq_one h4 (by simp [pow_succ])

end TruthMines.KaryLegendrePairs
