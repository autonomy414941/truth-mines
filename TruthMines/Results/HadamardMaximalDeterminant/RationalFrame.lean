module

public import TruthMines.Results.HadamardMaximalDeterminant.Statement
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.NumberTheory.SumFourSquares
public import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-!
# Cancelling a rational orthogonal frame in codimension two

If 4t + 1 mutually orthogonal vectors in ℚ^(4t+2) have the same positive
integer squared length, that length is a sum of two squares. Align 4t of the
vectors with copies of a four-square matrix by rational reflections. The
last vector then has only two coordinates left. Clearing denominators and
applying the sum-of-two-squares criterion gives an integral representation.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.HadamardMaximalDeterminant.RationalFrame

open Matrix

/-- Matching Gram matrices allow simultaneous alignment by reflections. -/
theorem align {ι β : Type} [Fintype β] (A B : ι → β → ℚ)
    (h : ∀ i j, A i ⬝ᵥ A j = B i ⬝ᵥ B j) (s : Finset ι) :
    ∃ T : (β → ℚ) → (β → ℚ), (∀ x y, T x ⬝ᵥ T y = x ⬝ᵥ y) ∧
      ∀ i ∈ s, T (A i) = B i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨id, fun _ _ => rfl, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨T, ht, hs⟩ := ih
    simp only [Finset.forall_mem_insert]
    by_cases he : T (A i) = B i
    · exact ⟨T, ht, ⟨he, hs⟩⟩
    let d := T (A i) - B i
    have hd : d ⬝ᵥ d ≠ 0 := mt dotProduct_self_eq_zero.mp (sub_ne_zero.mpr he)
    let R := fun x : β → ℚ => x - (2 * (x ⬝ᵥ d) / (d ⬝ᵥ d)) • d
    refine ⟨R ∘ T, fun x y => ?_, ⟨?_, ?_⟩⟩
    · simp only [Function.comp_apply, R, sub_dotProduct, dotProduct_sub, smul_dotProduct,
        dotProduct_smul, smul_eq_mul, dotProduct_comm d (T y), ht]
      field_simp
      ring
    · have hlen : 2 * (T (A i) ⬝ᵥ d) = d ⬝ᵥ d := by
        unfold d
        rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm (B i) (T (A i)),
          ht, h]
        ring
      simp only [Function.comp_apply, R, hlen, div_self hd, one_smul]
      exact sub_sub_cancel _ _
    · intro j hj
      have hz : T (A j) ⬝ᵥ d = 0 := by
        unfold d
        rw [dotProduct_sub, ht, h, hs j hj, sub_self]
      simp only [Function.comp_apply, R, hz, mul_zero, zero_div, zero_smul, sub_zero]
      exact hs j hj

/-- Integrality of the norm suffices even if the two coordinates are rational. -/
theorem integral_norm {n : ℕ} (x y : ℚ) (h : (n : ℚ) = x ^ 2 + y ^ 2) :
    ∃ a b : ℕ, n = a ^ 2 + b ^ 2 := by
  let d := x.den * y.den
  let u := x.num * (y.den : ℤ)
  let v := y.num * (x.den : ℤ)
  have hd : d ≠ 0 := Nat.mul_ne_zero x.den_ne_zero y.den_ne_zero
  have he : n * d ^ 2 = u.natAbs ^ 2 + v.natAbs ^ 2 := by
    apply Nat.cast_injective (R := ℤ)
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow,
      Int.natAbs_sq, Int.natAbs_sq]
    apply Int.cast_injective (α := ℚ)
    simp only [d, u, v, Int.cast_mul, Int.cast_pow, Int.cast_add, Int.cast_natCast, Nat.cast_mul]
    rw [← Rat.num_div_den x, ← Rat.num_div_den y] at h
    have hx : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
    have hy : (y.den : ℚ) ≠ 0 := by exact_mod_cast y.den_ne_zero
    rw [h]
    field_simp
  apply Nat.eq_sq_add_sq_iff.mpr
  intro q hq hmod
  obtain ⟨hp, hdiv, hn⟩ := Nat.mem_primeFactors.mp hq
  let : Fact q.Prime := ⟨hp⟩
  have hmem : q ∈ (n * d ^ 2).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, dvd_mul_of_dvd_left hdiv _, mul_ne_zero hn (pow_ne_zero _ hd)⟩
  have hval := Nat.eq_sq_add_sq_iff.mp ⟨_, _, he⟩ q hmem hmod
  rw [padicValNat.mul hn (pow_ne_zero _ hd), padicValNat.pow] at hval
  rw [Nat.even_iff] at hval ⊢
  omega

/-- Four orthogonal rows of a common squared length. -/
def fourSquare (a b c d : ℚ) : Matrix (Fin 4) (Fin 4) ℚ :=
  !![a, b, c, d; -b, a, -d, c; -c, d, a, -b; -d, -c, b, a]

theorem fourSquare_dot (a b c d : ℚ) (i j : Fin 4) :
    fourSquare a b c d i ⬝ᵥ fourSquare a b c d j =
      if i = j then a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 else 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [dotProduct, Fin.sum_univ_four, fourSquare] <;> ring

variable {t : ℕ}

def copies (Q : Matrix (Fin 4) (Fin 4) ℚ) (i : Fin 4 × Fin t) : Columns t → ℚ
  | .inl _ => 0
  | .inr (j, k) => if i.2 = k then Q i.1 j else 0

theorem copies_dot (Q : Matrix (Fin 4) (Fin 4) ℚ) (i : Fin 4) (k : Fin t)
    (x : Columns t → ℚ) :
    copies Q (i, k) ⬝ᵥ x = Q i ⬝ᵥ (fun j => x (.inr (j, k))) := by
  simp [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, copies, ite_mul]

/-- A rational frame occupying all but one dimension in dimension 4t + 2. -/
theorem sum_two_squares {n : ℕ} (hn : 0 < n) (A : Fin 4 × Fin t → Columns t → ℚ)
    (z : Columns t → ℚ) (ha : ∀ i j, A i ⬝ᵥ A j = if i = j then (n : ℚ) else 0)
    (hz : z ⬝ᵥ z = n) (ho : ∀ i, A i ⬝ᵥ z = 0) :
    ∃ a b : ℕ, n = a ^ 2 + b ^ 2 := by
  obtain ⟨a, b, c, d, habcd⟩ := Nat.sum_four_squares n
  let Q := fourSquare a b c d
  have hq (i j : Fin 4) : Q i ⬝ᵥ Q j = if i = j then (n : ℚ) else 0 := by
    have hh : (a : ℚ)^2 + (b : ℚ)^2 + (c : ℚ)^2 + (d : ℚ)^2 = n := by exact_mod_cast habcd
    unfold Q
    rw [fourSquare_dot, hh]
  have hgram (i j : Fin 4 × Fin t) : A i ⬝ᵥ A j = copies Q i ⬝ᵥ copies Q j := by
    rcases i with ⟨i, k⟩
    rcases j with ⟨j, l⟩
    rw [ha, copies_dot]
    by_cases h : l = k
    · subst l
      simpa [copies] using (hq i j).symm
    · simp [copies, h, Ne.symm h, dotProduct]
  obtain ⟨T, ht, he⟩ := align A (copies Q) hgram Finset.univ
  have hzero (k : Fin t) (j : Fin 4) : T z (.inr (j, k)) = 0 := by
    let y : Fin 4 → ℚ := fun j => T z (.inr (j, k))
    have hor (i : Fin 4) : Q i ⬝ᵥ y = 0 := by
      change Q i ⬝ᵥ (fun j => T z (.inr (j, k))) = 0
      rw [← copies_dot, ← he _ (Finset.mem_univ _), ht, ho]
    have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
    have hmul : Q * Qᵀ = (n : ℚ) • (1 : Matrix (Fin 4) (Fin 4) ℚ) := by
      ext i j
      change Q i ⬝ᵥ Q j = _
      rw [hq, Matrix.smul_apply, Matrix.one_apply]
      split <;> simp
    have hi : IsUnit Q.det := by
      apply isUnit_of_mul_isUnit_left (y := Qᵀ.det)
      rw [← det_mul, hmul, det_smul, det_one, mul_one]
      exact (isUnit_iff_ne_zero.mpr hn').pow _
    have hy : Q *ᵥ y = 0 := funext hor
    have : y = 0 := (Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det Q).mpr hi))
      (hy.trans (Matrix.mulVec_zero Q).symm)
    exact congrFun this j
  apply integral_norm (T z (.inl true)) (T z (.inl false))
  rw [← hz, ← ht]
  simp [dotProduct, Fintype.sum_sum_type, hzero, sq]

end TruthMines.Results.HadamardMaximalDeterminant.RationalFrame
