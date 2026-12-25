module

public import TruthMines.Results.HadamardMaximalDeterminant.TypeIObstruction

/-!
# Exact criterion for rational realizability of the Type I Gram matrix

An explicit rational factorization proves the converse of the obstruction.
Start with t orthogonal four-square blocks of squared row length 4t, then
adjoin two columns of signs realizing the rank-two term in the core Gram
matrix. The two remaining rows use a representation t = a² + b².

The resulting equivalence concerns rational matrices. Sufficiency for
matrices with entries ±1 remains a separate question.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.HadamardMaximalDeterminant.TypeI

open Matrix RationalFrame

variable {t : ℕ}

private def extra (t : ℕ) (x y : ℚ) : Columns t → ℚ
  | .inl true => x
  | .inl false => y
  | .inr _ => 0

private theorem extra_dot (x y : ℚ) (v : Columns t → ℚ) :
    extra t x y ⬝ᵥ v = x * v (.inl true) + y * v (.inl false) := by
  simp [dotProduct, Fintype.sum_sum_type, extra]

private def first : Fin 4 → ℚ := ![1, -1, 1, -1]
private def second : Fin 4 → ℚ := ![1, -1, -1, 1]

private theorem extra_pattern (i j : Fin 4) :
    first i * first j + second i * second j = pattern i j := by
  fin_cases i <;> fin_cases j <;> norm_num [first, second, pattern]

private def rows (t : ℕ) (Q : Matrix (Fin 4) (Fin 4) ℚ)
    (p : Fin 4 × Fin t) : Columns t → ℚ :=
  copies Q p + extra t (first p.1) (second p.1)

private def extendRow (t : ℕ) (Q : Matrix (Fin 4) (Fin 4) ℚ)
    (x y : ℚ) (f : Fin 4 → ℚ) : Columns t → ℚ :=
  extra t x y + (4 * (t : ℚ))⁻¹ • ∑ i, f i • ∑ k : Fin t, copies Q (i,k)

section

variable {Q : Matrix (Fin 4) (Fin 4) ℚ}
  (ht : (t : ℚ) ≠ 0) (hq : ∀ i j, Q i ⬝ᵥ Q j = if i = j then 4 * (t : ℚ) else 0)

include hq in
private theorem copies_pair (i j : Fin 4) (k l : Fin t) :
    copies Q (i,k) ⬝ᵥ copies Q (j,l) =
      if i = j then (if k = l then 4 * (t : ℚ) else 0) else 0 := by
  rw [copies_dot]
  by_cases h : k = l
  · subst l
    simpa [copies] using hq i j
  · simp [copies, h, Ne.symm h, dotProduct]

include hq in
private theorem rows_gram : CoreGram (rows t Q) := by
  intro i j k l
  unfold rows
  rw [add_dotProduct, dotProduct_add, dotProduct_add, copies_pair hq,
    dotProduct_comm (copies Q (i,k))]
  simp only [extra_dot, copies, extra, mul_zero, add_zero, zero_add, extra_pattern]

private theorem extend_extra (x y u v : ℚ) (f : Fin 4 → ℚ) :
    extendRow t Q x y f ⬝ᵥ extra t u v = x * u + y * v := by
  rw [dotProduct_comm, extra_dot]
  simp [extendRow, extra, Finset.sum_apply, copies]
  ring

include ht hq

private theorem extend_copy (x y : ℚ) (f : Fin 4 → ℚ) (j : Fin 4) (l : Fin t) :
    extendRow t Q x y f ⬝ᵥ copies Q (j,l) = f j := by
  simp only [extendRow, add_dotProduct, extra_dot, smul_dotProduct, sum_dotProduct,
    smul_eq_mul, copies_pair hq]
  simp [copies, mul_ite]
  field_simp

private theorem extend_pair (x y u v : ℚ) (f g : Fin 4 → ℚ) :
    extendRow t Q x y f ⬝ᵥ extendRow t Q u v g =
      x * u + y * v + (∑ i, g i * f i) / 4 := by
  conv_lhs => rhs; unfold extendRow
  simp only [dotProduct_add, extend_extra, dotProduct_smul, smul_eq_mul, dotProduct_sum,
    extend_copy ht hq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp_rw [mul_left_comm (g _) (t : ℚ)]
  rw [← Finset.mul_sum]
  field_simp

private theorem extend_rows (x y : ℚ) (f : Fin 4 → ℚ) (i : Fin 4) (k : Fin t) :
    extendRow t Q x y f ⬝ᵥ rows t Q (i,k) = f i + (x * first i + y * second i) := by
  rw [rows, dotProduct_add, extend_copy ht hq, extend_extra]

end

/-- Rational factorizations of the full Gram matrix, with normalized borders. -/
def RationalGram (t : ℕ) : Prop :=
  ∃ (X : Fin 4 × Fin t → Columns t → ℚ) (z w : Columns t → ℚ), HasGram X z w

theorem rationalGram_of_sum_two_squares (ht : 0 < t) (a b : ℚ)
    (hab : a ^ 2 + b ^ 2 = t) : RationalGram t := by
  have ht' : (t : ℚ) ≠ 0 := by exact_mod_cast ht.ne'
  let Q := fourSquare (2*a) (2*b) 0 0
  have hq (i j : Fin 4) : Q i ⬝ᵥ Q j = if i = j then 4 * (t : ℚ) else 0 := by
    unfold Q
    rw [fourSquare_dot]
    split <;> linarith
  let f : Fin 4 → ℚ := ![2 - 2*a, 2 + 2*a, -2*b, 2*b]
  let g : Fin 4 → ℚ := ![2*b, -2*b, 2 - 2*a, 2 + 2*a]
  refine ⟨rows t Q, extendRow t Q (a+b) (a-b) f, extendRow t Q (a-b) (-a-b) g,
    rows_gram hq, ?_, ?_, ?_, ?_, ?_⟩
  · rw [extend_pair ht' hq]
    norm_num [Fin.sum_univ_four, f]
    linarith
  · rw [extend_pair ht' hq]
    norm_num [Fin.sum_univ_four, g]
    linarith
  · rw [extend_pair ht' hq]
    norm_num [Fin.sum_univ_four, f, g]
    ring
  · intro i k
    rw [extend_rows ht' hq]
    fin_cases i <;> norm_num [first, second, f] <;> ring
  · intro i k
    rw [extend_rows ht' hq]
    fin_cases i <;> norm_num [first, second, g] <;> ring

theorem rationalGram_iff (ht : 0 < t) :
    RationalGram t ↔ ∃ a b : ℕ, t = a ^ 2 + b ^ 2 := by
  constructor
  · rintro ⟨X,z,w,h⟩
    exact TypeI.sum_two_squares ht h.partial
  · rintro ⟨a,b,h⟩
    exact rationalGram_of_sum_two_squares ht a b (by exact_mod_cast h.symm)

end TruthMines.Results.HadamardMaximalDeterminant.TypeI
