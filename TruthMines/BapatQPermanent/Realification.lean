import TruthMines.BapatQPermanent.Inflation

/-!
# Two conjugate copies

Keep only the two pure alphabets in the signed polynomial. The cross-Gram
identity proves the projection bound without expanding its monomials.
-/

noncomputable section

namespace TruthMines.BapatQPermanent

open TruthMines.CholletBipartiteCorrelations
open Matrix

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {n : ℕ}

def paired (v : Fin n → κ → ℂ) (i : Fin n) : κ ⊕ κ → ℂ :=
  Sum.elim (v i) (fun k => star (v i k))

def realGram (v : Fin n → κ → ℂ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => 2 * (gram (v i) (v j)).re

omit [DecidableEq κ] in
theorem paired_gram (v : Fin n → κ → ℂ) (i j) :
    gram (paired v i) (paired v j) = (realGram v i j : ℂ) := by
  have he : gram (paired v i) (paired v j) = gram (v i) (v j) + star (gram (v i) (v j)) := by
    simp [gram, Fintype.sum_sum_type, paired, star_sum, mul_comm]
  rw [he]
  simp [realGram, Complex.add_conj]

omit [DecidableEq κ] in
theorem realGram_posDef (v : Fin n → κ → ℂ) : (realGram v + 1).PosDef := by
  let a := Matrix.of fun k i => (v i k).re
  let b := Matrix.of fun k i => (v i k).im
  have h := (posSemidef_conjTranspose_mul_self a).add (posSemidef_conjTranspose_mul_self b)
  apply PosDef.posSemidef_add _ PosDef.one
  convert h.add h using 1
  ext i j
  simp [realGram, gram, Complex.mul_re, two_mul, Matrix.mul_apply, a, b,
    Finset.sum_add_distrib]

private theorem conj_mass (v : Fin n → κ → ℂ) :
    fischerNormSq (signedForm (fun i k => star (v i k))) = fischerNormSq (signedForm v) := by
  apply Complex.ofReal_injective
  conv_rhs => rw [← Complex.conj_ofReal]
  rw [signed_inner, signed_inner]
  simp [gram, mul_comm, map_ofNat]

/-- The signed mass on the two pure alphabets is twice the original one. -/
theorem pure_bound (hn : 0 < n) (v : Fin n → κ → ℂ) :
    2 * fischerNormSq (signedForm v) ≤ fischerNormSq (signedForm (paired v)) := by
  let left := fun i => Sum.elim (v i) (fun _ : κ => (0 : ℂ))
  let right := fun i => Sum.elim (fun _ : κ => (0 : ℂ)) (fun k => star (v i k))
  have e₁ : fischerInner (signedForm left) (signedForm left) = fischerNormSq (signedForm v) := by
    simp [signed_inner_cross, signed_inner, gram, Fintype.sum_sum_type, left]
  have e₂ : fischerInner (signedForm right) (signedForm right) = fischerNormSq (signedForm v) := by
    rw [← conj_mass]
    simp [signed_inner_cross, signed_inner, gram, Fintype.sum_sum_type, right]
  have x : fischerInner (signedForm left) (signedForm right) = 0 := by
    simp [signed_inner_cross, gram, Fintype.sum_sum_type, left, right, zero_pow hn.ne']
  have y : fischerInner (signedForm right) (signedForm left) = 0 := by
    simp [signed_inner_cross, gram, Fintype.sum_sum_type, left, right, zero_pow hn.ne']
  have h : fischerInner (signedForm left + signedForm right) (signedForm (paired v)) =
      fischerInner (signedForm left + signedForm right) (signedForm left + signedForm right) := by
    rw [fischerInner_add_left, fischerInner_add_left, fischerInner_add_right,
      fischerInner_add_right, x, y, add_zero, zero_add]
    simp [signed_inner_cross, gram, Fintype.sum_sum_type, left, right, paired]
  refine le_trans (le_of_eq ?_) (norm_projection h)
  apply Complex.ofReal_injective
  rw [← fischerInner_self, fischerInner_add_left, fischerInner_add_right,
    fischerInner_add_right, e₁, e₂, x, y]
  push_cast
  ring

end TruthMines.BapatQPermanent
