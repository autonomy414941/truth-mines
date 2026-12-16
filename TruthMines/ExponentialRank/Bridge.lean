import TruthMines.ExponentialRank.Blocks
import TruthMines.ExponentialRank.SmallRules
import TruthMines.ExponentialRank.Transfer

/-! Comparing analytic ranks across a tower of finite fields. -/

namespace TruthMines.ExponentialRank
open AlgebraicIndependent Set
noncomputable section

variable {F K S O : Type} [Field F] [Field K] [Algebra F K]
  [Fintype S] [DecidableEq S] {I : S → Type} [∀ i, Fintype (I i)]
  {T : O → (∀ i, I i) → F} {r : ℕ}

theorem GeomAtLeast.baseChange (K : Type) [Field K] [Algebra F K] (h : GeomAtLeast T r) :
    GeomAtLeast (extend K T) r := by
  intro E _ _ x hx
  let : Algebra F E := Algebra.compHom E (algebraMap F K)
  let : IsScalarTower F K E := IsScalarTower.of_algebraMap_eq' rfl
  have hh : (matroid F E).eRk (range x) + r ≤ (↑(Fintype.card (Σ i, I i)) : ℕ∞) :=
    h E x hx
  obtain ⟨B,hB⟩ := (matroid K E).exists_isBasis (range x) (by simp)
  have hi : (matroid F E).Indep B :=
    matroid_indep_iff.mpr (AlgebraicIndependent.restrictScalars
      (algebraMap F K).injective (matroid_indep_iff.mp hB.indep))
  rw [hB.eRk_eq_encard, ← hi.eRk_eq_encard]
  exact (add_le_add_left ((matroid F E).eRk_mono hB.subset) _).trans hh

variable [Fintype F] [Fintype K] [Nonempty S]

theorem ar_nonneg (T : O → (∀ i, I i) → F) : 0 ≤ analyticRank T := by
  have hq : (1 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card
  exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos (bias_pos T).le (bias_le_one T)))
    (Real.log_pos hq).le

theorem ar_transfer {n : ℕ} (h : bias T ^ n ≤ bias (extend K T)) :
    analyticRank (extend K T) ≤ n * analyticRank T := by
  have hq : (1 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card
  have he : (Fintype.card F : ℝ) ≤ Fintype.card K :=
    by exact_mod_cast Fintype.card_le_of_injective _ (algebraMap F K).injective
  have hl := Real.log_le_log (pow_pos (bias_pos T) n) h
  rw [Real.log_pow] at hl
  have hb := Real.log_nonpos (bias_pos (extend K T)).le (bias_le_one _)
  rw [analyticRank, analyticRank, ← mul_div_assoc]
  refine le_trans (div_le_div_of_nonneg_left (neg_nonneg.mpr hb) (Real.log_pos hq)
    (Real.log_le_log (by linarith) he)) ?_
  exact div_le_div_of_nonneg_right (by linarith) (Real.log_pos hq).le

theorem ar_blocks {W : Type} [Fintype W] {m : ℕ} (hm : 0 < m)
    (h : ProductRule F K W m) {a : ℝ} (ha : 1 ≤ a)
    (hc : (Fintype.card W : ℝ) ≤ a ^ m) (T : O → (∀ i, I i) → F) :
    analyticRank (extend K T) ≤ ((Fintype.card W : ℝ) * a^Fintype.card S) * analyticRank T := by
  let s := Fintype.card S
  have h₁ : s ≤ (s/m+1)*m := by
    rw [Nat.add_mul, one_mul, Nat.mul_comm (s/m)]
    have := Nat.mod_lt s hm
    have := Nat.div_add_mod s m
    omega
  refine le_trans (ar_transfer (block_bias h h₁ T))
    (mul_le_mul_of_nonneg_right ?_ (ar_nonneg T))
  rw [Nat.cast_pow, pow_succ']
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h₂ : m * (s / m) ≤ s := Nat.mul_div_le s m
  exact (pow_le_pow_left₀ (by positivity) hc _).trans (by
    rw [← pow_mul]; exact pow_le_pow_right₀ ha h₂)

theorem ar_large [Fintype O] (h : GeomAtLeast T r)
    (hq : (3 * Fintype.card S)^2 ≤ Fintype.card F) :
    (r : ℝ) ≤ 2 * analyticRank T := by
  have he : extend F T = T := by funext o j; simp [extend]
  have hh := bias_extension F h hq
  rw [he] at hh
  have hq' : (1 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card
  have hb := bias_pos T
  have hl := Real.log_nonpos (by positivity) hh
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hl
  rw [analyticRank, ← mul_div_assoc, le_div_iff₀ (Real.log_pos hq')]
  push_cast at hl
  linarith

end
end TruthMines.ExponentialRank
