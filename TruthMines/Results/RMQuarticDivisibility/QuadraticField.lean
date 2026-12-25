module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Tactic.Module
public import TruthMines.Results.RMQuarticDivisibility.Basic

/-!
# Real Quadratic Field Arithmetic, Integral Basis `(1, ω)`, and Ramified-Prime Valuation Lemmas

This module establishes the quadratic-field foundations for the all-lattices proof of Saller's
Theorem 5.6 and Conjecture 6.10:

* `qConj` ring-automorphism laws (`qConj_mul_of_embeddings`, `qConj_qConj`), rational
  norm `qNorm x ∈ ℚ` satisfying `algebraMap ℚ F (qNorm x) = x * qConj x` and
  `(qNorm x : ℝ) = σ₁ x * σ₂ x`.
* Existence of a normalized `ℤ`-basis `![1, ω]` of `𝓞_F` (`exists_one_omega_basis`) for every
  quadratic number field `F`.
* Exact discriminant identities `(NumberField.discr F : ℝ) = (σ₁ ω - σ₂ ω) ^ 2`,
  `NumberField.discr F = t ^ 2 - 4 * n`, Stickelberger's congruence `d_F % 4 ∈ {0, 1}`, and
  `5 ≤ NumberField.discr F` for every real quadratic field `F`.
* `ramified_prime_coord_isPIntegral`: at every prime `p ∣ d_F`, if `u ∈ F` has `p`-integral norm
  (`IsPIntegral p (qNorm u)`), then its `(1, ω)`-coordinates are `p`-integral.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Results.RMQuarticDivisibility

open scoped BigOperators Matrix

section QuadraticConjAndNorm

variable {F : Type*} [Field F] [NumberField F]

lemma algebraMap_rat_apply (q : ℚ) : (algebraMap ℚ F q) = (q : F) := rfl

lemma map_algebraMap_rat (σ : F →+* ℝ) (q : ℚ) : σ (algebraMap ℚ F q) = (q : ℝ) := by
  rw [algebraMap_rat_apply, map_ratCast]

lemma trace_ratCast_of_finrank_two (hdeg : Module.finrank ℚ F = 2) (q : ℚ) :
    Algebra.trace ℚ F (algebraMap ℚ F q) = 2 * q := by
  have h := Algebra.trace_algebraMap (R := ℚ) (S := F) q
  rw [hdeg] at h
  simpa [two_smul, two_mul] using h

lemma qConj_ratCast (hdeg : Module.finrank ℚ F = 2) (q : ℚ) :
    qConj (algebraMap ℚ F q) = algebraMap ℚ F q := by
  simp only [qConj, trace_ratCast_of_finrank_two hdeg, map_mul, map_ofNat]
  ring

lemma qConj_zero : qConj (0 : F) = 0 := by
  simp [qConj]

lemma add_qConj (x : F) : x + qConj x = algebraMap ℚ F (Algebra.trace ℚ F x) := by
  simp [qConj]

lemma qConj_qConj (hdeg : Module.finrank ℚ F = 2) (x : F) : qConj (qConj x) = x := by
  dsimp [qConj]
  rw [map_sub, trace_ratCast_of_finrank_two hdeg, map_sub, map_mul, map_ofNat]
  ring

/-- Using the two real embeddings `σ₁` and `σ₂ = σ₁ ∘ qConj`, `qConj` is multiplicative. -/
lemma qConj_mul_of_embeddings (σ₁ σ₂ : F →+* ℝ) (hconj : ∀ x : F, σ₂ x = σ₁ (qConj x))
    (x y : F) : qConj (x * y) = qConj x * qConj y := by
  apply σ₁.injective
  rw [← hconj (x * y), map_mul, map_mul, ← hconj x, ← hconj y]

/-- Rational norm `N_{F/ℚ}(x) = (1/2) Tr_{F/ℚ}(x · qConj x) ∈ ℚ` of `x ∈ F`. -/
def qNorm (x : F) : ℚ :=
  Algebra.trace ℚ F (x * qConj x) / 2

lemma algebraMap_qNorm (hdeg : Module.finrank ℚ F = 2)
    (σ₁ σ₂ : F →+* ℝ) (hconj : ∀ x : F, σ₂ x = σ₁ (qConj x)) (x : F) :
    algebraMap ℚ F (qNorm x) = x * qConj x := by
  have hfix : qConj (x * qConj x) = x * qConj x := by
    rw [qConj_mul_of_embeddings σ₁ σ₂ hconj, qConj_qConj hdeg, mul_comm]
  have htr : algebraMap ℚ F (Algebra.trace ℚ F (x * qConj x)) = 2 * (x * qConj x) := by
    have hsum := add_qConj (x * qConj x)
    rw [hfix] at hsum
    rw [← hsum]
    ring
  dsimp [qNorm]
  rw [map_div₀, htr, map_ofNat]
  ring

lemma qNorm_cast_real (hdeg : Module.finrank ℚ F = 2)
    (σ₁ σ₂ : F →+* ℝ) (hconj : ∀ x : F, σ₂ x = σ₁ (qConj x)) (x : F) :
    (qNorm x : ℝ) = σ₁ x * σ₂ x := by
  have h := congrArg σ₁ (algebraMap_qNorm hdeg σ₁ σ₂ hconj x)
  rw [map_algebraMap_rat, map_mul, ← hconj x] at h
  exact h

lemma qNorm_ratCast (hdeg : Module.finrank ℚ F = 2)
    (σ₁ σ₂ : F →+* ℝ) (hconj : ∀ x : F, σ₂ x = σ₁ (qConj x)) (q : ℚ) :
    qNorm (algebraMap ℚ F q) = q ^ 2 := by
  have hR : ((qNorm (algebraMap ℚ F q) : ℚ) : ℝ) = ((q ^ 2 : ℚ) : ℝ) := by
    rw [qNorm_cast_real hdeg σ₁ σ₂ hconj, map_algebraMap_rat, map_algebraMap_rat]
    push_cast
    ring
  exact_mod_cast hR

lemma trace_cast_real (σ₁ σ₂ : F →+* ℝ) (hconj : ∀ x : F, σ₂ x = σ₁ (qConj x)) (x : F) :
    (Algebra.trace ℚ F x : ℝ) = σ₁ x + σ₂ x := by
  have h := congrArg σ₁ (add_qConj x)
  rw [map_add, map_algebraMap_rat, ← hconj x] at h
  exact h.symm

lemma self_quad_eq (hdeg : Module.finrank ℚ F = 2)
    (σ₁ σ₂ : F →+* ℝ) (hconj : ∀ x : F, σ₂ x = σ₁ (qConj x)) (x : F) :
    x ^ 2 - algebraMap ℚ F (Algebra.trace ℚ F x) * x + algebraMap ℚ F (qNorm x) = 0 := by
  rw [← add_qConj x, algebraMap_qNorm hdeg σ₁ σ₂ hconj x]
  ring

end QuadraticConjAndNorm

section IntegralBasisAndDiscriminant

variable {F : Type*} [Field F] [NumberField F]

omit [NumberField F] in
/-- Any element `x ∈ F` satisfying `x ^ 2 - A * x + B = 0` with `A, B ∈ ℤ` belongs to `𝓞_F`. -/
lemma mem_ringOfIntegers_of_quad_int (x : F) (A B : ℤ)
    (hx : x ^ 2 - (A : F) * x + (B : F) = 0) :
    ∃ z : NumberField.RingOfIntegers F, (z : F) = x := by
  have hint : IsIntegral ℤ x := by
    refine ⟨(Polynomial.X : Polynomial ℤ) ^ 2 +
      (-(A : Polynomial ℤ) * Polynomial.X + (B : Polynomial ℤ)), ?_, ?_⟩
    · apply Polynomial.monic_X_pow_add
      refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
      · rw [← Polynomial.C_eq_intCast, ← Polynomial.C_neg]
        exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_le (-A)) (by decide)
      · rw [← Polynomial.C_eq_intCast]
        exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
    · change Polynomial.aeval x ((Polynomial.X : Polynomial ℤ) ^ 2 +
        (-(A : Polynomial ℤ) * Polynomial.X + (B : Polynomial ℤ))) = 0
      simp only [map_add, map_pow, map_mul, map_neg, map_intCast, Polynomial.aeval_X]
      linear_combination hx
  obtain ⟨y, hy⟩ :=
    (IsIntegralClosure.isIntegral_iff (A := NumberField.RingOfIntegers F) (R := ℤ) (B := F)).mp hint
  exact ⟨y, by simpa [NumberField.RingOfIntegers.coe_eq_algebraMap] using hy⟩

/-- If `(g : ℤ) • z = 1` in `𝓞_F` for `g : ℕ`, then `g = 1`. -/
private lemma nat_eq_one_of_smul_eq_one_in_ringOfIntegers (g : ℕ)
    (z : NumberField.RingOfIntegers F) (hgz : (g : ℤ) • z = 1) : g = 1 := by
  have hnorm : Algebra.norm ℤ ((g : ℤ) • z) = Algebra.norm ℤ (1 : NumberField.RingOfIntegers F) :=
    congrArg (Algebra.norm ℤ) hgz
  rw [map_one] at hnorm
  have hmul : ((g : ℤ) : NumberField.RingOfIntegers F) * z = (g : ℤ) • z := by
    rw [zsmul_eq_mul]
  rw [← hmul, map_mul] at hnorm
  have hgn : Algebra.norm ℤ ((g : ℤ) : NumberField.RingOfIntegers F) =
      (g : ℤ) ^ Module.finrank ℤ (NumberField.RingOfIntegers F) := by
    simpa using Algebra.norm_algebraMap (R := ℤ) (S := NumberField.RingOfIntegers F) (g : ℤ)
  rw [hgn] at hnorm
  have hpos : 0 < Module.finrank ℤ (NumberField.RingOfIntegers F) := by
    rw [NumberField.RingOfIntegers.rank]
    exact Module.finrank_pos
  have hdvd : (g : ℤ) ∣ 1 := by
    rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos) with ⟨k, hk⟩
    rw [hk, pow_succ'] at hnorm
    exact ⟨(g : ℤ) ^ k * Algebra.norm ℤ z, by linear_combination -hnorm⟩
  have hle : (g : ℤ) ≤ 1 := Int.le_of_dvd one_pos hdvd
  have hg0 : g ≠ 0 := by
    intro h0
    subst h0
    simp at hgz
  omega

/-- Every quadratic number field `F` admits a `ℤ`-basis `b : Fin 2 → 𝓞_F` with `b 0 = 1`. -/
lemma exists_one_omega_basis (hdeg : Module.finrank ℚ F = 2) :
    ∃ b : Module.Basis (Fin 2) ℤ (NumberField.RingOfIntegers F), b 0 = 1 := by
  have hrank : Module.finrank ℤ (NumberField.RingOfIntegers F) = 2 := by
    rw [NumberField.RingOfIntegers.rank, hdeg]
  let b0_raw := NumberField.RingOfIntegers.basis F
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ (NumberField.RingOfIntegers F)) = 2 := by
    have := Module.finrank_eq_card_chooseBasisIndex ℤ (NumberField.RingOfIntegers F)
    omega
  let eIdx := Fintype.equivFinOfCardEq hcard
  let b₀ : Module.Basis (Fin 2) ℤ (NumberField.RingOfIntegers F) := b0_raw.reindex eIdx
  let a₀ : ℤ := b₀.repr 1 0
  let a₁ : ℤ := b₀.repr 1 1
  have hone : (1 : NumberField.RingOfIntegers F) = a₀ • b₀ 0 + a₁ • b₀ 1 := by
    conv_lhs => rw [← b₀.sum_repr 1]
    simp [Fin.sum_univ_two, a₀, a₁]
  let g : ℕ := Int.gcd a₀ a₁
  let z : NumberField.RingOfIntegers F := (a₀ / (g : ℤ)) • b₀ 0 + (a₁ / (g : ℤ)) • b₀ 1
  have hgz : (g : ℤ) • z = 1 := by
    dsimp [z]
    rw [smul_add, smul_smul, smul_smul,
      Int.mul_ediv_cancel' (Int.gcd_dvd_left a₀ a₁),
      Int.mul_ediv_cancel' (Int.gcd_dvd_right a₀ a₁), ← hone]
  have hg1 : g = 1 := nat_eq_one_of_smul_eq_one_in_ringOfIntegers g z hgz
  let u : ℤ := Int.gcdA a₀ a₁
  let v : ℤ := Int.gcdB a₀ a₁
  have hbez : a₀ * u + a₁ * v = 1 := by
    have h := Int.gcd_eq_gcd_ab a₀ a₁
    change (g : ℤ) = a₀ * u + a₁ * v at h
    rw [hg1] at h
    exact_mod_cast h.symm
  let ω : NumberField.RingOfIntegers F := (-v) • b₀ 0 + u • b₀ 1
  have hb0_inv : b₀ 0 = u • (1 : NumberField.RingOfIntegers F) + (-a₁) • ω := by
    rw [hone]
    dsimp [ω]
    have hstep : b₀ 0 = (u * a₀ + a₁ * v) • b₀ 0 + (u * a₁ - a₁ * u) • b₀ 1 := by
      have h1 : u * a₀ + a₁ * v = 1 := by linear_combination hbez
      have h2 : u * a₁ - a₁ * u = 0 := by ring
      rw [h1, h2, one_smul, zero_smul, add_zero]
    conv_lhs => rw [hstep]
    module
  have hb1_inv : b₀ 1 = v • (1 : NumberField.RingOfIntegers F) + a₀ • ω := by
    rw [hone]
    dsimp [ω]
    have hstep : b₀ 1 = (v * a₀ - a₀ * v) • b₀ 0 + (v * a₁ + a₀ * u) • b₀ 1 := by
      have h1 : v * a₁ + a₀ * u = 1 := by linear_combination hbez
      have h2 : v * a₀ - a₀ * v = 0 := by ring
      rw [h1, h2, zero_smul, zero_add, one_smul]
    conv_lhs => rw [hstep]
    module
  let vPair : Fin 2 → NumberField.RingOfIntegers F := ![1, ω]
  have hli : LinearIndependent ℤ vPair := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    simp only [Fin.sum_univ_two, vPair, Matrix.cons_val_zero, Matrix.cons_val_one] at hc
    rw [hone] at hc
    dsimp [ω] at hc
    have hc' : (c 0 * a₀ - c 1 * v) • b₀ 0 + (c 0 * a₁ + c 1 * u) • b₀ 1 = 0 := by
      convert hc using 1
      module
    have hlin := Fintype.linearIndependent_iff.mp b₀.linearIndependent
      ![c 0 * a₀ - c 1 * v, c 0 * a₁ + c 1 * u]
      (by simpa [Fin.sum_univ_two] using hc')
    have h0 : c 0 * a₀ - c 1 * v = 0 := by simpa using hlin 0
    have h1 : c 0 * a₁ + c 1 * u = 0 := by simpa using hlin 1
    intro i
    fin_cases i
    · dsimp
      linear_combination u * h0 + v * h1 - c 0 * hbez
    · dsimp
      linear_combination a₀ * h1 - a₁ * h0 - c 1 * hbez
  have hspan : ⊤ ≤ Submodule.span ℤ (Set.range vPair) := by
    rw [← b₀.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · dsimp
      rw [hb0_inv]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    · dsimp
      rw [hb1_inv]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  refine ⟨Module.Basis.mk hli hspan, ?_⟩
  simp [vPair]

/-- Coercing a `ℤ`-basis `b : Fin 2 → 𝓞_F` to `F` yields a `ℚ`-basis of `F`. -/
def ratBasisOfIntBasis (hdeg : Module.finrank ℚ F = 2)
    (b : Module.Basis (Fin 2) ℤ (NumberField.RingOfIntegers F)) :
    Module.Basis (Fin 2) ℚ F := by
  refine basisOfLinearIndependentOfCardEqFinrank (K := ℚ) (V := F)
    (b := fun i => (b i : F)) ?_ (by simp [hdeg])
  rw [Fintype.linearIndependent_iff]
  intro q hq
  simp only [Fin.sum_univ_two] at hq
  let D : ℕ := (q 0).den * (q 1).den
  have hDpos : 0 < D := Nat.mul_pos (q 0).pos (q 1).pos
  have hD0 : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hDpos)
  let m₀ : ℤ := (q 0).num * (q 1).den
  let m₁ : ℤ := (q 1).num * (q 0).den
  have hm0 : (D : ℚ) * q 0 = m₀ := by
    dsimp [D, m₀]
    push_cast
    calc ((q 0).den : ℚ) * ((q 1).den : ℚ) * q 0
        = (q 0 * (q 0).den) * ((q 1).den : ℚ) := by ring
      _ = ((q 0).num : ℚ) * ((q 1).den : ℚ) := by rw [Rat.mul_den_eq_num]
  have hm1 : (D : ℚ) * q 1 = m₁ := by
    dsimp [D, m₁]
    push_cast
    calc ((q 0).den : ℚ) * ((q 1).den : ℚ) * q 1
        = (q 1 * (q 1).den) * ((q 0).den : ℚ) := by ring
      _ = ((q 1).num : ℚ) * ((q 0).den : ℚ) := by rw [Rat.mul_den_eq_num]
  have hF : (m₀ : F) * (b 0 : F) + (m₁ : F) * (b 1 : F) = 0 := by
    have hmul := congrArg (fun x : F => (algebraMap ℚ F D) * x) hq
    simp only [Algebra.smul_def, mul_add, ← mul_assoc, ← map_mul, hm0, hm1,
      map_intCast, mul_zero] at hmul
    exact hmul
  have hO : m₀ • b 0 + m₁ • b 1 = 0 := by
    ext
    simpa [zsmul_eq_mul] using hF
  have hlin := Fintype.linearIndependent_iff.mp b.linearIndependent ![m₀, m₁]
    (by simpa [Fin.sum_univ_two] using hO)
  intro i
  fin_cases i
  · have : m₀ = 0 := by simpa using hlin 0
    have : (D : ℚ) * q 0 = 0 := by rw [hm0, this, Int.cast_zero]
    exact (mul_eq_zero.mp this).resolve_left hD0
  · have : m₁ = 0 := by simpa using hlin 1
    have : (D : ℚ) * q 1 = 0 := by rw [hm1, this, Int.cast_zero]
    exact (mul_eq_zero.mp this).resolve_left hD0

/-- Trace over `ℤ` on `𝓞_F` agrees with trace over `ℚ` on `F`. -/
lemma trace_ringOfIntegers_eq_rat (hdeg : Module.finrank ℚ F = 2)
    (b : Module.Basis (Fin 2) ℤ (NumberField.RingOfIntegers F))
    (z : NumberField.RingOfIntegers F) :
    ((Algebra.trace ℤ (NumberField.RingOfIntegers F) z : ℤ) : ℚ) = Algebra.trace ℚ F (z : F) := by
  let bQ := ratBasisOfIntBasis hdeg b
  rw [Algebra.trace_eq_matrix_trace b, Algebra.trace_eq_matrix_trace bQ]
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Int.cast_add]
  have hentry : ∀ i : Fin 2,
      ((Algebra.leftMulMatrix b z i i : ℤ) : ℚ) = Algebra.leftMulMatrix bQ (z : F) i i := by
    intro i
    rw [Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul]
    have hmul : z * b i = (b.repr (z * b i) 0) • b 0 + (b.repr (z * b i) 1) • b 1 := by
      conv_lhs => rw [← b.sum_repr (z * b i)]
      simp [Fin.sum_univ_two]
    have hmulF : (z : F) * bQ i =
        ((b.repr (z * b i) 0 : ℤ) : ℚ) • bQ 0 + ((b.repr (z * b i) 1 : ℤ) : ℚ) • bQ 1 := by
      have h1 := congrArg (fun w : NumberField.RingOfIntegers F => (w : F)) hmul
      have h0q : (bQ 0 : F) = (b 0 : F) := by simp [bQ, ratBasisOfIntBasis]
      have h1q : (bQ 1 : F) = (b 1 : F) := by simp [bQ, ratBasisOfIntBasis]
      have hqi : (bQ i : F) = (b i : F) := by simp [bQ, ratBasisOfIntBasis]
      rw [h0q, h1q, hqi]
      simp only [Algebra.smul_def, algebraMap_rat_apply, Rat.cast_intCast]
      simpa [zsmul_eq_mul] using h1
    rw [hmulF]
    simp [map_add, map_smul, bQ.repr_self, Finsupp.single_apply]
    fin_cases i <;> simp
  rw [hentry 0, hentry 1]

/-- Real-embedding formula for the discriminant of a real quadratic field:
for any `ℤ`-basis `b = ![1, ω]` of `𝓞_F`, `(discr F : ℝ) = (σ₁ ω - σ₂ ω) ^ 2`. -/
lemma discr_cast_real_eq_sub_sq (hdeg : Module.finrank ℚ F = 2)
    (σ₁ σ₂ : F →+* ℝ) (hconj : ∀ x : F, σ₂ x = σ₁ (qConj x))
    (b : Module.Basis (Fin 2) ℤ (NumberField.RingOfIntegers F)) (hb0 : b 0 = 1) :
    (NumberField.discr F : ℝ) = (σ₁ (b 1 : F) - σ₂ (b 1 : F)) ^ 2 := by
  rw [← NumberField.discr_eq_discr F b, Algebra.discr_def]
  let M := Algebra.traceMatrix ℤ b
  have hdet : M.det = M 0 0 * M 1 1 - M 0 1 * M 1 0 := Matrix.det_fin_two M
  change (M.det : ℝ) = _
  rw [hdet]
  push_cast
  have htr : ∀ i j : Fin 2, ((M i j : ℤ) : ℝ) =
      σ₁ ((b i : F) * (b j : F)) + σ₂ ((b i : F) * (b j : F)) := by
    intro i j
    have h1 : ((M i j : ℤ) : ℚ) =
        Algebra.trace ℚ F (((b i * b j : NumberField.RingOfIntegers F) : F)) := by
      change ((Algebra.traceMatrix ℤ b i j : ℤ) : ℚ) = _
      rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply]
      exact trace_ringOfIntegers_eq_rat hdeg b (b i * b j)
    have h2 : ((M i j : ℤ) : ℝ) =
        (Algebra.trace ℚ F (((b i * b j : NumberField.RingOfIntegers F) : F)) : ℝ) := by
      exact_mod_cast h1
    rw [h2, trace_cast_real σ₁ σ₂ hconj]
    simp
  rw [htr 0 0, htr 1 1, htr 0 1, htr 1 0, hb0]
  have honeF : ((1 : NumberField.RingOfIntegers F) : F) = 1 := rfl
  rw [honeF]
  simp only [map_mul, map_one]
  ring

/-- Distinct real embeddings differ on `ω = b 1` for any `ℤ`-basis `![1, ω]` of `𝓞_F`. -/
lemma embeddings_ne_on_omega (hdeg : Module.finrank ℚ F = 2)
    (σ₁ σ₂ : F →+* ℝ) (hne : σ₁ ≠ σ₂)
    (b : Module.Basis (Fin 2) ℤ (NumberField.RingOfIntegers F)) (hb0 : b 0 = 1) :
    σ₁ (b 1 : F) ≠ σ₂ (b 1 : F) := by
  intro heq
  apply hne
  ext x
  let bQ := ratBasisOfIntBasis hdeg b
  have hx : x = (bQ.repr x 0) • bQ 0 + (bQ.repr x 1) • bQ 1 := by
    have hs := bQ.sum_repr x
    rw [Fin.sum_univ_two] at hs
    exact hs.symm
  have hbQ0 : bQ 0 = 1 := by simp [bQ, ratBasisOfIntBasis, hb0]
  have hbQ1 : bQ 1 = (b 1 : F) := by simp [bQ, ratBasisOfIntBasis]
  rw [hx, hbQ0, hbQ1]
  simp only [Algebra.smul_def, map_add, map_mul, map_one, map_algebraMap_rat, heq]

/-- Exact integer quadratic parameters `(t, n)` of `ω = b 1` (`ω² - t ω + n = 0`, `d_F = t² - 4 n`). -/
lemma exists_int_trace_norm_of_omega (hdeg : Module.finrank ℚ F = 2)
    (σ₁ σ₂ : F →+* ℝ) (hconj : ∀ x : F, σ₂ x = σ₁ (qConj x))
    (b : Module.Basis (Fin 2) ℤ (NumberField.RingOfIntegers F)) (hb0 : b 0 = 1) :
    ∃ t n : ℤ,
      Algebra.trace ℚ F (b 1 : F) = (t : ℚ) ∧
      qNorm (b 1 : F) = (n : ℚ) ∧
      (b 1 : F) ^ 2 - (t : F) * (b 1 : F) + (n : F) = 0 ∧
      NumberField.discr F = t ^ 2 - 4 * n := by
  let t : ℤ := Algebra.trace ℤ (NumberField.RingOfIntegers F) (b 1)
  have htQ : Algebra.trace ℚ F (b 1 : F) = (t : ℚ) :=
    (trace_ringOfIntegers_eq_rat hdeg b (b 1)).symm
  let n : ℤ := -b.repr (b 1 ^ 2) 0
  have hb1_sq : b 1 ^ 2 = (-n) • b 0 + (b.repr (b 1 ^ 2) 1) • b 1 := by
    have hs := b.sum_repr (b 1 ^ 2)
    rw [Fin.sum_univ_two] at hs
    simpa [n] using hs.symm
  have hsqF : (b 1 : F) ^ 2 = -(n : F) + ((b.repr (b 1 ^ 2) 1 : ℤ) : F) * (b 1 : F) := by
    have := congrArg (fun w : NumberField.RingOfIntegers F => (w : F)) hb1_sq
    rw [hb0] at this
    have honeF : ((1 : NumberField.RingOfIntegers F) : F) = 1 := rfl
    simpa [zsmul_eq_mul, honeF] using this
  have hquad0 := self_quad_eq hdeg σ₁ σ₂ hconj (b 1 : F)
  rw [htQ, map_intCast] at hquad0
  let bQ := ratBasisOfIntBasis hdeg b
  have hbQ0 : bQ 0 = 1 := by simp [bQ, ratBasisOfIntBasis, hb0]
  have hbQ1 : bQ 1 = (b 1 : F) := by simp [bQ, ratBasisOfIntBasis]
  have hrel : (algebraMap ℚ F (qNorm (b 1 : F) - (n : ℚ))) • bQ 0 +
      (algebraMap ℚ F (((b.repr (b 1 ^ 2) 1 : ℤ) : ℚ) - (t : ℚ))) • bQ 1 = 0 := by
    rw [hbQ0, hbQ1]
    simp only [Algebra.smul_def, map_sub, map_intCast, mul_one]
    linear_combination hquad0 - hsqF
  have hnQ : qNorm (b 1 : F) = (n : ℚ) := by
    have hlin := Fintype.linearIndependent_iff.mp bQ.linearIndependent
      ![qNorm (b 1 : F) - (n : ℚ), ((b.repr (b 1 ^ 2) 1 : ℤ) : ℚ) - (t : ℚ)]
      (by
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        simpa [Algebra.smul_def] using hrel)
    have h0 : qNorm (b 1 : F) - (n : ℚ) = 0 := by simpa using hlin 0
    linarith
  have hquadF : (b 1 : F) ^ 2 - (t : F) * (b 1 : F) + (n : F) = 0 := by
    rw [hnQ, map_intCast] at hquad0
    exact hquad0
  have hdiscrR : (NumberField.discr F : ℝ) = ((t ^ 2 - 4 * n : ℤ) : ℝ) := by
    rw [discr_cast_real_eq_sub_sq hdeg σ₁ σ₂ hconj b hb0]
    have hsumR : σ₁ (b 1 : F) + σ₂ (b 1 : F) = (t : ℝ) := by
      have := trace_cast_real σ₁ σ₂ hconj (b 1 : F)
      rw [htQ] at this
      exact_mod_cast this.symm
    have hprodR : σ₁ (b 1 : F) * σ₂ (b 1 : F) = (n : ℝ) := by
      have := qNorm_cast_real hdeg σ₁ σ₂ hconj (b 1 : F)
      rw [hnQ] at this
      exact_mod_cast this.symm
    push_cast
    calc (σ₁ (b 1 : F) - σ₂ (b 1 : F)) ^ 2
        = (σ₁ (b 1 : F) + σ₂ (b 1 : F)) ^ 2 - 4 * (σ₁ (b 1 : F) * σ₂ (b 1 : F)) := by ring
      _ = (t : ℝ) ^ 2 - 4 * (n : ℝ) := by rw [hsumR, hprodR]
  refine ⟨t, n, htQ, hnQ, hquadF, ?_⟩
  exact_mod_cast hdiscrR

/-- For every real quadratic field `F`, `d_F % 4 ∈ {0, 1}` and `5 ≤ d_F`. -/
lemma five_le_discr_and_mod_four (hdeg : Module.finrank ℚ F = 2)
    (σ₁ σ₂ : F →+* ℝ) (hne : σ₁ ≠ σ₂) (hconj : ∀ x : F, σ₂ x = σ₁ (qConj x)) :
    5 ≤ NumberField.discr F ∧
    (NumberField.discr F % 4 = 0 ∨ NumberField.discr F % 4 = 1) := by
  obtain ⟨b, hb0⟩ := exists_one_omega_basis (F := F) hdeg
  obtain ⟨t, n, _, _, hquad, hdiscr⟩ := exists_int_trace_norm_of_omega hdeg σ₁ σ₂ hconj b hb0
  have hmod : NumberField.discr F % 4 = 0 ∨ NumberField.discr F % 4 = 1 := by
    rw [hdiscr]
    rcases Int.even_or_odd t with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · left
      have : (k + k) ^ 2 - 4 * n = 4 * (k ^ 2 - n) := by ring
      rw [this]; omega
    · right
      have : (2 * k + 1) ^ 2 - 4 * n = 4 * (k ^ 2 + k - n) + 1 := by ring
      rw [this]; omega
  have hposR : (0 : ℝ) < (NumberField.discr F : ℝ) := by
    rw [discr_cast_real_eq_sub_sq hdeg σ₁ σ₂ hconj b hb0]
    exact sq_pos_of_ne_zero (sub_ne_zero.mpr (embeddings_ne_on_omega hdeg σ₁ σ₂ hne b hb0))
  have hpos : 0 < NumberField.discr F := by exact_mod_cast hposR
  have hne_sq : ∀ m : ℤ, NumberField.discr F ≠ m ^ 2 := by
    intro m hm
    have hsqF : (2 * (b 1 : F) - (t : F)) ^ 2 = (m : F) ^ 2 := by
      have : (2 * (b 1 : F) - (t : F)) ^ 2 - ((t ^ 2 - 4 * n : ℤ) : F) =
          4 * ((b 1 : F) ^ 2 - (t : F) * (b 1 : F) + (n : F)) := by push_cast; ring
      rw [hquad, mul_zero, ← hdiscr, hm] at this
      push_cast at this
      linear_combination this
    have hcases : 2 * (b 1 : F) - (t : F) = (m : F) ∨ 2 * (b 1 : F) - (t : F) = -(m : F) :=
      sq_eq_sq_iff_eq_or_eq_neg.mp hsqF
    apply embeddings_ne_on_omega hdeg σ₁ σ₂ hne b hb0
    rcases hcases with h1 | h1
    · have hb1 : (b 1 : F) = algebraMap ℚ F (((t : ℚ) + (m : ℚ)) / 2) := by
        rw [map_div₀, map_add, map_intCast, map_intCast, map_ofNat]
        linear_combination (1 / 2 : F) * h1
      rw [hb1, map_algebraMap_rat, map_algebraMap_rat]
    · have hb1 : (b 1 : F) = algebraMap ℚ F (((t : ℚ) - (m : ℚ)) / 2) := by
        rw [map_div₀, map_sub, map_intCast, map_intCast, map_ofNat]
        linear_combination (1 / 2 : F) * h1
      rw [hb1, map_algebraMap_rat, map_algebraMap_rat]
  have hne1 : NumberField.discr F ≠ 1 := by simpa using hne_sq 1
  have hne4 : NumberField.discr F ≠ 4 := by simpa using hne_sq 2
  refine ⟨?_, hmod⟩
  omega

end IntegralBasisAndDiscriminant

section PIntegralityAndRamifiedNorm

variable {F : Type*} [Field F] [NumberField F]

/-- `q ∈ ℚ` is `p`-integral (`q ∈ ℤ_{(p)}`) if `p` does not divide `q.den`. -/
def IsPIntegral (p : ℕ) (q : ℚ) : Prop :=
  ¬ p ∣ q.den

lemma isPIntegral_intCast {p : ℕ} (hp : Nat.Prime p) (m : ℤ) : IsPIntegral p (m : ℚ) :=
  hp.not_dvd_one

lemma isPIntegral_zero {p : ℕ} (hp : Nat.Prime p) : IsPIntegral p 0 :=
  hp.not_dvd_one

lemma isPIntegral_of_int_mul_eq_int {p : ℕ} (hp : Nat.Prime p) {q : ℚ} (m : ℤ) (A : ℤ)
    (hm : ¬ (p : ℤ) ∣ m) (heq : (m : ℚ) * q = (A : ℚ)) : IsPIntegral p q := by
  intro hdvd
  have h1 : (m * q.num : ℤ) = A * (q.den : ℤ) := by
    have hq : ((m * q.num : ℤ) : ℚ) = ((A * (q.den : ℤ) : ℤ) : ℚ) := by
      push_cast
      calc (m : ℚ) * (q.num : ℚ) = (m : ℚ) * (q * (q.den : ℚ)) := by rw [Rat.mul_den_eq_num]
        _ = ((m : ℚ) * q) * (q.den : ℚ) := by ring
        _ = (A : ℚ) * (q.den : ℚ) := by rw [heq]
    exact_mod_cast hq
  have hpdvd_prod : (p : ℤ) ∣ m * q.num := by
    rcases hdvd with ⟨k, hk⟩
    refine ⟨A * (k : ℤ), ?_⟩
    rw [h1, hk]
    push_cast
    ring
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rcases hp_int.dvd_or_dvd hpdvd_prod with hpm | hpnum
  · exact hm hpm
  · have hnat : p ∣ q.num.natAbs := Int.natCast_dvd.mp hpnum
    have hg := Nat.dvd_gcd hnat hdvd
    rw [q.reduced] at hg
    exact hp.not_dvd_one hg

lemma IsPIntegral.add {p : ℕ} (hp : Nat.Prime p) {q₁ q₂ : ℚ}
    (h₁ : IsPIntegral p q₁) (h₂ : IsPIntegral p q₂) : IsPIntegral p (q₁ + q₂) := by
  refine isPIntegral_of_int_mul_eq_int hp ((q₁.den * q₂.den : ℕ) : ℤ)
    (q₁.num * q₂.den + q₂.num * q₁.den) ?_ ?_
  · intro hdvd
    have hnat : p ∣ q₁.den * q₂.den := Int.natCast_dvd_natCast.mp hdvd
    rcases hp.dvd_mul.mp hnat with h | h
    · exact h₁ h
    · exact h₂ h
  · push_cast
    calc ((q₁.den : ℚ) * (q₂.den : ℚ)) * (q₁ + q₂)
        = (q₁ * q₁.den) * q₂.den + (q₂ * q₂.den) * q₁.den := by ring
      _ = (q₁.num : ℚ) * q₂.den + (q₂.num : ℚ) * q₁.den := by
          rw [Rat.mul_den_eq_num, Rat.mul_den_eq_num]

lemma IsPIntegral.mul {p : ℕ} (hp : Nat.Prime p) {q₁ q₂ : ℚ}
    (h₁ : IsPIntegral p q₁) (h₂ : IsPIntegral p q₂) : IsPIntegral p (q₁ * q₂) := by
  refine isPIntegral_of_int_mul_eq_int hp ((q₁.den * q₂.den : ℕ) : ℤ)
    (q₁.num * q₂.num) ?_ ?_
  · intro hdvd
    have hnat : p ∣ q₁.den * q₂.den := Int.natCast_dvd_natCast.mp hdvd
    rcases hp.dvd_mul.mp hnat with h | h
    · exact h₁ h
    · exact h₂ h
  · push_cast
    calc ((q₁.den : ℚ) * (q₂.den : ℚ)) * (q₁ * q₂)
        = (q₁ * q₁.den) * (q₂ * q₂.den) := by ring
      _ = (q₁.num : ℚ) * q₂.num := by rw [Rat.mul_den_eq_num, Rat.mul_den_eq_num]

lemma IsPIntegral.sum {p : ℕ} (hp : Nat.Prime p) {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, IsPIntegral p (f i)) : IsPIntegral p (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPIntegral_zero hp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add hp
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-- Integer `p`-adic valuation of a nonzero rational `q`: `v_p(q.num.natAbs) - v_p(q.den)`. -/
def ratPVal (p : ℕ) (q : ℚ) : ℤ :=
  (padicValNat p q.num.natAbs : ℤ) - (padicValNat p q.den : ℤ)

lemma isPIntegral_div_of_ratPVal_le {p : ℕ} (hp : Nat.Prime p) {q₁ q₂ : ℚ}
    (hq₁ : q₁ ≠ 0) (hq₂ : q₂ ≠ 0) (hle : ratPVal p q₁ ≤ ratPVal p q₂) :
    IsPIntegral p (q₂ / q₁) := by
  have : Fact p.Prime := ⟨hp⟩
  let a₁ : ℕ := padicValNat p q₁.num.natAbs
  let b₁ : ℕ := padicValNat p q₁.den
  let a₂ : ℕ := padicValNat p q₂.num.natAbs
  let b₂ : ℕ := padicValNat p q₂.den
  have hn₁ : q₁.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hq₁)
  have hn₂ : q₂.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hq₂)
  have hd₁ : q₁.den ≠ 0 := q₁.den_nz
  have hd₂ : q₂.den ≠ 0 := q₂.den_nz
  have hle' : a₁ + b₂ ≤ a₂ + b₁ := by
    dsimp [ratPVal] at hle
    change (a₁ : ℤ) - (b₁ : ℤ) ≤ (a₂ : ℤ) - (b₂ : ℤ) at hle
    omega
  let N : ℤ := q₂.num * (q₁.den : ℤ)
  let D : ℤ := q₁.num * (q₂.den : ℤ)
  have hD0 : D ≠ 0 := mul_ne_zero (Rat.num_ne_zero.mpr hq₁) (Nat.cast_ne_zero.mpr hd₂)
  have hdiv : q₂ / q₁ = (N : ℚ) / (D : ℚ) := by
    dsimp [N, D]
    push_cast
    have h1 : q₁ = (q₁.num : ℚ) / (q₁.den : ℚ) := (Rat.num_div_den q₁).symm
    have h2 : q₂ = (q₂.num : ℚ) / (q₂.den : ℚ) := (Rat.num_div_den q₂).symm
    conv_lhs => rw [h1, h2]
    have hq1num : (q₁.num : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (Rat.num_ne_zero.mpr hq₁)
    have hq1den : (q₁.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd₁
    have hq2den : (q₂.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd₂
    field_simp [hq1num, hq1den, hq2den]
  have hvD : padicValNat p D.natAbs = a₁ + b₂ := by
    dsimp [D, a₁, b₂]
    rw [Int.natAbs_mul, Int.natAbs_natCast, padicValNat.mul hn₁ hd₂]
  have hvN : padicValNat p N.natAbs = a₂ + b₁ := by
    dsimp [N, a₂, b₁]
    rw [Int.natAbs_mul, Int.natAbs_natCast, padicValNat.mul hn₂ hd₁]
  have hpowD : p ^ (a₁ + b₂) ∣ D.natAbs := by
    rw [← hvD]
    exact pow_padicValNat_dvd
  have hpowN : p ^ (a₁ + b₂) ∣ N.natAbs := by
    refine dvd_trans (Nat.pow_dvd_pow p hle') ?_
    rw [← hvN]
    exact pow_padicValNat_dvd
  have hpowD_int : ((p ^ (a₁ + b₂) : ℕ) : ℤ) ∣ D := Int.natCast_dvd.mpr hpowD
  have hpowN_int : ((p ^ (a₁ + b₂) : ℕ) : ℤ) ∣ N := Int.natCast_dvd.mpr hpowN
  rcases hpowD_int with ⟨D', hD'⟩
  rcases hpowN_int with ⟨N', hN'⟩
  have hnotdvdD' : ¬ (p : ℤ) ∣ D' := by
    intro hdvd'
    rcases hdvd' with ⟨k, hk⟩
    have hsucc : p ^ (a₁ + b₂ + 1) ∣ D.natAbs := by
      apply Int.natCast_dvd.mp
      refine ⟨k, ?_⟩
      rw [hD', hk, pow_succ]
      push_cast
      ring
    have hle_val : a₁ + b₂ + 1 ≤ padicValNat p D.natAbs :=
      (padicValNat_dvd_iff_le (Nat.ne_of_gt (Int.natAbs_pos.mpr hD0))).mp hsucc
    omega
  refine isPIntegral_of_int_mul_eq_int hp D' N' hnotdvdD' ?_
  rw [hdiv, hD', hN']
  have hp0 : (((p ^ (a₁ + b₂) : ℕ) : ℤ) : ℚ) ≠ 0 := by
    exact_mod_cast pow_ne_zero (a₁ + b₂) hp.ne_zero
  have hD'0 : (D' : ℚ) ≠ 0 := by
    intro h0
    apply hD0
    rw [hD', Int.cast_eq_zero.mp h0, mul_zero]
  push_cast at hp0 ⊢
  field_simp [hp0, hD'0]

/-- Global divisibility `d_F ∣ D_z` from `p`-integrality of `D_z / d_F` at every prime `p ∣ d_F`. -/
lemma int_dvd_of_ramified_primes_isPIntegral {D_z d_F : ℤ} (hd : d_F ≠ 0)
    (hloc : ∀ p : ℕ, Nat.Prime p → (p : ℤ) ∣ d_F → IsPIntegral p ((D_z : ℚ) / (d_F : ℚ))) :
    d_F ∣ D_z := by
  let q : ℚ := (D_z : ℚ) / (d_F : ℚ)
  have hden1 : q.den = 1 := by
    by_contra hne1
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne1
    have hrel : q.num * d_F = D_z * (q.den : ℤ) := by
      have hq : ((q.num * d_F : ℤ) : ℚ) = ((D_z * (q.den : ℤ) : ℤ) : ℚ) := by
        push_cast
        have h1 : q * (q.den : ℚ) = (q.num : ℚ) := Rat.mul_den_eq_num q
        have h2 : q * (d_F : ℚ) = (D_z : ℚ) := div_mul_cancel₀ _ (Int.cast_ne_zero.mpr hd)
        calc (q.num : ℚ) * (d_F : ℚ) = (q * (q.den : ℚ)) * (d_F : ℚ) := by rw [h1]
          _ = (q * (d_F : ℚ)) * (q.den : ℚ) := by ring
          _ = (D_z : ℚ) * (q.den : ℚ) := by rw [h2]
      exact_mod_cast hq
    have hp_prod : (p : ℤ) ∣ q.num * d_F := by
      rcases hpdvd with ⟨k, hk⟩
      refine ⟨D_z * (k : ℤ), ?_⟩
      rw [hrel, hk]
      push_cast
      ring
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    rcases hp_int.dvd_or_dvd hp_prod with hpnum | hpdF
    · have hnat : p ∣ q.num.natAbs := Int.natCast_dvd.mp hpnum
      have hg := Nat.dvd_gcd hnat hpdvd
      rw [q.reduced] at hg
      exact hp.not_dvd_one hg
    · exact hloc p hp hpdF hpdvd
  refine ⟨q.num, ?_⟩
  have h2 : q * (d_F : ℚ) = (D_z : ℚ) := div_mul_cancel₀ _ (Int.cast_ne_zero.mpr hd)
  have hq_int : q = (q.num : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den q, hden1]
    simp
  rw [hq_int] at h2
  have : ((d_F * q.num : ℤ) : ℚ) = (D_z : ℚ) := by
    push_cast
    linarith
  exact (Int.cast_injective this).symm

omit [NumberField F] in
private lemma coe_ringOfIntegers_zsmul_add (m₁ m₂ : ℤ)
    (w₁ w₂ : NumberField.RingOfIntegers F) :
    (((m₁ • w₁ + m₂ • w₂ : NumberField.RingOfIntegers F) : F)) =
      (m₁ : F) * (w₁ : F) + (m₂ : F) * (w₂ : F) := by
  simp [NumberField.RingOfIntegers.coe_eq_algebraMap]

omit [NumberField F] in
private lemma coe_ringOfIntegers_zsmul (m : ℤ) (w : NumberField.RingOfIntegers F) :
    (((m • w : NumberField.RingOfIntegers F) : F)) = (m : F) * (w : F) := by
  simp [NumberField.RingOfIntegers.coe_eq_algebraMap]

/-- Odd primes do not divide `NumberField.discr F` to the second power in a quadratic field `F`. -/
private lemma odd_prime_sq_not_dvd_discr (hdeg : Module.finrank ℚ F = 2)
    (σ₁ σ₂ : F →+* ℝ) (hconj : ∀ x : F, σ₂ x = σ₁ (qConj x))
    (b : Module.Basis (Fin 2) ℤ (NumberField.RingOfIntegers F)) (hb0 : b 0 = 1)
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) :
    ¬ ((p : ℤ) ^ 2 ∣ NumberField.discr F) := by
  rintro ⟨k, hk⟩
  obtain ⟨t, n, _, _, hquad, hdiscr⟩ := exists_int_trace_norm_of_omega hdeg σ₁ σ₂ hconj b hb0
  let η : F := (2 * (b 1 : F) - (t : F)) / (p : F)
  have hpF : (p : F) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hη_quad : η ^ 2 - (0 : ℤ) * η + (-k : ℤ) = 0 := by
    dsimp [η]
    have hid : (2 * (b 1 : F) - (t : F)) ^ 2 - ((t ^ 2 - 4 * n : ℤ) : F) =
        4 * ((b 1 : F) ^ 2 - (t : F) * (b 1 : F) + (n : F)) := by push_cast; ring
    rw [hquad, mul_zero, ← hdiscr, hk] at hid
    push_cast at hid ⊢
    field_simp [hpF]
    linear_combination hid
  obtain ⟨z, hz⟩ := mem_ringOfIntegers_of_quad_int η 0 (-k) (by simpa using hη_quad)
  have hz_eq : (p : ℤ) • z = (-t) • b 0 + (2 : ℤ) • b 1 := by
    apply NumberField.RingOfIntegers.ext_iff.mpr
    rw [coe_ringOfIntegers_zsmul, coe_ringOfIntegers_zsmul_add, hz, hb0]
    have honeF : ((1 : NumberField.RingOfIntegers F) : F) = 1 := rfl
    rw [honeF]
    dsimp [η]
    push_cast
    field_simp [hpF]
    ring
  have hcoord : (p : ℤ) * (b.repr z 1) = 2 := by
    have := congrArg (fun w => b.repr w 1) hz_eq
    simp only [map_add, map_zsmul, b.repr_self] at this
    simpa using this
  have hpdvd2 : p ∣ 2 := Int.natCast_dvd_natCast.mp ⟨b.repr z 1, hcoord.symm⟩
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hpdvd2
  have hge : 2 ≤ p := hp.two_le
  omega

/-- When `2 ∣ NumberField.discr F` and `ω² - t ω + n = 0`, `t = 2 t₀` with `(t₀² - n) % 4 ∈ {2, 3}`. -/
private lemma even_discr_quarter_mod_four
    (b : Module.Basis (Fin 2) ℤ (NumberField.RingOfIntegers F)) (hb0 : b 0 = 1)
    {t n : ℤ} (hquad : (b 1 : F) ^ 2 - (t : F) * (b 1 : F) + (n : F) = 0)
    (hdiscr : NumberField.discr F = t ^ 2 - 4 * n)
    (h2 : (2 : ℤ) ∣ NumberField.discr F) :
    ∃ t₀ : ℤ, t = 2 * t₀ ∧ ((t₀ ^ 2 - n) % 4 = 2 ∨ (t₀ ^ 2 - n) % 4 = 3) := by
  have h2t2 : (2 : ℤ) ∣ t ^ 2 := by
    rcases h2 with ⟨k, hk⟩
    exact ⟨2 * n + k, by linarith⟩
  have hp2 : Prime (2 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_two
  have h2t : (2 : ℤ) ∣ t := hp2.dvd_of_dvd_pow h2t2
  rcases h2t with ⟨t₀, rfl⟩
  refine ⟨t₀, rfl, ?_⟩
  have h2F : (2 : F) ≠ 0 := by norm_num
  have hnot0 : (t₀ ^ 2 - n) % 4 ≠ 0 := by
    intro h0
    let k : ℤ := (t₀ ^ 2 - n) / 4
    have hk : t₀ ^ 2 - n = 4 * k := by omega
    let η : F := ((b 1 : F) - (t₀ : F)) / 2
    have hη : η ^ 2 - ((0 : ℤ) : F) * η + ((-k : ℤ) : F) = 0 := by
      dsimp [η]
      have hid : ((b 1 : F) - (t₀ : F)) ^ 2 - ((t₀ ^ 2 - n : ℤ) : F) =
          (b 1 : F) ^ 2 - ((2 * t₀ : ℤ) : F) * (b 1 : F) + (n : F) := by push_cast; ring
      rw [hquad, hk] at hid
      push_cast at hid ⊢
      field_simp [h2F]
      linear_combination hid
    obtain ⟨z, hz⟩ := mem_ringOfIntegers_of_quad_int η 0 (-k) hη
    have hz_eq : (2 : ℤ) • z = (-t₀) • b 0 + (1 : ℤ) • b 1 := by
      apply NumberField.RingOfIntegers.ext_iff.mpr
      rw [coe_ringOfIntegers_zsmul, coe_ringOfIntegers_zsmul_add, hz, hb0]
      have honeF : ((1 : NumberField.RingOfIntegers F) : F) = 1 := rfl
      rw [honeF]
      dsimp [η]
      push_cast
      ring
    have hcoord : (2 : ℤ) * (b.repr z 1) = 1 := by
      have := congrArg (fun w => b.repr w 1) hz_eq
      simp only [map_add, map_zsmul, b.repr_self] at this
      simpa using this
    omega
  have hnot1 : (t₀ ^ 2 - n) % 4 ≠ 1 := by
    intro h1
    let k : ℤ := (t₀ ^ 2 - n - 1) / 4
    have hk : t₀ ^ 2 - n = 4 * k + 1 := by omega
    let η : F := ((b 1 : F) - (t₀ : F) + 1) / 2
    have hη : η ^ 2 - ((1 : ℤ) : F) * η + ((-k : ℤ) : F) = 0 := by
      dsimp [η]
      have hid : ((b 1 : F) - (t₀ : F)) ^ 2 - ((t₀ ^ 2 - n : ℤ) : F) =
          (b 1 : F) ^ 2 - ((2 * t₀ : ℤ) : F) * (b 1 : F) + (n : F) := by push_cast; ring
      rw [hquad, hk] at hid
      push_cast at hid ⊢
      field_simp [h2F]
      linear_combination hid
    obtain ⟨z, hz⟩ := mem_ringOfIntegers_of_quad_int η 1 (-k) hη
    have hz_eq : (2 : ℤ) • z = (1 - t₀) • b 0 + (1 : ℤ) • b 1 := by
      apply NumberField.RingOfIntegers.ext_iff.mpr
      rw [coe_ringOfIntegers_zsmul, coe_ringOfIntegers_zsmul_add, hz, hb0]
      have honeF : ((1 : NumberField.RingOfIntegers F) : F) = 1 := rfl
      rw [honeF]
      dsimp [η]
      push_cast
      ring
    have hcoord : (2 : ℤ) * (b.repr z 1) = 1 := by
      have := congrArg (fun w => b.repr w 1) hz_eq
      simp only [map_add, map_zsmul, b.repr_self] at this
      simpa using this
    omega
  omega

/-- **Ramified Norm-Valuation Lemma**: at any prime `p ∣ NumberField.discr F`, if `u ∈ F` has
`p`-integral rational norm (`IsPIntegral p (qNorm u)`), then both `(1, ω)`-coordinates of `u`
are `p`-integral (`IsPIntegral p`). -/
theorem ramified_prime_coord_isPIntegral (hdeg : Module.finrank ℚ F = 2)
    (σ₁ σ₂ : F →+* ℝ) (hconj : ∀ x : F, σ₂ x = σ₁ (qConj x))
    (b : Module.Basis (Fin 2) ℤ (NumberField.RingOfIntegers F)) (hb0 : b 0 = 1)
    {p : ℕ} (hp : Nat.Prime p) (hdvd_discr : (p : ℤ) ∣ NumberField.discr F)
    (u : F) (hnorm : IsPIntegral p (qNorm u)) :
    let bQ := ratBasisOfIntBasis hdeg b
    IsPIntegral p (bQ.repr u 0) ∧ IsPIntegral p (bQ.repr u 1) := by
  intro bQ
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨t, n, htQ, hnQ, hquad, hdiscr⟩ := exists_int_trace_norm_of_omega hdeg σ₁ σ₂ hconj b hb0
  let q₀ : ℚ := bQ.repr u 0
  let q₁ : ℚ := bQ.repr u 1
  have hu : u = algebraMap ℚ F q₀ + algebraMap ℚ F q₁ * (b 1 : F) := by
    have hs := bQ.sum_repr u
    rw [Fin.sum_univ_two] at hs
    have hbQ0 : bQ 0 = 1 := by simp [bQ, ratBasisOfIntBasis, hb0]
    have hbQ1 : bQ 1 = (b 1 : F) := by simp [bQ, ratBasisOfIntBasis]
    rw [hbQ0, hbQ1] at hs
    simpa [q₀, q₁, Algebra.smul_def] using hs.symm
  have hqNorm_eq : qNorm u = q₀ ^ 2 + (t : ℚ) * q₀ * q₁ + (n : ℚ) * q₁ ^ 2 := by
    have hR : ((qNorm u : ℚ) : ℝ) = ((q₀ ^ 2 + (t : ℚ) * q₀ * q₁ + (n : ℚ) * q₁ ^ 2 : ℚ) : ℝ) := by
      rw [qNorm_cast_real hdeg σ₁ σ₂ hconj u, hu]
      simp only [map_add, map_mul, map_algebraMap_rat]
      have hsumR : σ₁ (b 1 : F) + σ₂ (b 1 : F) = (t : ℝ) := by
        have := trace_cast_real σ₁ σ₂ hconj (b 1 : F)
        rw [htQ] at this
        exact_mod_cast this.symm
      have hprodR : σ₁ (b 1 : F) * σ₂ (b 1 : F) = (n : ℝ) := by
        have := qNorm_cast_real hdeg σ₁ σ₂ hconj (b 1 : F)
        rw [hnQ] at this
        exact_mod_cast this.symm
      push_cast
      calc (q₀ + q₁ * σ₁ (b 1 : F)) * (q₀ + q₁ * σ₂ (b 1 : F))
          = (q₀ : ℝ) ^ 2 + (σ₁ (b 1 : F) + σ₂ (b 1 : F)) * q₀ * q₁ +
              (σ₁ (b 1 : F) * σ₂ (b 1 : F)) * (q₁ : ℝ) ^ 2 := by ring
        _ = (q₀ : ℝ) ^ 2 + (t : ℝ) * q₀ * q₁ + (n : ℝ) * (q₁ : ℝ) ^ 2 := by rw [hsumR, hprodR]
    exact_mod_cast hR
  by_contra hnot_both
  have hk_pos : 1 ≤ max (padicValNat p q₀.den) (padicValNat p q₁.den) := by
    by_contra hlt
    have h0 : padicValNat p q₀.den = 0 := by omega
    have h1 : padicValNat p q₁.den = 0 := by omega
    apply hnot_both
    refine ⟨?_, ?_⟩
    · intro hd0
      have hpow : p ^ 1 ∣ q₀.den := by simpa [q₀] using hd0
      have := (padicValNat_dvd_iff_le q₀.den_nz).mp hpow
      omega
    · intro hd1
      have hpow : p ^ 1 ∣ q₁.den := by simpa [q₁] using hd1
      have := (padicValNat_dvd_iff_le q₁.den_nz).mp hpow
      omega
  let e₀ : ℕ := padicValNat p q₀.den
  let e₁ : ℕ := padicValNat p q₁.den
  let k : ℕ := max e₀ e₁
  have hpow0 : p ^ e₀ ∣ q₀.den := pow_padicValNat_dvd
  have hpow1 : p ^ e₁ ∣ q₁.den := pow_padicValNat_dvd
  let r₀ : ℕ := q₀.den / p ^ e₀
  let r₁ : ℕ := q₁.den / p ^ e₁
  have hr₀_eq : p ^ e₀ * r₀ = q₀.den := Nat.mul_div_cancel' hpow0
  have hr₁_eq : p ^ e₁ * r₁ = q₁.den := Nat.mul_div_cancel' hpow1
  have hnotp_r₀ : ¬ p ∣ r₀ := by
    intro hd
    rcases hd with ⟨c, hc⟩
    have : p ^ (e₀ + 1) ∣ q₀.den := ⟨c, by rw [← hr₀_eq, hc, pow_succ]; ring⟩
    have := (padicValNat_dvd_iff_le q₀.den_nz).mp this
    omega
  have hnotp_r₁ : ¬ p ∣ r₁ := by
    intro hd
    rcases hd with ⟨c, hc⟩
    have : p ^ (e₁ + 1) ∣ q₁.den := ⟨c, by rw [← hr₁_eq, hc, pow_succ]; ring⟩
    have := (padicValNat_dvd_iff_le q₁.den_nz).mp this
    omega
  let m : ℕ := p ^ k * r₀ * r₁
  let A : ℤ := q₀.num * ((p ^ (k - e₀) * r₁ : ℕ) : ℤ)
  let B : ℤ := q₁.num * ((p ^ (k - e₁) * r₀ : ℕ) : ℤ)
  have hm_q0 : (m : ℚ) * q₀ = (A : ℚ) := by
    have hm0 : m = q₀.den * (p ^ (k - e₀) * r₁) := by
      dsimp [m]
      have hk0 : e₀ ≤ k := le_max_left _ _
      calc p ^ k * r₀ * r₁ = (p ^ e₀ * p ^ (k - e₀)) * r₀ * r₁ := by rw [← pow_add, Nat.add_sub_of_le hk0]
        _ = (p ^ e₀ * r₀) * (p ^ (k - e₀) * r₁) := by ring
        _ = q₀.den * (p ^ (k - e₀) * r₁) := by rw [hr₀_eq]
    rw [hm0]
    dsimp [A]
    push_cast
    calc ((q₀.den : ℚ) * ((p ^ (k - e₀) : ℚ) * (r₁ : ℚ))) * q₀
        = (q₀ * (q₀.den : ℚ)) * ((p ^ (k - e₀) : ℚ) * (r₁ : ℚ)) := by ring
      _ = (q₀.num : ℚ) * ((p ^ (k - e₀) : ℚ) * (r₁ : ℚ)) := by rw [Rat.mul_den_eq_num]
  have hm_q1 : (m : ℚ) * q₁ = (B : ℚ) := by
    have hm1 : m = q₁.den * (p ^ (k - e₁) * r₀) := by
      dsimp [m]
      have hk1 : e₁ ≤ k := le_max_right _ _
      calc p ^ k * r₀ * r₁ = (p ^ e₁ * p ^ (k - e₁)) * r₀ * r₁ := by rw [← pow_add, Nat.add_sub_of_le hk1]
        _ = (p ^ e₁ * r₁) * (p ^ (k - e₁) * r₀) := by ring
        _ = q₁.den * (p ^ (k - e₁) * r₀) := by rw [hr₁_eq]
    rw [hm1]
    dsimp [B]
    push_cast
    calc ((q₁.den : ℚ) * ((p ^ (k - e₁) : ℚ) * (r₀ : ℚ))) * q₁
        = (q₁ * (q₁.den : ℚ)) * ((p ^ (k - e₁) : ℚ) * (r₀ : ℚ)) := by ring
      _ = (q₁.num : ℚ) * ((p ^ (k - e₁) : ℚ) * (r₀ : ℚ)) := by rw [Rat.mul_den_eq_num]
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hnot_both_AB : ¬ ((p : ℤ) ∣ A ∧ (p : ℤ) ∣ B) := by
    rintro ⟨hpA, hpB⟩
    rcases le_total e₁ e₀ with hle | hle
    · have hk_eq : k = e₀ := max_eq_left hle
      have he0_pos : 1 ≤ e₀ := by omega
      have hA' : A = q₀.num * (r₁ : ℤ) := by
        dsimp [A]; rw [hk_eq, Nat.sub_self, pow_zero, one_mul]
      rw [hA'] at hpA
      rcases hp_int.dvd_or_dvd hpA with hpnum | hpr1
      · have h1 : p ∣ q₀.num.natAbs := Int.natCast_dvd.mp hpnum
        have h2 : p ∣ q₀.den := dvd_trans (dvd_pow_self p (by omega : e₀ ≠ 0)) hpow0
        have hg := Nat.dvd_gcd h1 h2
        rw [q₀.reduced] at hg
        exact hp.not_dvd_one hg
      · exact hnotp_r₁ (Int.natCast_dvd_natCast.mp hpr1)
    · have hk_eq : k = e₁ := max_eq_right hle
      have he1_pos : 1 ≤ e₁ := by omega
      have hB' : B = q₁.num * (r₀ : ℤ) := by
        dsimp [B]; rw [hk_eq, Nat.sub_self, pow_zero, one_mul]
      rw [hB'] at hpB
      rcases hp_int.dvd_or_dvd hpB with hpnum | hpr0
      · have h1 : p ∣ q₁.num.natAbs := Int.natCast_dvd.mp hpnum
        have h2 : p ∣ q₁.den := dvd_trans (dvd_pow_self p (by omega : e₁ ≠ 0)) hpow1
        have hg := Nat.dvd_gcd h1 h2
        rw [q₁.reduced] at hg
        exact hp.not_dvd_one hg
      · exact hnotp_r₀ (Int.natCast_dvd_natCast.mp hpr0)
  have hp2_quad : (p : ℤ) ^ 2 ∣ A ^ 2 + t * A * B + n * B ^ 2 := by
    let Q_int : ℤ := A ^ 2 + t * A * B + n * B ^ 2
    have hm2 : ((m : ℚ) ^ 2) * qNorm u = (Q_int : ℚ) := by
      dsimp [Q_int]
      rw [hqNorm_eq]
      push_cast
      calc (m : ℚ) ^ 2 * (q₀ ^ 2 + (t : ℚ) * q₀ * q₁ + (n : ℚ) * q₁ ^ 2)
          = ((m : ℚ) * q₀) ^ 2 + (t : ℚ) * ((m : ℚ) * q₀) * ((m : ℚ) * q₁) +
              (n : ℚ) * ((m : ℚ) * q₁) ^ 2 := by ring
        _ = (A : ℚ) ^ 2 + (t : ℚ) * (A : ℚ) * (B : ℚ) + (n : ℚ) * (B : ℚ) ^ 2 := by
            rw [hm_q0, hm_q1]
    have hrel : ((m ^ 2 : ℕ) : ℤ) * (qNorm u).num = Q_int * ((qNorm u).den : ℤ) := by
      have hq : ((((m ^ 2 : ℕ) : ℤ) * (qNorm u).num : ℤ) : ℚ) =
          ((Q_int * ((qNorm u).den : ℤ) : ℤ) : ℚ) := by
        push_cast
        calc (m : ℚ) ^ 2 * ((qNorm u).num : ℚ)
            = (m : ℚ) ^ 2 * (qNorm u * ((qNorm u).den : ℚ)) := by rw [Rat.mul_den_eq_num]
          _ = ((m : ℚ) ^ 2 * qNorm u) * ((qNorm u).den : ℚ) := by ring
          _ = (Q_int : ℚ) * ((qNorm u).den : ℚ) := by rw [hm2]
      exact_mod_cast hq
    have hp2_m2 : (p : ℤ) ^ 2 ∣ ((m ^ 2 : ℕ) : ℤ) := by
      have hpk : p ∣ p ^ k := dvd_pow_self p (by omega : k ≠ 0)
      have hpm : p ∣ m := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpk r₀) r₁
      exact_mod_cast pow_dvd_pow_of_dvd hpm 2
    have hp2_rhs : (p : ℤ) ^ 2 ∣ Q_int * ((qNorm u).den : ℤ) := by
      rw [← hrel]
      exact dvd_mul_of_dvd_left hp2_m2 _
    have hcop_nat : Nat.Coprime (p ^ 2) (qNorm u).den :=
      (hp.coprime_iff_not_dvd.mpr hnorm).pow_left 2
    exact Int.dvd_of_dvd_mul_left_of_gcd_one hp2_rhs (by exact_mod_cast hcop_nat)
  by_cases hp2 : p = 2
  · subst hp2
    obtain ⟨t₀, rfl, hmod⟩ :=
      even_discr_quarter_mod_four b hb0 hquad hdiscr hdvd_discr
    have h4 : (4 : ℤ) ∣ (A + t₀ * B) ^ 2 - (t₀ ^ 2 - n) * B ^ 2 := by
      have : (A + t₀ * B) ^ 2 - (t₀ ^ 2 - n) * B ^ 2 = A ^ 2 + 2 * t₀ * A * B + n * B ^ 2 := by ring
      rw [this]
      simpa using hp2_quad
    have h2B : (2 : ℤ) ∣ B := by
      by_contra hnot2B
      have hBsq : (B ^ 2) % 4 = 1 := by
        have : B % 2 = 1 := by omega
        have hBdecomp : B = 2 * (B / 2) + 1 := by omega
        rw [hBdecomp]
        have : (2 * (B / 2) + 1) ^ 2 = 4 * ((B / 2) ^ 2 + (B / 2)) + 1 := by ring
        rw [this]; omega
      have hXsq : ((A + t₀ * B) ^ 2) % 4 = 0 ∨ ((A + t₀ * B) ^ 2) % 4 = 1 := by
        rcases Int.even_or_odd (A + t₀ * B) with ⟨c, hc⟩ | ⟨c, hc⟩
        · left
          rw [hc]
          have hsq : (c + c) ^ 2 = 4 * c ^ 2 := by ring
          rw [hsq]
          omega
        · right
          rw [hc]
          have hsq : (2 * c + 1) ^ 2 = 4 * (c ^ 2 + c) + 1 := by ring
          rw [hsq]
          omega
      have hrem0 : ((A + t₀ * B) ^ 2 - (t₀ ^ 2 - n) * B ^ 2) % 4 = 0 :=
        Int.emod_eq_zero_of_dvd h4
      have hprod_mod : ((t₀ ^ 2 - n) * B ^ 2) % 4 = (t₀ ^ 2 - n) % 4 := by
        rw [Int.mul_emod, hBsq, mul_one, Int.emod_emod]
      omega
    rcases h2B with ⟨B', hB'⟩
    have h4X : (4 : ℤ) ∣ (A + t₀ * (2 * B')) ^ 2 := by
      rcases h4 with ⟨c, hc⟩
      rw [hB'] at hc
      exact ⟨c + (t₀ ^ 2 - n) * B' ^ 2, by linarith⟩
    have h2X : (2 : ℤ) ∣ A + t₀ * (2 * B') := by
      by_contra hnot2X
      have : (A + t₀ * (2 * B')) % 2 = 1 := by omega
      have hdecomp : A + t₀ * (2 * B') = 2 * ((A + t₀ * (2 * B')) / 2) + 1 := by omega
      rw [hdecomp] at h4X
      rcases h4X with ⟨c, hc⟩
      have : (2 * ((A + t₀ * (2 * B')) / 2) + 1) ^ 2 =
          4 * (((A + t₀ * (2 * B')) / 2) ^ 2 + ((A + t₀ * (2 * B')) / 2)) + 1 := by ring
      omega
    have h2A : (2 : ℤ) ∣ A := by
      rcases h2X with ⟨c, hc⟩
      exact ⟨c - t₀ * B', by linarith⟩
    exact hnot_both_AB ⟨h2A, ⟨B', hB'⟩⟩
  · have hnot_p2_discr := odd_prime_sq_not_dvd_discr hdeg σ₁ σ₂ hconj b hb0 hp hp2
    have hp2_four : (p : ℤ) ^ 2 ∣ (2 * A + t * B) ^ 2 - NumberField.discr F * B ^ 2 := by
      have : (2 * A + t * B) ^ 2 - NumberField.discr F * B ^ 2 =
          4 * (A ^ 2 + t * A * B + n * B ^ 2) := by rw [hdiscr]; ring
      rw [this]
      exact dvd_mul_of_dvd_right hp2_quad 4
    have hp_Xsq : (p : ℤ) ∣ (2 * A + t * B) ^ 2 := by
      have hp1 : (p : ℤ) ∣ (2 * A + t * B) ^ 2 - NumberField.discr F * B ^ 2 :=
        dvd_trans (dvd_pow_self (p : ℤ) (by decide)) hp2_four
      rcases hp1 with ⟨c₁, hc₁⟩
      rcases hdvd_discr with ⟨c₂, hc₂⟩
      refine ⟨c₁ + c₂ * B ^ 2, ?_⟩
      rw [hc₂] at hc₁
      linear_combination hc₁
    have hp_X : (p : ℤ) ∣ 2 * A + t * B := hp_int.dvd_of_dvd_pow hp_Xsq
    have hp2_Xsq : (p : ℤ) ^ 2 ∣ (2 * A + t * B) ^ 2 := pow_dvd_pow_of_dvd hp_X 2
    have hp2_dB2 : (p : ℤ) ^ 2 ∣ NumberField.discr F * B ^ 2 := by
      rcases hp2_Xsq with ⟨c₁, hc₁⟩
      rcases hp2_four with ⟨c₂, hc₂⟩
      exact ⟨c₁ - c₂, by linarith⟩
    rcases hdvd_discr with ⟨d', hd'⟩
    have hnot_p_d' : ¬ (p : ℤ) ∣ d' := by
      rintro ⟨c, rfl⟩
      apply hnot_p2_discr
      exact ⟨c, by rw [hd']; ring⟩
    have hp_d'B2 : (p : ℤ) ∣ d' * B ^ 2 := by
      rcases hp2_dB2 with ⟨c, hc⟩
      rw [hd'] at hc
      have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      refine ⟨c, mul_left_cancel₀ hp0 ?_⟩
      linarith
    have hp_B2 : (p : ℤ) ∣ B ^ 2 := (hp_int.dvd_or_dvd hp_d'B2).resolve_left hnot_p_d'
    have hp_B : (p : ℤ) ∣ B := hp_int.dvd_of_dvd_pow hp_B2
    have hp_2A : (p : ℤ) ∣ 2 * A := by
      rcases hp_X with ⟨c₁, hc₁⟩
      rcases hp_B with ⟨c₂, hc₂⟩
      refine ⟨c₁ - t * c₂, ?_⟩
      rw [hc₂] at hc₁
      linear_combination hc₁
    have hnot_p_2 : ¬ (p : ℤ) ∣ 2 := by
      intro hd2
      have hnat : p ∣ 2 := Int.natCast_dvd_natCast.mp hd2
      have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hnat
      have hge : 2 ≤ p := hp.two_le
      omega
    have hp_A : (p : ℤ) ∣ A := (hp_int.dvd_or_dvd hp_2A).resolve_left hnot_p_2
    exact hnot_both_AB ⟨hp_A, hp_B⟩

end PIntegralityAndRamifiedNorm

section SymplecticBasisOverF

variable {F : Type*} [Field F]

lemma altForm_skew (E : (Fin 4 → F) →ₗ[F] (Fin 4 → F) →ₗ[F] F)
    (halt : ∀ v : Fin 4 → F, E v v = 0) (u v : Fin 4 → F) :
    E u v = -E v u := by
  have h := halt (u + v)
  simp only [map_add, LinearMap.add_apply, halt u, halt v, zero_add, add_zero] at h
  linear_combination h

/-- Orthogonal symplectic quadruple `(e₁, f₁, e₂, f₂)` in `(F⁴, E)` with nonzero pairings
`s = E e₁ f₁ ≠ 0` and `t = E e₂ f₂ ≠ 0`. -/
structure OrthogSympQuadruple (E : (Fin 4 → F) →ₗ[F] (Fin 4 → F) →ₗ[F] F) where
  e₁ : Fin 4 → F
  f₁ : Fin 4 → F
  e₂ : Fin 4 → F
  f₂ : Fin 4 → F
  s_ne : E e₁ f₁ ≠ 0
  t_ne : E e₂ f₂ ≠ 0
  e₁_e₂ : E e₁ e₂ = 0
  e₁_f₂ : E e₁ f₂ = 0
  f₁_e₂ : E f₁ e₂ = 0
  f₁_f₂ : E f₁ f₂ = 0

namespace OrthogSympQuadruple

variable {E : (Fin 4 → F) →ₗ[F] (Fin 4 → F) →ₗ[F] F} (Q : OrthogSympQuadruple E)

/-- The `4` vectors `![e₁, f₁, e₂, f₂]` form an `F`-basis of `Fin 4 → F`. -/
def fBasis (halt : ∀ v : Fin 4 → F, E v v = 0) : Module.Basis (Fin 4) F (Fin 4 → F) := by
  refine basisOfLinearIndependentOfCardEqFinrank (K := F) (V := Fin 4 → F)
    (b := ![Q.e₁, Q.f₁, Q.e₂, Q.f₂]) ?_ (by simp)
  rw [Fintype.linearIndependent_iff]
  intro c hc
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hc
  have he₂_e₁ : E Q.e₂ Q.e₁ = 0 := by rw [altForm_skew E halt, Q.e₁_e₂, neg_zero]
  have hf₂_e₁ : E Q.f₂ Q.e₁ = 0 := by rw [altForm_skew E halt, Q.e₁_f₂, neg_zero]
  have he₂_f₁ : E Q.e₂ Q.f₁ = 0 := by rw [altForm_skew E halt, Q.f₁_e₂, neg_zero]
  have hf₂_f₁ : E Q.f₂ Q.f₁ = 0 := by rw [altForm_skew E halt, Q.f₁_f₂, neg_zero]
  have hf₁_e₁ : E Q.f₁ Q.e₁ = -E Q.e₁ Q.f₁ := altForm_skew E halt Q.f₁ Q.e₁
  have hf₂_e₂ : E Q.f₂ Q.e₂ = -E Q.e₂ Q.f₂ := altForm_skew E halt Q.f₂ Q.e₂
  have h0 : c 0 = 0 := by
    have h := congrArg (fun w => E w Q.f₁) hc
    simp only [map_add, map_smul, map_zero, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.zero_apply, smul_eq_mul, halt Q.f₁, he₂_f₁, hf₂_f₁, mul_zero, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_right Q.s_ne
  have h1 : c 1 = 0 := by
    have h := congrArg (fun w => E w Q.e₁) hc
    simp only [map_add, map_smul, map_zero, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.zero_apply, smul_eq_mul, halt Q.e₁, hf₁_e₁, he₂_e₁, hf₂_e₁, mul_zero,
      add_zero, zero_add] at h
    have : c 1 * E Q.e₁ Q.f₁ = 0 := by linear_combination -h
    exact (mul_eq_zero.mp this).resolve_right Q.s_ne
  have h2 : c 2 = 0 := by
    have h := congrArg (fun w => E w Q.f₂) hc
    simp only [map_add, map_smul, map_zero, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.zero_apply, smul_eq_mul, Q.e₁_f₂, Q.f₁_f₂, halt Q.f₂, mul_zero,
      add_zero, zero_add] at h
    exact (mul_eq_zero.mp h).resolve_right Q.t_ne
  have h3 : c 3 = 0 := by
    have h := congrArg (fun w => E w Q.e₂) hc
    simp only [map_add, map_smul, map_zero, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.zero_apply, smul_eq_mul, Q.e₁_e₂, Q.f₁_e₂, halt Q.e₂, hf₂_e₂, mul_zero,
      add_zero, zero_add] at h
    have : c 3 * E Q.e₂ Q.f₂ = 0 := by linear_combination -h
    exact (mul_eq_zero.mp this).resolve_right Q.t_ne
  intro i
  fin_cases i <;> assumption

lemma fBasis_repr (halt : ∀ v : Fin 4 → F, E v v = 0) (u : Fin 4 → F) :
    (Q.fBasis halt).repr u 0 = (E Q.e₁ Q.f₁)⁻¹ * E u Q.f₁ ∧
    (Q.fBasis halt).repr u 1 = -(E Q.e₁ Q.f₁)⁻¹ * E u Q.e₁ ∧
    (Q.fBasis halt).repr u 2 = (E Q.e₂ Q.f₂)⁻¹ * E u Q.f₂ ∧
    (Q.fBasis halt).repr u 3 = -(E Q.e₂ Q.f₂)⁻¹ * E u Q.e₂ := by
  let bF := Q.fBasis halt
  have hu : u = bF.repr u 0 • Q.e₁ + bF.repr u 1 • Q.f₁ +
      bF.repr u 2 • Q.e₂ + bF.repr u 3 • Q.f₂ := by
    have hs := bF.sum_repr u
    rw [Fin.sum_univ_four] at hs
    have h0 : bF 0 = Q.e₁ := by simp [bF, fBasis]
    have h1 : bF 1 = Q.f₁ := by simp [bF, fBasis]
    have h2 : bF 2 = Q.e₂ := by simp [bF, fBasis]
    have h3 : bF 3 = Q.f₂ := by simp [bF, fBasis]
    rw [h0, h1, h2, h3] at hs
    simpa [add_assoc] using hs.symm
  have he₂_e₁ : E Q.e₂ Q.e₁ = 0 := by rw [altForm_skew E halt, Q.e₁_e₂, neg_zero]
  have hf₂_e₁ : E Q.f₂ Q.e₁ = 0 := by rw [altForm_skew E halt, Q.e₁_f₂, neg_zero]
  have he₂_f₁ : E Q.e₂ Q.f₁ = 0 := by rw [altForm_skew E halt, Q.f₁_e₂, neg_zero]
  have hf₂_f₁ : E Q.f₂ Q.f₁ = 0 := by rw [altForm_skew E halt, Q.f₁_f₂, neg_zero]
  have hf₁_e₁ : E Q.f₁ Q.e₁ = -E Q.e₁ Q.f₁ := altForm_skew E halt Q.f₁ Q.e₁
  have hf₂_e₂ : E Q.f₂ Q.e₂ = -E Q.e₂ Q.f₂ := altForm_skew E halt Q.f₂ Q.e₂
  have hs := Q.s_ne
  have ht := Q.t_ne
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := congrArg (fun w => E w Q.f₁) hu
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      halt Q.f₁, he₂_f₁, hf₂_f₁, mul_zero, add_zero] at h
    change bF.repr u 0 = _
    field_simp [hs]
    linear_combination -h
  · have h := congrArg (fun w => E w Q.e₁) hu
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      halt Q.e₁, hf₁_e₁, he₂_e₁, hf₂_e₁, mul_zero, add_zero, zero_add] at h
    change bF.repr u 1 = _
    field_simp [hs]
    linear_combination h
  · have h := congrArg (fun w => E w Q.f₂) hu
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      Q.e₁_f₂, Q.f₁_f₂, halt Q.f₂, mul_zero, add_zero, zero_add] at h
    change bF.repr u 2 = _
    field_simp [ht]
    linear_combination -h
  · have h := congrArg (fun w => E w Q.e₂) hu
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      Q.e₁_e₂, Q.f₁_e₂, halt Q.e₂, hf₂_e₂, mul_zero, add_zero, zero_add] at h
    change bF.repr u 3 = _
    field_simp [ht]
    linear_combination h

/-- The `8`-vector `ℚ`-basis `![e₁, ω • e₁, f₁, ω • f₁, e₂, ω • e₂, f₂, ω • f₂]` of `Fin 4 → F`. -/
def ratBasis [Algebra ℚ F] (halt : ∀ v : Fin 4 → F, E v v = 0)
    (bQ : Module.Basis (Fin 2) ℚ F) : Module.Basis (Fin 8) ℚ (Fin 4 → F) := by
  let bF := Q.fBasis halt
  let v8 : Fin 8 → (Fin 4 → F) := fun k =>
    (bQ ⟨k.val % 2, Nat.mod_lt _ (by decide)⟩) • bF ⟨k.val / 2, by omega⟩
  have hsmul : ∀ (q : ℚ) (y : F) (w : Fin 4 → F), (q • y) • w = q • (y • w) := by
    intro q y w
    ext j
    simp [Algebra.smul_def, mul_assoc]
  have hdecomp : ∀ u : Fin 4 → F,
      u = ∑ k : Fin 8, (bQ.repr (bF.repr u ⟨k.val / 2, by omega⟩)
        ⟨k.val % 2, Nat.mod_lt _ (by decide)⟩) • v8 k := by
    intro u
    conv_lhs => rw [← bF.sum_repr u]
    rw [Fin.sum_univ_four, Fin.sum_univ_eight]
    have hsub : ∀ r : Fin 4, bF.repr u r • bF r =
        (bQ.repr (bF.repr u r) 0) • (bQ 0 • bF r) +
        (bQ.repr (bF.repr u r) 1) • (bQ 1 • bF r) := by
      intro r
      conv_lhs => rw [← bQ.sum_repr (bF.repr u r)]
      rw [Fin.sum_univ_two, add_smul, hsmul, hsmul]
    rw [hsub 0, hsub 1, hsub 2, hsub 3]
    dsimp [v8]
    abel
  have hli : LinearIndependent ℚ v8 := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_eight] at hc
    dsimp [v8] at hc
    have hF :
        (c 0 • bQ 0 + c 1 • bQ 1) • bF 0 +
        (c 2 • bQ 0 + c 3 • bQ 1) • bF 1 +
        (c 4 • bQ 0 + c 5 • bQ 1) • bF 2 +
        (c 6 • bQ 0 + c 7 • bQ 1) • bF 3 = 0 := by
      simp only [add_smul, hsmul]
      simpa [add_assoc] using hc
    have hlinF := Fintype.linearIndependent_iff.mp bF.linearIndependent
      ![c 0 • bQ 0 + c 1 • bQ 1, c 2 • bQ 0 + c 3 • bQ 1,
        c 4 • bQ 0 + c 5 • bQ 1, c 6 • bQ 0 + c 7 • bQ 1]
      (by simpa [Fin.sum_univ_four, add_assoc] using hF)
    have hpair : ∀ (a b : ℚ), a • bQ 0 + b • bQ 1 = 0 → a = 0 ∧ b = 0 := by
      intro a b hab
      have hl := Fintype.linearIndependent_iff.mp bQ.linearIndependent ![a, b]
        (by simpa [Fin.sum_univ_two] using hab)
      exact ⟨by simpa using hl 0, by simpa using hl 1⟩
    obtain ⟨hc0, hc1⟩ := hpair (c 0) (c 1) (by simpa using hlinF 0)
    obtain ⟨hc2, hc3⟩ := hpair (c 2) (c 3) (by simpa using hlinF 1)
    obtain ⟨hc4, hc5⟩ := hpair (c 4) (c 5) (by simpa using hlinF 2)
    obtain ⟨hc6, hc7⟩ := hpair (c 6) (c 7) (by simpa using hlinF 3)
    intro k
    fin_cases k <;> assumption
  have hspan : ⊤ ≤ Submodule.span ℚ (Set.range v8) := by
    intro u _
    rw [hdecomp u]
    exact Submodule.sum_mem _ (fun k _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))
  exact Module.Basis.mk hli hspan

lemma ratBasis_apply [Algebra ℚ F] (halt : ∀ v : Fin 4 → F, E v v = 0)
    (bQ : Module.Basis (Fin 2) ℚ F) (k : Fin 8) :
    Q.ratBasis halt bQ k =
      (bQ ⟨k.val % 2, Nat.mod_lt _ (by decide)⟩) •
        (Q.fBasis halt) ⟨k.val / 2, by omega⟩ := by
  simp [ratBasis]

lemma ratBasis_repr [Algebra ℚ F] (halt : ∀ v : Fin 4 → F, E v v = 0)
    (bQ : Module.Basis (Fin 2) ℚ F) (u : Fin 4 → F) (k : Fin 8) :
    (Q.ratBasis halt bQ).repr u k =
      bQ.repr ((Q.fBasis halt).repr u ⟨k.val / 2, by omega⟩)
        ⟨k.val % 2, Nat.mod_lt _ (by decide)⟩ := by
  let b8 := Q.ratBasis halt bQ
  let bF := Q.fBasis halt
  let coeff : Fin 8 → ℚ := fun m =>
    bQ.repr (bF.repr u ⟨m.val / 2, by omega⟩) ⟨m.val % 2, Nat.mod_lt _ (by decide)⟩
  have hsmul : ∀ (q : ℚ) (y : F) (w : Fin 4 → F), (q • y) • w = q • (y • w) := by
    intro q y w
    ext j
    simp [Algebra.smul_def, mul_assoc]
  have hu : u = ∑ m : Fin 8, coeff m • b8 m := by
    conv_lhs => rw [← bF.sum_repr u]
    rw [Fin.sum_univ_four, Fin.sum_univ_eight]
    have hsub : ∀ r : Fin 4, bF.repr u r • bF r =
        (bQ.repr (bF.repr u r) 0) • (bQ 0 • bF r) +
        (bQ.repr (bF.repr u r) 1) • (bQ 1 • bF r) := by
      intro r
      conv_lhs => rw [← bQ.sum_repr (bF.repr u r)]
      rw [Fin.sum_univ_two, add_smul, hsmul, hsmul]
    rw [hsub 0, hsub 1, hsub 2, hsub 3]
    simp only [b8, ratBasis_apply, coeff]
    abel
  change b8.repr u k = coeff k
  conv_lhs => rw [hu]
  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply,
    Pi.smul_apply, b8.repr_self, Finsupp.single_apply, smul_eq_mul]
  simp

end OrthogSympQuadruple

/-- Every nondegenerate alternating form `E` on `F⁴` admits a unit orthogonal symplectic quadruple
(`E e₁ f₁ = 1`, `E e₂ f₂ = 1`). -/
lemma exists_unit_symp_quadruple
    (E : (Fin 4 → F) →ₗ[F] (Fin 4 → F) →ₗ[F] F)
    (halt : ∀ v : Fin 4 → F, E v v = 0)
    (hnondeg : ∀ u : Fin 4 → F, (∀ v : Fin 4 → F, E u v = 0) → u = 0) :
    ∃ Q : OrthogSympQuadruple E, E Q.e₁ Q.f₁ = 1 ∧ E Q.e₂ Q.f₂ = 1 := by
  let e₁ : Fin 4 → F := Pi.single 0 1
  have he₁0 : e₁ ≠ 0 := by
    intro h
    have : e₁ 0 = 0 := congrFun h 0
    simp [e₁] at this
  have hex₁ : ∃ v : Fin 4 → F, E e₁ v ≠ 0 := by
    by_contra hall
    push Not at hall
    exact he₁0 (hnondeg e₁ hall)
  obtain ⟨v₁, hv₁⟩ := hex₁
  let f₁ : Fin 4 → F := (E e₁ v₁)⁻¹ • v₁
  have hef₁ : E e₁ f₁ = 1 := by
    dsimp [f₁]
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hv₁]
  have hfe₁ : E f₁ e₁ = -1 := by rw [altForm_skew E halt, hef₁]
  let projB : (Fin 4 → F) → (Fin 4 → F) := fun w => w - (E w f₁) • e₁ + (E w e₁) • f₁
  have hproj_e₁ : ∀ w, E (projB w) e₁ = 0 := by
    intro w
    dsimp [projB]
    simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul, halt e₁, hfe₁]
    ring
  have hproj_f₁ : ∀ w, E (projB w) f₁ = 0 := by
    intro w
    dsimp [projB]
    simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul, hef₁, halt f₁]
    ring
  have hex₂ : ∃ w : Fin 4 → F, projB w ≠ 0 := by
    by_contra hall
    push Not at hall
    have hspan2 : (⊤ : Submodule F (Fin 4 → F)) ≤ Submodule.span F (Set.range ![e₁, f₁]) := by
      intro w _
      have hw : w = (E w f₁) • e₁ + (-E w e₁) • f₁ := by
        have h0 := hall w
        dsimp [projB] at h0
        ext j
        have hj := congrFun h0 j
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hj ⊢
        linear_combination hj
      rw [hw]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    have hfr_le : Module.finrank F (Fin 4 → F) ≤ Fintype.card (Fin 2) :=
      finrank_le_of_span_eq_top (top_unique hspan2)
    simp at hfr_le
  obtain ⟨w₀, hw₀⟩ := hex₂
  let e₂ : Fin 4 → F := projB w₀
  have hex_v₂ : ∃ v : Fin 4 → F, E e₂ v ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hw₀ (hnondeg e₂ hall)
  obtain ⟨v₂, hv₂⟩ := hex_v₂
  let v₂' : Fin 4 → F := projB v₂
  have he₁_e₂ : E e₁ e₂ = 0 := by
    rw [altForm_skew E halt, hproj_e₁ w₀, neg_zero]
  have hf₁_e₂ : E f₁ e₂ = 0 := by
    rw [altForm_skew E halt, hproj_f₁ w₀, neg_zero]
  have he₂_v₂' : E e₂ v₂' = E e₂ v₂ := by
    dsimp [v₂', projB]
    have h1 : E e₂ e₁ = 0 := hproj_e₁ w₀
    have h2 : E e₂ f₁ = 0 := hproj_f₁ w₀
    simp [map_add, map_sub, map_smul, h1, h2]
  have hv₂' : E e₂ v₂' ≠ 0 := by rwa [he₂_v₂']
  let f₂ : Fin 4 → F := (E e₂ v₂')⁻¹ • v₂'
  have hef₂ : E e₂ f₂ = 1 := by
    dsimp [f₂]
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hv₂']
  have he₁_f₂ : E e₁ f₂ = 0 := by
    dsimp [f₂]
    rw [map_smul, smul_eq_mul, altForm_skew E halt e₁ v₂']
    have hv1 : E v₂' e₁ = 0 := hproj_e₁ v₂
    rw [hv1, neg_zero, mul_zero]
  have hf₁_f₂ : E f₁ f₂ = 0 := by
    dsimp [f₂]
    rw [map_smul, smul_eq_mul, altForm_skew E halt f₁ v₂']
    have hv2 : E v₂' f₁ = 0 := hproj_f₁ v₂
    rw [hv2, neg_zero, mul_zero]
  exact ⟨⟨e₁, f₁, e₂, f₂, by rw [hef₁]; exact one_ne_zero, by rw [hef₂]; exact one_ne_zero,
    he₁_e₂, he₁_f₂, hf₁_e₂, hf₁_f₂⟩, hef₁, hef₂⟩

end SymplecticBasisOverF

end TruthMines.Results.RMQuarticDivisibility
