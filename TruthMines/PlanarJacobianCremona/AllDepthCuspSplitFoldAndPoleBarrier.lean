import TruthMines.PlanarJacobianCremona.AllDepthRepeatedPoleAndPowerDescent

/-!
# All-Depth Cusp Split-Fold Critical Factorization & Modular Pole-Order Barrier

This module develops the **unconditional all-depth split-fold obstruction** for coprime
cusp/monomial curves `(w ^ a, w ^ b)` (`1 ≤ a < b`, `Nat.Coprime a b`) of **arbitrary degree**
(including all `b ≥ 5`, strictly beyond Orevkov's degree-3 and Domrina's degree-4 topological
results over `ℂ`) under **arbitrary-depth** two-sided plane Cremona compositions
`F = Ψ ∘ T_{a,b} ∘ Φ` (`Φ, Ψ ∈ Cr₂(K)`) over any characteristic-zero field `[Field K] [CharZero K]`.

## Main Results

1. **Exact Cusp Split-Fold Critical-Value Factorization (`cuspSplitFoldPoly_derivative_eq`,
   `cuspSplitFoldPoly_sub_critical_sq_dvd`)**:
   For every `1 ≤ a < b`, `P_{a,b}(X) = X ^ (b - a) * (b - (b - a) X) ^ a` satisfies
   `P'_{a,b}(X) = b (b - a) X ^ (b - a - 1) (b - (b - a) X) ^ (a - 1) (1 - X)` and
   `(X - 1) ^ 2 ∣ P_{a,b}(X) - a ^ a`.
2. **All-Depth Cusp Modular Pole-Order & Origin-Order Obstructions** (**zero** hypotheses on
   `numJac` or `M`):
   - `cusp_allDepth_common_pole_R1_modular_obstruction`: for every irreducible `P ∣ M` with
     `P ∣ R₁` (exact multiplicities `m = v_P(M) ≥ 1`, `r = v_P(R₁) ≥ 1`), either
     `(b - a) * m ≤ b * r ∧ b ∣ m`, or `(b - a) * m > b * r ∧ ((b - a) ∣ r ∨ a ∣ (m - r))`.
   - `cusp_allDepth_common_pole_R1_min_order_lower_bound`: consequently, every irreducible `P`
     dividing both `M` and `R₁` must satisfy `P ^ (min a (b - a) + 1) ∣ M`.
   - `cusp_allDepth_common_R1_R2_modular_obstruction`: dually, for every irreducible `P`
     dividing both `R₁` and `R₂` (`¬ P ∣ M`, exact multiplicities `r = v_P(R₁) ≥ 1`,
     `s = v_P(R₂) ≥ 1`), either `a * s ≤ b * r ∧ b ∣ s`, or
     `a * s > b * r ∧ (a ∣ r ∨ (b - a) ∣ (s - r))`.
3. **Headline All-Depth Arbitrary-Degree Cusp Exclusion Without `IsRelPrime M R₁`**
   (`not_isPlanarKellerPair_of_arbitrary_twoSided_cremona_cusp_boundedPoleOrder`):
   For every coprime cusp curve `(w ^ a, w ^ b)` (`2 ≤ a`, `a + 2 ≤ b`, hence `b ≥ 5`),
   every `[Field K] [CharZero K]`, and every arbitrary-depth `(Φ, Ψ) ∈ Cr₂(K) × Cr₂(K)` whose
   reduced primitive inverse `(R₁ / M, R₂ / M)` satisfies `numJac M R₁ R₂ ∣ S_fin * M ^ N`
   (`Squarefree S_fin`) and has no common `(M, R₁)` pole factor of multiplicity `≥ min a (b - a) + 1`
   over `AlgebraicClosure K`, `F = Ψ ∘ T_{a,b} ∘ Φ` is **never** a planar Keller pair.
4. **Concrete Multi-Stage Separation Witness (`doublePoleCommonR1Cremona_witness`)**:
   An explicit 2-stage Cremona map `Ψ⁻¹(u₁, u₂) = (u₁ u₂ + 1, u₁ + 1 / (u₁ u₂ + 1)²)`, with
   `M = (u₁ u₂ + 1)²`, `R₁ = (u₁ u₂ + 1)³`, `R₂ = u₁ (u₁ u₂ + 1)² + 1`, and
   `numJac = -u₁ (u₁ u₂ + 1)⁶`. This satisfies `¬ Squarefree M`, `¬ Squarefree numJac`,
   `∀ N, ¬ (numJac ∣ M ^ N)`, and `M ∣ R₁` (strictly outside all `Squarefree numJac` and
   `IsRelPrime M_rep R₁` theorems), yet is unconditionally excluded across all coprime cusp
   curves `(w ^ a, w ^ b)` (`2 ≤ a`, `a + 2 ≤ b`) and all `Φ ∈ Cr₂(K)`.
-/

open MvPolynomial TruthMines.JacobianConjecture

namespace TruthMines.PlanarJacobianCremona

noncomputable section

/-! ### 1. Exact Derivative and Critical-Value Factorization of `cuspSplitFoldPoly` -/

/-- Exact derivative formula for the cusp split-fold polynomial
`P_{a,b}(X) = X ^ (b - a) * (b - (b - a) X) ^ a`. -/
theorem cuspSplitFoldPoly_derivative_eq {K : Type*} [Field K] [CharZero K]
    {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) :
    (cuspSplitFoldPoly (K := K) a b).derivative =
      Polynomial.C ((b : K) * ((b - a : ℕ) : K)) *
        Polynomial.X ^ (b - a - 1) *
        (Polynomial.C (b : K) - Polynomial.C ((b - a : ℕ) : K) * Polynomial.X) ^ (a - 1) *
        (1 - Polynomial.X) := by
  unfold cuspSplitFoldPoly
  set Q : Polynomial K := Polynomial.C (b : K) - Polynomial.C ((b - a : ℕ) : K) * Polynomial.X
  have hQ' : Q.derivative = -Polynomial.C ((b - a : ℕ) : K) := by
    dsimp [Q]
    simp [Polynomial.derivative_sub, Polynomial.derivative_mul]
  have hpow1 : (Polynomial.X ^ (b - a) : Polynomial K).derivative =
      Polynomial.C ((b - a : ℕ) : K) * Polynomial.X ^ (b - a - 1) := by
    rw [Polynomial.derivative_pow, Polynomial.derivative_X, mul_one, Polynomial.C_eq_natCast]
  have hpow2 : (Q ^ a).derivative =
      Polynomial.C (a : K) * Q ^ (a - 1) * (-Polynomial.C ((b - a : ℕ) : K)) := by
    rw [Polynomial.derivative_pow, hQ', Polynomial.C_eq_natCast]
  rw [Polynomial.derivative_mul, hpow1, hpow2]
  have hQ_eq : Q ^ a = Q ^ (a - 1) * Q := by
    rw [← pow_succ, Nat.sub_add_cancel ha]
  have hX_eq : (Polynomial.X : Polynomial K) ^ (b - a) =
      Polynomial.X ^ (b - a - 1) * Polynomial.X := by
    rw [← pow_succ, Nat.sub_add_cancel (Nat.sub_pos_of_lt hab)]
  have hcast : (b : K) - ((b - a : ℕ) : K) = (a : K) := by
    rw [Nat.cast_sub (le_of_lt hab)]; ring
  rw [hQ_eq, hX_eq]
  dsimp [Q]
  rw [map_mul]
  have hCsub : Polynomial.C ((b - a : ℕ) : K) = Polynomial.C (b : K) - Polynomial.C (a : K) := by
    rw [← map_sub, Nat.cast_sub (le_of_lt hab)]
  rw [hCsub]
  ring

/-- The critical value at `X = 1` of `cuspSplitFoldPoly a b` is `a ^ a`. -/
theorem cuspSplitFoldPoly_eval_one {K : Type*} [Field K] [CharZero K]
    {a b : ℕ} (hab : a ≤ b) :
    (cuspSplitFoldPoly (K := K) a b).eval 1 = (a : K) ^ a := by
  unfold cuspSplitFoldPoly
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_C, Polynomial.eval_X, one_pow, one_mul, mul_one]
  rw [Nat.cast_sub hab]
  ring

/-- The derivative of `cuspSplitFoldPoly a b` vanishes at `X = 1`. -/
theorem cuspSplitFoldPoly_derivative_eval_one {K : Type*} [Field K] [CharZero K]
    {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) :
    (cuspSplitFoldPoly (K := K) a b).derivative.eval 1 = 0 := by
  rw [cuspSplitFoldPoly_derivative_eq ha hab]
  simp

/-- `(X - 1) ^ 2` divides `cuspSplitFoldPoly a b - a ^ a` for every `1 ≤ a < b`. -/
theorem cuspSplitFoldPoly_sub_critical_sq_dvd {K : Type*} [Field K] [CharZero K]
    {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) :
    (Polynomial.X - 1) ^ 2 ∣
      cuspSplitFoldPoly (K := K) a b - Polynomial.C ((a : K) ^ a) := by
  set P := cuspSplitFoldPoly (K := K) a b - Polynomial.C ((a : K) ^ a)
  have hP1 : P.eval 1 = 0 := by
    dsimp [P]
    rw [Polynomial.eval_sub, Polynomial.eval_C, cuspSplitFoldPoly_eval_one (le_of_lt hab), sub_self]
  have hd1 : Polynomial.X - Polynomial.C (1 : K) ∣ P := Polynomial.dvd_iff_isRoot.mpr hP1
  rw [map_one] at hd1
  rcases hd1 with ⟨Q, hQ⟩
  have hP'1 : P.derivative.eval 1 = 0 := by
    dsimp [P]
    rw [Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero,
      cuspSplitFoldPoly_derivative_eval_one ha hab]
  have hQ1 : Q.eval 1 = 0 := by
    have hder : P.derivative = Q + (Polynomial.X - 1) * Q.derivative := by
      rw [hQ, Polynomial.derivative_mul]
      simp [Polynomial.derivative_sub]
    have hev := congrArg (Polynomial.eval (1 : K)) hder
    simp only [hP'1, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_one, sub_self, zero_mul, add_zero] at hev
    exact hev.symm
  have hd2 : Polynomial.X - Polynomial.C (1 : K) ∣ Q := Polynomial.dvd_iff_isRoot.mpr hQ1
  rw [map_one] at hd2
  rcases hd2 with ⟨R, hR⟩
  exact ⟨R, by rw [hQ, hR, sq]; ring⟩

/-! ### 2. Exact Prime-Power Factorization Helpers and Cusp Sweep Well-Posedness -/

/-- Every nonzero polynomial `A` in `K[x, y]` factors as `A = P ^ k * A'` with `¬ P ∣ A'` for any
irreducible `P`. -/
theorem exists_exact_pow_dvd_of_irreducible {K : Type*} [Field K]
    {P A : MvPolynomial (Fin 2) K} (hP : Irreducible P) (hA : A ≠ 0) :
    ∃ (k : ℕ) (A' : MvPolynomial (Fin 2) K), A = P ^ k * A' ∧ ¬ (P ∣ A') := by
  have hP_deg : 1 ≤ P.totalDegree := by
    by_contra h0
    have hd0 : P.totalDegree = 0 := by omega
    have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hd0
    have hc : P.coeff 0 ≠ 0 := fun hc0 => hP.ne_zero (by rw [hC, hc0, map_zero])
    exact hP.not_isUnit (hC ▸ (Ne.isUnit hc).map MvPolynomial.C)
  suffices ∀ n : ℕ, ∀ B : MvPolynomial (Fin 2) K, B ≠ 0 → B.totalDegree ≤ n →
      ∃ (k : ℕ) (B' : MvPolynomial (Fin 2) K), B = P ^ k * B' ∧ ¬ (P ∣ B') from
    this A.totalDegree A hA le_rfl
  intro n
  induction n with
  | zero =>
    intro B hB hdeg
    refine ⟨0, B, by simp, fun hd => ?_⟩
    rcases hd with ⟨Q, hQ⟩
    have hQ_ne : Q ≠ 0 := fun h0 => hB (by rw [hQ, h0, mul_zero])
    have hmul := MvPolynomial.totalDegree_mul_of_isDomain hP.ne_zero hQ_ne
    rw [← hQ] at hmul
    omega
  | succ n ih =>
    intro B hB hdeg
    by_cases hd : P ∣ B
    · rcases hd with ⟨Q, hQ⟩
      have hQ_ne : Q ≠ 0 := fun h0 => hB (by rw [hQ, h0, mul_zero])
      have hmul := MvPolynomial.totalDegree_mul_of_isDomain hP.ne_zero hQ_ne
      rw [← hQ] at hmul
      obtain ⟨k, B', hQB', hnB'⟩ := ih Q hQ_ne (by omega)
      refine ⟨k + 1, B', ?_, hnB'⟩
      rw [hQ, hQB', pow_succ']; ring
    · exact ⟨0, B, by simp, hd⟩

/-- Exact prime-power factorizations multiply by adding exponents. -/
private theorem exact_pow_mul {K : Type*} [Field K]
    {π A B A' B' : MvPolynomial (Fin 2) K} {k₁ k₂ : ℕ}
    (hπ : Irreducible π)
    (hA : A = π ^ k₁ * A') (hnA : ¬ (π ∣ A'))
    (hB : B = π ^ k₂ * B') (hnB : ¬ (π ∣ B')) :
    A * B = π ^ (k₁ + k₂) * (A' * B') ∧ ¬ (π ∣ A' * B') := by
  refine ⟨?_, ?_⟩
  · rw [hA, hB, pow_add]; ring
  · intro h
    rcases hπ.prime.dvd_or_dvd h with h1 | h2
    · exact hnA h1
    · exact hnB h2

/-- Exact prime-power factorizations raise to a power `n` by multiplying the exponent by `n`. -/
private theorem exact_pow_pow {K : Type*} [Field K]
    {π A A' : MvPolynomial (Fin 2) K} {k : ℕ}
    (hπ : Irreducible π) (hA : A = π ^ k * A') (hnA : ¬ (π ∣ A')) (n : ℕ) :
    A ^ n = π ^ (k * n) * A' ^ n ∧ ¬ (π ∣ A' ^ n) := by
  refine ⟨?_, ?_⟩
  · rw [hA, mul_pow, ← pow_mul]
  · intro h
    exact hnA (hπ.prime.dvd_of_dvd_pow h)

/-- Uniqueness of the exponent in an exact prime-power factorization. -/
private theorem exact_pow_unique {K : Type*} [Field K]
    {π A' B' : MvPolynomial (Fin 2) K} {k₁ k₂ : ℕ}
    (hπ : Irreducible π)
    (heq : π ^ k₁ * A' = π ^ k₂ * B')
    (hnA : ¬ (π ∣ A')) (hnB : ¬ (π ∣ B')) : k₁ = k₂ := by
  have hle : ∀ {m n : ℕ} {X Y : MvPolynomial (Fin 2) K},
      π ^ m * X = π ^ n * Y → ¬ (π ∣ X) → n ≤ m := by
    intro m n X Y hXY hnX
    by_contra hgt
    have hmn : m < n := Nat.lt_of_not_ge hgt
    have hdiff : n = m + (n - m) := (Nat.add_sub_of_le (le_of_lt hmn)).symm
    have h1 : π ^ m * X = π ^ m * (π ^ (n - m) * Y) := by
      rw [hXY, ← mul_assoc, ← pow_add, ← hdiff]
    have h2 : X = π ^ (n - m) * Y := mul_left_cancel₀ (pow_ne_zero m hπ.ne_zero) h1
    have hpos : 1 ≤ n - m := Nat.sub_pos_of_lt hmn
    have hπX : π ∣ X := by
      rw [h2]
      exact dvd_mul_of_dvd_left (dvd_pow_self π (by omega)) Y
    exact hnX hπX
  exact le_antisymm (hle heq.symm hnB) (hle heq hnA)

/-- For a Keller pair `(F₁, F₂)` and irreducible `π ∣ P(F₁, F₂)`, pulling back an exact
`P`-power factorization `A = P ^ k * A'` (`¬ P ∣ A'`) gives an exact `π`-power factorization of
`A(F₁, F₂)` with the **exact same exponent** `k`. -/
private theorem exact_pow_of_aeval_eq {K : Type*} [Field K] [CharZero K]
    {F₁ F₂ P π A A' : MvPolynomial (Fin 2) K} {k : ℕ}
    (hK : IsPlanarKellerPair F₁ F₂) (hP : Irreducible P) (hπ : Irreducible π)
    (hπ_P : π ∣ MvPolynomial.aeval ![F₁, F₂] P)
    (hA : A = P ^ k * A') (hnA : ¬ (P ∣ A')) :
    ∃ B' : MvPolynomial (Fin 2) K,
      MvPolynomial.aeval ![F₁, F₂] A = π ^ k * B' ∧ ¬ (π ∣ B') := by
  have hπk : π ^ k ∣ MvPolynomial.aeval ![F₁, F₂] A :=
    (pow_dvd_aeval_iff_pow_dvd_of_irreducible_of_isPlanarKellerPair hK hP hπ hπ_P A k).mpr
      ⟨A', hA⟩
  rcases hπk with ⟨B', hB'⟩
  refine ⟨B', hB', ?_⟩
  rintro ⟨B'', rfl⟩
  have hπk1 : π ^ (k + 1) ∣ MvPolynomial.aeval ![F₁, F₂] A :=
    ⟨B'', by rw [hB', pow_succ']; ring⟩
  have hPk1 : P ^ (k + 1) ∣ A :=
    (pow_dvd_aeval_iff_pow_dvd_of_irreducible_of_isPlanarKellerPair hK hP hπ hπ_P A (k + 1)).mp
      hπk1
  rcases hPk1 with ⟨C, hC⟩
  have hPA' : P ∣ A' := by
    refine ⟨C, mul_left_cancel₀ (pow_ne_zero k hP.ne_zero) ?_⟩
    calc P ^ k * A' = A := hA.symm
      _ = P ^ (k + 1) * C := hC
      _ = P ^ k * (P * C) := by rw [pow_succ']; ring
  exact hnA hPA'

/-- Non-collinearity of the cusp/monomial curve `(w ^ a, w ^ b)` for `1 ≤ a < b`. -/
theorem cusp_curve_wronskian_ne {K : Type*} [Field K] [CharZero K]
    {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) :
    (Polynomial.X ^ a : Polynomial K).derivative *
        (Polynomial.X ^ b : Polynomial K).derivative.derivative ≠
      (Polynomial.X ^ b : Polynomial K).derivative *
        (Polynomial.X ^ a : Polynomial K).derivative.derivative := by
  intro heq
  have h1 : ((Polynomial.X ^ a : Polynomial K).derivative *
      (Polynomial.X ^ b : Polynomial K).derivative.derivative).eval 1 =
      (a : K) * (b : K) * ((b - 1 : ℕ) : K) := by
    simp [Polynomial.derivative_pow]
    ring
  have h2 : ((Polynomial.X ^ b : Polynomial K).derivative *
      (Polynomial.X ^ a : Polynomial K).derivative.derivative).eval 1 =
      (b : K) * (a : K) * ((a - 1 : ℕ) : K) := by
    simp [Polynomial.derivative_pow]
    ring
  have hev := congrArg (Polynomial.eval (1 : K)) heq
  rw [h1, h2] at hev
  have haK : (a : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hbK : (b : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsub : ((b - 1 : ℕ) : K) = ((a - 1 : ℕ) : K) := by
    apply mul_left_cancel₀ (mul_ne_zero haK hbK)
    linear_combination hev
  have hnat : b - 1 = a - 1 := Nat.cast_injective hsub
  omega

/-- Parallelism identity `p' * v = q' * u` for the cusp/monomial curve `(w ^ a, w ^ b)` with
`u = a` and `v = b * w ^ (b - a)`. -/
theorem cusp_curve_parallel {K : Type*} [Field K]
    {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) :
    (Polynomial.X ^ a : Polynomial K).derivative *
        (Polynomial.C (b : K) * Polynomial.X ^ (b - a)) =
      (Polynomial.X ^ b : Polynomial K).derivative * Polynomial.C (a : K) := by
  simp only [Polynomial.derivative_pow, Polynomial.derivative_X, mul_one]
  have hexp : (a - 1) + (b - a) = b - 1 := by omega
  calc (a : Polynomial K) * Polynomial.X ^ (a - 1) *
        (Polynomial.C (b : K) * Polynomial.X ^ (b - a))
      = Polynomial.C (b : K) * (a : Polynomial K) *
          (Polynomial.X ^ (a - 1) * Polynomial.X ^ (b - a)) := by ring
    _ = Polynomial.C (b : K) * (a : Polynomial K) * Polynomial.X ^ (b - 1) := by
        rw [← pow_add, hexp]
    _ = (b : Polynomial K) * Polynomial.X ^ (b - 1) * Polynomial.C (a : K) := by
        rw [Polynomial.C_eq_natCast, Polynomial.C_eq_natCast]; ring

/-! ### 3. All-Depth Cusp Valuation Balance & Modular Pole-Order / Origin-Order Obstructions -/

/-- **All-Depth Cusp Valuation Balance Law** (**zero** hypotheses on `numJac` or `M`):
for any `[Field L] [CharZero L]`, any `1 ≤ a < b`, any arbitrary-depth two-sided Cremona pair
`(φ, Ψ) ∈ Cr₂(L) × Cr₂(L)` with inverse `(R₁ / M, R₂ / M)` (`M ≠ 0`), if `F = Ψ ∘ T_{a,b} ∘ φ`
is a planar Keller pair, then for **every** irreducible `P ∈ L[u₁, u₂]` with exact multiplicities
`m = v_P(M)`, `r = v_P(R₁)`, `s = v_P(R₂)`, there exist `e_p, e_l, e_q : ℕ` (at most one nonzero)
satisfying `(b - a) * e_p + a * e_l + b * r = a * s + (b - a) * m + b * e_q`. -/
theorem cusp_allDepth_valuation_balance
    {L : Type*} [Field L] [CharZero L]
    {a b : ℕ} (ha : 1 ≤ a) (hab : a < b)
    (φ Ψ : FractionRing (MvPolynomial (Fin 2) L) ≃ₐ[L] FractionRing (MvPolynomial (Fin 2) L))
    {M R₁ R₂ F₁ F₂ P M' R₁' R₂' : MvPolynomial (Fin 2) L} {m r s : ℕ}
    (_hM : M ≠ 0)
    (hΨ0 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 0)) =
      algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) R₁ /
        algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) M)
    (hΨ1 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 1)) =
      algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) R₂ /
        algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) M)
    (hF₁ : algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) F₁ =
      φ (sweepFieldEmbedding (cusp_curve_wronskian_ne (K := L) ha hab)
        (cusp_curve_parallel (K := L) ha hab)
        (by exact fun h0 => (Nat.cast_ne_zero.mpr (by omega) : (a : L) ≠ 0) (Polynomial.C_eq_zero.mp h0))
        (Ψ (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 0)))))
    (hF₂ : algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) F₂ =
      φ (sweepFieldEmbedding (cusp_curve_wronskian_ne (K := L) ha hab)
        (cusp_curve_parallel (K := L) ha hab)
        (by exact fun h0 => (Nat.cast_ne_zero.mpr (by omega) : (a : L) ≠ 0) (Polynomial.C_eq_zero.mp h0))
        (Ψ (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 1)))))
    (hK : IsPlanarKellerPair F₁ F₂)
    (hP_irr : Irreducible P)
    (hM_fac : M = P ^ m * M') (hnM' : ¬ (P ∣ M'))
    (hR₁_fac : R₁ = P ^ r * R₁') (hnR₁' : ¬ (P ∣ R₁'))
    (hR₂_fac : R₂ = P ^ s * R₂') (hnR₂' : ¬ (P ∣ R₂')) :
    ∃ e_p e_l e_q : ℕ,
      (e_p = 0 ∨ e_l = 0) ∧ (e_p = 0 ∨ e_q = 0) ∧ (e_l = 0 ∨ e_q = 0) ∧
      (b - a) * e_p + a * e_l + b * r = a * s + (b - a) * m + b * e_q := by
  let am := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 2) L)
    (FractionRing (MvPolynomial (Fin 2) L))
  have hu_ne : (Polynomial.C (a : L) : Polynomial L) ≠ 0 :=
    fun h0 => (Nat.cast_ne_zero.mpr (by omega) : (a : L) ≠ 0) (Polynomial.C_eq_zero.mp h0)
  let emb := sweepFieldEmbedding (cusp_curve_wronskian_ne (K := L) ha hab)
    (cusp_curve_parallel (K := L) ha hab) hu_ne
  let γ := φ (am (X 0))
  let w := φ (am (X 1))
  let T₁ := φ (emb (am (X 0)))
  let T₂ := φ (emb (am (X 1)))
  have hamC : ∀ c : L, am (MvPolynomial.C c) = algebraMap L (FractionRing (MvPolynomial (Fin 2) L)) c :=
    fun c => (IsScalarTower.algebraMap_apply L (MvPolynomial (Fin 2) L)
      (FractionRing (MvPolynomial (Fin 2) L)) c).symm
  have hφC : ∀ c : L, φ (am (MvPolynomial.C c)) = algebraMap L (FractionRing (MvPolynomial (Fin 2) L)) c :=
    fun c => by rw [hamC, AlgEquiv.commutes]
  have hT₁_eq : T₁ = w ^ a + algebraMap L _ (a : L) * γ := by
    dsimp only [T₁, emb, w, γ]
    rw [sweepFieldEmbedding_algebraMap]
    simp only [sweepT₁, Polynomial.aeval_X, Polynomial.aeval_C, map_add, map_mul, map_pow,
      MvPolynomial.aeval_X, Matrix.cons_val_zero]
    change φ (am (X 1)) ^ a + φ (am (X 0)) * φ (am (MvPolynomial.C (a : L))) = _
    rw [hφC]; ring
  have hT₂_eq : T₂ = w ^ b + algebraMap L _ (b : L) * γ * w ^ (b - a) := by
    dsimp only [T₂, emb, w, γ]
    rw [sweepFieldEmbedding_algebraMap]
    simp only [sweepT₂, Polynomial.aeval_X, Polynomial.aeval_C, map_add, map_mul, map_pow,
      MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero]
    change φ (am (X 1)) ^ b + φ (am (X 0)) * (φ (am (MvPolynomial.C (b : L))) * φ (am (X 1)) ^ (b - a)) = _
    rw [hφC]; ring
  have hT₁_ne : T₁ ≠ 0 := by
    intro h0
    have h1 : am (X 0) = 0 := emb.injective (φ.injective (by rw [map_zero, map_zero]; exact h0))
    exact MvPolynomial.X_ne_zero (0 : Fin 2) (hinj (h1.trans (map_zero am).symm))
  have hT₂_ne : T₂ ≠ 0 := by
    intro h0
    have h1 : am (X 1) = 0 := emb.injective (φ.injective (by rw [map_zero, map_zero]; exact h0))
    exact MvPolynomial.X_ne_zero (1 : Fin 2) (hinj (h1.trans (map_zero am).symm))
  have haeval : ∀ Q : MvPolynomial (Fin 2) L,
      φ (emb (Ψ (am Q))) = am (MvPolynomial.aeval ![F₁, F₂] Q) := by
    intro Q
    have hcomp : ((φ.toAlgHom.comp emb).comp Ψ.toAlgHom).comp
        (IsScalarTower.toAlgHom L (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))) =
        (IsScalarTower.toAlgHom L (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))).comp
          (MvPolynomial.aeval ![F₁, F₂]) := by
      apply MvPolynomial.algHom_ext
      intro i; fin_cases i
      · simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', MvPolynomial.aeval_X]
        exact hF₁.symm
      · simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', MvPolynomial.aeval_X]
        exact hF₂.symm
    exact AlgHom.congr_fun hcomp Q
  have hT₁_pull : T₁ = am (MvPolynomial.aeval ![F₁, F₂] R₁) / am (MvPolynomial.aeval ![F₁, F₂] M) := by
    have h1 : T₁ = φ (emb (Ψ (Ψ.symm (am (X 0))))) := by
      dsimp only [T₁]; rw [AlgEquiv.apply_symm_apply]
    rw [h1, hΨ0, map_div₀, map_div₀, map_div₀]
    exact congrArg₂ (· / ·) (haeval R₁) (haeval M)
  have hT₂_pull : T₂ = am (MvPolynomial.aeval ![F₁, F₂] R₂) / am (MvPolynomial.aeval ![F₁, F₂] M) := by
    have h1 : T₂ = φ (emb (Ψ (Ψ.symm (am (X 1))))) := by
      dsimp only [T₂]; rw [AlgEquiv.apply_symm_apply]
    rw [h1, hΨ1, map_div₀, map_div₀, map_div₀]
    exact congrArg₂ (· / ·) (haeval R₂) (haeval M)
  have hMF_ne : MvPolynomial.aeval ![F₁, F₂] M ≠ 0 := by
    intro h0; rw [h0, map_zero, div_zero] at hT₁_pull; exact hT₁_ne hT₁_pull
  have hR₁F_ne : MvPolynomial.aeval ![F₁, F₂] R₁ ≠ 0 := by
    intro h0; rw [h0, map_zero, zero_div] at hT₁_pull; exact hT₁_ne hT₁_pull
  have hR₂F_ne : MvPolynomial.aeval ![F₁, F₂] R₂ ≠ 0 := by
    intro h0; rw [h0, map_zero, zero_div] at hT₂_pull; exact hT₂_ne hT₂_pull
  obtain ⟨p_S, q_S, hq_S, hrel_pq, hS_eq⟩ := exists_relPrime_div_rep (w ^ a / T₁)
  have hfold := cuspSplitFoldPoly_aeval_eq (F := FractionRing (MvPolynomial (Fin 2) L)) (K := L)
    (le_of_lt hab) (γ := γ) (w := w) (by rwa [← hT₁_eq])
  rw [← hT₁_eq, ← hT₂_eq, hS_eq] at hfold
  let lin_S : MvPolynomial (Fin 2) L :=
    MvPolynomial.C (b : L) * q_S - MvPolynomial.C ((b - a : ℕ) : L) * p_S
  have hLHS_frac : Polynomial.aeval (am p_S / am q_S) (cuspSplitFoldPoly (K := L) a b) =
      am (p_S ^ (b - a) * lin_S ^ a) / am (q_S ^ b) := by
    unfold cuspSplitFoldPoly
    have hqF : am q_S ≠ 0 := fun h0 => hq_S (hinj (h0.trans (map_zero am).symm))
    simp only [map_mul, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
    have hlinF : algebraMap L (FractionRing (MvPolynomial (Fin 2) L)) (b : L) -
        algebraMap L (FractionRing (MvPolynomial (Fin 2) L)) ((b - a : ℕ) : L) * (am p_S / am q_S) =
        am lin_S / am q_S := by
      dsimp only [lin_S]
      rw [map_sub, map_mul, map_mul, hamC, hamC]
      field_simp [hqF]
    rw [hlinF, div_pow, div_pow, div_mul_div_comm, ← pow_add, Nat.sub_add_cancel (le_of_lt hab)]
  have hRHS_frac : algebraMap L (FractionRing (MvPolynomial (Fin 2) L)) (a : L) ^ a * T₂ ^ a / T₁ ^ b =
      am (MvPolynomial.C ((a : L) ^ a) * (MvPolynomial.aeval ![F₁, F₂] R₂) ^ a *
          (MvPolynomial.aeval ![F₁, F₂] M) ^ (b - a)) /
        am ((MvPolynomial.aeval ![F₁, F₂] R₁) ^ b) := by
    have hMF_F : am (MvPolynomial.aeval ![F₁, F₂] M) ≠ 0 :=
      fun h0 => hMF_ne (hinj (h0.trans (map_zero am).symm))
    have hR₁F_F : am (MvPolynomial.aeval ![F₁, F₂] R₁) ≠ 0 :=
      fun h0 => hR₁F_ne (hinj (h0.trans (map_zero am).symm))
    rw [hT₁_pull, hT₂_pull]
    have hMpow : am (MvPolynomial.aeval ![F₁, F₂] M) ^ b =
        am (MvPolynomial.aeval ![F₁, F₂] M) ^ a * am (MvPolynomial.aeval ![F₁, F₂] M) ^ (b - a) := by
      rw [← pow_add, Nat.add_sub_of_le (le_of_lt hab)]
    simp only [map_mul, map_pow]
    rw [hamC, div_pow, div_pow, hMpow]
    field_simp [hMF_F, hR₁F_F]
  rw [hLHS_frac, hRHS_frac] at hfold
  have hqF_ne : am (q_S ^ b) ≠ 0 :=
    fun h0 => pow_ne_zero b hq_S (hinj (h0.trans (map_zero am).symm))
  have hR₁F_b_ne : am ((MvPolynomial.aeval ![F₁, F₂] R₁) ^ b) ≠ 0 :=
    fun h0 => pow_ne_zero b hR₁F_ne (hinj (h0.trans (map_zero am).symm))
  have hcross_F : am (p_S ^ (b - a) * lin_S ^ a * (MvPolynomial.aeval ![F₁, F₂] R₁) ^ b) =
      am (MvPolynomial.C ((a : L) ^ a) * (MvPolynomial.aeval ![F₁, F₂] R₂) ^ a *
        (MvPolynomial.aeval ![F₁, F₂] M) ^ (b - a) * q_S ^ b) := by
    have h1 := (div_eq_div_iff hqF_ne hR₁F_b_ne).mp hfold
    simpa only [map_mul] using h1
  have hcross : p_S ^ (b - a) * lin_S ^ a * (MvPolynomial.aeval ![F₁, F₂] R₁) ^ b =
      MvPolynomial.C ((a : L) ^ a) * (MvPolynomial.aeval ![F₁, F₂] R₂) ^ a *
        (MvPolynomial.aeval ![F₁, F₂] M) ^ (b - a) * q_S ^ b := hinj hcross_F
  have haa_ne : ((a : L) ^ a) ≠ 0 := pow_ne_zero a (Nat.cast_ne_zero.mpr (by omega))
  have hRHS_ne : MvPolynomial.C ((a : L) ^ a) * (MvPolynomial.aeval ![F₁, F₂] R₂) ^ a *
      (MvPolynomial.aeval ![F₁, F₂] M) ^ (b - a) * q_S ^ b ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by simp) (pow_ne_zero a hR₂F_ne))
      (pow_ne_zero (b - a) hMF_ne)) (pow_ne_zero b hq_S)
  have hLHS_ne : p_S ^ (b - a) * lin_S ^ a * (MvPolynomial.aeval ![F₁, F₂] R₁) ^ b ≠ 0 :=
    hcross.symm ▸ hRHS_ne
  have hp_S_ne : p_S ≠ 0 := fun h0 => hLHS_ne (by rw [h0, zero_pow (by omega), zero_mul, zero_mul])
  have hlin_ne : lin_S ≠ 0 := fun h0 => hLHS_ne (by rw [h0, zero_pow (by omega), mul_zero, zero_mul])
  have hPF_not_unit : ¬ IsUnit (MvPolynomial.aeval ![F₁, F₂] P) :=
    (squarefree_aeval_of_irreducible hK hP_irr).2
  have hPF_ne : MvPolynomial.aeval ![F₁, F₂] P ≠ 0 := by
    intro h0
    have hP0 := (aeval_injective_of_isPlanarKellerPair hK) (h0.trans (map_zero _).symm)
    exact hP_irr.ne_zero hP0
  obtain ⟨π, hπ_irr, hπ_P⟩ := WfDvdMonoid.exists_irreducible_factor hPF_not_unit hPF_ne
  obtain ⟨e_p, p', hp_fac, hnp'⟩ := exists_exact_pow_dvd_of_irreducible hπ_irr hp_S_ne
  obtain ⟨e_l, l', hl_fac, hnl'⟩ := exists_exact_pow_dvd_of_irreducible hπ_irr hlin_ne
  obtain ⟨e_q, q', hq_fac, hnq'⟩ := exists_exact_pow_dvd_of_irreducible hπ_irr hq_S
  obtain ⟨M_F', hMF_fac, hnMF'⟩ := exact_pow_of_aeval_eq hK hP_irr hπ_irr hπ_P hM_fac hnM'
  obtain ⟨R₁_F', hR₁F_fac, hnR₁F'⟩ := exact_pow_of_aeval_eq hK hP_irr hπ_irr hπ_P hR₁_fac hnR₁'
  obtain ⟨R₂_F', hR₂F_fac, hnR₂F'⟩ := exact_pow_of_aeval_eq hK hP_irr hπ_irr hπ_P hR₂_fac hnR₂'
  have hπ_pq : e_p = 0 ∨ e_q = 0 := by
    by_contra hboth; push Not at hboth
    have hπ_p : π ∣ p_S := by rw [hp_fac]; exact dvd_mul_of_dvd_left (dvd_pow_self π hboth.1) _
    have hπ_q : π ∣ q_S := by rw [hq_fac]; exact dvd_mul_of_dvd_left (dvd_pow_self π hboth.2) _
    exact hπ_irr.not_isUnit (hrel_pq hπ_p hπ_q)
  have hπ_pl : e_p = 0 ∨ e_l = 0 := by
    by_contra hboth; push Not at hboth
    have hπ_p : π ∣ p_S := by rw [hp_fac]; exact dvd_mul_of_dvd_left (dvd_pow_self π hboth.1) _
    have hπ_l : π ∣ lin_S := by rw [hl_fac]; exact dvd_mul_of_dvd_left (dvd_pow_self π hboth.2) _
    have hπ_bq : π ∣ MvPolynomial.C (b : L) * q_S := by
      have heq : MvPolynomial.C (b : L) * q_S = lin_S + MvPolynomial.C ((b - a : ℕ) : L) * p_S := by
        dsimp [lin_S]; ring
      rw [heq]; exact dvd_add hπ_l (dvd_mul_of_dvd_right hπ_p _)
    have hbL : (b : L) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hπ_q : π ∣ q_S := by
      have heq : q_S = MvPolynomial.C (b : L)⁻¹ * (MvPolynomial.C (b : L) * q_S) := by
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hbL, map_one, one_mul]
      rw [heq]; exact dvd_mul_of_dvd_right hπ_bq _
    exact hπ_irr.not_isUnit (hrel_pq hπ_p hπ_q)
  have hπ_lq : e_l = 0 ∨ e_q = 0 := by
    by_contra hboth; push Not at hboth
    have hπ_l : π ∣ lin_S := by rw [hl_fac]; exact dvd_mul_of_dvd_left (dvd_pow_self π hboth.1) _
    have hπ_q : π ∣ q_S := by rw [hq_fac]; exact dvd_mul_of_dvd_left (dvd_pow_self π hboth.2) _
    have hπ_bap : π ∣ MvPolynomial.C ((b - a : ℕ) : L) * p_S := by
      have heq : MvPolynomial.C ((b - a : ℕ) : L) * p_S = MvPolynomial.C (b : L) * q_S - lin_S := by
        dsimp [lin_S]; ring
      rw [heq]; exact dvd_sub (dvd_mul_of_dvd_right hπ_q _) hπ_l
    have hbaL : ((b - a : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hπ_p : π ∣ p_S := by
      have heq : p_S = MvPolynomial.C ((b - a : ℕ) : L)⁻¹ * (MvPolynomial.C ((b - a : ℕ) : L) * p_S) := by
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hbaL, map_one, one_mul]
      rw [heq]; exact dvd_mul_of_dvd_right hπ_bap _
    exact hπ_irr.not_isUnit (hrel_pq hπ_p hπ_q)
  have h1 := exact_pow_pow hπ_irr hp_fac hnp' (b - a)
  have h2 := exact_pow_pow hπ_irr hl_fac hnl' a
  have h3 := exact_pow_pow hπ_irr hR₁F_fac hnR₁F' b
  have hLHS_ex := exact_pow_mul hπ_irr (exact_pow_mul hπ_irr h1.1 h1.2 h2.1 h2.2).1
    (exact_pow_mul hπ_irr h1.1 h1.2 h2.1 h2.2).2 h3.1 h3.2
  have hC_ex : MvPolynomial.C ((a : L) ^ a) = π ^ 0 * MvPolynomial.C ((a : L) ^ a) ∧
      ¬ (π ∣ MvPolynomial.C ((a : L) ^ a)) := by
    refine ⟨by simp, fun hd => hπ_irr.not_isUnit (isUnit_of_dvd_unit hd ((Ne.isUnit haa_ne).map MvPolynomial.C))⟩
  have h4 := exact_pow_pow hπ_irr hR₂F_fac hnR₂F' a
  have h5 := exact_pow_pow hπ_irr hMF_fac hnMF' (b - a)
  have h6 := exact_pow_pow hπ_irr hq_fac hnq' b
  have hR12 := exact_pow_mul hπ_irr hC_ex.1 hC_ex.2 h4.1 h4.2
  have hR123 := exact_pow_mul hπ_irr hR12.1 hR12.2 h5.1 h5.2
  have hRHS_ex := exact_pow_mul hπ_irr hR123.1 hR123.2 h6.1 h6.2
  have hexp_eq := exact_pow_unique hπ_irr (hLHS_ex.1.symm.trans (hcross.trans hRHS_ex.1))
    hLHS_ex.2 hRHS_ex.2
  refine ⟨e_p, e_l, e_q, hπ_pl, hπ_pq, hπ_lq, ?_⟩
  calc (b - a) * e_p + a * e_l + b * r
      = e_p * (b - a) + e_l * a + r * b := by ring
    _ = 0 + s * a + m * (b - a) + e_q * b := hexp_eq
    _ = a * s + (b - a) * m + b * e_q := by ring

/-- **All-Depth Cusp Modular Pole-Order Obstruction** (**zero** hypotheses on `numJac` or `M`):
for every coprime cusp curve `(w ^ a, w ^ b)` (`1 ≤ a < b`, `Nat.Coprime a b`), every
arbitrary-depth `(φ, Ψ) ∈ Cr₂(L) × Cr₂(L)` with reduced primitive inverse `(R₁ / M, R₂ / M)`,
every irreducible `P ∈ L[u₁, u₂]` dividing both `M` and `R₁` (with exact multiplicities `m ≥ 1`,
`r ≥ 1`) must satisfy:
- `((b - a) * m ≤ b * r ∧ b ∣ m)`, or
- `((b - a) * m > b * r ∧ ((b - a) ∣ r ∨ a ∣ (m - r)))`. -/
theorem cusp_allDepth_common_pole_R1_modular_obstruction
    {L : Type*} [Field L] [CharZero L]
    {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) (hcop : Nat.Coprime a b)
    (φ Ψ : FractionRing (MvPolynomial (Fin 2) L) ≃ₐ[L] FractionRing (MvPolynomial (Fin 2) L))
    {M R₁ R₂ F₁ F₂ P M' R₁' : MvPolynomial (Fin 2) L} {m r : ℕ}
    (hM : M ≠ 0)
    (hprim : ∀ d : MvPolynomial (Fin 2) L, d ∣ M → d ∣ R₁ → d ∣ R₂ → IsUnit d)
    (hΨ0 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 0)) =
      algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) R₁ /
        algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) M)
    (hΨ1 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 1)) =
      algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) R₂ /
        algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) M)
    (hF₁ : algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) F₁ =
      φ (sweepFieldEmbedding (cusp_curve_wronskian_ne (K := L) ha hab)
        (cusp_curve_parallel (K := L) ha hab)
        (by exact fun h0 => (Nat.cast_ne_zero.mpr (by omega) : (a : L) ≠ 0) (Polynomial.C_eq_zero.mp h0))
        (Ψ (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 0)))))
    (hF₂ : algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) F₂ =
      φ (sweepFieldEmbedding (cusp_curve_wronskian_ne (K := L) ha hab)
        (cusp_curve_parallel (K := L) ha hab)
        (by exact fun h0 => (Nat.cast_ne_zero.mpr (by omega) : (a : L) ≠ 0) (Polynomial.C_eq_zero.mp h0))
        (Ψ (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 1)))))
    (hK : IsPlanarKellerPair F₁ F₂)
    (hP_irr : Irreducible P)
    (hm : 1 ≤ m) (hr : 1 ≤ r)
    (hM_fac : M = P ^ m * M') (hnM' : ¬ (P ∣ M'))
    (hR₁_fac : R₁ = P ^ r * R₁') (hnR₁' : ¬ (P ∣ R₁')) :
    ((b - a) * m ≤ b * r ∧ b ∣ m) ∨
      ((b - a) * m > b * r ∧ ((b - a) ∣ r ∨ a ∣ (m - r))) := by
  have hnR₂ : ¬ (P ∣ R₂) := fun hPR₂ => by
    have hPM : P ∣ M := by rw [hM_fac]; exact dvd_mul_of_dvd_left (dvd_pow_self P (by omega)) _
    have hPR₁ : P ∣ R₁ := by rw [hR₁_fac]; exact dvd_mul_of_dvd_left (dvd_pow_self P (by omega)) _
    exact hP_irr.not_isUnit (hprim P hPM hPR₁ hPR₂)
  obtain ⟨e_p, e_l, e_q, hpl, hpq, hlq, hbal⟩ :=
    cusp_allDepth_valuation_balance ha hab φ Ψ hM hΨ0 hΨ1 hF₁ hF₂ hK hP_irr
      hM_fac hnM' hR₁_fac hnR₁' (s := 0) (R₂' := R₂) (by simp) hnR₂
  simp only [mul_zero, zero_add] at hbal
  have hcop_ba_b : Nat.Coprime (b - a) b := by
    have h1 : Nat.Coprime (b - a) a := (Nat.coprime_sub_self_left (le_of_lt hab)).mpr hcop.symm
    have h2 : Nat.Coprime (b - a) (a + (b - a)) :=
      (Nat.coprime_add_self_right).mpr h1
    rwa [Nat.add_sub_of_le (le_of_lt hab)] at h2
  by_cases hep : e_p = 0
  · by_cases hel : e_l = 0
    · left
      rw [hep, hel] at hbal
      have hle : (b - a) * m ≤ b * r := by omega
      have hbdvd : b ∣ (b - a) * m := ⟨r - e_q, by
        have hsub : b * r - b * e_q = b * (r - e_q) := (Nat.mul_sub_left_distrib b r e_q).symm
        omega⟩
      exact ⟨hle, hcop_ba_b.symm.dvd_of_dvd_mul_left hbdvd⟩
    · right
      have heq0 : e_q = 0 := hlq.resolve_left hel
      rw [hep, heq0] at hbal
      have hgt : (b - a) * m > b * r := by
        have hpos : 0 < a * e_l := Nat.mul_pos (by omega) (Nat.pos_of_ne_zero hel)
        omega
      have hrm : r < m := by
        have h1 : (b - a) * m ≤ b * m := Nat.mul_le_mul_right m (Nat.sub_le b a)
        have h2 : b * r < b * m := lt_of_lt_of_le hgt h1
        exact (Nat.mul_lt_mul_left (by omega : 0 < b)).mp h2
      refine ⟨hgt, Or.inr ?_⟩
      have hadvd : a ∣ b * (m - r) := ⟨e_l + m, by
        zify [le_of_lt hab, le_of_lt hrm] at hbal ⊢
        linarith⟩
      exact hcop.dvd_of_dvd_mul_left hadvd
  · right
    have hel0 : e_l = 0 := hpl.resolve_left hep
    have heq0 : e_q = 0 := hpq.resolve_left hep
    rw [hel0, heq0] at hbal
    have hgt : (b - a) * m > b * r := by
      have hpos : 0 < (b - a) * e_p := Nat.mul_pos (Nat.sub_pos_of_lt hab) (Nat.pos_of_ne_zero hep)
      omega
    refine ⟨hgt, Or.inl ?_⟩
    have hbadvd : (b - a) ∣ b * r := ⟨m - e_p, by
      have hsub : (b - a) * m - (b - a) * e_p = (b - a) * (m - e_p) :=
        (Nat.mul_sub_left_distrib (b - a) m e_p).symm
      omega⟩
    exact hcop_ba_b.dvd_of_dvd_mul_left hbadvd

/-- **All-Depth Cusp Minimum Pole-Order Lower Bound** (**zero** hypotheses on `numJac` or `M`):
for every coprime cusp curve `(w ^ a, w ^ b)` (`1 ≤ a < b`, `Nat.Coprime a b`), every
arbitrary-depth `(φ, Ψ) ∈ Cr₂(L) × Cr₂(L)` with reduced primitive inverse `(R₁ / M, R₂ / M)`,
every irreducible `P ∈ L[u₁, u₂]` dividing both `M` and `R₁` MUST satisfy
`P ^ (min a (b - a) + 1) ∣ M`. -/
theorem cusp_allDepth_common_pole_R1_min_order_lower_bound
    {L : Type*} [Field L] [CharZero L]
    {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) (hcop : Nat.Coprime a b)
    (φ Ψ : FractionRing (MvPolynomial (Fin 2) L) ≃ₐ[L] FractionRing (MvPolynomial (Fin 2) L))
    {M R₁ R₂ F₁ F₂ P : MvPolynomial (Fin 2) L}
    (hM : M ≠ 0)
    (hprim : ∀ d : MvPolynomial (Fin 2) L, d ∣ M → d ∣ R₁ → d ∣ R₂ → IsUnit d)
    (hΨ0 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 0)) =
      algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) R₁ /
        algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) M)
    (hΨ1 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 1)) =
      algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) R₂ /
        algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) M)
    (hF₁ : algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) F₁ =
      φ (sweepFieldEmbedding (cusp_curve_wronskian_ne (K := L) ha hab)
        (cusp_curve_parallel (K := L) ha hab)
        (by exact fun h0 => (Nat.cast_ne_zero.mpr (by omega) : (a : L) ≠ 0) (Polynomial.C_eq_zero.mp h0))
        (Ψ (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 0)))))
    (hF₂ : algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) F₂ =
      φ (sweepFieldEmbedding (cusp_curve_wronskian_ne (K := L) ha hab)
        (cusp_curve_parallel (K := L) ha hab)
        (by exact fun h0 => (Nat.cast_ne_zero.mpr (by omega) : (a : L) ≠ 0) (Polynomial.C_eq_zero.mp h0))
        (Ψ (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 1)))))
    (hK : IsPlanarKellerPair F₁ F₂)
    (hP_irr : Irreducible P) (hPM : P ∣ M) (hPR₁ : P ∣ R₁) :
    P ^ (min a (b - a) + 1) ∣ M := by
  have hR₁_ne : R₁ ≠ 0 := by
    intro h0
    let am := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
    have h1 : Ψ.symm (am (X 0)) = 0 := by rw [hΨ0, h0, map_zero, zero_div]
    have h2 : am (X 0) = 0 := Ψ.symm.injective (h1.trans (map_zero Ψ.symm).symm)
    exact MvPolynomial.X_ne_zero (0 : Fin 2)
      ((IsFractionRing.injective (MvPolynomial (Fin 2) L) _) (h2.trans (map_zero am).symm))
  obtain ⟨m, M', hM_fac, hnM'⟩ := exists_exact_pow_dvd_of_irreducible hP_irr hM
  obtain ⟨r, R₁', hR₁_fac, hnR₁'⟩ := exists_exact_pow_dvd_of_irreducible hP_irr hR₁_ne
  have hm : 1 ≤ m := by
    by_contra hm0
    have hm_eq : m = 0 := by omega
    rw [hm_eq, pow_zero, one_mul] at hM_fac
    exact hnM' (hM_fac ▸ hPM)
  have hr : 1 ≤ r := by
    by_contra hr0
    have hr_eq : r = 0 := by omega
    rw [hr_eq, pow_zero, one_mul] at hR₁_fac
    exact hnR₁' (hR₁_fac ▸ hPR₁)
  have hobs := cusp_allDepth_common_pole_R1_modular_obstruction ha hab hcop φ Ψ hM hprim
    hΨ0 hΨ1 hF₁ hF₂ hK hP_irr hm hr hM_fac hnM' hR₁_fac hnR₁'
  have hm_ge : min a (b - a) + 1 ≤ m := by
    rcases hobs with ⟨_, hbm⟩ | ⟨hgt, hba_r | ha_mr⟩
    · have hb_le : b ≤ m := Nat.le_of_dvd (by omega) hbm
      omega
    · have hrm : r < m :=
        (Nat.mul_lt_mul_left (by omega : 0 < b)).mp
          (lt_of_lt_of_le hgt (Nat.mul_le_mul_right m (Nat.sub_le b a)))
      have hba_le : b - a ≤ r := Nat.le_of_dvd (by omega) hba_r
      omega
    · have hrm : r < m :=
        (Nat.mul_lt_mul_left (by omega : 0 < b)).mp
          (lt_of_lt_of_le hgt (Nat.mul_le_mul_right m (Nat.sub_le b a)))
      have ha_le : a ≤ m - r := Nat.le_of_dvd (by omega) ha_mr
      omega
  rw [hM_fac]
  exact dvd_mul_of_dvd_left (pow_dvd_pow P hm_ge) M'

/-- **All-Depth Cusp Modular Origin-Order Obstruction** (**zero** hypotheses on `numJac` or `M`):
dually, for every irreducible `P ∈ L[u₁, u₂]` dividing both `R₁` and `R₂` (hence `¬ P ∣ M`, with
exact multiplicities `r ≥ 1`, `s ≥ 1`), either `(a * s ≤ b * r ∧ b ∣ s)` or
`(a * s > b * r ∧ (a ∣ r ∨ (b - a) ∣ (s - r)))`. -/
theorem cusp_allDepth_common_R1_R2_modular_obstruction
    {L : Type*} [Field L] [CharZero L]
    {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) (hcop : Nat.Coprime a b)
    (φ Ψ : FractionRing (MvPolynomial (Fin 2) L) ≃ₐ[L] FractionRing (MvPolynomial (Fin 2) L))
    {M R₁ R₂ F₁ F₂ P R₁' R₂' : MvPolynomial (Fin 2) L} {r s : ℕ}
    (hM : M ≠ 0)
    (hprim : ∀ d : MvPolynomial (Fin 2) L, d ∣ M → d ∣ R₁ → d ∣ R₂ → IsUnit d)
    (hΨ0 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 0)) =
      algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) R₁ /
        algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) M)
    (hΨ1 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 1)) =
      algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) R₂ /
        algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) M)
    (hF₁ : algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) F₁ =
      φ (sweepFieldEmbedding (cusp_curve_wronskian_ne (K := L) ha hab)
        (cusp_curve_parallel (K := L) ha hab)
        (by exact fun h0 => (Nat.cast_ne_zero.mpr (by omega) : (a : L) ≠ 0) (Polynomial.C_eq_zero.mp h0))
        (Ψ (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 0)))))
    (hF₂ : algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) F₂ =
      φ (sweepFieldEmbedding (cusp_curve_wronskian_ne (K := L) ha hab)
        (cusp_curve_parallel (K := L) ha hab)
        (by exact fun h0 => (Nat.cast_ne_zero.mpr (by omega) : (a : L) ≠ 0) (Polynomial.C_eq_zero.mp h0))
        (Ψ (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 1)))))
    (hK : IsPlanarKellerPair F₁ F₂)
    (hP_irr : Irreducible P)
    (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hR₁_fac : R₁ = P ^ r * R₁') (hnR₁' : ¬ (P ∣ R₁'))
    (hR₂_fac : R₂ = P ^ s * R₂') (hnR₂' : ¬ (P ∣ R₂')) :
    (a * s ≤ b * r ∧ b ∣ s) ∨
      (a * s > b * r ∧ (a ∣ r ∨ (b - a) ∣ (s - r))) := by
  have hnM : ¬ (P ∣ M) := fun hPM => by
    have hPR₁ : P ∣ R₁ := by rw [hR₁_fac]; exact dvd_mul_of_dvd_left (dvd_pow_self P (by omega)) _
    have hPR₂ : P ∣ R₂ := by rw [hR₂_fac]; exact dvd_mul_of_dvd_left (dvd_pow_self P (by omega)) _
    exact hP_irr.not_isUnit (hprim P hPM hPR₁ hPR₂)
  obtain ⟨e_p, e_l, e_q, hpl, hpq, hlq, hbal⟩ :=
    cusp_allDepth_valuation_balance ha hab φ Ψ hM hΨ0 hΨ1 hF₁ hF₂ hK hP_irr
      (m := 0) (M' := M) (by simp) hnM hR₁_fac hnR₁' hR₂_fac hnR₂'
  simp only [mul_zero, add_zero] at hbal
  have hcop_ba_a : Nat.Coprime (b - a) a :=
    (Nat.coprime_sub_self_left (le_of_lt hab)).mpr hcop.symm
  by_cases hep : e_p = 0
  · by_cases hel : e_l = 0
    · left
      rw [hep, hel] at hbal
      have hle : a * s ≤ b * r := by omega
      have hbdvd : b ∣ a * s := ⟨r - e_q, by
        have hsub : b * r - b * e_q = b * (r - e_q) := (Nat.mul_sub_left_distrib b r e_q).symm
        omega⟩
      exact ⟨hle, hcop.symm.dvd_of_dvd_mul_left hbdvd⟩
    · right
      have heq0 : e_q = 0 := hlq.resolve_left hel
      rw [hep, heq0] at hbal
      have hgt : a * s > b * r := by
        have hpos : 0 < a * e_l := Nat.mul_pos (by omega) (Nat.pos_of_ne_zero hel)
        omega
      refine ⟨hgt, Or.inl ?_⟩
      have hadvd : a ∣ b * r := ⟨s - e_l, by
        have hsub : a * s - a * e_l = a * (s - e_l) := (Nat.mul_sub_left_distrib a s e_l).symm
        omega⟩
      exact hcop.dvd_of_dvd_mul_left hadvd
  · right
    have hel0 : e_l = 0 := hpl.resolve_left hep
    have heq0 : e_q = 0 := hpq.resolve_left hep
    rw [hel0, heq0] at hbal
    have hgt : a * s > b * r := by
      have hpos : 0 < (b - a) * e_p := Nat.mul_pos (Nat.sub_pos_of_lt hab) (Nat.pos_of_ne_zero hep)
      omega
    have hrs : r < s :=
      (Nat.mul_lt_mul_left (by omega : 0 < a)).mp
        (lt_of_le_of_lt (Nat.mul_le_mul_right r (le_of_lt hab)) hgt)
    refine ⟨hgt, Or.inr ?_⟩
    have hbadvd : (b - a) ∣ a * (s - r) := ⟨e_p + r, by
      zify [le_of_lt hab, le_of_lt hrs] at hbal ⊢
      linarith⟩
    exact hcop_ba_a.dvd_of_dvd_mul_left hbadvd

/-! ### 4. Headline All-Depth Arbitrary-Degree Cusp Exclusion Without `IsRelPrime M R₁` -/

/-- **Headline All-Depth Arbitrary-Degree Cusp Exclusion Without `IsRelPrime M R₁`**:
over any `[Field K] [CharZero K]`, for **every** coprime cusp curve `(w ^ a, w ^ b)` with
`2 ≤ a`, `a + 2 ≤ b`, and `Nat.Coprime a b` (covering infinitely many arbitrary-degree curves with
`b ≥ 5`, strictly beyond Orevkov's degree-3 and Domrina's degree-4 results), **every**
arbitrary-depth `φ ∈ Cr₂(K)`, and **every** arbitrary-depth `Ψ ∈ Cr₂(K)` with reduced primitive
inverse `(R₁ / M, R₂ / M)` (`M ≠ 0`) such that:
1. `numJac M R₁ R₂ ∣ S_fin * M ^ N` with `Squarefree S_fin`, and
2. No irreducible common factor `P` of `M` and `R₁` over `AlgebraicClosure K` divides `M` to order
   `≥ min a (b - a) + 1` (in particular, **every** cube-free `M` when `2 ≤ a ≤ b - 2`, and
   **every** `(k + 1)`-th-power-free `M` on `(w ^ k, w ^ (2k + 1))`, with **zero** coprimality
   assumption between `M` and `R₁`),
`F = Ψ ∘ T_{a,b} ∘ φ` is **never** a planar Keller pair. -/
theorem not_isPlanarKellerPair_of_arbitrary_twoSided_cremona_cusp_boundedPoleOrder
    {K : Type*} [Field K] [CharZero K]
    {a b : ℕ} (ha : 2 ≤ a) (hab2 : a + 2 ≤ b) (hcop : Nat.Coprime a b)
    (φ Ψ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    {M R₁ R₂ S_fin F₁ F₂ : MvPolynomial (Fin 2) K} {N : ℕ}
    (hM : M ≠ 0)
    (hprim : ∀ d : MvPolynomial (Fin 2) K, d ∣ M → d ∣ R₁ → d ∣ R₂ → IsUnit d)
    (hsq_fin : Squarefree S_fin) (hJ_dvd : numJac M R₁ R₂ ∣ S_fin * M ^ N)
    (hM_bound : ∀ P : MvPolynomial (Fin 2) (AlgebraicClosure K),
      Irreducible P →
      P ∣ MvPolynomial.map (algebraMap K (AlgebraicClosure K)) M →
      P ∣ MvPolynomial.map (algebraMap K (AlgebraicClosure K)) R₁ →
      ¬ (P ^ (min a (b - a) + 1) ∣ MvPolynomial.map (algebraMap K (AlgebraicClosure K)) M))
    (hΨ0 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)) =
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) R₁ /
        algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) M)
    (hΨ1 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1)) =
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) R₂ /
        algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) M)
    (hF₁ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₁ =
      φ (sweepFieldEmbedding (cusp_curve_wronskian_ne (K := K) (a := a) (b := b) (by omega) (by omega))
        (cusp_curve_parallel (K := K) (a := a) (b := b) (by omega) (by omega))
        (by exact fun h0 => (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (by omega : 0 < a)) : (a : K) ≠ 0) (Polynomial.C_eq_zero.mp h0))
        (Ψ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)))))
    (hF₂ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₂ =
      φ (sweepFieldEmbedding (cusp_curve_wronskian_ne (K := K) (a := a) (b := b) (by omega) (by omega))
        (cusp_curve_parallel (K := K) (a := a) (b := b) (by omega) (by omega))
        (by exact fun h0 => (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (by omega : 0 < a)) : (a : K) ≠ 0) (Polynomial.C_eq_zero.mp h0))
        (Ψ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1))))) :
    ¬ IsPlanarKellerPair F₁ F₂ := by
  intro hK
  have ha1 : 1 ≤ a := by omega
  have hab : a < b := by omega
  let L := AlgebraicClosure K
  let iKL := algebraMap K L
  let amK := algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
  let amL := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
  let φL := baseChangeCremona iKL φ
  let ΨL := baseChangeCremona iKL Ψ
  let ML := MvPolynomial.map iKL M
  let R₁L := MvPolynomial.map iKL R₁
  let R₂L := MvPolynomial.map iKL R₂
  let FL₁ := MvPolynomial.map iKL F₁
  let FL₂ := MvPolynomial.map iKL F₂
  have hML : ML ≠ 0 :=
    fun h0 => hM (MvPolynomial.map_injective iKL iKL.injective (h0.trans (map_zero _).symm))
  have hprimL := isPrimTriple_mvPoly_map iKL hM hprim
  have hKL : IsPlanarKellerPair FL₁ FL₂ := by
    obtain ⟨κ, hJ⟩ := hK
    refine ⟨Units.map iKL.toMonoidHom κ, ?_⟩
    dsimp only [FL₁, FL₂]
    rw [jacobianBracket_map_ringHom, hJ, MvPolynomial.map_C]
    rfl
  have hΨL0 : ΨL.symm (amL (X 0)) = amL R₁L / amL ML := by
    have h1 : amL (X 0) = baseChangeFracHom iKL (amK (X 0)) := by
      rw [baseChangeFracHom_algebraMap, MvPolynomial.map_X]
    rw [h1, baseChangeCremona_symm_fracHom, hΨ0, map_div₀,
      baseChangeFracHom_algebraMap, baseChangeFracHom_algebraMap]
  have hΨL1 : ΨL.symm (amL (X 1)) = amL R₂L / amL ML := by
    have h1 : amL (X 1) = baseChangeFracHom iKL (amK (X 1)) := by
      rw [baseChangeFracHom_algebraMap, MvPolynomial.map_X]
    rw [h1, baseChangeCremona_symm_fracHom, hΨ1, map_div₀,
      baseChangeFracHom_algebraMap, baseChangeFracHom_algebraMap]
  have huK_ne : (Polynomial.C (a : K) : Polynomial K) ≠ 0 :=
    fun h0 => (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (by omega : 0 < a)) : (a : K) ≠ 0) (Polynomial.C_eq_zero.mp h0)
  have huL_ne : (Polynomial.C (a : L) : Polynomial L) ≠ 0 :=
    fun h0 => (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (by omega : 0 < a)) : (a : L) ≠ 0) (Polynomial.C_eq_zero.mp h0)
  have hbezL : Polynomial.C ((a : L)⁻¹) * Polynomial.C (a : L) +
      0 * (Polynomial.C (b : L) * Polynomial.X ^ (b - a)) = 1 := by
    rw [zero_mul, add_zero, ← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), map_one]
  let embK := sweepFieldEmbedding (cusp_curve_wronskian_ne (K := K) ha1 hab)
    (cusp_curve_parallel (K := K) ha1 hab) huK_ne
  let embL := sweepFieldEmbedding (cusp_curve_wronskian_ne (K := L) ha1 hab)
    (cusp_curve_parallel (K := L) ha1 hab) huL_ne
  have hFL_eq : ∀ (F : MvPolynomial (Fin 2) K) (i : Fin 2),
      amK F = φ (embK (Ψ (amK (X i)))) →
      amL (MvPolynomial.map iKL F) = φL (embL (ΨL (amL (X i)))) := by
    intro F i hFi
    rw [← baseChangeFracHom_algebraMap, hFi, ← baseChangeCremona_fracHom]
    congr 1
    have hXi : amL (X i) = baseChangeFracHom iKL (amK (X i)) := by
      rw [baseChangeFracHom_algebraMap, MvPolynomial.map_X]
    rw [hXi, baseChangeCremona_fracHom]
    have hcomm : ∀ z : FractionRing (MvPolynomial (Fin 2) K),
        baseChangeFracHom iKL (embK z) = embL (baseChangeFracHom iKL z) := by
      intro z
      obtain ⟨n, d, _, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin 2) K) z
      rw [map_div₀, map_div₀, map_div₀, map_div₀]
      have hpoly : ∀ Q : MvPolynomial (Fin 2) K,
          baseChangeFracHom iKL (embK (amK Q)) = embL (baseChangeFracHom iKL (amK Q)) := by
        intro Q
        dsimp only [embK, embL, amK]
        rw [sweepFieldEmbedding_algebraMap, baseChangeFracHom_algebraMap,
          baseChangeFracHom_algebraMap, sweepFieldEmbedding_algebraMap]
        congr 1
        induction Q using MvPolynomial.induction_on with
        | C c => simp
        | add P₁ P₂ h₁ h₂ => simp only [map_add, h₁, h₂]
        | mul_X P j hP =>
          simp only [map_mul, hP]
          congr 1
          fin_cases j
          · simp [sweepT₁, Polynomial.aeval_X_pow, Polynomial.aeval_C]
            rw [map_natCast]
          · simp [sweepT₂, Polynomial.aeval_X_pow, Polynomial.aeval_mul]
      exact congrArg₂ (· / ·) (hpoly n) (hpoly d)
    exact hcomm (Ψ (amK (X i)))
  have hFL₁ := hFL_eq F₁ 0 hF₁
  have hFL₂ := hFL_eq F₂ 1 hF₂
  rcases allDepth_twoSided_cremona_projective_squared_numJac_dichotomy
      (cusp_curve_wronskian_ne (K := L) ha1 hab) (cusp_curve_parallel (K := L) ha1 hab)
      huL_ne hbezL φL ΨL hML hprimL hΨL0 hΨL1 hFL₁ hFL₂ hKL with
    ⟨f, _, hf_irr, hfM, _, _, _, hfsq_J⟩ | ⟨h, hh_irr, hh_sqM, _, hh_asymp⟩ | ⟨hm_le_W, _⟩
  · have hJL_dvd : numJac ML R₁L R₂L ∣ MvPolynomial.map iKL S_fin * ML ^ N := by
      dsimp only [ML, R₁L, R₂L]
      rw [numJac_map_ringHom, ← map_pow, ← map_mul]
      exact map_dvd (MvPolynomial.map iKL) hJ_dvd
    have hfsq_SM : f * f ∣ MvPolynomial.map iKL S_fin * ML ^ N := dvd_trans hfsq_J hJL_dvd
    have hnf_MN : ¬ (f ∣ ML ^ N) := fun hpow => hfM (hf_irr.prime.dvd_of_dvd_pow hpow)
    have hf_S : f ∣ MvPolynomial.map iKL S_fin :=
      (hf_irr.prime.dvd_or_dvd (dvd_trans (dvd_mul_right f f) hfsq_SM)).resolve_right hnf_MN
    rcases hf_S with ⟨S', hS'⟩
    rcases hfsq_SM with ⟨Q, hQ⟩
    have hcancel : f ∣ S' * ML ^ N :=
      ⟨Q, mul_left_cancel₀ hf_irr.ne_zero (by rw [hS'] at hQ; linear_combination hQ)⟩
    have hf_S' : f ∣ S' := (hf_irr.prime.dvd_or_dvd hcancel).resolve_right hnf_MN
    have hsqSL : Squarefree (MvPolynomial.map iKL S_fin) :=
      squarefree_mvPoly_map_of_squarefree_charZero iKL hsq_fin
    exact hf_irr.not_isUnit (hsqSL f (hS' ▸ mul_dvd_mul_left f hf_S'))
  · set u₀ : Polynomial L := Polynomial.C (a : L)
    set v₀ : Polynomial L := Polynomial.C (b : L) * Polynomial.X ^ (b - a)
    set m_uv := max u₀.natDegree v₀.natDegree
    have hbL : (b : L) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hv₀_deg : v₀.natDegree = b - a := by
      dsimp [v₀]; rw [Polynomial.natDegree_C_mul hbL, Polynomial.natDegree_X_pow]
    have hu₀_deg : u₀.natDegree = 0 := Polynomial.natDegree_C (a : L)
    have hm_eq : m_uv = b - a := by dsimp [m_uv]; rw [hu₀_deg, hv₀_deg, Nat.zero_max]
    have hu₀_cm : u₀.coeff m_uv = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hu₀_deg, hm_eq]; omega)
    have hv₀_cm : v₀.coeff m_uv = (b : L) := by
      dsimp [v₀]; rw [hm_eq, Polynomial.coeff_C_mul_X_pow]; simp
    change h ∣ MvPolynomial.C (v₀.coeff m_uv) * R₁L - MvPolynomial.C (u₀.coeff m_uv) * R₂L at hh_asymp
    rw [hu₀_cm, hv₀_cm, map_zero, zero_mul, sub_zero] at hh_asymp
    have hh_R₁L : h ∣ R₁L := by
      have hrew : R₁L = MvPolynomial.C (b : L)⁻¹ * (MvPolynomial.C (b : L) * R₁L) := by
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hbL, map_one, one_mul]
      rw [hrew]; exact dvd_mul_of_dvd_right hh_asymp _
    have hh_ML : h ∣ ML := dvd_trans (dvd_mul_right h h) hh_sqM
    have hpow := cusp_allDepth_common_pole_R1_min_order_lower_bound ha1 hab hcop φL ΨL
      hML hprimL hΨL0 hΨL1 hFL₁ hFL₂ hKL hh_irr hh_ML hh_R₁L
    exact hM_bound h hh_irr hh_ML hh_R₁L hpow
  · set u₀ : Polynomial L := Polynomial.C (a : L)
    set v₀ : Polynomial L := Polynomial.C (b : L) * Polynomial.X ^ (b - a)
    have hbL : (b : L) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hv₀_deg : v₀.natDegree = b - a := by
      dsimp [v₀]; rw [Polynomial.natDegree_C_mul hbL, Polynomial.natDegree_X_pow]
    have hu₀_deg : u₀.natDegree = 0 := Polynomial.natDegree_C (a : L)
    have hW₀_lt : (u₀ * v₀.derivative - v₀ * u₀.derivative).natDegree < max u₀.natDegree v₀.natDegree := by
      dsimp [u₀]
      rw [Polynomial.derivative_C, mul_zero, sub_zero, hu₀_deg, hv₀_deg, Nat.zero_max]
      refine lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) ?_
      have hv'_le := Polynomial.natDegree_derivative_le v₀
      omega
    exact absurd hm_le_W (not_le_of_gt hW₀_lt)

/-! ### 5. Concrete Multi-Stage Separation Witness (`doublePoleCommonR1Cremona`) -/

/-- Polynomial shift `(u₁, u₂) ↦ (u₁, u₂ + 1)`. -/
private def shiftY1Aut (K : Type*) [Field K] : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval ![X 0, X 1 + 1])
    (MvPolynomial.aeval ![X 0, X 1 - 1])
    (by apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp)
    (by apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp)

/-- Polynomial shift `(u₁, u₂) ↦ (u₁ + 1, u₂)`. -/
private def shiftX1Aut (K : Type*) [Field K] : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval ![X 0 + 1, X 1])
    (MvPolynomial.aeval ![X 0 - 1, X 1])
    (by apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp)
    (by apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp)

/-- Explicit multi-stage plane Cremona transformation `Ψ ∈ Cr₂(K)` whose reduced primitive inverse
is `Ψ⁻¹(u₁, u₂) = ((u₁ u₂ + 1)³ / (u₁ u₂ + 1)², (u₁ (u₁ u₂ + 1)² + 1) / (u₁ u₂ + 1)²)`. -/
def doublePoleCommonR1Cremona (K : Type*) [Field K] :
    FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K) :=
  ((laurentMonomialCremona K 1 0 2 1 (Or.inl (by norm_num))).symm.trans
    ((cremonaOfPolyAut (shiftY1Aut K)).trans
      ((laurentMonomialCremona K 1 0 2 1 (Or.inl (by norm_num))).trans
        ((cremonaOfPolyAut (shiftX1Aut K)).trans
          (laurentMonomialCremona K 1 1 1 0 (Or.inr (by norm_num))))))).symm

/-- `X 0 * X 1 + 1` is irreducible in `L[x, y]` over any field `L`. -/
theorem irreducible_X0_mul_X1_add_one {L : Type*} [Field L] :
    Irreducible (X 0 * X 1 + 1 : MvPolynomial (Fin 2) L) := by
  have hne_unit : ¬ IsUnit (X 0 * X 1 + 1 : MvPolynomial (Fin 2) L) := by
    intro hu
    rcases hu.exists_right_inv with ⟨Q, hQ⟩
    have hev := congrArg (MvPolynomial.aeval ![(1 : L), (-1 : L)]) hQ
    simp at hev
  refine ⟨hne_unit, fun a b hab => ?_⟩
  let e := MvPolynomial.finSuccEquiv L 1
  have hmap : e (X 0 * X 1 + 1 : MvPolynomial (Fin 2) L) =
      Polynomial.C (MvPolynomial.X 0) * Polynomial.X + 1 := by
    rw [map_add, map_mul, map_one, show (1 : Fin 2) = Fin.succ 0 from rfl]
    dsimp only [e]
    rw [MvPolynomial.finSuccEquiv_X_zero, MvPolynomial.finSuccEquiv_X_succ]
    ring
  have hmul : e a * e b = Polynomial.C (MvPolynomial.X 0) * Polynomial.X + 1 := by
    rw [← map_mul, ← hab, hmap]
  have hdeg_rhs : (Polynomial.C (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) L) *
      Polynomial.X + 1).natDegree = 1 := by
    have hX0 : (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) L) ≠ 0 := MvPolynomial.X_ne_zero 0
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · rw [Polynomial.natDegree_C_mul_X _ hX0]
    · rw [Polynomial.natDegree_one, Polynomial.natDegree_C_mul_X _ hX0]; omega
  have ha_ne : e a ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at hmul
    have h1 := congrArg Polynomial.natDegree hmul
    rw [Polynomial.natDegree_zero, hdeg_rhs] at h1; omega
  have hb_ne : e b ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hmul
    have h1 := congrArg Polynomial.natDegree hmul
    rw [Polynomial.natDegree_zero, hdeg_rhs] at h1; omega
  have hdeg_sum : (e a).natDegree + (e b).natDegree = 1 := by
    rw [← Polynomial.natDegree_mul ha_ne hb_ne, hmul, hdeg_rhs]
  have hcase : (e a).natDegree = 0 ∨ (e b).natDegree = 0 := by omega
  rcases hcase with ha0 | hb0
  · left
    obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp ha0
    have hc_dvd_1 : c ∣ (1 : MvPolynomial (Fin 1) L) := by
      have h0 := congrArg (fun P => P.coeff 0) hmul
      rw [← hc] at h0
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_add, Polynomial.coeff_X_zero,
        Polynomial.coeff_one_zero, mul_zero, zero_add] at h0
      exact ⟨(e b).coeff 0, h0.symm⟩
    have hc_unit : IsUnit c := isUnit_of_dvd_one hc_dvd_1
    have hea_unit : IsUnit (e a) := by rw [← hc]; exact hc_unit.map Polynomial.C
    have := hea_unit.map e.symm.toRingHom
    simpa using this
  · right
    obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hb0
    have hc_dvd_1 : c ∣ (1 : MvPolynomial (Fin 1) L) := by
      have h0 := congrArg (fun P => P.coeff 0) hmul
      rw [← hc] at h0
      simp only [Polynomial.coeff_mul_C, Polynomial.coeff_C_mul, Polynomial.coeff_add,
        Polynomial.coeff_X_zero, Polynomial.coeff_one_zero, mul_zero, zero_add] at h0
      exact ⟨(e a).coeff 0, by rw [mul_comm]; exact h0.symm⟩
    have hc_unit : IsUnit c := isUnit_of_dvd_one hc_dvd_1
    have heb_unit : IsUnit (e b) := by rw [← hc]; exact hc_unit.map Polynomial.C
    have := heb_unit.map e.symm.toRingHom
    simpa using this

/-- **Satisfiability & Separation Witness (`doublePoleCommonR1Cremona_witness`)**:
`doublePoleCommonR1Cremona K` has `M = (u₁ u₂ + 1)²`, `R₁ = (u₁ u₂ + 1)³`,
`R₂ = u₁ (u₁ u₂ + 1)² + 1`, and `numJac M R₁ R₂ = -u₁ (u₁ u₂ + 1)⁶`, satisfying:
- `¬ Squarefree M`, `¬ Squarefree (numJac M R₁ R₂)`, `∀ N, ¬ (numJac M R₁ R₂ ∣ M ^ N)`,
- `M ∣ R₁` (strictly outside all `IsRelPrime M_rep R₁` theorems),
- `numJac M R₁ R₂ ∣ X 0 * M ^ 3` with `Squarefree (X 0)`. -/
theorem doublePoleCommonR1Cremona_witness {K : Type*} [Field K] :
    let am := algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
    let Ψ := doublePoleCommonR1Cremona K
    let M : MvPolynomial (Fin 2) K := (X 0 * X 1 + 1) ^ 2
    let R₁ : MvPolynomial (Fin 2) K := (X 0 * X 1 + 1) ^ 3
    let R₂ : MvPolynomial (Fin 2) K := X 0 * (X 0 * X 1 + 1) ^ 2 + 1
    M ≠ 0 ∧ ¬ Squarefree M ∧ numJac M R₁ R₂ = -(X 0 * (X 0 * X 1 + 1) ^ 6) ∧
    ¬ Squarefree (numJac M R₁ R₂) ∧ M ∣ R₁ ∧
    (∀ N : ℕ, ¬ (numJac M R₁ R₂ ∣ M ^ N)) ∧
    (∀ d : MvPolynomial (Fin 2) K, d ∣ M → d ∣ R₁ → d ∣ R₂ → IsUnit d) ∧
    Ψ.symm (am (X 0)) = am R₁ / am M ∧
    Ψ.symm (am (X 1)) = am R₂ / am M := by
  intro am Ψ M R₁ R₂
  have hirr : Irreducible (X 0 * X 1 + 1 : MvPolynomial (Fin 2) K) := irreducible_X0_mul_X1_add_one
  have hM_ne : M ≠ 0 := pow_ne_zero 2 hirr.ne_zero
  have hnsqM : ¬ Squarefree M := fun hsq => hirr.not_isUnit (hsq _ (by dsimp [M]; rw [sq]))
  have hJ_eq : numJac M R₁ R₂ = -(X 0 * (X 0 * X 1 + 1) ^ 6) := by
    unfold numJac jacobianBracket
    dsimp only [M, R₁, R₂]
    have hpow2 : (X 0 * X 1 + 1 : MvPolynomial (Fin 2) K) ^ 2 =
        (X 0 * X 1 + 1) * (X 0 * X 1 + 1) := sq _
    have hpow3 : (X 0 * X 1 + 1 : MvPolynomial (Fin 2) K) ^ 3 =
        (X 0 * X 1 + 1) * ((X 0 * X 1 + 1) * (X 0 * X 1 + 1)) := by ring
    rw [hpow2, hpow3]
    simp [MvPolynomial.pderiv_X]
    ring
  have hnsqJ : ¬ Squarefree (numJac M R₁ R₂) := by
    rw [hJ_eq]
    intro hsq
    exact hirr.not_isUnit (hsq _ ⟨-(X 0 * (X 0 * X 1 + 1) ^ 4), by ring⟩)
  have hM_dvd_R₁ : M ∣ R₁ := ⟨X 0 * X 1 + 1, by dsimp [M, R₁]; ring⟩
  have hnJ_MN : ∀ N : ℕ, ¬ (numJac M R₁ R₂ ∣ M ^ N) := by
    intro N hd
    rw [hJ_eq] at hd
    have hX0_dvd : (X 0 : MvPolynomial (Fin 2) K) ∣ M ^ N :=
      dvd_trans ⟨-((X 0 * X 1 + 1) ^ 6), by ring⟩ hd
    have hX0_ev := congrArg (MvPolynomial.aeval ![0, (0 : K)]) (hX0_dvd.choose_spec)
    simp only [map_mul, map_pow, map_add, map_one, MvPolynomial.aeval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, zero_mul, zero_add, one_pow, M] at hX0_ev
    exact one_ne_zero hX0_ev
  have hprim : ∀ d : MvPolynomial (Fin 2) K, d ∣ M → d ∣ R₁ → d ∣ R₂ → IsUnit d := by
    intro d hdM _ hdR₂
    have h1 : (1 : MvPolynomial (Fin 2) K) = R₂ - X 0 * M := by dsimp [M, R₂]; ring
    exact isUnit_of_dvd_one (h1 ▸ dvd_sub hdR₂ (dvd_mul_of_dvd_right hdM (X 0)))
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 2) K)
    (FractionRing (MvPolynomial (Fin 2) K))
  let B₁ := laurentMonomialCremona K 1 0 2 1 (Or.inl (by norm_num))
  let A₁ := cremonaOfPolyAut (shiftY1Aut K)
  let Sh := cremonaOfPolyAut (shiftX1Aut K)
  let Mul := laurentMonomialCremona K 1 1 1 0 (Or.inr (by norm_num))
  have hB₁0 : B₁ (am (X 0)) = am (X 0) := by
    simpa using laurentMonomialCremona_X_zero K 1 0 2 1 (Or.inl (by norm_num))
  have hB₁1 : B₁ (am (X 1)) = am (X 0) ^ (2 : ℤ) * am (X 1) := by
    have h := laurentMonomialCremona_X_one K 1 0 2 1 (Or.inl (by norm_num))
    dsimp only at h; simpa using h
  have hB₁_symm0 : B₁.symm (am (X 0)) = am (X 0) := by
    apply B₁.injective; rw [AlgEquiv.apply_symm_apply, hB₁0]
  have hX0F : am (X 0) ≠ 0 :=
    fun h0 => MvPolynomial.X_ne_zero (0 : Fin 2) (hinj (h0.trans (map_zero am).symm))
  have hB₁_symm1 : B₁.symm (am (X 1)) = (am (X 0) ^ 2)⁻¹ * am (X 1) := by
    apply B₁.injective
    rw [AlgEquiv.apply_symm_apply, map_mul, map_inv₀, map_pow, hB₁0, hB₁1,
      show (am (X 0)) ^ (2 : ℤ) = am (X 0) ^ (2 : ℕ) from zpow_ofNat _ 2,
      ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hX0F), one_mul]
  have hMul0 : Mul (am (X 0)) = am (X 0) * am (X 1) := by
    have h := laurentMonomialCremona_X_zero K 1 1 1 0 (Or.inr (by norm_num))
    dsimp only at h; simpa using h
  have hMul1 : Mul (am (X 1)) = am (X 0) := by
    have h := laurentMonomialCremona_X_one K 1 1 1 0 (Or.inr (by norm_num))
    dsimp only at h; simpa using h
  have hBase_ne : am (X 0 * X 1 + 1) ≠ 0 :=
    fun h0 => hirr.ne_zero (hinj (h0.trans (map_zero am).symm))
  have hA10 : A₁ (am (X 0)) = am (X 0) := by
    dsimp only [A₁, am]; rw [cremonaOfPolyAut_algebraMap]; simp [shiftY1Aut]
  have hA11 : A₁ (am (X 1)) = am (X 1) + 1 := by
    dsimp only [A₁, am]; rw [cremonaOfPolyAut_algebraMap]; simp [shiftY1Aut]
  have hSh0 : Sh (am (X 0)) = am (X 0) + 1 := by
    dsimp only [Sh, am]; rw [cremonaOfPolyAut_algebraMap]; simp [shiftX1Aut]
  have hSh1 : Sh (am (X 1)) = am (X 1) := by
    dsimp only [Sh, am]; rw [cremonaOfPolyAut_algebraMap]; simp [shiftX1Aut]
  have hΨ0 : Ψ.symm (am (X 0)) = am R₁ / am M := by
    change Mul (Sh (B₁ (A₁ (B₁.symm (am (X 0)))))) = am R₁ / am M
    rw [hB₁_symm0, hA10, hB₁0, hSh0, map_add, map_one, hMul0]
    have h1 : am (X 0) * am (X 1) + 1 = am (X 0 * X 1 + 1) := by simp
    rw [h1]
    dsimp only [M, R₁]; simp only [map_pow]
    field_simp [hBase_ne]
  have hΨ1 : Ψ.symm (am (X 1)) = am R₂ / am M := by
    change Mul (Sh (B₁ (A₁ (B₁.symm (am (X 1)))))) = am R₂ / am M
    rw [hB₁_symm1, map_mul, map_inv₀, map_pow, hA10, hA11, map_mul, map_inv₀, map_pow,
      hB₁0, map_add, map_one, hB₁1,
      show (am (X 0)) ^ (2 : ℤ) = am (X 0) ^ (2 : ℕ) from zpow_ofNat _ 2]
    have hsimp : (am (X 0) ^ 2)⁻¹ * (am (X 0) ^ 2 * am (X 1) + 1) =
        am (X 1) + (am (X 0) ^ 2)⁻¹ := by
      rw [mul_add, mul_one, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hX0F), one_mul]
    rw [hsimp, map_add, map_inv₀, map_pow, hSh0, hSh1, map_add, map_inv₀, map_pow,
      map_add, map_one, hMul0, hMul1]
    have h1 : am (X 0) * am (X 1) + 1 = am (X 0 * X 1 + 1) := by simp
    have hBase_ne' : am (X 0) * am (X 1) + 1 ≠ 0 := by rwa [h1]
    dsimp only [M, R₂]; simp only [map_add, map_mul, map_pow, map_one]
    field_simp [hBase_ne']
  exact ⟨hM_ne, hnsqM, hJ_eq, hnsqJ, hM_dvd_R₁, hnJ_MN, hprim, hΨ0, hΨ1⟩

/-- **Unconditional All-Pre-Cremona Exclusion of `doublePoleCommonR1Cremona`** across **every**
coprime cusp curve `(w ^ a, w ^ b)` with `2 ≤ a`, `a + 2 ≤ b` (all degrees `b ≥ 5`) and **100% of
arbitrary-depth `Φ ∈ Cr₂(K)`**. -/
theorem not_isPlanarKellerPair_of_arbitrary_preCremona_doublePoleCommonR1Post_cusp
    {K : Type*} [Field K] [CharZero K]
    {a b : ℕ} (ha : 2 ≤ a) (hab2 : a + 2 ≤ b) (hcop : Nat.Coprime a b)
    (φ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    {F₁ F₂ : MvPolynomial (Fin 2) K}
    (hF₁ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₁ =
      φ (sweepFieldEmbedding (cusp_curve_wronskian_ne (K := K) (a := a) (b := b) (by omega) (by omega))
        (cusp_curve_parallel (K := K) (a := a) (b := b) (by omega) (by omega))
        (by exact fun h0 => (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (by omega : 0 < a)) : (a : K) ≠ 0) (Polynomial.C_eq_zero.mp h0))
        (doublePoleCommonR1Cremona K
          (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)))))
    (hF₂ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₂ =
      φ (sweepFieldEmbedding (cusp_curve_wronskian_ne (K := K) (a := a) (b := b) (by omega) (by omega))
        (cusp_curve_parallel (K := K) (a := a) (b := b) (by omega) (by omega))
        (by exact fun h0 => (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (by omega : 0 < a)) : (a : K) ≠ 0) (Polynomial.C_eq_zero.mp h0))
        (doublePoleCommonR1Cremona K
          (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1))))) :
    ¬ IsPlanarKellerPair F₁ F₂ := by
  obtain ⟨hM_ne, _, hJ_eq, _, _, _, hprim, hΨ0, hΨ1⟩ := doublePoleCommonR1Cremona_witness (K := K)
  have hsq_X0 : Squarefree (X 0 : MvPolynomial (Fin 2) K) := by
    intro d hd
    have hdeg : (X 0 : MvPolynomial (Fin 2) K).totalDegree = 1 := MvPolynomial.totalDegree_X 0
    rcases hd with ⟨Q, hQ⟩
    have hd_ne : d ≠ 0 := fun h0 => MvPolynomial.X_ne_zero (0 : Fin 2) (by rw [hQ, h0, zero_mul, zero_mul])
    have hQ_ne : Q ≠ 0 := fun h0 => MvPolynomial.X_ne_zero (0 : Fin 2) (by rw [hQ, h0, mul_zero])
    have hd_deg : d.totalDegree = 0 := by
      have h1 : (d * d * Q).totalDegree = d.totalDegree + d.totalDegree + Q.totalDegree := by
        rw [MvPolynomial.totalDegree_mul_of_isDomain (mul_ne_zero hd_ne hd_ne) hQ_ne,
          MvPolynomial.totalDegree_mul_of_isDomain hd_ne hd_ne]
      rw [← hQ, hdeg] at h1; omega
    have hd_C := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hd_deg
    have hc_ne : d.coeff 0 ≠ 0 := fun h0 => hd_ne (by rw [hd_C, h0, map_zero])
    rw [hd_C]; exact (Ne.isUnit hc_ne).map MvPolynomial.C
  have hJ_dvd : numJac ((X 0 * X 1 + 1 : MvPolynomial (Fin 2) K) ^ 2)
      ((X 0 * X 1 + 1) ^ 3) (X 0 * (X 0 * X 1 + 1) ^ 2 + 1) ∣
      (X 0 : MvPolynomial (Fin 2) K) * ((X 0 * X 1 + 1) ^ 2) ^ 3 := by
    rw [hJ_eq]
    exact ⟨-1, by ring⟩
  have hM_bound : ∀ P : MvPolynomial (Fin 2) (AlgebraicClosure K),
      Irreducible P →
      P ∣ MvPolynomial.map (algebraMap K (AlgebraicClosure K)) ((X 0 * X 1 + 1) ^ 2) →
      P ∣ MvPolynomial.map (algebraMap K (AlgebraicClosure K)) ((X 0 * X 1 + 1) ^ 3) →
      ¬ (P ^ (min a (b - a) + 1) ∣
          MvPolynomial.map (algebraMap K (AlgebraicClosure K)) ((X 0 * X 1 + 1) ^ 2)) := by
    intro P hP_irr hPM _ hPpow
    have hmapM : MvPolynomial.map (algebraMap K (AlgebraicClosure K)) ((X 0 * X 1 + 1) ^ 2) =
        (X 0 * X 1 + 1 : MvPolynomial (Fin 2) (AlgebraicClosure K)) ^ 2 := by
      simp
    rw [hmapM] at hPM hPpow
    have hmin_ge : 3 ≤ min a (b - a) + 1 := by omega
    have hP3 : P ^ 3 ∣ (X 0 * X 1 + 1 : MvPolynomial (Fin 2) (AlgebraicClosure K)) ^ 2 :=
      dvd_trans (pow_dvd_pow P hmin_ge) hPpow
    have hirrL : Irreducible (X 0 * X 1 + 1 : MvPolynomial (Fin 2) (AlgebraicClosure K)) :=
      irreducible_X0_mul_X1_add_one
    have hP_dvd_base : P ∣ X 0 * X 1 + 1 := hP_irr.prime.dvd_of_dvd_pow hPM
    rcases hP_dvd_base with ⟨u, hu⟩
    have hu_unit : IsUnit u := (hirrL.isUnit_or_isUnit hu).resolve_left hP_irr.not_isUnit
    rcases hP3 with ⟨Q, hQ⟩
    have hcancel : P * Q = u ^ 2 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hP_irr.ne_zero)
      calc P ^ 2 * (P * Q) = P ^ 3 * Q := by ring
        _ = (X 0 * X 1 + 1) ^ 2 := hQ.symm
        _ = (P * u) ^ 2 := by rw [hu]
        _ = P ^ 2 * u ^ 2 := by ring
    exact hP_irr.not_isUnit (isUnit_of_dvd_unit ⟨Q, hcancel.symm⟩ (hu_unit.pow 2))
  exact not_isPlanarKellerPair_of_arbitrary_twoSided_cremona_cusp_boundedPoleOrder
    ha hab2 hcop φ (doublePoleCommonR1Cremona K) hM_ne hprim hsq_X0 hJ_dvd hM_bound
    hΨ0 hΨ1 hF₁ hF₂

end

end TruthMines.PlanarJacobianCremona
