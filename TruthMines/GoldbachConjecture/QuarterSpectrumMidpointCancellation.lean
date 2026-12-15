/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.GoldbachConjecture.ExceptionalCharacterMajorArcFormula

/-!
# Quarter-Spectrum Midpoint Signed-Phase Folding, Alias-Free Window Cancellation & Pointwise Exceptional-Character Goldbach Criterion

This seventeenth module of the `GoldbachConjecture` flagship campaign completes Phase 12 by
coupling the three-term exceptional-character major-arc formula of
`ExceptionalCharacterMajorArcFormula.lean` directly to `arcMainTerm` on
`fareyMajorArcs (2 * K) Q_* H` and establishing **quarter-spectrum midpoint signed-phase
cancellation**:

1. **Major-Arc Approximation Against the Three-Term Exceptional Formula**:
   - `norm_exceptionalMajorArcLocalModel_le`,
     `abs_arcMainTerm_fareyMajorArcs_sub_exceptionalModelMainTerm_le`, &
     `abs_arcMainTerm_fareyMajorArcs_sub_exceptionalThreeTerms_le`:
     bounds `|arcMainTerm M X oddVonMangoldt (fareyMajorArcs M Q_* H) N -
       (𝔖_{≤ Q_*}(N) ℐ_arch + 2 w_cross(N) 𝔖_{≤ Q_*}^{(r)}(N) ℐ_cross +
         w_diag(N) 𝔖_{≤ Q_*}^{(r)}(N) ℐ_twist)|`
     linearly in the pointwise non-exceptional major-arc approximation errors across
     `fareyMajorArcTriples Q_* H`.
2. **Exact Half- and Quarter-Spectrum Midpoint Folding on `fareyMajorArcs (2 * K) Q_* H`**:
   - `fareyMajorArcs_zero_mem`, `fareyMajorArcs_half_mem`, `fareyMajorArcs_quarter_mem`,
     `fareyMajorArcs_neg_mod_mem`, & `fareyMajorArcs_sub_from_two_mul_iff`:
     proves unconditionally that `0` (`1 ≤ Q_*`), `K` (`2 ≤ Q_*`), and `K / 2` (`4 ≤ Q_*`,
     `2 ∣ K`) belong to `fareyMajorArcs (2 * K) Q_* H`, and that `fareyMajorArcs (2 * K) Q_* H`
     is invariant under `r ↦ 2 * K - r` on `Icc 1 (2 * K - 1)` for every `Q_* ≥ 1`.
   - `sin_sq_sub_cos_sq_sub_from_two_mul` & `signedMinorArcExcess_fareyMajorArcs_eq_half_Icc`:
     folds `signedMinorArcExcess (2 * K) X w (fareyMajorArcs (2 * K) Q_* H) m` unconditionally
     onto `Icc 1 (K - 1) \ fareyMajorArcs (2 * K) Q_* H` for every `2 ≤ Q_*` without requiring
     `2 * q ≤ Q_*`.
   - `sin_sq_sub_cos_sq_oddVonMangoldt_sub_from_half` &
     `signedMinorArcExcess_fareyMajorArcs_eq_quarterSpectrum`:
     uses `S_{2K}(K - r) = -conj(S_{2K}(r))` to prove the exact midpoint reflection symmetry
     `S_{2K}(m, K - r)^2 - C_{2K}(m, K - r)^2 = S_{2K}(m, r)^2 - C_{2K}(m, r)^2` for all `m` and
     `r ≤ K`, folding `signedMinorArcExcess` **strictly onto the alias-free quarter-spectrum**
     `1 ≤ r ≤ (K - 1) / 2` whenever `4 ≤ Q_*` and `2 ∣ K`.
3. **Alias-Free Quarter-Spectrum Midpoint Window Cancellation & Pointwise Goldbach Criterion**:
   - `norm_sum_range_eChar_quarterSpectrum_le`,
     `abs_avg_sin_sq_sub_cos_sq_quarterSpectrum_le`, &
     `avg_signedMinorArcExcess_fareyMajorArcs_le_quarterSpectrum`:
     because every surviving frequency satisfies `1 ≤ r ≤ (K - 1) / 2` (`0 < π r / K < π / 2`),
     Jordan's inequality `‖e_K(-r) - 1‖ ≥ 4 r / K` eliminates the `r → K` alias singularity of the
     half-spectrum and gives a `K`-invariant `1 / (2 r L)` decay across any local window of `L`
     consecutive even midpoints `2m, 2(m + 1), …, 2(m + L - 1)`.
   - `goldbachPartition_of_exceptionalMajorArc_and_quarterSpectrum`:
     direct pointwise `GoldbachPartition (2 * m)` criterion retaining the exceptional real
     quadratic character inside the three-term major-arc main term while folding the minor-arc
     excess onto the quarter-spectrum `Icc 1 ((K - 1) / 2)`.
-/

@[expose] public noncomputable section

namespace TruthMines.GoldbachConjecture

open Finset
open scoped BigOperators ArithmeticFunction.vonMangoldt

/-! ## 1. `arcMainTerm` Approximation Against the Three-Term Exceptional Major-Arc Formula -/

/-- A priori triangle-inequality upper bound on `‖expSum M X oddVonMangoldt freq‖`. -/
theorem norm_expSum_oddVonMangoldt_le (M X freq : ℕ) :
    ‖expSum M X oddVonMangoldt freq‖ ≤ ∑ n ∈ Icc 1 (X - 1), oddVonMangoldt n := by
  unfold expSum
  calc
    ‖∑ n ∈ Icc 1 (X - 1), (oddVonMangoldt n : ℂ) * eChar M ((freq : ℤ) * (n : ℤ))‖
        ≤ ∑ n ∈ Icc 1 (X - 1),
            ‖(oddVonMangoldt n : ℂ) * eChar M ((freq : ℤ) * (n : ℤ))‖ := norm_sum_le _ _
    _ = ∑ n ∈ Icc 1 (X - 1), oddVonMangoldt n := by
      refine sum_congr rfl fun n _ => ?_
      have hnn : 0 ≤ oddVonMangoldt n := by
        unfold oddVonMangoldt coprimeVonMangoldt
        split_ifs
        · exact ArithmeticFunction.vonMangoldt_nonneg
        · exact le_rfl
      rw [norm_mul, norm_eChar, mul_one, Complex.norm_real, Real.norm_of_nonneg hnn]

/-- A priori upper bound on `‖exceptionalMajorArcLocalModel M X χ_exc q a h‖`:
for any `1 ≤ q` and any `χ_exc : DirichletCharacter ℂ r`,
`‖exceptionalMajorArcLocalModel M X χ_exc q a h‖ ≤ (X - 1) + ∑_{n = 1}^{X - 1} oddVonMangoldt n`. -/
theorem norm_exceptionalMajorArcLocalModel_le (M X : ℕ) {r : ℕ}
    (χ_exc : DirichletCharacter ℂ r) {q : ℕ} (hq : 1 ≤ q) (a : ℕ) (h : ℤ) :
    ‖exceptionalMajorArcLocalModel M X χ_exc q a h‖ ≤
      ((X - 1 : ℕ) : ℝ) + ∑ n ∈ Icc 1 (X - 1), oddVonMangoldt n := by
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have : NeZero q := ⟨hq_pos.ne'⟩
  have htot_pos : (0 : ℝ) < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq_pos)
  have htot_ge1 : (1 : ℝ) ≤ (q.totient : ℝ) := Nat.one_le_cast.mpr (Nat.totient_pos.mpr hq_pos)
  have hΛ_nn : ∀ n : ℕ, 0 ≤ oddVonMangoldt n := fun n => by
    unfold oddVonMangoldt coprimeVonMangoldt
    split_ifs
    · exact ArithmeticFunction.vonMangoldt_nonneg
    · exact le_rfl
  have hsumΛ_nn : 0 ≤ ∑ n ∈ Icc 1 (X - 1), oddVonMangoldt n :=
    sum_nonneg fun n _ => hΛ_nn n
  -- Bound `‖majorArcLocalModel M X q h‖ ≤ X - 1`.
  have hmod_le : ‖majorArcLocalModel M X q h‖ ≤ ((X - 1 : ℕ) : ℝ) := by
    unfold majorArcLocalModel
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos htot_pos]
    have hram_le : |ramanujanSum q 1| / (q.totient : ℝ) ≤ 1 := by
      rw [div_le_one htot_pos]
      by_cases hsq : Squarefree q
      · have h1 := ramanujanSum_one_sq_of_squarefree hsq
        rcases sq_eq_one_iff.mp h1 with hp | hm
        · rw [hp, abs_one]; exact htot_ge1
        · rw [hm, abs_neg, abs_one]; exact htot_ge1
      · have h0 : ramanujanSum q 1 ^ 2 = 0 := by
          rw [ramanujanSum_one_sq_eq_ite_squarefree q]; simp [hsq]
        rw [sq_eq_zero_iff.mp h0, abs_zero]; positivity
    have hflat_le : ‖flatExpSum M X h‖ ≤ ((X - 1 : ℕ) : ℝ) := by
      unfold flatExpSum
      calc
        ‖∑ n ∈ Icc 1 (X - 1), eChar M (h * (n : ℤ))‖
            ≤ ∑ n ∈ Icc 1 (X - 1), ‖eChar M (h * (n : ℤ))‖ := norm_sum_le _ _
        _ = ∑ _n ∈ Icc 1 (X - 1), (1 : ℝ) := sum_congr rfl fun _ _ => norm_eChar _ _
        _ = ((X - 1 : ℕ) : ℝ) := by
          by_cases hX1 : 1 ≤ X - 1
          · rw [sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul, mul_one]
          · have hemp : Icc 1 (X - 1) = ∅ := Icc_eq_empty_iff.mpr (by omega)
            have h0 : X - 1 = 0 := by omega
            rw [hemp, sum_empty, h0, Nat.cast_zero]
    calc
      |ramanujanSum q 1| / (q.totient : ℝ) * ‖flatExpSum M X h‖
          ≤ 1 * ((X - 1 : ℕ) : ℝ) :=
            mul_le_mul hram_le hflat_le (norm_nonneg _) zero_le_one
      _ = ((X - 1 : ℕ) : ℝ) := one_mul _
  -- Bound the exceptional Gauss-sum piece when `r ∣ q`.
  unfold exceptionalMajorArcLocalModel
  by_cases hdvd : r ∣ q
  · simp only [hdvd, ↓reduceDIte]
    have hr_pos : 0 < r := Nat.pos_of_dvd_of_pos hdvd hq_pos
    have : NeZero r := ⟨hr_pos.ne'⟩
    let χ_q : DirichletCharacter ℂ q := DirichletCharacter.changeLevel hdvd χ_exc
    have hgauss_le : ‖(1 / (q.totient : ℂ)) * dirichletGaussSum χ_q (a : ℤ)‖ ≤ 1 := by
      rw [norm_mul, one_div, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ htot_pos, mul_one,
        dirichletGaussSum_eq_sum_coprime]
      calc
        ‖∑ b ∈ (range q).filter q.Coprime, χ_q (b : ZMod q) * eChar q ((a : ℤ) * (b : ℤ))‖
            ≤ ∑ b ∈ (range q).filter q.Coprime,
                ‖χ_q (b : ZMod q) * eChar q ((a : ℤ) * (b : ℤ))‖ := norm_sum_le _ _
        _ = ∑ _b ∈ (range q).filter q.Coprime, (1 : ℝ) := by
          refine sum_congr rfl fun b hb => ?_
          rw [norm_mul, norm_eChar, mul_one, norm_dirichletCharacter_natCast]
          have hcb : q.Coprime b := (mem_filter.mp hb).2
          simp only [eq_true hcb, ↓reduceIte]
        _ = (q.totient : ℝ) := by
          rw [sum_const, nsmul_eq_mul, mul_one, ← Nat.totient_eq_card_coprime q]
    have htwist_le : ‖twistedExpSum M X χ_exc h‖ ≤ ∑ n ∈ Icc 1 (X - 1), oddVonMangoldt n := by
      unfold twistedExpSum
      calc
        ‖∑ n ∈ Icc 1 (X - 1), (oddVonMangoldt n : ℂ) * χ_exc (n : ZMod r) * eChar M (h * (n : ℤ))‖
            ≤ ∑ n ∈ Icc 1 (X - 1),
                ‖(oddVonMangoldt n : ℂ) * χ_exc (n : ZMod r) * eChar M (h * (n : ℤ))‖ :=
              norm_sum_le _ _
        _ ≤ ∑ n ∈ Icc 1 (X - 1), oddVonMangoldt n := by
          refine sum_le_sum fun n _ => ?_
          rw [norm_mul, norm_mul, norm_eChar, mul_one, Complex.norm_real,
            Real.norm_of_nonneg (hΛ_nn n), norm_dirichletCharacter_natCast]
          split_ifs
          · linarith
          · simp [hΛ_nn n]
    have hexc_le :
        ‖(1 / (q.totient : ℂ)) * dirichletGaussSum χ_q (a : ℤ) * twistedExpSum M X χ_exc h‖ ≤
          ∑ n ∈ Icc 1 (X - 1), oddVonMangoldt n := by
      rw [norm_mul]
      calc
        ‖(1 / (q.totient : ℂ)) * dirichletGaussSum χ_q (a : ℤ)‖ * ‖twistedExpSum M X χ_exc h‖
            ≤ 1 * ∑ n ∈ Icc 1 (X - 1), oddVonMangoldt n :=
              mul_le_mul hgauss_le htwist_le (norm_nonneg _) zero_le_one
        _ = ∑ n ∈ Icc 1 (X - 1), oddVonMangoldt n := one_mul _
    exact (norm_add_le _ _).trans (add_le_add hmod_le hexc_le)
  · simp only [hdvd, ↓reduceDIte, add_zero]
    linarith

/-- **Linear Perturbation Bound Between `arcMainTerm` on `fareyMajorArcs M Q_* H` and
`exceptionalMajorArcModelMainTerm`**:
whenever `1 ≤ Q_*`, `∀ q ∈ Icc 1 Q_*, q ∣ M`, and `Q_*^2 * (2 * H + 1) ≤ M`,
`|arcMainTerm M X oddVonMangoldt (fareyMajorArcs M Q_* H) N -
    exceptionalMajorArcModelMainTerm M X Q_* H N χ_exc|
  ≤ ((X - 1) + 2 * ∑_{n = 1}^{X - 1} oddVonMangoldt n) / M *
      ∑_{t ∈ fareyMajorArcTriples Q_* H}
        ‖expSum M X oddVonMangoldt (majorArcFreq M t) -
          exceptionalMajorArcLocalModel M X χ_exc t.1 t.2.1 t.2.2‖`. -/
theorem abs_arcMainTerm_fareyMajorArcs_sub_exceptionalModelMainTerm_le
    {M X Q_star H N : ℕ} (hQ : 1 ≤ Q_star)
    (hdvdM : ∀ q ∈ Icc 1 Q_star, q ∣ M)
    (hsep : Q_star ^ 2 * (2 * H + 1) ≤ M)
    {r : ℕ} (χ_exc : DirichletCharacter ℂ r) :
    |arcMainTerm M X oddVonMangoldt (fareyMajorArcs M Q_star H) N -
        exceptionalMajorArcModelMainTerm M X Q_star H N χ_exc| ≤
      (((X - 1 : ℕ) : ℝ) + 2 * (∑ n ∈ Icc 1 (X - 1), oddVonMangoldt n)) / (M : ℝ) *
        ∑ t ∈ fareyMajorArcTriples Q_star H,
          ‖expSum M X oddVonMangoldt (majorArcFreq M t) -
            exceptionalMajorArcLocalModel M X χ_exc t.1 t.2.1 t.2.2‖ := by
  have hM_pos : 0 < M := lt_of_lt_of_le (Nat.mul_pos (Nat.pow_pos hQ) (by omega)) hsep
  have hMR_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  unfold arcMainTerm arcComplexSum exceptionalMajorArcModelMainTerm fareyMajorArcs
  rw [sum_image (fareyMajorArcFreq_injOn hQ hdvdM hsep), ← Complex.sub_re,
    ← mul_sub, ← sum_sub_distrib]
  set Ψ : ℝ := ∑ n ∈ Icc 1 (X - 1), oddVonMangoldt n
  set D : ℂ := ∑ t ∈ fareyMajorArcTriples Q_star H,
    ((expSum M X oddVonMangoldt (majorArcFreq M t)) ^ 2 *
        eChar M (-((majorArcFreq M t : ℤ) * (N : ℤ))) -
      (exceptionalMajorArcLocalModel M X χ_exc t.1 t.2.1 t.2.2) ^ 2 *
        eChar M (-((majorArcFreq M t : ℤ) * (N : ℤ))))
  calc
    |((1 / (M : ℂ)) * D).re|
        ≤ ‖(1 / (M : ℂ)) * D‖ := Complex.abs_re_le_norm _
    _ = (1 / (M : ℝ)) * ‖D‖ := by
      rw [norm_mul, one_div, one_div, norm_inv, Complex.norm_natCast]
    _ ≤ (1 / (M : ℝ)) *
          ∑ t ∈ fareyMajorArcTriples Q_star H,
            ((((X - 1 : ℕ) : ℝ) + 2 * Ψ) *
              ‖expSum M X oddVonMangoldt (majorArcFreq M t) -
                exceptionalMajorArcLocalModel M X χ_exc t.1 t.2.1 t.2.2‖) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      dsimp only [D]
      refine (norm_sum_le _ _).trans (sum_le_sum fun t ht => ?_)
      have hq1 : 1 ≤ t.1 := (mem_Icc.mp (mem_fareyMajorArcTriples.mp ht).1).1
      set S : ℂ := expSum M X oddVonMangoldt (majorArcFreq M t)
      set L : ℂ := exceptionalMajorArcLocalModel M X χ_exc t.1 t.2.1 t.2.2
      have hfac : S ^ 2 * eChar M (-((majorArcFreq M t : ℤ) * (N : ℤ))) -
          L ^ 2 * eChar M (-((majorArcFreq M t : ℤ) * (N : ℤ))) =
          (S - L) * (S + L) * eChar M (-((majorArcFreq M t : ℤ) * (N : ℤ))) := by ring
      rw [hfac, norm_mul, norm_mul, norm_eChar, mul_one, mul_comm ‖S - L‖ ‖S + L‖]
      have hSL : ‖S + L‖ ≤ ((X - 1 : ℕ) : ℝ) + 2 * Ψ := by
        have hS : ‖S‖ ≤ Ψ := norm_expSum_oddVonMangoldt_le M X (majorArcFreq M t)
        have hL : ‖L‖ ≤ ((X - 1 : ℕ) : ℝ) + Ψ :=
          norm_exceptionalMajorArcLocalModel_le M X χ_exc hq1 t.2.1 t.2.2
        linarith [norm_add_le S L]
      exact mul_le_mul_of_nonneg_right hSL (norm_nonneg _)
    _ = (((X - 1 : ℕ) : ℝ) + 2 * Ψ) / (M : ℝ) *
          ∑ t ∈ fareyMajorArcTriples Q_star H,
            ‖expSum M X oddVonMangoldt (majorArcFreq M t) -
              exceptionalMajorArcLocalModel M X χ_exc t.1 t.2.1 t.2.2‖ := by
      rw [← mul_sum]
      ring

/-- **Direct `arcMainTerm` Approximation Against the Three-Term Closed-Form Exceptional Major-Arc
Main Term**: combines `abs_arcMainTerm_fareyMajorArcs_sub_exceptionalModelMainTerm_le` with
`exceptionalMajorArcModelMainTerm_eq_three_terms` for any primitive quadratic character `χ_exc`. -/
theorem abs_arcMainTerm_fareyMajorArcs_sub_exceptionalThreeTerms_le
    {M X Q_star H N : ℕ} (hQ : 1 ≤ Q_star)
    (hdvdM : ∀ q ∈ Icc 1 Q_star, q ∣ M)
    (hsep : Q_star ^ 2 * (2 * H + 1) ≤ M)
    {r : ℕ} [NeZero r] {χ_exc : DirichletCharacter ℂ r}
    (hχ : χ_exc.IsPrimitive) (hquad : χ_exc ^ 2 = 1) :
    |arcMainTerm M X oddVonMangoldt (fareyMajorArcs M Q_star H) N -
        (cutoffSingularSeries Q_star N * archimedeanKernelIntegral M X H N +
          2 * exceptionalCrossLocalFactor χ_exc N *
            coprimeCutoffSingularSeries Q_star r N * crossArchimedeanKernel M X H N χ_exc +
          exceptionalDiagLocalFactor χ_exc N *
            coprimeCutoffSingularSeries Q_star r N * twistedArchimedeanKernel M X H N χ_exc)| ≤
      (((X - 1 : ℕ) : ℝ) + 2 * (∑ n ∈ Icc 1 (X - 1), oddVonMangoldt n)) / (M : ℝ) *
        ∑ t ∈ fareyMajorArcTriples Q_star H,
          ‖expSum M X oddVonMangoldt (majorArcFreq M t) -
            exceptionalMajorArcLocalModel M X χ_exc t.1 t.2.1 t.2.2‖ := by
  have hM_pos : 0 < M := lt_of_lt_of_le (Nat.mul_pos (Nat.pow_pos hQ) (by omega)) hsep
  rw [← exceptionalMajorArcModelMainTerm_eq_three_terms hM_pos hdvdM X H N hχ hquad]
  exact abs_arcMainTerm_fareyMajorArcs_sub_exceptionalModelMainTerm_le hQ hdvdM hsep χ_exc

/-! ## 2. Exact Half- and Quarter-Spectrum Midpoint Folding on `fareyMajorArcs (2 * K) Q_* H` -/

/-- Principal frequency `0` belongs to `fareyMajorArcs M Q_* H` whenever `1 ≤ Q_*`. -/
theorem fareyMajorArcs_zero_mem {M Q_star H : ℕ} (hQ : 1 ≤ Q_star) :
    0 ∈ fareyMajorArcs M Q_star H := by
  unfold fareyMajorArcs
  refine mem_image.mpr ⟨(1, 0, 0), ?_, ?_⟩
  · rw [mem_fareyMajorArcTriples]
    exact ⟨mem_Icc.mpr ⟨le_rfl, hQ⟩, by simp,
      mem_Icc.mpr ⟨neg_nonpos.mpr (Nat.cast_nonneg H), Nat.cast_nonneg H⟩⟩
  · unfold majorArcFreq modNat
    simp

/-- Parity frequency `K` belongs to `fareyMajorArcs (2 * K) Q_* H` whenever `2 ≤ Q_*` and `0 < K`. -/
theorem fareyMajorArcs_half_mem {K Q_star H : ℕ} (hK : 0 < K) (hQ : 2 ≤ Q_star) :
    K ∈ fareyMajorArcs (2 * K) Q_star H := by
  unfold fareyMajorArcs
  refine mem_image.mpr ⟨(2, 1, 0), ?_, ?_⟩
  · rw [mem_fareyMajorArcTriples]
    refine ⟨mem_Icc.mpr ⟨by omega, hQ⟩, ?_,
      mem_Icc.mpr ⟨neg_nonpos.mpr (Nat.cast_nonneg H), Nat.cast_nonneg H⟩⟩
    exact mem_filter.mpr ⟨mem_range.mpr (by decide), by decide⟩
  · unfold majorArcFreq modNat
    dsimp only
    have hdiv2 : (2 * K) / 2 = K := Nat.mul_div_right K (by decide : 0 < 2)
    rw [hdiv2, one_mul, add_zero,
      Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]

/-- Quarter-turn frequency `K / 2` belongs to `fareyMajorArcs (2 * K) Q_* H` whenever `4 ≤ Q_*`,
`0 < K`, and `2 ∣ K` (witnessed by Farey fraction `1 / 4`). -/
theorem fareyMajorArcs_quarter_mem {K Q_star H : ℕ}
    (hK : 0 < K) (hKeven : 2 ∣ K) (hQ : 4 ≤ Q_star) :
    K / 2 ∈ fareyMajorArcs (2 * K) Q_star H := by
  rcases hKeven with ⟨L, rfl⟩
  have hL : 0 < L := by omega
  unfold fareyMajorArcs
  refine mem_image.mpr ⟨(4, 1, 0), ?_, ?_⟩
  · rw [mem_fareyMajorArcTriples]
    refine ⟨mem_Icc.mpr ⟨by omega, hQ⟩, ?_,
      mem_Icc.mpr ⟨neg_nonpos.mpr (Nat.cast_nonneg H), Nat.cast_nonneg H⟩⟩
    exact mem_filter.mpr ⟨mem_range.mpr (by decide), by decide⟩
  · unfold majorArcFreq modNat
    dsimp only
    have h4 : 2 * (2 * L) = 4 * L := by ring
    rw [h4, Nat.mul_div_right L (by decide : 0 < 4),
      Nat.mul_div_right L (by decide : 0 < 2), one_mul, add_zero,
      Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]

/-- Negation invariance `(M - r) % M ∈ fareyMajorArcs M Q_* H` whenever `0 < M` and every
`q ∈ Icc 1 Q_*` divides `M` (for **every** cutoff `Q_*`, odd or even). -/
theorem fareyMajorArcs_neg_mod_mem {M Q_star H : ℕ}
    (hM : 0 < M) (hdvdM : ∀ q ∈ Icc 1 Q_star, q ∣ M) :
    ∀ r ∈ fareyMajorArcs M Q_star H, (M - r) % M ∈ fareyMajorArcs M Q_star H := by
  intro r hr
  unfold fareyMajorArcs at hr ⊢
  rcases mem_image.mp hr with ⟨⟨q, a, h⟩, ht, rfl⟩
  rcases mem_fareyMajorArcTriples.mp ht with ⟨hq_I, ha_mem, hh_mem⟩
  dsimp only at hq_I ha_mem hh_mem
  have hq_M : q ∣ M := hdvdM q hq_I
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one (mem_Icc.mp hq_I).1
  rcases mem_filter.mp ha_mem with ⟨ha_range, ha_cop⟩
  have ha_lt : a < q := mem_range.mp ha_range
  rcases mem_Icc.mp hh_mem with ⟨hh_lo, hh_hi⟩
  have hnh_mem : -h ∈ Icc (-(H : ℤ)) (H : ℤ) := mem_Icc.mpr ⟨by omega, by omega⟩
  let a' : ℕ := if q = 1 then 0 else q - a
  refine mem_image.mpr ⟨(q, a', -h), ?_, ?_⟩
  · refine mem_fareyMajorArcTriples.mpr ⟨hq_I, mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩, hnh_mem⟩
    · dsimp [a']
      split_ifs with hq1
      · omega
      · have ha_pos : 0 < a := by
          by_contra ha0
          have ha_eq0 : a = 0 := by omega
          subst ha_eq0
          have : q = 1 := by simpa using ha_cop
          exact hq1 this
        omega
    · dsimp [a']
      split_ifs with hq1
      · subst hq1; simp
      · exact (Nat.coprime_self_sub_right ha_lt.le).mpr ha_cop
  · unfold majorArcFreq
    dsimp only
    set z : ℤ := ((a * (M / q) : ℕ) : ℤ) + h
    set z' : ℤ := ((a' * (M / q) : ℕ) : ℤ) + -h
    have hsum_mod : (z' + z) % (M : ℤ) = 0 := by
      by_cases hq1 : q = 1
      · have ha0 : a = 0 := by omega
        have ha'0 : a' = 0 := by simp [a', hq1]
        have hzz : z' + z = 0 := by simp [z, z', ha0, ha'0]
        rw [hzz, Int.zero_emod]
      · have ha'q : a' = q - a := by simp [a', hq1]
        have hMq : q * (M / q) = M := Nat.mul_div_cancel' hq_M
        have hadd_M : (q - a) * (M / q) + a * (M / q) = M := by
          calc
            (q - a) * (M / q) + a * (M / q) = (q - a + a) * (M / q) := (Nat.add_mul _ _ _).symm
            _ = q * (M / q) := by rw [Nat.sub_add_cancel ha_lt.le]
            _ = M := hMq
        have hc : (((q - a) * (M / q) : ℕ) : ℤ) + ((a * (M / q) : ℕ) : ℤ) = (M : ℤ) := by
          exact_mod_cast hadd_M
        have hzz : z' + z = (M : ℤ) := by
          change (((a' * (M / q) : ℕ) : ℤ) + -h) + (((a * (M / q) : ℕ) : ℤ) + h) = (M : ℤ)
          rw [ha'q]; linarith
        rw [hzz, Int.emod_self]
    set r₀ : ℕ := modNat M z
    have hr₀_lt : r₀ < M := mem_range.mp (modNat_mem_range hM z)
    have hr₀_cast : (r₀ : ℤ) = z % (M : ℤ) := cast_modNat hM z
    have hr'_lt : modNat M z' < M := mem_range.mp (modNat_mem_range hM z')
    have hr'_cast : ((modNat M z' : ℕ) : ℤ) = z' % (M : ℤ) := cast_modNat hM z'
    have hmod_sum : ((modNat M z' : ℕ) + r₀) % M = 0 := by
      have hZ : (((modNat M z' : ℕ) + r₀ : ℕ) : ℤ) % (M : ℤ) = 0 := by
        push_cast
        rw [hr'_cast, hr₀_cast, ← Int.add_emod, hsum_mod]
      exact_mod_cast hZ
    by_cases hr₀0 : r₀ = 0
    · rw [hr₀0] at hmod_sum ⊢
      simp only [Nat.add_zero, Nat.sub_zero, Nat.mod_self] at hmod_sum ⊢
      rwa [Nat.mod_eq_of_lt hr'_lt] at hmod_sum
    · have htarget : (M - r₀) % M = M - r₀ := Nat.mod_eq_of_lt (by omega)
      rw [htarget]
      by_cases hltM : modNat M z' + r₀ < M
      · have hm0 : (modNat M z' + r₀) % M = modNat M z' + r₀ := Nat.mod_eq_of_lt hltM
        omega
      · have hsub_eq : modNat M z' + r₀ = (modNat M z' + r₀ - M) + M := by omega
        rw [hsub_eq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hmod_sum
        omega

/-- Full-period reflection invariance `r ∈ fareyMajorArcs (2 * K) Q_* H ↔ 2 * K - r ∈ ...` on
`Icc 1 (2 * K - 1)`. -/
theorem fareyMajorArcs_sub_from_two_mul_iff {K Q_star H : ℕ}
    (hK : 0 < K) (hdvdM : ∀ q ∈ Icc 1 Q_star, q ∣ 2 * K) :
    ∀ r ∈ Icc 1 (2 * K - 1),
      (r ∈ fareyMajorArcs (2 * K) Q_star H ↔ 2 * K - r ∈ fareyMajorArcs (2 * K) Q_star H) := by
  have h2K : 0 < 2 * K := by omega
  have haux : ∀ x ∈ Icc 1 (2 * K - 1),
      x ∈ fareyMajorArcs (2 * K) Q_star H → 2 * K - x ∈ fareyMajorArcs (2 * K) Q_star H := by
    intro x hx hmem
    rcases mem_Icc.mp hx with ⟨hx1, hx2K⟩
    have hneg := fareyMajorArcs_neg_mod_mem h2K hdvdM x hmem
    rwa [Nat.mod_eq_of_lt (by omega)] at hneg
  intro r hr
  rcases mem_Icc.mp hr with ⟨hr1, hr2K⟩
  refine ⟨haux r hr, fun hmem => ?_⟩
  have hback : 2 * K - (2 * K - r) = r := by omega
  simpa [hback] using haux (2 * K - r) (mem_Icc.mpr ⟨by omega, by omega⟩) hmem

/-- Conjugation symmetry of `expSum (2 * K) X w (2 * K - r)` for **every** real weight `w`. -/
theorem expSum_sub_from_two_mul {K : ℕ} (hK : 0 < K) (X : ℕ) (w : ℕ → ℝ)
    {r : ℕ} (hr : r ≤ 2 * K) :
    expSum (2 * K) X w (2 * K - r) = (starRingEnd ℂ) (expSum (2 * K) X w r) := by
  unfold expSum
  rw [map_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [map_mul, Complex.conj_ofReal, conj_eChar]
  congr 1
  have harg : (((2 * K - r : ℕ) : ℤ) * (a : ℤ)) =
      -((r : ℤ) * (a : ℤ)) + (a : ℤ) * ((2 * K : ℕ) : ℤ) := by
    rw [Nat.cast_sub hr]; push_cast; ring
  rw [harg, eChar_add_int_mul (2 * K) (by omega)]

/-- Full-period midpoint reflection identity
`S_{2K}(m, 2K - r)^2 - C_{2K}(m, 2K - r)^2 = S_{2K}(m, r)^2 - C_{2K}(m, r)^2`
for **every** real weight `w`, midpoint `m`, and `r ≤ 2 * K`. -/
theorem sin_sq_sub_cos_sq_sub_from_two_mul {K : ℕ} (hK : 0 < K)
    (X : ℕ) (w : ℕ → ℝ) (m : ℕ) {r : ℕ} (hr : r ≤ 2 * K) :
    ambientMidpointSin (2 * K) X w m (2 * K - r) ^ 2 -
        ambientMidpointCos (2 * K) X w m (2 * K - r) ^ 2 =
      ambientMidpointSin (2 * K) X w m r ^ 2 -
        ambientMidpointCos (2 * K) X w m r ^ 2 := by
  rw [sin_sq_sub_cos_sq_eq_neg_re_sq_mul_eChar hK X w m (2 * K - r),
    sin_sq_sub_cos_sq_eq_neg_re_sq_mul_eChar hK X w m r,
    expSum_sub_from_two_mul hK X w hr]
  have hchar : eChar K (-(((2 * K - r : ℕ) : ℤ) * (m : ℤ))) =
      (starRingEnd ℂ) (eChar K (-((r : ℤ) * (m : ℤ)))) := by
    rw [conj_eChar, neg_neg]
    have harg : -(((2 * K - r : ℕ) : ℤ) * (m : ℤ)) =
        (r : ℤ) * (m : ℤ) + (-(2 * (m : ℤ))) * (K : ℤ) := by
      rw [Nat.cast_sub hr]; push_cast; ring
    rw [harg, eChar_add_int_mul K hK]
  rw [hchar]
  have hconj : (-(starRingEnd ℂ (expSum (2 * K) X w r)) ^ 2) *
      (starRingEnd ℂ) (eChar K (-((r : ℤ) * (m : ℤ)))) =
      (starRingEnd ℂ) ((-(expSum (2 * K) X w r) ^ 2) * eChar K (-((r : ℤ) * (m : ℤ)))) := by
    rw [map_mul, map_neg, map_pow]
  rw [hconj, Complex.conj_re]

/-- **General Negation-Symmetric Half-Spectrum Folding**:
for any `0 < K`, real weight `w`, and `𝓜` containing `0` and `K` that is symmetric under
`r ↦ 2 * K - r` on `Icc 1 (2 * K - 1)`,
`signedMinorArcExcess (2 * K) X w 𝓜 m =
  (1 / K) ∑_{r ∈ Icc 1 (K - 1) \ 𝓜} (S_{2K}(m, r)^2 - C_{2K}(m, r)^2)`. -/
theorem signedMinorArcExcess_eq_half_Icc {K : ℕ} (hK : 0 < K)
    (X : ℕ) (w : ℕ → ℝ) (m : ℕ) {𝓜 : Finset ℕ}
    (h0 : 0 ∈ 𝓜) (hK_mem : K ∈ 𝓜)
    (hsym : ∀ r ∈ Icc 1 (2 * K - 1), r ∈ 𝓜 ↔ 2 * K - r ∈ 𝓜) :
    signedMinorArcExcess (2 * K) X w 𝓜 m =
      (1 / (K : ℝ)) *
        ∑ r ∈ Icc 1 (K - 1) \ 𝓜,
          (ambientMidpointSin (2 * K) X w m r ^ 2 -
            ambientMidpointCos (2 * K) X w m r ^ 2) := by
  let L₁ := Icc 1 (K - 1) \ 𝓜
  let L₂ := L₁.image (fun r => 2 * K - r)
  have hpart : range (2 * K) \ 𝓜 = L₁ ∪ L₂ := by
    ext x
    simp only [mem_sdiff, mem_range, mem_union, mem_Icc, mem_image, L₁, L₂]
    constructor
    · rintro ⟨hx2K, hxnot⟩
      have hx_ne0 : x ≠ 0 := fun h => hxnot (h ▸ h0)
      have hx_neK : x ≠ K := fun h => hxnot (h ▸ hK_mem)
      by_cases hlt : x < K
      · exact Or.inl ⟨⟨by omega, by omega⟩, hxnot⟩
      · refine Or.inr ⟨2 * K - x, ⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
        intro hmem
        have hI : 2 * K - x ∈ Icc 1 (2 * K - 1) := mem_Icc.mpr ⟨by omega, by omega⟩
        have hback : 2 * K - (2 * K - x) = x := by omega
        have := (hsym (2 * K - x) hI).mp hmem
        rw [hback] at this
        exact hxnot this
    · rintro (⟨⟨hx1, hxK1⟩, hxnot⟩ | ⟨r, ⟨⟨hr1, hrK1⟩, hrnot⟩, rfl⟩)
      · exact ⟨by omega, hxnot⟩
      · refine ⟨by omega, fun hmem => ?_⟩
        exact hrnot ((hsym r (mem_Icc.mpr ⟨by omega, by omega⟩)).mpr hmem)
  have hdisj : Disjoint L₁ L₂ := by
    rw [disjoint_left]
    intro x hx1 hx2
    have h1 : x ≤ K - 1 := (mem_Icc.mp (mem_sdiff.mp hx1).1).2
    rcases mem_image.mp hx2 with ⟨r, hr, rfl⟩
    have h2 : r ≤ K - 1 := (mem_Icc.mp (mem_sdiff.mp hr).1).2
    omega
  have hinj : Set.InjOn (fun r => 2 * K - r) (L₁ : Set ℕ) := by
    intro r₁ hr₁ r₂ hr₂ heq
    have h1 : r₁ ≤ K - 1 := (mem_Icc.mp (mem_sdiff.mp hr₁).1).2
    have h2 : r₂ ≤ K - 1 := (mem_Icc.mp (mem_sdiff.mp hr₂).1).2
    dsimp only at heq
    omega
  unfold signedMinorArcExcess
  rw [hpart, sum_union hdisj]
  have hL₂ :
      ∑ x ∈ L₂, (ambientMidpointSin (2 * K) X w m x ^ 2 - ambientMidpointCos (2 * K) X w m x ^ 2) =
        ∑ r ∈ L₁, (ambientMidpointSin (2 * K) X w m r ^ 2 -
          ambientMidpointCos (2 * K) X w m r ^ 2) := by
    dsimp only [L₂]
    rw [sum_image hinj]
    refine sum_congr rfl fun r hr => ?_
    have hrK1 : r ≤ K - 1 := (mem_Icc.mp (mem_sdiff.mp hr).1).2
    exact sin_sq_sub_cos_sq_sub_from_two_mul hK X w m (by omega)
  rw [hL₂]
  have hKR : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  push_cast
  field_simp [hKR]
  ring

/-- **Unconditional Half-Spectrum Folding on `fareyMajorArcs (2 * K) Q_* H`** (`2 ≤ Q_*`, with no
`2 * q ≤ Q_*` parity restriction). -/
theorem signedMinorArcExcess_fareyMajorArcs_eq_half_Icc {K Q_star H : ℕ}
    (hK : 0 < K) (hQ : 2 ≤ Q_star) (hdvdM : ∀ q ∈ Icc 1 Q_star, q ∣ 2 * K)
    (X : ℕ) (w : ℕ → ℝ) (m : ℕ) :
    signedMinorArcExcess (2 * K) X w (fareyMajorArcs (2 * K) Q_star H) m =
      (1 / (K : ℝ)) *
        ∑ r ∈ Icc 1 (K - 1) \ fareyMajorArcs (2 * K) Q_star H,
          (ambientMidpointSin (2 * K) X w m r ^ 2 -
            ambientMidpointCos (2 * K) X w m r ^ 2) :=
  signedMinorArcExcess_eq_half_Icc hK X w m
    (fareyMajorArcs_zero_mem (by omega))
    (fareyMajorArcs_half_mem hK hQ)
    (fareyMajorArcs_sub_from_two_mul_iff hK hdvdM)

/-- **Exact Quarter-Reflection Symmetry of `oddVonMangoldt` Midpoint Phase Excess**:
because `expSum (2 * K) X oddVonMangoldt (K - r) = -conj(expSum (2 * K) X oddVonMangoldt r)`, for
every `0 < K`, `X m : ℕ`, and `r ≤ K`,
`S_{2K}(m, K - r)^2 - C_{2K}(m, K - r)^2 = S_{2K}(m, r)^2 - C_{2K}(m, r)^2`. -/
theorem sin_sq_sub_cos_sq_oddVonMangoldt_sub_from_half {K : ℕ} (hK : 0 < K)
    (X m : ℕ) {r : ℕ} (hr : r ≤ K) :
    ambientMidpointSin (2 * K) X oddVonMangoldt m (K - r) ^ 2 -
        ambientMidpointCos (2 * K) X oddVonMangoldt m (K - r) ^ 2 =
      ambientMidpointSin (2 * K) X oddVonMangoldt m r ^ 2 -
        ambientMidpointCos (2 * K) X oddVonMangoldt m r ^ 2 := by
  rw [sin_sq_sub_cos_sq_eq_neg_re_sq_mul_eChar hK X oddVonMangoldt m (K - r),
    sin_sq_sub_cos_sq_eq_neg_re_sq_mul_eChar hK X oddVonMangoldt m r,
    expSum_oddVonMangoldt_sub_from_half hK X hr, neg_sq]
  have hchar : eChar K (-(((K - r : ℕ) : ℤ) * (m : ℤ))) =
      (starRingEnd ℂ) (eChar K (-((r : ℤ) * (m : ℤ)))) := by
    rw [conj_eChar, neg_neg]
    have harg : -(((K - r : ℕ) : ℤ) * (m : ℤ)) =
        (r : ℤ) * (m : ℤ) + (-(m : ℤ)) * (K : ℤ) := by
      rw [Nat.cast_sub hr]; ring
    rw [harg, eChar_add_int_mul K hK]
  rw [hchar]
  have hconj : (-(starRingEnd ℂ (expSum (2 * K) X oddVonMangoldt r)) ^ 2) *
      (starRingEnd ℂ) (eChar K (-((r : ℤ) * (m : ℤ)))) =
      (starRingEnd ℂ)
        ((-(expSum (2 * K) X oddVonMangoldt r) ^ 2) * eChar K (-((r : ℤ) * (m : ℤ)))) := by
    rw [map_mul, map_neg, map_pow]
  rw [hconj, Complex.conj_re]

/-- **Exact Quarter-Spectrum Midpoint Folding on `fareyMajorArcs (2 * K) Q_* H`**:
whenever `4 ≤ Q_*`, `0 < K`, `2 ∣ K`, and every `q ∈ Icc 1 Q_*` divides `2 * K`, `K / 2` lies in
`fareyMajorArcs (2 * K) Q_* H` and `signedMinorArcExcess` folds **identically** onto two sums
strictly inside the alias-free quarter-spectrum `Icc 1 ((K - 1) / 2)`:
`signedMinorArcExcess (2 * K) X oddVonMangoldt (fareyMajorArcs (2 * K) Q_* H) m =
  (1 / K) ∑_{r ∈ Icc 1 ((K - 1) / 2), r ∉ 𝓜} (S_{2K}(m, r)^2 - C_{2K}(m, r)^2) +
  (1 / K) ∑_{r ∈ Icc 1 ((K - 1) / 2), K - r ∉ 𝓜} (S_{2K}(m, r)^2 - C_{2K}(m, r)^2)`. -/
theorem signedMinorArcExcess_fareyMajorArcs_eq_quarterSpectrum {K Q_star H : ℕ}
    (hK : 0 < K) (hKeven : 2 ∣ K) (hQ : 4 ≤ Q_star)
    (hdvdM : ∀ q ∈ Icc 1 Q_star, q ∣ 2 * K) (X m : ℕ) :
    let 𝓜 := fareyMajorArcs (2 * K) Q_star H
    signedMinorArcExcess (2 * K) X oddVonMangoldt 𝓜 m =
      (1 / (K : ℝ)) *
        (∑ r ∈ (Icc 1 ((K - 1) / 2)).filter (fun r => r ∉ 𝓜),
          (ambientMidpointSin (2 * K) X oddVonMangoldt m r ^ 2 -
            ambientMidpointCos (2 * K) X oddVonMangoldt m r ^ 2)) +
      (1 / (K : ℝ)) *
        (∑ r ∈ (Icc 1 ((K - 1) / 2)).filter (fun r => K - r ∉ 𝓜),
          (ambientMidpointSin (2 * K) X oddVonMangoldt m r ^ 2 -
            ambientMidpointCos (2 * K) X oddVonMangoldt m r ^ 2)) := by
  intro 𝓜
  have hhalf := signedMinorArcExcess_fareyMajorArcs_eq_half_Icc (H := H) hK (by omega) hdvdM
    X oddVonMangoldt m
  change signedMinorArcExcess (2 * K) X oddVonMangoldt 𝓜 m = _ at hhalf
  rw [hhalf, ← mul_add]
  congr 1
  have hquarter_mem : K / 2 ∈ 𝓜 := fareyMajorArcs_quarter_mem hK hKeven hQ
  rcases hKeven with ⟨L, rfl⟩
  have hL : 0 < L := by omega
  have hdiv_mid : (2 * L) / 2 = L := Nat.mul_div_right L (by decide : 0 < 2)
  have hdiv_qtr : (2 * L - 1) / 2 = L - 1 := by omega
  rw [hdiv_mid] at hquarter_mem
  rw [hdiv_qtr]
  let Q₁ := (Icc 1 (L - 1)).filter (fun r => r ∉ 𝓜)
  let B₂ := (Icc 1 (L - 1)).filter (fun r => 2 * L - r ∉ 𝓜)
  let Q₂ := B₂.image (fun r => 2 * L - r)
  have hpart : Icc 1 (2 * L - 1) \ 𝓜 = Q₁ ∪ Q₂ := by
    ext x
    simp only [mem_sdiff, mem_Icc, mem_union, mem_filter, mem_image, Q₁, Q₂, B₂]
    constructor
    · rintro ⟨⟨hx1, hxhi⟩, hxnot⟩
      have hx_neL : x ≠ L := fun h => hxnot (h ▸ hquarter_mem)
      by_cases hlt : x < L
      · exact Or.inl ⟨⟨hx1, by omega⟩, hxnot⟩
      · refine Or.inr ⟨2 * L - x, ⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
        have hback : 2 * L - (2 * L - x) = x := by omega
        rwa [hback]
    · rintro (⟨⟨hx1, hxL1⟩, hxnot⟩ | ⟨r, ⟨⟨hr1, hrL1⟩, hrnot⟩, rfl⟩)
      · exact ⟨⟨hx1, by omega⟩, hxnot⟩
      · exact ⟨⟨by omega, by omega⟩, hrnot⟩
  have hdisj : Disjoint Q₁ Q₂ := by
    rw [disjoint_left]
    intro x hx1 hx2
    have h1 : x ≤ L - 1 := (mem_Icc.mp (mem_filter.mp hx1).1).2
    rcases mem_image.mp hx2 with ⟨r, hr, rfl⟩
    have h2 : r ≤ L - 1 := (mem_Icc.mp (mem_filter.mp hr).1).2
    omega
  have hinj : Set.InjOn (fun r => 2 * L - r) (B₂ : Set ℕ) := by
    intro r₁ hr₁ r₂ hr₂ heq
    have h1 : r₁ ≤ L - 1 := (mem_Icc.mp (mem_filter.mp hr₁).1).2
    have h2 : r₂ ≤ L - 1 := (mem_Icc.mp (mem_filter.mp hr₂).1).2
    dsimp only at heq
    omega
  rw [hpart, sum_union hdisj]
  congr 1
  dsimp only [Q₂]
  rw [sum_image hinj]
  refine sum_congr rfl fun r hr => ?_
  have hrL1 : r ≤ L - 1 := (mem_Icc.mp (mem_filter.mp hr).1).2
  exact sin_sq_sub_cos_sq_oddVonMangoldt_sub_from_half hK X m (by omega)

/-- **Unified Factor-2 Quarter-Spectrum Folding for Fully Reflection-Symmetric Major Arcs**:
whenever `0 < K`, `0 ∈ 𝓜`, `K ∈ 𝓜`, `2 ∣ K → K / 2 ∈ 𝓜`, `𝓜` is symmetric under `r ↦ 2 * K - r` on
`Icc 1 (2 * K - 1)`, and `𝓜` is symmetric under `r ↦ K - r` on `Icc 1 (K - 1)` (covering both odd
and even `K`),
`signedMinorArcExcess (2 * K) X oddVonMangoldt 𝓜 m =
  (2 / K) ∑_{r ∈ Icc 1 ((K - 1) / 2) \ 𝓜} (S_{2K}(m, r)^2 - C_{2K}(m, r)^2)`. -/
theorem signedMinorArcExcess_eq_two_mul_quarterSpectrum {K : ℕ} (hK : 0 < K)
    (X m : ℕ) {𝓜 : Finset ℕ}
    (h0 : 0 ∈ 𝓜) (hK_mem : K ∈ 𝓜) (hmid : 2 ∣ K → K / 2 ∈ 𝓜)
    (hsym₂ : ∀ r ∈ Icc 1 (2 * K - 1), r ∈ 𝓜 ↔ 2 * K - r ∈ 𝓜)
    (hsym₁ : ∀ r ∈ Icc 1 (K - 1), r ∈ 𝓜 ↔ K - r ∈ 𝓜) :
    signedMinorArcExcess (2 * K) X oddVonMangoldt 𝓜 m =
      (2 / (K : ℝ)) *
        ∑ r ∈ Icc 1 ((K - 1) / 2) \ 𝓜,
          (ambientMidpointSin (2 * K) X oddVonMangoldt m r ^ 2 -
            ambientMidpointCos (2 * K) X oddVonMangoldt m r ^ 2) := by
  rw [signedMinorArcExcess_eq_half_Icc hK X oddVonMangoldt m h0 hK_mem hsym₂]
  let Q₁ := Icc 1 ((K - 1) / 2) \ 𝓜
  let Q₂ := Q₁.image (fun r => K - r)
  have hpart : Icc 1 (K - 1) \ 𝓜 = Q₁ ∪ Q₂ := by
    ext x
    simp only [mem_sdiff, mem_Icc, mem_union, mem_image, Q₁, Q₂]
    constructor
    · rintro ⟨⟨hx1, hxK1⟩, hxnot⟩
      have hne_mid : 2 * x ≠ K := by
        intro heq
        have hdvd : 2 ∣ K := ⟨x, heq.symm⟩
        have hx_div : K / 2 = x := by omega
        exact hxnot (hx_div ▸ hmid hdvd)
      by_cases hlt : 2 * x < K
      · exact Or.inl ⟨⟨hx1, by omega⟩, hxnot⟩
      · refine Or.inr ⟨K - x, ⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
        intro hmem
        have hI : K - x ∈ Icc 1 (K - 1) := mem_Icc.mpr ⟨by omega, by omega⟩
        have hback : K - (K - x) = x := by omega
        have := (hsym₁ (K - x) hI).mp hmem
        rw [hback] at this
        exact hxnot this
    · rintro (⟨⟨hx1, hxhi⟩, hxnot⟩ | ⟨r, ⟨⟨hr1, hrhi⟩, hrnot⟩, rfl⟩)
      · exact ⟨⟨hx1, by omega⟩, hxnot⟩
      · refine ⟨⟨by omega, by omega⟩, fun hmem => ?_⟩
        exact hrnot ((hsym₁ r (mem_Icc.mpr ⟨hr1, by omega⟩)).mpr hmem)
  have hdisj : Disjoint Q₁ Q₂ := by
    rw [disjoint_left]
    intro x hx1 hx2
    have h1 : x ≤ (K - 1) / 2 := (mem_Icc.mp (mem_sdiff.mp hx1).1).2
    rcases mem_image.mp hx2 with ⟨r, hr, rfl⟩
    have h2 : r ≤ (K - 1) / 2 := (mem_Icc.mp (mem_sdiff.mp hr).1).2
    omega
  have hinj : Set.InjOn (fun r => K - r) (Q₁ : Set ℕ) := by
    intro r₁ hr₁ r₂ hr₂ heq
    have h1 : r₁ ≤ (K - 1) / 2 := (mem_Icc.mp (mem_sdiff.mp hr₁).1).2
    have h2 : r₂ ≤ (K - 1) / 2 := (mem_Icc.mp (mem_sdiff.mp hr₂).1).2
    dsimp only at heq
    omega
  rw [hpart, sum_union hdisj]
  have hQ₂ :
      ∑ x ∈ Q₂,
        (ambientMidpointSin (2 * K) X oddVonMangoldt m x ^ 2 -
          ambientMidpointCos (2 * K) X oddVonMangoldt m x ^ 2) =
      ∑ r ∈ Q₁,
        (ambientMidpointSin (2 * K) X oddVonMangoldt m r ^ 2 -
          ambientMidpointCos (2 * K) X oddVonMangoldt m r ^ 2) := by
    dsimp only [Q₂]
    rw [sum_image hinj]
    refine sum_congr rfl fun r hr => ?_
    have hrhi : r ≤ (K - 1) / 2 := (mem_Icc.mp (mem_sdiff.mp hr).1).2
    exact sin_sq_sub_cos_sq_oddVonMangoldt_sub_from_half hK X m (by omega)
  rw [hQ₂]
  ring

/-! ## 3. Alias-Free Quarter-Spectrum Midpoint Window Cancellation & Pointwise Goldbach Criterion -/

/-- **Alias-Free Quarter-Spectrum Geometric Sum Bound**:
for every `0 < K`, `r ∈ Icc 1 ((K - 1) / 2)` (`0 < π r / K < π / 2`), starting midpoint `m`, and
window length `L : ℕ`,
`‖∑_{j = 0}^{L - 1} e_K(-r (m + j))‖ ≤ K / (2 r)` (with zero `r → K` alias singularity). -/
theorem norm_sum_range_eChar_quarterSpectrum_le {K r : ℕ}
    (hK : 0 < K) (hr : r ∈ Icc 1 ((K - 1) / 2)) (m L : ℕ) :
    ‖∑ j ∈ range L, eChar K (-((r : ℤ) * ((m + j : ℕ) : ℤ)))‖ ≤
      (K : ℝ) / (2 * (r : ℝ)) := by
  rcases mem_Icc.mp hr with ⟨hr1, hrhi⟩
  have hKR_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hrR_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hr1)
  set z : ℂ := eChar K (-(r : ℤ))
  have hfac :
      ∑ j ∈ range L, eChar K (-((r : ℤ) * ((m + j : ℕ) : ℤ))) =
        eChar K (-((r : ℤ) * (m : ℤ))) * ∑ j ∈ range L, z ^ j := by
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have harg : -((r : ℤ) * ((m + j : ℕ) : ℤ)) =
        -((r : ℤ) * (m : ℤ)) + (j : ℤ) * (-(r : ℤ)) := by
      push_cast; ring
    rw [harg, eChar_add, eChar_nat_mul K j (-(r : ℤ))]
  rw [hfac, norm_mul, norm_eChar, one_mul]
  have htele : (z - 1) * ∑ j ∈ range L, z ^ j = z ^ L - 1 := by
    rw [mul_sum]
    have hterm : ∀ j : ℕ, (z - 1) * z ^ j = z ^ (j + 1) - z ^ j := fun j => by ring
    simp_rw [hterm]
    rw [sum_range_sub (fun j : ℕ => z ^ j) L, pow_zero]
  have hprod_le : ‖z - 1‖ * ‖∑ j ∈ range L, z ^ j‖ ≤ 2 := by
    rw [← norm_mul, htele]
    have hz1 : ‖z‖ = 1 := norm_eChar K (-(r : ℤ))
    calc
      ‖z ^ L - 1‖ ≤ ‖z ^ L‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ‖z‖ ^ L + 1 := by rw [norm_pow, norm_one]
      _ = 2 := by rw [hz1, one_pow]; norm_num
  have h1_abs : (1 : ℤ) ≤ |-(r : ℤ)| := by
    rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg r)]
    exact_mod_cast hr1
  have h2_abs : 2 * |-(r : ℤ)| ≤ (K : ℤ) := by
    rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg r)]
    exact_mod_cast (by omega : 2 * r ≤ K)
  have hjord := norm_eChar_sub_one_ge hK h1_abs h2_abs
  have habs_cast : ((|-(r : ℤ)| : ℤ) : ℝ) = (r : ℝ) := by
    rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg r)]
    norm_cast
  rw [habs_cast] at hjord
  have h4_pos : 0 < 4 * (r : ℝ) / (K : ℝ) := by positivity
  have hmul : (4 * (r : ℝ) / (K : ℝ)) * ‖∑ j ∈ range L, z ^ j‖ ≤ 2 :=
    le_trans (mul_le_mul_of_nonneg_right hjord (norm_nonneg _)) hprod_le
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (r : ℝ))]
  have hscale : ‖∑ j ∈ range L, z ^ j‖ * (2 * (r : ℝ)) =
      ((K : ℝ) / 2) * ((4 * (r : ℝ) / (K : ℝ)) * ‖∑ j ∈ range L, z ^ j‖) := by
    field_simp [hKR_pos.ne']
    ring
  rw [hscale]
  nlinarith

/-- **Local Midpoint-Window Cancellation of Single-Frequency Sine-Minus-Cosine Excess**:
for every `0 < K`, `1 ≤ L`, real weight `w`, starting midpoint `m`, and quarter-spectrum frequency
`r ∈ Icc 1 ((K - 1) / 2)`,
`|(1 / L) ∑_{j = 0}^{L - 1} (S_{2K}(m + j, r)^2 - C_{2K}(m + j, r)^2)| ≤
  (K / (2 r L)) ‖S_{2K, X, w}(r)‖^2`. -/
theorem abs_avg_sin_sq_sub_cos_sq_quarterSpectrum_le {K r L : ℕ}
    (hK : 0 < K) (hr : r ∈ Icc 1 ((K - 1) / 2)) (hL : 1 ≤ L)
    (X : ℕ) (w : ℕ → ℝ) (m : ℕ) :
    |(1 / (L : ℝ)) *
        ∑ j ∈ range L,
          (ambientMidpointSin (2 * K) X w (m + j) r ^ 2 -
            ambientMidpointCos (2 * K) X w (m + j) r ^ 2)| ≤
      (K : ℝ) / (2 * (r : ℝ) * (L : ℝ)) * ‖expSum (2 * K) X w r‖ ^ 2 := by
  have hLR_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hL)
  have hrR_pos : (0 : ℝ) < (r : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (mem_Icc.mp hr).1)
  have hrew :
      ∑ j ∈ range L,
        (ambientMidpointSin (2 * K) X w (m + j) r ^ 2 -
          ambientMidpointCos (2 * K) X w (m + j) r ^ 2) =
      ((-(expSum (2 * K) X w r) ^ 2) *
        ∑ j ∈ range L, eChar K (-((r : ℤ) * ((m + j : ℕ) : ℤ)))).re := by
    rw [mul_sum, Complex.re_sum]
    refine sum_congr rfl fun j _ =>
      sin_sq_sub_cos_sq_eq_neg_re_sq_mul_eChar hK X w (m + j) r
  rw [hrew, abs_mul, abs_of_pos (one_div_pos.mpr hLR_pos)]
  calc
    (1 / (L : ℝ)) *
        |((-(expSum (2 * K) X w r) ^ 2) *
          ∑ j ∈ range L, eChar K (-((r : ℤ) * ((m + j : ℕ) : ℤ)))).re|
        ≤ (1 / (L : ℝ)) *
            ‖(-(expSum (2 * K) X w r) ^ 2) *
              ∑ j ∈ range L, eChar K (-((r : ℤ) * ((m + j : ℕ) : ℤ)))‖ :=
          mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by positivity)
    _ = (1 / (L : ℝ)) *
          (‖expSum (2 * K) X w r‖ ^ 2 *
            ‖∑ j ∈ range L, eChar K (-((r : ℤ) * ((m + j : ℕ) : ℤ)))‖) := by
          rw [norm_mul, norm_neg, norm_pow]
    _ ≤ (1 / (L : ℝ)) * (‖expSum (2 * K) X w r‖ ^ 2 * ((K : ℝ) / (2 * (r : ℝ)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (norm_sum_range_eChar_quarterSpectrum_le hK hr m L)
              (sq_nonneg _))
            (by positivity)
    _ = (K : ℝ) / (2 * (r : ℝ) * (L : ℝ)) * ‖expSum (2 * K) X w r‖ ^ 2 := by
          field_simp [hLR_pos.ne', hrR_pos.ne']

/-- **`K`-Invariant Local Midpoint-Window Signed-Phase Cancellation on `fareyMajorArcs`**:
averaging `signedMinorArcExcess (2 * K) X oddVonMangoldt (fareyMajorArcs (2 * K) Q_* H) (m + j)`
over any window of `L ≥ 1` consecutive even midpoints `2m, 2(m + 1), …, 2(m + L - 1)` cancels the
ambient grid modulus `K` completely:
`(1 / L) ∑_{j = 0}^{L - 1} signedMinorArcExcess (2 * K) X oddVonMangoldt 𝓜 (m + j) ≤
  (1 / (2 L)) (∑_{r ∈ Icc 1 ((K - 1) / 2), r ∉ 𝓜} ‖S_{2K}(r)‖^2 / r +
               ∑_{r ∈ Icc 1 ((K - 1) / 2), K - r ∉ 𝓜} ‖S_{2K}(r)‖^2 / r)`. -/
theorem avg_signedMinorArcExcess_fareyMajorArcs_le_quarterSpectrum {K Q_star H L : ℕ}
    (hK : 0 < K) (hKeven : 2 ∣ K) (hQ : 4 ≤ Q_star)
    (hdvdM : ∀ q ∈ Icc 1 Q_star, q ∣ 2 * K) (hL : 1 ≤ L) (X m : ℕ) :
    let 𝓜 := fareyMajorArcs (2 * K) Q_star H
    (1 / (L : ℝ)) *
        ∑ j ∈ range L, signedMinorArcExcess (2 * K) X oddVonMangoldt 𝓜 (m + j) ≤
      (1 / (2 * (L : ℝ))) *
        ((∑ r ∈ (Icc 1 ((K - 1) / 2)).filter (fun r => r ∉ 𝓜),
            ‖expSum (2 * K) X oddVonMangoldt r‖ ^ 2 / (r : ℝ)) +
          (∑ r ∈ (Icc 1 ((K - 1) / 2)).filter (fun r => K - r ∉ 𝓜),
            ‖expSum (2 * K) X oddVonMangoldt r‖ ^ 2 / (r : ℝ))) := by
  intro 𝓜
  have hKR_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hLR_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hL)
  have hpt : ∀ j ∈ range L,
      signedMinorArcExcess (2 * K) X oddVonMangoldt 𝓜 (m + j) =
        (1 / (K : ℝ)) *
          (∑ r ∈ (Icc 1 ((K - 1) / 2)).filter (fun r => r ∉ 𝓜),
            (ambientMidpointSin (2 * K) X oddVonMangoldt (m + j) r ^ 2 -
              ambientMidpointCos (2 * K) X oddVonMangoldt (m + j) r ^ 2)) +
        (1 / (K : ℝ)) *
          (∑ r ∈ (Icc 1 ((K - 1) / 2)).filter (fun r => K - r ∉ 𝓜),
            (ambientMidpointSin (2 * K) X oddVonMangoldt (m + j) r ^ 2 -
              ambientMidpointCos (2 * K) X oddVonMangoldt (m + j) r ^ 2)) :=
    fun j _ => signedMinorArcExcess_fareyMajorArcs_eq_quarterSpectrum hK hKeven hQ hdvdM X (m + j)
  rw [sum_congr rfl hpt, sum_add_distrib, ← mul_sum, ← mul_sum, mul_add]
  have hbound_sub : ∀ S : Finset ℕ, S ⊆ Icc 1 ((K - 1) / 2) →
      (1 / (L : ℝ)) *
        ((1 / (K : ℝ)) *
          ∑ j ∈ range L, ∑ r ∈ S,
            (ambientMidpointSin (2 * K) X oddVonMangoldt (m + j) r ^ 2 -
              ambientMidpointCos (2 * K) X oddVonMangoldt (m + j) r ^ 2)) ≤
      (1 / (2 * (L : ℝ))) *
        ∑ r ∈ S, ‖expSum (2 * K) X oddVonMangoldt r‖ ^ 2 / (r : ℝ) := by
    intro S hS
    rw [sum_comm]
    have hswap :
        (1 / (L : ℝ)) *
          ((1 / (K : ℝ)) *
            ∑ r ∈ S, ∑ j ∈ range L,
              (ambientMidpointSin (2 * K) X oddVonMangoldt (m + j) r ^ 2 -
                ambientMidpointCos (2 * K) X oddVonMangoldt (m + j) r ^ 2)) =
        (1 / (K : ℝ)) *
          ∑ r ∈ S,
            ((1 / (L : ℝ)) *
              ∑ j ∈ range L,
                (ambientMidpointSin (2 * K) X oddVonMangoldt (m + j) r ^ 2 -
                  ambientMidpointCos (2 * K) X oddVonMangoldt (m + j) r ^ 2)) := by
      rw [← mul_assoc, mul_comm (1 / (L : ℝ)) (1 / (K : ℝ)), mul_assoc, mul_sum]
    rw [hswap]
    calc
      (1 / (K : ℝ)) *
          ∑ r ∈ S,
            ((1 / (L : ℝ)) *
              ∑ j ∈ range L,
                (ambientMidpointSin (2 * K) X oddVonMangoldt (m + j) r ^ 2 -
                  ambientMidpointCos (2 * K) X oddVonMangoldt (m + j) r ^ 2))
          ≤ (1 / (K : ℝ)) *
              ∑ r ∈ S,
                ((K : ℝ) / (2 * (r : ℝ) * (L : ℝ)) *
                  ‖expSum (2 * K) X oddVonMangoldt r‖ ^ 2) := by
            refine mul_le_mul_of_nonneg_left (sum_le_sum fun r hr => ?_) (by positivity)
            exact (le_abs_self _).trans
              (abs_avg_sin_sq_sub_cos_sq_quarterSpectrum_le hK (hS hr) hL X oddVonMangoldt m)
      _ = (1 / (2 * (L : ℝ))) *
            ∑ r ∈ S, ‖expSum (2 * K) X oddVonMangoldt r‖ ^ 2 / (r : ℝ) := by
            rw [mul_sum, mul_sum]
            refine sum_congr rfl fun r hr => ?_
            have hrR_pos : (0 : ℝ) < (r : ℝ) :=
              Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (mem_Icc.mp (hS hr)).1)
            field_simp [hKR_pos.ne', hLR_pos.ne', hrR_pos.ne']
  rw [mul_add (1 / (2 * (L : ℝ)))]
  exact add_le_add (hbound_sub _ (filter_subset _ _)) (hbound_sub _ (filter_subset _ _))

/-- **Pointwise Exceptional-Character Major-Arc + Quarter-Spectrum Midpoint Goldbach Criterion**:
combines the exact three-term closed-form major-arc formula retaining a primitive real quadratic
character `χ_exc` (`abs_arcMainTerm_fareyMajorArcs_sub_exceptionalThreeTerms_le`) with exact
quarter-spectrum midpoint folding (`signedMinorArcExcess_fareyMajorArcs_eq_quarterSpectrum`) to
certify `GoldbachPartition (2 * m)` at any individual even target `2 * m ∈ Icc 1 X` (`3 ≤ m`). -/
theorem goldbachPartition_of_exceptionalMajorArc_and_quarterSpectrum
    {K X Q_star H m : ℕ} (hX : 1 ≤ X) (hXK : X ≤ K)
    (hKeven : 2 ∣ K) (hQ : 4 ≤ Q_star)
    (hdvdM : ∀ q ∈ Icc 1 Q_star, q ∣ 2 * K)
    (hsep : Q_star ^ 2 * (2 * H + 1) ≤ 2 * K)
    (hm3 : 3 ≤ m) (hmI : 2 * m ∈ Icc 1 X)
    {r : ℕ} [NeZero r] {χ_exc : DirichletCharacter ℂ r}
    (hχ : χ_exc.IsPrimitive) (hquad : χ_exc ^ 2 = 1)
    (hphase :
      let 𝓜 := fareyMajorArcs (2 * K) Q_star H
      (1 / (K : ℝ)) *
          (∑ freq ∈ (Icc 1 ((K - 1) / 2)).filter (fun freq => freq ∉ 𝓜),
            (ambientMidpointSin (2 * K) X oddVonMangoldt m freq ^ 2 -
              ambientMidpointCos (2 * K) X oddVonMangoldt m freq ^ 2)) +
        (1 / (K : ℝ)) *
          (∑ freq ∈ (Icc 1 ((K - 1) / 2)).filter (fun freq => K - freq ∉ 𝓜),
            (ambientMidpointSin (2 * K) X oddVonMangoldt m freq ^ 2 -
              ambientMidpointCos (2 * K) X oddVonMangoldt m freq ^ 2)) +
        (((X - 1 : ℕ) : ℝ) + 2 * (∑ n ∈ Icc 1 (X - 1), oddVonMangoldt n)) / ((2 * K : ℕ) : ℝ) *
          (∑ t ∈ fareyMajorArcTriples Q_star H,
            ‖expSum (2 * K) X oddVonMangoldt (majorArcFreq (2 * K) t) -
              exceptionalMajorArcLocalModel (2 * K) X χ_exc t.1 t.2.1 t.2.2‖) +
        2 * oddProperPrimePowSum (2 * m) * Real.log ((2 * m - 9 : ℕ) : ℝ) <
      cutoffSingularSeries Q_star (2 * m) * archimedeanKernelIntegral (2 * K) X H (2 * m) +
        2 * exceptionalCrossLocalFactor χ_exc (2 * m) *
          coprimeCutoffSingularSeries Q_star r (2 * m) *
            crossArchimedeanKernel (2 * K) X H (2 * m) χ_exc +
        exceptionalDiagLocalFactor χ_exc (2 * m) *
          coprimeCutoffSingularSeries Q_star r (2 * m) *
            twistedArchimedeanKernel (2 * K) X H (2 * m) χ_exc) :
    GoldbachPartition (2 * m) := by
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (hX.trans hXK)
  have h2K_pos : 0 < 2 * K := by omega
  have hmaj_approx := abs_arcMainTerm_fareyMajorArcs_sub_exceptionalThreeTerms_le
    (X := X) (N := 2 * m) (by omega : 1 ≤ Q_star) hdvdM hsep hχ hquad
  have hmaj_lo := (abs_le.mp hmaj_approx).1
  have hqtr := signedMinorArcExcess_fareyMajorArcs_eq_quarterSpectrum
    (H := H) hK_pos hKeven hQ hdvdM X m
  refine goldbachPartition_of_signedMinorArcExcess_lt
    (M := 2 * K) hX (by omega : 2 * X ≤ 2 * K)
    (fareyMajorArcs_subset_range (Q_star := Q_star) (H := H) h2K_pos) hm3 hmI ?_
  dsimp only at hphase hqtr
  linarith

end TruthMines.GoldbachConjecture

end
