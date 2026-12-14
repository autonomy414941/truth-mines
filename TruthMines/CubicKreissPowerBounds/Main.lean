import TruthMines.CubicKreissPowerBounds.CubicMasterReduction

/-!
# Exact Quadratic (`C(2) = 4`) and Three-Dimensional (`C(3) = C_2(3) = 27 / 4`) Kreiss Power Bounds

Main theorem entry point for `TruthMines.CubicKreissPowerBounds`, uniting:

1. **Unconditional exact two-dimensional arbitrary-norm Kreiss theorem (`C(2) = 4`)**:
   - `normKreissMultiplier_eq_four_of_finrank_eq_two` (re-exported from `QuadraticSharpBanach.lean`):
     `normKreissMultiplier E = 4` for every two-dimensional complex normed space `E`, closing the
     `4 ≤ C(2) ≤ 128599 / 25920` gap left open in `TruthMines.QuadraticKreissPowerBounds`.

2. **Exact three-dimensional arbitrary-norm and Euclidean Kreiss theorems (`C(3) = C_2(3) = 27 / 4`)**
   (conditional on the compact cluster certificate predicate `CubicCompactClusterBound`, verified by
   `certificates/cubic-kreiss-power-bounds`):
   - `norm_pow_le_twentySeven_div_four_of_cubic_banach`: every `K`-Kreiss-bounded (`1 ≤ K`)
     cubic-annihilated operator `A` on any complex Banach space satisfies
     `‖A ^ k‖ ≤ (27 / 4) * K` for all `k : ℕ` (with uniform strict higher-power decay
     `‖A ^ k‖ ≤ (6749 / 1000) * K` for all `k ≥ 3`).
   - `normKreissMultiplier_eq_twentySeven_div_four_of_finrank_eq_three`: for every three-dimensional
     complex normed space `E`, `normKreissMultiplier E = 27 / 4`.
   - `euclideanKreissMultiplier3_eq_twentySeven_div_four`: `euclideanKreissMultiplier3 = 27 / 4`
     (`C_2(3) = 6.75`, improving Spijker's 1991 bound `e · 3 ≈ 8.154845` to the exact value).

3. **Strict Hilbert and 3D Euclidean supremum non-attainment**:
   - `powerSup_lt_twentySeven_div_four_of_cubic_hilbert` &
     `powerSup_lt_twentySeven_div_four_euclidean3`: on any complex Hilbert space (and in particular
     on `EuclideanSpace ℂ (Fin 3)`), no single operator attains `(27 / 4) · 𝒦(A)`:
     `powerSup A < ENNReal.ofReal ((27 / 4) * K)` for every `K ≥ 1` with `IsKreissBounded A K`, and
     `powerSup A / kreissConstant A < 27 / 4` whenever `kreissConstant A ≠ ⊤`.
-/

set_option autoImplicit false

open scoped ENNReal InnerProductSpace
open TruthMines.QuadraticKreissPowerBounds

namespace TruthMines.CubicKreissPowerBounds

section CubicBanachUpperBounds

/-- **Sharp all-power cubic Banach Kreiss theorem**: under `CubicCompactClusterBound`, every
`K`-Kreiss-bounded operator (`1 ≤ K`) on any complex Banach space `E` annihilated by a nonzero
polynomial of degree at most `3` satisfies `‖A ^ k‖ ≤ (27 / 4) * K` for all `k : ℕ`. -/
theorem norm_pow_le_twentySeven_div_four_of_cubic_banach
    (hcert : CubicCompactClusterBound)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {A : E →L[ℂ] E} {K : ℝ} (hK : 1 ≤ K) (hA : IsKreissBounded A K)
    (hcub : IsAnnihilatedByCubic A) (k : ℕ) :
    ‖A ^ k‖ ≤ (27 / 4) * K := by
  rcases k with _ | _ | _ | m
  · rw [pow_zero]
    have h1 : ‖(1 : E →L[ℂ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    linarith
  · rw [pow_one]
    have h1 := norm_le_four_mul_of_banach hK hA
    linarith
  · exact norm_sq_le_twentySeven_div_four_banach hK hA
  · exact (norm_pow_le_of_cubic_banach_ge_three hcert hK hA hcub (by omega : 3 ≤ m + 3)).trans
      (by nlinarith)

/-- On any complex normed space `E` of dimension at most `3`, every finite-Kreiss-constant operator
satisfies `powerSup A / kreissConstant A ≤ 27 / 4` (under `CubicCompactClusterBound`). -/
theorem powerSup_div_kreissConstant_le_twentySeven_div_four_of_finrank_le_three
    (hcert : CubicCompactClusterBound)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (hdim : Module.finrank ℂ E ≤ 3) (A : E →L[ℂ] E) (hfin : kreissConstant A ≠ ⊤) :
    powerSup A / kreissConstant A ≤ (27 : ℝ≥0∞) / 4 := by
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  by_cases hnt : Nontrivial E
  · set K : ℝ := (kreissConstant A).toReal
    have hA : IsKreissBounded A K := isKreissBounded_toReal hfin
    have hK1 : 1 ≤ K := one_le_of_isKreissBounded hA
    have hKpos : 0 < K := by linarith
    have hcub : IsAnnihilatedByCubic A := isAnnihilatedByCubic_of_finrank_le_three hdim A
    have hKA_eq : kreissConstant A = ENNReal.ofReal K := (ENNReal.ofReal_toReal hfin).symm
    have hpow_le : powerSup A ≤ ENNReal.ofReal ((27 / 4) * K) :=
      iSup_le fun k =>
        ENNReal.ofReal_le_ofReal
          (norm_pow_le_twentySeven_div_four_of_cubic_banach hcert hK1 hA hcub k)
    have h274 : ENNReal.ofReal (27 / 4) = (27 : ℝ≥0∞) / 4 := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4)]
      norm_num
    calc powerSup A / kreissConstant A
        ≤ ENNReal.ofReal ((27 / 4) * K) / ENNReal.ofReal K := by
          rw [hKA_eq]; exact ENNReal.div_le_div_right hpow_le (ENNReal.ofReal K)
      _ = ENNReal.ofReal (((27 / 4) * K) / K) := (ENNReal.ofReal_div_of_pos hKpos).symm
      _ = ENNReal.ofReal (27 / 4) := by rw [mul_div_cancel_right₀ _ hKpos.ne']
      _ = (27 : ℝ≥0∞) / 4 := h274
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have hpow0 : powerSup A = 0 := by
      unfold powerSup
      refine le_antisymm (iSup_le fun k => ?_) bot_le
      have h0 : A ^ k = 0 := Subsingleton.elim _ _
      simp [h0]
    rw [hpow0, ENNReal.zero_div]
    exact bot_le

/-- On any complex normed space `E` of dimension at most `3`, `normKreissMultiplier E ≤ 27 / 4`
(under `CubicCompactClusterBound`). -/
theorem normKreissMultiplier_le_twentySeven_div_four_of_finrank_le_three
    (hcert : CubicCompactClusterBound)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (hdim : Module.finrank ℂ E ≤ 3) :
    normKreissMultiplier E ≤ (27 : ℝ≥0∞) / 4 :=
  iSup_le fun A => iSup_le fun hfin =>
    powerSup_div_kreissConstant_le_twentySeven_div_four_of_finrank_le_three hcert hdim A hfin

/-- **Exact three-dimensional arbitrary-norm Kreiss multiplier theorem (`C(3) = 27 / 4`)**:
under `CubicCompactClusterBound`, every three-dimensional complex normed space `E` satisfies
`normKreissMultiplier E = 27 / 4` — the multiplier is completely independent of the choice of norm
on `ℂ³`. -/
theorem normKreissMultiplier_eq_twentySeven_div_four_of_finrank_eq_three
    (hcert : CubicCompactClusterBound)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (hdim : Module.finrank ℂ E = 3) :
    normKreissMultiplier E = (27 : ℝ≥0∞) / 4 :=
  le_antisymm
    (normKreissMultiplier_le_twentySeven_div_four_of_finrank_le_three hcert (by omega))
    (twentySeven_div_four_le_normKreissMultiplier_of_three_le_finrank (by omega))

/-- **Exact three-dimensional Euclidean Kreiss multiplier theorem (`C_2(3) = 27 / 4`)**:
under `CubicCompactClusterBound`, `euclideanKreissMultiplier3 = 27 / 4` (`6.75`, improving
Spijker's 1991 linear upper bound `e · 3 ≈ 8.154845` to the sharp value). -/
theorem euclideanKreissMultiplier3_eq_twentySeven_div_four
    (hcert : CubicCompactClusterBound) :
    euclideanKreissMultiplier3 = (27 : ℝ≥0∞) / 4 := by
  unfold euclideanKreissMultiplier3
  refine normKreissMultiplier_eq_twentySeven_div_four_of_finrank_eq_three hcert ?_
  simp

end CubicBanachUpperBounds

section StrictHilbertNonAttainment

/-- **Explicit uniform Hilbert cubic power envelope strictly below `(27 / 4) * K`**:
on any complex Hilbert space `H`, every `K`-Kreiss-bounded (`1 ≤ K`) cubic-annihilated operator `A`
satisfies
`‖A ^ k‖ ≤ max ((6749 / 1000) * K) ((27 / 4) * (1 - 1 / (9 * K ^ 2)) ^ 2 * K) < (27 / 4) * K`
uniformly across all `k : ℕ`, so the infinite supremum satisfies
`powerSup A < ENNReal.ofReal ((27 / 4) * K)`. -/
theorem powerSup_lt_twentySeven_div_four_of_cubic_hilbert
    (hcert : CubicCompactClusterBound)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : H →L[ℂ] H} {K : ℝ} (hK : 1 ≤ K) (hA : IsKreissBounded A K)
    (hcub : IsAnnihilatedByCubic A) :
    powerSup A < ENNReal.ofReal ((27 / 4) * K) := by
  have hKpos : 0 < K := by linarith
  let M : ℝ := max ((6749 / 1000) * K) ((27 / 4) * (1 - 1 / (9 * K ^ 2)) ^ 2 * K)
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity : 0 < (6749 / 1000) * K) (le_max_left _ _)
  have hM_lt : M < (27 / 4) * K := by
    refine max_lt (by linarith) ?_
    have h9K2 : (9 : ℝ) ≤ 9 * K ^ 2 := by nlinarith
    have hfrac_pos : 0 < 1 / (9 * K ^ 2) := by positivity
    have hfrac_lt1 : 1 / (9 * K ^ 2) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hpow_lt1 : (1 - 1 / (9 * K ^ 2)) ^ 2 < 1 :=
      pow_lt_one₀ (by linarith) (by linarith) (by norm_num)
    have hmul := mul_lt_mul_of_pos_left hpow_lt1 (by positivity : 0 < (27 / 4 : ℝ) * K)
    linarith
  have hall_k : ∀ k : ℕ, ‖A ^ k‖ ≤ M := by
    intro k
    rcases k with _ | _ | _ | m
    · rw [pow_zero]
      have h1 : ‖(1 : H →L[ℂ] H)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
      exact (h1.trans (by linarith : (1 : ℝ) ≤ (6749 / 1000) * K)).trans (le_max_left _ _)
    · rw [pow_one]
      have h1 := norm_le_four_mul_of_banach hK hA
      exact (h1.trans (by linarith : 4 * K ≤ (6749 / 1000) * K)).trans (le_max_left _ _)
    · have h2 := norm_pow_le_mobius_cauchy_hilbert hK hA (k := 2) (by norm_num)
      have hrew : ((2 + 1 : ℝ) ^ (2 + 1) / (2 : ℝ) ^ 2) *
          (1 - 1 / (((2 + 1 : ℝ) * K) ^ 2)) ^ 2 * K =
          (27 / 4) * (1 - 1 / (9 * K ^ 2)) ^ 2 * K := by ring
      rw [Nat.cast_ofNat] at h2
      exact (h2.trans_eq hrew).trans (le_max_right _ _)
    · exact (norm_pow_le_of_cubic_banach_ge_three hcert hK hA hcub (by omega : 3 ≤ m + 3)).trans
        (le_max_left _ _)
  have hsup_le : powerSup A ≤ ENNReal.ofReal M :=
    iSup_le fun k => ENNReal.ofReal_le_ofReal (hall_k k)
  exact lt_of_le_of_lt hsup_le
    ((ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < (27 / 4) * K)).mpr hM_lt)

/-- **Strict non-attainment on three-dimensional Euclidean space `ℂ³`**: under
`CubicCompactClusterBound`, although `euclideanKreissMultiplier3 = 27 / 4`, every single operator
`A` on `EuclideanSpace ℂ (Fin 3)` with finite Kreiss constant satisfies
`powerSup A / kreissConstant A < 27 / 4`. -/
theorem powerSup_div_kreissConstant_lt_twentySeven_div_four_euclidean3
    (hcert : CubicCompactClusterBound)
    (A : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3))
    (hfin : kreissConstant A ≠ ⊤) :
    powerSup A / kreissConstant A < (27 : ℝ≥0∞) / 4 := by
  set K : ℝ := (kreissConstant A).toReal
  have hA : IsKreissBounded A K := isKreissBounded_toReal hfin
  have hK1 : 1 ≤ K := one_le_of_isKreissBounded hA
  have hKpos : 0 < K := by linarith
  have hcub : IsAnnihilatedByCubic A :=
    isAnnihilatedByCubic_of_finrank_le_three (by simp) A
  have hKA_eq : kreissConstant A = ENNReal.ofReal K := (ENNReal.ofReal_toReal hfin).symm
  have hlt := powerSup_lt_twentySeven_div_four_of_cubic_hilbert hcert hK1 hA hcub
  have h274 : ENNReal.ofReal (27 / 4) = (27 : ℝ≥0∞) / 4 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4)]
    norm_num
  have hK_ne0 : ENNReal.ofReal K ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hKpos).ne'
  have hK_netop : ENNReal.ofReal K ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [hKA_eq, ← h274]
  have hrhs : ENNReal.ofReal (27 / 4) = ENNReal.ofReal ((27 / 4) * K) / ENNReal.ofReal K := by
    rw [← ENNReal.ofReal_div_of_pos hKpos, mul_div_cancel_right₀ _ hKpos.ne']
  rw [hrhs]
  exact ENNReal.div_lt_div_right hK_ne0 hK_netop hlt

/-- **Fixed-`K` three-dimensional Euclidean power envelope bound (`P_2(3, K) ≤ (27 / 4) K`)**:
under `CubicCompactClusterBound`, for every `K ≥ 1`,
`euclideanFixedKEnvelope3 K ≤ ENNReal.ofReal ((27 / 4) * K)`. -/
theorem euclideanFixedKEnvelope3_le_twentySeven_div_four_mul
    (hcert : CubicCompactClusterBound) {K : ℝ} (hK : 1 ≤ K) :
    euclideanFixedKEnvelope3 K ≤ ENNReal.ofReal ((27 / 4) * K) := by
  unfold euclideanFixedKEnvelope3
  refine iSup_le fun A => iSup_le fun hKA => ?_
  have hK0 : 0 ≤ K := by linarith
  have hA : IsKreissBounded A K := (kreissConstant_le_ofReal_iff hK0).mp hKA
  have hcub : IsAnnihilatedByCubic A :=
    isAnnihilatedByCubic_of_finrank_le_three (by simp) A
  exact (powerSup_lt_twentySeven_div_four_of_cubic_hilbert hcert hK hA hcub).le

end StrictHilbertNonAttainment

end TruthMines.CubicKreissPowerBounds
