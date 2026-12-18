import TruthMines.HigherMahlerMeasure.FejerRieszAndSchurDeflation

/-!
# Schur–Cohn Outer Preservation, Translated Stationary Rigidity, and Subgolden Parity Dichotomy

This module develops the Schur–Geronimus outer-preservation and subgolden arithmetic parity
machinery for the remaining unbalanced window of Remark 17 of M. N. Lalín and K. Sinha,
*Ramanujan J.* **26** (2011), 257–294 (DOI `10.1007/s11139-010-9278-6`):

1. **Circle energy of `conjOuterPoly` and translated stationary polynomial rigidity
   (`higherMahlerMeasure_two_conjOuterPoly_eq_half_outerPowerSumEnergy`,
   `schurDeflate_eq_of_rootMultiplicity_sub_C_mul`)**: for every `lam : Fin d → ℂ` with
   `‖lam j‖ ≤ 1`, `conjReflect d (conjOuterPoly d lam) = reflectedRootPoly d lam` and
   `2 * m_2(conjOuterPoly d lam) = outerPowerSumEnergy d lam`. Moreover, if `∏_j ‖lam j‖ < 1` and
   `conjOuterPoly d lam - C α * Q` (`Q.natDegree ≤ d - 1`, `Q.coeff 0 = 1`) vanishes at each
   `μ = lam j` to multiplicity at least `#{i | lam i = μ}`, then `α = 1 - (∏_j ‖lam j‖)^2` and
   `schurDeflate d (conjOuterPoly d lam) = Q`.
2. **Schur–Cohn disk dominance and outer preservation of `schurDeflate`
   (`norm_eval_schurDeflate_ge_on_closedUnitDisk`, `exists_conjOuterPoly_schurDeflate`,
   `realDilog_norm_schurDeflate_coeff_sq_le_higherMahlerMeasure_two`)**: whenever
   `G = conjOuterPoly d lam` (`‖lam j‖ ≤ 1`, `‖G.coeff d‖ < 1`), `schurDeflate d G` is nonvanishing
   on the open unit disk `‖z‖ < 1`, admits an outer factorization `conjOuterPoly (d - 1) μ` with
   `‖μ j‖ ≤ 1`, and satisfies `Li_2(‖(schurDeflate d G).coeff (d - 1)‖^2) ≤ 2 * m_2(schurDeflate d G)`.
3. **Schur–deflation autocorrelation expansion and subgolden arithmetic parity dichotomy
   (`mul_conjReflect_eq_schurDeflate_quadratic`, `subgolden_unbalanced_window_dichotomy`)**: splits
   the subgolden unbalanced window `|a - b| ≤ 1 ∧ 1 ≤ |a + b|` into the `2 ≤ |a + b|` four-term
   `L^2`-norm branch (`4 ≤ ∑ c_j^2`) and the `|a - b| = |a + b| = 1` sparse edge branch where
   Schwarz–Pick forces `(1 + √17) / 4 ≤ M(P₀) < φ`.
-/

set_option autoImplicit false

namespace TruthMines.HigherMahlerMeasure

open Polynomial Real Finset

/-! ## Section 1: Circle energy of `conjOuterPoly` and translated stationary rigidity -/

/-- For every `d : ℕ` and `lam : Fin d → ℂ`, the degree-`d` conjugate reflection of
`conjOuterPoly d lam` is `reflectedRootPoly d lam = ∏ j, (X - C (lam j))`. -/
theorem conjReflect_conjOuterPoly_eq_reflectedRootPoly (d : ℕ) (lam : Fin d → ℂ) :
    conjReflect d (conjOuterPoly d lam) = reflectedRootPoly d lam := by
  have hdeg : (reflectedRootPoly d lam).natDegree ≤ d :=
    (reflectedRootPoly_natDegree d lam).le
  ext k
  by_cases hkd : k ≤ d
  · rw [conjReflect_coeff _ hkd, conjOuterPoly_coeff, RingHomCompTriple.comp_apply,
      RingHom.id_apply, ← reflect_outerPoly_eq_reflectedRootPoly, coeff_reflect, revAt_le hkd]
  · push Not at hkd
    have h1 : (conjReflect d (conjOuterPoly d lam)).coeff k = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt
        ((natDegree_conjReflect_le (by simp [conjOuterPoly, natDegree_outerPoly_le])).trans_lt hkd)
    have h2 : (reflectedRootPoly d lam).coeff k = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hkd)
    rw [h1, h2]

/-- On the unit circle `‖z‖ = 1`, `‖(conjOuterPoly d lam).eval z‖ = ‖(reflectedRootPoly d lam).eval z‖`. -/
lemma norm_eval_conjOuterPoly_eq_reflectedRootPoly_on_unitCircle (d : ℕ) (lam : Fin d → ℂ)
    {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(conjOuterPoly d lam).eval z‖ = ‖(reflectedRootPoly d lam).eval z‖ := by
  have hdeg : (conjOuterPoly d lam).natDegree ≤ d := by
    dsimp [conjOuterPoly]
    exact natDegree_outerPoly_le d _
  rw [← conjReflect_conjOuterPoly_eq_reflectedRootPoly d lam,
    eval_conjReflect_on_unitCircle hdeg hz, norm_mul, norm_pow, hz, one_pow, one_mul,
    RingHomIsometric.norm_map]

/-- Every higher Mahler measure of `conjOuterPoly d lam` equals that of `reflectedRootPoly d lam`. -/
theorem higherMahlerMeasure_conjOuterPoly_eq_reflectedRootPoly (r d : ℕ) (lam : Fin d → ℂ) :
    higherMahlerMeasure r (conjOuterPoly d lam) =
      higherMahlerMeasure r (reflectedRootPoly d lam) := by
  dsimp [higherMahlerMeasure]
  refine circleAverage_congr_sphere fun z hz ↦ ?_
  have hz1 : ‖z‖ = 1 := by simpa using hz
  rw [norm_eval_conjOuterPoly_eq_reflectedRootPoly_on_unitCircle d lam hz1]

/-- When `∀ j, ‖lam j‖ ≤ 1`, `conjOuterPoly d lam` has `logMahlerMeasure = 0` (`mahlerMeasure = 1`)
and `higherMahlerMeasure 2 (conjOuterPoly d lam) = (1 / 2) * outerPowerSumEnergy d lam`. -/
theorem higherMahlerMeasure_two_conjOuterPoly_eq_half_outerPowerSumEnergy
    {d : ℕ} {lam : Fin d → ℂ} (hle1 : ∀ j : Fin d, ‖lam j‖ ≤ 1) :
    (conjOuterPoly d lam).logMahlerMeasure = 0 ∧
      higherMahlerMeasure 2 (conjOuterPoly d lam) = (1 / 2) * outerPowerSumEnergy d lam := by
  have hH_eq : reflectedRootPoly d lam = C (1 : ℂ) * ∏ j : Fin d, (X - C (lam j)) := by
    simp [reflectedRootPoly]
  have hH_M : (reflectedRootPoly d lam).mahlerMeasure = 1 := by
    dsimp [reflectedRootPoly]
    have haux : ∀ s : Finset (Fin d), (∏ j ∈ s, (X - C (lam j))).mahlerMeasure = 1 := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons j s hjs ih =>
          rw [Finset.prod_cons, Polynomial.mahlerMeasure_mul, ih, mul_one,
            Polynomial.mahlerMeasure_X_sub_C]
          exact max_eq_left (hle1 j)
    exact haux Finset.univ
  have hH_logM : (reflectedRootPoly d lam).logMahlerMeasure = 0 := by
    rw [Polynomial.logMahlerMeasure_eq_log_MahlerMeasure, hH_M, Real.log_one]
  have hG_logM : (conjOuterPoly d lam).logMahlerMeasure = 0 := by
    rw [← higherMahlerMeasure_one, higherMahlerMeasure_conjOuterPoly_eq_reflectedRootPoly,
      higherMahlerMeasure_one, hH_logM]
  refine ⟨hG_logM, ?_⟩
  rw [higherMahlerMeasure_conjOuterPoly_eq_reflectedRootPoly]
  have hm2 := higherMahlerMeasure_two_of_eq_prod_roots (a := (1 : ℂ)) one_ne_zero lam hH_eq
  rw [hH_logM] at hm2
  have hdisk : (fun j : Fin d ↦ diskRoot (lam j)) = lam := by
    funext j
    have hj := hle1 j
    simp [diskRoot, hj]
  rw [hdisk] at hm2
  linarith

/-- **Translated Stationary Outer Polynomial Rigidity**: if `1 ≤ d`, `∏_j ‖lam j‖ < 1`, `Q : ℂ[X]`
satisfies `Q.natDegree ≤ d - 1` and `Q.coeff 0 = 1`, and `conjOuterPoly d lam - C α * Q` vanishes
at each `μ = lam j` to multiplicity at least `#{i | lam i = μ}`, then
`α = 1 - (∏_j ‖lam j‖)^2`, `schurDeflate d (conjOuterPoly d lam) = Q`, and
`conjOuterPoly d lam = Q + C ((conjOuterPoly d lam).coeff d) * X * conjReflect (d - 1) Q`. -/
theorem schurDeflate_eq_of_rootMultiplicity_sub_C_mul {d : ℕ} (hd : 1 ≤ d) (lam : Fin d → ℂ)
    {Q : ℂ[X]} (hQ_deg : Q.natDegree ≤ d - 1) (hQ0 : Q.coeff 0 = 1) {α : ℂ}
    (hrho_lt : (∏ j : Fin d, ‖lam j‖) < 1)
    (hmult : ∀ μ : ℂ,
      (Finset.univ.filter fun j : Fin d ↦ lam j = μ).card ≤
        (conjOuterPoly d lam - C α * Q).rootMultiplicity μ) :
    α = ((1 - (∏ j : Fin d, ‖lam j‖) ^ 2 : ℝ) : ℂ) ∧
      schurDeflate d (conjOuterPoly d lam) = Q ∧
      conjOuterPoly d lam =
        Q + C ((conjOuterPoly d lam).coeff d) * X * conjReflect (d - 1) Q := by
  set G := conjOuterPoly d lam
  set H := reflectedRootPoly d lam
  set ρ : ℝ := ∏ j : Fin d, ‖lam j‖
  have hG_deg : G.natDegree ≤ d := by
    dsimp [G, conjOuterPoly]
    exact natDegree_outerPoly_le d _
  have hG0 : G.coeff 0 = 1 := by
    dsimp [G]
    rw [conjOuterPoly_coeff, outerPoly_coeff_zero, map_one]
  have hGd_norm : ‖G.coeff d‖ = ρ := by
    dsimp [G, ρ]
    rw [conjOuterPoly_coeff, RingHomIsometric.norm_map, norm_outerPoly_coeff_d]
  have hdvd : H ∣ (G - C α * Q) := reflectedRootPoly_dvd_of_rootMultiplicity_ge d lam hmult
  obtain ⟨R, hR⟩ := hdvd
  have hCaQ_deg : (C α * Q).natDegree ≤ d - 1 :=
    Polynomial.natDegree_C_mul_le α Q |>.trans hQ_deg
  have hdiff_deg : (G - C α * Q).natDegree ≤ d :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le hG_deg (hCaQ_deg.trans (by omega)))
  have hR_const : ∃ κ : ℂ, R = C κ := by
    by_cases hR0 : R = 0
    · exact ⟨0, by simp [hR0]⟩
    · have hH0 : H ≠ 0 := (reflectedRootPoly_monic d lam).ne_zero
      have hdeg_add : (G - C α * Q).natDegree = H.natDegree + R.natDegree := by
        rw [hR, Polynomial.natDegree_mul hH0 hR0]
      rw [reflectedRootPoly_natDegree] at hdeg_add
      have hRdeg : R.natDegree = 0 := by omega
      exact ⟨R.coeff 0, Polynomial.eq_C_of_natDegree_eq_zero hRdeg⟩
  obtain ⟨κ, rfl⟩ := hR_const
  have hH_eq : H = conjReflect d G := (conjReflect_conjOuterPoly_eq_reflectedRootPoly d lam).symm
  have hQd : Q.coeff d = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (hQ_deg.trans_lt (by omega))
  have hκ : κ = G.coeff d := by
    have h1 := congr_arg (fun p : ℂ[X] ↦ p.coeff d) hR
    rw [hH_eq] at h1
    simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, hQd, mul_zero, sub_zero,
      Polynomial.coeff_mul_C, conjReflect_coeff G (le_refl d), Nat.sub_self, hG0, map_one,
      one_mul] at h1
    exact h1.symm
  have hα : α = ((1 - ρ ^ 2 : ℝ) : ℂ) := by
    have h1 := congr_arg (fun p : ℂ[X] ↦ p.coeff 0) hR
    rw [hH_eq, hκ] at h1
    simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, hG0, hQ0, mul_one,
      Polynomial.coeff_mul_C, conjReflect_coeff G (Nat.zero_le d), Nat.sub_zero] at h1
    have hnorm_sq : starRingEnd ℂ (G.coeff d) * G.coeff d = ((ρ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hGd_norm]
    rw [hnorm_sq] at h1
    rw [Complex.ofReal_sub, Complex.ofReal_one]
    linear_combination -h1
  have hρ_nonneg : 0 ≤ ρ := Finset.prod_nonneg fun j _ ↦ norm_nonneg (lam j)
  have h1_pos : 0 < 1 - ρ ^ 2 := by nlinarith
  have h1_ne : ((1 - ρ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h1_pos.ne'
  have hschur : schurDeflate d G = Q := by
    have hsub_eq : G - C (G.coeff d) * conjReflect d G = C α * Q := by
      have hmul : H * C κ = C (G.coeff d) * conjReflect d G := by
        rw [hH_eq, hκ, mul_comm]
      linear_combination hR + hmul
    dsimp [schurDeflate]
    rw [hGd_norm, hsub_eq, hα, ← mul_assoc, ← map_mul]
    have hinv : (((1 - ρ ^ 2)⁻¹ : ℝ) : ℂ) * ((1 - ρ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, inv_mul_cancel₀ h1_pos.ne', Complex.ofReal_one]
    rw [hinv, map_one, one_mul]
  refine ⟨hα, hschur, ?_⟩
  have hGd_lt1 : ‖G.coeff d‖ < 1 := by rwa [hGd_norm]
  have hdecomp := (eq_schurDeflate_add_C_mul_X_mul_conjReflect hd hG_deg hG0 hGd_lt1).1
  rwa [hschur] at hdecomp

/-! ## Section 2: Schur–Cohn disk dominance and outer preservation of `schurDeflate` -/

/-- On the closed unit disk `‖z‖ ≤ 1`, `‖(reflectedRootPoly d lam).eval z‖ ≤ ‖(conjOuterPoly d lam).eval z‖`
whenever `∀ j, ‖lam j‖ ≤ 1`. -/
lemma norm_eval_reflectedRootPoly_le_conjOuterPoly {d : ℕ} {lam : Fin d → ℂ}
    (hle1 : ∀ j : Fin d, ‖lam j‖ ≤ 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖(reflectedRootPoly d lam).eval z‖ ≤ ‖(conjOuterPoly d lam).eval z‖ := by
  dsimp [reflectedRootPoly, conjOuterPoly, outerPoly]
  rw [Polynomial.eval_prod, Polynomial.eval_prod, norm_prod, norm_prod]
  gcongr with j
  simp only [eval_sub, eval_X, eval_C, eval_one, eval_mul]
  have hid := norm_one_sub_conj_mul_sq_sub_norm_sub_sq (lam j) z
  have h1 : 0 ≤ 1 - ‖lam j‖ ^ 2 := by nlinarith [hle1 j, norm_nonneg (lam j)]
  have h2 : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [hz, norm_nonneg z]
  have hsq : ‖z - lam j‖ ^ 2 ≤ ‖1 - starRingEnd ℂ (lam j) * z‖ ^ 2 := by
    nlinarith [hid, mul_nonneg h1 h2]
  nlinarith [norm_nonneg (z - lam j), norm_nonneg (1 - starRingEnd ℂ (lam j) * z)]

/-- `conjOuterPoly d lam` is strictly nonvanishing on the open unit disk `‖z‖ < 1` whenever
`∀ j, ‖lam j‖ ≤ 1`. -/
lemma eval_conjOuterPoly_ne_zero_of_norm_lt_one {d : ℕ} {lam : Fin d → ℂ}
    (hle1 : ∀ j : Fin d, ‖lam j‖ ≤ 1) {z : ℂ} (hz : ‖z‖ < 1) :
    (conjOuterPoly d lam).eval z ≠ 0 := by
  dsimp [conjOuterPoly, outerPoly]
  rw [Polynomial.eval_prod]
  refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
  simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X]
  intro h0
  have heq : starRingEnd ℂ (lam j) * z = 1 := (sub_eq_zero.mp h0).symm
  have hn : ‖starRingEnd ℂ (lam j) * z‖ = 1 := by rw [heq, norm_one]
  rw [norm_mul, RingHomIsometric.norm_map] at hn
  have hlt : ‖lam j‖ * ‖z‖ < 1 :=
    (mul_le_mul_of_nonneg_right (hle1 j) (norm_nonneg z)).trans_lt (by rwa [one_mul])
  linarith

/-- **Schur–Cohn closed-disk lower bound on `schurDeflate`**: for `G = conjOuterPoly d lam` with
`∀ j, ‖lam j‖ ≤ 1` and `‖G.coeff d‖ < 1`, every `z : ℂ` with `‖z‖ ≤ 1` satisfies
`(1 + ‖G.coeff d‖)⁻¹ * ‖G.eval z‖ ≤ ‖(schurDeflate d G).eval z‖`. -/
theorem norm_eval_schurDeflate_ge_on_closedUnitDisk {d : ℕ} {lam : Fin d → ℂ}
    (hle1 : ∀ j : Fin d, ‖lam j‖ ≤ 1)
    (hGd : ‖(conjOuterPoly d lam).coeff d‖ < 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    (1 + ‖(conjOuterPoly d lam).coeff d‖)⁻¹ *
        ‖(conjOuterPoly d lam).eval z‖ ≤
      ‖(schurDeflate d (conjOuterPoly d lam)).eval z‖ := by
  set G := conjOuterPoly d lam
  set ρ : ℝ := ‖G.coeff d‖
  have hρ_nonneg : 0 ≤ ρ := norm_nonneg _
  have h1_pos : 0 < 1 - ρ ^ 2 := by nlinarith
  have hcr_le : ‖(conjReflect d G).eval z‖ ≤ ‖G.eval z‖ := by
    rw [conjReflect_conjOuterPoly_eq_reflectedRootPoly d lam]
    exact norm_eval_reflectedRootPoly_le_conjOuterPoly hle1 hz
  have htri : (1 - ρ) * ‖G.eval z‖ ≤ ‖G.eval z - G.coeff d * (conjReflect d G).eval z‖ := by
    have hsub := norm_sub_norm_le (G.eval z) (G.coeff d * (conjReflect d G).eval z)
    rw [norm_mul] at hsub
    have hmul : ρ * ‖(conjReflect d G).eval z‖ ≤ ρ * ‖G.eval z‖ :=
      mul_le_mul_of_nonneg_left hcr_le hρ_nonneg
    dsimp [ρ] at hmul ⊢
    linarith
  have hev : ‖(schurDeflate d G).eval z‖ =
      (1 - ρ ^ 2)⁻¹ * ‖G.eval z - G.coeff d * (conjReflect d G).eval z‖ := by
    dsimp [schurDeflate]
    change ‖(C (((1 - ρ ^ 2)⁻¹ : ℝ) : ℂ) * (G - C (G.coeff d) * conjReflect d G)).eval z‖ = _
    simp only [eval_mul, eval_sub, eval_C, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr h1_pos)]
  rw [hev]
  have hfac : (1 - ρ ^ 2)⁻¹ * (1 - ρ) = (1 + ρ)⁻¹ := by
    have h1p : 1 + ρ ≠ 0 := by linarith
    have h1m : 1 - ρ ^ 2 ≠ 0 := h1_pos.ne'
    rw [inv_mul_eq_div, inv_eq_one_div, div_eq_div_iff h1m h1p]
    ring
  calc
    (1 + ρ)⁻¹ * ‖G.eval z‖
      = (1 - ρ ^ 2)⁻¹ * ((1 - ρ) * ‖G.eval z‖) := by rw [← hfac]; ring
    _ ≤ (1 - ρ ^ 2)⁻¹ * ‖G.eval z - G.coeff d * (conjReflect d G).eval z‖ :=
        mul_le_mul_of_nonneg_left htri (inv_pos.mpr h1_pos).le

/-- **Open-disk nonvanishing of `schurDeflate`**: for `G = conjOuterPoly d lam` with
`∀ j, ‖lam j‖ ≤ 1` and `‖G.coeff d‖ < 1`, `(schurDeflate d G).eval z ≠ 0` for all `‖z‖ < 1`. -/
theorem eval_schurDeflate_ne_zero_of_norm_lt_one {d : ℕ} {lam : Fin d → ℂ}
    (hle1 : ∀ j : Fin d, ‖lam j‖ ≤ 1)
    (hGd : ‖(conjOuterPoly d lam).coeff d‖ < 1) {z : ℂ} (hz : ‖z‖ < 1) :
    (schurDeflate d (conjOuterPoly d lam)).eval z ≠ 0 := by
  have hG_ne : (conjOuterPoly d lam).eval z ≠ 0 :=
    eval_conjOuterPoly_ne_zero_of_norm_lt_one hle1 hz
  have hpos : 0 < (1 + ‖(conjOuterPoly d lam).coeff d‖)⁻¹ * ‖(conjOuterPoly d lam).eval z‖ :=
    mul_pos (inv_pos.mpr (by linarith [norm_nonneg ((conjOuterPoly d lam).coeff d)]))
      (norm_pos_iff.mpr hG_ne)
  have hge := norm_eval_schurDeflate_ge_on_closedUnitDisk hle1 hGd hz.le
  exact norm_pos_iff.mp (hpos.trans_le hge)

private lemma conjOuterPoly_pad_zeros {k : ℕ} (ν : Fin k → ℂ) :
    ∀ t : ℕ,
      conjOuterPoly (k + t) (fun j : Fin (k + t) ↦ if h : (j : ℕ) < k then ν ⟨j, h⟩ else 0) =
        conjOuterPoly k ν
  | 0 => by
      dsimp [conjOuterPoly, outerPoly]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hj : (j : ℕ) < k := j.isLt
      simp [hj]
  | t + 1 => by
      change conjOuterPoly ((k + t) + 1)
          (fun j : Fin ((k + t) + 1) ↦ if h : (j : ℕ) < k then ν ⟨j, h⟩ else 0) =
        conjOuterPoly k ν
      dsimp [conjOuterPoly, outerPoly]
      rw [Fin.prod_univ_castSucc]
      have hlast : ¬ ((Fin.last (k + t) : ℕ) < k) := by simp
      simp only [hlast, ↓reduceDIte, map_zero, zero_mul, sub_zero, mul_one]
      exact conjOuterPoly_pad_zeros ν t

/-- **Universal outer polynomial representation on `ℂ[X]`**: every polynomial `Q : ℂ[X]` with
`Q.natDegree ≤ m`, `Q.coeff 0 = 1`, and `∀ z, ‖z‖ < 1 → Q.eval z ≠ 0` admits a factorization
`Q = conjOuterPoly m μ` for some `μ : Fin m → ℂ` with `∀ j, ‖μ j‖ ≤ 1`. -/
theorem exists_conjOuterPoly_of_eval_ne_zero_on_unitDisk {m : ℕ} {Q : ℂ[X]}
    (hdeg : Q.natDegree ≤ m) (hQ0 : Q.coeff 0 = 1)
    (hne : ∀ z : ℂ, ‖z‖ < 1 → Q.eval z ≠ 0) :
    ∃ μ : Fin m → ℂ, (∀ j : Fin m, ‖μ j‖ ≤ 1) ∧ Q = conjOuterPoly m μ := by
  have hQ_ne : Q ≠ 0 := by
    intro h0
    simp [h0] at hQ0
  set k := Q.natDegree
  let r : Fin k → ℂ := polyRoots Q
  have hQ_fac : Q = C Q.leadingCoeff * ∏ i : Fin k, (X - C (r i)) :=
    eq_C_leadingCoeff_mul_prod_polyRoots hQ_ne
  have hr_ge1 : ∀ i : Fin k, 1 ≤ ‖r i‖ := by
    intro i
    by_contra hlt
    push Not at hlt
    have hev0 : Q.eval (r i) = 0 := by
      rw [hQ_fac, eval_mul, eval_C, Polynomial.eval_prod]
      refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) ?_)
      simp
    exact hne (r i) hlt hev0
  have hr_ne0 : ∀ i : Fin k, r i ≠ 0 := fun i h0 ↦ by
    have h1 := hr_ge1 i
    rw [h0, norm_zero] at h1
    linarith
  have hconst_prod : Q.leadingCoeff * (∏ i : Fin k, (-r i)) = 1 := by
    have hev := congr_arg (fun p : ℂ[X] ↦ p.eval 0) hQ_fac
    rw [← Polynomial.coeff_zero_eq_eval_zero, hQ0] at hev
    simp only [eval_mul, eval_C, Polynomial.eval_prod, eval_sub, eval_X, zero_sub] at hev
    exact hev.symm
  let ν : Fin k → ℂ := fun i ↦ starRingEnd ℂ ((r i)⁻¹)
  have hν_le1 : ∀ i : Fin k, ‖ν i‖ ≤ 1 := by
    intro i
    dsimp [ν]
    rw [RingHomIsometric.norm_map, norm_inv]
    exact inv_le_one_of_one_le₀ (hr_ge1 i)
  have hQ_eq_k : Q = conjOuterPoly k ν := by
    have hfactor : ∀ i : Fin k,
        X - C (r i) = C (-r i) * (1 - C (starRingEnd ℂ (ν i)) * X) := by
      intro i
      have hconj : starRingEnd ℂ (ν i) = (r i)⁻¹ := by
        dsimp [ν]
        simp
      rw [hconj]
      have hmul : (-r i) * (r i)⁻¹ = -1 := by
        rw [neg_mul, mul_inv_cancel₀ (hr_ne0 i)]
      calc
        X - C (r i) = C (1 : ℂ) * X - C (r i) := by rw [map_one, one_mul]
        _ = C (-((-r i) * (r i)⁻¹)) * X + C (-r i) := by
              rw [hmul, neg_neg, sub_eq_add_neg, ← map_neg]
        _ = C (-r i) * (1 - C ((r i)⁻¹) * X) := by
              simp only [map_neg, map_mul]
              ring
    conv_lhs => rw [hQ_fac]
    have hprod_split : (∏ i : Fin k, (X - C (r i))) =
        C (∏ i : Fin k, (-r i)) * ∏ i : Fin k, (1 - C (starRingEnd ℂ (ν i)) * X) := by
      calc
        (∏ i : Fin k, (X - C (r i)))
          = ∏ i : Fin k, (C (-r i) * (1 - C (starRingEnd ℂ (ν i)) * X)) :=
              Finset.prod_congr rfl fun i _ ↦ hfactor i
        _ = (∏ i : Fin k, C (-r i)) * ∏ i : Fin k, (1 - C (starRingEnd ℂ (ν i)) * X) :=
              Finset.prod_mul_distrib
        _ = C (∏ i : Fin k, (-r i)) * ∏ i : Fin k, (1 - C (starRingEnd ℂ (ν i)) * X) := by
              rw [map_prod]
    rw [hprod_split, ← mul_assoc, ← map_mul, hconst_prod, map_one, one_mul]
    rfl
  obtain ⟨t, hmt⟩ := Nat.exists_eq_add_of_le hdeg
  let μ : Fin m → ℂ := fun j ↦ if h : (j : ℕ) < k then ν ⟨j, h⟩ else 0
  refine ⟨μ, fun j ↦ ?_, ?_⟩
  · dsimp [μ]
    split_ifs with h
    · exact hν_le1 ⟨j, h⟩
    · simp
  · subst hmt
    rw [hQ_eq_k, ← conjOuterPoly_pad_zeros ν t]

/-- **Outer preservation of `schurDeflate`**: for `1 ≤ d` and `G = conjOuterPoly d lam` with
`∀ j, ‖lam j‖ ≤ 1` and `‖G.coeff d‖ < 1`, `schurDeflate d G` admits an outer representation
`schurDeflate d G = conjOuterPoly (d - 1) μ` with `∀ j, ‖μ j‖ ≤ 1`. -/
theorem exists_conjOuterPoly_schurDeflate {d : ℕ} (hd : 1 ≤ d) {lam : Fin d → ℂ}
    (hle1 : ∀ j : Fin d, ‖lam j‖ ≤ 1)
    (hGd : ‖(conjOuterPoly d lam).coeff d‖ < 1) :
    ∃ μ : Fin (d - 1) → ℂ,
      (∀ j : Fin (d - 1), ‖μ j‖ ≤ 1) ∧
        schurDeflate d (conjOuterPoly d lam) = conjOuterPoly (d - 1) μ := by
  set G := conjOuterPoly d lam
  have hG_deg : G.natDegree ≤ d := by
    dsimp [G, conjOuterPoly]
    exact natDegree_outerPoly_le d _
  have hG0 : G.coeff 0 = 1 := by
    dsimp [G]
    rw [conjOuterPoly_coeff, outerPoly_coeff_zero, map_one]
  exact exists_conjOuterPoly_of_eval_ne_zero_on_unitDisk
    (natDegree_schurDeflate_le hd hG_deg hG0)
    (schurDeflate_coeff_zero hG0 hGd)
    (fun z hz ↦ eval_schurDeflate_ne_zero_of_norm_lt_one hle1 hGd hz)

/-- **Dilogarithm energy bound on `schurDeflate`**: for `2 ≤ d` and `G = conjOuterPoly d lam` with
`∀ j, ‖lam j‖ ≤ 1` and `‖G.coeff d‖ < 1`,
`realDilog (‖(schurDeflate d G).coeff (d - 1)‖ ^ 2) ≤ 2 * higherMahlerMeasure 2 (schurDeflate d G)`. -/
theorem realDilog_norm_schurDeflate_coeff_sq_le_higherMahlerMeasure_two
    {d : ℕ} (hd2 : 2 ≤ d) {lam : Fin d → ℂ}
    (hle1 : ∀ j : Fin d, ‖lam j‖ ≤ 1)
    (hGd : ‖(conjOuterPoly d lam).coeff d‖ < 1) :
    realDilog (‖(schurDeflate d (conjOuterPoly d lam)).coeff (d - 1)‖ ^ 2) ≤
      2 * higherMahlerMeasure 2 (schurDeflate d (conjOuterPoly d lam)) := by
  obtain ⟨μ, hμ_le1, hQ_eq⟩ := exists_conjOuterPoly_schurDeflate (by omega) hle1 hGd
  rw [hQ_eq]
  have hm2 := (higherMahlerMeasure_two_conjOuterPoly_eq_half_outerPowerSumEnergy hμ_le1).2
  have hlead : ‖(conjOuterPoly (d - 1) μ).coeff (d - 1)‖ = ∏ j : Fin (d - 1), ‖μ j‖ := by
    rw [conjOuterPoly_coeff, RingHomIsometric.norm_map, norm_outerPoly_coeff_d]
  rw [hlead]
  have hdilog := outerPowerSumEnergy_ge_realDilog (by omega : 1 ≤ d - 1) hμ_le1
  linarith

/-! ## Section 3: Schur–deflation autocorrelation quadratic expansion -/

private lemma schur_quad_ring_aux (A B : ℂ[X]) (g : ℂ) :
    (A + C g * X * B) * (C (starRingEnd ℂ g) * A + X * B) =
      C (starRingEnd ℂ g) * A ^ 2 +
        C ((1 + ‖g‖ ^ 2 : ℝ) : ℂ) * X * (A * B) +
        C g * X ^ 2 * B ^ 2 := by
  have hnorm_sq : g * starRingEnd ℂ g = ((‖g‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hcoef : C (1 : ℂ) + C g * C (starRingEnd ℂ g) = C ((1 + ‖g‖ ^ 2 : ℝ) : ℂ) := by
    rw [← map_mul, hnorm_sq, ← map_add]
    push_cast
    rfl
  rw [← hcoef, map_one]
  ring

private lemma sq_coeff_one_aux {A : ℂ[X]} (h0 : A.coeff 0 = 1) :
    (A ^ 2).coeff 1 = 2 * A.coeff 1 := by
  rw [sq, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
  simp [h0]
  ring

/-- **Schur–Deflation Autocorrelation Expansion**: for `1 ≤ d` and any polynomial `G : ℂ[X]` with
`G.natDegree ≤ d`, `G.coeff 0 = 1`, and `‖G.coeff d‖ < 1`, setting `Q₀ := schurDeflate d G` gives
`G * conjReflect d G = C (conj (G.coeff d)) * Q₀^2 + C (1 + ‖G.coeff d‖^2) * X * (Q₀ * conjReflect (d - 1) Q₀) + C (G.coeff d) * X^2 * (conjReflect (d - 1) Q₀)^2`. -/
theorem mul_conjReflect_eq_schurDeflate_quadratic {d : ℕ} (hd : 1 ≤ d) {G : ℂ[X]}
    (hdeg : G.natDegree ≤ d) (hG0 : G.coeff 0 = 1) (hGd : ‖G.coeff d‖ < 1) :
    G * conjReflect d G =
      C (starRingEnd ℂ (G.coeff d)) * (schurDeflate d G) ^ 2 +
        C ((1 + ‖G.coeff d‖ ^ 2 : ℝ) : ℂ) * X *
          (schurDeflate d G * conjReflect (d - 1) (schurDeflate d G)) +
        C (G.coeff d) * X ^ 2 * (conjReflect (d - 1) (schurDeflate d G)) ^ 2 := by
  obtain ⟨hG_eq, hGs_eq⟩ := eq_schurDeflate_add_C_mul_X_mul_conjReflect hd hdeg hG0 hGd
  exact (congr_arg₂ (· * ·) hG_eq hGs_eq).trans
    (schur_quad_ring_aux (schurDeflate d G) (conjReflect (d - 1) (schurDeflate d G)) (G.coeff d))

/-- Exact `X^1` autocorrelation coefficient formula in terms of `(Q₀.coeff 1, Q₀.coeff (d - 1))`
for `1 ≤ d`, `G.natDegree ≤ d`, `G.coeff 0 = 1`, and `‖G.coeff d‖ < 1`:
`(G * conjReflect d G).coeff 1 = 2 * conj (G.coeff d) * Q₀.coeff 1 + (1 + ‖G.coeff d‖^2) * conj (Q₀.coeff (d - 1))`. -/
theorem mul_conjReflect_coeff_one_eq_schurDeflate {d : ℕ} (hd : 1 ≤ d) {G : ℂ[X]}
    (hdeg : G.natDegree ≤ d) (hG0 : G.coeff 0 = 1) (hGd : ‖G.coeff d‖ < 1) :
    (G * conjReflect d G).coeff 1 =
      2 * starRingEnd ℂ (G.coeff d) * (schurDeflate d G).coeff 1 +
        ((1 + ‖G.coeff d‖ ^ 2 : ℝ) : ℂ) *
          starRingEnd ℂ ((schurDeflate d G).coeff (d - 1)) := by
  have hquad := mul_conjReflect_eq_schurDeflate_quadratic hd hdeg hG0 hGd
  have hQ0_0 : (schurDeflate d G).coeff 0 = 1 := schurDeflate_coeff_zero hG0 hGd
  have hQ0_sq_1 : ((schurDeflate d G) ^ 2).coeff 1 = 2 * (schurDeflate d G).coeff 1 :=
    sq_coeff_one_aux hQ0_0
  have hmid_1 :
      (C ((1 + ‖G.coeff d‖ ^ 2 : ℝ) : ℂ) * X *
          (schurDeflate d G * conjReflect (d - 1) (schurDeflate d G))).coeff 1 =
        ((1 + ‖G.coeff d‖ ^ 2 : ℝ) : ℂ) *
          starRingEnd ℂ ((schurDeflate d G).coeff (d - 1)) := by
    rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, Polynomial.mul_coeff_zero,
      hQ0_0, one_mul, conjReflect_coeff (schurDeflate d G) (Nat.zero_le (d - 1)), Nat.sub_zero]
  have hlast_1 :
      (C (G.coeff d) * X ^ 2 * (conjReflect (d - 1) (schurDeflate d G)) ^ 2).coeff 1 = 0 := by
    rw [mul_assoc, Polynomial.coeff_C_mul, mul_comm (X ^ 2), Polynomial.coeff_mul_X_pow']
    simp
  rw [hquad, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul,
    hQ0_sq_1, hmid_1, hlast_1, add_zero]
  ring

/-! ## Section 4: Subgolden arithmetic parity dichotomy and `(1 + √17) / 4` Schwarz–Pick floor -/

/-- Integer parity split for `a, b : ℤ` satisfying `|a - b| ≤ 1` and `1 ≤ |a + b|`:
either `2 ≤ |a + b|` (with `1 ≤ |a|` and `1 ≤ |b|`), or `|a - b| = 1 ∧ |a + b| = 1` (with one of
`a, b` equal to `0` and the other of absolute value `1`). -/
lemma int_edge_parity_dichotomy {a b : ℤ} (hdiff : |a - b| ≤ 1) (hsum : 1 ≤ |a + b|) :
    (2 ≤ |a + b| ∧ 1 ≤ |a| ∧ 1 ≤ |b|) ∨
      (|a - b| = 1 ∧ |a + b| = 1 ∧ ((a = 0 ∧ |b| = 1) ∨ (|a| = 1 ∧ b = 0))) := by
  have hd : -1 ≤ a - b ∧ a - b ≤ 1 := abs_le.mp hdiff
  have hs : 1 ≤ a + b ∨ 1 ≤ -(a + b) := le_abs.mp hsum
  by_cases h2 : 2 ≤ a + b ∨ 2 ≤ -(a + b)
  · left
    refine ⟨le_abs.mpr h2, le_abs.mpr (by omega), le_abs.mpr (by omega)⟩
  · right
    have hab1 : a + b = 1 ∨ a + b = -1 := by omega
    have hdm1 : a - b = 1 ∨ a - b = -1 := by omega
    have hsum1 : |a + b| = 1 := by
      rcases hab1 with h | h <;> simp [h]
    have hdiff1 : |a - b| = 1 := by
      rcases hdm1 with h | h <;> simp [h]
    refine ⟨hdiff1, hsum1, ?_⟩
    have hcases : (a = 0 ∧ (b = 1 ∨ b = -1)) ∨ ((a = 1 ∨ a = -1) ∧ b = 0) := by omega
    rcases hcases with ⟨rfl, hb⟩ | ⟨ha, rfl⟩
    · left; refine ⟨rfl, ?_⟩; rcases hb with rfl | rfl <;> norm_num
    · right; refine ⟨?_, rfl⟩; rcases ha with rfl | rfl <;> norm_num

/-- Whenever `P₀ : ℤ[X]` has `|P₀.coeff 0| = 1`, `|P₀.leadingCoeff| = 1`, `1 ≤ k`,
`2 * k < P₀.natDegree`, `1 ≤ |P₀.coeff k|`, and `1 ≤ |P₀.coeff (P₀.natDegree - k)|`, its squared
coefficient norm satisfies `4 ≤ ∑ j ∈ Finset.range (P₀.natDegree + 1), (P₀.coeff j)^2` and
`4 ≤ circleAverage (fun z ↦ ‖(P₀.map (Int.castRingHom ℂ)).eval z‖^2) 0 1`. -/
theorem four_le_sum_sq_coeff_of_one_le_edge_abs {P₀ : ℤ[X]}
    (hc0 : |P₀.coeff 0| = 1) (hcd : |P₀.leadingCoeff| = 1)
    {k : ℕ} (hk1 : 1 ≤ k) (h2k_lt : 2 * k < P₀.natDegree)
    (hck : 1 ≤ |P₀.coeff k|) (hcdk : 1 ≤ |P₀.coeff (P₀.natDegree - k)|) :
    4 ≤ ∑ j ∈ Finset.range (P₀.natDegree + 1), (P₀.coeff j) ^ 2 ∧
      (4 : ℝ) ≤ circleAverage
        (fun z ↦ ‖(P₀.map (Int.castRingHom ℂ)).eval z‖ ^ 2) 0 1 := by
  set d := P₀.natDegree
  let S : Finset ℕ := {0, k, d - k, d}
  have hsub : S ⊆ Finset.range (d + 1) := by
    intro x hx
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_range]
    rcases hx with rfl | rfl | rfl | rfl <;> omega
  have h0_not : (0 : ℕ) ∉ ({k, d - k, d} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have hk_not : k ∉ ({d - k, d} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have hdk_not : d - k ≠ d := by omega
  have hsum_S : ∑ j ∈ S, (P₀.coeff j) ^ 2 =
      (P₀.coeff 0) ^ 2 + (P₀.coeff k) ^ 2 + (P₀.coeff (d - k)) ^ 2 + (P₀.coeff d) ^ 2 := by
    dsimp [S]
    rw [Finset.sum_insert h0_not, Finset.sum_insert hk_not, Finset.sum_pair hdk_not]
    ring
  have hsq0 : (P₀.coeff 0) ^ 2 = 1 := by
    rw [← sq_abs, hc0, one_pow]
  have hsqd : (P₀.coeff d) ^ 2 = 1 := by
    have hlc : P₀.coeff d = P₀.leadingCoeff := rfl
    rw [hlc, ← sq_abs, hcd, one_pow]
  have hsqk : 1 ≤ (P₀.coeff k) ^ 2 := by
    rw [← sq_abs]
    nlinarith [hck]
  have hsqdk : 1 ≤ (P₀.coeff (d - k)) ^ 2 := by
    rw [← sq_abs]
    nlinarith [hcdk]
  have h4_S : 4 ≤ ∑ j ∈ S, (P₀.coeff j) ^ 2 := by
    rw [hsum_S, hsq0, hsqd]
    omega
  have h4_sum : 4 ≤ ∑ j ∈ Finset.range (d + 1), (P₀.coeff j) ^ 2 :=
    h4_S.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _)
  refine ⟨h4_sum, ?_⟩
  let p : ℂ[X] := P₀.map (Int.castRingHom ℂ)
  have hp_deg : p.natDegree ≤ d := by
    rw [P₀.natDegree_map_eq_of_injective Int.cast_injective]
  rw [circleAverage_norm_eval_sq_eq_sum_norm_coeff_sq hp_deg]
  have hcast : (∑ j ∈ Finset.range (d + 1), ‖p.coeff j‖ ^ 2) =
      ((∑ j ∈ Finset.range (d + 1), (P₀.coeff j) ^ 2 : ℤ) : ℝ) := by
    push_cast
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [p]
    rw [Polynomial.coeff_map]
    change ‖(P₀.coeff j : ℂ)‖ ^ 2 = (P₀.coeff j : ℝ) ^ 2
    rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hcast]
  exact_mod_cast h4_sum

/-- **Schwarz–Pick `(1 + √17) / 4` Mahler-measure floor on the unit edge-difference branch**:
if `P₀ : ℤ[X]` has `|P₀.coeff 0| = |P₀.leadingCoeff| = 1`, `1 < M(P₀)`, two-sided edge gap `k`
(`1 ≤ k ≤ P₀.natDegree`), and `|P₀.coeff 0 * P₀.coeff k - P₀.leadingCoeff * P₀.coeff (d - k)| = 1`,
then `(1 + √17) / 4 ≤ M(P₀)` and `(32 : ℝ) / 25 < M(P₀)`. -/
theorem one_add_sqrt_17_div_four_le_mahlerMeasure_of_edge_diff_eq_one {P₀ : ℤ[X]}
    (hd : 1 ≤ P₀.natDegree) (hc0 : |P₀.coeff 0| = 1) (hcd : |P₀.leadingCoeff| = 1)
    (hM1 : 1 < (P₀.map (Int.castRingHom ℂ)).mahlerMeasure)
    {k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ P₀.natDegree)
    (hgap : ∀ i : ℕ, 1 ≤ i → i < k → P₀.coeff i = 0 ∧ P₀.coeff (P₀.natDegree - i) = 0)
    (hdiff1 : |P₀.coeff 0 * P₀.coeff k - P₀.leadingCoeff * P₀.coeff (P₀.natDegree - k)| = 1) :
    (1 + Real.sqrt 17) / 4 ≤ (P₀.map (Int.castRingHom ℂ)).mahlerMeasure ∧
      (32 : ℝ) / 25 < (P₀.map (Int.castRingHom ℂ)).mahlerMeasure := by
  set M := (P₀.map (Int.castRingHom ℂ)).mahlerMeasure
  have hM_pos : 0 < M := by linarith
  have hsp := abs_sub_edge_coeff_le_two_mul_mahlerMeasure_sub_inv hd hc0 hcd hM1 hk1 hkd hgap
  have h1_cast :
      |((P₀.coeff 0 * P₀.coeff k - P₀.leadingCoeff * P₀.coeff (P₀.natDegree - k) : ℤ) : ℝ)| = 1 := by
    rw [← Int.cast_abs, hdiff1, Int.cast_one]
  rw [h1_cast] at hsp
  have hmul : 2 * M ≤ 4 * M ^ 2 - 4 := by
    have h := mul_le_mul_of_nonneg_left hsp (by positivity : (0 : ℝ) ≤ 2 * M)
    have hrw : 2 * M * (2 * (M - M⁻¹)) = 4 * M ^ 2 - 4 := by
      field_simp [hM_pos.ne']
      ring
    linarith
  have hsq17 : (17 : ℝ) ≤ (4 * M - 1) ^ 2 := by nlinarith
  have h4M_pos : 0 ≤ 4 * M - 1 := by linarith
  have hsqrt : Real.sqrt 17 ≤ 4 * M - 1 :=
    (Real.sqrt_le_left h4M_pos).mpr hsq17
  have h32 : (32 : ℝ) / 25 < M := by
    by_contra hle
    push Not at hle
    have hlt17 : (4 * M - 1) ^ 2 < 17 := by nlinarith [hM1, hle]
    linarith
  exact ⟨by linarith, h32⟩

/-- **Subgolden Unbalanced Window Dichotomy**: every `P₀ : ℤ[X]` in the subgolden unbalanced window
(`|P₀.coeff 0| = |P₀.leadingCoeff| = 1`, `1 < M(P₀) < φ`, `1 ≤ k`, `2 * k < P₀.natDegree`,
two-sided edge gap `k`, `|a - b| ≤ 1`, and `1 ≤ |a + b|`) falls into one of two sharper cases:
1. **Four-term `L^2` branch (`2 ≤ |a + b|`)**: `1 ≤ |P₀.coeff k|`, `1 ≤ |P₀.coeff (d - k)|`,
   `4 ≤ ∑ j ∈ Finset.range (d + 1), (P₀.coeff j)^2`, and `4 ≤ circleAverage (‖p.eval ·‖^2) 0 1`;
2. **Unit asymmetric edge branch (`|a - b| = |a + b| = 1`)**: one of `P₀.coeff k`,
   `P₀.coeff (d - k)` is `0` and the other has absolute value `1`, while
   `(1 + √17) / 4 ≤ M(P₀)` and `(32 : ℝ) / 25 < M(P₀)`. -/
theorem subgolden_unbalanced_window_dichotomy {P₀ : ℤ[X]} {k : ℕ}
    (hc0 : |P₀.coeff 0| = 1) (hcd : |P₀.leadingCoeff| = 1)
    (hM1 : 1 < (P₀.map (Int.castRingHom ℂ)).mahlerMeasure)
    (hk1 : 1 ≤ k) (h2k_lt : 2 * k < P₀.natDegree)
    (hgap : ∀ i : ℕ, 1 ≤ i → i < k → P₀.coeff i = 0 ∧ P₀.coeff (P₀.natDegree - i) = 0)
    (hdiff : |P₀.coeff 0 * P₀.coeff k - P₀.leadingCoeff * P₀.coeff (P₀.natDegree - k)| ≤ 1)
    (hsum : 1 ≤ |P₀.coeff 0 * P₀.coeff k + P₀.leadingCoeff * P₀.coeff (P₀.natDegree - k)|) :
    (2 ≤ |P₀.coeff 0 * P₀.coeff k + P₀.leadingCoeff * P₀.coeff (P₀.natDegree - k)| ∧
      1 ≤ |P₀.coeff k| ∧ 1 ≤ |P₀.coeff (P₀.natDegree - k)| ∧
      4 ≤ ∑ j ∈ Finset.range (P₀.natDegree + 1), (P₀.coeff j) ^ 2 ∧
      (4 : ℝ) ≤ circleAverage (fun z ↦ ‖(P₀.map (Int.castRingHom ℂ)).eval z‖ ^ 2) 0 1) ∨
    (|P₀.coeff 0 * P₀.coeff k - P₀.leadingCoeff * P₀.coeff (P₀.natDegree - k)| = 1 ∧
      |P₀.coeff 0 * P₀.coeff k + P₀.leadingCoeff * P₀.coeff (P₀.natDegree - k)| = 1 ∧
      ((P₀.coeff k = 0 ∧ |P₀.coeff (P₀.natDegree - k)| = 1) ∨
        (|P₀.coeff k| = 1 ∧ P₀.coeff (P₀.natDegree - k) = 0)) ∧
      (1 + Real.sqrt 17) / 4 ≤ (P₀.map (Int.castRingHom ℂ)).mahlerMeasure ∧
      (32 : ℝ) / 25 < (P₀.map (Int.castRingHom ℂ)).mahlerMeasure) := by
  rcases int_edge_parity_dichotomy hdiff hsum with ⟨h2, ha1, hb1⟩ | ⟨hd1, hs1, hzero_one⟩
  · left
    have hck1 : 1 ≤ |P₀.coeff k| := by
      rw [abs_mul, hc0, one_mul] at ha1; exact ha1
    have hcdk1 : 1 ≤ |P₀.coeff (P₀.natDegree - k)| := by
      rw [abs_mul, hcd, one_mul] at hb1; exact hb1
    obtain ⟨h4_sum, h4_circ⟩ :=
      four_le_sum_sq_coeff_of_one_le_edge_abs hc0 hcd hk1 h2k_lt hck1 hcdk1
    exact ⟨h2, hck1, hcdk1, h4_sum, h4_circ⟩
  · right
    have hzo : (P₀.coeff k = 0 ∧ |P₀.coeff (P₀.natDegree - k)| = 1) ∨
        (|P₀.coeff k| = 1 ∧ P₀.coeff (P₀.natDegree - k) = 0) := by
      rcases hzero_one with ⟨ha0, hb1⟩ | ⟨ha1, hb0⟩
      · left
        have hc0_ne : P₀.coeff 0 ≠ 0 := fun h0 ↦ by simp [h0] at hc0
        rw [abs_mul, hcd, one_mul] at hb1
        exact ⟨(mul_eq_zero.mp ha0).resolve_left hc0_ne, hb1⟩
      · right
        have hcd_ne : P₀.leadingCoeff ≠ 0 := fun h0 ↦ by simp [h0] at hcd
        rw [abs_mul, hc0, one_mul] at ha1
        exact ⟨ha1, (mul_eq_zero.mp hb0).resolve_left hcd_ne⟩
    obtain ⟨hM_sqrt, hM_rat⟩ :=
      one_add_sqrt_17_div_four_le_mahlerMeasure_of_edge_diff_eq_one
        (by omega) hc0 hcd hM1 hk1 (by omega) hgap hd1
    exact ⟨hd1, hs1, hzo, hM_sqrt, hM_rat⟩

end TruthMines.HigherMahlerMeasure
