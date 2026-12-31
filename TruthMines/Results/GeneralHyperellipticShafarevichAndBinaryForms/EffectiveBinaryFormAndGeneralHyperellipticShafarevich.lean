module

public import Mathlib.FieldTheory.SplittingField.Construction
public import TruthMines.Core.NumberTheory.Arith.Place.Padic
public import TruthMines.Results.GeneralHyperellipticShafarevichAndBinaryForms.AdelicJuliaMinkowskiReduction

/-!
# Effective `SL₂(𝓞 K)` Binary-Form Reduction & Class-Number-Free General Hyperelliptic Shafarevich

This module establishes the two headline theorems of
`TruthMines.GeneralHyperellipticShafarevichAndBinaryForms`:

1. **Class-Number-Free Polynomial `SL₂(𝓞 K)` Binary-Form Discriminant Reduction Theorem
   (`binary_form_sunit_discriminant_sl2_reduction_bound`)**:
   For every degree `n ≥ 4`, field-degree bound `d_max : ℕ`, and `ε > 0`, setting
   `r_n = crossRatioOrbitBound n = n * (n - 1) * (n - 2) * (n - 3) / 4`, there exists an explicit
   constant `C(n, d_max, ε) > 0` (independent of class numbers, unit regulators, `|S|`, and `f`)
   such that for every number field `[K : ℚ] ≤ d_max`, finite place set `S`, and `𝓞 K`-integral
   inhomogeneous binary form `f : K[X]` (`f.natDegree ≤ n`) whose degree-`n` binary-form
   discriminant `binaryFormDiscr n f` is an `S`-unit, there exists `φ ∈ SL₂(𝓞 K)` satisfying
   `h_K(((binaryFormAct n φ f).coeff j)) ≤ (1 / (n - 2)) * h_K(binaryFormDiscr n f) + C * |discr K|^{r_n + ε} * N_S^{r_n - 1 + ε}`
   for all `j : ℕ`.
2. **Class-Number-Free Polynomial Effective Hyperelliptic Shafarevich Theorem Without Rational
   Weierstrass Points (`general_hyperelliptic_effective_shafarevich`)**:
   For every genus `g ≥ 1`, field-degree bound `d_max : ℕ`, and `ε > 0`, setting
   `r_g = crossRatioOrbitBound (2 * g + 2) = g * (g + 1) * (2 * g - 1) * (2 * g + 1)`, there exists
   an explicit constant `C(g, d_max, ε) > 0` (independent of class numbers, `S`-class numbers, unit
   regulators, `|S|`, and `W`) such that every general genus-`g` hyperelliptic curve
   `W : GeneralHyperellipticCurve K g` (`[K : ℚ] ≤ d_max`) with `W.HasGoodReductionOutside S`
   admits an explicit Weierstrass isomorphism `chg : GeneralHyperellipticChange K g` such that
   `W' = chg • W` is globally `𝓞 K`-integral, satisfies `W'.completedBinaryForm.natDegree = 2 * g + 2`,
   and bounds `h_K(W'.P.coeff i)`, `h_K(W'.Q.coeff i)`, and `W.logMinDiscr` simultaneously by
   `C * |discr K|^{r_g + ε} * N_S^{r_g - 1 + ε}`.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Classical Finset BigOperators NumberField nonZeroDivisors Polynomial Matrix
open NumberField Polynomial
open TruthMines.Core
open TruthMines.Core.NumberTheory
open TruthMines.Core.NumberTheory.Arith
open TruthMines.NumberFieldSubexponentialAbc
open TruthMines.UniformAbcAndHyperbolicSiegelSubexponential
open TruthMines.SzpiroAndEffectiveShafarevich
open TruthMines.HyperellipticEffectiveShafarevich

namespace TruthMines.GeneralHyperellipticShafarevichAndBinaryForms

universe u

/-! ## Section 1: Power-Law Logarithm Absorption & `SL₂(𝓞 K)` Binary-Form Reduction -/

/-- Elementary absorption `log x + 1 ≤ (1 / δ + 1) * x ^ δ` for `x ≥ 1` and `δ > 0`. -/
private lemma log_add_one_le_rpow_of_one_le {x δ : ℝ} (hx : 1 ≤ x) (hδ : 0 < δ) :
    Real.log x + 1 ≤ (1 / δ + 1) * x ^ δ := by
  have hx_pos : 0 < x := zero_lt_one.trans_le hx
  have h1 : δ * Real.log x + 1 ≤ x ^ δ := by
    rw [Real.rpow_def_of_pos hx_pos, mul_comm (Real.log x) δ]
    exact Real.add_one_le_exp (δ * Real.log x)
  have hlog_le : Real.log x ≤ (1 / δ) * x ^ δ := by
    rw [one_div_mul_eq_div, le_div_iff₀' hδ]
    linarith
  have hxδ_ge1 : 1 ≤ x ^ δ := Real.one_le_rpow hx hδ.le
  nlinarith

private lemma binaryFormDiscr_zero_of_two_le {R : Type*} [CommRing R] {n : ℕ} (hn2 : 2 ≤ n) :
    binaryFormDiscr n (0 : R[X]) = 0 := by
  have h0 : (0 : R[X]) = Polynomial.C (0 : R) * (0 : R[X]) := by simp
  conv_lhs => rw [h0]
  rw [binaryFormDiscr_C_mul (by omega), zero_pow (by omega), zero_mul]

set_option linter.style.haveILetI false in
set_option maxHeartbeats 600000 in
/-- **Class-Number-Free Polynomial `SL₂(𝓞 K)` Binary-Form Discriminant Reduction Theorem**:
For every degree `n ≥ 4`, field-degree bound `d_max : ℕ`, and `ε > 0`, setting
`r_n = crossRatioOrbitBound n = n * (n - 1) * (n - 2) * (n - 3) / 4`, there exists `C > 0`
(free of class number and unit regulator) such that for every number field `[K : ℚ] ≤ d_max`,
every finite set `S : Finset (FinitePlace K)`, and every `𝓞 K`-integral polynomial `f : K[X]`
with `f.natDegree ≤ n` and `IsSUnit S (binaryFormDiscr n f)`, there exists
`φ : Matrix.SpecialLinearGroup (Fin 2) (𝓞 K)` such that every coefficient `j : ℕ` of
`binaryFormAct n (φ.1.map (algebraMap (𝓞 K) K)) f` has absolute logarithmic Weil height at most
`(1 / (n - 2)) * h_K(binaryFormDiscr n f) + C * |discr K|^{r_n + ε} * N_S^{r_n - 1 + ε}`. -/
theorem binary_form_sunit_discriminant_sl2_reduction_bound
    (n : ℕ) (hn4 : 4 ≤ n) (d_max : ℕ) {ε : ℝ} (hε : 0 < ε) :
    let r_n : ℕ := crossRatioOrbitBound n
    ∃ C : ℝ, 0 < C ∧
      ∀ {K : Type u} [Field K] [NumberField K],
        Module.finrank ℚ K ≤ d_max →
        ∀ (S : Finset (FinitePlace K)) (f : K[X]),
          f.natDegree ≤ n →
          (∀ j : ℕ, IsSIntegral ∅ (f.coeff j)) →
          IsSUnit S (binaryFormDiscr n f) →
          ∃ φ : Matrix.SpecialLinearGroup (Fin 2) (𝓞 K),
            ∀ j : ℕ,
              absoluteLogHeight
                  ((binaryFormAct n (φ.1.map (algebraMap (𝓞 K) K)) f).coeff j) ≤
                (1 / ((n : ℝ) - 2)) * absoluteLogHeight (binaryFormDiscr n f) +
                  C * |(NumberField.discr K : ℝ)| ^ ((r_n : ℝ) + ε) *
                    (∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^
                      (((r_n - 1 : ℕ) : ℝ) + ε) := by
  intro r_n
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨C_cr, hC_cr_pos, hcr_thm⟩ :=
    four_root_cross_ratio_height_bound.{u} n hn4 d_max hε2
  obtain ⟨C_red, hC_red_pos, hred_thm⟩ :=
    exists_sl2_archimedean_julia_reduction.{u} n hn4 d_max
  let C_out : ℝ := C_red * (C_cr + (1 / (ε / 2) + 1))
  have hC_pos : 0 < C_out := by
    dsimp only [C_out]
    exact mul_pos hC_red_pos (add_pos hC_cr_pos (add_pos (one_div_pos.mpr hε2) zero_lt_one))
  refine ⟨C_out, hC_pos, ?_⟩
  intro K _ _ hK_deg S f hf_deg hf_int hf_discr
  have hΔ_ne : binaryFormDiscr n f ≠ 0 := hf_discr.1
  have hf0 : f ≠ 0 := by
    intro h0
    apply hΔ_ne
    rw [h0, binaryFormDiscr_zero_of_two_le (by omega)]
  obtain ⟨c, _, hFc_ne⟩ := exists_nat_shift_coeff_top_ne_zero hf0 hf_deg
  let S_mat : Matrix (Fin 2) (Fin 2) K := !![1, (c : K); 0, 1]
  let F : K[X] := binaryFormAct n S_mat f
  have hF_deg : F.natDegree = n :=
    le_antisymm (binaryFormAct_natDegree_le n S_mat f) (Polynomial.le_natDegree_of_ne_zero hFc_ne)
  have hF0 : F ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hF_deg; omega
  have hS_det : S_mat.det = 1 := by simp [S_mat]
  have hF_discr_eq : binaryFormDiscr n F = binaryFormDiscr n f := by
    dsimp only [F]
    rw [binaryFormDiscr_act (by omega) S_mat hf_deg, hS_det, one_pow, one_mul]
  have hF_discr_ne : binaryFormDiscr n F ≠ 0 := hF_discr_eq ▸ hΔ_ne
  have hF_int : ∀ j : ℕ, ∀ v : FinitePlace K, v (F.coeff j) ≤ 1 := by
    intro j v
    refine GeneralHyperellipticCurve.finitePlace_binaryFormAct_coeff_le_one
      (fun r s => ?_) (fun i => hf_int i v (Finset.notMem_empty v)) j
    fin_cases r <;> fin_cases s <;> dsimp [S_mat]
    · rw [map_one]
    · exact IsSIntegral.natCast ∅ c v (Finset.notMem_empty v)
    · rw [map_zero]; exact zero_le_one
    · rw [map_one]
  have hF_sep : F.Separable :=
    separable_of_binaryFormDiscr_ne_zero (by omega) hF_deg hF_discr_ne
  let G := F.SplittingField
  haveI : CharZero G := charZero_of_injective_ringHom (algebraMap K G).injective
  letI : IsScalarTower ℚ K G := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  haveI : FiniteDimensional ℚ G := Module.Finite.trans K G
  haveI : NumberField G := {}
  haveI : IsGalois K G := IsGalois.of_separable_splitting_field hF_sep
  have hsp : (F.map (algebraMap K G)).Splits := Polynomial.SplittingField.splits F
  have hG_deg : Module.finrank ℚ G ≤ n.factorial * d_max := by
    have hGK : Module.finrank K G ≤ n.factorial :=
      finrank_le_factorial_of_isSplittingField n F hF0 hF_deg
    rw [← Module.finrank_mul_finrank ℚ K G, Nat.mul_comm n.factorial d_max]
    exact Nat.mul_le_mul hK_deg hGK
  have hlocal_F :
      ∀ v : FinitePlace K,
        v ∉ S → v ((n.factorial : ℕ) : K) = 1 →
          ∃ (c_v : K) (A_v : Matrix (Fin 2) (Fin 2) K),
            c_v ≠ 0 ∧ A_v.det ≠ 0 ∧
            (∀ j : ℕ, v ((C c_v * binaryFormAct n A_v F).coeff j) ≤ 1) ∧
            v (binaryFormDiscr n (C c_v * binaryFormAct n A_v F)) = 1 := by
    intro v hv_notS _
    refine ⟨1, 1, one_ne_zero, by rw [Matrix.det_one]; exact one_ne_zero, ?_, ?_⟩
    · intro j
      rw [Polynomial.C_1, one_mul, binaryFormAct_one hF_deg.le]
      exact hF_int j v
    · rw [Polynomial.C_1, one_mul, binaryFormAct_one hF_deg.le, hF_discr_eq]
      exact hf_discr.2 v hv_notS
  let D_K : ℝ := |(NumberField.discr K : ℝ)|
  have hDK_ge1 : (1 : ℝ) ≤ D_K := by
    have h1 : (1 : ℤ) ≤ |NumberField.discr K| := Int.one_le_abs (NumberField.discr_ne_zero K)
    show (1 : ℝ) ≤ |(NumberField.discr K : ℝ)|
    rw [← Int.cast_abs]; exact_mod_cast h1
  let N_S : ℝ := ∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
  have hNS_ge1 : (1 : ℝ) ≤ N_S := by
    have hnat : 1 ≤ ∏ v ∈ S, Ideal.absNorm v.maximalIdeal.asIdeal :=
      Finset.one_le_prod fun v _ =>
        (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le
    have hc : ((1 : ℕ) : ℝ) ≤ ((∏ v ∈ S, Ideal.absNorm v.maximalIdeal.asIdeal : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    simpa [N_S, Nat.cast_prod] using hc
  let H_cr : ℝ :=
    C_cr * D_K ^ ((r_n : ℝ) + ε / 2) * N_S ^ (((r_n - 1 : ℕ) : ℝ) + ε / 2)
  have hH_cr_nn : 0 ≤ H_cr := by
    dsimp only [H_cr]
    exact mul_nonneg
      (mul_nonneg hC_cr_pos.le (Real.rpow_nonneg (zero_le_one.trans hDK_ge1) _))
      (Real.rpow_nonneg (zero_le_one.trans hNS_ge1) _)
  obtain ⟨φ₀, _, hφ₀_height⟩ :=
    hred_thm hK_deg hG_deg F hF_deg hF_int hF_discr_ne hsp hH_cr_nn
      (fun h1 h2 h3 h4 h12 h13 h14 h23 h24 h34 =>
        hcr_thm hK_deg S F hF_deg hF_discr_ne hsp hlocal_F
          h1 h2 h3 h4 h12 h13 h14 h23 h24 h34)
  let φ_sh : Matrix.SpecialLinearGroup (Fin 2) (𝓞 K) :=
    ⟨!![1, (c : 𝓞 K); 0, 1], by simp⟩
  let φ : Matrix.SpecialLinearGroup (Fin 2) (𝓞 K) := φ₀ * φ_sh
  have hS_map : φ_sh.1.map (algebraMap (𝓞 K) K) = S_mat := by
    ext r s
    fin_cases r <;> fin_cases s <;>
      simp [φ_sh, S_mat]
  have hact_eq :
      binaryFormAct n (φ.1.map (algebraMap (𝓞 K) K)) f =
        binaryFormAct n (φ₀.1.map (algebraMap (𝓞 K) K)) F := by
    have hmul_map :
        φ.1.map (algebraMap (𝓞 K) K) =
          (φ₀.1.map (algebraMap (𝓞 K) K)) * S_mat := by
      dsimp only [φ]
      rw [Matrix.SpecialLinearGroup.coe_mul, ← RingHom.mapMatrix_apply,
        map_mul, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, hS_map]
    rw [hmul_map, binaryFormAct_mul _ _ hf_deg]
  refine ⟨φ, fun j => ?_⟩
  rw [hact_eq]
  have hj := hφ₀_height j
  rw [hF_discr_eq] at hj
  have hr_ge6 : 6 ≤ r_n := crossRatioOrbitBound_ge_six hn4
  have hr_rpos : (0 : ℝ) ≤ (r_n : ℝ) := Nat.cast_nonneg r_n
  have hr1_rpos : (0 : ℝ) ≤ ((r_n - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hlogD_le :
      Real.log D_K + 1 ≤
        (1 / (ε / 2) + 1) * (D_K ^ ((r_n : ℝ) + ε) * N_S ^ (((r_n - 1 : ℕ) : ℝ) + ε)) := by
    have h1 := log_add_one_le_rpow_of_one_le hDK_ge1 hε2
    have hD_pow : D_K ^ (ε / 2) ≤ D_K ^ ((r_n : ℝ) + ε) :=
      Real.rpow_le_rpow_of_exponent_le hDK_ge1 (by linarith)
    have hN_pow : (1 : ℝ) ≤ N_S ^ (((r_n - 1 : ℕ) : ℝ) + ε) :=
      Real.one_le_rpow hNS_ge1 (by linarith)
    have h2 :
        D_K ^ (ε / 2) ≤ D_K ^ ((r_n : ℝ) + ε) * N_S ^ (((r_n - 1 : ℕ) : ℝ) + ε) :=
      hD_pow.trans (le_mul_of_one_le_right
        (Real.rpow_nonneg (zero_le_one.trans hDK_ge1) _) hN_pow)
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hH_cr_le :
      H_cr ≤ C_cr * (D_K ^ ((r_n : ℝ) + ε) * N_S ^ (((r_n - 1 : ℕ) : ℝ) + ε)) := by
    dsimp only [H_cr]
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC_cr_pos.le
    exact mul_le_mul
      (Real.rpow_le_rpow_of_exponent_le hDK_ge1 (by linarith))
      (Real.rpow_le_rpow_of_exponent_le hNS_ge1 (by linarith))
      (Real.rpow_nonneg (zero_le_one.trans hNS_ge1) _)
      (Real.rpow_nonneg (zero_le_one.trans hDK_ge1) _)
  have herr_tot :
      C_red * (Real.log D_K + H_cr + 1) ≤
        C_out * D_K ^ ((r_n : ℝ) + ε) * N_S ^ (((r_n - 1 : ℕ) : ℝ) + ε) := by
    have hsum :
        Real.log D_K + H_cr + 1 ≤
          (C_cr + (1 / (ε / 2) + 1)) *
            (D_K ^ ((r_n : ℝ) + ε) * N_S ^ (((r_n - 1 : ℕ) : ℝ) + ε)) := by
      linarith [hlogD_le, hH_cr_le]
    have hm := mul_le_mul_of_nonneg_left hsum hC_red_pos.le
    refine hm.trans_eq ?_
    dsimp only [C_out]; ring
  linarith [hj, herr_tot]

/-! ## Section 2: Non-Archimedean Local Iwasawa & `v`-Adic Julia Triangularization -/

/-- Left `SL₂(𝓞_{K,v})` Iwasawa triangularization of any `M ∈ GL₂(K)` at a finite place `v`:
produces `V_inv` with `V_inv.det = 1` and `v (V_inv r s) ≤ 1` together with `α_v, δ_v ≠ 0` and
`β_v : K` such that `V_inv * M = !![α_v, 0; δ_v * β_v, δ_v]`. -/
private lemma exists_iwasawa_left_sl2_triangular_at_place
    {K : Type*} [Field K] [NumberField K]
    (v : FinitePlace K) (M : Matrix (Fin 2) (Fin 2) K) (hM : M.det ≠ 0) :
    ∃ (V_inv : Matrix (Fin 2) (Fin 2) K) (α_v δ_v β_v : K),
      V_inv.det = 1 ∧
      (∀ r s : Fin 2, v (V_inv r s) ≤ 1) ∧
      α_v ≠ 0 ∧
      δ_v ≠ 0 ∧
      V_inv * M = !![α_v, 0; δ_v * β_v, δ_v] := by
  by_cases hcmp : v (M 0 1) ≤ v (M 1 1)
  · have hM11_ne : M 1 1 ≠ 0 := by
      intro h11
      have hv01 : v (M 0 1) ≤ 0 := by rw [h11, map_zero] at hcmp; exact hcmp
      have h01 : M 0 1 = 0 := by
        by_contra hne
        exact (not_lt_of_ge hv01) (FinitePlace.pos_iff.mpr hne)
      apply hM
      rw [Matrix.det_fin_two, h01, h11]; ring
    let q : K := M 0 1 / M 1 1
    have hvq : v q ≤ 1 := by
      dsimp only [q]
      rw [map_div₀, div_le_one (FinitePlace.pos_iff.mpr hM11_ne)]
      exact hcmp
    let V_inv : Matrix (Fin 2) (Fin 2) K := !![1, -q; 0, 1]
    have hV_det : V_inv.det = 1 := by simp [V_inv]
    have hV_int : ∀ r s : Fin 2, v (V_inv r s) ≤ 1 := by
      intro r s
      fin_cases r <;> fin_cases s <;> dsimp [V_inv]
      · rw [map_one]
      · rw [map_neg_eq_map]; exact hvq
      · rw [map_zero]; exact zero_le_one
      · rw [map_one]
    let α_v : K := M 0 0 - q * M 1 0
    let δ_v : K := M 1 1
    let β_v : K := M 1 0 / M 1 1
    have hmul : V_inv * M = !![α_v, 0; δ_v * β_v, δ_v] := by
      ext r s
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases r <;> fin_cases s <;> dsimp [V_inv, α_v, δ_v, β_v, q]
      · ring
      · field_simp [hM11_ne]; ring
      · field_simp [hM11_ne]; ring
      · ring
    have hα_ne : α_v ≠ 0 := by
      intro hα0
      apply hM
      have hd := congrArg Matrix.det hmul
      rw [Matrix.det_mul, hV_det, one_mul, hα0] at hd
      simp at hd
      exact hd
    exact ⟨V_inv, α_v, δ_v, β_v, hV_det, hV_int, hα_ne, hM11_ne, hmul⟩
  · push Not at hcmp
    have hM01_ne : M 0 1 ≠ 0 := by
      intro h01
      rw [h01, map_zero] at hcmp
      exact (not_lt_of_ge (apply_nonneg v (M 1 1))) hcmp
    let q : K := M 1 1 / M 0 1
    have hvq : v q ≤ 1 := by
      dsimp only [q]
      rw [map_div₀, div_le_one (FinitePlace.pos_iff.mpr hM01_ne)]
      exact hcmp.le
    let V_inv : Matrix (Fin 2) (Fin 2) K := !![q, -1; 1, 0]
    have hV_det : V_inv.det = 1 := by simp [V_inv]
    have hV_int : ∀ r s : Fin 2, v (V_inv r s) ≤ 1 := by
      intro r s
      fin_cases r <;> fin_cases s <;> dsimp [V_inv]
      · exact hvq
      · rw [map_neg_eq_map, map_one]
      · rw [map_one]
      · rw [map_zero]; exact zero_le_one
    let α_v : K := q * M 0 0 - M 1 0
    let δ_v : K := M 0 1
    let β_v : K := M 0 0 / M 0 1
    have hmul : V_inv * M = !![α_v, 0; δ_v * β_v, δ_v] := by
      ext r s
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases r <;> fin_cases s <;> dsimp [V_inv, α_v, δ_v, β_v, q]
      · ring
      · field_simp [hM01_ne]; ring
      · field_simp [hM01_ne]; ring
      · ring
    have hα_ne : α_v ≠ 0 := by
      intro hα0
      apply hM
      have hd := congrArg Matrix.det hmul
      rw [Matrix.det_mul, hV_det, one_mul, hα0] at hd
      simp at hd
      exact hd
    exact ⟨V_inv, α_v, δ_v, β_v, hV_det, hV_int, hα_ne, hM01_ne, hmul⟩

/-- If `v ((n! : ℕ) : K) = 1` with `n ≥ 2`, then `v (2 : K) = 1` and `v (4 : K) = 1`. -/
private lemma finitePlace_two_and_four_eq_one_of_factorial_unit
    {K : Type*} [Field K] [NumberField K]
    {n : ℕ} (hn2 : 2 ≤ n) {v : FinitePlace K} (hv_fact : v ((n.factorial : ℕ) : K) = 1) :
    v (2 : K) = 1 ∧ v (4 : K) = 1 := by
  have hdvd : 2 ∣ n.factorial := Nat.dvd_factorial (by omega) hn2
  obtain ⟨k, hk⟩ := hdvd
  have hv2_le1 : v (2 : K) ≤ 1 := by
    simpa using IsSIntegral.natCast ∅ 2 v (Finset.notMem_empty v)
  have hvk_le1 : v (k : K) ≤ 1 :=
    IsSIntegral.natCast ∅ k v (Finset.notMem_empty v)
  have hprod : v (2 : K) * v (k : K) = 1 := by
    have hcast : ((n.factorial : ℕ) : K) = (2 : K) * (k : K) := by
      rw [hk, Nat.cast_mul, Nat.cast_ofNat]
    rw [← map_mul, ← hcast, hv_fact]
  have hv2_eq1 : v (2 : K) = 1 := by
    by_contra hne
    have hlt : v (2 : K) < 1 := lt_of_le_of_ne hv2_le1 hne
    have hlt_prod : v (2 : K) * v (k : K) < 1 := by
      calc
        v (2 : K) * v (k : K) ≤ v (2 : K) * 1 :=
          mul_le_mul_of_nonneg_left hvk_le1 (apply_nonneg v _)
        _ = v (2 : K) := mul_one _
        _ < 1 := hlt
    linarith
  refine ⟨hv2_eq1, ?_⟩
  have h4 : (4 : K) = (2 : K) * (2 : K) := by norm_num
  rw [h4, map_mul, hv2_eq1, mul_one]

/-- Good-place local triangular reduction (`v ∉ S'`): whenever `W₁ : GeneralHyperellipticCurve K g`
has `W₁.HasGoodReductionAt v` and `v ((2 * g + 2)! : K) = 1`, its completed binary form
`F = W₁.completedBinaryForm` (`F.natDegree = 2 * g + 2`) admits a local triangular transformation
`!![α_v, 0; δ_v * β_v, δ_v]` and vertical scale `μ_v` with `4⁻¹ * F_{v,loc}` locally `v`-integral
and `ordPlace v (binaryFormDiscr (2 * g + 2) F_{v,loc}) = 0`. -/
private lemma exists_good_triangular_reduction_at_place
    {K : Type*} [Field K] [NumberField K] {g : ℕ}
    (W₁ : GeneralHyperellipticCurve K g)
    (hF_deg : W₁.completedBinaryForm.natDegree = 2 * g + 2)
    (v : FinitePlace K)
    (hgood : W₁.HasGoodReductionAt v)
    (hv_fact : v (((2 * g + 2).factorial : ℕ) : K) = 1) :
    let n : ℕ := 2 * g + 2
    let F : K[X] := W₁.completedBinaryForm
    ∃ (α_v δ_v μ_v β_v : K),
      α_v ≠ 0 ∧ δ_v ≠ 0 ∧ μ_v ≠ 0 ∧
      (∀ j : ℕ,
        v ((C ((4 : K)⁻¹) *
          (C (μ_v ^ 2) * binaryFormAct n !![α_v, 0; δ_v * β_v, δ_v] F)).coeff j) ≤ 1) ∧
      ordPlace v
        (binaryFormDiscr n
          (C (μ_v ^ 2) * binaryFormAct n !![α_v, 0; δ_v * β_v, δ_v] F)) = 0 := by
  intro n F
  have hg1 : 1 ≤ g := W₁.hg
  obtain ⟨hv2, hv4⟩ :=
    finitePlace_two_and_four_eq_one_of_factorial_unit (n := n) (by omega) hv_fact
  obtain ⟨chg_v, hloc_v, hv_Δ⟩ := hgood
  let F_good : K[X] := (chg_v • W₁).completedBinaryForm
  have hF_good_eq :
      F_good = C ((chg_v.μ : K) ^ 2) * binaryFormAct n chg_v.A.1 F :=
    GeneralHyperellipticChange.smul_completedBinaryForm chg_v W₁
  have hF_good_int : ∀ j : ℕ, v (F_good.coeff j) ≤ 1 := by
    intro j
    dsimp only [F_good, GeneralHyperellipticCurve.completedBinaryForm]
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul]
    refine (FinitePlace.add_le v _ _).trans (max_le ?_ ?_)
    · rw [map_mul, hv4, one_mul]
      exact hloc_v.1 j
    · rw [sq, Polynomial.coeff_mul]
      have hrec :
          ∀ (s : Finset (ℕ × ℕ)),
            (∀ x ∈ s, v ((chg_v • W₁).Q.coeff x.1 * (chg_v • W₁).Q.coeff x.2) ≤ 1) →
              v (∑ x ∈ s, (chg_v • W₁).Q.coeff x.1 * (chg_v • W₁).Q.coeff x.2) ≤ 1 := by
        intro s hs
        induction s using Finset.cons_induction with
        | empty => rw [Finset.sum_empty, map_zero]; exact zero_le_one
        | cons a t _ ih =>
          rw [Finset.sum_cons]
          exact (FinitePlace.add_le v _ _).trans
            (max_le (hs a (Finset.mem_cons_self a t))
              (ih fun b hb => hs b (Finset.mem_cons_of_mem hb)))
      refine hrec _ fun x _ => ?_
      rw [map_mul]
      exact (mul_le_mul (hloc_v.2 x.1) (hloc_v.2 x.2) (apply_nonneg v _) zero_le_one).trans_eq
        (one_mul 1)
  have hv_discr_good : v (binaryFormDiscr n F_good) = 1 := by
    have hΔ_eq :
        (chg_v • W₁).Δ = ((2 : K)⁻¹) ^ (4 * g + 4) * binaryFormDiscr n F_good := rfl
    have hv_apply := hv_Δ
    rw [hΔ_eq, map_mul, map_pow, map_inv₀, hv2, inv_one, one_pow, one_mul] at hv_apply
    exact hv_apply
  have hM_det : chg_v.A.1.det ≠ 0 := chg_v.A.det.ne_zero
  obtain ⟨V_inv, α_v, δ_v, β_v, hV_det, hV_int, hα_ne, hδ_ne, hVM_eq⟩ :=
    exists_iwasawa_left_sl2_triangular_at_place v chg_v.A.1 hM_det
  let μ_v : K := (chg_v.μ : K)
  have hμ_ne : μ_v ≠ 0 := chg_v.μ.ne_zero
  have hF_loc_eq :
      C (μ_v ^ 2) * binaryFormAct n !![α_v, 0; δ_v * β_v, δ_v] F =
        binaryFormAct n V_inv F_good := by
    rw [hF_good_eq, binaryFormAct_C_mul, ← binaryFormAct_mul V_inv chg_v.A.1 hF_deg.le, hVM_eq]
  have hF_good_deg : F_good.natDegree ≤ n :=
    (chg_v • W₁).completedBinaryForm_natDegree_le
  refine ⟨α_v, δ_v, μ_v, β_v, hα_ne, hδ_ne, hμ_ne, ?_, ?_⟩
  · intro j
    rw [hF_loc_eq, Polynomial.coeff_C_mul, map_mul, map_inv₀, hv4, inv_one, one_mul]
    exact GeneralHyperellipticCurve.finitePlace_binaryFormAct_coeff_le_one hV_int hF_good_int j
  · rw [hF_loc_eq]
    have hdiscr_eq :
        binaryFormDiscr n (binaryFormAct n V_inv F_good) = binaryFormDiscr n F_good := by
      rw [binaryFormDiscr_act (by omega) V_inv hF_good_deg, hV_det, one_pow, one_mul]
    rw [hdiscr_eq]
    have hne : binaryFormDiscr n F_good ≠ 0 := (chg_v • W₁).discr_completed_ne_zero
    apply ordPlace_eq_zero_of_notMem_sUnitSupport hne
    rw [mem_sUnitSupport_iff hne]
    exact not_not.mpr hv_discr_good

/-- Subleading Vieta trace coefficient of a finite product of monic linear factors `∏ i ∈ s, (X - C (f i))`. -/
private lemma coeff_subtop_prod_X_sub_C
    {F₀ ι : Type*} [CommRing F₀] (s : Finset ι) (f : ι → F₀) :
    (∀ k : ℕ, s.card < k → (∏ i ∈ s, (X - C (f i) : F₀[X])).coeff k = 0) ∧
    (∏ i ∈ s, (X - C (f i) : F₀[X])).coeff s.card = 1 ∧
    (s.Nonempty →
      (∏ i ∈ s, (X - C (f i) : F₀[X])).coeff (s.card - 1) = -∑ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty =>
    refine ⟨fun k hk => ?_, ?_, fun hne => (Finset.not_nonempty_empty hne).elim⟩
    · rw [Finset.prod_empty, Polynomial.coeff_one]
      exact ite_eq_right_iff.mpr fun h => absurd h (by omega)
    · rw [Finset.prod_empty, Finset.card_empty, Polynomial.coeff_one_zero]
  | cons a t hat ih =>
    obtain ⟨ih_gt, ih_top, ih_sub⟩ := ih
    set P_t : F₀[X] := ∏ i ∈ t, (X - C (f i))
    have hstep :
        ∀ j : ℕ, ((X - C (f a)) * P_t).coeff j = (X * P_t).coeff j - f a * P_t.coeff j :=
      fun j => by rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    refine ⟨fun k hk => ?_, ?_, fun _ => ?_⟩
    · rw [Finset.prod_cons, hstep]
      rw [Finset.card_cons] at hk
      cases k with
      | zero => omega
      | succ m =>
        rw [mul_comm X P_t, Polynomial.coeff_mul_X, ih_gt m (by omega),
          ih_gt (m + 1) (by omega), mul_zero, sub_self]
    · rw [Finset.prod_cons, Finset.card_cons, hstep, mul_comm X P_t, Polynomial.coeff_mul_X,
        ih_top, ih_gt (t.card + 1) (by omega), mul_zero, sub_zero]
    · rw [Finset.prod_cons, Finset.card_cons, Nat.add_sub_cancel, hstep, Finset.sum_cons]
      rcases t.eq_empty_or_nonempty with rfl | ht_ne
      · simp [P_t]
      · have hidx : t.card = (t.card - 1) + 1 := by
          have := Finset.Nonempty.card_pos ht_ne; omega
        have hX : (X * P_t).coeff t.card = P_t.coeff (t.card - 1) := by
          conv_lhs => rw [hidx]
          rw [mul_comm X P_t, Polynomial.coeff_mul_X]
        rw [hX, ih_sub ht_ne, ih_top]
        ring

set_option linter.style.haveILetI false in
/-- Lower bound `(m : ℝ)⁻¹ ≤ v_fin.abv (m : K)` for any positive natural `m ≥ 1` under the
`ℚ`-normalized non-archimedean absolute value `v_fin.abv`. -/
private lemma inv_natCast_le_finPlace_abv
    {K : Type*} [Field K] [NumberField K]
    (v_fin : FinPlace K) {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ)⁻¹ ≤ v_fin.abv (m : K) := by
  let p : ℕ := v_fin.resPrime.val
  haveI : Fact p.Prime := ⟨v_fin.resPrime.property⟩
  let vp : PPlace K p := ⟨v_fin, rfl⟩
  let w_Q : PPlace ℚ p := vp.comap (algebraMap ℚ K)
  have hcomap : v_fin.abv (m : K) = w_Q.val.abv (m : ℚ) := by
    have h1 := vp.abv_comap (algebraMap ℚ K) (m : ℚ)
    simpa only [w_Q, vp, map_natCast] using h1.symm
  rw [hcomap]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm_ne_Q : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let u_Q : FinitePlace ℚ := w_Q.val.mathlib
  have hu_le_abv : u_Q (m : ℚ) ≤ w_Q.val.abv (m : ℚ) := by
    have hpow := w_Q.val.abv_pow_deg (m : ℚ)
    change (w_Q.val.abv (m : ℚ)) ^ w_Q.val.deg = u_Q (m : ℚ) at hpow
    rw [← hpow]
    have habv_le1 : w_Q.val.abv (m : ℚ) ≤ 1 := by
      have hm_int : (m : ℚ) = ((m : 𝓞 ℚ) : ℚ) := by simp
      rw [hm_int]
      exact w_Q.val.abv_le_one (m : 𝓞 ℚ)
    exact (pow_le_pow_of_le_one (w_Q.val.abv.nonneg _) habv_le1 w_Q.val.deg_pos).trans_eq
      (pow_one _)
  have hpf := NumberField.prod_abs_eq_one hm_ne_Q
  let S_m : Finset (FinitePlace ℚ) := insert u_Q (sUnitSupport (m : ℚ) hm_ne_Q)
  have hsupp :
      (fun u : FinitePlace ℚ => u (m : ℚ)).mulSupport ⊆ (S_m : Set (FinitePlace ℚ)) :=
    fun u hu =>
      Finset.mem_coe.mpr (Finset.mem_insert_of_mem ((mem_sUnitSupport_iff hm_ne_Q u).mpr hu))
  rw [finprod_eq_prod_of_mulSupport_subset _ hsupp] at hpf
  have hfin_le : (∏ u ∈ S_m, u (m : ℚ)) ≤ u_Q (m : ℚ) := by
    rw [← Finset.mul_prod_erase S_m (fun u => u (m : ℚ)) (Finset.mem_insert_self u_Q _)]
    have her_le1 : (∏ u ∈ S_m.erase u_Q, u (m : ℚ)) ≤ 1 :=
      Finset.prod_le_one₀ (fun u _ => apply_nonneg u _)
        (fun u _ => IsSIntegral.natCast ∅ m u (Finset.notMem_empty u))
    calc
      u_Q (m : ℚ) * (∏ u ∈ S_m.erase u_Q, u (m : ℚ))
        ≤ u_Q (m : ℚ) * 1 := mul_le_mul_of_nonneg_left her_le1 (apply_nonneg u_Q _)
      _ = u_Q (m : ℚ) := mul_one _
  have hinf_eq : (∏ w : InfinitePlace ℚ, w (m : ℚ) ^ w.mult) = (m : ℝ) := by
    have hper : ∀ w : InfinitePlace ℚ, w (m : ℚ) ^ w.mult = (m : ℝ) ^ w.mult := fun w => by
      rw [InfinitePlace.map_natCast]
    rw [Finset.prod_congr rfl fun w _ => hper w, Finset.prod_pow_eq_pow_sum,
      InfinitePlace.sum_mult_eq, Module.finrank_self, pow_one]
  rw [hinf_eq] at hpf
  have h1 : (1 : ℝ) ≤ (m : ℝ) * w_Q.val.abv (m : ℚ) := by
    calc
      (1 : ℝ) = (m : ℝ) * ∏ u ∈ S_m, u (m : ℚ) := hpf.symm
      _ ≤ (m : ℝ) * u_Q (m : ℚ) := mul_le_mul_of_nonneg_left hfin_le hm_pos.le
      _ ≤ (m : ℝ) * w_Q.val.abv (m : ℚ) := mul_le_mul_of_nonneg_left hu_le_abv hm_pos.le
  rwa [inv_le_iff_one_le_mul₀' hm_pos]

/-- Discrete step approximation under `v_fin.abv`: for any `T > 0`, produces `x : K` (`x ≠ 0`) with
`T / v_fin.step < v_fin.abv x ∧ v_fin.abv x ≤ T`. -/
private lemma exists_finPlace_abv_between_step
    {K : Type*} [Field K] [NumberField K]
    (v_fin : FinPlace K) {T : ℝ} (hT : 0 < T) :
    ∃ x : K, x ≠ 0 ∧ T / v_fin.step < v_fin.abv x ∧ v_fin.abv x ≤ T := by
  have hstep_gt1 : 1 < v_fin.step := v_fin.one_lt_step
  have hstep_pos : 0 < v_fin.step := v_fin.step_pos
  have hlog_step_pos : 0 < Real.log v_fin.step := Real.log_pos hstep_gt1
  let k : ℤ := ⌊Real.log T / Real.log v_fin.step⌋
  obtain ⟨x, hx⟩ := v_fin.exists_abv_eq_step_zpow k
  have hx_pos : 0 < v_fin.abv x := by rw [hx]; exact zpow_pos hstep_pos k
  have hx_ne : x ≠ 0 := by intro h0; rw [h0, map_zero] at hx_pos; exact lt_irrefl 0 hx_pos
  have hk_le : (k : ℝ) * Real.log v_fin.step ≤ Real.log T :=
    (le_div_iff₀ hlog_step_pos).mp (Int.floor_le _)
  have hk_gt : Real.log T < ((k : ℝ) + 1) * Real.log v_fin.step :=
    (div_lt_iff₀ hlog_step_pos).mp (Int.lt_floor_add_one _)
  have habv_le : v_fin.abv x ≤ T := by
    rw [hx, ← Real.rpow_intCast]
    rw [← Real.exp_log (Real.rpow_pos_of_pos hstep_pos _), ← Real.exp_log hT,
      Real.log_rpow hstep_pos]
    exact Real.exp_le_exp.mpr hk_le
  have habv_gt : T / v_fin.step < v_fin.abv x := by
    rw [div_lt_iff₀ hstep_pos, hx, ← zpow_add_one₀ hstep_pos.ne',
      ← Real.rpow_intCast]
    rw [← Real.exp_log hT, ← Real.exp_log (Real.rpow_pos_of_pos hstep_pos _),
      Real.log_rpow hstep_pos, Int.cast_add, Int.cast_one]
    exact Real.exp_lt_exp.mpr hk_gt
  exact ⟨x, hx_ne, habv_gt, habv_le⟩

/-- Squared discrete step approximation under `v_fin.abv`: for any `T > 0`, produces `μ_v : K`
(`μ_v ≠ 0`) with `T / (v_fin.step ^ 2) < (v_fin.abv μ_v) ^ 2 ∧ (v_fin.abv μ_v) ^ 2 ≤ T`. -/
private lemma exists_finPlace_abv_sq_between_step_sq
    {K : Type*} [Field K] [NumberField K]
    (v_fin : FinPlace K) {T : ℝ} (hT : 0 < T) :
    ∃ μ_v : K, μ_v ≠ 0 ∧
      T / (v_fin.step ^ 2) < (v_fin.abv μ_v) ^ 2 ∧ (v_fin.abv μ_v) ^ 2 ≤ T := by
  have hstep_gt1 : 1 < v_fin.step := v_fin.one_lt_step
  have hstep_pos : 0 < v_fin.step := v_fin.step_pos
  have hstep2_gt1 : 1 < v_fin.step ^ 2 := one_lt_pow₀ hstep_gt1 (by norm_num)
  have hstep2_pos : 0 < v_fin.step ^ 2 := pow_pos hstep_pos 2
  have hlog2_pos : 0 < Real.log (v_fin.step ^ 2) := Real.log_pos hstep2_gt1
  let k : ℤ := ⌊Real.log T / Real.log (v_fin.step ^ 2)⌋
  obtain ⟨μ_v, hμ_v⟩ := v_fin.exists_abv_eq_step_zpow k
  have hμ_pos : 0 < v_fin.abv μ_v := by rw [hμ_v]; exact zpow_pos hstep_pos k
  have hμ_ne : μ_v ≠ 0 := by intro h0; rw [h0, map_zero] at hμ_pos; exact lt_irrefl 0 hμ_pos
  have hsq_eq : (v_fin.abv μ_v) ^ 2 = (v_fin.step ^ 2) ^ k := by
    rw [hμ_v, ← zpow_natCast, ← zpow_mul, mul_comm k (2 : ℕ), zpow_mul, zpow_natCast]
  have hk_le : (k : ℝ) * Real.log (v_fin.step ^ 2) ≤ Real.log T :=
    (le_div_iff₀ hlog2_pos).mp (Int.floor_le _)
  have hk_gt : Real.log T < ((k : ℝ) + 1) * Real.log (v_fin.step ^ 2) :=
    (div_lt_iff₀ hlog2_pos).mp (Int.lt_floor_add_one _)
  have hle : (v_fin.abv μ_v) ^ 2 ≤ T := by
    rw [hsq_eq, ← Real.rpow_intCast,
      ← Real.exp_log (Real.rpow_pos_of_pos hstep2_pos _), ← Real.exp_log hT,
      Real.log_rpow hstep2_pos]
    exact Real.exp_le_exp.mpr hk_le
  have hgt : T / (v_fin.step ^ 2) < (v_fin.abv μ_v) ^ 2 := by
    rw [div_lt_iff₀ hstep2_pos, hsq_eq, ← zpow_add_one₀ hstep2_pos.ne',
      ← Real.rpow_intCast, ← Real.exp_log hT,
      ← Real.exp_log (Real.rpow_pos_of_pos hstep2_pos _),
      Real.log_rpow hstep2_pos, Int.cast_add, Int.cast_one]
    exact Real.exp_lt_exp.mpr hk_gt
  exact ⟨μ_v, hμ_ne, hgt, hle⟩

/-- Two-sided `PadicAlgCl p` norm bound from `absoluteLogHeight α ≤ H`. -/
private lemma exp_neg_le_padicAlgCl_norm_le_exp_of_absoluteLogHeight_le
    {G : Type*} [Field G] [NumberField G]
    {p : ℕ} [Fact p.Prime] (ι_G : G →+* PadicAlgCl p)
    {α : G} (hα : α ≠ 0) {H : ℝ} (hH_nn : 0 ≤ H) (hH : absoluteLogHeight α ≤ H) :
    let M : ℝ := (Module.finrank ℚ G : ℝ) * H
    Real.exp (-M) ≤ ‖ι_G α‖ ∧ ‖ι_G α‖ ≤ Real.exp M := by
  intro M
  have hM_nn : 0 ≤ M := mul_nonneg (Nat.cast_nonneg _) hH_nn
  let w_p : PPlace G p := PPlace.ofHom p ι_G
  let u_G : FinitePlace G := w_p.val.mathlib
  have hupper_gen :
      ∀ {β : G}, β ≠ 0 → absoluteLogHeight β ≤ H → ‖ι_G β‖ ≤ Real.exp M := by
    intro β hβ hβH
    have habv_eq : ‖ι_G β‖ = w_p.val.abv β := (PPlace.abv_ofHom p ι_G β).symm
    have hpos : 0 < ‖ι_G β‖ := norm_pos_iff.mpr ((map_ne_zero ι_G).mpr hβ)
    have hpow_deg : ‖ι_G β‖ ^ w_p.val.deg = u_G β := by
      rw [habv_eq]; exact w_p.val.abv_pow_deg β
    have hdeg1 : (1 : ℝ) ≤ (w_p.val.deg : ℝ) := by
      exact_mod_cast w_p.val.deg_pos
    have hlog_le : Real.log ‖ι_G β‖ ≤ M := by
      by_cases hle1 : ‖ι_G β‖ ≤ 1
      · exact (Real.log_nonpos hpos.le hle1).trans hM_nn
      · push Not at hle1
        have hlog_pos : 0 ≤ Real.log ‖ι_G β‖ := Real.log_nonneg hle1.le
        calc
          Real.log ‖ι_G β‖ = 1 * Real.log ‖ι_G β‖ := (one_mul _).symm
          _ ≤ (w_p.val.deg : ℝ) * Real.log ‖ι_G β‖ :=
              mul_le_mul_of_nonneg_right hdeg1 hlog_pos
          _ = Real.log (u_G β) := by rw [← hpow_deg, Real.log_pow]
          _ ≤ Real.posLog (u_G β) := by
              have hu_pos : 0 < u_G β := FinitePlace.pos_iff.mpr hβ
              rw [Real.posLog_eq_log_max_one hu_pos.le]
              exact Real.log_le_log hu_pos (le_max_right 1 _)
          _ = ∑ u ∈ ({u_G} : Finset (FinitePlace G)), Real.posLog (u β) :=
              (Finset.sum_singleton _ _).symm
          _ ≤ Height.logHeight₁ β := sum_posLog_finitePlace_le_logHeight₁ {u_G} β
          _ = (Module.finrank ℚ G : ℝ) * absoluteLogHeight β :=
              logHeight₁_eq_finrank_mul_absoluteLogHeight β
          _ ≤ M := mul_le_mul_of_nonneg_left hβH (Nat.cast_nonneg _)
    rw [← Real.exp_log hpos]
    exact Real.exp_le_exp.mpr hlog_le
  have hup := hupper_gen hα hH
  have hinv := hupper_gen (inv_ne_zero hα) (by rw [absoluteLogHeight_inv]; exact hH)
  rw [map_inv₀, norm_inv] at hinv
  have hpos_α : 0 < ‖ι_G α‖ := norm_pos_iff.mpr ((map_ne_zero ι_G).mpr hα)
  have hlow : Real.exp (-M) ≤ ‖ι_G α‖ := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos M) hpos_α]
    exact hinv
  exact ⟨hlow, hup⟩

set_option linter.style.haveILetI false in
set_option maxHeartbeats 800000 in
/-- **Non-Archimedean `v`-Adic Julia & Vieta-Trace Local Triangular Reduction**:
For any degree-`n` (`n ≥ 4`) separable polynomial `F : K[X]` splitting over `G` with all 4-root
cross-ratio logarithmic heights bounded by `H_cr ≥ 0`, and any finite place `v : FinitePlace K`,
constructs `(α_v, δ_v, μ_v, β_v)` in `K` (`α_v, δ_v, μ_v ≠ 0`) such that
`C (4⁻¹) * (C (μ_v ^ 2) * binaryFormAct n !![α_v, 0; δ_v * β_v, δ_v] F)` is `v`-integral and
`(ordPlace v (binaryFormDiscr n (C (μ_v ^ 2) * binaryFormAct n !![α_v, 0; δ_v * β_v, δ_v] F)) : ℝ) * log N(v)`
is bounded linearly in `[K : ℚ] * ([G : ℚ] * H_cr + log n + log 4) + log N(v)`, completely
independent of the initial height or discriminant of `F`. -/
private lemma exists_local_triangular_julia_reduction_at_place
    {K G : Type u} [Field K] [NumberField K] [Field G] [NumberField G] [Algebra K G]
    {n : ℕ} (hn4 : 4 ≤ n) {F : K[X]} (hF_deg : F.natDegree = n)
    (hF_discr : binaryFormDiscr n F ≠ 0) (hsp : (F.map (algebraMap K G)).Splits)
    {H_cr : ℝ} (hH_cr_nn : 0 ≤ H_cr)
    (hcr_le : ∀ {θ₁ θ₂ θ₃ θ₄ : G},
      θ₁ ∈ (F.map (algebraMap K G)).roots.toFinset →
      θ₂ ∈ (F.map (algebraMap K G)).roots.toFinset →
      θ₃ ∈ (F.map (algebraMap K G)).roots.toFinset →
      θ₄ ∈ (F.map (algebraMap K G)).roots.toFinset →
      θ₁ ≠ θ₂ → θ₁ ≠ θ₃ → θ₁ ≠ θ₄ → θ₂ ≠ θ₃ → θ₂ ≠ θ₄ → θ₃ ≠ θ₄ →
      absoluteLogHeight (fourRootCrossRatio θ₁ θ₂ θ₃ θ₄) ≤ H_cr)
    (v : FinitePlace K) :
    let N_v : ℝ := (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
    ∃ (α_v δ_v μ_v β_v : K),
      α_v ≠ 0 ∧ δ_v ≠ 0 ∧ μ_v ≠ 0 ∧
      (∀ j : ℕ,
        v ((C ((4 : K)⁻¹) *
          (C (μ_v ^ 2) * binaryFormAct n !![α_v, 0; δ_v * β_v, δ_v] F)).coeff j) ≤ 1) ∧
      (ordPlace v
          (binaryFormDiscr n
            (C (μ_v ^ 2) * binaryFormAct n !![α_v, 0; δ_v * β_v, δ_v] F)) : ℝ) *
        Real.log N_v ≤
      4 * (n : ℝ) ^ 2 *
        ((Module.finrank ℚ K : ℝ) *
          ((Module.finrank ℚ G : ℝ) * H_cr + Real.log (n : ℝ) + Real.log 4) +
          Real.log N_v) := by
  intro N_v
  have hn_r4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
  have h2n2_pos : (0 : ℝ) < 2 * (n : ℝ) - 2 := by linarith
  let φ_G := algebraMap K G
  let R : Finset G := (F.map φ_G).roots.toFinset
  have hsep : F.Separable := separable_of_binaryFormDiscr_ne_zero (by omega) hF_deg hF_discr
  have hnodup : (F.map φ_G).roots.Nodup := Polynomial.nodup_roots hsep.map
  have hcard_R : R.card = n := by
    dsimp only [R]
    rw [Multiset.toFinset_card_of_nodup hnodup, ← hsp.natDegree_eq_card_roots,
      (F.natDegree_map_eq_of_injective φ_G.injective).trans hF_deg]
  have hR_ne : R.Nonempty := Finset.card_pos.mp (by rw [hcard_R]; omega)
  have hF0 : F ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hF_deg; omega
  have hbn_ne : F.coeff n ≠ 0 := by
    rw [← hF_deg]; exact Polynomial.leadingCoeff_ne_zero.mpr hF0
  let v_fin : FinPlace K := v.maximalIdeal
  have hv_mathlib : v_fin.mathlib = v := by
    dsimp only [FinPlace.mathlib, v_fin]
    exact finitePlace_mk_maximalIdeal v
  have hv_pow_deg : ∀ x : K, (v_fin.abv x) ^ v_fin.deg = v x := fun x => by
    rw [v_fin.abv_pow_deg, hv_mathlib]
  let p : ℕ := v_fin.resPrime.val
  haveI : Fact p.Prime := ⟨v_fin.resPrime.property⟩
  let vp : PPlace K p := ⟨v_fin, rfl⟩
  have hdeg_le_K : v_fin.deg ≤ Module.finrank ℚ K := by
    have hcard := vp.card_fiber (PadicAlgCl p)
    change Nat.card {σ : K →+* PadicAlgCl p // PPlace.ofHom p σ = vp} = v_fin.deg at hcard
    rw [← hcard]
    have hinj :
        Function.Injective
          (fun σ : {σ : K →+* PadicAlgCl p // PPlace.ofHom p σ = vp} =>
            σ.val.toRatAlgHom) := by
      intro σ₁ σ₂ h
      apply Subtype.ext
      ext x
      exact AlgHom.congr_fun h x
    letI : Fintype {σ : K →+* PadicAlgCl p // PPlace.ofHom p σ = vp} :=
      Fintype.ofInjective _ hinj
    rw [Nat.card_eq_fintype_card]
    exact (Fintype.card_le_of_injective _ hinj).trans_eq (AlgHom.card ℚ K (PadicAlgCl p))
  let K_v := vp.place.Completion
  let ι_Kv : K_v →ₐ[ℚ_[p]] PadicAlgCl p := vp.extension vp.embedding vp.ofHom_embedding
  have hι_Kv_norm : ∀ y : K_v, ‖ι_Kv y‖ = ‖y‖ := fun y => vp.norm_algHom ι_Kv y
  have hι_Kv_K : ∀ x : K, ι_Kv (algebraMap K K_v x) = vp.embedding x :=
    fun x => vp.extension_apply vp.embedding vp.ofHom_embedding x
  letI : IsScalarTower ℚ K G := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  haveI : FiniteDimensional K G := FiniteDimensional.right ℚ K G
  let lift_G : {σ : G →+* PadicAlgCl p // ∀ x : K, σ (φ_G x) = vp.embedding x} := by
    letI : Algebra K (PadicAlgCl p) := vp.embedding.toAlgebra
    let L : G →ₐ[K] PadicAlgCl p := IsAlgClosed.lift
    exact ⟨L.toRingHom, fun x => L.commutes x⟩
  let ι_G : G →+* PadicAlgCl p := lift_G.1
  have hι_G_comm : ∀ x : K, ι_G (φ_G x) = vp.embedding x := lift_G.2
  let abv_v : G → ℝ := fun z => ‖ι_G z‖
  have habv_v : IsMulPlaceNorm abv_v := IsMulPlaceNorm.of_ringHom_normedField ι_G
  have hultra_v : ∀ x y : G, abv_v (x + y) ≤ max (abv_v x) (abv_v y) := fun x y => by
    dsimp only [abv_v]; rw [map_add]; exact IsUltrametricDist.norm_add_le_max _ _
  have habv_v_K : ∀ x : K, abv_v (φ_G x) = v_fin.abv x := fun x => by
    dsimp only [abv_v]; rw [hι_G_comm x, vp.norm_embedding x]
  let M_cr : ℝ := (Module.finrank ℚ G : ℝ) * H_cr
  have hM_cr_nn : 0 ≤ M_cr := mul_nonneg (Nat.cast_nonneg _) hH_cr_nn
  have hpair_v :
      ∀ {θ₁ θ₂ : G},
        θ₁ ∈ R → θ₂ ∈ R → θ₁ ≠ θ₂ →
          juliaPairwiseDet abv_v n F θ₁ θ₂ ≤ Real.exp M_cr := by
    intro θ₁ θ₂ h1 h2 h12
    have hid := juliaPairwiseDet_pow_eq_prod_one_sub_crossRatio habv_v hn4 hF_deg hF_discr hsp
      h1 h2 h12
    dsimp only at hid
    let U := (R.erase θ₁).erase θ₂
    have hθ₂_er : θ₂ ∈ R.erase θ₁ := Finset.mem_erase.mpr ⟨h12.symm, h2⟩
    have hcard_U : U.card = n - 2 := by
      dsimp only [U]
      rw [Finset.card_erase_of_mem hθ₂_er, Finset.card_erase_of_mem h1, hcard_R]; omega
    let E_exp : ℕ := (n - 1) * (n - 2)
    have hE_pos : 0 < E_exp := Nat.mul_pos (by omega) (by omega)
    let K_exp : ℕ := (n - 2) * (n - 3)
    have hK_le_E : K_exp ≤ E_exp := by
      dsimp only [K_exp, E_exp]
      calc
        (n - 2) * (n - 3) ≤ (n - 2) * (n - 1) := Nat.mul_le_mul_left (n - 2) (by omega)
        _ = (n - 1) * (n - 2) := Nat.mul_comm _ _
    have hfactor_up :
        ∀ θ₃ ∈ U, ∀ θ₄ ∈ U.erase θ₃,
          abv_v (1 - fourRootCrossRatio θ₁ θ₂ θ₃ θ₄) ≤ Real.exp M_cr := by
      intro θ₃ h3U θ₄ h4er
      have h4U : θ₄ ∈ U := Finset.mem_of_mem_erase h4er
      have h3R : θ₃ ∈ R := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h3U)
      have h4R : θ₄ ∈ R := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h4U)
      have h13 : θ₁ ≠ θ₃ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase h3U)).1.symm
      have h14 : θ₁ ≠ θ₄ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase h4U)).1.symm
      have h23 : θ₂ ≠ θ₃ := (Finset.mem_erase.mp h3U).1.symm
      have h24 : θ₂ ≠ θ₄ := (Finset.mem_erase.mp h4U).1.symm
      have h34 : θ₃ ≠ θ₄ := (Finset.mem_erase.mp h4er).1.symm
      have hne0 : 1 - fourRootCrossRatio θ₁ θ₂ θ₃ θ₄ ≠ 0 :=
        sub_ne_zero.mpr (fourRootCrossRatio_ne_one h12 h14 h23 h34).symm
      have heq_cr : 1 - fourRootCrossRatio θ₁ θ₂ θ₃ θ₄ = fourRootCrossRatio θ₁ θ₃ θ₂ θ₄ := by
        rw [one_sub_fourRootCrossRatio h14 h23]; unfold fourRootCrossRatio; rfl
      have hcr_bd : absoluteLogHeight (1 - fourRootCrossRatio θ₁ θ₂ θ₃ θ₄) ≤ H_cr := by
        rw [heq_cr]; exact hcr_le h1 h3R h2 h4R h13 h12 h14 h23.symm h34 h24
      exact (exp_neg_le_padicAlgCl_norm_le_exp_of_absoluteLogHeight_le ι_G hne0 hH_cr_nn hcr_bd).2
    have hprod_up :
        (∏ θ₃ ∈ U, ∏ θ₄ ∈ U.erase θ₃, abv_v (1 - fourRootCrossRatio θ₁ θ₂ θ₃ θ₄)) ≤
          (Real.exp M_cr) ^ E_exp := by
      have h1_up :
          (∏ θ₃ ∈ U, ∏ θ₄ ∈ U.erase θ₃, abv_v (1 - fourRootCrossRatio θ₁ θ₂ θ₃ θ₄)) ≤
            ∏ θ₃ ∈ U, ∏ _θ₄ ∈ U.erase θ₃, Real.exp M_cr :=
        Finset.prod_le_prod₀ (fun _ _ => Finset.prod_nonneg fun _ _ => norm_nonneg _)
          fun θ₃ h3 => Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
            fun θ₄ h4 => hfactor_up θ₃ h3 θ₄ h4
      have hconst :
          (∏ θ₃ ∈ U, ∏ _θ₄ ∈ U.erase θ₃, Real.exp M_cr) = (Real.exp M_cr) ^ K_exp := by
        have hper : ∀ θ₃ ∈ U, (∏ _θ₄ ∈ U.erase θ₃, Real.exp M_cr) =
            (Real.exp M_cr) ^ (n - 3) := fun θ₃ h3 => by
          rw [Finset.prod_const, Finset.card_erase_of_mem h3, hcard_U,
            show n - 2 - 1 = n - 3 by omega]
        rw [Finset.prod_congr rfl hper, Finset.prod_const, hcard_U, ← pow_mul,
          Nat.mul_comm (n - 3) (n - 2)]
      rw [hconst] at h1_up
      exact h1_up.trans (pow_le_pow_right₀ (Real.one_le_exp hM_cr_nn) hK_le_E)
    rw [← hid] at hprod_up
    by_contra hgt
    push Not at hgt
    exact (not_lt_of_ge hprod_up) (pow_lt_pow_left₀ hgt (Real.exp_pos _).le hE_pos.ne')
  obtain ⟨θ₁, hθ₁, hθ₁_min⟩ :=
    Finset.exists_min_image R (juliaRootScale abv_v n F) hR_ne
  let t₁ : ℝ := juliaRootScale abv_v n F θ₁
  have ht₁_pos : 0 < t₁ := juliaRootScale_pos habv_v (by omega) hF_deg hF_discr hsp hθ₁
  let η₁ : PadicAlgCl p := ι_G θ₁
  have hβ_exists :
      ∃ β_v : K, abv_v (φ_G β_v - θ₁) ≤ (n : ℝ) * Real.exp M_cr * t₁ ^ 2 := by
    letI : Algebra K_v (PadicAlgCl p) := ι_Kv.toRingHom.toAlgebra
    have halg_eq : algebraMap K_v (PadicAlgCl p) = ι_Kv.toRingHom := rfl
    letI : IsScalarTower ℚ_[p] K_v (PadicAlgCl p) :=
      IsScalarTower.of_algebraMap_eq fun x => (ι_Kv.commutes x).symm
    haveI : Normal K_v (PadicAlgCl p) :=
      Normal.tower_top_of_normal ℚ_[p] K_v (PadicAlgCl p)
    let F_mon : K[X] := C ((F.coeff n)⁻¹) * F
    have hF_mon_monic : F_mon.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff,
        Polynomial.natDegree_C_mul (inv_ne_zero hbn_ne), hF_deg]
      dsimp only [F_mon]; rw [Polynomial.coeff_C_mul, inv_mul_cancel₀ hbn_ne]
    have hF_mon_deg : F_mon.natDegree = n :=
      (Polynomial.natDegree_C_mul (inv_ne_zero hbn_ne)).trans hF_deg
    let P_Kv : K_v[X] := F_mon.map (algebraMap K K_v)
    have hP_Kv_monic : P_Kv.Monic := hF_mon_monic.map (algebraMap K K_v)
    have hP_Kv_deg : P_Kv.natDegree = n :=
      (F_mon.natDegree_map_eq_of_injective (algebraMap K K_v).injective).trans hF_mon_deg
    have hP_Kv_ne : P_Kv ≠ 0 := hP_Kv_monic.ne_zero
    have hFG_fact : F_mon.map φ_G = ∏ θ ∈ R, (X - C θ) := by
      have hsp_mon : (F_mon.map φ_G).Splits := by
        dsimp only [F_mon]; rw [Polynomial.map_mul, Polynomial.map_C]
        exact Polynomial.Splits.mul (Polynomial.Splits.C _) hsp
      have hnd_mon : (F_mon.map φ_G).roots.Nodup := by
        dsimp only [F_mon]
        rw [Polynomial.map_mul, Polynomial.map_C,
          Polynomial.roots_C_mul _ ((map_ne_zero φ_G).mpr (inv_ne_zero hbn_ne))]
        exact hnodup
      have hr_mon : (F_mon.map φ_G).roots.toFinset = R := by
        dsimp only [F_mon, R]
        rw [Polynomial.map_mul, Polynomial.map_C,
          Polynomial.roots_C_mul _ ((map_ne_zero φ_G).mpr (inv_ne_zero hbn_ne))]
      have h1 := hsp_mon.eq_prod_roots_of_monic (hF_mon_monic.map φ_G)
      rw [h1, ← hr_mon]
      have hrec : ∀ (s : Multiset G), s.Nodup →
          (s.map fun a => (X - C a : G[X])).prod = ∏ α ∈ s.toFinset, (X - C α) := by
        intro s hs
        induction s using Multiset.induction_on with
        | empty => simp
        | cons a t ih =>
          obtain ⟨ha_not, ht_nd⟩ := Multiset.nodup_cons.mp hs
          rw [Multiset.map_cons, Multiset.prod_cons, Multiset.toFinset_cons,
            Finset.prod_insert (Multiset.mem_toFinset.not.mpr ha_not), ih ht_nd]
      exact hrec _ hnd_mon
    have hmap_P_Kv :
        P_Kv.map (algebraMap K_v (PadicAlgCl p)) = (F_mon.map φ_G).map ι_G := by
      dsimp only [P_Kv]
      rw [Polynomial.map_map, Polynomial.map_map]
      congr 1
      ext x
      rw [RingHom.comp_apply, RingHom.comp_apply, halg_eq]
      change ι_Kv (algebraMap K K_v x) = ι_G (φ_G x)
      rw [hι_Kv_K x, hι_G_comm x]
    have hη₁_aeval : Polynomial.aeval η₁ P_Kv = 0 := by
      rw [Polynomial.aeval_def, ← Polynomial.eval_map, hmap_P_Kv, hFG_fact,
        Polynomial.map_prod, Polynomial.eval_prod]
      refine Finset.prod_eq_zero hθ₁ ?_
      simp [η₁]
    have hη₁_int : IsIntegral K_v η₁ := ⟨P_Kv, hP_Kv_monic, hη₁_aeval⟩
    let μ_min : K_v[X] := minpoly K_v η₁
    let m : ℕ := μ_min.natDegree
    have hμ_monic : μ_min.Monic := minpoly.monic hη₁_int
    have hμ_irr : Irreducible μ_min := minpoly.irreducible hη₁_int
    have hμ_sep : μ_min.Separable := hμ_irr.separable
    have hm_pos : 1 ≤ m := minpoly.natDegree_pos hη₁_int
    have hμ_dvd : μ_min ∣ P_Kv := minpoly.dvd K_v η₁ hη₁_aeval
    have hm_le_n : m ≤ n :=
      (Polynomial.natDegree_le_of_dvd hμ_dvd hP_Kv_ne).trans_eq hP_Kv_deg
    let μ_map : (PadicAlgCl p)[X] := μ_min.map (algebraMap K_v (PadicAlgCl p))
    have hμ_map_monic : μ_map.Monic := hμ_monic.map _
    have hμ_map_deg : μ_map.natDegree = m :=
      μ_min.natDegree_map_eq_of_injective (algebraMap K_v (PadicAlgCl p)).injective
    have hμ_map_sp : μ_map.Splits := IsAlgClosed.splits μ_map
    have hμ_map_nd : μ_map.roots.Nodup := Polynomial.nodup_roots hμ_sep.map
    let S_η : Finset (PadicAlgCl p) := μ_map.roots.toFinset
    have hcard_Sη : S_η.card = m := by
      dsimp only [S_η]
      rw [Multiset.toFinset_card_of_nodup hμ_map_nd, ← hμ_map_sp.natDegree_eq_card_roots,
        hμ_map_deg]
    have hSη_ne : S_η.Nonempty := Finset.card_pos.mp (by rw [hcard_Sη]; omega)
    have hμ_map_prod : μ_map = ∏ η' ∈ S_η, (X - C η') := by
      have h1 := hμ_map_sp.eq_prod_roots_of_monic hμ_map_monic
      rw [h1]
      have hrec : ∀ (s : Multiset (PadicAlgCl p)), s.Nodup →
          (s.map fun a => (X - C a : (PadicAlgCl p)[X])).prod =
            ∏ α ∈ s.toFinset, (X - C α) := by
        intro s hs
        induction s using Multiset.induction_on with
        | empty => simp
        | cons a t ih =>
          obtain ⟨ha_not, ht_nd⟩ := Multiset.nodup_cons.mp hs
          rw [Multiset.map_cons, Multiset.prod_cons, Multiset.toFinset_cons,
            Finset.prod_insert (Multiset.mem_toFinset.not.mpr ha_not), ih ht_nd]
      exact hrec _ hμ_map_nd
    have hvieta_trace :
        algebraMap K_v (PadicAlgCl p) (μ_min.coeff (m - 1)) = -∑ η' ∈ S_η, η' := by
      have hc : μ_map.coeff (S_η.card - 1) = -∑ η' ∈ S_η, η' := by
        conv_lhs => rw [hμ_map_prod]
        exact (coeff_subtop_prod_X_sub_C S_η id).2.2 hSη_ne
      rw [hcard_Sη] at hc
      dsimp only [μ_map] at hc
      rwa [Polynomial.coeff_map] at hc
    have hconj_bound :
        ∀ η' ∈ S_η, ‖η' - η₁‖ ≤ Real.exp M_cr * t₁ ^ 2 := by
      intro η' hη'
      by_cases hsame : η' = η₁
      · rw [hsame, sub_self, norm_zero]
        exact mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
      have hη'_mem_roots : η' ∈ μ_map.roots := Multiset.mem_toFinset.mp hη'
      have hη'_eval_μ : μ_map.eval η' = 0 :=
        (Polynomial.mem_roots hμ_map_monic.ne_zero).mp hη'_mem_roots
      obtain ⟨Q_Kv, hPQ⟩ := hμ_dvd
      have hη'_eval_P : (P_Kv.map (algebraMap K_v (PadicAlgCl p))).eval η' = 0 := by
        rw [hPQ, Polynomial.map_mul, Polynomial.eval_mul,
          show μ_min.map (algebraMap K_v (PadicAlgCl p)) = μ_map from rfl,
          hη'_eval_μ, zero_mul]
      rw [hmap_P_Kv, hFG_fact, Polynomial.map_prod, Polynomial.eval_prod] at hη'_eval_P
      obtain ⟨θ', hθ'_R, hθ'_zero⟩ := Finset.prod_eq_zero_iff.mp hη'_eval_P
      simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hθ'_zero
      have hθ'_ne : θ' ≠ θ₁ := by
        intro h; apply hsame; rw [hθ'_zero, h]
      let E₁ : IntermediateField K_v (PadicAlgCl p) :=
        IntermediateField.adjoin K_v ({η₁} : Set (PadicAlgCl p))
      let pb : PowerBasis K_v E₁ := IntermediateField.adjoin.powerBasis hη₁_int
      have hpb_val : algebraMap E₁ (PadicAlgCl p) pb.gen = η₁ := by
        dsimp only [pb]
        rw [IntermediateField.adjoin.powerBasis_gen hη₁_int]
        rfl
      have hmin_pb : minpoly K_v pb.gen = μ_min := by
        have h := minpoly.algHom_eq (IntermediateField.val E₁)
          (IntermediateField.val E₁).injective pb.gen
        change minpoly K_v (algebraMap E₁ (PadicAlgCl p) pb.gen) = minpoly K_v pb.gen at h
        rw [hpb_val] at h
        exact h.symm
      have hη'_aeval_pb : Polynomial.aeval η' (minpoly K_v pb.gen) = 0 := by
        rw [hmin_pb, Polynomial.aeval_def, ← Polynomial.eval_map]
        exact hη'_eval_μ
      let ψ₀ : E₁ →ₐ[K_v] PadicAlgCl p := pb.lift η' hη'_aeval_pb
      have hψ₀_gen : ψ₀ pb.gen = η' := pb.lift_gen η' hη'_aeval_pb
      let τ_Kv : PadicAlgCl p →ₐ[K_v] PadicAlgCl p := ψ₀.liftNormal (PadicAlgCl p)
      have hτ_η₁ : τ_Kv η₁ = η' := by
        rw [← hpb_val]
        exact (ψ₀.liftNormal_commutes (PadicAlgCl p) pb.gen).trans hψ₀_gen
      let τ_Qp : PadicAlgCl p →ₐ[ℚ_[p]] PadicAlgCl p := τ_Kv.restrictScalars ℚ_[p]
      have hτ_norm_G : ∀ z : G, ‖τ_Kv (ι_G z)‖ = ‖ι_G z‖ := by
        intro z
        have hpost := PPlace.ofHom_postcomp (K := G) ι_G τ_Qp
        have h1 := PPlace.abv_ofHom p (τ_Qp.toRingHom.comp ι_G) z
        have h2 := PPlace.abv_ofHom p ι_G z
        rw [hpost] at h1
        exact h1.symm.trans h2
      have hτ_K_fix : ∀ x : K, τ_Kv (ι_G (φ_G x)) = ι_G (φ_G x) := by
        intro x
        have heq : ι_G (φ_G x) = algebraMap K_v (PadicAlgCl p) (algebraMap K K_v x) := by
          rw [halg_eq]; change ι_G (φ_G x) = ι_Kv (algebraMap K K_v x)
          rw [hι_G_comm x, hι_Kv_K x]
        rw [heq, τ_Kv.commutes]
      have hτ_deriv :
          τ_Kv (ι_G ((F.map φ_G).derivative.eval θ₁)) =
            ι_G ((F.map φ_G).derivative.eval θ') := by
        rw [Polynomial.derivative_map]
        have hev :
            ∀ θ : G,
              ι_G ((F.derivative.map φ_G).eval θ) =
                (F.derivative.map (ι_G.comp φ_G)).eval (ι_G θ) := fun θ => by
          rw [Polynomial.eval_map, Polynomial.hom_eval₂, ← Polynomial.eval_map]
        rw [hev θ₁, hev θ', Polynomial.eval_map]
        change τ_Kv.toRingHom (Polynomial.eval₂ (ι_G.comp φ_G) (ι_G θ₁) F.derivative) = _
        rw [Polynomial.hom_eval₂, ← Polynomial.eval_map]
        have hcomp_fix : τ_Kv.toRingHom.comp (ι_G.comp φ_G) = ι_G.comp φ_G := by
          ext x; exact hτ_K_fix x
        rw [hcomp_fix]
        change (F.derivative.map (ι_G.comp φ_G)).eval (τ_Kv η₁) = _
        rw [hτ_η₁, hθ'_zero]
      have ht_eq : juliaRootScale abv_v n F θ' = t₁ := by
        dsimp only [t₁]
        unfold juliaRootScale
        congr 2
        dsimp only [abv_v]
        rw [← hτ_deriv, hτ_norm_G]
      have hp_det := hpair_v hθ'_R hθ₁ hθ'_ne
      unfold juliaPairwiseDet at hp_det
      rw [ht_eq] at hp_det
      have hnorm_sub : ‖η' - η₁‖ = abv_v (θ' - θ₁) := by
        dsimp only [abv_v, η₁]; rw [hθ'_zero, ← map_sub]
      rw [hnorm_sub, ← sq] at *
      exact (div_le_iff₀ (pow_pos ht₁_pos 2)).mp hp_det
    have hm_ne_Kv : (m : K_v) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    let b_hat : K_v := -μ_min.coeff (m - 1) / (m : K_v)
    have hb_hat_diff :
        ι_Kv b_hat - η₁ =
          ((m : PadicAlgCl p))⁻¹ * ∑ η' ∈ S_η, (η' - η₁) := by
      have hcast_b :
          ι_Kv b_hat = ((m : PadicAlgCl p))⁻¹ * ∑ η' ∈ S_η, η' := by
        dsimp only [b_hat]
        have h1 : ι_Kv b_hat = algebraMap K_v (PadicAlgCl p) (-μ_min.coeff (m - 1) / (m : K_v)) := rfl
        rw [h1, map_div₀, map_neg, hvieta_trace, neg_neg, map_natCast, div_eq_inv_mul]
      rw [hcast_b, Finset.sum_sub_distrib, Finset.sum_const, hcard_Sη, nsmul_eq_mul]
      have hm_ne_alg : (m : PadicAlgCl p) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [mul_sub, inv_mul_cancel_left₀ hm_ne_alg]
    have hsum_ultra :
        ‖∑ η' ∈ S_η, (η' - η₁)‖ ≤ Real.exp M_cr * t₁ ^ 2 := by
      have hrec :
          ∀ (T : Finset (PadicAlgCl p)),
            (∀ x ∈ T, ‖x - η₁‖ ≤ Real.exp M_cr * t₁ ^ 2) →
              ‖∑ x ∈ T, (x - η₁)‖ ≤ Real.exp M_cr * t₁ ^ 2 := by
        intro T hT
        induction T using Finset.cons_induction with
        | empty =>
          rw [Finset.sum_empty, norm_zero]
          exact mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
        | cons a U _ ih =>
          rw [Finset.sum_cons]
          exact (IsUltrametricDist.norm_add_le_max _ _).trans
            (max_le (hT a (Finset.mem_cons_self a U))
              (ih fun b hb => hT b (Finset.mem_cons_of_mem hb)))
      exact hrec S_η hconj_bound
    have hm_inv_norm : ‖((m : PadicAlgCl p))⁻¹‖ ≤ (n : ℝ) := by
      rw [norm_inv]
      have hm_norm_eq : ‖(m : PadicAlgCl p)‖ = v_fin.abv (m : K) := by
        have h1 : (m : PadicAlgCl p) = vp.embedding (m : K) := (map_natCast vp.embedding m).symm
        rw [h1, vp.norm_embedding]
      rw [hm_norm_eq]
      have hlow := inv_natCast_le_finPlace_abv v_fin hm_pos
      have hm_rpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
      have habv_pos : 0 < v_fin.abv (m : K) :=
        lt_of_lt_of_le (inv_pos.mpr hm_rpos) hlow
      have hinv_le : (v_fin.abv (m : K))⁻¹ ≤ (m : ℝ) :=
        (inv_le_comm₀ habv_pos hm_rpos).mpr hlow
      exact hinv_le.trans (by exact_mod_cast hm_le_n)
    have hb_hat_norm :
        ‖ι_Kv b_hat - η₁‖ ≤ (n : ℝ) * Real.exp M_cr * t₁ ^ 2 := by
      rw [hb_hat_diff, norm_mul]
      calc
        ‖((m : PadicAlgCl p))⁻¹‖ * ‖∑ η' ∈ S_η, (η' - η₁)‖
          ≤ (n : ℝ) * (Real.exp M_cr * t₁ ^ 2) :=
            mul_le_mul hm_inv_norm hsum_ultra (norm_nonneg _) (by linarith)
        _ = (n : ℝ) * Real.exp M_cr * t₁ ^ 2 := by ring
    have hrad_pos : 0 < (n : ℝ) * Real.exp M_cr * t₁ ^ 2 :=
      mul_pos (mul_pos (by linarith) (Real.exp_pos _)) (pow_pos ht₁_pos 2)
    have hdense := Metric.mem_closure_range_iff.mp (vp.place.denseRange_algebraMap b_hat)
      ((n : ℝ) * Real.exp M_cr * t₁ ^ 2) hrad_pos
    obtain ⟨β_v, hβ_dist⟩ := hdense
    rw [dist_eq_norm, norm_sub_rev] at hβ_dist
    refine ⟨β_v, ?_⟩
    have hsplit :
        ι_G (φ_G β_v - θ₁) =
          ι_Kv (algebraMap K K_v β_v - b_hat) + (ι_Kv b_hat - η₁) := by
      rw [map_sub, map_sub, hι_Kv_K β_v, hι_G_comm β_v]
      dsimp only [η₁]; ring
    dsimp only [abv_v]
    rw [hsplit]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ hb_hat_norm)
    rw [hι_Kv_norm]
    exact hβ_dist.le
  obtain ⟨β_v, hβ_v_bd⟩ := hβ_exists
  obtain ⟨α_v, hα_ne, hα_gt, hα_le⟩ := exists_finPlace_abv_between_step v_fin ht₁_pos
  obtain ⟨δ_v, hδ_ne, hδ_gt, hδ_le⟩ :=
    exists_finPlace_abv_between_step v_fin (inv_pos.mpr ht₁_pos)
  let M_Jul : ℝ := (n : ℝ) * Real.exp M_cr
  have hM_Jul_pos : 0 < M_Jul := mul_pos (by linarith) (Real.exp_pos _)
  have hM_Jul_ge1 : 1 ≤ M_Jul :=
    one_le_mul_of_one_le_of_one_le (by linarith) (Real.one_le_exp hM_cr_nn)
  let A_v : Matrix (Fin 2) (Fin 2) K := !![α_v, 0; δ_v * β_v, δ_v]
  have hrow0 :
      ∀ θ ∈ R,
        abv_v (φ_G (A_v 0 0) - θ * φ_G (A_v 0 1)) / juliaRootScale abv_v n F θ ≤ M_Jul := by
    intro θ hθ
    have htk_pos : 0 < juliaRootScale abv_v n F θ :=
      juliaRootScale_pos habv_v (by omega) hF_deg hF_discr hsp hθ
    have ht_min : t₁ ≤ juliaRootScale abv_v n F θ := hθ₁_min θ hθ
    dsimp only [A_v, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [map_zero, mul_zero, sub_zero, habv_v_K α_v]
    have h1 : v_fin.abv α_v / juliaRootScale abv_v n F θ ≤ 1 := by
      rw [div_le_one htk_pos]; exact hα_le.trans ht_min
    exact h1.trans hM_Jul_ge1
  have hrow1 :
      ∀ θ ∈ R,
        abv_v (φ_G (A_v 1 0) - θ * φ_G (A_v 1 1)) / juliaRootScale abv_v n F θ ≤ M_Jul := by
    intro θ hθ
    have htk_pos : 0 < juliaRootScale abv_v n F θ :=
      juliaRootScale_pos habv_v (by omega) hF_deg hF_discr hsp hθ
    have ht_min : t₁ ≤ juliaRootScale abv_v n F θ := hθ₁_min θ hθ
    dsimp only [A_v, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hfactor :
        φ_G (δ_v * β_v) - θ * φ_G δ_v =
          φ_G δ_v * ((φ_G β_v - θ₁) + (θ₁ - θ)) := by
      rw [map_mul]; ring
    rw [hfactor, habv_v.map_mul, habv_v_K δ_v]
    have hmax_bd :
        abv_v ((φ_G β_v - θ₁) + (θ₁ - θ)) ≤
          M_Jul * (t₁ * juliaRootScale abv_v n F θ) := by
      refine (hultra_v _ _).trans (max_le ?_ ?_)
      · calc
          abv_v (φ_G β_v - θ₁)
            ≤ M_Jul * t₁ ^ 2 := hβ_v_bd
          _ = M_Jul * (t₁ * t₁) := by rw [sq]
          _ ≤ M_Jul * (t₁ * juliaRootScale abv_v n F θ) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left ht_min ht₁_pos.le)
                hM_Jul_pos.le
      · by_cases hsame : θ = θ₁
        · subst hsame
          rw [sub_self, habv_v.map_zero]
          exact mul_nonneg hM_Jul_pos.le (mul_pos ht₁_pos htk_pos).le
        · have hp := hpair_v hθ₁ hθ (Ne.symm hsame)
          unfold juliaPairwiseDet at hp
          have h1 : abv_v (θ₁ - θ) ≤ Real.exp M_cr * (t₁ * juliaRootScale abv_v n F θ) :=
            (div_le_iff₀ (mul_pos ht₁_pos htk_pos)).mp hp
          calc
            abv_v (θ₁ - θ)
              ≤ Real.exp M_cr * (t₁ * juliaRootScale abv_v n F θ) := h1
            _ ≤ M_Jul * (t₁ * juliaRootScale abv_v n F θ) :=
                mul_le_mul_of_nonneg_right
                  (by dsimp only [M_Jul]; nlinarith [Real.exp_pos M_cr])
                  (mul_pos ht₁_pos htk_pos).le
    rw [div_le_iff₀ htk_pos]
    calc
      v_fin.abv δ_v * abv_v ((φ_G β_v - θ₁) + (θ₁ - θ))
        ≤ t₁⁻¹ * (M_Jul * (t₁ * juliaRootScale abv_v n F θ)) :=
          mul_le_mul hδ_le hmax_bd (habv_v.nonneg _) (inv_pos.mpr ht₁_pos).le
      _ = M_Jul * juliaRootScale abv_v n F θ := by
          field_simp [ht₁_pos.ne']
  have hjul_ultra :
      ∀ j : ℕ,
        v_fin.abv ((binaryFormAct n A_v F).coeff j) ≤
          (v_fin.abv (binaryFormDiscr n F)) ^ ((1 : ℝ) / (2 * (n : ℝ) - 2)) *
            M_Jul ^ n := by
    intro j
    have hj :=
      abv_binaryFormAct_coeff_le_of_julia_ultra habv_v hultra_v (by omega) hF_deg hF_discr hsp
        A_v hM_Jul_pos.le hrow0 hrow1 j
    change abv_v (φ_G ((binaryFormAct n A_v F).coeff j)) ≤
      (abv_v (φ_G (binaryFormDiscr n F))) ^ ((1 : ℝ) / (2 * (n : ℝ) - 2)) * M_Jul ^ n at hj
    rwa [habv_v_K ((binaryFormAct n A_v F).coeff j), habv_v_K (binaryFormDiscr n F)] at hj
  have hΔ_abv_pos : 0 < v_fin.abv (binaryFormDiscr n F) :=
    v_fin.abv.pos hF_discr
  have h4_abv_ge : (4 : ℝ)⁻¹ ≤ v_fin.abv (4 : K) := by
    simpa using inv_natCast_le_finPlace_abv v_fin (m := 4) (by omega)
  have h4_abv_pos : 0 < v_fin.abv (4 : K) := lt_of_lt_of_le (by norm_num) h4_abv_ge
  let T_μ : ℝ :=
    v_fin.abv (4 : K) *
      ((v_fin.abv (binaryFormDiscr n F)) ^ ((1 : ℝ) / (2 * (n : ℝ) - 2)) * M_Jul ^ n)⁻¹
  have hT_μ_pos : 0 < T_μ :=
    mul_pos h4_abv_pos
      (inv_pos.mpr (mul_pos (Real.rpow_pos_of_pos hΔ_abv_pos _) (pow_pos hM_Jul_pos n)))
  obtain ⟨μ_v, hμ_ne, hμ_gt, hμ_le⟩ := exists_finPlace_abv_sq_between_step_sq v_fin hT_μ_pos
  have hv_loc_int :
      ∀ j : ℕ,
        v ((C ((4 : K)⁻¹) * (C (μ_v ^ 2) * binaryFormAct n A_v F)).coeff j) ≤ 1 := by
    intro j
    rw [← hv_pow_deg]
    refine pow_le_one₀ (v_fin.abv.nonneg _) ?_
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, map_mul, map_mul,
      map_inv₀, map_pow]
    calc
      (v_fin.abv (4 : K))⁻¹ * ((v_fin.abv μ_v) ^ 2 * v_fin.abv ((binaryFormAct n A_v F).coeff j))
        ≤ (v_fin.abv (4 : K))⁻¹ *
            (T_μ * ((v_fin.abv (binaryFormDiscr n F)) ^ ((1 : ℝ) / (2 * (n : ℝ) - 2)) *
              M_Jul ^ n)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hμ_le (hjul_ultra j) (v_fin.abv.nonneg _) hT_μ_pos.le)
            (inv_pos.mpr h4_abv_pos).le
      _ = 1 := by
          dsimp only [T_μ]
          have hden_ne :
              ((v_fin.abv (binaryFormDiscr n F)) ^ ((1 : ℝ) / (2 * (n : ℝ) - 2)) *
                M_Jul ^ n) ≠ 0 :=
            (mul_pos (Real.rpow_pos_of_pos hΔ_abv_pos _) (pow_pos hM_Jul_pos n)).ne'
          field_simp [h4_abv_pos.ne', hden_ne]
  let F_v_loc : K[X] := C (μ_v ^ 2) * binaryFormAct n A_v F
  have hA_det : A_v.det = α_v * δ_v := by simp [A_v]
  have hdiscr_loc_eq :
      binaryFormDiscr n F_v_loc =
        (μ_v ^ 2) ^ (2 * n - 2) * (α_v * δ_v) ^ (n * (n - 1)) * binaryFormDiscr n F := by
    dsimp only [F_v_loc]
    rw [binaryFormDiscr_C_mul (by omega), binaryFormDiscr_act (by omega) A_v hF_deg.le,
      hA_det, ← mul_assoc]
  have hdiscr_loc_ne : binaryFormDiscr n F_v_loc ≠ 0 := by
    rw [hdiscr_loc_eq]
    exact mul_ne_zero
      (mul_ne_zero (pow_ne_zero _ (pow_ne_zero 2 hμ_ne))
        (pow_ne_zero _ (mul_ne_zero hα_ne hδ_ne)))
      hF_discr
  have hstep_pos : 0 < v_fin.step := v_fin.step_pos
  have hαδ_gt : (v_fin.step ^ 2)⁻¹ ≤ v_fin.abv (α_v * δ_v) := by
    rw [map_mul]
    have hmul_gt :
        (t₁ / v_fin.step) * (t₁⁻¹ / v_fin.step) ≤ v_fin.abv α_v * v_fin.abv δ_v :=
      mul_le_mul hα_gt.le hδ_gt.le (div_pos (inv_pos.mpr ht₁_pos) hstep_pos).le
        (v_fin.abv.nonneg _)
    refine (le_of_eq ?_).trans hmul_gt
    field_simp [ht₁_pos.ne', hstep_pos.ne']
  have hμ_pow_gt :
      (T_μ / (v_fin.step ^ 2)) ^ (2 * n - 2) ≤ ((v_fin.abv μ_v) ^ 2) ^ (2 * n - 2) :=
    pow_le_pow_left₀ (div_pos hT_μ_pos (pow_pos hstep_pos 2)).le hμ_gt.le (2 * n - 2)
  have hT_pow_eval :
      (T_μ / (v_fin.step ^ 2)) ^ (2 * n - 2) =
        ((v_fin.abv (4 : K)) ^ (2 * n - 2) *
          (v_fin.step ^ (2 * (2 * n - 2)))⁻¹ *
          (M_Jul ^ (n * (2 * n - 2)))⁻¹) *
        (v_fin.abv (binaryFormDiscr n F))⁻¹ := by
    dsimp only [T_μ]
    rw [div_eq_mul_inv]
    simp only [mul_pow, inv_pow, ← pow_mul]
    have hΔ_cancel :
        ((v_fin.abv (binaryFormDiscr n F)) ^ ((1 : ℝ) / (2 * (n : ℝ) - 2))) ^ (2 * n - 2) =
          v_fin.abv (binaryFormDiscr n F) := by
      rw [← Real.rpow_natCast _ (2 * n - 2), ← Real.rpow_mul hΔ_abv_pos.le,
        Nat.cast_sub (by omega : 2 ≤ 2 * n), Nat.cast_mul, Nat.cast_ofNat,
        one_div_mul_cancel h2n2_pos.ne', Real.rpow_one]
    rw [hΔ_cancel, mul_inv]
    ring
  have habv_discr_low :
      (4 : ℝ) ^ (-(2 * (n : ℤ) - 2)) *
          v_fin.step ^ (-(4 * (n : ℤ) ^ 2)) *
          M_Jul ^ (-(2 * (n : ℤ) ^ 2)) ≤
        v_fin.abv (binaryFormDiscr n F_v_loc) := by
    rw [hdiscr_loc_eq, map_mul, map_mul, map_pow, map_pow, map_pow]
    have hαδ_pow :
        ((v_fin.step ^ 2)⁻¹) ^ (n * (n - 1)) ≤
          (v_fin.abv (α_v * δ_v)) ^ (n * (n - 1)) :=
      pow_le_pow_left₀ (by positivity) hαδ_gt _
    have hcomb1 :
        ((T_μ / (v_fin.step ^ 2)) ^ (2 * n - 2)) *
          (((v_fin.step ^ 2)⁻¹) ^ (n * (n - 1))) *
          v_fin.abv (binaryFormDiscr n F) ≤
        ((v_fin.abv μ_v) ^ 2) ^ (2 * n - 2) *
          (v_fin.abv (α_v * δ_v)) ^ (n * (n - 1)) *
          v_fin.abv (binaryFormDiscr n F) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul hμ_pow_gt hαδ_pow (by positivity) (by positivity))
        hΔ_abv_pos.le
    rw [hT_pow_eval] at hcomb1
    have hcancel_Δ :
        ((v_fin.abv (4 : K)) ^ (2 * n - 2) *
            (v_fin.step ^ (2 * (2 * n - 2)))⁻¹ *
            (M_Jul ^ (n * (2 * n - 2)))⁻¹) *
          (v_fin.abv (binaryFormDiscr n F))⁻¹ *
          (((v_fin.step ^ 2)⁻¹) ^ (n * (n - 1))) *
          v_fin.abv (binaryFormDiscr n F) =
        (v_fin.abv (4 : K)) ^ (2 * n - 2) *
          (v_fin.step ^ (2 * (2 * n - 2) + 2 * (n * (n - 1))))⁻¹ *
          (M_Jul ^ (n * (2 * n - 2)))⁻¹ := by
      rw [inv_pow, ← pow_mul, pow_add, mul_inv]
      have hne := hΔ_abv_pos.ne'
      field_simp [hne]
    rw [hcancel_Δ] at hcomb1
    have h4_pow :
        (4 : ℝ) ^ (-(2 * (n : ℤ) - 2)) ≤ (v_fin.abv (4 : K)) ^ (2 * n - 2) := by
      have hz : (2 * (n : ℤ) - 2) = ((2 * n - 2 : ℕ) : ℤ) := by omega
      rw [hz, zpow_neg, zpow_natCast, ← inv_pow]
      exact pow_le_pow_left₀ (by norm_num) h4_abv_ge _
    have hstep_pow :
        v_fin.step ^ (-(4 * (n : ℤ) ^ 2)) ≤
          (v_fin.step ^ (2 * (2 * n - 2) + 2 * (n * (n - 1))))⁻¹ := by
      have hz : (4 * (n : ℤ) ^ 2) = ((4 * n ^ 2 : ℕ) : ℤ) := by push_cast; rfl
      rw [hz, zpow_neg, zpow_natCast, inv_le_inv₀ (by positivity) (by positivity)]
      refine pow_le_pow_right₀ v_fin.one_lt_step.le ?_
      let k1 : ℕ := n - 1
      have hsub : n - 1 = k1 := rfl
      have h2 : 2 * n - 2 = 2 * k1 := by omega
      have h1 : n = k1 + 1 := by omega
      rw [h2, hsub, h1]; nlinarith
    have hM_pow :
        M_Jul ^ (-(2 * (n : ℤ) ^ 2)) ≤ (M_Jul ^ (n * (2 * n - 2)))⁻¹ := by
      have hz : (2 * (n : ℤ) ^ 2) = ((2 * n ^ 2 : ℕ) : ℤ) := by push_cast; rfl
      rw [hz, zpow_neg, zpow_natCast, inv_le_inv₀ (by positivity) (by positivity)]
      refine pow_le_pow_right₀ hM_Jul_ge1 ?_
      have h2 : 2 * n - 2 ≤ 2 * n := by omega
      calc
        n * (2 * n - 2) ≤ n * (2 * n) := Nat.mul_le_mul_left n h2
        _ = 2 * n ^ 2 := by ring
    exact (mul_le_mul
      (mul_le_mul h4_pow hstep_pow (by positivity) (by positivity))
      hM_pow (by positivity) (by positivity)).trans hcomb1
  have hNv_gt1 : 1 < N_v := by
    dsimp only [N_v]
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
  have hNv_pos : 0 < N_v := zero_lt_one.trans hNv_gt1
  have hv_discr_low :=
    pow_le_pow_left₀ (by positivity) habv_discr_low v_fin.deg
  rw [hv_pow_deg (binaryFormDiscr n F_v_loc),
    finitePlace_eq_absNorm_zpow_neg_ordPlace v hdiscr_loc_ne] at hv_discr_low
  have hlog_low := Real.log_le_log (by positivity) hv_discr_low
  rw [Real.log_zpow, Real.log_pow,
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_zpow, Real.log_zpow, Real.log_zpow] at hlog_low
  have hstep_deg_log : (v_fin.deg : ℝ) * Real.log v_fin.step = Real.log N_v := by
    rw [← Real.log_pow, v_fin.step_pow_deg]
  have hlog_M_Jul : Real.log M_Jul = Real.log (n : ℝ) + M_cr := by
    dsimp only [M_Jul]
    rw [Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp]
  have hdeg_cast_le : (v_fin.deg : ℝ) ≤ (Module.finrank ℚ K : ℝ) := by
    exact_mod_cast hdeg_le_K
  have h2n2_le_4n2 : ((2 * n - 2 : ℕ) : ℝ) ≤ 4 * (n : ℝ) ^ 2 := by
    have h1 : 2 * n - 2 ≤ 4 * n ^ 2 :=
      (Nat.sub_le (2 * n) 2).trans (by nlinarith)
    exact_mod_cast h1
  refine ⟨α_v, δ_v, μ_v, β_v, hα_ne, hδ_ne, hμ_ne, hv_loc_int, ?_⟩
  have hlhs_neg :
      (ordPlace v (binaryFormDiscr n F_v_loc) : ℝ) * Real.log N_v ≤
        (v_fin.deg : ℝ) *
          (((2 * n - 2 : ℕ) : ℝ) * Real.log 4 +
            (2 * (n : ℝ) ^ 2) * (Real.log (n : ℝ) + M_cr)) +
        (4 * (n : ℝ) ^ 2) * ((v_fin.deg : ℝ) * Real.log v_fin.step) := by
    have hcast1 : ((-(2 * (n : ℤ) - 2) : ℤ) : ℝ) = -((2 * n - 2 : ℕ) : ℝ) := by
      have hz : (2 * (n : ℤ) - 2) = ((2 * n - 2 : ℕ) : ℤ) := by omega
      rw [hz]; push_cast; ring
    have hcast2 : ((-(4 * (n : ℤ) ^ 2) : ℤ) : ℝ) = -(4 * (n : ℝ) ^ 2) := by push_cast; ring
    have hcast3 : ((-(2 * (n : ℤ) ^ 2) : ℤ) : ℝ) = -(2 * (n : ℝ) ^ 2) := by push_cast; ring
    rw [hcast1, hcast2, hcast3, hlog_M_Jul] at hlog_low
    push_cast at hlog_low
    linarith
  rw [hstep_deg_log] at hlhs_neg
  have hinner_le :
      ((2 * n - 2 : ℕ) : ℝ) * Real.log 4 +
          (2 * (n : ℝ) ^ 2) * (Real.log (n : ℝ) + M_cr) ≤
        4 * (n : ℝ) ^ 2 * (M_cr + Real.log (n : ℝ) + Real.log 4) := by
    have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have hln : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
    nlinarith [h2n2_le_4n2]
  have hinner_nn :
      0 ≤ 4 * (n : ℝ) ^ 2 * (M_cr + Real.log (n : ℝ) + Real.log 4) := by
    have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have hln : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
    exact mul_nonneg (by positivity) (by linarith)
  have hstep1 := mul_le_mul_of_nonneg_left hinner_le (Nat.cast_nonneg v_fin.deg)
  have hstep2 := mul_le_mul_of_nonneg_right hdeg_cast_le hinner_nn
  have hcomb2 :
      (ordPlace v (binaryFormDiscr n F_v_loc) : ℝ) * Real.log N_v ≤
        (Module.finrank ℚ K : ℝ) *
          (4 * (n : ℝ) ^ 2 * (M_cr + Real.log (n : ℝ) + Real.log 4)) +
        4 * (n : ℝ) ^ 2 * Real.log N_v := by
    linarith [hlhs_neg, hstep1, hstep2]
  refine hcomb2.trans_eq ?_
  dsimp only [M_cr]; ring

/-! ## Section 3: Local-to-Global Triangular Gluing & Exact Archimedean Discriminant Cancellation -/

/-- Left-factorization of a global lower-triangular matrix `!![α, 0; δ * β, δ]` through a local
lower-triangular matrix `!![α_v, 0; δ_v * β_v, δ_v]`. -/
private lemma triangular_left_factorization
    {K : Type*} [Field K] {α δ β α_v δ_v β_v : K}
    (hα : α ≠ 0) (hα_v : α_v ≠ 0) (hδ_v : δ_v ≠ 0) :
    (!![α, 0; δ * β, δ] : Matrix (Fin 2) (Fin 2) K) =
      !![1, 0; δ * α⁻¹ * (β - β_v), 1] *
        (!![α * α_v⁻¹, 0; 0, δ * δ_v⁻¹] * !![α_v, 0; δ_v * β_v, δ_v]) := by
  have hDA :
      (!![α * α_v⁻¹, 0; 0, δ * δ_v⁻¹] : Matrix (Fin 2) (Fin 2) K) *
          !![α_v, 0; δ_v * β_v, δ_v] =
        !![α, 0; δ * β_v, δ] := by
    ext r s
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases r <;> fin_cases s <;> dsimp
    · field_simp [hα_v]; ring
    · ring
    · field_simp [hδ_v]; ring
    · field_simp [hδ_v]; ring
  rw [hDA]
  ext r s
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases r <;> fin_cases s <;> dsimp
  · ring
  · ring
  · field_simp [hα]; ring
  · ring

/-- Transfer of local `v`-integrality from `C (4⁻¹) * (C (μ_v ^ 2) * binaryFormAct n A_v F)` to
`C (4⁻¹) * (C (μ_glob ^ 2) * binaryFormAct n A_glob F)` whenever `ordPlace v` dominates `(α_v, δ_v, μ_v)`
and `v (δ * α⁻¹ * (β - β_v)) ≤ 1`. -/
private lemma finitePlace_global_triangular_coeff_le_one
    {K : Type*} [Field K] [NumberField K]
    {n : ℕ} {F : K[X]} (hF_deg : F.natDegree ≤ n)
    (v : FinitePlace K)
    {α δ μ_glob β α_v δ_v μ_v β_v : K}
    (hα : α ≠ 0) (hδ : δ ≠ 0) (hμ_glob : μ_glob ≠ 0)
    (hα_v : α_v ≠ 0) (hδ_v : δ_v ≠ 0) (hμ_v : μ_v ≠ 0)
    (hord_α : ordPlace v α_v ≤ ordPlace v α)
    (hord_δ : ordPlace v δ_v ≤ ordPlace v δ)
    (hord_μ : ordPlace v μ_v ≤ ordPlace v μ_glob)
    (hshift : v (δ * α⁻¹ * (β - β_v)) ≤ 1)
    (hloc_int :
      ∀ j : ℕ,
        v ((C ((4 : K)⁻¹) *
          (C (μ_v ^ 2) * binaryFormAct n !![α_v, 0; δ_v * β_v, δ_v] F)).coeff j) ≤ 1) :
    ∀ j : ℕ,
      v ((C ((4 : K)⁻¹) *
        (C (μ_glob ^ 2) * binaryFormAct n !![α, 0; δ * β, δ] F)).coeff j) ≤ 1 := by
  have hv_ratio : ∀ {x y : K}, x ≠ 0 → y ≠ 0 → ordPlace v y ≤ ordPlace v x → v (x * y⁻¹) ≤ 1 := by
    intro x y hx hy hord
    rw [← div_eq_mul_inv, finitePlace_le_one_iff_ordPlace_nonneg v (div_ne_zero hx hy),
      ordPlace_div v hx hy]
    omega
  have hv_α : v (α * α_v⁻¹) ≤ 1 := hv_ratio hα hα_v hord_α
  have hv_δ : v (δ * δ_v⁻¹) ≤ 1 := hv_ratio hδ hδ_v hord_δ
  have hv_μ : v (μ_glob * μ_v⁻¹) ≤ 1 := hv_ratio hμ_glob hμ_v hord_μ
  let A_v : Matrix (Fin 2) (Fin 2) K := !![α_v, 0; δ_v * β_v, δ_v]
  let D_v : Matrix (Fin 2) (Fin 2) K := !![α * α_v⁻¹, 0; 0, δ * δ_v⁻¹]
  let U_v : Matrix (Fin 2) (Fin 2) K := !![1, 0; δ * α⁻¹ * (β - β_v), 1]
  let P_loc : K[X] := C ((4 : K)⁻¹) * (C (μ_v ^ 2) * binaryFormAct n A_v F)
  have hD_int : ∀ r s : Fin 2, v (D_v r s) ≤ 1 := by
    intro r s
    fin_cases r <;> fin_cases s <;> dsimp [D_v]
    · exact hv_α
    · rw [map_zero]; exact zero_le_one
    · rw [map_zero]; exact zero_le_one
    · exact hv_δ
  have hU_int : ∀ r s : Fin 2, v (U_v r s) ≤ 1 := by
    intro r s
    fin_cases r <;> fin_cases s <;> dsimp [U_v]
    · rw [map_one]
    · rw [map_zero]; exact zero_le_one
    · exact hshift
    · rw [map_one]
  have hP1_int : ∀ j : ℕ, v ((binaryFormAct n D_v P_loc).coeff j) ≤ 1 :=
    GeneralHyperellipticCurve.finitePlace_binaryFormAct_coeff_le_one hD_int hloc_int
  have hP2_int : ∀ j : ℕ, v ((binaryFormAct n U_v (binaryFormAct n D_v P_loc)).coeff j) ≤ 1 :=
    GeneralHyperellipticCurve.finitePlace_binaryFormAct_coeff_le_one hU_int hP1_int
  have hpoly_eq :
      C ((4 : K)⁻¹) * (C (μ_glob ^ 2) * binaryFormAct n !![α, 0; δ * β, δ] F) =
        C ((μ_glob * μ_v⁻¹) ^ 2) * binaryFormAct n U_v (binaryFormAct n D_v P_loc) := by
    dsimp only [P_loc]
    rw [binaryFormAct_C_mul, binaryFormAct_C_mul,
      binaryFormAct_C_mul, binaryFormAct_C_mul,
      ← binaryFormAct_mul D_v A_v hF_deg,
      ← binaryFormAct_mul U_v (D_v * A_v) hF_deg,
      ← triangular_left_factorization hα hα_v hδ_v]
    have hμ_id : (μ_glob * μ_v⁻¹) ^ 2 * μ_v ^ 2 = μ_glob ^ 2 := by
      field_simp [hμ_v]
    calc
      C ((4 : K)⁻¹) * (C (μ_glob ^ 2) * binaryFormAct n !![α, 0; δ * β, δ] F)
        = C ((4 : K)⁻¹) *
            (C ((μ_glob * μ_v⁻¹) ^ 2 * μ_v ^ 2) * binaryFormAct n !![α, 0; δ * β, δ] F) := by
            rw [hμ_id]
      _ = C ((μ_glob * μ_v⁻¹) ^ 2) *
            (C ((4 : K)⁻¹) * (C (μ_v ^ 2) * binaryFormAct n !![α, 0; δ * β, δ] F)) := by
            rw [Polynomial.C_mul]; ring
  intro j
  rw [hpoly_eq, Polynomial.coeff_C_mul, map_mul, map_pow]
  calc
    (v (μ_glob * μ_v⁻¹)) ^ 2 * v ((binaryFormAct n U_v (binaryFormAct n D_v P_loc)).coeff j)
      ≤ 1 * 1 :=
        mul_le_mul (pow_le_one₀ (apply_nonneg v _) hv_μ) (hP2_int j)
          (apply_nonneg v _) zero_le_one
    _ = 1 := mul_one 1

private lemma exists_add_eq_one_of_disjoint_maximalIdeal_pow {K : Type*} [Field K] [NumberField K]
    (A B : Finset (FinitePlace K)) (hdisj : ∀ v, v ∈ A → v ∈ B → False)
    (eA eB : FinitePlace K → ℕ) :
    ∃ d₁ m₁ : 𝓞 K,
      d₁ + m₁ = 1 ∧
      (∀ v ∈ A, d₁ ∈ v.maximalIdeal.asIdeal ^ eA v) ∧
      (∀ v ∈ B, m₁ ∈ v.maximalIdeal.asIdeal ^ eB v) := by
  have hcop :
      IsCoprime
        (∏ v ∈ A, v.maximalIdeal.asIdeal ^ eA v)
        (∏ v ∈ B, v.maximalIdeal.asIdeal ^ eB v) := by
    refine IsCoprime.prod_left fun v₁ hv₁ => IsCoprime.prod_right fun v₂ hv₂ => ?_
    have hne : v₁ ≠ v₂ := fun heq => hdisj v₁ hv₁ (heq ▸ hv₂)
    have hcop_max : IsCoprime v₁.maximalIdeal.asIdeal v₂.maximalIdeal.asIdeal := by
      rw [Ideal.isCoprime_iff_sup_eq]
      refine Ideal.IsMaximal.coprime_of_ne v₁.maximalIdeal.isMaximal v₂.maximalIdeal.isMaximal ?_
      intro heq
      exact hne (NumberField.FinitePlace.maximalIdeal_injective
        (IsDedekindDomain.HeightOneSpectrum.ext_iff.mpr heq))
    exact hcop_max.pow
  obtain ⟨d₁, hd₁_mem, m₁, hm₁_mem, hdm_eq⟩ := Ideal.isCoprime_iff_exists.mp hcop
  refine ⟨d₁, m₁, hdm_eq, fun v hv => ?_, fun v hv => ?_⟩
  · exact (Ideal.prod_le_inf.trans (Finset.inf_le hv)) hd₁_mem
  · exact (Ideal.prod_le_inf.trans (Finset.inf_le hv)) hm₁_mem

/-- **Coprime Dedekind CRT Shift Gluing**:
Given a finite set of places `S_β : Finset (FinitePlace K)`, a nonzero multiplier `κ : K` which is
a `v`-adic unit outside `S_β`, and local shift targets `β_loc : FinitePlace K → K` vanishing
outside `S_β`, constructs a single global shift `β : K` satisfying
`∀ v : FinitePlace K, v (κ * (β - β_loc v)) ≤ 1`. -/
private lemma exists_global_shift_approx
    {K : Type*} [Field K] [NumberField K]
    (S_β : Finset (FinitePlace K)) {κ : K} (hκ : κ ≠ 0)
    (hκ_unit : ∀ v : FinitePlace K, v ∉ S_β → v κ = 1)
    (β_loc : FinitePlace K → K)
    (hβ_out : ∀ v : FinitePlace K, v ∉ S_β → β_loc v = 0) :
    ∃ β : K, ∀ v : FinitePlace K, v (κ * (β - β_loc v)) ≤ 1 := by
  have hterm_exists :
      ∀ u ∈ S_β,
        ∃ γ_u : K,
          u (κ * (γ_u - β_loc u)) ≤ 1 ∧
          (∀ v ∈ S_β.erase u, v (κ * γ_u) ≤ 1) ∧
          (∀ v : FinitePlace K, v ∉ S_β → v (κ * γ_u) ≤ 1) := by
    intro u hu_S
    by_cases hβ0 : β_loc u = 0
    · refine ⟨0, ?_, fun v _ => ?_, fun v _ => ?_⟩
      · rw [hβ0, sub_zero, mul_zero, map_zero]; exact zero_le_one
      · rw [mul_zero, map_zero]; exact zero_le_one
      · rw [mul_zero, map_zero]; exact zero_le_one
    · let A_u : Finset (FinitePlace K) := {u}
      let B_u : Finset (FinitePlace K) :=
        (S_β.erase u) ∪ ((sUnitSupport (β_loc u) hβ0).erase u)
      have hdisj : ∀ v, v ∈ A_u → v ∈ B_u → False := by
        intro v hvA hvB
        rw [Finset.mem_singleton] at hvA
        subst hvA
        rcases Finset.mem_union.mp hvB with h1 | h2
        · exact (Finset.mem_erase.mp h1).1 rfl
        · exact (Finset.mem_erase.mp h2).1 rfl
      let eA : FinitePlace K → ℕ :=
        fun v => (max (0 : ℤ) (-ordPlace v κ - ordPlace v (β_loc u))).toNat
      let eB : FinitePlace K → ℕ :=
        fun v => (max (0 : ℤ) (-ordPlace v κ) + max (0 : ℤ) (-ordPlace v (β_loc u))).toNat
      obtain ⟨d_u, m_u, hdm_eq, hd_pow, hm_pow⟩ :=
        exists_add_eq_one_of_disjoint_maximalIdeal_pow A_u B_u hdisj eA eB
      have hdm_K : (d_u : K) + (m_u : K) = 1 := by
        have h := congrArg (algebraMap (𝓞 K) K) hdm_eq
        simpa [RingOfIntegers.coe_eq_algebraMap] using h
      let γ_u : K := (m_u : K) * β_loc u
      refine ⟨γ_u, ?_, ?_, ?_⟩
      · have hdiff : κ * (γ_u - β_loc u) = -(κ * (d_u : K) * β_loc u) := by
          dsimp only [γ_u]
          have hm_sub : (m_u : K) - 1 = -(d_u : K) := by linear_combination hdm_K
          calc
            κ * ((m_u : K) * β_loc u - β_loc u)
              = κ * (((m_u : K) - 1) * β_loc u) := by ring
            _ = κ * (-(d_u : K) * β_loc u) := by rw [hm_sub]
            _ = -(κ * (d_u : K) * β_loc u) := by ring
        rw [hdiff, map_neg_eq_map]
        by_cases hd0 : d_u = 0
        · rw [hd0, RingOfIntegers.coe_eq_algebraMap, map_zero, mul_zero, zero_mul, map_zero]
          exact zero_le_one
        have hd_coe : (d_u : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hd0
        have hprod_ne : κ * (d_u : K) * β_loc u ≠ 0 :=
          mul_ne_zero (mul_ne_zero hκ hd_coe) hβ0
        have hd_ord : (eA u : ℤ) ≤ ordPlace u (d_u : K) :=
          natCast_le_ordPlace_of_mem_pow_maximalIdeal u hd0
            (hd_pow u (Finset.mem_singleton_self u))
        have heA_eq : (eA u : ℤ) = max (0 : ℤ) (-ordPlace u κ - ordPlace u (β_loc u)) :=
          Int.toNat_of_nonneg (le_max_left 0 _)
        rw [heA_eq] at hd_ord
        have hge : -ordPlace u κ - ordPlace u (β_loc u) ≤ ordPlace u (d_u : K) :=
          (le_max_right 0 _).trans hd_ord
        rw [finitePlace_le_one_iff_ordPlace_nonneg u hprod_ne,
          ordPlace_mul u (mul_ne_zero hκ hd_coe) hβ0, ordPlace_mul u hκ hd_coe]
        omega
      · intro v hv_er
        dsimp only [γ_u]
        by_cases hm0 : m_u = 0
        · rw [hm0, RingOfIntegers.coe_eq_algebraMap, map_zero, zero_mul, mul_zero, map_zero]
          exact zero_le_one
        have hm_coe : (m_u : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hm0
        have hprod_ne : κ * ((m_u : K) * β_loc u) ≠ 0 :=
          mul_ne_zero hκ (mul_ne_zero hm_coe hβ0)
        have hv_B : v ∈ B_u := Finset.mem_union_left _ hv_er
        have hm_ord : (eB v : ℤ) ≤ ordPlace v (m_u : K) :=
          natCast_le_ordPlace_of_mem_pow_maximalIdeal v hm0 (hm_pow v hv_B)
        have heB_eq :
            (eB v : ℤ) =
              max (0 : ℤ) (-ordPlace v κ) + max (0 : ℤ) (-ordPlace v (β_loc u)) :=
          Int.toNat_of_nonneg (add_nonneg (le_max_left 0 _) (le_max_left 0 _))
        rw [heB_eq] at hm_ord
        have h1 : -ordPlace v κ ≤ max (0 : ℤ) (-ordPlace v κ) := le_max_right 0 _
        have h2 : -ordPlace v (β_loc u) ≤ max (0 : ℤ) (-ordPlace v (β_loc u)) := le_max_right 0 _
        rw [finitePlace_le_one_iff_ordPlace_nonneg v hprod_ne,
          ordPlace_mul v hκ (mul_ne_zero hm_coe hβ0), ordPlace_mul v hm_coe hβ0]
        omega
      · intro v hv_notS
        rw [map_mul, hκ_unit v hv_notS, one_mul]
        dsimp only [γ_u]
        by_cases hm0 : m_u = 0
        · rw [hm0, RingOfIntegers.coe_eq_algebraMap, map_zero, zero_mul, map_zero]
          exact zero_le_one
        have hm_coe : (m_u : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hm0
        by_cases hv_β_le1 : v (β_loc u) ≤ 1
        · rw [map_mul]
          have hvm : v (m_u : K) ≤ 1 :=
            IsSIntegral.ringOfIntegers_coe ∅ m_u v (Finset.notMem_empty v)
          exact (mul_le_mul hvm hv_β_le1 (apply_nonneg v _) zero_le_one).trans_eq (one_mul 1)
        · push Not at hv_β_le1
          have hv_ne_u : v ≠ u := fun h => hv_notS (h ▸ hu_S)
          have hv_supp : v ∈ sUnitSupport (β_loc u) hβ0 :=
            (mem_sUnitSupport_iff hβ0 v).mpr (ne_of_gt hv_β_le1)
          have hv_B : v ∈ B_u :=
            Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hv_ne_u, hv_supp⟩)
          have hm_ord : (eB v : ℤ) ≤ ordPlace v (m_u : K) :=
            natCast_le_ordPlace_of_mem_pow_maximalIdeal v hm0 (hm_pow v hv_B)
          have heB_eq :
              (eB v : ℤ) =
                max (0 : ℤ) (-ordPlace v κ) + max (0 : ℤ) (-ordPlace v (β_loc u)) :=
            Int.toNat_of_nonneg (add_nonneg (le_max_left 0 _) (le_max_left 0 _))
          rw [heB_eq] at hm_ord
          have h0 : (0 : ℤ) ≤ max (0 : ℤ) (-ordPlace v κ) := le_max_left 0 _
          have h2 : -ordPlace v (β_loc u) ≤ max (0 : ℤ) (-ordPlace v (β_loc u)) :=
            le_max_right 0 _
          rw [finitePlace_le_one_iff_ordPlace_nonneg v (mul_ne_zero hm_coe hβ0),
            ordPlace_mul v hm_coe hβ0]
          omega
  let γ_fun : FinitePlace K → K :=
    fun u => if hu : u ∈ S_β then (hterm_exists u hu).choose else 0
  have hγ_spec :
      ∀ u (hu : u ∈ S_β),
        u (κ * (γ_fun u - β_loc u)) ≤ 1 ∧
        (∀ v ∈ S_β.erase u, v (κ * γ_fun u) ≤ 1) ∧
        (∀ v : FinitePlace K, v ∉ S_β → v (κ * γ_fun u) ≤ 1) := by
    intro u hu
    have hEq : γ_fun u = (hterm_exists u hu).choose := by simp [γ_fun, hu]
    rw [hEq]
    exact (hterm_exists u hu).choose_spec
  let β : K := ∑ u ∈ S_β, γ_fun u
  have hsum_ultra :
      ∀ (v : FinitePlace K) (T : Finset (FinitePlace K)) (f : FinitePlace K → K),
        (∀ u ∈ T, v (f u) ≤ 1) → v (∑ u ∈ T, f u) ≤ 1 := by
    intro v T f hf
    induction T using Finset.cons_induction with
    | empty => rw [Finset.sum_empty, map_zero]; exact zero_le_one
    | cons a U _ ih =>
      rw [Finset.sum_cons]
      exact (FinitePlace.add_le v _ _).trans
        (max_le (hf a (Finset.mem_cons_self a U))
          (ih fun b hb => hf b (Finset.mem_cons_of_mem hb)))
  refine ⟨β, fun v => ?_⟩
  by_cases hv_S : v ∈ S_β
  · have hsplit : β = γ_fun v + ∑ u ∈ S_β.erase v, γ_fun u :=
      (Finset.add_sum_erase S_β γ_fun hv_S).symm
    have hexp :
        κ * (β - β_loc v) =
          κ * (γ_fun v - β_loc v) + ∑ u ∈ S_β.erase v, κ * γ_fun u := by
      rw [hsplit, ← Finset.mul_sum]; ring
    rw [hexp]
    refine (FinitePlace.add_le v _ _).trans (max_le (hγ_spec v hv_S).1 ?_)
    refine hsum_ultra v (S_β.erase v) (fun u => κ * γ_fun u) fun u hu => ?_
    have hu_S : u ∈ S_β := Finset.mem_of_mem_erase hu
    have hv_ne_u : v ≠ u := (Finset.mem_erase.mp hu).1.symm
    exact (hγ_spec u hu_S).2.1 v (Finset.mem_erase.mpr ⟨hv_ne_u, hv_S⟩)
  · rw [hβ_out v hv_S, sub_zero]
    dsimp only [β]
    rw [Finset.mul_sum]
    refine hsum_ultra v S_β (fun u => κ * γ_fun u) fun u hu => ?_
    exact (hγ_spec u hu).2.2 v hv_S

private lemma smul_Q_eq_zero_of_Q_eq_zero_of_H_eq_zero
    {K : Type*} [Field K] [CharZero K] {g : ℕ}
    (chg : GeneralHyperellipticChange K g) (W : GeneralHyperellipticCurve K g)
    (hQ : W.Q = 0) (hH : chg.H = 0) :
    (chg • W).Q = 0 := by
  rw [GeneralHyperellipticChange.smul_Q]
  unfold GeneralHyperellipticChange.smulQ
  rw [hQ, hH, mul_zero, add_zero]
  have hact0 : binaryFormAct (g + 1) chg.A.1 (0 : K[X]) = 0 := by
    simp [binaryFormAct]
  rw [hact0, mul_zero]

set_option linter.style.haveILetI false in
set_option maxHeartbeats 800000 in
/-- **Class-Number-Free Global Fractional-Ideal Gluing & Exact Archimedean Discriminant
Cancellation**:
Given `W₁ : GeneralHyperellipticCurve K g` (`W₁.Q = 0`, `F = W₁.completedBinaryForm`,
`F.natDegree = n = 2 * g + 2`, `W₁.HasGoodReductionOutside S`) with `F` splitting over `G`
(`[K : ℚ] ≤ d_max`, `[G : ℚ] ≤ n! * d_max`) and all 4-root cross-ratio heights bounded by
`H_cr ≥ 0`, constructs an explicit global lower-triangular Weierstrass change
`chg_glob : GeneralHyperellipticChange K g` such that `W_glob = chg_glob • W₁` satisfies:
1. `W_glob.Q = 0` and `W_glob.IsGlobalIntegral`,
2. `W_glob.P.natDegree = n` and `(W_glob.P.map (algebraMap K G)).Splits` with all 4-root
   cross-ratio heights bounded by `H_cr`, and
3. Both `absoluteLogHeight W_glob.Δ` and `absoluteLogHeight (binaryFormDiscr n W_glob.P)` are
   bounded by `C_glob * (Real.log |discr K| + (Real.log N_S + 1) * (H_cr + 1) + 1)`, with zero
   dependence on the initial height or discriminant of `W₁`. -/
private lemma exists_global_integral_completed_model
    (g : ℕ) (hg : 1 ≤ g) (d_max : ℕ) :
    let n : ℕ := 2 * g + 2
    ∃ C_glob : ℝ, 0 < C_glob ∧
      ∀ {K G : Type u} [Field K] [NumberField K] [Field G] [NumberField G] [Algebra K G],
        Module.finrank ℚ K ≤ d_max →
        Module.finrank ℚ G ≤ n.factorial * d_max →
        ∀ (S : Finset (FinitePlace K)) (W₁ : GeneralHyperellipticCurve K g),
          W₁.Q = 0 →
          W₁.completedBinaryForm.natDegree = n →
          W₁.HasGoodReductionOutside S →
          (W₁.completedBinaryForm.map (algebraMap K G)).Splits →
          ∀ {H_cr : ℝ}, 0 ≤ H_cr →
            (∀ {θ₁ θ₂ θ₃ θ₄ : G},
              θ₁ ∈ (W₁.completedBinaryForm.map (algebraMap K G)).roots.toFinset →
              θ₂ ∈ (W₁.completedBinaryForm.map (algebraMap K G)).roots.toFinset →
              θ₃ ∈ (W₁.completedBinaryForm.map (algebraMap K G)).roots.toFinset →
              θ₄ ∈ (W₁.completedBinaryForm.map (algebraMap K G)).roots.toFinset →
              θ₁ ≠ θ₂ → θ₁ ≠ θ₃ → θ₁ ≠ θ₄ → θ₂ ≠ θ₃ → θ₂ ≠ θ₄ → θ₃ ≠ θ₄ →
              absoluteLogHeight (fourRootCrossRatio θ₁ θ₂ θ₃ θ₄) ≤ H_cr) →
            ∃ chg_glob : GeneralHyperellipticChange K g,
              let W_glob := chg_glob • W₁
              let D_K : ℝ := |(NumberField.discr K : ℝ)|
              let N_S : ℝ := ∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
              W_glob.Q = 0 ∧
              W_glob.IsGlobalIntegral ∧
              W_glob.P.natDegree = n ∧
              (W_glob.P.map (algebraMap K G)).Splits ∧
              (∀ {ξ₁ ξ₂ ξ₃ ξ₄ : G},
                ξ₁ ∈ (W_glob.P.map (algebraMap K G)).roots.toFinset →
                ξ₂ ∈ (W_glob.P.map (algebraMap K G)).roots.toFinset →
                ξ₃ ∈ (W_glob.P.map (algebraMap K G)).roots.toFinset →
                ξ₄ ∈ (W_glob.P.map (algebraMap K G)).roots.toFinset →
                ξ₁ ≠ ξ₂ → ξ₁ ≠ ξ₃ → ξ₁ ≠ ξ₄ → ξ₂ ≠ ξ₃ → ξ₂ ≠ ξ₄ → ξ₃ ≠ ξ₄ →
                absoluteLogHeight (fourRootCrossRatio ξ₁ ξ₂ ξ₃ ξ₄) ≤ H_cr) ∧
              absoluteLogHeight W_glob.Δ ≤
                C_glob * (Real.log D_K + (Real.log N_S + 1) * (H_cr + 1) + 1) ∧
              absoluteLogHeight (binaryFormDiscr n W_glob.P) ≤
                C_glob * (Real.log D_K + (Real.log N_S + 1) * (H_cr + 1) + 1) := by
  intro n
  have hn4 : 4 ≤ n := by omega
  have hn_r4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
  have h4n4_pos : (0 : ℝ) < 4 * (n : ℝ) - 4 := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let L_fact : ℝ := (d_max : ℝ) * Real.log (n.factorial : ℝ) + 1
  let K_coeff : ℝ :=
    4 * (n : ℝ) ^ 2 *
      ((1 / Real.log 2) * ((n.factorial * d_max : ℕ) : ℝ) +
        (1 / Real.log 2) * (Real.log (n : ℝ) + Real.log 4) + 1)
  let C_glob : ℝ :=
    2 * (n : ℝ) ^ 2 +
      4 * (n : ℝ) ^ 2 * Real.log 3 +
      K_coeff * L_fact +
      ((2 * n - 4 : ℕ) : ℝ) * Real.log 2 + 1
  have hL_fact_ge1 : 1 ≤ L_fact := by
    dsimp only [L_fact]
    have h1 : (1 : ℝ) ≤ (n.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_pos n
    have hl : 0 ≤ Real.log (n.factorial : ℝ) := Real.log_nonneg h1
    nlinarith [Nat.cast_nonneg (α := ℝ) d_max]
  have hK_coeff_pos : 0 < K_coeff := by
    dsimp only [K_coeff]
    have hln : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
    have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    positivity
  have hC_glob_pos : 0 < C_glob := by
    dsimp only [C_glob]
    have hl3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    positivity
  refine ⟨C_glob, hC_glob_pos, ?_⟩
  intro K G _ _ _ _ _ hK_deg hG_deg S W₁ hW₁_Q hF_deg hW₁_good hsp H_cr hH_cr_nn hcr_le
  let F : K[X] := W₁.completedBinaryForm
  have hΔF_ne : binaryFormDiscr n F ≠ 0 := W₁.discr_completed_ne_zero
  have hF0 : F ≠ 0 := W₁.completedBinaryForm_ne_zero
  have hbn_ne : F.coeff n ≠ 0 := by
    rw [← hF_deg]; exact Polynomial.leadingCoeff_ne_zero.mpr hF0
  have hn_fact_ne : ((n.factorial : ℕ) : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  let S_fact : Finset (FinitePlace K) := sUnitSupport ((n.factorial : ℕ) : K) hn_fact_ne
  let S' : Finset (FinitePlace K) := S ∪ S_fact
  let S_coeff : Finset (FinitePlace K) :=
    (Finset.range (n + 1)).biUnion fun j =>
      if hj : F.coeff j ≠ 0 then sUnitSupport (F.coeff j) hj else ∅
  let S_F : Finset (FinitePlace K) := S' ∪ sUnitSupport (binaryFormDiscr n F) hΔF_ne ∪ S_coeff
  have hS'_sub_SF : S' ⊆ S_F :=
    Finset.subset_union_left.trans Finset.subset_union_left
  -- Package local triangular data `(α_v, δ_v, μ_v, β_v)` at every `v : FinitePlace K`
  have hloc_all :
      ∀ v : FinitePlace K,
        ∃ (α_v δ_v μ_v β_v : K),
          α_v ≠ 0 ∧ δ_v ≠ 0 ∧ μ_v ≠ 0 ∧
          (v ∉ S_F → α_v = 1 ∧ δ_v = 1 ∧ μ_v = 1 ∧ β_v = 0) ∧
          (∀ j : ℕ,
            v ((C ((4 : K)⁻¹) *
              (C (μ_v ^ 2) * binaryFormAct n !![α_v, 0; δ_v * β_v, δ_v] F)).coeff j) ≤ 1) ∧
          (v ∉ S' →
            ordPlace v
              (binaryFormDiscr n
                (C (μ_v ^ 2) * binaryFormAct n !![α_v, 0; δ_v * β_v, δ_v] F)) = 0) ∧
          (v ∈ S' →
            (ordPlace v
                (binaryFormDiscr n
                  (C (μ_v ^ 2) * binaryFormAct n !![α_v, 0; δ_v * β_v, δ_v] F)) : ℝ) *
              Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ≤
            4 * (n : ℝ) ^ 2 *
              ((Module.finrank ℚ K : ℝ) *
                ((Module.finrank ℚ G : ℝ) * H_cr + Real.log (n : ℝ) + Real.log 4) +
                Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ))) := by
    intro v
    by_cases hv' : v ∈ S'
    · have hv_SF : v ∈ S_F := hS'_sub_SF hv'
      obtain ⟨α_v, δ_v, μ_v, β_v, hα, hδ, hμ, hint, hbd⟩ :=
        exists_local_triangular_julia_reduction_at_place hn4 hF_deg hΔF_ne hsp hH_cr_nn hcr_le v
      exact ⟨α_v, δ_v, μ_v, β_v, hα, hδ, hμ,
        fun hnot => (hnot hv_SF).elim,
        hint,
        fun hnot => (hnot hv').elim,
        fun _ => hbd⟩
    · have hv_notS : v ∉ S := fun h => hv' (Finset.mem_union_left _ h)
      have hv_notFact : v ∉ S_fact := fun h => hv' (Finset.mem_union_right _ h)
      have hv_fact1 : v ((n.factorial : ℕ) : K) = 1 :=
        by_contra fun hne => hv_notFact ((mem_sUnitSupport_iff hn_fact_ne v).mpr hne)
      by_cases hv_SF : v ∈ S_F
      · obtain ⟨α_v, δ_v, μ_v, β_v, hα, hδ, hμ, hint, hord0⟩ :=
          exists_good_triangular_reduction_at_place W₁ hF_deg v (hW₁_good v hv_notS) hv_fact1
        exact ⟨α_v, δ_v, μ_v, β_v, hα, hδ, hμ,
          fun hnot => (hnot hv_SF).elim,
          hint,
          fun _ => hord0,
          fun h => (hv' h).elim⟩
      · obtain ⟨_, hv4⟩ :=
          finitePlace_two_and_four_eq_one_of_factorial_unit (n := n) (by omega) hv_fact1
        have hv_notCoeff : v ∉ S_coeff :=
          fun h => hv_SF (Finset.mem_union_right _ h)
        have hv_notDiscr : v ∉ sUnitSupport (binaryFormDiscr n F) hΔF_ne :=
          fun h => hv_SF (Finset.mem_union_left _ (Finset.mem_union_right _ h))
        have h1_mat : (!![(1 : K), 0; (1 : K) * 0, 1] : Matrix (Fin 2) (Fin 2) K) = 1 := by
          ext r s; fin_cases r <;> fin_cases s <;> simp
        refine ⟨1, 1, 1, 0, one_ne_zero, one_ne_zero, one_ne_zero,
          fun _ => ⟨rfl, rfl, rfl, rfl⟩, ?_, ?_, fun h => (hv' h).elim⟩
        · intro j
          rw [h1_mat, one_pow, Polynomial.C_1, one_mul, binaryFormAct_one hF_deg.le,
            Polynomial.coeff_C_mul, map_mul, map_inv₀, hv4, inv_one, one_mul]
          by_cases hle : j ≤ n
          · by_cases hj0 : F.coeff j = 0
            · rw [hj0, map_zero]; exact zero_le_one
            · have hv_not_j : v ∉ sUnitSupport (F.coeff j) hj0 := by
                intro hmem
                apply hv_notCoeff
                refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hle), ?_⟩
                simpa [hj0] using hmem
              have hv1 : v (F.coeff j) = 1 :=
                by_contra fun hne => hv_not_j ((mem_sUnitSupport_iff hj0 v).mpr hne)
              exact hv1.le
          · push Not at hle
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hF_deg.le.trans_lt hle), map_zero]
            exact zero_le_one
        · intro _
          rw [h1_mat, one_pow, Polynomial.C_1, one_mul, binaryFormAct_one hF_deg.le]
          exact ordPlace_eq_zero_of_notMem_sUnitSupport hΔF_ne hv_notDiscr
  let α_loc : FinitePlace K → K := fun v => (hloc_all v).choose
  let δ_loc : FinitePlace K → K := fun v => (hloc_all v).choose_spec.choose
  let μ_loc : FinitePlace K → K := fun v => (hloc_all v).choose_spec.choose_spec.choose
  let β_loc : FinitePlace K → K := fun v => (hloc_all v).choose_spec.choose_spec.choose_spec.choose
  have hloc_spec :
      ∀ v : FinitePlace K,
        α_loc v ≠ 0 ∧ δ_loc v ≠ 0 ∧ μ_loc v ≠ 0 ∧
        (v ∉ S_F → α_loc v = 1 ∧ δ_loc v = 1 ∧ μ_loc v = 1 ∧ β_loc v = 0) ∧
        (∀ j : ℕ,
          v ((C ((4 : K)⁻¹) *
            (C ((μ_loc v) ^ 2) *
              binaryFormAct n !![α_loc v, 0; δ_loc v * β_loc v, δ_loc v] F)).coeff j) ≤ 1) ∧
        (v ∉ S' →
          ordPlace v
            (binaryFormDiscr n
              (C ((μ_loc v) ^ 2) *
                binaryFormAct n !![α_loc v, 0; δ_loc v * β_loc v, δ_loc v] F)) = 0) ∧
        (v ∈ S' →
          (ordPlace v
              (binaryFormDiscr n
                (C ((μ_loc v) ^ 2) *
                  binaryFormAct n !![α_loc v, 0; δ_loc v * β_loc v, δ_loc v] F)) : ℝ) *
            Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ≤
          4 * (n : ℝ) ^ 2 *
            ((Module.finrank ℚ K : ℝ) *
              ((Module.finrank ℚ G : ℝ) * H_cr + Real.log (n : ℝ) + Real.log 4) +
              Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ))) :=
    fun v => (hloc_all v).choose_spec.choose_spec.choose_spec.choose_spec
  -- Extract global `(α, δ, μ_glob)` via Minkowski fractional-ideal scaling on `S_F`
  have h1_pos : ∀ _ : InfinitePlace K, (0 : ℝ) < 1 := fun _ => zero_lt_one
  obtain ⟨α, hα_ne, hα_in, hα_out, hα_arch⟩ :=
    exists_minkowski_fractionalIdeal_generator S_F (fun v => -ordPlace v (α_loc v))
      (fun _ => (1 : ℝ)) h1_pos
  obtain ⟨δ, hδ_ne, hδ_in, hδ_out, hδ_arch⟩ :=
    exists_minkowski_fractionalIdeal_generator S_F (fun v => -ordPlace v (δ_loc v))
      (fun _ => (1 : ℝ)) h1_pos
  let M_μ_arch : InfinitePlace K → ℝ :=
    fun w => (w (binaryFormDiscr n F)) ^ ((1 : ℝ) / (4 * (n : ℝ) - 4))
  have hM_μ_pos : ∀ w : InfinitePlace K, 0 < M_μ_arch w := fun w =>
    Real.rpow_pos_of_pos (InfinitePlace.pos_iff.mpr hΔF_ne) _
  obtain ⟨μ_glob, hμ_ne, hμ_in, hμ_out, hμ_arch⟩ :=
    exists_minkowski_fractionalIdeal_generator S_F (fun v => -ordPlace v (μ_loc v))
      M_μ_arch hM_μ_pos
  have hord1 : ∀ v : FinitePlace K, ordPlace v (1 : K) = 0 := fun v =>
    (finitePlace_eq_one_iff_ordPlace_eq_zero v one_ne_zero).mp (map_one v)
  have hord_α_all : ∀ v : FinitePlace K, ordPlace v (α_loc v) ≤ ordPlace v α := by
    intro v
    by_cases hv : v ∈ S_F
    · simpa using hα_in v hv
    · rw [(hloc_spec v).2.2.2.1 hv |>.1, hord1 v]; exact hα_out v hv
  have hord_δ_all : ∀ v : FinitePlace K, ordPlace v (δ_loc v) ≤ ordPlace v δ := by
    intro v
    by_cases hv : v ∈ S_F
    · simpa using hδ_in v hv
    · rw [(hloc_spec v).2.2.2.1 hv |>.2.1, hord1 v]; exact hδ_out v hv
  have hord_μ_all : ∀ v : FinitePlace K, ordPlace v (μ_loc v) ≤ ordPlace v μ_glob := by
    intro v
    by_cases hv : v ∈ S_F
    · simpa using hμ_in v hv
    · rw [(hloc_spec v).2.2.2.1 hv |>.2.2.1, hord1 v]; exact hμ_out v hv
  -- Extract global shift `β : K` via coprime Dedekind CRT gluing
  let κ : K := δ * α⁻¹
  have hκ_ne : κ ≠ 0 := mul_ne_zero hδ_ne (inv_ne_zero hα_ne)
  let S_β : Finset (FinitePlace K) := S_F ∪ sUnitSupport κ hκ_ne
  obtain ⟨β, hβ_shift⟩ :=
    exists_global_shift_approx S_β hκ_ne
      (fun v hv => by_contra fun hne =>
        hv (Finset.mem_union_right _ ((mem_sUnitSupport_iff hκ_ne v).mpr hne)))
      β_loc
      (fun v hv => (hloc_spec v).2.2.2.1 (fun h => hv (Finset.mem_union_left _ h)) |>.2.2.2)
  -- Construct `chg_glob` and `W_glob := chg_glob • W₁`
  let M_glob : Matrix (Fin 2) (Fin 2) K := !![α, 0; δ * β, δ]
  have hM_glob_det : M_glob.det = α * δ := by simp [M_glob]
  have hM_glob_det_ne : M_glob.det ≠ 0 := by rw [hM_glob_det]; exact mul_ne_zero hα_ne hδ_ne
  let A_glob : Matrix.GeneralLinearGroup (Fin 2) K :=
    Matrix.GeneralLinearGroup.mk'' M_glob (isUnit_iff_ne_zero.mpr hM_glob_det_ne)
  let chg_glob : GeneralHyperellipticChange K g :=
    ⟨A_glob, Units.mk0 μ_glob hμ_ne, 0, by rw [Polynomial.natDegree_zero]; exact Nat.zero_le _⟩
  let W_glob : GeneralHyperellipticCurve K g := chg_glob • W₁
  have hW_glob_Q : W_glob.Q = 0 :=
    smul_Q_eq_zero_of_Q_eq_zero_of_H_eq_zero chg_glob W₁ hW₁_Q rfl
  have hW_glob_comp :
      W_glob.completedBinaryForm = C (μ_glob ^ 2) * binaryFormAct n M_glob F := by
    dsimp only [W_glob, chg_glob]
    rw [GeneralHyperellipticChange.smul_completedBinaryForm]
    rfl
  have hW_glob_P_eq :
      W_glob.P = C ((4 : K)⁻¹) * (C (μ_glob ^ 2) * binaryFormAct n M_glob F) := by
    have hcomp_def : W_glob.completedBinaryForm = C 4 * W_glob.P + W_glob.Q ^ 2 := rfl
    rw [hW_glob_Q, zero_pow two_ne_zero, add_zero] at hcomp_def
    have h4_inv : C ((4 : K)⁻¹) * C (4 : K) = (1 : K[X]) := by
      rw [← Polynomial.C_mul]; norm_num
    calc
      W_glob.P = (C ((4 : K)⁻¹) * C (4 : K)) * W_glob.P := by rw [h4_inv, one_mul]
      _ = C ((4 : K)⁻¹) * W_glob.completedBinaryForm := by rw [mul_assoc, hcomp_def]
      _ = C ((4 : K)⁻¹) * (C (μ_glob ^ 2) * binaryFormAct n M_glob F) := by rw [hW_glob_comp]
  have hW_glob_P_fin : ∀ i : ℕ, ∀ v : FinitePlace K, v (W_glob.P.coeff i) ≤ 1 := by
    intro i v
    rw [hW_glob_P_eq]
    exact finitePlace_global_triangular_coeff_le_one hF_deg.le v hα_ne hδ_ne hμ_ne
      (hloc_spec v).1 (hloc_spec v).2.1 (hloc_spec v).2.2.1
      (hord_α_all v) (hord_δ_all v) (hord_μ_all v)
      (hβ_shift v) (hloc_spec v).2.2.2.2.1 i
  have hW_glob_int : W_glob.IsGlobalIntegral := by
    refine ⟨fun i => exists_ringOfIntegers_of_forall_finitePlace_le_one (hW_glob_P_fin i),
      fun i => ⟨0, by rw [hW_glob_Q, Polynomial.coeff_zero, map_zero]⟩⟩
  -- Factorization of `W_glob.P` over `G`, degree `n`, splitting, and 4-root cross-ratio invariance
  let φ_G := algebraMap K G
  let R : Finset G := (F.map φ_G).roots.toFinset
  have hsep : F.Separable := separable_of_binaryFormDiscr_ne_zero (by omega) hF_deg hΔF_ne
  have hnodup : (F.map φ_G).roots.Nodup := Polynomial.nodup_roots hsep.map
  have hcard_R : R.card = n := by
    dsimp only [R]
    rw [Multiset.toFinset_card_of_nodup hnodup, ← hsp.natDegree_eq_card_roots,
      (F.natDegree_map_eq_of_injective φ_G.injective).trans hF_deg]
  have hFG_fact :
      F.map φ_G = C (φ_G (F.coeff n)) * ∏ θ ∈ R, (X - C θ) := by
    let F_mon : K[X] := C ((F.coeff n)⁻¹) * F
    have hF_mon : F_mon.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff,
        Polynomial.natDegree_C_mul (inv_ne_zero hbn_ne), hF_deg]
      dsimp only [F_mon]; rw [Polynomial.coeff_C_mul, inv_mul_cancel₀ hbn_ne]
    have hsp_mon : (F_mon.map φ_G).Splits := by
      dsimp only [F_mon]; rw [Polynomial.map_mul, Polynomial.map_C]
      exact Polynomial.Splits.mul (Polynomial.Splits.C _) hsp
    have hnd_mon : (F_mon.map φ_G).roots.Nodup := by
      dsimp only [F_mon]
      rw [Polynomial.map_mul, Polynomial.map_C,
        Polynomial.roots_C_mul _ ((map_ne_zero φ_G).mpr (inv_ne_zero hbn_ne))]
      exact hnodup
    have hr_mon : (F_mon.map φ_G).roots.toFinset = R := by
      dsimp only [F_mon, R]
      rw [Polynomial.map_mul, Polynomial.map_C,
        Polynomial.roots_C_mul _ ((map_ne_zero φ_G).mpr (inv_ne_zero hbn_ne))]
    have h1 := hsp_mon.eq_prod_roots_of_monic (hF_mon.map φ_G)
    have hrec : ∀ (s : Multiset G), s.Nodup →
        (s.map fun a => (X - C a : G[X])).prod = ∏ x ∈ s.toFinset, (X - C x) := by
      intro s hs
      induction s using Multiset.induction_on with
      | empty => simp
      | cons a t ih =>
        obtain ⟨ha_not, ht_nd⟩ := Multiset.nodup_cons.mp hs
        rw [Multiset.map_cons, Multiset.prod_cons, Multiset.toFinset_cons,
          Finset.prod_insert (Multiset.mem_toFinset.not.mpr ha_not), ih ht_nd]
    rw [hrec _ hnd_mon, hr_mon] at h1
    have hFeq : F = C (F.coeff n) * F_mon := by
      dsimp only [F_mon]
      rw [← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hbn_ne, Polynomial.C_1, one_mul]
    have hm := congrArg (Polynomial.map φ_G) hFeq
    rwa [Polynomial.map_mul, Polynomial.map_C, h1] at hm
  let c_aff : K := α⁻¹ * δ
  have hc_aff_ne : c_aff ≠ 0 := mul_ne_zero (inv_ne_zero hα_ne) hδ_ne
  let ψ_aff : G → G := fun θ => φ_G c_aff * (θ - φ_G β)
  let c_lead : K := (4 : K)⁻¹ * μ_glob ^ 2 * (F.coeff n * α ^ n)
  have hc_lead_ne : c_lead ≠ 0 :=
    mul_ne_zero (mul_ne_zero (inv_ne_zero (by norm_num)) (pow_ne_zero 2 hμ_ne))
      (mul_ne_zero hbn_ne (pow_ne_zero n hα_ne))
  have hPG_fact :
      W_glob.P.map φ_G = C (φ_G c_lead) * ∏ θ ∈ R, (X - C (ψ_aff θ)) := by
    rw [hW_glob_P_eq, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_C, binaryFormAct_map, hFG_fact, binaryFormAct_C_mul]
    have hlin_rw :
        (∏ θ ∈ R, (X - C θ : G[X])) = ∏ θ ∈ R, (C (1 : G) * X + C (-θ)) :=
      Finset.prod_congr rfl fun θ _ => by simp [sub_eq_add_neg]
    rw [hlin_rw, ← hcard_R, binaryFormAct_finset_prod_linear]
    have hper :
        ∀ θ ∈ R,
          binaryFormAct 1 (M_glob.map φ_G) (C (1 : G) * X + C (-θ)) =
            C (φ_G α) * (X - C (ψ_aff θ)) := by
      intro θ _
      rw [binaryFormAct_linear]
      dsimp [M_glob, ψ_aff, c_aff]
      have hαG : φ_G α ≠ 0 := (map_ne_zero φ_G).mpr hα_ne
      have hcoeff :
          φ_G (δ * β) + (-θ) * φ_G δ = -(φ_G α * (φ_G (α⁻¹ * δ) * (θ - φ_G β))) := by
        rw [map_mul, map_mul, map_inv₀]
        field_simp [hαG]; ring
      rw [map_zero, mul_zero, add_zero, one_mul, one_mul, hcoeff]
      simp [Polynomial.C_neg, Polynomial.C_mul, sub_eq_add_neg, mul_add]
    rw [Finset.prod_congr rfl hper, Finset.prod_mul_distrib, Finset.prod_const, hcard_R,
      ← Polynomial.C_pow]
    dsimp only [c_lead]
    simp only [map_mul, map_pow]
    ring
  have hPG_top : W_glob.P.coeff n = c_lead := by
    apply φ_G.injective
    have hc := congrArg (fun p : G[X] => p.coeff n) hPG_fact
    have htop1 : (∏ θ ∈ R, (X - C (ψ_aff θ))).coeff n = 1 := by
      rw [← hcard_R]
      exact (coeff_subtop_prod_X_sub_C R ψ_aff).2.1
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul, htop1, mul_one] at hc
    exact hc
  have hPG_deg : W_glob.P.natDegree = n :=
    le_antisymm W_glob.natDegree_P_le
      (Polynomial.le_natDegree_of_ne_zero (by rw [hPG_top]; exact hc_lead_ne))
  have hPG_splits : (W_glob.P.map φ_G).Splits := by
    rw [hPG_fact]
    exact Polynomial.Splits.mul (Polynomial.Splits.C _)
      (Polynomial.Splits.prod fun θ _ => Polynomial.Splits.X_sub_C _)
  have hPG_roots_sub :
      ∀ {ξ : G}, ξ ∈ (W_glob.P.map φ_G).roots.toFinset → ∃ θ ∈ R, ξ = ψ_aff θ := by
    intro ξ hξ
    have hPG_ne : W_glob.P.map φ_G ≠ 0 := by
      intro h0
      have hc := congrArg (fun p : G[X] => p.coeff n) h0
      rw [Polynomial.coeff_map, hPG_top, Polynomial.coeff_zero] at hc
      exact ((map_ne_zero φ_G).mpr hc_lead_ne) hc
    have hev0 : (W_glob.P.map φ_G).eval ξ = 0 :=
      (Polynomial.mem_roots hPG_ne).mp (Multiset.mem_toFinset.mp hξ)
    rw [hPG_fact, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod] at hev0
    have hprod0 : (∏ θ ∈ R, (X - C (ψ_aff θ) : G[X]).eval ξ) = 0 :=
      (mul_eq_zero.mp hev0).resolve_left ((map_ne_zero φ_G).mpr hc_lead_ne)
    obtain ⟨θ, hθR, hθ0⟩ := Finset.prod_eq_zero_iff.mp hprod0
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hθ0
    exact ⟨θ, hθR, hθ0⟩
  have hPG_cr :
      ∀ {ξ₁ ξ₂ ξ₃ ξ₄ : G},
        ξ₁ ∈ (W_glob.P.map φ_G).roots.toFinset →
        ξ₂ ∈ (W_glob.P.map φ_G).roots.toFinset →
        ξ₃ ∈ (W_glob.P.map φ_G).roots.toFinset →
        ξ₄ ∈ (W_glob.P.map φ_G).roots.toFinset →
        ξ₁ ≠ ξ₂ → ξ₁ ≠ ξ₃ → ξ₁ ≠ ξ₄ → ξ₂ ≠ ξ₃ → ξ₂ ≠ ξ₄ → ξ₃ ≠ ξ₄ →
        absoluteLogHeight (fourRootCrossRatio ξ₁ ξ₂ ξ₃ ξ₄) ≤ H_cr := by
    intro ξ₁ ξ₂ ξ₃ ξ₄ h1 h2 h3 h4 h12 h13 h14 h23 h24 h34
    obtain ⟨θ₁, hθ₁, rfl⟩ := hPG_roots_sub h1
    obtain ⟨θ₂, hθ₂, rfl⟩ := hPG_roots_sub h2
    obtain ⟨θ₃, hθ₃, rfl⟩ := hPG_roots_sub h3
    obtain ⟨θ₄, hθ₄, rfl⟩ := hPG_roots_sub h4
    have hne_pull : ∀ {a b : G}, ψ_aff a ≠ ψ_aff b → a ≠ b := fun h heq => h (heq ▸ rfl)
    have hcG_ne : φ_G c_aff ≠ 0 := (map_ne_zero φ_G).mpr hc_aff_ne
    have hcr_eq :
        fourRootCrossRatio (ψ_aff θ₁) (ψ_aff θ₂) (ψ_aff θ₃) (ψ_aff θ₄) =
          fourRootCrossRatio θ₁ θ₂ θ₃ θ₄ := by
      unfold fourRootCrossRatio
      dsimp only [ψ_aff]
      have hnum :
          (φ_G c_aff * (θ₁ - φ_G β) - φ_G c_aff * (θ₃ - φ_G β)) *
              (φ_G c_aff * (θ₂ - φ_G β) - φ_G c_aff * (θ₄ - φ_G β)) =
            (φ_G c_aff * φ_G c_aff) * ((θ₁ - θ₃) * (θ₂ - θ₄)) := by ring
      have hden :
          (φ_G c_aff * (θ₁ - φ_G β) - φ_G c_aff * (θ₄ - φ_G β)) *
              (φ_G c_aff * (θ₂ - φ_G β) - φ_G c_aff * (θ₃ - φ_G β)) =
            (φ_G c_aff * φ_G c_aff) * ((θ₁ - θ₄) * (θ₂ - θ₃)) := by ring
      rw [hnum, hden, mul_div_mul_left _ _ (mul_ne_zero hcG_ne hcG_ne)]
    rw [hcr_eq]
    exact hcr_le hθ₁ hθ₂ hθ₃ hθ₄ (hne_pull h12) (hne_pull h13) (hne_pull h14)
      (hne_pull h23) (hne_pull h24) (hne_pull h34)
  -- Bound `absoluteLogHeight W_glob.Δ` via exact archimedean cancellation of `w (binaryFormDiscr n F)`
  let D_K : ℝ := |(NumberField.discr K : ℝ)|
  have hDK_ge1 : (1 : ℝ) ≤ D_K := by
    have h1 : (1 : ℤ) ≤ |NumberField.discr K| := Int.one_le_abs (NumberField.discr_ne_zero K)
    show (1 : ℝ) ≤ |(NumberField.discr K : ℝ)|
    rw [← Int.cast_abs]; exact_mod_cast h1
  let N_S : ℝ := ∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
  have hNS_ge1 : (1 : ℝ) ≤ N_S := by
    have hnat : 1 ≤ ∏ v ∈ S, Ideal.absNorm v.maximalIdeal.asIdeal :=
      Finset.one_le_prod fun v _ =>
        (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le
    have hc : ((1 : ℕ) : ℝ) ≤ ((∏ v ∈ S, Ideal.absNorm v.maximalIdeal.asIdeal : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    simpa [N_S, Nat.cast_prod] using hc
  let d_K : ℝ := (Module.finrank ℚ K : ℝ)
  have hd_K_pos : 0 < d_K := finrank_rat_cast_pos K
  have hd_K_ge1 : 1 ≤ d_K := by
    have h1 : 1 ≤ Module.finrank ℚ K := finrank_rat_pos K
    show (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ)
    exact_mod_cast h1
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by linarith
  let L_α : ℝ :=
    ∑ v ∈ S_F, ((-(-ordPlace v (α_loc v)) : ℤ) : ℝ) *
      Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
  let L_δ : ℝ :=
    ∑ v ∈ S_F, ((-(-ordPlace v (δ_loc v)) : ℤ) : ℝ) *
      Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
  let L_μ : ℝ :=
    ∑ v ∈ S_F, ((-(-ordPlace v (μ_loc v)) : ℤ) : ℝ) *
      Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
  let S_M : ℝ := ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (M_μ_arch w)
  -- Product Formula on `Δ_F = binaryFormDiscr n F`
  have hsum_inf_ΔF :
      (4 * (n : ℝ) - 4) * S_M =
        ∑ v ∈ S_F,
          (ordPlace v (binaryFormDiscr n F) : ℝ) *
            Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
    have hSM_rw :
        (4 * (n : ℝ) - 4) * S_M =
          ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w (binaryFormDiscr n F)) := by
      dsimp only [S_M, M_μ_arch]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      have hw_pos : 0 < w (binaryFormDiscr n F) := InfinitePlace.pos_iff.mpr hΔF_ne
      rw [Real.log_rpow hw_pos]
      field_simp [h4n4_pos.ne', hn1_ne]
    rw [hSM_rw]
    have hpf := NumberField.prod_abs_eq_one hΔF_ne
    have hsupp :
        (fun v : FinitePlace K => v (binaryFormDiscr n F)).mulSupport ⊆
          (S_F : Set (FinitePlace K)) := by
      intro v hv
      exact Finset.mem_coe.mpr
        (Finset.mem_union_left _ (Finset.mem_union_right _ ((mem_sUnitSupport_iff hΔF_ne v).mpr hv)))
    rw [finprod_eq_prod_of_mulSupport_subset _ hsupp] at hpf
    have hw_pos : ∀ w : InfinitePlace K, 0 < w (binaryFormDiscr n F) :=
      fun w => InfinitePlace.pos_iff.mpr hΔF_ne
    have hv_pos : ∀ v : FinitePlace K, 0 < v (binaryFormDiscr n F) :=
      fun v => FinitePlace.pos_iff.mpr hΔF_ne
    have hlog_pf := congrArg Real.log hpf
    rw [Real.log_one,
      Real.log_mul (Finset.prod_pos fun w _ => pow_pos (hw_pos w) _).ne'
        (Finset.prod_pos fun v _ => hv_pos v).ne',
      Real.log_prod (fun w _ => (pow_pos (hw_pos w) _).ne'),
      Real.log_prod (fun v _ => (hv_pos v).ne')] at hlog_pf
    have hinf_rw :
        (∑ w : InfinitePlace K, Real.log (w (binaryFormDiscr n F) ^ w.mult)) =
          ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w (binaryFormDiscr n F)) :=
      Finset.sum_congr rfl fun w _ => Real.log_pow _ _
    have hfin_rw :
        (∑ v ∈ S_F, Real.log (v (binaryFormDiscr n F))) =
          -∑ v ∈ S_F,
            (ordPlace v (binaryFormDiscr n F) : ℝ) *
              Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [finitePlace_eq_absNorm_zpow_neg_ordPlace v hΔF_ne, Real.log_zpow]
      push_cast; ring
    linarith [hlog_pf, hinf_rw, hfin_rw]
  -- Combine `L_μ`, `S_M`, `L_α`, `L_δ` into `∑_{v ∈ S'} ord_v(Δ(F_{v,loc})) * log N_v`
  have hcomb_fin :
      (4 * (n : ℝ) - 4) * (L_μ + S_M) +
          ((n * (n - 1) : ℕ) : ℝ) * (L_α + L_δ) =
        ∑ v ∈ S',
          (ordPlace v
              (binaryFormDiscr n
                (C ((μ_loc v) ^ 2) *
                  binaryFormAct n !![α_loc v, 0; δ_loc v * β_loc v, δ_loc v] F)) : ℝ) *
            Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
    have hlhs :
        (4 * (n : ℝ) - 4) * (L_μ + S_M) +
            ((n * (n - 1) : ℕ) : ℝ) * (L_α + L_δ) =
          (4 * (n : ℝ) - 4) * L_μ + (4 * (n : ℝ) - 4) * S_M +
            ((n * (n - 1) : ℕ) : ℝ) * L_α + ((n * (n - 1) : ℕ) : ℝ) * L_δ := by ring
    rw [hlhs, hsum_inf_ΔF]
    dsimp only [L_μ, L_α, L_δ]
    simp only [neg_neg]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have hper_SF :
        ∀ v ∈ S_F,
          (4 * (n : ℝ) - 4) *
              ((ordPlace v (μ_loc v) : ℝ) *
                Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) +
            (ordPlace v (binaryFormDiscr n F) : ℝ) *
              Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) +
            ((n * (n - 1) : ℕ) : ℝ) *
              ((ordPlace v (α_loc v) : ℝ) *
                Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) +
            ((n * (n - 1) : ℕ) : ℝ) *
              ((ordPlace v (δ_loc v) : ℝ) *
                Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) =
          (ordPlace v
              (binaryFormDiscr n
                (C ((μ_loc v) ^ 2) *
                  binaryFormAct n !![α_loc v, 0; δ_loc v * β_loc v, δ_loc v] F)) : ℝ) *
            Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
      intro v _
      have hαv := (hloc_spec v).1
      have hδv := (hloc_spec v).2.1
      have hμv := (hloc_spec v).2.2.1
      let Av : Matrix (Fin 2) (Fin 2) K := !![α_loc v, 0; δ_loc v * β_loc v, δ_loc v]
      have hAv_det : Av.det = α_loc v * δ_loc v := by simp [Av]
      have hdiscr_v :
          binaryFormDiscr n (C ((μ_loc v) ^ 2) * binaryFormAct n Av F) =
            ((μ_loc v) ^ 2) ^ (2 * n - 2) * (α_loc v * δ_loc v) ^ (n * (n - 1)) *
              binaryFormDiscr n F := by
        rw [binaryFormDiscr_C_mul (by omega), binaryFormDiscr_act (by omega) Av hF_deg.le,
          hAv_det, ← mul_assoc]
      have hord_v :
          ordPlace v (binaryFormDiscr n (C ((μ_loc v) ^ 2) * binaryFormAct n Av F)) =
            ((2 * (2 * n - 2) : ℕ) : ℤ) * ordPlace v (μ_loc v) +
              ((n * (n - 1) : ℕ) : ℤ) * (ordPlace v (α_loc v) + ordPlace v (δ_loc v)) +
              ordPlace v (binaryFormDiscr n F) := by
        rw [hdiscr_v,
          ordPlace_mul v
            (mul_ne_zero (pow_ne_zero _ (pow_ne_zero 2 hμv))
              (pow_ne_zero _ (mul_ne_zero hαv hδv))) hΔF_ne,
          ordPlace_mul v
            (pow_ne_zero _ (pow_ne_zero 2 hμv))
            (pow_ne_zero _ (mul_ne_zero hαv hδv)),
          ordPlace_pow v (pow_ne_zero 2 hμv),
          ordPlace_pow v hμv,
          ordPlace_pow v (mul_ne_zero hαv hδv),
          ordPlace_mul v hαv hδv]
        push_cast; ring
      change _ = (ordPlace v (binaryFormDiscr n (C ((μ_loc v) ^ 2) * binaryFormAct n Av F)) : ℝ) * _
      rw [hord_v]
      have h4n4_nat : ((2 * (2 * n - 2) : ℕ) : ℝ) = 4 * (n : ℝ) - 4 := by
        rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 2 ≤ 2 * n),
          Nat.cast_mul, Nat.cast_ofNat]
        ring
      push_cast
      rw [← h4n4_nat]
      push_cast; ring
    rw [Finset.sum_congr rfl hper_SF]
    exact (Finset.sum_subset hS'_sub_SF fun v _ hv_not' => by
      rw [(hloc_spec v).2.2.2.2.2.1 hv_not', Int.cast_zero, zero_mul]).symm
  -- Bound `∑_{v ∈ S'} log N_v` and `S'.card` via `prod_absNorm_sUnitSupport_natCast_le`
  have hv_ge1 : ∀ v : FinitePlace K, (1 : ℝ) ≤ (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
    fun v => by exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le
  have hprod_S'_le :
      (∏ v ∈ S', (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤
        N_S * (n.factorial : ℝ) ^ d_max := by
    have hunion_eq : S' = S ∪ (S_fact \ S) := Finset.union_sdiff_self_eq_union.symm
    have hdisj : Disjoint S (S_fact \ S) := Finset.disjoint_sdiff
    have hprod_split :
        (∏ v ∈ S', (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) =
          N_S * ∏ v ∈ S_fact \ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
      dsimp only [N_S]
      conv_lhs => rw [hunion_eq, Finset.prod_union hdisj]
    have hsdiff_le :
        (∏ v ∈ S_fact \ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤
          ∏ v ∈ S_fact, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
      have hsplit2 : S_fact = (S_fact \ S) ∪ (S_fact ∩ S) :=
        (Finset.sdiff_union_inter S_fact S).symm
      have hdisj2 : Disjoint (S_fact \ S) (S_fact ∩ S) :=
        Finset.disjoint_sdiff_inter S_fact S
      conv_rhs => rw [hsplit2, Finset.prod_union hdisj2]
      have hge1_inter :
          (1 : ℝ) ≤ ∏ v ∈ S_fact ∩ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
        have hnat : 1 ≤ ∏ v ∈ S_fact ∩ S, Ideal.absNorm v.maximalIdeal.asIdeal :=
          Finset.one_le_prod fun v _ =>
            (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le
        have hc :
            ((1 : ℕ) : ℝ) ≤
              ((∏ v ∈ S_fact ∩ S, Ideal.absNorm v.maximalIdeal.asIdeal : ℕ) : ℝ) :=
          Nat.cast_le.mpr hnat
        simpa [Nat.cast_prod] using hc
      exact le_mul_of_one_le_right
        (Finset.prod_nonneg fun v _ => zero_le_one.trans (hv_ge1 v)) hge1_inter
    rw [hprod_split]
    exact mul_le_mul_of_nonneg_left
      (hsdiff_le.trans (prod_absNorm_sUnitSupport_natCast_le hK_deg (Nat.factorial_ne_zero n)))
      (zero_le_one.trans hNS_ge1)
  have hsum_log_S' :
      (∑ v ∈ S', Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤
        Real.log N_S + L_fact := by
    have hprod_pos :
        0 < ∏ v ∈ S', (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
      Finset.prod_pos fun v _ => zero_lt_one.trans_le (hv_ge1 v)
    have hfact_pos : (0 : ℝ) < (n.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_pos n
    have hlog := Real.log_le_log hprod_pos hprod_S'_le
    rw [Real.log_prod (fun v _ => (zero_lt_one.trans_le (hv_ge1 v)).ne'),
      Real.log_mul (zero_lt_one.trans_le hNS_ge1).ne' (pow_pos hfact_pos d_max).ne',
      Real.log_pow] at hlog
    dsimp only [L_fact]
    linarith
  have hcard_S'_le :
      (S'.card : ℝ) ≤ (1 / Real.log 2) * (Real.log N_S + L_fact) := by
    have h2_le :
        ∀ v ∈ S', Real.log 2 ≤ Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
      intro v _
      have h2nat : 2 ≤ Ideal.absNorm v.maximalIdeal.asIdeal :=
        NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
      exact Real.log_le_log (by norm_num) (by exact_mod_cast h2nat)
    have hsum2 :
        (S'.card : ℝ) * Real.log 2 ≤
          ∑ v ∈ S', Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
      simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum h2_le
    rw [one_div_mul_eq_div, le_div_iff₀ hlog2_pos]
    exact hsum2.trans hsum_log_S'
  have hfin_div_le :
      (((4 * (n : ℝ) - 4) * (L_μ + S_M) +
          ((n * (n - 1) : ℕ) : ℝ) * (L_α + L_δ)) / d_K) ≤
        K_coeff * (Real.log N_S + L_fact) * (H_cr + 1) := by
    rw [hcomb_fin]
    have hsum_loc_le :
        (∑ v ∈ S',
            (ordPlace v
                (binaryFormDiscr n
                  (C ((μ_loc v) ^ 2) *
                    binaryFormAct n !![α_loc v, 0; δ_loc v * β_loc v, δ_loc v] F)) : ℝ) *
              Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤
          4 * (n : ℝ) ^ 2 *
            (d_K *
              ((S'.card : ℝ) *
                (((n.factorial * d_max : ℕ) : ℝ) * H_cr + Real.log (n : ℝ) + Real.log 4)) +
              ∑ v ∈ S', Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) := by
      have hG_cast : (Module.finrank ℚ G : ℝ) ≤ ((n.factorial * d_max : ℕ) : ℝ) := by
        exact_mod_cast hG_deg
      have hper :
          ∀ v ∈ S',
            (ordPlace v
                (binaryFormDiscr n
                  (C ((μ_loc v) ^ 2) *
                    binaryFormAct n !![α_loc v, 0; δ_loc v * β_loc v, δ_loc v] F)) : ℝ) *
              Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ≤
            4 * (n : ℝ) ^ 2 *
              (d_K *
                (((n.factorial * d_max : ℕ) : ℝ) * H_cr + Real.log (n : ℝ) + Real.log 4) +
                Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) := by
        intro v hv
        refine ((hloc_spec v).2.2.2.2.2.2 hv).trans ?_
        have hmul_G :
            (Module.finrank ℚ G : ℝ) * H_cr ≤ ((n.factorial * d_max : ℕ) : ℝ) * H_cr :=
          mul_le_mul_of_nonneg_right hG_cast hH_cr_nn
        have h1 :
            d_K * ((Module.finrank ℚ G : ℝ) * H_cr + Real.log (n : ℝ) + Real.log 4) ≤
              d_K * (((n.factorial * d_max : ℕ) : ℝ) * H_cr + Real.log (n : ℝ) + Real.log 4) :=
          mul_le_mul_of_nonneg_left (by linarith) hd_K_pos.le
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      refine (Finset.sum_le_sum hper).trans_eq ?_
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      ring
    have hdiv1 := div_le_div_of_nonneg_right hsum_loc_le hd_K_pos.le
    have hsum_log_nn :
        0 ≤ ∑ v ∈ S', Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
      Finset.sum_nonneg fun v _ => Real.log_nonneg (hv_ge1 v)
    have hdiv_log :
        (∑ v ∈ S', Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) / d_K ≤
          ∑ v ∈ S', Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
      div_le_self hsum_log_nn hd_K_ge1
    have hdiv_simpl :
        4 * (n : ℝ) ^ 2 *
            (d_K *
              ((S'.card : ℝ) *
                (((n.factorial * d_max : ℕ) : ℝ) * H_cr + Real.log (n : ℝ) + Real.log 4)) +
              ∑ v ∈ S', Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) / d_K ≤
          4 * (n : ℝ) ^ 2 *
            ((S'.card : ℝ) *
              (((n.factorial * d_max : ℕ) : ℝ) * H_cr + Real.log (n : ℝ) + Real.log 4) +
              (Real.log N_S + L_fact)) := by
      have hsplit_div :
          4 * (n : ℝ) ^ 2 *
              (d_K *
                ((S'.card : ℝ) *
                  (((n.factorial * d_max : ℕ) : ℝ) * H_cr + Real.log (n : ℝ) + Real.log 4)) +
                ∑ v ∈ S', Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) / d_K =
            4 * (n : ℝ) ^ 2 *
              ((S'.card : ℝ) *
                (((n.factorial * d_max : ℕ) : ℝ) * H_cr + Real.log (n : ℝ) + Real.log 4) +
                (∑ v ∈ S', Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) / d_K) := by
        rw [mul_div_assoc, add_div, mul_div_cancel_left₀ _ hd_K_pos.ne']
      rw [hsplit_div]
      exact mul_le_mul_of_nonneg_left
        (by linarith [hdiv_log, hsum_log_S']) (by positivity)
    have hln : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
    have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have hterm_nn :
        0 ≤ ((n.factorial * d_max : ℕ) : ℝ) * H_cr + Real.log (n : ℝ) + Real.log 4 := by
      positivity
    have hcard_mul := mul_le_mul_of_nonneg_right hcard_S'_le hterm_nn
    have hL_nn : 0 ≤ Real.log N_S + L_fact :=
      add_nonneg (Real.log_nonneg hNS_ge1) (zero_le_one.trans hL_fact_ge1)
    have hfinal_alg :
        4 * (n : ℝ) ^ 2 *
            (((1 / Real.log 2) * (Real.log N_S + L_fact)) *
              (((n.factorial * d_max : ℕ) : ℝ) * H_cr + Real.log (n : ℝ) + Real.log 4) +
              (Real.log N_S + L_fact)) ≤
          K_coeff * (Real.log N_S + L_fact) * (H_cr + 1) := by
      have hdiff :
          K_coeff * (Real.log N_S + L_fact) * (H_cr + 1) -
              4 * (n : ℝ) ^ 2 *
                (((1 / Real.log 2) * (Real.log N_S + L_fact)) *
                  (((n.factorial * d_max : ℕ) : ℝ) * H_cr + Real.log (n : ℝ) + Real.log 4) +
                  (Real.log N_S + L_fact)) =
            4 * (n : ℝ) ^ 2 * (Real.log N_S + L_fact) *
              ((1 / Real.log 2) * ((n.factorial * d_max : ℕ) : ℝ) +
                ((1 / Real.log 2) * (Real.log (n : ℝ) + Real.log 4) + 1) * H_cr) := by
        dsimp only [K_coeff]; ring
      have hrhs_nn :
          0 ≤ 4 * (n : ℝ) ^ 2 * (Real.log N_S + L_fact) *
            ((1 / Real.log 2) * ((n.factorial * d_max : ℕ) : ℝ) +
              ((1 / Real.log 2) * (Real.log (n : ℝ) + Real.log 4) + 1) * H_cr) := by
        positivity
      linarith
    exact (hdiv1.trans hdiv_simpl).trans
      ((mul_le_mul_of_nonneg_left (by linarith [hcard_mul]) (by positivity)).trans hfinal_alg)
  -- Archimedean bound `w W_glob.Δ ≤ Real.exp B_Δ` at all `w : InfinitePlace K`
  let B_α : ℝ := Real.log 3 + Real.log D_K / (2 * d_K) + (L_α + 0) / d_K
  let B_δ : ℝ := Real.log 3 + Real.log D_K / (2 * d_K) + (L_δ + 0) / d_K
  let B_μ : ℝ := Real.log 3 + Real.log D_K / (2 * d_K) + (L_μ + S_M) / d_K
  let B_Δ : ℝ :=
    2 * (n : ℝ) ^ 2 * Real.log D_K +
      4 * (n : ℝ) ^ 2 * Real.log 3 +
      K_coeff * (Real.log N_S + L_fact) * (H_cr + 1)
  have hB_Δ_nn : 0 ≤ B_Δ := by
    dsimp only [B_Δ]
    have hlD : 0 ≤ Real.log D_K := Real.log_nonneg hDK_ge1
    have hl3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have hlN : 0 ≤ Real.log N_S := Real.log_nonneg hNS_ge1
    have hL1 : 0 ≤ L_fact := zero_le_one.trans hL_fact_ge1
    positivity
  have hB_sum_le :
      (4 * (n : ℝ) - 4) * B_μ + ((n * (n - 1) : ℕ) : ℝ) * (B_α + B_δ) ≤ B_Δ := by
    have hexp_sum :
        (4 * (n : ℝ) - 4) + 2 * ((n * (n - 1) : ℕ) : ℝ) ≤ 4 * (n : ℝ) ^ 2 := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      nlinarith
    have hexp_nn : 0 ≤ (4 * (n : ℝ) - 4) + 2 * ((n * (n - 1) : ℕ) : ℝ) := by positivity
    have hsplit :
        (4 * (n : ℝ) - 4) * B_μ + ((n * (n - 1) : ℕ) : ℝ) * (B_α + B_δ) =
          ((4 * (n : ℝ) - 4) + 2 * ((n * (n - 1) : ℕ) : ℝ)) * Real.log 3 +
            ((4 * (n : ℝ) - 4) + 2 * ((n * (n - 1) : ℕ) : ℝ)) * (Real.log D_K / (2 * d_K)) +
            (((4 * (n : ℝ) - 4) * (L_μ + S_M) +
              ((n * (n - 1) : ℕ) : ℝ) * (L_α + L_δ)) / d_K) := by
      dsimp only [B_α, B_δ, B_μ]
      field_simp [hd_K_pos.ne']; ring
    rw [hsplit]
    have hl3_le :
        ((4 * (n : ℝ) - 4) + 2 * ((n * (n - 1) : ℕ) : ℝ)) * Real.log 3 ≤
          4 * (n : ℝ) ^ 2 * Real.log 3 :=
      mul_le_mul_of_nonneg_right hexp_sum (Real.log_nonneg (by norm_num))
    have hlD_le :
        ((4 * (n : ℝ) - 4) + 2 * ((n * (n - 1) : ℕ) : ℝ)) * (Real.log D_K / (2 * d_K)) ≤
          2 * (n : ℝ) ^ 2 * Real.log D_K := by
      have hdiv_D : Real.log D_K / (2 * d_K) ≤ Real.log D_K / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [Real.log_nonneg hDK_ge1, hd_K_ge1]
      calc
        ((4 * (n : ℝ) - 4) + 2 * ((n * (n - 1) : ℕ) : ℝ)) * (Real.log D_K / (2 * d_K))
          ≤ (4 * (n : ℝ) ^ 2) * (Real.log D_K / 2) :=
            mul_le_mul hexp_sum hdiv_D
              (div_nonneg (Real.log_nonneg hDK_ge1) (by positivity)) (by positivity)
        _ = 2 * (n : ℝ) ^ 2 * Real.log D_K := by ring
    dsimp only [B_Δ]
    linarith [hl3_le, hlD_le, hfin_div_le]
  have hw_Δ_le : ∀ w : InfinitePlace K, w W_glob.Δ ≤ Real.exp B_Δ := by
    intro w
    have hΔ_eq :
        W_glob.Δ =
          ((2 : K)⁻¹) ^ (4 * g + 4) *
            ((μ_glob ^ 2) ^ (2 * n - 2) * (α * δ) ^ (n * (n - 1)) * binaryFormDiscr n F) := by
      change ((2 : K)⁻¹) ^ (4 * g + 4) * binaryFormDiscr n W_glob.completedBinaryForm = _
      rw [hW_glob_comp, binaryFormDiscr_C_mul (by omega),
        binaryFormDiscr_act (by omega) M_glob hF_deg.le, hM_glob_det]
      dsimp only [F]; ring
    rw [hΔ_eq, map_mul, map_pow, map_inv₀]
    have hw2_inv_le1 : ((w (2 : K))⁻¹) ^ (4 * g + 4) ≤ 1 := by
      have hw2 : w (2 : K) = 2 := by
        simpa using InfinitePlace.map_natCast w 2
      rw [hw2]
      exact pow_le_one₀ (by norm_num) (by norm_num)
    have hSM_zero : (∑ w' : InfinitePlace K, (w'.mult : ℝ) * Real.log (1 : ℝ)) = 0 := by
      simp
    have hwα_lt : w α ≤ Real.exp B_α := by
      have h := (hα_arch w).le
      dsimp only [L_α, B_α, d_K, D_K] at h ⊢
      rw [hSM_zero, Real.log_one, sub_zero] at h
      exact h
    have hwδ_lt : w δ ≤ Real.exp B_δ := by
      have h := (hδ_arch w).le
      dsimp only [L_δ, B_δ, d_K, D_K] at h ⊢
      rw [hSM_zero, Real.log_one, sub_zero] at h
      exact h
    have hwμ_lt : w μ_glob ≤ Real.exp (B_μ - Real.log (M_μ_arch w)) := by
      have h := (hμ_arch w).le
      dsimp only [L_μ, S_M, B_μ, d_K, D_K] at h ⊢
      exact h
    rw [map_mul, map_mul, map_pow, map_pow, map_pow, map_mul, mul_pow]
    have hμ_pow :
        ((w μ_glob) ^ 2) ^ (2 * n - 2) ≤
          Real.exp ((4 * (n : ℝ) - 4) * B_μ) * (w (binaryFormDiscr n F))⁻¹ := by
      rw [← pow_mul]
      have hpow1 :
          (w μ_glob) ^ (2 * (2 * n - 2)) ≤
            (Real.exp (B_μ - Real.log (M_μ_arch w))) ^ (2 * (2 * n - 2)) :=
        pow_le_pow_left₀ (apply_nonneg w _) hwμ_lt _
      rw [← Real.exp_nat_mul] at hpow1
      have h4n4_nat : ((2 * (2 * n - 2) : ℕ) : ℝ) = 4 * (n : ℝ) - 4 := by
        rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 2 ≤ 2 * n),
          Nat.cast_mul, Nat.cast_ofNat]
        ring
      have hwΔF_pos : 0 < w (binaryFormDiscr n F) := InfinitePlace.pos_iff.mpr hΔF_ne
      have hexp_eval :
          ((2 * (2 * n - 2) : ℕ) : ℝ) * (B_μ - Real.log (M_μ_arch w)) =
            (4 * (n : ℝ) - 4) * B_μ - Real.log (w (binaryFormDiscr n F)) := by
        rw [h4n4_nat]
        dsimp only [M_μ_arch]
        rw [Real.log_rpow hwΔF_pos]
        field_simp [h4n4_pos.ne', hn1_ne]
      rw [hexp_eval, sub_eq_add_neg, Real.exp_add, Real.exp_neg,
        Real.exp_log hwΔF_pos] at hpow1
      exact hpow1
    have hα_pow :
        (w α) ^ (n * (n - 1)) ≤ Real.exp (((n * (n - 1) : ℕ) : ℝ) * B_α) :=
      (pow_le_pow_left₀ (apply_nonneg w _) hwα_lt _).trans_eq (Real.exp_nat_mul B_α _).symm
    have hδ_pow :
        (w δ) ^ (n * (n - 1)) ≤ Real.exp (((n * (n - 1) : ℕ) : ℝ) * B_δ) :=
      (pow_le_pow_left₀ (apply_nonneg w _) hwδ_lt _).trans_eq (Real.exp_nat_mul B_δ _).symm
    have hwΔF_pos : 0 < w (binaryFormDiscr n F) := InfinitePlace.pos_iff.mpr hΔF_ne
    calc
      ((w (2 : K))⁻¹) ^ (4 * g + 4) *
          ((((w μ_glob) ^ 2) ^ (2 * n - 2) * ((w α) ^ (n * (n - 1)) * (w δ) ^ (n * (n - 1)))) *
            w (binaryFormDiscr n F))
        ≤ 1 *
            (((Real.exp ((4 * (n : ℝ) - 4) * B_μ) * (w (binaryFormDiscr n F))⁻¹) *
              (Real.exp (((n * (n - 1) : ℕ) : ℝ) * B_α) *
                Real.exp (((n * (n - 1) : ℕ) : ℝ) * B_δ))) *
              w (binaryFormDiscr n F)) := by
          refine mul_le_mul hw2_inv_le1
            (mul_le_mul_of_nonneg_right
              (mul_le_mul hμ_pow
                (mul_le_mul hα_pow hδ_pow (pow_nonneg (apply_nonneg w _) _) (Real.exp_pos _).le)
                (by positivity) (by positivity))
              hwΔF_pos.le)
            (by positivity) zero_le_one
      _ = Real.exp ((4 * (n : ℝ) - 4) * B_μ + ((n * (n - 1) : ℕ) : ℝ) * (B_α + B_δ)) := by
          have hcancel :
              1 *
                (((Real.exp ((4 * (n : ℝ) - 4) * B_μ) * (w (binaryFormDiscr n F))⁻¹) *
                  (Real.exp (((n * (n - 1) : ℕ) : ℝ) * B_α) *
                    Real.exp (((n * (n - 1) : ℕ) : ℝ) * B_δ))) *
                  w (binaryFormDiscr n F)) =
              Real.exp ((4 * (n : ℝ) - 4) * B_μ) *
                (Real.exp (((n * (n - 1) : ℕ) : ℝ) * B_α) *
                  Real.exp (((n * (n - 1) : ℕ) : ℝ) * B_δ)) := by
            field_simp [hwΔF_pos.ne']
          rw [hcancel, ← Real.exp_add, ← Real.exp_add]
          congr 1; ring
      _ ≤ Real.exp B_Δ := Real.exp_le_exp.mpr hB_sum_le
  have hfin_Δ : ∀ v : FinitePlace K, v W_glob.Δ ≤ 1 :=
    fun v => GeneralHyperellipticCurve.finitePlace_Δ_le_one_of_isLocalIntegral
      (hW_glob_int.isLocalIntegral v)
  have hheight_Δ : absoluteLogHeight W_glob.Δ ≤ B_Δ :=
    absoluteLogHeight_le_of_forall_finitePlace_le_one hfin_Δ hB_Δ_nn hw_Δ_le
  have hdiscrP_eq :
      binaryFormDiscr n W_glob.P = ((2 : K)⁻¹) ^ (2 * n - 4) * W_glob.Δ := by
    have h1 : W_glob.P = C ((4 : K)⁻¹) * W_glob.completedBinaryForm := by
      rw [hW_glob_P_eq, hW_glob_comp]
    rw [h1, binaryFormDiscr_C_mul (by omega)]
    change ((4 : K)⁻¹) ^ (2 * n - 2) * binaryFormDiscr n W_glob.completedBinaryForm =
      ((2 : K)⁻¹) ^ (2 * n - 4) *
        (((2 : K)⁻¹) ^ (4 * g + 4) * binaryFormDiscr n W_glob.completedBinaryForm)
    have h4_eq : ((4 : K)⁻¹) = ((2 : K)⁻¹) ^ 2 := by norm_num
    have hexp : 2 * (2 * n - 2) = (2 * n - 4) + (4 * g + 4) := by
      dsimp only [n]; omega
    rw [h4_eq, ← pow_mul, hexp, pow_add, mul_assoc]
  have hheight_2 : absoluteLogHeight (2 : K) ≤ Real.log 2 := by
    refine absoluteLogHeight_le_of_forall_finitePlace_le_one
      (fun v => by simpa using IsSIntegral.natCast ∅ 2 v (Finset.notMem_empty v))
      (Real.log_nonneg (by norm_num)) fun w => ?_
    have hw2 : w (2 : K) = 2 := by simpa using InfinitePlace.map_natCast w 2
    rw [hw2, Real.exp_log (by norm_num)]
  have hheight_discrP :
      absoluteLogHeight (binaryFormDiscr n W_glob.P) ≤
        ((2 * n - 4 : ℕ) : ℝ) * Real.log 2 + B_Δ := by
    rw [hdiscrP_eq]
    refine (absoluteLogHeight_mul_le _ _).trans ?_
    rw [absoluteLogHeight_pow, absoluteLogHeight_inv]
    exact add_le_add (mul_le_mul_of_nonneg_left hheight_2 (Nat.cast_nonneg _)) hheight_Δ
  have hB_to_C :
      ((2 * n - 4 : ℕ) : ℝ) * Real.log 2 + B_Δ ≤
        C_glob * (Real.log D_K + (Real.log N_S + 1) * (H_cr + 1) + 1) := by
    have hlD : 0 ≤ Real.log D_K := Real.log_nonneg hDK_ge1
    have hlN : 0 ≤ Real.log N_S := Real.log_nonneg hNS_ge1
    have hl3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have hl2 : 0 ≤ Real.log 2 := hlog2_pos.le
    have h1 : Real.log N_S + L_fact ≤ L_fact * (Real.log N_S + 1) := by
      have hdiff1 :
          L_fact * (Real.log N_S + 1) - (Real.log N_S + L_fact) =
            (L_fact - 1) * Real.log N_S := by ring
      have hnn1 : 0 ≤ (L_fact - 1) * Real.log N_S :=
        mul_nonneg (by linarith [hL_fact_ge1]) hlN
      linarith
    have hK_step :
        K_coeff * (Real.log N_S + L_fact) * (H_cr + 1) ≤
          (K_coeff * L_fact) * ((Real.log N_S + 1) * (H_cr + 1)) := by
      calc
        K_coeff * (Real.log N_S + L_fact) * (H_cr + 1)
          = K_coeff * ((Real.log N_S + L_fact) * (H_cr + 1)) := by ring
        _ ≤ K_coeff * ((L_fact * (Real.log N_S + 1)) * (H_cr + 1)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (by linarith [hH_cr_nn]))
              hK_coeff_pos.le
        _ = (K_coeff * L_fact) * ((Real.log N_S + 1) * (H_cr + 1)) := by ring
    let X_NH : ℝ := (Real.log N_S + 1) * (H_cr + 1)
    have hX_NH_nn : 0 ≤ X_NH := mul_nonneg (by linarith [hlN]) (by linarith [hH_cr_nn])
    have h_n2 : 0 ≤ 2 * (n : ℝ) ^ 2 := by positivity
    have h_n3 : 0 ≤ 4 * (n : ℝ) ^ 2 * Real.log 3 := by positivity
    have h_KL : 0 ≤ K_coeff * L_fact := by positivity
    have h_nlog2 : 0 ≤ ((2 * n - 4 : ℕ) : ℝ) * Real.log 2 := by positivity
    have hC_ge_D : 2 * (n : ℝ) ^ 2 * Real.log D_K ≤ C_glob * Real.log D_K :=
      mul_le_mul_of_nonneg_right
        (by dsimp only [C_glob]; linarith [h_n2, h_n3, h_KL, h_nlog2]) hlD
    have hC_ge_NH : (K_coeff * L_fact) * X_NH ≤ C_glob * X_NH :=
      mul_le_mul_of_nonneg_right
        (by dsimp only [C_glob]; linarith [h_n2, h_n3, h_KL, h_nlog2]) hX_NH_nn
    have hC_ge_const :
        ((2 * n - 4 : ℕ) : ℝ) * Real.log 2 + 4 * (n : ℝ) ^ 2 * Real.log 3 ≤ C_glob := by
      dsimp only [C_glob]
      linarith [h_n2, h_n3, h_KL, h_nlog2]
    have hC_expand :
        C_glob * (Real.log D_K + X_NH + 1) =
          C_glob * Real.log D_K + C_glob * X_NH + C_glob := by ring
    change ((2 * n - 4 : ℕ) : ℝ) * Real.log 2 + B_Δ ≤ C_glob * (Real.log D_K + X_NH + 1)
    rw [hC_expand]
    dsimp only [B_Δ]
    change (K_coeff * (Real.log N_S + L_fact) * (H_cr + 1)) ≤ (K_coeff * L_fact) * X_NH at hK_step
    linarith [hK_step, hC_ge_D, hC_ge_NH, hC_ge_const]
  have hheight_Δ_C :
      absoluteLogHeight W_glob.Δ ≤
        C_glob * (Real.log D_K + (Real.log N_S + 1) * (H_cr + 1) + 1) := by
    have hnn2 : 0 ≤ ((2 * n - 4 : ℕ) : ℝ) * Real.log 2 := by positivity
    linarith [hheight_Δ, hB_to_C, hnn2]
  have hheight_discrP_C :
      absoluteLogHeight (binaryFormDiscr n W_glob.P) ≤
        C_glob * (Real.log D_K + (Real.log N_S + 1) * (H_cr + 1) + 1) :=
    hheight_discrP.trans hB_to_C
  dsimp only [W_glob] at hW_glob_Q hW_glob_int hPG_deg hPG_splits hPG_cr hheight_Δ_C hheight_discrP_C
  generalize chg_glob = chg_out at hW_glob_Q hW_glob_int hPG_deg hPG_splits hPG_cr hheight_Δ_C hheight_discrP_C
  exact ⟨chg_out, hW_glob_Q, hW_glob_int, hPG_deg, hPG_splits,
    fun h1 h2 h3 h4 h12 h13 h14 h23 h24 h34 =>
      hPG_cr h1 h2 h3 h4 h12 h13 h14 h23 h24 h34,
    hheight_Δ_C, hheight_discrP_C⟩

/-! ## Section 4: Class-Number-Free Polynomial Effective Hyperelliptic Shafarevich Without Rational Weierstrass Points -/

private lemma nat_poly_coeff_le_eval_one (p : ℕ[X]) (i : ℕ) :
    p.coeff i ≤ p.eval 1 := by
  rw [Polynomial.eval_eq_sum]
  change p.coeff i ≤ ∑ k ∈ p.support, p.coeff k * 1 ^ k
  have h1 : (∑ k ∈ p.support, p.coeff k * 1 ^ k) = ∑ k ∈ p.support, p.coeff k :=
    Finset.sum_congr rfl fun k _ => by simp
  rw [h1]
  by_cases hi : i ∈ p.support
  · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
  · rw [Polynomial.notMem_support_iff.mp hi]
    exact Nat.zero_le _

/-- Coefficient height bound under bounded natural-shift homogenization `!![1, (c : K); 0, 1]`
(`c ≤ n`). -/
private lemma absoluteLogHeight_binaryFormAct_nat_shift_le
    {K : Type*} [Field K] [NumberField K]
    {n c : ℕ} (hc : c ≤ n) (P : K[X])
    {B : ℝ} (_hB_nn : 0 ≤ B)
    (hP_height : ∀ j : ℕ, absoluteLogHeight (P.coeff j) ≤ B) :
    ∀ i : ℕ,
      absoluteLogHeight ((binaryFormAct n !![1, (c : K); 0, 1] P).coeff i) ≤
        ((n : ℝ) + 1) * B + (((n : ℝ) + 1) * (n : ℝ) + 1) * Real.log ((n : ℝ) + 1) := by
  intro i
  let p_nat : ℕ → ℕ[X] := fun j => X ^ j * (Polynomial.C c * X + 1) ^ (n - j)
  have hcoeff_eq :
      (binaryFormAct n !![1, (c : K); 0, 1] P).coeff i =
        ∑ j ∈ Finset.range (n + 1), P.coeff j * (((p_nat j).coeff i : ℕ) : K) := by
    unfold binaryFormAct
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hmat00 : (!![1, (c : K); 0, 1] : Matrix (Fin 2) (Fin 2) K) 0 0 = 1 := rfl
    have hmat10 : (!![1, (c : K); 0, 1] : Matrix (Fin 2) (Fin 2) K) 1 0 = 0 := rfl
    have hmat01 : (!![1, (c : K); 0, 1] : Matrix (Fin 2) (Fin 2) K) 0 1 = (c : K) := rfl
    have hmat11 : (!![1, (c : K); 0, 1] : Matrix (Fin 2) (Fin 2) K) 1 1 = 1 := rfl
    rw [hmat00, hmat10, hmat01, hmat11, mul_assoc, Polynomial.coeff_C_mul]
    congr 1
    have hmap :
        ((p_nat j).map (Nat.castRingHom K)) =
          (Polynomial.C (1 : K) * X + Polynomial.C 0) ^ j *
            (Polynomial.C (c : K) * X + Polynomial.C 1) ^ (n - j) := by
      dsimp only [p_nat]
      simp [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add]
    rw [← hmap, Polynomial.coeff_map, Nat.coe_castRingHom]
  rw [hcoeff_eq]
  have hlog_nn : 0 ≤ Real.log ((n : ℝ) + 1) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hnat_height :
      ∀ j ∈ Finset.range (n + 1),
        absoluteLogHeight (((p_nat j).coeff i : ℕ) : K) ≤
          (n : ℝ) * Real.log ((n : ℝ) + 1) := by
    intro j _
    have hle_pow : (p_nat j).coeff i ≤ (n + 1) ^ n := by
      calc
        (p_nat j).coeff i ≤ (p_nat j).eval 1 := nat_poly_coeff_le_eval_one (p_nat j) i
        _ = (c + 1) ^ (n - j) := by
            dsimp only [p_nat]
            simp
        _ ≤ (n + 1) ^ (n - j) := Nat.pow_le_pow_left (Nat.add_le_add_right hc 1) _
        _ ≤ (n + 1) ^ n := Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.sub_le n j)
    refine absoluteLogHeight_le_of_forall_finitePlace_le_one
      (fun v => IsSIntegral.natCast ∅ ((p_nat j).coeff i) v (Finset.notMem_empty v))
      (mul_nonneg (Nat.cast_nonneg n) hlog_nn) fun w => ?_
    calc
      w (((p_nat j).coeff i : ℕ) : K)
        ≤ (((p_nat j).coeff i : ℕ) : ℝ) := infinitePlace_natCast_le w _
      _ ≤ (((n + 1) ^ n : ℕ) : ℝ) := by exact_mod_cast hle_pow
      _ = Real.exp ((n : ℝ) * Real.log ((n : ℝ) + 1)) := by
          push_cast
          rw [Real.exp_nat_mul, Real.exp_log (by positivity)]
  have hsum := absoluteLogHeight_finset_sum_le (Finset.range (n + 1))
    (fun j => P.coeff j * (((p_nat j).coeff i : ℕ) : K))
  rw [Finset.card_range, Nat.cast_add, Nat.cast_one] at hsum
  have hper :
      ∀ j ∈ Finset.range (n + 1),
        absoluteLogHeight (P.coeff j * (((p_nat j).coeff i : ℕ) : K)) ≤
          B + (n : ℝ) * Real.log ((n : ℝ) + 1) := fun j hj =>
    (absoluteLogHeight_mul_le _ _).trans (add_le_add (hP_height j) (hnat_height j hj))
  have hsum2 := (Finset.sum_le_sum hper).trans_eq (Finset.sum_const _)
  rw [Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hsum2
  linarith [hsum, hsum2]

set_option linter.style.haveILetI false in
set_option maxHeartbeats 800000 in
/-- **Class-Number-Free Polynomial Effective Hyperelliptic Shafarevich Theorem Without Rational
Weierstrass Points**:
For every genus `g ≥ 1`, field-degree bound `d_max : ℕ`, and `ε > 0`, setting
`r_g = crossRatioOrbitBound (2 * g + 2) = g * (g + 1) * (2 * g - 1) * (2 * g + 1)`, there exists
an explicit constant `C > 0` (independent of class numbers, `S`-class numbers, unit regulators,
`|S|`, and `W`) such that for every number field `[K : ℚ] ≤ d_max`, every finite set of places
`S : Finset (FinitePlace K)`, and every general genus-`g` hyperelliptic curve
`W : GeneralHyperellipticCurve K g` having good reduction outside `S` (with no rational
Weierstrass point assumed), there exists an explicit Weierstrass isomorphism
`chg : GeneralHyperellipticChange K g` such that `W' = chg • W` is globally `𝓞 K`-integral,
satisfies `W'.completedBinaryForm.natDegree = 2 * g + 2`, and bounds `h_K(W'.P.coeff i)`,
`h_K(W'.Q.coeff i)`, and the intrinsic logarithmic minimal discriminant `W.logMinDiscr`
simultaneously by `C * |discr K|^{r_g + ε} * (∏ v ∈ S, N(v))^{r_g - 1 + ε}`. -/
theorem general_hyperelliptic_effective_shafarevich
    (g : ℕ) (hg : 1 ≤ g) (d_max : ℕ) {ε : ℝ} (hε : 0 < ε) :
    let r_g : ℕ := crossRatioOrbitBound (2 * g + 2)
    ∃ C : ℝ, 0 < C ∧
      ∀ {K : Type u} [Field K] [NumberField K],
        Module.finrank ℚ K ≤ d_max →
        ∀ (S : Finset (FinitePlace K)) (W : GeneralHyperellipticCurve K g),
          W.HasGoodReductionOutside S →
          ∃ chg : GeneralHyperellipticChange K g,
            (chg • W).IsGlobalIntegral ∧
            (chg • W).completedBinaryForm.natDegree = 2 * g + 2 ∧
            ∀ i : ℕ,
              max (max (absoluteLogHeight ((chg • W).P.coeff i))
                  (absoluteLogHeight ((chg • W).Q.coeff i)))
                W.logMinDiscr ≤
              C * |(NumberField.discr K : ℝ)| ^ ((r_g : ℝ) + ε) *
                (∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^
                  (((r_g - 1 : ℕ) : ℝ) + ε) := by
  intro r_g
  let n : ℕ := 2 * g + 2
  have hn4 : 4 ≤ n := by omega
  have hr_ge6 : 6 ≤ r_g := crossRatioOrbitBound_ge_six hn4
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨C_cr, hC_cr_pos, hcr_thm⟩ :=
    four_root_cross_ratio_height_bound.{u} n hn4 d_max hε2
  obtain ⟨C_glob, hC_glob_pos, hglob_thm⟩ :=
    exists_global_integral_completed_model.{u} g hg d_max
  obtain ⟨C_red, hC_red_pos, hred_thm⟩ :=
    exists_sl2_archimedean_julia_reduction.{u} n hn4 d_max
  let A_ε : ℝ := 1 / (ε / 2) + 1
  have hA_ε_pos : 0 < A_ε := add_pos (one_div_pos.mpr hε2) zero_lt_one
  let C_out : ℝ :=
    ((n : ℝ) + 1) * (C_glob * (A_ε * (C_cr + 2)) + C_red * (A_ε + C_cr)) +
      (((n : ℝ) + 1) * (n : ℝ) + 1) * Real.log ((n : ℝ) + 1) + 1
  have hC_out_pos : 0 < C_out := by
    dsimp only [C_out]
    have hln1 : 0 ≤ Real.log ((n : ℝ) + 1) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
    positivity
  refine ⟨C_out, hC_out_pos, ?_⟩
  intro K _ _ hK_deg S W hW_good
  -- Step 1: Complete the square (`chg₀`) so `W₀.Q = 0`
  let chg₀ : GeneralHyperellipticChange K g :=
    { A := 1
      μ := Units.mk0 (2 : K) two_ne_zero
      H := Polynomial.C (-((2 : K)⁻¹)) * W.Q
      natDegree_H_le := Polynomial.natDegree_C_mul_le _ _ |>.trans W.natDegree_Q_le }
  let W₀ : GeneralHyperellipticCurve K g := chg₀ • W
  have hW₀_Q : W₀.Q = 0 := by
    dsimp only [W₀, chg₀]
    rw [GeneralHyperellipticChange.smul_Q]
    unfold GeneralHyperellipticChange.smulQ
    change Polynomial.C (2 : K) *
      (binaryFormAct (g + 1) (1 : Matrix (Fin 2) (Fin 2) K) W.Q +
        Polynomial.C (2 : K) * (Polynomial.C (-((2 : K)⁻¹)) * W.Q)) = 0
    rw [binaryFormAct_one W.natDegree_Q_le, ← mul_assoc, ← Polynomial.C_mul]
    have h2 : (2 : K) * (-((2 : K)⁻¹)) = -1 := by norm_num
    rw [h2, Polynomial.C_neg, Polynomial.C_1, neg_one_mul, add_neg_cancel, mul_zero]
  -- Step 2: Integer shift `chg_sh` so `W₁.completedBinaryForm.natDegree = n`
  obtain ⟨c₀, _, hc₀_top⟩ :=
    exists_nat_shift_coeff_top_ne_zero W₀.completedBinaryForm_ne_zero
      W₀.completedBinaryForm_natDegree_le
  let M_sh : Matrix (Fin 2) (Fin 2) K := !![1, (c₀ : K); 0, 1]
  have hM_sh_det : M_sh.det = 1 := by simp [M_sh]
  let A_sh : Matrix.GeneralLinearGroup (Fin 2) K :=
    Matrix.GeneralLinearGroup.mk'' M_sh (by rw [hM_sh_det]; exact isUnit_one)
  let chg_sh : GeneralHyperellipticChange K g :=
    ⟨A_sh, 1, 0, by rw [Polynomial.natDegree_zero]; exact Nat.zero_le _⟩
  let W₁ : GeneralHyperellipticCurve K g := chg_sh • W₀
  have hW₁_Q : W₁.Q = 0 :=
    smul_Q_eq_zero_of_Q_eq_zero_of_H_eq_zero chg_sh W₀ hW₀_Q rfl
  let F : K[X] := W₁.completedBinaryForm
  have hF_eq : F = binaryFormAct n M_sh W₀.completedBinaryForm := by
    dsimp only [F, W₁, chg_sh]
    rw [GeneralHyperellipticChange.smul_completedBinaryForm]
    simp [A_sh, n]
  have hF_deg : F.natDegree = n :=
    le_antisymm W₁.completedBinaryForm_natDegree_le
      (Polynomial.le_natDegree_of_ne_zero (by rw [hF_eq]; exact hc₀_top))
  have hW₁_good : W₁.HasGoodReductionOutside S := by
    dsimp only [W₁, W₀]
    rwa [GeneralHyperellipticCurve.hasGoodReductionOutside_smul_iff,
      GeneralHyperellipticCurve.hasGoodReductionOutside_smul_iff]
  -- Step 3: Splitting field `G` of `F` and 4-root cross-ratio height bound
  have hΔF_ne : binaryFormDiscr n F ≠ 0 := W₁.discr_completed_ne_zero
  have hF0 : F ≠ 0 := W₁.completedBinaryForm_ne_zero
  have hF_sep : F.Separable :=
    separable_of_binaryFormDiscr_ne_zero (by omega) hF_deg hΔF_ne
  let G := F.SplittingField
  haveI : CharZero G := charZero_of_injective_ringHom (algebraMap K G).injective
  letI : IsScalarTower ℚ K G := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  haveI : FiniteDimensional ℚ G := Module.Finite.trans K G
  haveI : NumberField G := {}
  haveI : IsGalois K G := IsGalois.of_separable_splitting_field hF_sep
  have hsp : (F.map (algebraMap K G)).Splits := Polynomial.SplittingField.splits F
  have hG_deg : Module.finrank ℚ G ≤ n.factorial * d_max := by
    have hGK : Module.finrank K G ≤ n.factorial :=
      finrank_le_factorial_of_isSplittingField n F hF0 hF_deg
    rw [← Module.finrank_mul_finrank ℚ K G, Nat.mul_comm n.factorial d_max]
    exact Nat.mul_le_mul hK_deg hGK
  have hlocal_F :
      ∀ v : FinitePlace K,
        v ∉ S → v ((n.factorial : ℕ) : K) = 1 →
          ∃ (c_v : K) (A_v : Matrix (Fin 2) (Fin 2) K),
            c_v ≠ 0 ∧ A_v.det ≠ 0 ∧
            (∀ j : ℕ, v ((Polynomial.C c_v * binaryFormAct n A_v F).coeff j) ≤ 1) ∧
            v (binaryFormDiscr n (Polynomial.C c_v * binaryFormAct n A_v F)) = 1 := by
    intro v hv_notS hv_fact
    obtain ⟨_, hv4⟩ :=
      finitePlace_two_and_four_eq_one_of_factorial_unit (n := n) (by omega) hv_fact
    obtain ⟨α_v, δ_v, μ_v, β_v, hα_v, hδ_v, hμ_v, hint_v, hord0_v⟩ :=
      exists_good_triangular_reduction_at_place W₁ hF_deg v (hW₁_good v hv_notS) hv_fact
    let A_v : Matrix (Fin 2) (Fin 2) K := !![α_v, 0; δ_v * β_v, δ_v]
    have hAv_det : A_v.det ≠ 0 := by simp [A_v, hα_v, hδ_v]
    refine ⟨μ_v ^ 2, A_v, pow_ne_zero 2 hμ_v, hAv_det, ?_, ?_⟩
    · intro j
      have hj := hint_v j
      rw [Polynomial.coeff_C_mul, map_mul, map_inv₀, hv4, inv_one, one_mul] at hj
      exact hj
    · have hne_loc :
          binaryFormDiscr n (Polynomial.C (μ_v ^ 2) * binaryFormAct n A_v F) ≠ 0 := by
        rw [binaryFormDiscr_C_mul (by omega), binaryFormDiscr_act (by omega) A_v hF_deg.le]
        exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero 2 hμ_v))
          (mul_ne_zero (pow_ne_zero _ hAv_det) hΔF_ne)
      exact (finitePlace_eq_one_iff_ordPlace_eq_zero v hne_loc).mpr hord0_v
  let D_K : ℝ := |(NumberField.discr K : ℝ)|
  have hDK_ge1 : (1 : ℝ) ≤ D_K := by
    have h1 : (1 : ℤ) ≤ |NumberField.discr K| := Int.one_le_abs (NumberField.discr_ne_zero K)
    show (1 : ℝ) ≤ |(NumberField.discr K : ℝ)|
    rw [← Int.cast_abs]; exact_mod_cast h1
  let N_S : ℝ := ∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
  have hNS_ge1 : (1 : ℝ) ≤ N_S := by
    have hnat : 1 ≤ ∏ v ∈ S, Ideal.absNorm v.maximalIdeal.asIdeal :=
      Finset.one_le_prod fun v _ =>
        (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le
    have hc : ((1 : ℕ) : ℝ) ≤ ((∏ v ∈ S, Ideal.absNorm v.maximalIdeal.asIdeal : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    simpa [N_S, Nat.cast_prod] using hc
  let H_cr : ℝ :=
    C_cr * D_K ^ ((r_g : ℝ) + ε / 2) * N_S ^ (((r_g - 1 : ℕ) : ℝ) + ε / 2)
  have hH_cr_nn : 0 ≤ H_cr := by
    dsimp only [H_cr]
    exact mul_nonneg
      (mul_nonneg hC_cr_pos.le (Real.rpow_nonneg (zero_le_one.trans hDK_ge1) _))
      (Real.rpow_nonneg (zero_le_one.trans hNS_ge1) _)
  -- Step 4: Global `𝓞 K`-integral completed model `W_glob = chg_glob • W₁`
  obtain ⟨chg_glob, hWg_Q, hWg_int, hWg_P_deg, hWg_sp, hWg_cr, hWg_Δ_ht, hWg_discrP_ht⟩ :=
    hglob_thm hK_deg hG_deg S W₁ hW₁_Q hF_deg hW₁_good hsp hH_cr_nn
      (fun h1 h2 h3 h4 h12 h13 h14 h23 h24 h34 =>
        hcr_thm hK_deg S F hF_deg hΔF_ne hsp hlocal_F
          h1 h2 h3 h4 h12 h13 h14 h23 h24 h34)
  let W_glob : GeneralHyperellipticCurve K g := chg_glob • W₁
  -- Step 5: Archimedean `SL₂(𝓞 K)` Julia reduction of `W_glob.P` + degree-restoration shift
  have hWg_P_fin : ∀ j : ℕ, ∀ v : FinitePlace K, v (W_glob.P.coeff j) ≤ 1 :=
    fun j v => (hWg_int.isLocalIntegral v).1 j
  have hWg_discrP_ne : binaryFormDiscr n W_glob.P ≠ 0 := by
    have hcomp_Wg : W_glob.completedBinaryForm = Polynomial.C 4 * W_glob.P := by
      change Polynomial.C 4 * W_glob.P + W_glob.Q ^ 2 = _
      rw [hWg_Q, zero_pow two_ne_zero, add_zero]
    have hne := W_glob.discr_completed_ne_zero
    change binaryFormDiscr n W_glob.completedBinaryForm ≠ 0 at hne
    rw [hcomp_Wg, binaryFormDiscr_C_mul (by omega)] at hne
    exact right_ne_zero_of_mul hne
  obtain ⟨φ_sl2, hP_sl2_fin, hP_sl2_ht⟩ :=
    hred_thm hK_deg hG_deg W_glob.P hWg_P_deg hWg_P_fin hWg_discrP_ne hWg_sp hH_cr_nn
      (fun h1 h2 h3 h4 h12 h13 h14 h23 h24 h34 =>
        hWg_cr h1 h2 h3 h4 h12 h13 h14 h23 h24 h34)
  let M_sl2 : Matrix (Fin 2) (Fin 2) K := φ_sl2.1.map (algebraMap (𝓞 K) K)
  have hM_sl2_det : M_sl2.det = 1 := by
    dsimp only [M_sl2]
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, φ_sl2.2, map_one]
  let P_sl2 : K[X] := binaryFormAct n M_sl2 W_glob.P
  have hP_sl2_deg_le : P_sl2.natDegree ≤ n := binaryFormAct_natDegree_le n M_sl2 W_glob.P
  have hP_sl2_ne0 : P_sl2 ≠ 0 := by
    intro h0
    apply hWg_discrP_ne
    have hd : binaryFormDiscr n P_sl2 = binaryFormDiscr n W_glob.P := by
      dsimp only [P_sl2]
      rw [binaryFormDiscr_act (by omega) M_sl2 hWg_P_deg.le, hM_sl2_det, one_pow, one_mul]
    rw [← hd, h0, binaryFormDiscr_zero_of_two_le (by omega)]
  obtain ⟨c_top, hc_top_mem, hc_top_ne⟩ :=
    exists_nat_shift_coeff_top_ne_zero hP_sl2_ne0 hP_sl2_deg_le
  have hc_top_le : c_top ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc_top_mem)
  let M_top : Matrix (Fin 2) (Fin 2) K := !![1, (c_top : K); 0, 1]
  have hM_top_det : M_top.det = 1 := by simp [M_top]
  let M_final : Matrix (Fin 2) (Fin 2) K := M_top * M_sl2
  have hM_final_det : M_final.det = 1 := by
    dsimp only [M_final]; rw [Matrix.det_mul, hM_top_det, hM_sl2_det, one_mul]
  let A_final : Matrix.GeneralLinearGroup (Fin 2) K :=
    Matrix.GeneralLinearGroup.mk'' M_final (by rw [hM_final_det]; exact isUnit_one)
  let chg_sl2 : GeneralHyperellipticChange K g :=
    ⟨A_final, 1, 0, by rw [Polynomial.natDegree_zero]; exact Nat.zero_le _⟩
  let chg_tot : GeneralHyperellipticChange K g := chg_sl2 * chg_glob * chg_sh * chg₀
  have hW'_eq : chg_tot • W = chg_sl2 • W_glob := by
    dsimp only [chg_tot, W_glob, W₁, W₀]
    simp [mul_smul]
  have hW'_Q : (chg_sl2 • W_glob).Q = 0 :=
    smul_Q_eq_zero_of_Q_eq_zero_of_H_eq_zero chg_sl2 W_glob hWg_Q rfl
  have hW'_P : (chg_sl2 • W_glob).P = binaryFormAct n M_top P_sl2 := by
    dsimp only [chg_sl2]
    rw [GeneralHyperellipticChange.smul_P]
    unfold GeneralHyperellipticChange.smulP
    rw [hWg_Q, mul_zero, sub_zero, zero_pow two_ne_zero, sub_zero, Units.val_one, one_pow,
      Polynomial.C_1, one_mul]
    change binaryFormAct n M_final W_glob.P = _
    dsimp only [M_final, P_sl2]
    exact binaryFormAct_mul M_top M_sl2 hWg_P_deg.le
  have hW'_int : (chg_sl2 • W_glob).IsGlobalIntegral := by
    refine ⟨fun i => exists_ringOfIntegers_of_forall_finitePlace_le_one fun v => ?_,
      fun i => ⟨0, by rw [hW'_Q, Polynomial.coeff_zero, map_zero]⟩⟩
    rw [hW'_P]
    refine GeneralHyperellipticCurve.finitePlace_binaryFormAct_coeff_le_one
      (fun r s => ?_) (fun j => hP_sl2_fin j v) i
    fin_cases r <;> fin_cases s <;> dsimp [M_top]
    · rw [map_one]
    · exact IsSIntegral.natCast ∅ c_top v (Finset.notMem_empty v)
    · rw [map_zero]; exact zero_le_one
    · rw [map_one]
  have hW'_comp_deg : (chg_sl2 • W_glob).completedBinaryForm.natDegree = n := by
    have hP_deg : (chg_sl2 • W_glob).P.natDegree = n := by
      rw [hW'_P]
      exact le_antisymm (binaryFormAct_natDegree_le n M_top P_sl2)
        (Polynomial.le_natDegree_of_ne_zero hc_top_ne)
    change (Polynomial.C (4 : K) * (chg_sl2 • W_glob).P +
      (chg_sl2 • W_glob).Q ^ 2).natDegree = n
    rw [hW'_Q, zero_pow two_ne_zero, add_zero,
      Polynomial.natDegree_C_mul (by norm_num : (4 : K) ≠ 0)]
    exact hP_deg
  -- Combine height bounds and absorb `log D_K`, `log N_S`, and `(log N_S + 1) * H_cr`
  let E_glob : ℝ := C_glob * (Real.log D_K + (Real.log N_S + 1) * (H_cr + 1) + 1)
  have hE_glob_nn : 0 ≤ E_glob := by
    dsimp only [E_glob]
    have hlD : 0 ≤ Real.log D_K := Real.log_nonneg hDK_ge1
    have hlN : 0 ≤ Real.log N_S := Real.log_nonneg hNS_ge1
    positivity
  let B_sl2 : ℝ := E_glob + C_red * (Real.log D_K + H_cr + 1)
  have hB_sl2_nn : 0 ≤ B_sl2 := by
    dsimp only [B_sl2]
    have hlD : 0 ≤ Real.log D_K := Real.log_nonneg hDK_ge1
    positivity
  have hP_sl2_le_B : ∀ j : ℕ, absoluteLogHeight (P_sl2.coeff j) ≤ B_sl2 := by
    intro j
    have hj := hP_sl2_ht j
    have hn_r4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
    have hdiv_le1 : 1 / ((n : ℝ) - 2) ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    have hdiscr_le :
        (1 / ((n : ℝ) - 2)) * absoluteLogHeight (binaryFormDiscr n W_glob.P) ≤ E_glob := by
      calc
        (1 / ((n : ℝ) - 2)) * absoluteLogHeight (binaryFormDiscr n W_glob.P)
          ≤ 1 * absoluteLogHeight (binaryFormDiscr n W_glob.P) :=
            mul_le_mul_of_nonneg_right hdiv_le1 (absoluteLogHeight_nonneg _)
        _ = absoluteLogHeight (binaryFormDiscr n W_glob.P) := one_mul _
        _ ≤ E_glob := hWg_discrP_ht
    dsimp only [B_sl2]
    linarith [hj, hdiscr_le]
  let B_tot : ℝ :=
    ((n : ℝ) + 1) * B_sl2 + (((n : ℝ) + 1) * (n : ℝ) + 1) * Real.log ((n : ℝ) + 1)
  have hW'_P_le_Btot : ∀ i : ℕ, absoluteLogHeight ((chg_sl2 • W_glob).P.coeff i) ≤ B_tot := by
    intro i
    rw [hW'_P]
    exact absoluteLogHeight_binaryFormAct_nat_shift_le hc_top_le P_sl2 hB_sl2_nn hP_sl2_le_B i
  have hlogMin_le_Btot : W.logMinDiscr ≤ B_tot := by
    have hsmul_inv : W.logMinDiscr = W_glob.logMinDiscr := by
      dsimp only [W_glob, W₁, W₀]
      rw [GeneralHyperellipticCurve.logMinDiscr_smul,
        GeneralHyperellipticCurve.logMinDiscr_smul,
        GeneralHyperellipticCurve.logMinDiscr_smul]
    have hle_Δ : W_glob.logMinDiscr ≤ E_glob :=
      (GeneralHyperellipticCurve.logMinDiscr_le_of_isGlobalIntegral hWg_int).2.trans hWg_Δ_ht
    have hln1 : 0 ≤ Real.log ((n : ℝ) + 1) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hB_le : B_sl2 ≤ ((n : ℝ) + 1) * B_sl2 :=
      le_mul_of_one_le_left hB_sl2_nn (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hE_le : E_glob ≤ B_sl2 := by
      dsimp only [B_sl2]
      have hlD : 0 ≤ Real.log D_K := Real.log_nonneg hDK_ge1
      have hpos : 0 ≤ C_red * (Real.log D_K + H_cr + 1) := by positivity
      linarith
    dsimp only [B_tot]
    have htail_nn : 0 ≤ (((n : ℝ) + 1) * (n : ℝ) + 1) * Real.log ((n : ℝ) + 1) := by positivity
    linarith [hsmul_inv, hle_Δ, hE_le, hB_le, htail_nn]
  let P_pow : ℝ := D_K ^ ((r_g : ℝ) + ε) * N_S ^ (((r_g - 1 : ℕ) : ℝ) + ε)
  have hD_pow_ge1 : (1 : ℝ) ≤ D_K ^ ((r_g : ℝ) + ε) :=
    Real.one_le_rpow hDK_ge1 (by positivity)
  have hN_pow_ge1 : (1 : ℝ) ≤ N_S ^ (((r_g - 1 : ℕ) : ℝ) + ε) :=
    Real.one_le_rpow hNS_ge1 (by positivity)
  have hP_pow_ge1 : (1 : ℝ) ≤ P_pow := one_le_mul_of_one_le_of_one_le hD_pow_ge1 hN_pow_ge1
  have hr1_ge5 : (5 : ℝ) ≤ ((r_g - 1 : ℕ) : ℝ) := by
    have h5 : 5 ≤ r_g - 1 := by omega
    exact_mod_cast h5
  have hlogD_P : Real.log D_K + 1 ≤ A_ε * P_pow := by
    have h1 := log_add_one_le_rpow_of_one_le hDK_ge1 hε2
    have h2 : D_K ^ (ε / 2) ≤ D_K ^ ((r_g : ℝ) + ε) :=
      Real.rpow_le_rpow_of_exponent_le hDK_ge1 (by linarith [Nat.cast_nonneg (α := ℝ) r_g])
    have h3 : D_K ^ (ε / 2) ≤ P_pow :=
      h2.trans (le_mul_of_one_le_right (by positivity) hN_pow_ge1)
    exact h1.trans (mul_le_mul_of_nonneg_left h3 hA_ε_pos.le)
  have hlogN_P : Real.log N_S + 1 ≤ A_ε * P_pow := by
    have h1 := log_add_one_le_rpow_of_one_le hNS_ge1 hε2
    have h2 : N_S ^ (ε / 2) ≤ N_S ^ (((r_g - 1 : ℕ) : ℝ) + ε) :=
      Real.rpow_le_rpow_of_exponent_le hNS_ge1 (by linarith)
    have h3 : N_S ^ (ε / 2) ≤ P_pow :=
      h2.trans (le_mul_of_one_le_left (by positivity) hD_pow_ge1)
    exact h1.trans (mul_le_mul_of_nonneg_left h3 hA_ε_pos.le)
  have hHcr_P : H_cr ≤ C_cr * P_pow := by
    dsimp only [H_cr, P_pow]
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC_cr_pos.le
    exact mul_le_mul
      (Real.rpow_le_rpow_of_exponent_le hDK_ge1 (by linarith))
      (Real.rpow_le_rpow_of_exponent_le hNS_ge1 (by linarith))
      (by positivity) (by positivity)
  have hlogN_Hcr_P : (Real.log N_S + 1) * H_cr ≤ (A_ε * C_cr) * P_pow := by
    have h1 := log_add_one_le_rpow_of_one_le hNS_ge1 hε2
    have hmul := mul_le_mul_of_nonneg_right h1 hH_cr_nn
    refine hmul.trans ?_
    dsimp only [H_cr, P_pow]
    have hN_add :
        N_S ^ (ε / 2) * N_S ^ (((r_g - 1 : ℕ) : ℝ) + ε / 2) =
          N_S ^ (((r_g - 1 : ℕ) : ℝ) + ε) := by
      rw [← Real.rpow_add (zero_lt_one.trans_le hNS_ge1)]
      congr 1; ring
    have hrearr :
        (A_ε * N_S ^ (ε / 2)) *
            (C_cr * D_K ^ ((r_g : ℝ) + ε / 2) * N_S ^ (((r_g - 1 : ℕ) : ℝ) + ε / 2)) =
          (A_ε * C_cr) *
            (D_K ^ ((r_g : ℝ) + ε / 2) *
              (N_S ^ (ε / 2) * N_S ^ (((r_g - 1 : ℕ) : ℝ) + ε / 2))) := by ring
    rw [hrearr, hN_add]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hDK_ge1 (by linarith))
      (by positivity)
  have hE_glob_P : E_glob ≤ (C_glob * (A_ε * (C_cr + 2))) * P_pow := by
    have hinner :
        Real.log D_K + (Real.log N_S + 1) * (H_cr + 1) + 1 ≤
          (A_ε * (C_cr + 2)) * P_pow := by
      linarith [hlogD_P, hlogN_P, hlogN_Hcr_P]
    have hm := mul_le_mul_of_nonneg_left hinner hC_glob_pos.le
    refine hm.trans_eq ?_; ring
  have hred_P : C_red * (Real.log D_K + H_cr + 1) ≤ (C_red * (A_ε + C_cr)) * P_pow := by
    have hinner : Real.log D_K + H_cr + 1 ≤ (A_ε + C_cr) * P_pow := by
      linarith [hlogD_P, hHcr_P]
    have hm := mul_le_mul_of_nonneg_left hinner hC_red_pos.le
    refine hm.trans_eq ?_; ring
  have hBtot_le_Cout : B_tot ≤ C_out * P_pow := by
    have hBsl2_P :
        B_sl2 ≤ (C_glob * (A_ε * (C_cr + 2)) + C_red * (A_ε + C_cr)) * P_pow := by
      dsimp only [B_sl2]; linarith [hE_glob_P, hred_P]
    have hmul_n1 :=
      mul_le_mul_of_nonneg_left hBsl2_P (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)
    have hln1 : 0 ≤ Real.log ((n : ℝ) + 1) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have htail_P :
        (((n : ℝ) + 1) * (n : ℝ) + 1) * Real.log ((n : ℝ) + 1) ≤
          ((((n : ℝ) + 1) * (n : ℝ) + 1) * Real.log ((n : ℝ) + 1) + 1) * P_pow := by
      have hnn : 0 ≤ (((n : ℝ) + 1) * (n : ℝ) + 1) * Real.log ((n : ℝ) + 1) := by positivity
      nlinarith [hP_pow_ge1]
    dsimp only [B_tot, C_out]
    linarith [hmul_n1, htail_P]
  have hCout_rw :
      C_out * P_pow =
        C_out * |(NumberField.discr K : ℝ)| ^ ((r_g : ℝ) + ε) *
          (∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^
            (((r_g - 1 : ℕ) : ℝ) + ε) := by
    dsimp only [P_pow, D_K, N_S]; ring
  have hall_bound :
      ∀ i : ℕ,
        max (max (absoluteLogHeight ((chg_tot • W).P.coeff i))
            (absoluteLogHeight ((chg_tot • W).Q.coeff i)))
          W.logMinDiscr ≤
        C_out * |(NumberField.discr K : ℝ)| ^ ((r_g : ℝ) + ε) *
          (∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^
            (((r_g - 1 : ℕ) : ℝ) + ε) := by
    intro i
    rw [← hCout_rw, hW'_eq]
    refine max_le (max_le ?_ ?_) (hlogMin_le_Btot.trans hBtot_le_Cout)
    · exact (hW'_P_le_Btot i).trans hBtot_le_Cout
    · rw [hW'_Q, Polynomial.coeff_zero, absoluteLogHeight_zero]
      exact (mul_nonneg hC_out_pos.le (zero_le_one.trans hP_pow_ge1))
  have htot_int : (chg_tot • W).IsGlobalIntegral := by rwa [hW'_eq]
  have htot_deg : (chg_tot • W).completedBinaryForm.natDegree = 2 * g + 2 := by
    rw [hW'_eq]; exact hW'_comp_deg
  generalize chg_tot = chg_final at htot_int htot_deg hall_bound
  exact ⟨chg_final, htot_int, htot_deg, hall_bound⟩

end TruthMines.GeneralHyperellipticShafarevichAndBinaryForms
