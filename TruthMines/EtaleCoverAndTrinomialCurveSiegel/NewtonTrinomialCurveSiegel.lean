/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TruthMines.EtaleCoverAndTrinomialCurveSiegel.ChevalleyWeilEtaleCoverSiegel

/-!
# Sub-Exponential Effective Siegel Theorems for Newton-Polygon Trinomial Algebraic Curves

Grechuk, Grechuk, and Wilcox (*J. Number Theory* 253, 2023, pp. 214–227) classified when integer
solutions `(x, y) ∈ ℤ²` to trinomial algebraic curve equations `x^n + a x^r y^s + b y^m = 0` can be
effectively decided, and Corvaja, Lombardo, and Zannier (`arXiv:2411.17930v2`, Dec 28, 2024,
Theorem 1.14, pp. 8–9) extended qualitative Baker-type decidability of `S`-integral points
`(x, y) ∈ 𝓞_{K, S}²` to arbitrary number fields `K` in the Kummer–Belyi regimes determined by
`Δ = |n m - r m - s n| > 0`, including the one-punctured genus-2 Masser–Zannier quartic family
`y⁴ + a x y + b x³ = 0` (`Δ = 5`, §1.2.1). Neither paper provides explicit sub-exponential height
bounds in the Siegel logarithmic conductor `r_K(S)`, and fixed-Kummer Selmer reductions depend
non-constructively on the class group `Cl(𝓞_K)` and unit group `𝓞_Kˣ`.

Building directly on `ChevalleyWeilEtaleCoverSiegel` (`locally_etale_unramified_and_discr_bound`,
`chevalley_weil_etale_cover_multipunctured_siegel_subexponential`, and
`isLocallyEtaleOutside_of_nth_root_divisible`), this module establishes class-number-free,
regulator-free sub-exponential effective Siegel theorems across both Kummer–Belyi regimes:

1. **Class-Number-Free Kummer-Étale Belyi Descent (`kummer_etale_belyi_two_poles_subexponential`,
   `kummer_etale_belyi_one_pole_subexponential`)**:
   Bounds `max (h_K(U)) (h_K(V))` on `U + V = 1` whenever `(U, V)` are `(S ∪ T₀)`-integral with
   `(q_U, q_V)`-divisible valuations outside `T₀` — requiring only `2 ≤ q_V` when `U` is an
   `(S ∪ T₀)`-unit (two-pole-branch regime, including `q_V = 2` with `q_U = 1`), and
   `2 ≤ q_U, 2 ≤ q_V, 5 ≤ q_U + q_V` when `U, V` are merely `(S ∪ T₀)`-integral (one-pole-branch
   regime) — via 1-step and 2-step point-dependent Kummer-étale extensions with zero class-group or
   fundamental-unit enumeration.
2. **General & Normalized Trinomial Curve Siegel Theorems
   (`trinomial_curve_sunit_torus_siegel_subexponential`,
   `corvaja_lombardo_zannier_trinomial_one_pole_siegel_subexponential`,
   `corvaja_lombardo_zannier_trinomial_two_poles_siegel_subexponential`)**:
   Establishes unconditional sub-exponential bounds for `S`-unit torus points `(x, y) ∈ (𝓞_{K, S}ˣ)²`
   across all non-degenerate trinomials (`Δ ≠ 0`, contrasting with Remark 1.5 of
   Corvaja–Lombardo–Zannier `arXiv:2411.17930v2`), and combines universal Cramer-adjugate valuation
   divisibility with a 4-region Newton-polygon ultrametric minimum-tie pivot analysis eliminating
   non-`S` poles for true `S`-integral points `(x, y) ∈ 𝓞_{K, S}²`, instantiated to:
   - Masser–Zannier one-punctured genus-2 quartics `y⁴ + a x y + b x³ = 0` (`q_U = q_V = 5`),
   - Smooth plane non-hyperelliptic genus-3 Klein quartics `x³ y + a y³ + b x = 0` (`q_U = q_V = 7`),
   - Two-pole-branch genus-2 degree-9 curves `x⁷ + a x⁵ y⁴ + b y⁹ = 0` (`q_U = 1`, `q_V = 5`).
-/

set_option autoImplicit false

namespace TruthMines.EtaleCoverAndTrinomialCurveSiegel

open scoped Classical Finset BigOperators NumberField nonZeroDivisors Polynomial
open NumberField Polynomial
open TruthMines.NumberFieldSubexponentialAbc
open TruthMines.UniformAbcAndHyperbolicSiegelSubexponential

/-! ## Section 1: Class-Number-Free Kummer-Étale Belyi Descent on `U + V = 1` -/

private lemma exists_nth_root_etale_extension.{u}
    {K : Type u} [Field K] [NumberField K]
    {N : ℕ} (hN : 1 ≤ N) {T₀ : Finset (FinitePlace K)}
    (hT_N : ∀ v : FinitePlace K, v ∉ T₀ → v (N : K) = 1)
    {γ : K} (hdiv : IsDivisibleOutside N T₀ γ) :
    ∃ (L : Type u) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (η : L),
      Module.finrank K L ≤ N ∧
      IsLocallyEtaleOutside K L T₀ ∧
      η ^ N = algebraMap K L γ := by
  let Ω : Type u := AlgebraicClosure K
  let P_γ : Polynomial Ω := X ^ N - Polynomial.C (algebraMap K Ω γ)
  have hdeg_P : P_γ.degree ≠ 0 := by
    dsimp only [P_γ]
    rw [Polynomial.degree_X_pow_sub_C (by omega : 0 < N)]
    exact Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨η₀, hη₀_root⟩ := IsAlgClosed.exists_root P_γ hdeg_P
  have hη₀_pow : η₀ ^ N = algebraMap K Ω γ := by
    dsimp only [P_γ] at hη₀_root
    rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, sub_eq_zero] at hη₀_root
    exact hη₀_root
  let L_field : IntermediateField K Ω := IntermediateField.adjoin K ({η₀} : Set Ω)
  let L : Type u := ↥L_field
  let η : L := ⟨η₀, IntermediateField.mem_adjoin_simple_self K η₀⟩
  have hη_pow : η ^ N = algebraMap K L γ := by
    ext; exact hη₀_pow
  have hη₀_int : IsIntegral K η₀ := by
    refine ⟨X ^ N - Polynomial.C γ, Polynomial.monic_X_pow_sub_C γ (by omega), ?_⟩
    simp [hη₀_pow]
  have : FiniteDimensional K L := IntermediateField.adjoin.finiteDimensional hη₀_int
  have : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  have : FiniteDimensional ℚ L := Module.Finite.trans K L
  let instNFL : NumberField L := {}
  have hdeg_L : Module.finrank K L ≤ N := by
    have hfr := IntermediateField.adjoin.finrank hη₀_int
    have hdvd : minpoly K η₀ ∣ (X ^ N - Polynomial.C γ) :=
      minpoly.dvd K η₀ (by simp [hη₀_pow])
    have hle := Polynomial.natDegree_le_of_dvd hdvd
      (Polynomial.monic_X_pow_sub_C γ (by omega)).ne_zero
    rw [Polynomial.natDegree_X_pow_sub_C] at hle
    exact hfr.trans_le hle
  have hgen_η : Algebra.adjoin K ({η} : Set L) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hsub : L_field.toSubalgebra = Algebra.adjoin K ({η₀} : Set Ω) :=
      IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hη₀_int.isAlgebraic
    have hz_mem : (z : Ω) ∈ Algebra.adjoin K ({L_field.val η} : Set Ω) := by
      change (z : Ω) ∈ Algebra.adjoin K ({η₀} : Set Ω)
      rw [← hsub]; exact z.2
    rw [← AlgHom.map_adjoin_singleton] at hz_mem
    obtain ⟨w, hw_mem, hw_eq⟩ := hz_mem
    have hzw : w = z := L_field.val.injective hw_eq
    rwa [← hzw]
  have het_L : IsLocallyEtaleOutside K L T₀ :=
    isLocallyEtaleOutside_of_nth_root_divisible hN hT_N hdiv hη_pow hgen_η
  exact ⟨L, inferInstance, instNFL, inferInstance, η, hdeg_L, het_L, hη_pow⟩

private lemma isSIntegral_of_pow_isSIntegral {L : Type*} [Field L] [NumberField L]
    {N : ℕ} (hN : 1 ≤ N) {S : Finset (FinitePlace L)} {η : L}
    (hpow : IsSIntegral S (η ^ N)) :
    IsSIntegral S η := by
  intro w hw
  have h1 : (w η) ^ N ≤ 1 := by rw [← map_pow]; exact hpow w hw
  by_contra hgt
  push Not at hgt
  linarith [one_lt_pow₀ hgt (by omega : N ≠ 0)]

private lemma isDivisibleOutside_baseChange (L : Type*) {K : Type*}
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    {N : ℕ} {T₀ : Finset (FinitePlace K)} {γ : K}
    (hdiv : IsDivisibleOutside N T₀ γ) :
    IsDivisibleOutside N (liftFinitePlaceSet L T₀) (algebraMap K L γ) := by
  have hγL : algebraMap K L γ ≠ 0 := (map_ne_zero (algebraMap K L)).mpr hdiv.1
  refine ⟨hγL, fun w hw => ?_⟩
  have hv : restrictFinitePlace K w ∉ T₀ :=
    fun h => hw ((mem_liftFinitePlaceSet_iff T₀ w).mpr h)
  obtain ⟨k, hk⟩ := hdiv.2 (restrictFinitePlace K w) hv
  let v := restrictFinitePlace K w
  have hv_id : v.maximalIdeal.asIdeal = w.maximalIdeal.asIdeal.under (𝓞 K) := by
    dsimp only [v, restrictFinitePlace]
    exact congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal
      (FinitePlace.equivHeightOneSpectrum.apply_symm_apply _)
  let p_K : Ideal (𝓞 K) := v.maximalIdeal.asIdeal
  have : p_K.IsPrime := v.maximalIdeal.isPrime
  have : w.maximalIdeal.asIdeal.LiesOver p_K := ⟨hv_id⟩
  let e_w : ℕ := w.maximalIdeal.asIdeal.ramificationIdx (𝓞 K)
  let f_w : ℕ := w.maximalIdeal.asIdeal.inertiaDeg (𝓞 K)
  have hf_pos : 0 < f_w := w.maximalIdeal.asIdeal.inertiaDeg_pos (𝓞 K)
  have hnorm_pow :
      (Ideal.absNorm p_K : ℝ) ^ f_w = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
    exact_mod_cast Ideal.absNorm_pow_inertiaDeg p_K w.maximalIdeal.asIdeal
  have hw_eq := finitePlace_algebraMap_eq_pow_restrict (K := K) w γ
  change w (algebraMap K L γ) = (v γ) ^ (e_w * f_w) at hw_eq
  rw [finitePlace_eq_absNorm_zpow_neg_ordPlace w hγL,
    finitePlace_eq_absNorm_zpow_neg_ordPlace v hdiv.1, ← hnorm_pow,
    ← zpow_natCast ((Ideal.absNorm p_K : ℝ)) f_w, ← zpow_mul,
    ← zpow_natCast _ (e_w * f_w), ← zpow_mul] at hw_eq
  have hgt : (1 : ℝ) < (Ideal.absNorm p_K : ℝ) := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
  have hexp_eq := (zpow_right_inj₀ (zero_lt_one.trans hgt) hgt.ne').mp hw_eq
  have hf_int_ne : (f_w : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hf_pos.ne'
  have hord_eq : ordPlace w (algebraMap K L γ) = (e_w : ℤ) * ordPlace v γ := by
    apply mul_left_cancel₀ hf_int_ne
    push_cast at hexp_eq
    linarith
  rw [hord_eq, hk]
  exact ⟨(e_w : ℤ) * k, by ring⟩

private lemma kummer_etale_belyi_two_poles_q2.{u}
    {K : Type u} [Field K] [NumberField K] (T₀ : Finset (FinitePlace K)) :
    ∃ (C₀ C₁ : ℝ), 0 < C₀ ∧ 0 < C₁ ∧
      ∀ (S : Finset (FinitePlace K)) (U V : K),
        U + V = 1 →
        IsSUnit (S ∪ T₀) U →
        IsDivisibleOutside 2 T₀ V →
        let W₀ := max (siegelLogConductor S) 16
        max (absoluteLogHeight U) (absoluteLogHeight V) ≤
          C₀ * Real.exp (C₁ * subexpPsi W₀) := by
  have h2_ne : (2 : K) ≠ 0 := by norm_num
  let T₁ : Finset (FinitePlace K) := T₀ ∪ sUnitSupport (2 : K) h2_ne
  have hT₁_2 : ∀ v : FinitePlace K, v ∉ T₁ → v ((2 : ℕ) : K) = 1 := by
    intro v hv
    by_contra hne
    have hne' : v (2 : K) ≠ 1 := by simpa using hne
    exact hv (Finset.mem_union_right _ ((mem_sUnitSupport_iff h2_ne v).mpr hne'))
  have hT₀_sub : T₀ ⊆ T₁ := Finset.subset_union_left
  let n_K : ℝ := (Module.finrank ℚ K : ℝ)
  have hnK_pos : 0 < n_K := finrank_rat_cast_pos K
  let d_max : ℕ := 2 * Module.finrank ℚ K
  obtain ⟨C_abc, hCabc_eq, hCabc_pos⟩ :
      ∃ c : ℝ, c = uniformAbcConst d_max ∧ 0 < c := ⟨_, rfl, uniformAbcConst_pos d_max⟩
  obtain ⟨D_max, hD_max_eq, hD_max_ge1⟩ :
      ∃ D : ℝ,
        D = |(NumberField.discr K : ℝ)| ^ 2 *
          (∏ v ∈ T₁, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ ((2 * Module.finrank ℚ K) ^ 3) ∧
          1 ≤ D := by
    refine ⟨_, rfl, ?_⟩
    have hd1 : (1 : ℝ) ≤ |(NumberField.discr K : ℝ)| := by
      have h1 : (1 : ℤ) ≤ |NumberField.discr K| := Int.one_le_abs (NumberField.discr_ne_zero K)
      rw [← Int.cast_abs]; exact_mod_cast h1
    have hp1 : (1 : ℝ) ≤ ∏ v ∈ T₁, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
      have hp_nat : 1 ≤ ∏ v ∈ T₁, Ideal.absNorm v.maximalIdeal.asIdeal :=
        Finset.one_le_prod fun v _ =>
          (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le
      exact_mod_cast hp_nat
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hd1) (one_le_pow₀ hp1)
  let B₁ : ℝ := n_K * siegelLogConductor T₁
  have hB₁_nn : 0 ≤ B₁ := mul_nonneg hnK_pos.le (siegelLogConductor_nonneg T₁)
  let M_aff : ℝ := (n_K + B₁ + 1) * (2 * (n_K + B₁ + 1) + 1)
  have hMaff_pos : 0 < M_aff := by dsimp only [M_aff]; nlinarith only [hnK_pos, hB₁_nn]
  let C₀ : ℝ := 1 + 4 * (d_max : ℝ) * (6 + 2 * D_max ^ C_abc)
  let C₁ : ℝ := C_abc * M_aff
  have hC₀_pos : 0 < C₀ := by
    have hd_pos : 0 < (d_max : ℝ) := by dsimp only [d_max]; push_cast; linarith
    have hDp : 0 < D_max ^ C_abc := Real.rpow_pos_of_pos (zero_lt_one.trans_le hD_max_ge1) _
    dsimp only [C₀]; nlinarith
  have hC₁_pos : 0 < C₁ := mul_pos hCabc_pos hMaff_pos
  refine ⟨C₀, C₁, hC₀_pos, hC₁_pos, fun S U V hUV hU_unit hV_div => ?_⟩
  intro W₀
  have hV_div1 : IsDivisibleOutside 2 T₁ V :=
    ⟨hV_div.1, fun v hv => hV_div.2 v fun h => hv (hT₀_sub h)⟩
  obtain ⟨L, _, _, _, η, hdeg_L, het_L, hη_sq⟩ :=
    exists_nth_root_etale_extension (by norm_num : 1 ≤ 2) hT₁_2 hV_div1
  have : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  have hd_L_le : Module.finrank ℚ L ≤ d_max := by
    rw [← Module.finrank_mul_finrank ℚ K L, mul_comm]
    exact Nat.mul_le_mul_right _ hdeg_L
  have hdiscr_L : |(NumberField.discr L : ℝ)| ≤ D_max := by
    rw [hD_max_eq]
    exact (locally_etale_unramified_and_discr_bound (by norm_num : 1 ≤ 2) T₁ hdeg_L het_L).2
  let S_K' : Finset (FinitePlace K) := S ∪ T₁
  let S_L' : Finset (FinitePlace L) := liftFinitePlaceSet L S_K'
  have hU_unit' : IsSUnit S_K' U :=
    hU_unit.mono (Finset.union_subset_union_right hT₀_sub)
  have hV_eq : V = 1 - U := by linear_combination hUV
  have hη_int : IsSIntegral S_L' η := by
    refine isSIntegral_of_pow_isSIntegral (by norm_num : 1 ≤ 2) ?_
    rw [hη_sq, hV_eq]
    exact ((IsSIntegral.one S_K').sub hU_unit'.isSIntegral).baseChange L
  have hprod_η : (1 - η) * (1 + η) = algebraMap K L U := by
    have : (1 - η) * (1 + η) = 1 - η ^ 2 := by ring
    rw [this, hη_sq, hV_eq, map_sub, map_one]
    ring
  have h1m_unit : IsSUnit S_L' (1 - η) :=
    (IsSUnit.of_mul_isSUnit ((IsSIntegral.one S_L').sub hη_int)
      ((IsSIntegral.one S_L').add hη_int) (by rw [hprod_η]; exact hU_unit'.baseChange L)).1
  have h1p_unit : IsSUnit S_L' (1 + η) :=
    (IsSUnit.of_mul_isSUnit ((IsSIntegral.one S_L').sub hη_int)
      ((IsSIntegral.one S_L').add hη_int) (by rw [hprod_η]; exact hU_unit'.baseChange L)).2
  have h2_unit_K : IsSUnit S_K' (2 : K) :=
    (isSUnit_sUnitSupport h2_ne).mono (Finset.subset_union_right.trans Finset.subset_union_right)
  have h2_unit_L : IsSUnit S_L' (2 : L) := by
    have : (2 : L) = algebraMap K L (2 : K) := (map_ofNat (algebraMap K L) 2).symm
    rw [this]; exact h2_unit_K.baseChange L
  let u_L : L := (1 - η) / 2
  have h1_sub_uL : 1 - u_L = (1 + η) / 2 := by dsimp only [u_L]; ring
  have huL_unit : IsSUnit S_L' u_L := h1m_unit.div h2_unit_L
  have h1uL_unit : IsSUnit S_L' (1 - u_L) := by rw [h1_sub_uL]; exact h1p_unit.div h2_unit_L
  have huL_ne1 : u_L ≠ 1 := fun h => h1uL_unit.1 (by rw [h, sub_self])
  have hrad_le : logarithmicRadical u_L ≤ n_K * siegelLogConductor S + B₁ := by
    have h1 := logarithmicRadical_le_siegelLogConductor huL_unit.1 huL_ne1 huL_unit h1uL_unit
    have h2 := siegelLogConductor_liftFinitePlaceSet_le L S_K'
    have h3 := siegelLogConductor_union_le S T₁
    dsimp only [n_K, B₁] at h2 ⊢
    nlinarith only [h1, h2, h3, hnK_pos]
  have hpsi_le : subexpPsi (max (logarithmicRadical u_L) 16) ≤ M_aff * subexpPsi W₀ :=
    subexpPsi_affine_le hnK_pos.le hB₁_nn hrad_le
  have habc := uniform_number_field_abc_discriminant_polynomial d_max hd_L_le huL_unit.1 huL_ne1
  rw [← hCabc_eq] at habc
  have hdiscr_L_ge1 : (1 : ℝ) ≤ |(NumberField.discr L : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |NumberField.discr L| := Int.one_le_abs (NumberField.discr_ne_zero L)
    rw [← Int.cast_abs]; exact_mod_cast h1
  have hnL_ge1 : (1 : ℝ) ≤ (Module.finrank ℚ L : ℝ) := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := L))
  have hDpow :
      |(NumberField.discr L : ℝ)| ^ (C_abc / (Module.finrank ℚ L : ℝ)) ≤ D_max ^ C_abc :=
    (Real.rpow_le_rpow_of_exponent_le hdiscr_L_ge1 (div_le_self hCabc_pos.le hnL_ge1)).trans
      (Real.rpow_le_rpow (by positivity) hdiscr_L hCabc_pos.le)
  have hexp_le :
      Real.exp (C_abc * subexpPsi (max (logarithmicRadical u_L) 16)) ≤
        Real.exp (C₁ * subexpPsi W₀) := by
    refine Real.exp_le_exp.mpr ?_
    have := mul_le_mul_of_nonneg_left hpsi_le hCabc_pos.le
    dsimp only [C₁]; linarith
  have huL_ht : absoluteLogHeight u_L ≤ D_max ^ C_abc * Real.exp (C₁ * subexpPsi W₀) :=
    habc.trans (mul_le_mul hDpow hexp_le (Real.exp_nonneg _)
      (Real.rpow_nonneg (zero_le_one.trans hD_max_ge1) _))
  have hη_eq : η = 1 - 2 * u_L := by dsimp only [u_L]; ring
  have h2_ht_L : absoluteLogHeight (2 : L) ≤ Real.log 2 := by
    simpa using absoluteLogHeight_natCast_le (K := L) 2
  have hlog2_le : Real.log 2 ≤ 1 := by
    have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    exact (Real.log_le_iff_le_exp (by norm_num)).mpr this
  have hη_ht : absoluteLogHeight η ≤ 3 + D_max ^ C_abc * Real.exp (C₁ * subexpPsi W₀) := by
    rw [hη_eq, sub_eq_add_neg]
    have h1 := absoluteLogHeight_add_le (1 : L) (-(2 * u_L))
    rw [absoluteLogHeight_one, absoluteLogHeight_neg] at h1
    have h2 := absoluteLogHeight_mul_le (2 : L) u_L
    linarith
  have hexp_ge1 : 1 ≤ Real.exp (C₁ * subexpPsi W₀) := by
    have hpsi2 := subexpPsi_ge_2 (le_max_right (siegelLogConductor S) 16)
    exact Real.one_le_exp (mul_nonneg hC₁_pos.le (by linarith))
  have hd_nn : (0 : ℝ) ≤ (d_max : ℝ) := Nat.cast_nonneg d_max
  have hDp_nn : 0 ≤ D_max ^ C_abc := Real.rpow_nonneg (zero_le_one.trans hD_max_ge1) _
  have hV_ht :
      absoluteLogHeight V ≤
        2 * (d_max : ℝ) * (6 + 2 * D_max ^ C_abc) * Real.exp (C₁ * subexpPsi W₀) := by
    have hVL := absoluteLogHeight_le_baseChange (L := L) V
    rw [← hη_sq, absoluteLogHeight_pow] at hVL
    have hdL_cast : (Module.finrank ℚ L : ℝ) ≤ (d_max : ℝ) := by exact_mod_cast hd_L_le
    have hη2_nn : 0 ≤ ((2 : ℕ) : ℝ) * absoluteLogHeight η :=
      mul_nonneg (Nat.cast_nonneg _) (absoluteLogHeight_nonneg η)
    have hstep1 :
        absoluteLogHeight V ≤ 2 * (d_max : ℝ) * (((2 : ℕ) : ℝ) * absoluteLogHeight η) := by
      nlinarith only [hVL, hdL_cast, hη2_nn]
    have hstep2 :
        ((2 : ℕ) : ℝ) * absoluteLogHeight η ≤
          (6 + 2 * D_max ^ C_abc) * Real.exp (C₁ * subexpPsi W₀) := by
      push_cast
      nlinarith only [hη_ht, hexp_ge1]
    calc
      absoluteLogHeight V
        ≤ 2 * (d_max : ℝ) * ((6 + 2 * D_max ^ C_abc) * Real.exp (C₁ * subexpPsi W₀)) :=
          hstep1.trans (mul_le_mul_of_nonneg_left hstep2 (by positivity))
      _ = 2 * (d_max : ℝ) * (6 + 2 * D_max ^ C_abc) * Real.exp (C₁ * subexpPsi W₀) := by ring
  have hU_ht : absoluteLogHeight U ≤ 1 + absoluteLogHeight V := by
    have hU_eq : U = 1 + (-V) := by linear_combination hUV
    rw [hU_eq]
    have h1 := absoluteLogHeight_add_le (1 : K) (-V)
    rw [absoluteLogHeight_one, absoluteLogHeight_neg] at h1
    linarith [hlog2_le]
  have hexp_nn : 0 ≤ Real.exp (C₁ * subexpPsi W₀) := Real.exp_nonneg _
  have hcoeff_le : 1 + 2 * (d_max : ℝ) * (6 + 2 * D_max ^ C_abc) ≤ C₀ := by
    dsimp only [C₀]; nlinarith only [hd_nn, hDp_nn]
  refine max_le ?_ ?_
  · calc
      absoluteLogHeight U
        ≤ (1 + 2 * (d_max : ℝ) * (6 + 2 * D_max ^ C_abc)) * Real.exp (C₁ * subexpPsi W₀) := by
            nlinarith only [hU_ht, hV_ht, hexp_ge1]
      _ ≤ C₀ * Real.exp (C₁ * subexpPsi W₀) :=
            mul_le_mul_of_nonneg_right hcoeff_le hexp_nn
  · calc
      absoluteLogHeight V
        ≤ (1 + 2 * (d_max : ℝ) * (6 + 2 * D_max ^ C_abc)) * Real.exp (C₁ * subexpPsi W₀) := by
            nlinarith only [hV_ht, hexp_nn]
      _ ≤ C₀ * Real.exp (C₁ * subexpPsi W₀) :=
            mul_le_mul_of_nonneg_right hcoeff_le hexp_nn

/-- **Two-Pole-Branch Class-Number-Free Kummer-Étale Belyi Theorem**:
For any algebraic number field `K`, any exponent `q_V ≥ 2`, and any fixed finite set of bad places
`T₀ : Finset (FinitePlace K)`, there exist explicit positive constants `C₀, C₁ > 0` (depending only
on `K`, `q_V`, and `T₀`, with **zero** class-number or regulator dependence) such that for every
finite set `S : Finset (FinitePlace K)` and every pair `(U, V) ∈ K × K` satisfying `U + V = 1`,
`IsSUnit (S ∪ T₀) U`, and `IsDivisibleOutside q_V T₀ V`,
`max (absoluteLogHeight U) (absoluteLogHeight V) ≤ C₀ * exp (C₁ * subexpPsi (max (siegelLogConductor S) 16))`. -/
theorem kummer_etale_belyi_two_poles_subexponential.{u}
    {K : Type u} [Field K] [NumberField K]
    {q_V : ℕ} (hqV : 2 ≤ q_V) (T₀ : Finset (FinitePlace K)) :
    ∃ (C₀ C₁ : ℝ), 0 < C₀ ∧ 0 < C₁ ∧
      ∀ (S : Finset (FinitePlace K)) (U V : K),
        U + V = 1 →
        IsSUnit (S ∪ T₀) U →
        IsDivisibleOutside q_V T₀ V →
        let W₀ := max (siegelLogConductor S) 16
        max (absoluteLogHeight U) (absoluteLogHeight V) ≤
          C₀ * Real.exp (C₁ * subexpPsi W₀) := by
  rcases eq_or_lt_of_le hqV with rfl | hqV_gt2
  · exact kummer_etale_belyi_two_poles_q2 T₀
  · -- Case `3 ≤ q_V`: `q_V`-Kummer-étale cover `η^{q_V} = V = 1 - U` + `P_pun(X) = X^{q_V} - 1`
    have hqV_ne : (q_V : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    let T₁ : Finset (FinitePlace K) := T₀ ∪ sUnitSupport (q_V : K) hqV_ne
    have hT₁_qV : ∀ v : FinitePlace K, v ∉ T₁ → v (q_V : K) = 1 := by
      intro v hv
      by_contra hne
      exact hv (Finset.mem_union_right _ ((mem_sUnitSupport_iff hqV_ne v).mpr hne))
    have hT₀_sub : T₀ ⊆ T₁ := Finset.subset_union_left
    have hqV_3 : 3 ≤ q_V := by omega
    let P_pun : K[X] := X ^ q_V - 1
    have hP_mon_sep := X_pow_sub_one_monic_and_separable (M := K) (N := q_V) (by omega)
    have hP_deg : P_pun.natDegree = q_V :=
      Polynomial.natDegree_X_pow_sub_C (n := q_V) (r := (1 : K))
    obtain ⟨B₀, B₁, hB₀_pos, hB₁_pos, hcw⟩ :=
      chevalley_weil_etale_cover_multipunctured_siegel_subexponential
        (K := K) (m := q_V) (by omega) T₁ P_pun hP_mon_sep.2 (by rw [hP_deg]; exact hqV_3)
    let M_aff : ℝ := (1 + siegelLogConductor T₁ + 1) * (2 * (1 + siegelLogConductor T₁ + 1) + 1)
    have hMaff_pos : 0 < M_aff := by
      have := siegelLogConductor_nonneg T₁
      dsimp only [M_aff]; nlinarith
    let C₀ : ℝ := 1 + 2 * ((q_V : ℝ) * (Module.finrank ℚ K : ℝ)) * ((q_V : ℝ) * B₀)
    let C₁ : ℝ := B₁ * M_aff
    have hC₀_pos : 0 < C₀ := by
      have hq_pos : (0 : ℝ) < (q_V : ℝ) := by exact_mod_cast (by omega : 0 < q_V)
      have hn_pos : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := finrank_rat_cast_pos K
      dsimp only [C₀]; positivity
    have hC₁_pos : 0 < C₁ := mul_pos hB₁_pos hMaff_pos
    refine ⟨C₀, C₁, hC₀_pos, hC₁_pos, fun S U V hUV hU_unit hV_div => ?_⟩
    intro W₀
    have hV_div1 : IsDivisibleOutside q_V T₁ V :=
      ⟨hV_div.1, fun v hv => hV_div.2 v fun h => hv (hT₀_sub h)⟩
    obtain ⟨L, _, _, _, η, hdeg_L, het_L, hη_pow⟩ :=
      exists_nth_root_etale_extension (by omega : 1 ≤ q_V) hT₁_qV hV_div1
    have : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
    let S_K' : Finset (FinitePlace K) := S ∪ T₁
    let S_L' : Finset (FinitePlace L) := liftFinitePlaceSet L S_K'
    have hU_unit' : IsSUnit S_K' U :=
      hU_unit.mono (Finset.union_subset_union_right hT₀_sub)
    have hV_eq : V = 1 - U := by linear_combination hUV
    have hη_int : IsSIntegral S_L' η := by
      refine isSIntegral_of_pow_isSIntegral (by omega : 1 ≤ q_V) ?_
      rw [hη_pow, hV_eq]
      exact ((IsSIntegral.one S_K').sub hU_unit'.isSIntegral).baseChange L
    have hP_eval_unit : IsSUnit S_L' ((P_pun.map (algebraMap K L)).eval η) := by
      have hev : (P_pun.map (algebraMap K L)).eval η = -(algebraMap K L U) := by
        dsimp only [P_pun]
        rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
          Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
          hη_pow, hV_eq, map_sub, map_one]
        ring
      rw [hev]
      exact (hU_unit'.baseChange L).neg
    have hη_ht := hcw S_K' L hdeg_L het_L η hη_int hP_eval_unit
    have hcond_SK : siegelLogConductor S_K' ≤ 1 * siegelLogConductor S + siegelLogConductor T₁ := by
      have := siegelLogConductor_union_le S T₁; linarith
    have hpsi_SK : subexpPsi (max (siegelLogConductor S_K') 16) ≤ M_aff * subexpPsi W₀ :=
      subexpPsi_affine_le zero_le_one (siegelLogConductor_nonneg T₁) hcond_SK
    have hexp_le :
        Real.exp (B₁ * subexpPsi (max (siegelLogConductor S_K') 16)) ≤
          Real.exp (C₁ * subexpPsi W₀) := by
      refine Real.exp_le_exp.mpr ?_
      have := mul_le_mul_of_nonneg_left hpsi_SK hB₁_pos.le
      dsimp only [C₁]; linarith
    have hη_ht' : absoluteLogHeight η ≤ B₀ * Real.exp (C₁ * subexpPsi W₀) :=
      hη_ht.trans (mul_le_mul_of_nonneg_left hexp_le hB₀_pos.le)
    have hVL := absoluteLogHeight_le_baseChange (L := L) V
    rw [← hη_pow, absoluteLogHeight_pow] at hVL
    have hnL_le : (Module.finrank ℚ L : ℝ) ≤ (q_V : ℝ) * (Module.finrank ℚ K : ℝ) := by
      have hnat : Module.finrank ℚ L ≤ q_V * Module.finrank ℚ K := by
        rw [← Module.finrank_mul_finrank ℚ K L, mul_comm]
        exact Nat.mul_le_mul_right _ hdeg_L
      exact_mod_cast hnat
    have hV_ht :
        absoluteLogHeight V ≤
          2 * ((q_V : ℝ) * (Module.finrank ℚ K : ℝ)) * ((q_V : ℝ) * B₀) *
            Real.exp (C₁ * subexpPsi W₀) := by
      calc
        absoluteLogHeight V
          ≤ 2 * (Module.finrank ℚ L : ℝ) * ((q_V : ℝ) * absoluteLogHeight η) := hVL
        _ ≤ 2 * ((q_V : ℝ) * (Module.finrank ℚ K : ℝ)) * ((q_V : ℝ) * absoluteLogHeight η) := by
            have hqη_nn : 0 ≤ (q_V : ℝ) * absoluteLogHeight η :=
              mul_nonneg (Nat.cast_nonneg _) (absoluteLogHeight_nonneg _)
            nlinarith
        _ ≤ 2 * ((q_V : ℝ) * (Module.finrank ℚ K : ℝ)) *
              ((q_V : ℝ) * (B₀ * Real.exp (C₁ * subexpPsi W₀))) := by
            refine mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hη_ht' (Nat.cast_nonneg _)) ?_
            positivity
        _ = 2 * ((q_V : ℝ) * (Module.finrank ℚ K : ℝ)) * ((q_V : ℝ) * B₀) *
              Real.exp (C₁ * subexpPsi W₀) := by ring
    have hexp_ge1 : 1 ≤ Real.exp (C₁ * subexpPsi W₀) := by
      have hpsi2 := subexpPsi_ge_2 (le_max_right (siegelLogConductor S) 16)
      exact Real.one_le_exp (mul_nonneg hC₁_pos.le (by linarith))
    have hlog2_le : Real.log 2 ≤ 1 := by
      have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      exact (Real.log_le_iff_le_exp (by norm_num)).mpr this
    have hU_ht : absoluteLogHeight U ≤ 1 + absoluteLogHeight V := by
      have hU_eq : U = 1 + (-V) := by linear_combination hUV
      rw [hU_eq]
      have h1 := absoluteLogHeight_add_le (1 : K) (-V)
      rw [absoluteLogHeight_one, absoluteLogHeight_neg] at h1
      linarith
    have hprod_pos : 0 < 2 * ((q_V : ℝ) * (Module.finrank ℚ K : ℝ)) * ((q_V : ℝ) * B₀) := by
      have hq_pos : (0 : ℝ) < (q_V : ℝ) := by exact_mod_cast (by omega : 0 < q_V)
      have hn_pos : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := finrank_rat_cast_pos K
      positivity
    refine max_le ?_ ?_
    · calc
        absoluteLogHeight U
          ≤ 1 * Real.exp (C₁ * subexpPsi W₀) +
              2 * ((q_V : ℝ) * (Module.finrank ℚ K : ℝ)) * ((q_V : ℝ) * B₀) *
                Real.exp (C₁ * subexpPsi W₀) := by nlinarith
        _ ≤ C₀ * Real.exp (C₁ * subexpPsi W₀) := by
              dsimp only [C₀]; nlinarith [Real.exp_nonneg (C₁ * subexpPsi W₀)]
    · calc
        absoluteLogHeight V
          ≤ 2 * ((q_V : ℝ) * (Module.finrank ℚ K : ℝ)) * ((q_V : ℝ) * B₀) *
              Real.exp (C₁ * subexpPsi W₀) := hV_ht
        _ ≤ C₀ * Real.exp (C₁ * subexpPsi W₀) := by
              dsimp only [C₀]; nlinarith [Real.exp_nonneg (C₁ * subexpPsi W₀)]


private lemma X_pow_add_one_monic_and_separable {M : Type*} [Field M] [CharZero M]
    {N : ℕ} (hN : 1 ≤ N) :
    (X ^ N + 1 : M[X]).Monic ∧ (X ^ N + 1 : M[X]).Separable := by
  have hmon : (X ^ N + 1 : M[X]).Monic := by
    have heq : (X ^ N + 1 : M[X]) = X ^ N - Polynomial.C (-1 : M) := by simp [sub_neg_eq_add]
    rw [heq]
    exact Polynomial.monic_X_pow_sub_C (-1 : M) (by omega)
  refine ⟨hmon, ?_⟩
  have hN_ne : (N : M) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hderiv : (X ^ N + 1 : M[X]).derivative = Polynomial.C (N : M) * X ^ (N - 1) := by
    rw [Polynomial.derivative_add, Polynomial.derivative_X_pow, Polynomial.derivative_one, add_zero]
  refine ⟨1, -Polynomial.C ((N : M)⁻¹) * X, ?_⟩
  rw [hderiv, one_mul]
  have hmul :
      (-Polynomial.C ((N : M)⁻¹) * X) * (Polynomial.C (N : M) * X ^ (N - 1)) = -(X ^ N) := by
    have hsub : 1 + (N - 1) = N := by omega
    calc
      (-Polynomial.C ((N : M)⁻¹) * X) * (Polynomial.C (N : M) * X ^ (N - 1))
        = -(Polynomial.C ((N : M)⁻¹ * (N : M)) * (X ^ 1 * X ^ (N - 1))) := by
            rw [map_mul, pow_one]; ring
      _ = -(X ^ N) := by
            rw [inv_mul_cancel₀ hN_ne, map_one, one_mul, ← pow_add, hsub]
  rw [hmul]
  ring

private lemma exists_kummer_belyi_cyclotomic_base.{u}
    {K : Type u} [Field K] [NumberField K]
    {q_U q_V : ℕ} (hqU : 3 ≤ q_U) (hqV : 2 ≤ q_V)
    (T₀ : Finset (FinitePlace K)) :
    ∃ (K₀ : Type u) (_ : Field K₀) (_ : NumberField K₀) (_ : Algebra K K₀)
      (T₁ : Finset (FinitePlace K₀)) (R_V : Finset K₀) (ζ ω₁ ω₂ ω₃ : K₀),
      liftFinitePlaceSet K₀ T₀ ⊆ T₁ ∧
      (∀ v₁ : FinitePlace K₀, v₁ ∉ T₁ → v₁ (q_V : K₀) = 1 ∧ v₁ (q_U : K₀) = 1) ∧
      (1 : K₀) ∈ R_V ∧ ζ ∈ R_V ∧ ζ ≠ 1 ∧
      (∀ r ∈ R_V, r ^ q_V = 1) ∧
      (∀ r ∈ R_V, ∀ v₁ : FinitePlace K₀, v₁ r = 1) ∧
      (∀ r₁ ∈ R_V, ∀ r₂ ∈ R_V, r₁ ≠ r₂ → IsSUnit T₁ (r₁ - r₂)) ∧
      (∀ (M : Type u) [Field M] [NumberField M] [Algebra K₀ M] (x : M),
        x ^ q_V - 1 = ∏ r ∈ R_V, (x - algebraMap K₀ M r)) ∧
      ω₁ ^ q_U = -1 ∧ ω₂ ^ q_U = -1 ∧ ω₃ ^ q_U = -1 ∧
      ω₁ ≠ ω₂ ∧ ω₂ ≠ ω₃ ∧ ω₃ ≠ ω₁ ∧
      (∀ v₁ : FinitePlace K₀, v₁ ω₁ = 1 ∧ v₁ ω₂ = 1 ∧ v₁ ω₃ = 1) ∧
      IsSUnit T₁ (ω₁ - ω₂) ∧ IsSUnit T₁ (ω₂ - ω₃) ∧ IsSUnit T₁ (ω₃ - ω₁) := by
  let P_cyc : K[X] := (X ^ q_V - 1) * (X ^ q_U + 1)
  let K₀ : Type u := P_cyc.SplittingField
  have : CharZero K₀ := charZero_of_ringHom (algebraMap K K₀)
  have : IsScalarTower ℚ K K₀ := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  have : FiniteDimensional ℚ K₀ := Module.Finite.trans K K₀
  let instNFK₀ : NumberField K₀ := {}
  let φ₀ : K →+* K₀ := algebraMap K K₀
  have hsp_cyc : (P_cyc.map φ₀).Splits := Polynomial.SplittingField.splits P_cyc
  have hmap_cyc : P_cyc.map φ₀ = (X ^ q_V - 1 : K₀[X]) * (X ^ q_U + 1 : K₀[X]) := by
    dsimp only [P_cyc]; simp
  have hmon_V := X_pow_sub_one_monic_and_separable (M := K₀) (N := q_V) (by omega)
  have hmon_U := X_pow_add_one_monic_and_separable (M := K₀) (N := q_U) (by omega)
  have hcyc_ne : P_cyc.map φ₀ ≠ 0 := by
    rw [hmap_cyc]; exact mul_ne_zero hmon_V.1.ne_zero hmon_U.1.ne_zero
  have hsp_V : (X ^ q_V - 1 : K₀[X]).Splits :=
    hsp_cyc.of_dvd hcyc_ne (by rw [hmap_cyc]; exact dvd_mul_right _ _)
  have hsp_U : (X ^ q_U + 1 : K₀[X]).Splits :=
    hsp_cyc.of_dvd hcyc_ne (by rw [hmap_cyc]; exact dvd_mul_left _ _)
  have hnodup_V : (X ^ q_V - 1 : K₀[X]).roots.Nodup := Polynomial.nodup_roots hmon_V.2
  have hnodup_U : (X ^ q_U + 1 : K₀[X]).roots.Nodup := Polynomial.nodup_roots hmon_U.2
  let R_V : Finset K₀ := (X ^ q_V - 1 : K₀[X]).roots.toFinset
  let R_U : Finset K₀ := (X ^ q_U + 1 : K₀[X]).roots.toFinset
  have hdeg_V : (X ^ q_V - 1 : K₀[X]).natDegree = q_V :=
    Polynomial.natDegree_X_pow_sub_C (n := q_V) (r := (1 : K₀))
  have hdeg_U : (X ^ q_U + 1 : K₀[X]).natDegree = q_U := by
    have heq : (X ^ q_U + 1 : K₀[X]) = X ^ q_U - Polynomial.C (-1 : K₀) := by
      simp [sub_neg_eq_add]
    rw [heq]; exact Polynomial.natDegree_X_pow_sub_C (n := q_U) (r := (-1 : K₀))
  have hcard_V : R_V.card = q_V := by
    rw [multiset_toFinset_card_of_nodup hnodup_V, ← hsp_V.natDegree_eq_card_roots, hdeg_V]
  have hcard_U : R_U.card = q_U := by
    rw [multiset_toFinset_card_of_nodup hnodup_U, ← hsp_U.natDegree_eq_card_roots, hdeg_U]
  have h1_mem : (1 : K₀) ∈ R_V := by
    dsimp only [R_V]
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hmon_V.1.ne_zero]
    simp
  have hzeta_ex : ∃ ζ ∈ R_V.erase 1, True := by
    have hpos : 0 < (R_V.erase 1).card := by
      rw [Finset.card_erase_of_mem h1_mem, hcard_V]; omega
    obtain ⟨ζ, hζ⟩ := Finset.card_pos.mp hpos
    exact ⟨ζ, hζ, trivial⟩
  obtain ⟨ζ, hζ_er, _⟩ := hzeta_ex
  have hζ_mem : ζ ∈ R_V := Finset.mem_of_mem_erase hζ_er
  have hζ_ne1 : ζ ≠ 1 := (Finset.mem_erase.mp hζ_er).1
  have hpow_V : ∀ r ∈ R_V, r ^ q_V = 1 := by
    intro r hr
    dsimp only [R_V] at hr
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hmon_V.1.ne_zero] at hr
    simp only [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one, sub_eq_zero] at hr
    exact hr
  have hv_RV : ∀ r ∈ R_V, ∀ v₁ : FinitePlace K₀, v₁ r = 1 := by
    intro r hr v₁
    have hp : (v₁ r) ^ q_V = 1 := by rw [← map_pow, hpow_V r hr, map_one]
    exact (pow_eq_one_iff_of_nonneg (apply_nonneg v₁ r) (by omega : q_V ≠ 0)).mp hp
  obtain ⟨T_U3, hTU3_sub, hTU3_card⟩ :=
    Finset.le_card_iff_exists_subset_card.mp (by omega : 3 ≤ R_U.card)
  obtain ⟨ω₁, ω₂, ω₃, hω12, hω13, hω23, hTU3_eq⟩ := Finset.card_eq_three.mp hTU3_card
  have hω_pow : ∀ ω ∈ R_U, ω ^ q_U = -1 := by
    intro ω hω
    dsimp only [R_U] at hω
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hmon_U.1.ne_zero] at hω
    simp only [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one] at hω
    linear_combination hω
  have hω₁_U : ω₁ ∈ R_U := hTU3_sub (by rw [hTU3_eq]; simp)
  have hω₂_U : ω₂ ∈ R_U := hTU3_sub (by rw [hTU3_eq]; simp)
  have hω₃_U : ω₃ ∈ R_U := hTU3_sub (by rw [hTU3_eq]; simp)
  have hv_ω : ∀ v₁ : FinitePlace K₀, v₁ ω₁ = 1 ∧ v₁ ω₂ = 1 ∧ v₁ ω₃ = 1 := by
    intro v₁
    have hnorm1 : ∀ ω ∈ R_U, v₁ ω = 1 := by
      intro ω hω
      have hp : (v₁ ω) ^ q_U = 1 := by
        rw [← map_pow, hω_pow ω hω, map_neg_eq_map, map_one]
      exact (pow_eq_one_iff_of_nonneg (apply_nonneg v₁ ω) (by omega : q_U ≠ 0)).mp hp
    exact ⟨hnorm1 ω₁ hω₁_U, hnorm1 ω₂ hω₂_U, hnorm1 ω₃ hω₃_U⟩
  have hqV_ne : (q_V : K₀) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hqU_ne : (q_U : K₀) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let S_diff_V : Finset (FinitePlace K₀) :=
    R_V.biUnion fun r₁ => (R_V.erase r₁).biUnion fun r₂ =>
      if h : r₁ - r₂ ≠ 0 then sUnitSupport (r₁ - r₂) h else ∅
  let S_diff_U : Finset (FinitePlace K₀) :=
    sUnitSupport (ω₁ - ω₂) (sub_ne_zero.mpr hω12) ∪
      (sUnitSupport (ω₂ - ω₃) (sub_ne_zero.mpr hω23) ∪
        sUnitSupport (ω₃ - ω₁) (sub_ne_zero.mpr hω13.symm))
  let T₁ : Finset (FinitePlace K₀) :=
    liftFinitePlaceSet K₀ T₀ ∪
      (sUnitSupport (q_V : K₀) hqV_ne ∪ sUnitSupport (q_U : K₀) hqU_ne) ∪
      (S_diff_V ∪ S_diff_U)
  have hT₀_sub : liftFinitePlaceSet K₀ T₀ ⊆ T₁ :=
    Finset.subset_union_left.trans Finset.subset_union_left
  have hT₁_q : ∀ v₁ : FinitePlace K₀, v₁ ∉ T₁ → v₁ (q_V : K₀) = 1 ∧ v₁ (q_U : K₀) = 1 := by
    intro v₁ hv₁
    constructor
    · by_contra hne
      exact hv₁ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_union_left _ ((mem_sUnitSupport_iff hqV_ne v₁).mpr hne))))
    · by_contra hne
      exact hv₁ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_union_right _ ((mem_sUnitSupport_iff hqU_ne v₁).mpr hne))))
  have hRV_diff_unit : ∀ r₁ ∈ R_V, ∀ r₂ ∈ R_V, r₁ ≠ r₂ → IsSUnit T₁ (r₁ - r₂) := by
    intro r₁ hr₁ r₂ hr₂ hne
    have hsub_ne : r₁ - r₂ ≠ 0 := sub_ne_zero.mpr hne
    refine (isSUnit_sUnitSupport hsub_ne).mono fun v₁ hv₁ => Finset.mem_union_right _
      (Finset.mem_union_left _ ?_)
    refine Finset.mem_biUnion.mpr ⟨r₁, hr₁, Finset.mem_biUnion.mpr
      ⟨r₂, Finset.mem_erase.mpr ⟨hne.symm, hr₂⟩, ?_⟩⟩
    simp [hsub_ne, hv₁]
  have hfac_V :
      ∀ (M : Type u) [Field M] [NumberField M] [Algebra K₀ M] (x : M),
        x ^ q_V - 1 = ∏ r ∈ R_V, (x - algebraMap K₀ M r) := by
    intro M _ _ _ x
    have hPK₀_fac : (X ^ q_V - 1 : K₀[X]) = ∏ r ∈ R_V, (X - Polynomial.C r) := by
      apply Polynomial.funext
      intro y
      have hev := hsp_V.eval_eq_prod_roots_of_monic hmon_V.1 y
      rw [hev, multiset_map_prod_eq_finset_prod hnodup_V, Polynomial.eval_prod]
      dsimp only [R_V]
      refine Finset.prod_congr rfl fun r _ => by simp
    have hmap := congrArg (fun P : K₀[X] => (P.map (algebraMap K₀ M)).eval x) hPK₀_fac
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
      Polynomial.map_prod, Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_prod, Polynomial.eval_C] at hmap
    exact hmap
  have hω12_unit : IsSUnit T₁ (ω₁ - ω₂) :=
    (isSUnit_sUnitSupport (sub_ne_zero.mpr hω12)).mono
      (Finset.subset_union_left.trans (Finset.subset_union_right.trans Finset.subset_union_right))
  have hω23_unit : IsSUnit T₁ (ω₂ - ω₃) :=
    (isSUnit_sUnitSupport (sub_ne_zero.mpr hω23)).mono
      ((Finset.subset_union_left.trans Finset.subset_union_right).trans
        (Finset.subset_union_right.trans Finset.subset_union_right))
  have hω31_unit : IsSUnit T₁ (ω₃ - ω₁) :=
    (isSUnit_sUnitSupport (sub_ne_zero.mpr hω13.symm)).mono
      ((Finset.subset_union_right.trans Finset.subset_union_right).trans
        (Finset.subset_union_right.trans Finset.subset_union_right))
  exact ⟨K₀, inferInstance, instNFK₀, inferInstance, T₁, R_V, ζ, ω₁, ω₂, ω₃,
    hT₀_sub, hT₁_q, h1_mem, hζ_mem, hζ_ne1, hpow_V, hv_RV, hRV_diff_unit, hfac_V,
    hω_pow ω₁ hω₁_U, hω_pow ω₂ hω₂_U, hω_pow ω₃ hω₃_U,
    hω12, hω23, hω13.symm, hv_ω, hω12_unit, hω23_unit, hω31_unit⟩

private lemma finitePlace_sub_eq_left_of_gt {M : Type*} [Field M] [NumberField M]
    (w : FinitePlace M) {x y : M} (hgt : w y < w x) :
    w (x - y) = w x := by
  have hle : w (x - y) ≤ w x := by
    rw [sub_eq_add_neg]
    refine (FinitePlace.add_le w x (-y)).trans ?_
    rw [map_neg_eq_map]
    exact max_le le_rfl hgt.le
  have hge : w x ≤ w (x - y) := by
    have h1 : w x ≤ max (w (x - y)) (w y) := by
      have hsum : x = (x - y) + y := by ring
      conv_lhs => rw [hsum]
      exact FinitePlace.add_le w (x - y) y
    rcases le_max_iff.mp h1 with h | h
    · exact h
    · linarith
  linarith

private lemma ordPlace_eq_of_apply_eq {M : Type*} [Field M] [NumberField M]
    (w : FinitePlace M) {x y : M} (hx : x ≠ 0) (hy : y ≠ 0) (heq : w x = w y) :
    ordPlace w x = ordPlace w y := by
  rw [finitePlace_eq_absNorm_zpow_neg_ordPlace w hx,
    finitePlace_eq_absNorm_zpow_neg_ordPlace w hy] at heq
  have hgt : (1 : ℝ) < (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  have hneg := (zpow_right_inj₀ (zero_lt_one.trans hgt) hgt.ne').mp heq
  linarith

private lemma ordPlace_eq_zero_of_apply_eq_one {M : Type*} [Field M] [NumberField M]
    (w : FinitePlace M) {x : M} (hw1 : w x = 1) :
    ordPlace w x = 0 := by
  have hx : x ≠ 0 := fun h0 => by rw [h0, map_zero] at hw1; norm_num at hw1
  have h1 : ordPlace w (1 : M) = 0 := by
    have heq := finitePlace_eq_absNorm_zpow_neg_ordPlace w (one_ne_zero : (1 : M) ≠ 0)
    rw [map_one] at heq
    have hgt : (1 : ℝ) < (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
      exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
    have h0 : ((Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)) ^ (0 : ℤ) =
        ((Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)) ^ (-ordPlace w (1 : M)) := by
      simpa using heq
    have hinj := (zpow_right_inj₀ (zero_lt_one.trans hgt) hgt.ne').mp h0
    linarith
  rw [← h1]
  exact ordPlace_eq_of_apply_eq w hx one_ne_zero (by rw [hw1, map_one])

private lemma ordPlace_div_eq_sub {M : Type*} [Field M] [NumberField M]
    (w : FinitePlace M) {x y : M} (hx : x ≠ 0) (hy : y ≠ 0) :
    ordPlace w (x / y) = ordPlace w x - ordPlace w y := by
  have hxy : x / y ≠ 0 := div_ne_zero hx hy
  have hN_gt : (1 : ℝ) < (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  have hN_ne : (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ≠ 0 := (zero_lt_one.trans hN_gt).ne'
  have h1 := finitePlace_eq_absNorm_zpow_neg_ordPlace w hxy
  rw [map_div₀, finitePlace_eq_absNorm_zpow_neg_ordPlace w hx,
    finitePlace_eq_absNorm_zpow_neg_ordPlace w hy, ← zpow_sub₀ hN_ne] at h1
  have hinj := (zpow_right_inj₀ (zero_lt_one.trans hN_gt) hN_gt.ne').mp h1
  linarith

private lemma step1_beta_ratio_divisible_outside.{u}
    {K₀ L₁ : Type u} [Field K₀] [NumberField K₀] [Field L₁] [NumberField L₁] [Algebra K₀ L₁]
    {q_U q_V : ℕ} {T₁ : Finset (FinitePlace K₀)} {R_V : Finset K₀} {ζ : K₀}
    (h1_RV : (1 : K₀) ∈ R_V) (hζ_RV : ζ ∈ R_V)
    (hpow_V : ∀ r ∈ R_V, r ^ q_V = 1)
    (hv_RV : ∀ r ∈ R_V, ∀ v₁ : FinitePlace K₀, v₁ r = 1)
    (hRV_diff_unit : ∀ r₁ ∈ R_V, ∀ r₂ ∈ R_V, r₁ ≠ r₂ → IsSUnit T₁ (r₁ - r₂))
    (hfac_V : ∀ x : L₁, x ^ q_V - 1 = ∏ r ∈ R_V, (x - algebraMap K₀ L₁ r))
    {U₀ V₀ : K₀} (hUV₀ : U₀ + V₀ = 1) (hU₀_div : IsDivisibleOutside q_U T₁ U₀)
    {β : L₁} (hβ_pow : β ^ q_V = algebraMap K₀ L₁ V₀) :
    1 - β ≠ 0 ∧
      IsDivisibleOutside q_U (liftFinitePlaceSet L₁ T₁)
        ((β - algebraMap K₀ L₁ ζ) / (1 - β)) := by
  let φ₁ : K₀ →+* L₁ := algebraMap K₀ L₁
  have hU₀L_div : IsDivisibleOutside q_U (liftFinitePlaceSet L₁ T₁) (φ₁ U₀) :=
    isDivisibleOutside_baseChange L₁ hU₀_div
  have hβ_ne_r : ∀ r ∈ R_V, β - φ₁ r ≠ 0 := by
    intro r hr h0
    have hβ_eq : β = φ₁ r := sub_eq_zero.mp h0
    have hV1 : φ₁ V₀ = 1 := by
      rw [← hβ_pow, hβ_eq, ← map_pow, hpow_V r hr, map_one]
    have hU0 : φ₁ U₀ = 0 := by
      have : φ₁ U₀ + φ₁ V₀ = 1 := by rw [← map_add, hUV₀, map_one]
      rw [hV1] at this; linear_combination this
    exact hU₀L_div.1 hU0
  have h1_sub_ne : 1 - β ≠ 0 := by
    intro h0
    have : β - φ₁ 1 = 0 := by rw [map_one]; linear_combination -h0
    exact hβ_ne_r 1 h1_RV this
  have hratio_ne : (β - φ₁ ζ) / (1 - β) ≠ 0 :=
    div_ne_zero (hβ_ne_r ζ hζ_RV) h1_sub_ne
  refine ⟨h1_sub_ne, hratio_ne, fun w₁ hw₁ => ?_⟩
  have hv₁_not : restrictFinitePlace K₀ w₁ ∉ T₁ :=
    fun h => hw₁ ((mem_liftFinitePlaceSet_iff T₁ w₁).mpr h)
  have hw₁_r : ∀ r ∈ R_V, w₁ (φ₁ r) = 1 := by
    intro r hr
    exact (finitePlace_algebraMap_eq_one_iff w₁ r).mpr (hv_RV r hr _)
  by_cases hgt : 1 < w₁ β
  · have hnum : w₁ (β - φ₁ ζ) = w₁ β := by
      refine finitePlace_sub_eq_left_of_gt w₁ ?_
      rw [hw₁_r ζ hζ_RV]; exact hgt
    have hden : w₁ (1 - β) = w₁ β := by
      have hneg : 1 - β = -(β - φ₁ 1) := by rw [map_one]; ring
      rw [hneg, map_neg_eq_map]
      refine finitePlace_sub_eq_left_of_gt w₁ ?_
      rw [hw₁_r 1 h1_RV]; exact hgt
    have hw_div1 : w₁ ((β - φ₁ ζ) / (1 - β)) = 1 := by
      have hwβ_ne : w₁ β ≠ 0 := by linarith
      rw [map_div₀, hnum, hden, div_self hwβ_ne]
    exact ⟨0, by rw [ordPlace_eq_zero_of_apply_eq_one w₁ hw_div1, mul_zero]⟩
  · push Not at hgt
    have hfac_ord : ∀ r₀ ∈ R_V, ∃ k : ℤ, ordPlace w₁ (β - φ₁ r₀) = (q_U : ℤ) * k := by
      intro r₀ hr₀
      have hle1 : ∀ r ∈ R_V, w₁ (β - φ₁ r) ≤ 1 := by
        intro r hr
        rw [sub_eq_add_neg]
        refine (FinitePlace.add_le w₁ β (-φ₁ r)).trans ?_
        rw [map_neg_eq_map, hw₁_r r hr]
        exact max_le hgt le_rfl
      rcases lt_or_eq_of_le (hle1 r₀ hr₀) with hlt0 | heq1
      · have hother_one : ∀ r ∈ R_V.erase r₀, w₁ (β - φ₁ r) = 1 := by
          intro r hr
          have hr_mem : r ∈ R_V := Finset.mem_of_mem_erase hr
          have hr_ne : r ≠ r₀ := (Finset.mem_erase.mp hr).1
          have hdiff_u : w₁ (φ₁ (r₀ - r)) = 1 :=
            ((hRV_diff_unit r₀ hr₀ r hr_mem hr_ne.symm).baseChange L₁).2 w₁ hw₁
          have hrel : (β - φ₁ r) - (β - φ₁ r₀) = φ₁ (r₀ - r) := by rw [map_sub]; ring
          by_contra hne1
          have hlt_r : w₁ (β - φ₁ r) < 1 := lt_of_le_of_ne (hle1 r hr_mem) hne1
          have hlt_diff : w₁ ((β - φ₁ r) - (β - φ₁ r₀)) < 1 := by
            rw [sub_eq_add_neg]
            refine (FinitePlace.add_le w₁ _ _).trans_lt ?_
            rw [map_neg_eq_map]
            exact max_lt hlt_r hlt0
          rw [hrel, hdiff_u] at hlt_diff
          linarith
        have hprod_w : w₁ (∏ r ∈ R_V, (β - φ₁ r)) = w₁ (β - φ₁ r₀) := by
          rw [← Finset.mul_prod_erase R_V _ hr₀, map_mul, map_prod]
          have hp1 : (∏ x ∈ R_V.erase r₀, w₁ (β - φ₁ x)) = 1 :=
            Finset.prod_eq_one fun r hr => hother_one r hr
          rw [hp1, mul_one]
        have hprod_eq : ∏ r ∈ R_V, (β - φ₁ r) = -(φ₁ U₀) := by
          rw [← hfac_V β, hβ_pow]
          have : φ₁ U₀ + φ₁ V₀ = 1 := by rw [← map_add, hUV₀, map_one]
          linear_combination this
        rw [hprod_eq, map_neg_eq_map] at hprod_w
        rw [ordPlace_eq_of_apply_eq w₁ (hβ_ne_r r₀ hr₀) hU₀L_div.1 hprod_w.symm]
        exact hU₀L_div.2 w₁ hw₁
      · exact ⟨0, by rw [ordPlace_eq_zero_of_apply_eq_one w₁ heq1, mul_zero]⟩
    obtain ⟨k₁, hk₁⟩ := hfac_ord ζ hζ_RV
    obtain ⟨k₂, hk₂⟩ := hfac_ord 1 h1_RV
    have h1_ord : ordPlace w₁ (1 - β) = ordPlace w₁ (β - φ₁ 1) := by
      have hneg : 1 - β = -(β - φ₁ 1) := by rw [map_one]; ring
      exact ordPlace_eq_of_apply_eq w₁ h1_sub_ne (hβ_ne_r 1 h1_RV)
        (by rw [hneg, map_neg_eq_map])
    rw [ordPlace_div_eq_sub w₁ (hβ_ne_r ζ hζ_RV) h1_sub_ne, h1_ord, hk₁, hk₂]
    exact ⟨k₁ - k₂, by ring⟩

private lemma sub_mul_geom_sum_eq_pow_sub_pow {R : Type*} [CommRing R] (n : ℕ) (x y : R) :
    (x - y) * (∑ j ∈ Finset.range n, x ^ j * y ^ (n - 1 - j)) = x ^ n - y ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.add_sub_cancel, pow_zero, one_mul, Nat.sub_zero]
    have hsum_eq :
        (∑ k ∈ Finset.range m, x ^ (k + 1) * y ^ (m - (k + 1))) =
          x * ∑ k ∈ Finset.range m, x ^ k * y ^ (m - 1 - k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hsub : m - (k + 1) = m - 1 - k := by omega
      rw [hsub, pow_succ]; ring
    rw [hsum_eq]
    calc
      (x - y) * (x * (∑ k ∈ Finset.range m, x ^ k * y ^ (m - 1 - k)) + y ^ m)
        = x * ((x - y) * ∑ k ∈ Finset.range m, x ^ k * y ^ (m - 1 - k)) + (x - y) * y ^ m := by
            ring
      _ = x * (x ^ m - y ^ m) + (x - y) * y ^ m := by rw [ih]
      _ = x ^ (m + 1) - y ^ (m + 1) := by rw [pow_succ, pow_succ]; ring

private lemma absoluteLogHeight_eq_zero_of_pow_eq_pm_one {M : Type*} [Field M] [NumberField M]
    {N : ℕ} (hN : 1 ≤ N) {z : M} (hz : z ^ N = 1 ∨ z ^ N = -1) :
    absoluteLogHeight z = 0 := by
  have h2N_pos : (0 : ℝ) < ((2 * N : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * N)
  have hpow : z ^ (2 * N) = 1 := by
    rw [mul_comm, pow_mul]
    rcases hz with h1 | hm1
    · rw [h1, one_pow]
    · rw [hm1]; norm_num
  have hht := absoluteLogHeight_pow z (2 * N)
  rw [hpow, absoluteLogHeight_one] at hht
  nlinarith [hht, h2N_pos]

private lemma prod_absNorm_liftFinitePlaceSet_le (L : Type*) {K : Type*}
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    {m : ℕ} (hdeg : Module.finrank K L ≤ m) (T : Finset (FinitePlace K)) :
    (∏ w ∈ liftFinitePlaceSet L T, (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)) ≤
      (∏ v ∈ T, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ (m * Module.finrank ℚ K) := by
  have : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  have hcond := siegelLogConductor_liftFinitePlaceSet_le L T
  dsimp only [siegelLogConductor] at hcond
  have hnK_pos : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := finrank_rat_cast_pos K
  have hnL_pos : (0 : ℝ) < (Module.finrank ℚ L : ℝ) := finrank_rat_cast_pos L
  rw [mul_div_cancel₀ _ hnK_pos.ne', div_le_iff₀ hnL_pos] at hcond
  have hsum_nn : 0 ≤ ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
    Finset.sum_nonneg fun v _ => Real.log_nonneg
      (by exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le)
  have hnL_cast : (Module.finrank ℚ L : ℝ) ≤ ((m * Module.finrank ℚ K : ℕ) : ℝ) := by
    have : Module.finrank ℚ L ≤ m * Module.finrank ℚ K := by
      rw [← Module.finrank_mul_finrank ℚ K L, mul_comm]
      exact Nat.mul_le_mul_right _ hdeg
    exact_mod_cast this
  have hlog_le :
      (∑ w ∈ liftFinitePlaceSet L T, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)) ≤
        ((m * Module.finrank ℚ K : ℕ) : ℝ) *
          (∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) :=
    hcond.trans (mul_le_mul_of_nonneg_left hnL_cast hsum_nn |> fun h => by linarith)
  have hexp_lhs :
      Real.exp (∑ w ∈ liftFinitePlaceSet L T,
          Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)) =
        ∏ w ∈ liftFinitePlaceSet L T, (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun w _ => Real.exp_log ?_
    exact_mod_cast (Nat.zero_lt_of_lt (NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal))
  have hexp_rhs :
      Real.exp (((m * Module.finrank ℚ K : ℕ) : ℝ) *
          (∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ))) =
        (∏ v ∈ T, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ (m * Module.finrank ℚ K) := by
    rw [Real.exp_nat_mul, Real.exp_sum]
    congr 1
    refine Finset.prod_congr rfl fun v _ => Real.exp_log ?_
    exact_mod_cast (Nat.zero_lt_of_lt (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal))
  rw [← hexp_lhs, ← hexp_rhs]
  exact Real.exp_le_exp.mpr hlog_le

private lemma step2_cross_ratio_sunit_and_beta_height.{u}
    {K₀ L₁ L₂ : Type u} [Field K₀] [NumberField K₀]
    [Field L₁] [NumberField L₁] [Algebra K₀ L₁]
    [Field L₂] [NumberField L₂] [Algebra L₁ L₂]
    {q_U : ℕ} (hqU : 3 ≤ q_U)
    {T₁ S_K₀' : Finset (FinitePlace K₀)} (hT₁_sub : T₁ ⊆ S_K₀')
    {ζ ω₁ ω₂ ω₃ : K₀} (hζ_ne1 : ζ ≠ 1) (hζ_v : ∀ v₁ : FinitePlace K₀, v₁ ζ = 1)
    (hζ_pow : ζ ^ 1 = ζ)
    (hω₁_pow : ω₁ ^ q_U = -1) (hω₂_pow : ω₂ ^ q_U = -1) (hω₃_pow : ω₃ ^ q_U = -1)
    (hω12 : ω₁ ≠ ω₂) (hω23 : ω₂ ≠ ω₃) (hω31 : ω₃ ≠ ω₁)
    (hv_ω : ∀ v₁ : FinitePlace K₀, v₁ ω₁ = 1 ∧ v₁ ω₂ = 1 ∧ v₁ ω₃ = 1)
    (hω12_u : IsSUnit T₁ (ω₁ - ω₂)) (hω23_u : IsSUnit T₁ (ω₂ - ω₃))
    (hω31_u : IsSUnit T₁ (ω₃ - ω₁))
    {β : L₁} (h1_sub_β : 1 - β ≠ 0)
    (hβ_int : IsSIntegral (liftFinitePlaceSet L₁ S_K₀') β)
    (h1ζ_u : IsSUnit T₁ (1 - ζ))
    {ξ : L₂} (hξ_pow : ξ ^ q_U = algebraMap L₁ L₂ ((β - algebraMap K₀ L₁ ζ) / (1 - β)))
    (hζ_root : ∃ q_V : ℕ, 1 ≤ q_V ∧ ζ ^ q_V = 1) :
    ∃ Θ : L₂,
      let S_L₂ := liftFinitePlaceSet L₂ (liftFinitePlaceSet L₁ S_K₀')
      Θ ≠ 0 ∧ Θ ≠ 1 ∧
      IsSUnit S_L₂ Θ ∧ IsSUnit S_L₂ (1 - Θ) ∧
      absoluteLogHeight (algebraMap L₁ L₂ β) ≤
        (3 + 5 * (q_U : ℝ)) + (q_U : ℝ) * absoluteLogHeight Θ := by
  let _ := hζ_pow
  let φ₁ : K₀ →+* L₁ := algebraMap K₀ L₁
  let φ₂ : L₁ →+* L₂ := algebraMap L₁ L₂
  let ζ₂ : L₂ := φ₂ (φ₁ ζ)
  let β₂ : L₂ := φ₂ β
  let ϖ₁ : L₂ := φ₂ (φ₁ ω₁)
  let ϖ₂ : L₂ := φ₂ (φ₁ ω₂)
  let ϖ₃ : L₂ := φ₂ (φ₁ ω₃)
  have h1_sub_β₂ : 1 - β₂ ≠ 0 := by
    have : 1 - β₂ = φ₂ (1 - β) := by dsimp only [β₂]; rw [map_sub, map_one]
    rw [this]; exact (map_ne_zero φ₂).mpr h1_sub_β
  have h1_sub_ζ₂ : 1 - ζ₂ ≠ 0 := by
    intro h0
    have h1 : φ₂ (φ₁ (1 - ζ)) = 0 := by rw [map_sub, map_sub, map_one, map_one]; exact h0
    have h2 : φ₁ (1 - ζ) = 0 := (map_eq_zero_iff φ₂ φ₂.injective).mp h1
    have h3 : (1 : K₀) - ζ = 0 := (map_eq_zero_iff φ₁ φ₁.injective).mp h2
    exact hζ_ne1 (sub_eq_zero.mp h3).symm
  have hϖ_pow : ϖ₁ ^ q_U = -1 ∧ ϖ₂ ^ q_U = -1 ∧ ϖ₃ ^ q_U = -1 := by
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [ϖ₁]; rw [← map_pow, ← map_pow, hω₁_pow, map_neg, map_neg, map_one, map_one]
    · dsimp only [ϖ₂]; rw [← map_pow, ← map_pow, hω₂_pow, map_neg, map_neg, map_one, map_one]
    · dsimp only [ϖ₃]; rw [← map_pow, ← map_pow, hω₃_pow, map_neg, map_neg, map_one, map_one]
  have hξ_pow' : ξ ^ q_U = (β₂ - ζ₂) / (1 - β₂) := by
    rw [hξ_pow]; dsimp only [β₂, ζ₂]; rw [map_div₀, map_sub, map_sub, map_one]
  have hξ_add1 : ξ ^ q_U + 1 = (1 - ζ₂) / (1 - β₂) := by
    rw [hξ_pow']; field_simp [h1_sub_β₂]; ring
  have hξ_ne_ϖ : ∀ ϖ : L₂, ϖ ^ q_U = -1 → ξ - ϖ ≠ 0 := by
    intro ϖ hϖ h0
    have hξ_eq : ξ = ϖ := sub_eq_zero.mp h0
    have h0' : (1 - ζ₂) / (1 - β₂) = 0 := by
      rw [← hξ_add1, hξ_eq, hϖ]; ring
    exact (div_ne_zero h1_sub_ζ₂ h1_sub_β₂) h0'
  have hϖ12_ne : ϖ₁ - ϖ₂ ≠ 0 := by
    dsimp only [ϖ₁, ϖ₂]; rw [← map_sub, ← map_sub]
    exact (map_ne_zero φ₂).mpr ((map_ne_zero φ₁).mpr (sub_ne_zero.mpr hω12))
  have hϖ23_ne : ϖ₂ - ϖ₃ ≠ 0 := by
    dsimp only [ϖ₂, ϖ₃]; rw [← map_sub, ← map_sub]
    exact (map_ne_zero φ₂).mpr ((map_ne_zero φ₁).mpr (sub_ne_zero.mpr hω23))
  have hϖ31_ne : ϖ₃ - ϖ₁ ≠ 0 := by
    dsimp only [ϖ₃, ϖ₁]; rw [← map_sub, ← map_sub]
    exact (map_ne_zero φ₂).mpr ((map_ne_zero φ₁).mpr (sub_ne_zero.mpr hω31))
  let Θ : L₂ := -((ϖ₂ - ϖ₃) * (ξ - ϖ₁)) / ((ϖ₁ - ϖ₂) * (ξ - ϖ₃))
  have h1_sub_Θ : 1 - Θ = -((ϖ₃ - ϖ₁) * (ξ - ϖ₂)) / ((ϖ₁ - ϖ₂) * (ξ - ϖ₃)) := by
    dsimp only [Θ]
    have hξ₃_ne : ξ - ϖ₃ ≠ 0 := hξ_ne_ϖ ϖ₃ hϖ_pow.2.2
    field_simp [hϖ12_ne, hξ₃_ne]; ring
  have hΘ_ne0 : Θ ≠ 0 := by
    dsimp only [Θ]
    exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hϖ23_ne (hξ_ne_ϖ ϖ₁ hϖ_pow.1)))
      (mul_ne_zero hϖ12_ne (hξ_ne_ϖ ϖ₃ hϖ_pow.2.2))
  have h1Θ_ne0 : 1 - Θ ≠ 0 := by
    rw [h1_sub_Θ]
    exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hϖ31_ne (hξ_ne_ϖ ϖ₂ hϖ_pow.2.1)))
      (mul_ne_zero hϖ12_ne (hξ_ne_ϖ ϖ₃ hϖ_pow.2.2))
  have hΘ_ne1 : Θ ≠ 1 := fun h => h1Θ_ne0 (by rw [h, sub_self])
  let S_L₁ : Finset (FinitePlace L₁) := liftFinitePlaceSet L₁ S_K₀'
  let S_L₂ : Finset (FinitePlace L₂) := liftFinitePlaceSet L₂ S_L₁
  have hT₁_L₂ : ∀ x : K₀, IsSUnit T₁ x → IsSUnit S_L₂ (φ₂ (φ₁ x)) :=
    fun x hx => ((hx.mono hT₁_sub).baseChange L₁).baseChange L₂
  have hϖ12_su : IsSUnit S_L₂ (ϖ₁ - ϖ₂) := by
    have : ϖ₁ - ϖ₂ = φ₂ (φ₁ (ω₁ - ω₂)) := by simp [ϖ₁, ϖ₂]
    rw [this]; exact hT₁_L₂ _ hω12_u
  have hϖ23_su : IsSUnit S_L₂ (ϖ₂ - ϖ₃) := by
    have : ϖ₂ - ϖ₃ = φ₂ (φ₁ (ω₂ - ω₃)) := by simp [ϖ₂, ϖ₃]
    rw [this]; exact hT₁_L₂ _ hω23_u
  have hϖ31_su : IsSUnit S_L₂ (ϖ₃ - ϖ₁) := by
    have : ϖ₃ - ϖ₁ = φ₂ (φ₁ (ω₃ - ω₁)) := by simp [ϖ₃, ϖ₁]
    rw [this]; exact hT₁_L₂ _ hω31_u
  have h1ζ_su : IsSUnit S_L₂ (1 - ζ₂) := by
    have : 1 - ζ₂ = φ₂ (φ₁ (1 - ζ)) := by simp [ζ₂]
    rw [this]; exact hT₁_L₂ _ h1ζ_u
  have hratio_su :
      ∀ ϖ : L₂, ϖ ^ q_U = -1 → (∀ w₂ : FinitePlace L₂, w₂ ϖ = 1) →
        IsSUnit S_L₂ ((ξ - ϖ) / (ξ - ϖ₃)) := by
    intro ϖ hϖ_p hϖ_n
    refine ⟨div_ne_zero (hξ_ne_ϖ ϖ hϖ_p) (hξ_ne_ϖ ϖ₃ hϖ_pow.2.2), fun w₂ hw₂ => ?_⟩
    have hw₂_β : w₂ β₂ ≤ 1 := (hβ_int.baseChange L₂) w₂ hw₂
    have hw₂_ζ : w₂ ζ₂ = 1 := by
      dsimp only [ζ₂]
      rw [finitePlace_algebraMap_eq_one_iff, finitePlace_algebraMap_eq_one_iff]
      exact hζ_v _
    have hw₂_ϖ₃ : w₂ ϖ₃ = 1 := by
      dsimp only [ϖ₃]
      rw [finitePlace_algebraMap_eq_one_iff, finitePlace_algebraMap_eq_one_iff]
      exact (hv_ω _).2.2
    have hw₂_1β_le : w₂ (1 - β₂) ≤ 1 := by
      rw [sub_eq_add_neg]
      refine (FinitePlace.add_le w₂ 1 (-β₂)).trans ?_
      rw [map_one, map_neg_eq_map]; exact max_le le_rfl hw₂_β
    have hw₂_1ζ : w₂ (1 - ζ₂) = 1 := h1ζ_su.2 w₂ hw₂
    rcases lt_or_eq_of_le hw₂_1β_le with hlt_1β | heq_1β
    · have hw₂_βζ : w₂ (β₂ - ζ₂) = 1 := by
        have hrel : β₂ - ζ₂ = (1 - ζ₂) - (1 - β₂) := by ring
        rw [hrel, finitePlace_sub_eq_left_of_gt w₂ (by rwa [hw₂_1ζ])]
        exact hw₂_1ζ
      have hw₂_ξq : 1 < (w₂ ξ) ^ q_U := by
        rw [← map_pow, hξ_pow', map_div₀, hw₂_βζ]
        have hpos : 0 < w₂ (1 - β₂) :=
          lt_of_le_of_ne (apply_nonneg w₂ _) ((map_ne_zero w₂).mpr h1_sub_β₂).symm
        exact one_lt_div hpos |>.mpr hlt_1β
      have hw₂_ξ : 1 < w₂ ξ := by
        by_contra hle
        push Not at hle
        linarith [pow_le_one₀ (n := q_U) (apply_nonneg w₂ ξ) hle]
      have hn1 : w₂ (ξ - ϖ) = w₂ ξ :=
        finitePlace_sub_eq_left_of_gt w₂ (by rw [hϖ_n w₂]; exact hw₂_ξ)
      have hn2 : w₂ (ξ - ϖ₃) = w₂ ξ :=
        finitePlace_sub_eq_left_of_gt w₂ (by rw [hw₂_ϖ₃]; exact hw₂_ξ)
      rw [map_div₀, hn1, hn2, div_self (by linarith)]
    · have hw₂_βζ_le : w₂ (β₂ - ζ₂) ≤ 1 := by
        rw [sub_eq_add_neg]
        refine (FinitePlace.add_le w₂ β₂ (-ζ₂)).trans ?_
        rw [map_neg_eq_map, hw₂_ζ]; exact max_le hw₂_β le_rfl
      have hw₂_ξ_le : w₂ ξ ≤ 1 := by
        have hp : (w₂ ξ) ^ q_U ≤ 1 := by
          rw [← map_pow, hξ_pow', map_div₀, heq_1β, div_one]; exact hw₂_βζ_le
        by_contra hgt
        push Not at hgt
        linarith [one_lt_pow₀ hgt (by omega : q_U ≠ 0)]
      have hw₂_add1 : w₂ (ξ ^ q_U + 1) = 1 := by
        rw [hξ_add1, map_div₀, hw₂_1ζ, heq_1β, div_one]
      have hfac_norm1 : ∀ α : L₂, α ^ q_U = -1 → w₂ α = 1 → w₂ (ξ - α) = 1 := by
        intro α hα_p hα_n
        have hgeom := sub_mul_geom_sum_eq_pow_sub_pow q_U ξ α
        rw [hα_p, sub_neg_eq_add] at hgeom
        have hle_a : w₂ (ξ - α) ≤ 1 := by
          rw [sub_eq_add_neg]
          refine (FinitePlace.add_le w₂ ξ (-α)).trans ?_
          rw [map_neg_eq_map, hα_n]; exact max_le hw₂_ξ_le le_rfl
        have hle_b : w₂ (∑ j ∈ Finset.range q_U, ξ ^ j * α ^ (q_U - 1 - j)) ≤ 1 := by
          have hrec : ∀ m : ℕ,
              (∀ j < m, w₂ (ξ ^ j * α ^ (q_U - 1 - j)) ≤ 1) →
              w₂ (∑ j ∈ Finset.range m, ξ ^ j * α ^ (q_U - 1 - j)) ≤ 1 := by
            intro m
            induction m with
            | zero => intro _; simp
            | succ k ih =>
              intro hk
              rw [Finset.sum_range_succ]
              refine (FinitePlace.add_le w₂ _ _).trans (max_le ?_ ?_)
              · exact ih fun j hj => hk j (Nat.lt_succ_of_lt hj)
              · exact hk k (Nat.lt_succ_self k)
          refine hrec q_U fun j _ => ?_
          rw [map_mul, map_pow, map_pow, hα_n, one_pow, mul_one]
          exact pow_le_one₀ (apply_nonneg w₂ ξ) hw₂_ξ_le
        have hprod1 : w₂ (ξ - α) * w₂ (∑ j ∈ Finset.range q_U, ξ ^ j * α ^ (q_U - 1 - j)) = 1 := by
          rw [← map_mul, hgeom, hw₂_add1]
        have hmul_le := mul_le_mul_of_nonneg_left hle_b (apply_nonneg w₂ (ξ - α))
        linarith
      rw [map_div₀, hfac_norm1 ϖ hϖ_p (hϖ_n w₂), hfac_norm1 ϖ₃ hϖ_pow.2.2 hw₂_ϖ₃, div_one]
  have hw₂_ϖ₁ : ∀ w₂ : FinitePlace L₂, w₂ ϖ₁ = 1 := by
    intro w₂; dsimp only [ϖ₁]
    rw [finitePlace_algebraMap_eq_one_iff, finitePlace_algebraMap_eq_one_iff]
    exact (hv_ω _).1
  have hw₂_ϖ₂ : ∀ w₂ : FinitePlace L₂, w₂ ϖ₂ = 1 := by
    intro w₂; dsimp only [ϖ₂]
    rw [finitePlace_algebraMap_eq_one_iff, finitePlace_algebraMap_eq_one_iff]
    exact (hv_ω _).2.1
  have hΘ_su : IsSUnit S_L₂ Θ := by
    have hrew : Θ = -((ϖ₂ - ϖ₃) / (ϖ₁ - ϖ₂)) * ((ξ - ϖ₁) / (ξ - ϖ₃)) := by
      dsimp only [Θ]
      field_simp [hϖ12_ne, hξ_ne_ϖ ϖ₃ hϖ_pow.2.2]
    rw [hrew]
    exact ((hϖ23_su.div hϖ12_su).neg).mul (hratio_su ϖ₁ hϖ_pow.1 hw₂_ϖ₁)
  have h1Θ_su : IsSUnit S_L₂ (1 - Θ) := by
    have hrew : 1 - Θ = -((ϖ₃ - ϖ₁) / (ϖ₁ - ϖ₂)) * ((ξ - ϖ₂) / (ξ - ϖ₃)) := by
      rw [h1_sub_Θ]
      field_simp [hϖ12_ne, hξ_ne_ϖ ϖ₃ hϖ_pow.2.2]
    rw [hrew]
    exact ((hϖ31_su.div hϖ12_su).neg).mul (hratio_su ϖ₂ hϖ_pow.2.1 hw₂_ϖ₂)
  -- Height recovery `h(β₂) ≤ (3 + 5 q_U) + q_U h(Θ)` using zero height of roots of unity
  have hlog2_le : Real.log 2 ≤ 1 := by
    have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    exact (Real.log_le_iff_le_exp (by norm_num)).mpr this
  have hht_ϖ1 : absoluteLogHeight ϖ₁ = 0 :=
    absoluteLogHeight_eq_zero_of_pow_eq_pm_one (by omega) (Or.inr hϖ_pow.1)
  have hht_ϖ2 : absoluteLogHeight ϖ₂ = 0 :=
    absoluteLogHeight_eq_zero_of_pow_eq_pm_one (by omega) (Or.inr hϖ_pow.2.1)
  have hht_ϖ3 : absoluteLogHeight ϖ₃ = 0 :=
    absoluteLogHeight_eq_zero_of_pow_eq_pm_one (by omega) (Or.inr hϖ_pow.2.2)
  obtain ⟨q_V₀, hqV₀_pos, hζ_pow_V⟩ := hζ_root
  have hht_ζ2 : absoluteLogHeight ζ₂ = 0 := by
    refine absoluteLogHeight_eq_zero_of_pow_eq_pm_one hqV₀_pos (Or.inl ?_)
    dsimp only [ζ₂]; rw [← map_pow, ← map_pow, hζ_pow_V, map_one, map_one]
  have hsub_le1 : ∀ a b : L₂, absoluteLogHeight a = 0 → absoluteLogHeight b = 0 →
      absoluteLogHeight (a - b) ≤ 1 := by
    intro a b ha hb
    have h1 := absoluteLogHeight_sub_le a b
    linarith
  let ρ : L₂ := (ξ - ϖ₁) / (ξ - ϖ₃)
  have hρ_eq : ρ = -((ϖ₁ - ϖ₂) * (ϖ₂ - ϖ₃)⁻¹) * Θ := by
    dsimp only [ρ, Θ]
    field_simp [hϖ12_ne, hϖ23_ne, hξ_ne_ϖ ϖ₃ hϖ_pow.2.2]
  have hρ_ht : absoluteLogHeight ρ ≤ 2 + absoluteLogHeight Θ := by
    rw [hρ_eq]
    have h1 := absoluteLogHeight_mul_le (-((ϖ₁ - ϖ₂) * (ϖ₂ - ϖ₃)⁻¹)) Θ
    rw [absoluteLogHeight_neg] at h1
    have h2 := absoluteLogHeight_mul_le (ϖ₁ - ϖ₂) ((ϖ₂ - ϖ₃)⁻¹)
    rw [absoluteLogHeight_inv] at h2
    have hd1 := hsub_le1 ϖ₁ ϖ₂ hht_ϖ1 hht_ϖ2
    have hd2 := hsub_le1 ϖ₂ ϖ₃ hht_ϖ2 hht_ϖ3
    linarith
  have h1_sub_ρ_ne : 1 - ρ ≠ 0 := by
    have : 1 - ρ = (ϖ₁ - ϖ₃) / (ξ - ϖ₃) := by
      dsimp only [ρ]
      field_simp [hξ_ne_ϖ ϖ₃ hϖ_pow.2.2]; ring
    rw [this]
    exact div_ne_zero (by intro h; exact hϖ31_ne (by linear_combination -h))
      (hξ_ne_ϖ ϖ₃ hϖ_pow.2.2)
  have hξ_eq : ξ = ϖ₃ + (ϖ₁ - ϖ₃) * (1 - ρ)⁻¹ := by
    have h1ρ : 1 - ρ = (ϖ₁ - ϖ₃) / (ξ - ϖ₃) := by
      dsimp only [ρ]; field_simp [hξ_ne_ϖ ϖ₃ hϖ_pow.2.2]; ring
    have hmul : (ϖ₁ - ϖ₃) * (1 - ρ)⁻¹ = ξ - ϖ₃ := by
      rw [← div_eq_mul_inv, div_eq_iff h1_sub_ρ_ne, h1ρ]
      field_simp [hξ_ne_ϖ ϖ₃ hϖ_pow.2.2]
    rw [hmul]; ring
  have hξ_ht : absoluteLogHeight ξ ≤ 5 + absoluteLogHeight Θ := by
    rw [hξ_eq]
    have h1 := absoluteLogHeight_add_le ϖ₃ ((ϖ₁ - ϖ₃) * (1 - ρ)⁻¹)
    have h2 := absoluteLogHeight_mul_le (ϖ₁ - ϖ₃) ((1 - ρ)⁻¹)
    rw [absoluteLogHeight_inv] at h2
    have h3 := absoluteLogHeight_sub_le (1 : L₂) ρ
    rw [absoluteLogHeight_one] at h3
    have hd13 := hsub_le1 ϖ₁ ϖ₃ hht_ϖ1 hht_ϖ3
    linarith
  have h1_add_ξq_ne : 1 + ξ ^ q_U ≠ 0 := by
    rw [add_comm, hξ_add1]
    exact div_ne_zero h1_sub_ζ₂ h1_sub_β₂
  have hβ₂_eq : β₂ = 1 - (1 - ζ₂) * (1 + ξ ^ q_U)⁻¹ := by
    have hmul : (1 - ζ₂) * (1 + ξ ^ q_U)⁻¹ = 1 - β₂ := by
      rw [← div_eq_mul_inv, div_eq_iff h1_add_ξq_ne, add_comm, hξ_add1]
      field_simp [h1_sub_β₂]
    rw [hmul]; ring
  have hβ₂_ht : absoluteLogHeight β₂ ≤ (3 + 5 * (q_U : ℝ)) + (q_U : ℝ) * absoluteLogHeight Θ := by
    rw [hβ₂_eq]
    have h1 := absoluteLogHeight_sub_le (1 : L₂) ((1 - ζ₂) * (1 + ξ ^ q_U)⁻¹)
    rw [absoluteLogHeight_one] at h1
    have h2 := absoluteLogHeight_mul_le (1 - ζ₂) ((1 + ξ ^ q_U)⁻¹)
    rw [absoluteLogHeight_inv] at h2
    have h3 := absoluteLogHeight_add_le (1 : L₂) (ξ ^ q_U)
    rw [absoluteLogHeight_one, absoluteLogHeight_pow] at h3
    have hd_1ζ := hsub_le1 1 ζ₂ absoluteLogHeight_one hht_ζ2
    have hq_mul : (q_U : ℝ) * absoluteLogHeight ξ ≤
        5 * (q_U : ℝ) + (q_U : ℝ) * absoluteLogHeight Θ := by
      have hq_nn : (0 : ℝ) ≤ (q_U : ℝ) := Nat.cast_nonneg q_U
      nlinarith
    linarith
  exact ⟨Θ, hΘ_ne0, hΘ_ne1, hΘ_su, h1Θ_su, hβ₂_ht⟩

private lemma kummer_etale_belyi_one_pole_asymmetric_tower_step.{u}
    {K K₀ : Type u} [Field K] [NumberField K] [Field K₀] [NumberField K₀] [Algebra K K₀]
    {q_U q_V : ℕ} (hqU : 3 ≤ q_U) (hqV : 2 ≤ q_V)
    {T₀ S : Finset (FinitePlace K)}
    {T₁ : Finset (FinitePlace K₀)} {R_V : Finset K₀} {ζ ω₁ ω₂ ω₃ : K₀}
    (hT₀_sub : liftFinitePlaceSet K₀ T₀ ⊆ T₁)
    (hT₁_q : ∀ v₁ : FinitePlace K₀, v₁ ∉ T₁ → v₁ (q_V : K₀) = 1 ∧ v₁ (q_U : K₀) = 1)
    (h1_RV : (1 : K₀) ∈ R_V) (hζ_RV : ζ ∈ R_V) (hζ_ne1 : ζ ≠ 1)
    (hpow_V : ∀ r ∈ R_V, r ^ q_V = 1)
    (hv_RV : ∀ r ∈ R_V, ∀ v₁ : FinitePlace K₀, v₁ r = 1)
    (hRV_diff_unit : ∀ r₁ ∈ R_V, ∀ r₂ ∈ R_V, r₁ ≠ r₂ → IsSUnit T₁ (r₁ - r₂))
    (hfac_V : ∀ (M : Type u) [Field M] [NumberField M] [Algebra K₀ M] (x : M),
      x ^ q_V - 1 = ∏ r ∈ R_V, (x - algebraMap K₀ M r))
    (hω₁_pow : ω₁ ^ q_U = -1) (hω₂_pow : ω₂ ^ q_U = -1) (hω₃_pow : ω₃ ^ q_U = -1)
    (hω12 : ω₁ ≠ ω₂) (hω23 : ω₂ ≠ ω₃) (hω31 : ω₃ ≠ ω₁)
    (hv_ω : ∀ v₁ : FinitePlace K₀, v₁ ω₁ = 1 ∧ v₁ ω₂ = 1 ∧ v₁ ω₃ = 1)
    (hω12_u : IsSUnit T₁ (ω₁ - ω₂)) (hω23_u : IsSUnit T₁ (ω₂ - ω₃))
    (hω31_u : IsSUnit T₁ (ω₃ - ω₁))
    {U V : K} (hUV : U + V = 1)
    (hV_int : IsSIntegral (S ∪ T₀) V)
    (hU_div : IsDivisibleOutside q_U T₀ U) (hV_div : IsDivisibleOutside q_V T₀ V) :
    let d₁ : ℕ := q_V * Module.finrank ℚ K₀
    let d₂ : ℕ := q_U * d₁
    let P_T₁ : ℝ := ∏ v₁ ∈ T₁, (Ideal.absNorm v₁.maximalIdeal.asIdeal : ℝ)
    let D₁ : ℝ := |(NumberField.discr K₀ : ℝ)| ^ q_V * P_T₁ ^ (d₁ ^ 3)
    let D₂ : ℝ := D₁ ^ q_U * (P_T₁ ^ d₁) ^ (d₂ ^ 3)
    ∃ (L₁ L₂ : Type u) (_ : Field L₁) (_ : NumberField L₁) (_ : Algebra K₀ L₁)
      (_ : Field L₂) (_ : NumberField L₂) (_ : Algebra L₁ L₂)
      (β : L₁) (Θ : L₂),
      Module.finrank ℚ L₁ ≤ d₁ ∧
      Module.finrank ℚ L₂ ≤ d₂ ∧
      |(NumberField.discr L₂ : ℝ)| ≤ D₂ ∧
      β ^ q_V = algebraMap K₀ L₁ (algebraMap K K₀ V) ∧
      Θ ≠ 0 ∧ Θ ≠ 1 ∧
      logarithmicRadical Θ ≤
        ((d₁ : ℝ) * (Module.finrank ℚ K₀ : ℝ) * (Module.finrank ℚ K : ℝ)) *
          siegelLogConductor S +
          ((d₁ : ℝ) * (Module.finrank ℚ K₀ : ℝ)) * siegelLogConductor T₁ ∧
      absoluteLogHeight (algebraMap L₁ L₂ β) ≤
        (3 + 5 * (q_U : ℝ)) + (q_U : ℝ) * absoluteLogHeight Θ := by
  have : IsScalarTower ℚ K K₀ := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  let U₀ : K₀ := algebraMap K K₀ U
  let V₀ : K₀ := algebraMap K K₀ V
  have hUV₀ : U₀ + V₀ = 1 := by dsimp only [U₀, V₀]; rw [← map_add, hUV, map_one]
  have hU₀_div : IsDivisibleOutside q_U T₁ U₀ := by
    have h0 := isDivisibleOutside_baseChange K₀ hU_div
    exact ⟨h0.1, fun v₁ hv₁ => h0.2 v₁ fun h => hv₁ (hT₀_sub h)⟩
  have hV₀_div : IsDivisibleOutside q_V T₁ V₀ := by
    have h0 := isDivisibleOutside_baseChange K₀ hV_div
    exact ⟨h0.1, fun v₁ hv₁ => h0.2 v₁ fun h => hv₁ (hT₀_sub h)⟩
  obtain ⟨L₁, instFL₁, instNFL₁, instAlgL₁, β, hdeg_L₁, het_L₁, hβ_pow⟩ :=
    exists_nth_root_etale_extension (by omega : 1 ≤ q_V) (fun v₁ hv₁ => (hT₁_q v₁ hv₁).1) hV₀_div
  have : IsScalarTower ℚ K₀ L₁ := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  let d₁ : ℕ := q_V * Module.finrank ℚ K₀
  have hd₁_le : Module.finrank ℚ L₁ ≤ d₁ := by
    rw [← Module.finrank_mul_finrank ℚ K₀ L₁, mul_comm]
    exact Nat.mul_le_mul_right _ hdeg_L₁
  have hdiscr_L₁ :=
    (locally_etale_unramified_and_discr_bound (by omega : 1 ≤ q_V) T₁ hdeg_L₁ het_L₁).2
  obtain ⟨h1_sub_β, hγ_div⟩ :=
    step1_beta_ratio_divisible_outside h1_RV hζ_RV hpow_V hv_RV hRV_diff_unit (hfac_V L₁)
      hUV₀ hU₀_div hβ_pow
  let T₁_L₁ : Finset (FinitePlace L₁) := liftFinitePlaceSet L₁ T₁
  have hT₁_L₁_qU : ∀ w₁ : FinitePlace L₁, w₁ ∉ T₁_L₁ → w₁ (q_U : L₁) = 1 := by
    intro w₁ hw₁
    have hv₁ : restrictFinitePlace K₀ w₁ ∉ T₁ :=
      fun h => hw₁ ((mem_liftFinitePlaceSet_iff T₁ w₁).mpr h)
    have : (q_U : L₁) = algebraMap K₀ L₁ (q_U : K₀) := by simp
    rw [this, finitePlace_algebraMap_eq_one_iff]
    exact (hT₁_q _ hv₁).2
  obtain ⟨L₂, instFL₂, instNFL₂, instAlgL₂, ξ, hdeg_L₂, het_L₂, hξ_pow⟩ :=
    exists_nth_root_etale_extension (by omega : 1 ≤ q_U) hT₁_L₁_qU hγ_div
  have : IsScalarTower ℚ L₁ L₂ := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  let d₂ : ℕ := q_U * d₁
  have hd₂_le : Module.finrank ℚ L₂ ≤ d₂ := by
    calc
      Module.finrank ℚ L₂ = Module.finrank ℚ L₁ * Module.finrank L₁ L₂ :=
        (Module.finrank_mul_finrank ℚ L₁ L₂).symm
      _ ≤ d₁ * q_U := Nat.mul_le_mul hd₁_le hdeg_L₂
      _ = d₂ := mul_comm _ _
  have hdiscr_L₂_raw :=
    (locally_etale_unramified_and_discr_bound (by omega : 1 ≤ q_U) T₁_L₁ hdeg_L₂ het_L₂).2
  let P_T₁ : ℝ := ∏ v₁ ∈ T₁, (Ideal.absNorm v₁.maximalIdeal.asIdeal : ℝ)
  let D₁ : ℝ := |(NumberField.discr K₀ : ℝ)| ^ q_V * P_T₁ ^ (d₁ ^ 3)
  have hP_T₁_L₁ :
      (∏ w₁ ∈ T₁_L₁, (Ideal.absNorm w₁.maximalIdeal.asIdeal : ℝ)) ≤ P_T₁ ^ d₁ :=
    prod_absNorm_liftFinitePlaceSet_le L₁ hdeg_L₁ T₁
  have hdiscr_L₂ : |(NumberField.discr L₂ : ℝ)| ≤ D₁ ^ q_U * (P_T₁ ^ d₁) ^ (d₂ ^ 3) := by
    have hP_ge1 : (1 : ℝ) ≤ P_T₁ := by
      have hp_nat : 1 ≤ ∏ v₁ ∈ T₁, Ideal.absNorm v₁.maximalIdeal.asIdeal :=
        Finset.one_le_prod fun v₁ _ =>
          (NumberField.HeightOneSpectrum.one_lt_absNorm v₁.maximalIdeal).le
      dsimp only [P_T₁]; exact_mod_cast hp_nat
    have hPL₁_ge1 : (1 : ℝ) ≤ ∏ w₁ ∈ T₁_L₁, (Ideal.absNorm w₁.maximalIdeal.asIdeal : ℝ) := by
      have hp_nat : 1 ≤ ∏ w₁ ∈ T₁_L₁, Ideal.absNorm w₁.maximalIdeal.asIdeal :=
        Finset.one_le_prod fun w₁ _ =>
          (NumberField.HeightOneSpectrum.one_lt_absNorm w₁.maximalIdeal).le
      exact_mod_cast hp_nat
    have hexp_le : (q_U * Module.finrank ℚ L₁) ^ 3 ≤ d₂ ^ 3 :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_left q_U hd₁_le) 3
    have hpow2 :
        (∏ w₁ ∈ T₁_L₁, (Ideal.absNorm w₁.maximalIdeal.asIdeal : ℝ)) ^
            ((q_U * Module.finrank ℚ L₁) ^ 3) ≤
          (P_T₁ ^ d₁) ^ (d₂ ^ 3) := by
      calc
        (∏ w₁ ∈ T₁_L₁, (Ideal.absNorm w₁.maximalIdeal.asIdeal : ℝ)) ^
            ((q_U * Module.finrank ℚ L₁) ^ 3)
          ≤ (∏ w₁ ∈ T₁_L₁, (Ideal.absNorm w₁.maximalIdeal.asIdeal : ℝ)) ^ (d₂ ^ 3) :=
            pow_le_pow_right₀ hPL₁_ge1 hexp_le
        _ ≤ (P_T₁ ^ d₁) ^ (d₂ ^ 3) :=
            pow_le_pow_left₀ (by positivity) hP_T₁_L₁ _
    have hd1_nn : 0 ≤ D₁ ^ q_U := by
      have hdK₀ : 0 ≤ |(NumberField.discr K₀ : ℝ)| := abs_nonneg _
      dsimp only [D₁]; positivity
    exact hdiscr_L₂_raw.trans (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hdiscr_L₁ q_U)
      hpow2 (by positivity) hd1_nn)
  let S_K₀' : Finset (FinitePlace K₀) := liftFinitePlaceSet K₀ S ∪ T₁
  have hV₀_int : IsSIntegral S_K₀' V₀ := by
    have h0 := hV_int.baseChange K₀
    refine h0.mono fun v₁ hv₁ => ?_
    rw [mem_liftFinitePlaceSet_iff, Finset.mem_union] at hv₁
    rcases hv₁ with hS | hT
    · exact Finset.mem_union_left _ ((mem_liftFinitePlaceSet_iff S v₁).mpr hS)
    · exact Finset.mem_union_right _ (hT₀_sub ((mem_liftFinitePlaceSet_iff T₀ v₁).mpr hT))
  have hβ_int : IsSIntegral (liftFinitePlaceSet L₁ S_K₀') β := by
    refine isSIntegral_of_pow_isSIntegral (by omega : 1 ≤ q_V) ?_
    rw [hβ_pow]; exact hV₀_int.baseChange L₁
  have h1ζ_u : IsSUnit T₁ (1 - ζ) := hRV_diff_unit 1 h1_RV ζ hζ_RV hζ_ne1.symm
  obtain ⟨Θ, hΘ_ne0, hΘ_ne1, hΘ_su, h1Θ_su, hβ₂_ht⟩ :=
    step2_cross_ratio_sunit_and_beta_height hqU Finset.subset_union_right hζ_ne1
      (hv_RV ζ hζ_RV) (pow_one ζ) hω₁_pow hω₂_pow hω₃_pow hω12 hω23 hω31 hv_ω
      hω12_u hω23_u hω31_u h1_sub_β hβ_int h1ζ_u hξ_pow ⟨q_V, by omega, hpow_V ζ hζ_RV⟩
  have hrad_Θ :
      logarithmicRadical Θ ≤
        ((d₁ : ℝ) * (Module.finrank ℚ K₀ : ℝ) * (Module.finrank ℚ K : ℝ)) *
          siegelLogConductor S +
          ((d₁ : ℝ) * (Module.finrank ℚ K₀ : ℝ)) * siegelLogConductor T₁ := by
    have h1 := logarithmicRadical_le_siegelLogConductor hΘ_ne0 hΘ_ne1 hΘ_su h1Θ_su
    have h2 := siegelLogConductor_liftFinitePlaceSet_le L₂ (liftFinitePlaceSet L₁ S_K₀')
    have h3 := siegelLogConductor_liftFinitePlaceSet_le L₁ S_K₀'
    have h4 := siegelLogConductor_union_le (liftFinitePlaceSet K₀ S) T₁
    have h5 := siegelLogConductor_liftFinitePlaceSet_le K₀ S
    have hd₁_cast : (Module.finrank ℚ L₁ : ℝ) ≤ (d₁ : ℝ) := by exact_mod_cast hd₁_le
    have hL₁_cond_nn : 0 ≤ siegelLogConductor (liftFinitePlaceSet L₁ S_K₀') :=
      siegelLogConductor_nonneg _
    have hnK₀_nn : (0 : ℝ) ≤ (Module.finrank ℚ K₀ : ℝ) := Nat.cast_nonneg _
    have hd₁_nn : (0 : ℝ) ≤ (d₁ : ℝ) := Nat.cast_nonneg _
    have hstep2 :
        siegelLogConductor (liftFinitePlaceSet L₂ (liftFinitePlaceSet L₁ S_K₀')) ≤
          (d₁ : ℝ) * siegelLogConductor (liftFinitePlaceSet L₁ S_K₀') :=
      h2.trans (mul_le_mul_of_nonneg_right hd₁_cast hL₁_cond_nn)
    have hstep3 :
        siegelLogConductor (liftFinitePlaceSet L₁ S_K₀') ≤
          (Module.finrank ℚ K₀ : ℝ) *
            ((Module.finrank ℚ K : ℝ) * siegelLogConductor S + siegelLogConductor T₁) := by
      have h45 : siegelLogConductor S_K₀' ≤
          (Module.finrank ℚ K : ℝ) * siegelLogConductor S + siegelLogConductor T₁ := by
        dsimp only [S_K₀']; linarith
      exact h3.trans (mul_le_mul_of_nonneg_left h45 hnK₀_nn)
    calc
      logarithmicRadical Θ
        ≤ (d₁ : ℝ) * siegelLogConductor (liftFinitePlaceSet L₁ S_K₀') := h1.trans hstep2
      _ ≤ (d₁ : ℝ) * ((Module.finrank ℚ K₀ : ℝ) *
            ((Module.finrank ℚ K : ℝ) * siegelLogConductor S + siegelLogConductor T₁)) :=
          mul_le_mul_of_nonneg_left hstep3 hd₁_nn
      _ = ((d₁ : ℝ) * (Module.finrank ℚ K₀ : ℝ) * (Module.finrank ℚ K : ℝ)) *
            siegelLogConductor S +
            ((d₁ : ℝ) * (Module.finrank ℚ K₀ : ℝ)) * siegelLogConductor T₁ := by ring
  exact ⟨L₁, L₂, instFL₁, instNFL₁, instAlgL₁, instFL₂, instNFL₂, instAlgL₂,
    β, Θ, hd₁_le, hd₂_le, hdiscr_L₂, hβ_pow, hΘ_ne0, hΘ_ne1, hrad_Θ, hβ₂_ht⟩

private lemma kummer_etale_belyi_one_pole_asymmetric.{u}
    {K : Type u} [Field K] [NumberField K]
    {q_U q_V : ℕ} (hqU : 3 ≤ q_U) (hqV : 2 ≤ q_V)
    (T₀ : Finset (FinitePlace K)) :
    ∃ (C₀ C₁ : ℝ), 0 < C₀ ∧ 0 < C₁ ∧
      ∀ (S : Finset (FinitePlace K)) (U V : K),
        U + V = 1 →
        IsSIntegral (S ∪ T₀) V →
        IsDivisibleOutside q_U T₀ U →
        IsDivisibleOutside q_V T₀ V →
        let W₀ := max (siegelLogConductor S) 16
        max (absoluteLogHeight U) (absoluteLogHeight V) ≤
          C₀ * Real.exp (C₁ * subexpPsi W₀) := by
  obtain ⟨K₀, _, _, _, T₁, R_V, ζ, ω₁, ω₂, ω₃,
    hT₀_sub, hT₁_q, h1_RV, hζ_RV, hζ_ne1, hpow_V, hv_RV, hRV_diff_unit, hfac_V,
    hω₁_pow, hω₂_pow, hω₃_pow, hω12, hω23, hω31, hv_ω, hω12_u, hω23_u, hω31_u⟩ :=
    exists_kummer_belyi_cyclotomic_base hqU hqV T₀
  let n_K : ℝ := (Module.finrank ℚ K : ℝ)
  let n_K₀ : ℝ := (Module.finrank ℚ K₀ : ℝ)
  have hnK_pos : 0 < n_K := finrank_rat_cast_pos K
  have hnK₀_pos : 0 < n_K₀ := finrank_rat_cast_pos K₀
  let d₁ : ℕ := q_V * Module.finrank ℚ K₀
  let d₂ : ℕ := q_U * d₁
  have hd₁_pos : 0 < (d₁ : ℝ) := by
    dsimp only [d₁]; push_cast; exact mul_pos (by exact_mod_cast (by omega : 0 < q_V)) hnK₀_pos
  have hd₂_pos : 0 < (d₂ : ℝ) := by
    dsimp only [d₂]; push_cast; exact mul_pos (by exact_mod_cast (by omega : 0 < q_U)) hd₁_pos
  obtain ⟨C_abc, hCabc_eq, hCabc_pos⟩ :
      ∃ c : ℝ, c = uniformAbcConst d₂ ∧ 0 < c := ⟨_, rfl, uniformAbcConst_pos d₂⟩
  obtain ⟨D₂, hD₂_eq, hD₂_ge1⟩ :
      ∃ D : ℝ,
        D = (|(NumberField.discr K₀ : ℝ)| ^ q_V *
              (∏ v₁ ∈ T₁, (Ideal.absNorm v₁.maximalIdeal.asIdeal : ℝ)) ^ (d₁ ^ 3)) ^ q_U *
            ((∏ v₁ ∈ T₁, (Ideal.absNorm v₁.maximalIdeal.asIdeal : ℝ)) ^ d₁) ^ (d₂ ^ 3) ∧
          1 ≤ D := by
    refine ⟨_, rfl, ?_⟩
    have hdK₀ : (1 : ℝ) ≤ |(NumberField.discr K₀ : ℝ)| := by
      have h1 : (1 : ℤ) ≤ |NumberField.discr K₀| := Int.one_le_abs (NumberField.discr_ne_zero K₀)
      rw [← Int.cast_abs]; exact_mod_cast h1
    have hp1 : (1 : ℝ) ≤ ∏ v₁ ∈ T₁, (Ideal.absNorm v₁.maximalIdeal.asIdeal : ℝ) := by
      have hp_nat : 1 ≤ ∏ v₁ ∈ T₁, Ideal.absNorm v₁.maximalIdeal.asIdeal :=
        Finset.one_le_prod fun v₁ _ =>
          (NumberField.HeightOneSpectrum.one_lt_absNorm v₁.maximalIdeal).le
      exact_mod_cast hp_nat
    exact one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hdK₀) (one_le_pow₀ hp1)))
      (one_le_pow₀ (one_le_pow₀ hp1))
  let A_S : ℝ := (d₁ : ℝ) * n_K₀ * n_K
  have hAS_pos : 0 < A_S := mul_pos (mul_pos hd₁_pos hnK₀_pos) hnK_pos
  let B_T₁ : ℝ := ((d₁ : ℝ) * n_K₀) * siegelLogConductor T₁
  have hBT₁_nn : 0 ≤ B_T₁ :=
    mul_nonneg (mul_nonneg hd₁_pos.le hnK₀_pos.le) (siegelLogConductor_nonneg T₁)
  let M_aff : ℝ := (A_S + B_T₁ + 1) * (2 * (A_S + B_T₁ + 1) + 1)
  have hMaff_pos : 0 < M_aff := by dsimp only [M_aff]; nlinarith only [hAS_pos, hBT₁_nn]
  let A_mult : ℝ := 8 * n_K₀ * (d₁ : ℝ) * (d₂ : ℝ) * (q_V : ℝ)
  have hAmult_pos : 0 < A_mult := by
    have hqV_pos : (0 : ℝ) < (q_V : ℝ) := by exact_mod_cast (by omega : 0 < q_V)
    dsimp only [A_mult]; positivity
  let C₀ : ℝ := 1 + A_mult * ((3 + 5 * (q_U : ℝ)) + (q_U : ℝ) * D₂ ^ C_abc)
  let C₁ : ℝ := C_abc * M_aff
  have hC₀_pos : 0 < C₀ := by
    have hqU_pos : (0 : ℝ) < (q_U : ℝ) := by exact_mod_cast (by omega : 0 < q_U)
    have hDp : 0 < D₂ ^ C_abc := Real.rpow_pos_of_pos (zero_lt_one.trans_le hD₂_ge1) _
    dsimp only [C₀]; positivity
  have hC₁_pos : 0 < C₁ := mul_pos hCabc_pos hMaff_pos
  refine ⟨C₀, C₁, hC₀_pos, hC₁_pos, fun S U V hUV hV_int hU_div hV_div => ?_⟩
  intro W₀
  obtain ⟨L₁, L₂, _, _, _, _, _, _, β, Θ,
    hd₁_le, hd₂_le, hdiscr_L₂, hβ_pow, hΘ_ne0, hΘ_ne1, hrad_Θ, hβ₂_ht⟩ :=
    kummer_etale_belyi_one_pole_asymmetric_tower_step hqU hqV hT₀_sub hT₁_q h1_RV hζ_RV hζ_ne1
      hpow_V hv_RV hRV_diff_unit hfac_V hω₁_pow hω₂_pow hω₃_pow hω12 hω23 hω31 hv_ω
      hω12_u hω23_u hω31_u hUV hV_int hU_div hV_div
  rw [← hD₂_eq] at hdiscr_L₂
  have habc := uniform_number_field_abc_discriminant_polynomial d₂ hd₂_le hΘ_ne0 hΘ_ne1
  rw [← hCabc_eq] at habc
  have hpsi_le : subexpPsi (max (logarithmicRadical Θ) 16) ≤ M_aff * subexpPsi W₀ :=
    subexpPsi_affine_le hAS_pos.le hBT₁_nn hrad_Θ
  have hdiscr_ge1 : (1 : ℝ) ≤ |(NumberField.discr L₂ : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |NumberField.discr L₂| := Int.one_le_abs (NumberField.discr_ne_zero L₂)
    rw [← Int.cast_abs]; exact_mod_cast h1
  have hnL₂_ge1 : (1 : ℝ) ≤ (Module.finrank ℚ L₂ : ℝ) := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := L₂))
  have hDpow :
      |(NumberField.discr L₂ : ℝ)| ^ (C_abc / (Module.finrank ℚ L₂ : ℝ)) ≤ D₂ ^ C_abc :=
    (Real.rpow_le_rpow_of_exponent_le hdiscr_ge1 (div_le_self hCabc_pos.le hnL₂_ge1)).trans
      (Real.rpow_le_rpow (by positivity) hdiscr_L₂ hCabc_pos.le)
  have hexp_le :
      Real.exp (C_abc * subexpPsi (max (logarithmicRadical Θ) 16)) ≤
        Real.exp (C₁ * subexpPsi W₀) := by
    refine Real.exp_le_exp.mpr ?_
    have := mul_le_mul_of_nonneg_left hpsi_le hCabc_pos.le
    dsimp only [C₁]; linarith
  have hΘ_ht : absoluteLogHeight Θ ≤ D₂ ^ C_abc * Real.exp (C₁ * subexpPsi W₀) :=
    habc.trans (mul_le_mul hDpow hexp_le (Real.exp_nonneg _)
      (Real.rpow_nonneg (zero_le_one.trans hD₂_ge1) _))
  have hexp_ge1 : 1 ≤ Real.exp (C₁ * subexpPsi W₀) := by
    have hpsi2 := subexpPsi_ge_2 (le_max_right (siegelLogConductor S) 16)
    exact Real.one_le_exp (mul_nonneg hC₁_pos.le (by linarith))
  have hβ₂_le :
      absoluteLogHeight (algebraMap L₁ L₂ β) ≤
        ((3 + 5 * (q_U : ℝ)) + (q_U : ℝ) * D₂ ^ C_abc) * Real.exp (C₁ * subexpPsi W₀) := by
    have hq_nn : (0 : ℝ) ≤ (q_U : ℝ) := Nat.cast_nonneg q_U
    have hmul : (q_U : ℝ) * absoluteLogHeight Θ ≤
        ((q_U : ℝ) * D₂ ^ C_abc) * Real.exp (C₁ * subexpPsi W₀) := by
      have := mul_le_mul_of_nonneg_left hΘ_ht hq_nn
      linarith
    have h35_le :
        (3 + 5 * (q_U : ℝ)) ≤ (3 + 5 * (q_U : ℝ)) * Real.exp (C₁ * subexpPsi W₀) := by
      nlinarith only [hq_nn, hexp_ge1]
    calc
      absoluteLogHeight (algebraMap L₁ L₂ β)
        ≤ (3 + 5 * (q_U : ℝ)) + ((q_U : ℝ) * D₂ ^ C_abc) * Real.exp (C₁ * subexpPsi W₀) :=
          by linarith
      _ ≤ (3 + 5 * (q_U : ℝ)) * Real.exp (C₁ * subexpPsi W₀) +
            ((q_U : ℝ) * D₂ ^ C_abc) * Real.exp (C₁ * subexpPsi W₀) := by linarith
      _ = ((3 + 5 * (q_U : ℝ)) + (q_U : ℝ) * D₂ ^ C_abc) * Real.exp (C₁ * subexpPsi W₀) := by ring
  have hd₁_cast : (Module.finrank ℚ L₁ : ℝ) ≤ (d₁ : ℝ) := by exact_mod_cast hd₁_le
  have hd₂_cast : (Module.finrank ℚ L₂ : ℝ) ≤ (d₂ : ℝ) := by exact_mod_cast hd₂_le
  have hβ_ht : absoluteLogHeight β ≤ 2 * (d₂ : ℝ) * absoluteLogHeight (algebraMap L₁ L₂ β) := by
    have h1 := absoluteLogHeight_le_baseChange (L := L₂) β
    have hnn := absoluteLogHeight_nonneg (algebraMap L₁ L₂ β)
    nlinarith only [h1, hd₂_cast, hnn]
  have hV₀_ht :
      absoluteLogHeight (algebraMap K K₀ V) ≤ 2 * (d₁ : ℝ) * ((q_V : ℝ) * absoluteLogHeight β) := by
    have h1 := absoluteLogHeight_le_baseChange (L := L₁) (algebraMap K K₀ V)
    rw [← hβ_pow, absoluteLogHeight_pow] at h1
    have hqβ_nn : 0 ≤ (q_V : ℝ) * absoluteLogHeight β :=
      mul_nonneg (Nat.cast_nonneg _) (absoluteLogHeight_nonneg _)
    nlinarith only [h1, hd₁_cast, hqβ_nn]
  have hV_ht_step :
      absoluteLogHeight V ≤ A_mult * absoluteLogHeight (algebraMap L₁ L₂ β) := by
    have h0 := absoluteLogHeight_le_baseChange (L := K₀) V
    have hqV_nn : (0 : ℝ) ≤ (q_V : ℝ) := Nat.cast_nonneg q_V
    calc
      absoluteLogHeight V
        ≤ 2 * n_K₀ * (2 * (d₁ : ℝ) * ((q_V : ℝ) * (2 * (d₂ : ℝ) *
            absoluteLogHeight (algebraMap L₁ L₂ β)))) := by
          have hc1 : 0 ≤ 2 * n_K₀ := by positivity
          have hc2 : 0 ≤ 2 * (d₁ : ℝ) := by positivity
          have hstep2 : (q_V : ℝ) * absoluteLogHeight β ≤
              (q_V : ℝ) * (2 * (d₂ : ℝ) * absoluteLogHeight (algebraMap L₁ L₂ β)) :=
            mul_le_mul_of_nonneg_left hβ_ht hqV_nn
          have hstep1 : absoluteLogHeight (algebraMap K K₀ V) ≤
              2 * (d₁ : ℝ) * ((q_V : ℝ) * (2 * (d₂ : ℝ) *
                absoluteLogHeight (algebraMap L₁ L₂ β))) :=
            hV₀_ht.trans (mul_le_mul_of_nonneg_left hstep2 hc2)
          exact h0.trans (mul_le_mul_of_nonneg_left hstep1 hc1)
      _ = A_mult * absoluteLogHeight (algebraMap L₁ L₂ β) := by dsimp only [A_mult]; ring
  have hV_ht :
      absoluteLogHeight V ≤
        A_mult * ((3 + 5 * (q_U : ℝ)) + (q_U : ℝ) * D₂ ^ C_abc) *
          Real.exp (C₁ * subexpPsi W₀) := by
    calc
      absoluteLogHeight V
        ≤ A_mult * (((3 + 5 * (q_U : ℝ)) + (q_U : ℝ) * D₂ ^ C_abc) *
            Real.exp (C₁ * subexpPsi W₀)) :=
          hV_ht_step.trans (mul_le_mul_of_nonneg_left hβ₂_le hAmult_pos.le)
      _ = A_mult * ((3 + 5 * (q_U : ℝ)) + (q_U : ℝ) * D₂ ^ C_abc) *
            Real.exp (C₁ * subexpPsi W₀) := by ring
  have hlog2_le : Real.log 2 ≤ 1 := by
    have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    exact (Real.log_le_iff_le_exp (by norm_num)).mpr this
  have hU_ht : absoluteLogHeight U ≤ 1 + absoluteLogHeight V := by
    have hU_eq : U = 1 + (-V) := by linear_combination hUV
    rw [hU_eq]
    have h1 := absoluteLogHeight_add_le (1 : K) (-V)
    rw [absoluteLogHeight_one, absoluteLogHeight_neg] at h1
    linarith
  refine max_le ?_ ?_
  · calc
      absoluteLogHeight U
        ≤ 1 * Real.exp (C₁ * subexpPsi W₀) +
            A_mult * ((3 + 5 * (q_U : ℝ)) + (q_U : ℝ) * D₂ ^ C_abc) *
              Real.exp (C₁ * subexpPsi W₀) := by nlinarith only [hU_ht, hV_ht, hexp_ge1]
      _ = C₀ * Real.exp (C₁ * subexpPsi W₀) := by dsimp only [C₀]; ring
  · have hexp_nn : 0 ≤ Real.exp (C₁ * subexpPsi W₀) := Real.exp_nonneg _
    calc
      absoluteLogHeight V
        ≤ A_mult * ((3 + 5 * (q_U : ℝ)) + (q_U : ℝ) * D₂ ^ C_abc) *
            Real.exp (C₁ * subexpPsi W₀) := hV_ht
      _ ≤ C₀ * Real.exp (C₁ * subexpPsi W₀) := by
            dsimp only [C₀]; linarith

/-- **One-Pole-Branch Class-Number-Free Kummer-Étale Belyi Theorem**:
For any algebraic number field `K`, any divisibility exponents `q_U ≥ 2` and `q_V ≥ 2` satisfying
`5 ≤ q_U + q_V`, and any fixed finite set of bad places `T₀ : Finset (FinitePlace K)`, there exist
explicit positive constants `C₀, C₁ > 0` (depending only on `K`, `q_U`, `q_V`, and `T₀`, with
**zero** class-number or regulator dependence) such that for every finite set
`S : Finset (FinitePlace K)` and every `(S ∪ T₀)`-integral pair `(U, V) ∈ K × K` satisfying
`U + V = 1`, `IsDivisibleOutside q_U T₀ U`, and `IsDivisibleOutside q_V T₀ V`,
`max (absoluteLogHeight U) (absoluteLogHeight V) ≤ C₀ * exp (C₁ * subexpPsi (max (siegelLogConductor S) 16))`. -/
theorem kummer_etale_belyi_one_pole_subexponential.{u}
    {K : Type u} [Field K] [NumberField K]
    {q_U q_V : ℕ} (hqU : 2 ≤ q_U) (hqV : 2 ≤ q_V) (hsum : 5 ≤ q_U + q_V)
    (T₀ : Finset (FinitePlace K)) :
    ∃ (C₀ C₁ : ℝ), 0 < C₀ ∧ 0 < C₁ ∧
      ∀ (S : Finset (FinitePlace K)) (U V : K),
        U + V = 1 →
        IsSIntegral (S ∪ T₀) U →
        IsSIntegral (S ∪ T₀) V →
        IsDivisibleOutside q_U T₀ U →
        IsDivisibleOutside q_V T₀ V →
        let W₀ := max (siegelLogConductor S) 16
        max (absoluteLogHeight U) (absoluteLogHeight V) ≤
          C₀ * Real.exp (C₁ * subexpPsi W₀) := by
  by_cases hqU3 : 3 ≤ q_U
  · obtain ⟨C₀, C₁, hC₀, hC₁, hbd⟩ :=
      kummer_etale_belyi_one_pole_asymmetric hqU3 hqV T₀
    exact ⟨C₀, C₁, hC₀, hC₁, fun S U V hUV _ hV_int hU_div hV_div =>
      hbd S U V hUV hV_int hU_div hV_div⟩
  · have hqV3 : 3 ≤ q_V := by omega
    obtain ⟨C₀, C₁, hC₀, hC₁, hbd⟩ :=
      kummer_etale_belyi_one_pole_asymmetric hqV3 hqU T₀
    refine ⟨C₀, C₁, hC₀, hC₁, fun S U V hUV hU_int _ hU_div hV_div => ?_⟩
    intro W₀
    rw [max_comm]
    exact hbd S V U ((add_comm V U).trans hUV) hU_int hV_div hU_div

/-! ## Section 2: General Three-Monomial Trinomial Curves & Cramer Valuation Divisibility -/

/-- Signed exponent-lattice determinant of a three-monomial trinomial
`a₁ x^{n₁} y^{m₁} + a₂ x^{n₂} y^{m₂} + a₃ x^{n₃} y^{m₃} = 0` pivoted at the third monomial. -/
def trinomialExpDet (n₁ m₁ n₂ m₂ n₃ m₃ : ℕ) : ℤ :=
  ((n₁ : ℤ) - (n₃ : ℤ)) * ((m₂ : ℤ) - (m₃ : ℤ)) -
    ((n₂ : ℤ) - (n₃ : ℤ)) * ((m₁ : ℤ) - (m₃ : ℤ))

/-- Universal Cramer valuation-divisibility exponent for
`U = -(a₁ x^{n₁} y^{m₁}) / (a₃ x^{n₃} y^{m₃})` across all non-Archimedean ultrametric minimum
ties outside the coefficient support (including pole places in `S`):
`gcd(|Δ| / gcd(|n₂ - n₃|, |m₂ - m₃|), |Δ| / gcd(|n₁ - n₂|, |m₁ - m₂|))`. -/
def trinomialPivotDivisorU (n₁ m₁ n₂ m₂ n₃ m₃ : ℕ) : ℕ :=
  let Δ_abs : ℕ := (trinomialExpDet n₁ m₁ n₂ m₂ n₃ m₃).natAbs
  let g₂₃ : ℕ := Nat.gcd ((n₂ : ℤ) - (n₃ : ℤ)).natAbs ((m₂ : ℤ) - (m₃ : ℤ)).natAbs
  let g₁₂ : ℕ := Nat.gcd ((n₁ : ℤ) - (n₂ : ℤ)).natAbs ((m₁ : ℤ) - (m₂ : ℤ)).natAbs
  Nat.gcd (Δ_abs / g₂₃) (Δ_abs / g₁₂)

/-- Universal Cramer valuation-divisibility exponent for
`V = -(a₂ x^{n₂} y^{m₂}) / (a₃ x^{n₃} y^{m₃})` across all non-Archimedean ultrametric minimum
ties outside the coefficient support (including pole places in `S`):
`gcd(|Δ| / gcd(|n₁ - n₃|, |m₁ - m₃|), |Δ| / gcd(|n₁ - n₂|, |m₁ - m₂|))`. -/
def trinomialPivotDivisorV (n₁ m₁ n₂ m₂ n₃ m₃ : ℕ) : ℕ :=
  let Δ_abs : ℕ := (trinomialExpDet n₁ m₁ n₂ m₂ n₃ m₃).natAbs
  let g₁₃ : ℕ := Nat.gcd ((n₁ : ℤ) - (n₃ : ℤ)).natAbs ((m₁ : ℤ) - (m₃ : ℤ)).natAbs
  let g₁₂ : ℕ := Nat.gcd ((n₁ : ℤ) - (n₂ : ℤ)).natAbs ((m₁ : ℤ) - (m₂ : ℤ)).natAbs
  Nat.gcd (Δ_abs / g₁₃) (Δ_abs / g₁₂)

private noncomputable def trinomialCoeffSupport {K : Type*} [Field K] [NumberField K]
    {a₁ a₂ a₃ : K} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (ha₃ : a₃ ≠ 0) :
    Finset (FinitePlace K) :=
  sUnitSupport a₁ ha₁ ∪ sUnitSupport a₂ ha₂ ∪ sUnitSupport a₃ ha₃

private lemma trinomialCoeffSupport_apply_eq_one {K : Type*} [Field K] [NumberField K]
    {a₁ a₂ a₃ : K} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (ha₃ : a₃ ≠ 0)
    {v : FinitePlace K} (hv : v ∉ trinomialCoeffSupport ha₁ ha₂ ha₃) :
    v a₁ = 1 ∧ v a₂ = 1 ∧ v a₃ = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · by_contra hne
    exact hv (Finset.mem_union_left _ (Finset.mem_union_left _
      ((mem_sUnitSupport_iff ha₁ v).mpr hne)))
  · by_contra hne
    exact hv (Finset.mem_union_left _ (Finset.mem_union_right _
      ((mem_sUnitSupport_iff ha₂ v).mpr hne)))
  · by_contra hne
    exact hv (Finset.mem_union_right _ ((mem_sUnitSupport_iff ha₃ v).mpr hne))

private lemma ordPlace_mul {K : Type*} [Field K] [NumberField K]
    (v : FinitePlace K) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    ordPlace v (x * y) = ordPlace v x + ordPlace v y := by
  have hxy : x * y ≠ 0 := mul_ne_zero hx hy
  have hN_gt : (1 : ℝ) < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
  have hN_ne : (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ≠ 0 := (zero_lt_one.trans hN_gt).ne'
  have h1 := finitePlace_eq_absNorm_zpow_neg_ordPlace v hxy
  rw [map_mul, finitePlace_eq_absNorm_zpow_neg_ordPlace v hx,
    finitePlace_eq_absNorm_zpow_neg_ordPlace v hy, ← zpow_add₀ hN_ne] at h1
  have hinj := (zpow_right_inj₀ (zero_lt_one.trans hN_gt) hN_gt.ne').mp h1
  linarith

private lemma ordPlace_pow {K : Type*} [Field K] [NumberField K]
    (v : FinitePlace K) {x : K} (hx : x ≠ 0) (n : ℕ) :
    ordPlace v (x ^ n) = (n : ℤ) * ordPlace v x := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact ordPlace_eq_zero_of_apply_eq_one v (map_one v)
  | succ k ih =>
    rw [pow_succ, ordPlace_mul v (pow_ne_zero k hx) hx, ih]
    push_cast; ring

private lemma ordPlace_neg {K : Type*} [Field K] [NumberField K]
    (v : FinitePlace K) {x : K} (hx : x ≠ 0) :
    ordPlace v (-x) = ordPlace v x :=
  ordPlace_eq_of_apply_eq v (neg_ne_zero.mpr hx) hx (map_neg_eq_map v x)

private lemma ordPlace_nonneg_iff_apply_le_one {K : Type*} [Field K] [NumberField K]
    (v : FinitePlace K) {x : K} (hx : x ≠ 0) :
    0 ≤ ordPlace v x ↔ v x ≤ 1 := by
  rw [finitePlace_eq_absNorm_zpow_neg_ordPlace v hx]
  have hN_gt : (1 : ℝ) < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
  constructor
  · intro hnn
    exact zpow_le_one_of_nonpos₀ hN_gt.le (by linarith)
  · intro hle
    by_contra hlt
    push Not at hlt
    have hgt1 : (1 : ℝ) < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ (-ordPlace v x) :=
      one_lt_zpow₀ hN_gt (by linarith)
    linarith

private lemma apply_eq_one_of_ordPlace_eq_zero {K : Type*} [Field K] [NumberField K]
    (v : FinitePlace K) {x : K} (hx : x ≠ 0) (h0 : ordPlace v x = 0) :
    v x = 1 := by
  rw [finitePlace_eq_absNorm_zpow_neg_ordPlace v hx, h0, neg_zero, zpow_zero]

private lemma ordPlace_add_eq_one_trichotomy {K : Type*} [Field K] [NumberField K]
    (v : FinitePlace K) {U V : K} (hU : U ≠ 0) (hV : V ≠ 0) (hUV : U + V = 1) :
    (ordPlace v U = 0 ∧ 0 ≤ ordPlace v V) ∨
      (ordPlace v V = 0 ∧ 0 < ordPlace v U) ∨
      (ordPlace v U = ordPlace v V ∧ ordPlace v U < 0) := by
  rcases lt_trichotomy (v U) 1 with hlt | heq | hgt
  · right; left
    have hV_eq : V = 1 - U := by linear_combination hUV
    have hvV : v V = 1 := by
      rw [hV_eq, finitePlace_sub_eq_left_of_gt v (by rwa [map_one]), map_one]
    refine ⟨ordPlace_eq_zero_of_apply_eq_one v hvV, ?_⟩
    have hnn : 0 ≤ ordPlace v U := (ordPlace_nonneg_iff_apply_le_one v hU).mpr hlt.le
    have hne0 : ordPlace v U ≠ 0 :=
      fun h0 => hlt.ne (apply_eq_one_of_ordPlace_eq_zero v hU h0)
    omega
  · left
    refine ⟨ordPlace_eq_zero_of_apply_eq_one v heq, ?_⟩
    have hV_eq : V = 1 + (-U) := by linear_combination hUV
    have hvV : v V ≤ 1 := by
      rw [hV_eq]
      refine (FinitePlace.add_le v 1 (-U)).trans ?_
      rw [map_one, map_neg_eq_map, heq, max_self]
    exact (ordPlace_nonneg_iff_apply_le_one v hV).mpr hvV
  · right; right
    have hV_eq : V = -(U - 1) := by linear_combination hUV
    have hvV : v V = v U := by
      rw [hV_eq, map_neg_eq_map, finitePlace_sub_eq_left_of_gt v (by rwa [map_one])]
    refine ⟨(ordPlace_eq_of_apply_eq v hV hU hvV).symm, ?_⟩
    by_contra hge
    push Not at hge
    linarith [(ordPlace_nonneg_iff_apply_le_one v hU).mp hge]
private lemma natCast_dvd_of_dvd {a b : ℕ} (h : a ∣ b) : (a : ℤ) ∣ (b : ℤ) := by
  obtain ⟨c, rfl⟩ := h
  exact ⟨c, by push_cast; rfl⟩

private lemma gcd_natAbs_dvd_int_left (A B : ℤ) :
    ((Nat.gcd A.natAbs B.natAbs : ℕ) : ℤ) ∣ A := by
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
  exact Nat.gcd_dvd_left A.natAbs B.natAbs

private lemma gcd_natAbs_dvd_int_right (A B : ℤ) :
    ((Nat.gcd A.natAbs B.natAbs : ℕ) : ℤ) ∣ B := by
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
  exact Nat.gcd_dvd_right A.natAbs B.natAbs

private lemma dvd_of_det_dvd_mul_pair {Δ A B z : ℤ} (hΔ : Δ ≠ 0)
    (hg_dvd : ((Nat.gcd A.natAbs B.natAbs : ℕ) : ℤ) ∣ Δ)
    (hA : Δ ∣ A * z) (hB : Δ ∣ B * z) :
    ((Δ.natAbs / Nat.gcd A.natAbs B.natAbs : ℕ) : ℤ) ∣ z := by
  let g : ℕ := Nat.gcd A.natAbs B.natAbs
  have hg_nat : g ∣ Δ.natAbs := by
    have h1 := Int.natAbs_dvd_natAbs.mpr hg_dvd
    rwa [Int.natAbs_natCast] at h1
  have hΔ_pos : 0 < Δ.natAbs := Int.natAbs_pos.mpr hΔ
  have hg_pos : 0 < g := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, zero_dvd_iff] at hg_nat; omega
  have hA_nat : Δ.natAbs ∣ A.natAbs * z.natAbs := by
    rw [← Int.natAbs_mul]; exact Int.natAbs_dvd_natAbs.mpr hA
  have hB_nat : Δ.natAbs ∣ B.natAbs * z.natAbs := by
    rw [← Int.natAbs_mul]; exact Int.natAbs_dvd_natAbs.mpr hB
  have hgcd_nat : Δ.natAbs ∣ g * z.natAbs := by
    dsimp only [g]; rw [← Nat.gcd_mul_right]; exact Nat.dvd_gcd hA_nat hB_nat
  have hmul_dvd : (Δ.natAbs / g) * g ∣ z.natAbs * g := by
    rwa [Nat.div_mul_cancel hg_nat, mul_comm z.natAbs g]
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
  exact Nat.dvd_of_mul_dvd_mul_right hg_pos hmul_dvd

private lemma cramer_pivot_divisible_outside {K : Type*} [Field K] [NumberField K]
    {n₁ m₁ n₂ m₂ n₃ m₃ : ℕ}
    (hΔ : trinomialExpDet n₁ m₁ n₂ m₂ n₃ m₃ ≠ 0)
    {a₁ a₂ a₃ : K} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (ha₃ : a₃ ≠ 0)
    {x y : K} (hx : x ≠ 0) (hy : y ≠ 0)
    (heq : a₁ * x ^ n₁ * y ^ m₁ + a₂ * x ^ n₂ * y ^ m₂ + a₃ * x ^ n₃ * y ^ m₃ = 0) :
    let U := -(a₁ * x ^ n₁ * y ^ m₁) / (a₃ * x ^ n₃ * y ^ m₃)
    let V := -(a₂ * x ^ n₂ * y ^ m₂) / (a₃ * x ^ n₃ * y ^ m₃)
    let T_bad := trinomialCoeffSupport ha₁ ha₂ ha₃
    U + V = 1 ∧
      IsDivisibleOutside (trinomialPivotDivisorU n₁ m₁ n₂ m₂ n₃ m₃) T_bad U ∧
      IsDivisibleOutside (trinomialPivotDivisorV n₁ m₁ n₂ m₂ n₃ m₃) T_bad V := by
  let T₁ : K := a₁ * x ^ n₁ * y ^ m₁
  let T₂ : K := a₂ * x ^ n₂ * y ^ m₂
  let T₃ : K := a₃ * x ^ n₃ * y ^ m₃
  have hT₁ : T₁ ≠ 0 := mul_ne_zero (mul_ne_zero ha₁ (pow_ne_zero n₁ hx)) (pow_ne_zero m₁ hy)
  have hT₂ : T₂ ≠ 0 := mul_ne_zero (mul_ne_zero ha₂ (pow_ne_zero n₂ hx)) (pow_ne_zero m₂ hy)
  have hT₃ : T₃ ≠ 0 := mul_ne_zero (mul_ne_zero ha₃ (pow_ne_zero n₃ hx)) (pow_ne_zero m₃ hy)
  let U : K := -T₁ / T₃
  let V : K := -T₂ / T₃
  have hU_ne : U ≠ 0 := div_ne_zero (neg_ne_zero.mpr hT₁) hT₃
  have hV_ne : V ≠ 0 := div_ne_zero (neg_ne_zero.mpr hT₂) hT₃
  have hUV : U + V = 1 := by
    dsimp only [U, V]
    rw [← add_div, div_eq_one_iff_eq hT₃]
    dsimp only [T₁, T₂, T₃]
    linear_combination -heq
  let A₁ : ℤ := (n₁ : ℤ) - (n₃ : ℤ)
  let B₁ : ℤ := (m₁ : ℤ) - (m₃ : ℤ)
  let A₂ : ℤ := (n₂ : ℤ) - (n₃ : ℤ)
  let B₂ : ℤ := (m₂ : ℤ) - (m₃ : ℤ)
  let Δ : ℤ := trinomialExpDet n₁ m₁ n₂ m₂ n₃ m₃
  have hA12_eq : A₁ - A₂ = (n₁ : ℤ) - (n₂ : ℤ) := by dsimp only [A₁, A₂]; ring
  have hB12_eq : B₁ - B₂ = (m₁ : ℤ) - (m₂ : ℤ) := by dsimp only [B₁, B₂]; ring
  have hg13_dvd : ((Nat.gcd A₁.natAbs B₁.natAbs : ℕ) : ℤ) ∣ Δ := by
    have heq_Δ : Δ = B₂ * A₁ - A₂ * B₁ := by dsimp only [Δ, trinomialExpDet, A₁, B₁, A₂, B₂]; ring
    rw [heq_Δ]
    exact dvd_sub (dvd_mul_of_dvd_right (gcd_natAbs_dvd_int_left A₁ B₁) B₂)
      (dvd_mul_of_dvd_right (gcd_natAbs_dvd_int_right A₁ B₁) A₂)
  have hg23_dvd : ((Nat.gcd A₂.natAbs B₂.natAbs : ℕ) : ℤ) ∣ Δ := by
    have heq_Δ : Δ = A₁ * B₂ - B₁ * A₂ := by dsimp only [Δ, trinomialExpDet, A₁, B₁, A₂, B₂]; ring
    rw [heq_Δ]
    exact dvd_sub (dvd_mul_of_dvd_right (gcd_natAbs_dvd_int_right A₂ B₂) A₁)
      (dvd_mul_of_dvd_right (gcd_natAbs_dvd_int_left A₂ B₂) B₁)
  have hg12_dvd : ((Nat.gcd (A₁ - A₂).natAbs (B₁ - B₂).natAbs : ℕ) : ℤ) ∣ Δ := by
    have heq_Δ : Δ = B₂ * (A₁ - A₂) - A₂ * (B₁ - B₂) := by
      dsimp only [Δ, trinomialExpDet, A₁, B₁, A₂, B₂]; ring
    rw [heq_Δ]
    exact dvd_sub (dvd_mul_of_dvd_right (gcd_natAbs_dvd_int_left (A₁ - A₂) (B₁ - B₂)) B₂)
      (dvd_mul_of_dvd_right (gcd_natAbs_dvd_int_right (A₁ - A₂) (B₁ - B₂)) A₂)
  have hord_both : ∀ v : FinitePlace K, v ∉ trinomialCoeffSupport ha₁ ha₂ ha₃ →
      ((trinomialPivotDivisorU n₁ m₁ n₂ m₂ n₃ m₃ : ℕ) : ℤ) ∣ ordPlace v U ∧
        ((trinomialPivotDivisorV n₁ m₁ n₂ m₂ n₃ m₃ : ℕ) : ℤ) ∣ ordPlace v V := by
    intro v hv
    obtain ⟨hva₁, hva₂, hva₃⟩ := trinomialCoeffSupport_apply_eq_one ha₁ ha₂ ha₃ hv
    let α : ℤ := ordPlace v x
    let β : ℤ := ordPlace v y
    have hord_T : ∀ {a : K} (ha : a ≠ 0) (hva : v a = 1) (n m : ℕ),
        ordPlace v (a * x ^ n * y ^ m) = (n : ℤ) * α + (m : ℤ) * β := by
      intro a ha hva n m
      rw [ordPlace_mul v (mul_ne_zero ha (pow_ne_zero n hx)) (pow_ne_zero m hy),
        ordPlace_mul v ha (pow_ne_zero n hx), ordPlace_eq_zero_of_apply_eq_one v hva,
        zero_add, ordPlace_pow v hx n, ordPlace_pow v hy m]
    have hu_eq : ordPlace v U = A₁ * α + B₁ * β := by
      dsimp only [U]
      rw [ordPlace_div_eq_sub v (neg_ne_zero.mpr hT₁) hT₃, ordPlace_neg v hT₁,
        hord_T ha₁ hva₁ n₁ m₁, hord_T ha₃ hva₃ n₃ m₃]
      dsimp only [A₁, B₁]; ring
    have hv_eq : ordPlace v V = A₂ * α + B₂ * β := by
      dsimp only [V]
      rw [ordPlace_div_eq_sub v (neg_ne_zero.mpr hT₂) hT₃, ordPlace_neg v hT₂,
        hord_T ha₂ hva₂ n₂ m₂, hord_T ha₃ hva₃ n₃ m₃]
      dsimp only [A₂, B₂]; ring
    have hcramer₁ : B₂ * ordPlace v U - B₁ * ordPlace v V = Δ * α := by
      rw [hu_eq, hv_eq]; dsimp only [Δ, trinomialExpDet, A₁, B₁, A₂, B₂]; ring
    have hcramer₂ : A₁ * ordPlace v V - A₂ * ordPlace v U = Δ * β := by
      rw [hu_eq, hv_eq]; dsimp only [Δ, trinomialExpDet, A₁, B₁, A₂, B₂]; ring
    rcases ordPlace_add_eq_one_trichotomy v hU_ne hV_ne hUV with
      ⟨hu0, _⟩ | ⟨hv0, _⟩ | ⟨huv, _⟩
    · refine ⟨by rw [hu0]; exact dvd_zero _, ?_⟩
      rw [hu0, mul_zero, zero_sub] at hcramer₁
      rw [hu0, mul_zero, sub_zero] at hcramer₂
      have hdvd_B1 : Δ ∣ B₁ * ordPlace v V := ⟨-α, by linear_combination -hcramer₁⟩
      have hdvd_A1 : Δ ∣ A₁ * ordPlace v V := ⟨β, hcramer₂⟩
      have hd13 := dvd_of_det_dvd_mul_pair hΔ hg13_dvd hdvd_A1 hdvd_B1
      exact dvd_trans (natCast_dvd_of_dvd (Nat.gcd_dvd_left _ _)) hd13
    · refine ⟨?_, by rw [hv0]; exact dvd_zero _⟩
      rw [hv0, mul_zero, sub_zero] at hcramer₁
      rw [hv0, mul_zero, zero_sub] at hcramer₂
      have hdvd_B2 : Δ ∣ B₂ * ordPlace v U := ⟨α, hcramer₁⟩
      have hdvd_A2 : Δ ∣ A₂ * ordPlace v U := ⟨-β, by linear_combination -hcramer₂⟩
      have hd23 := dvd_of_det_dvd_mul_pair hΔ hg23_dvd hdvd_A2 hdvd_B2
      exact dvd_trans (natCast_dvd_of_dvd (Nat.gcd_dvd_left _ _)) hd23
    · rw [← huv] at hcramer₁ hcramer₂
      have hdvd_B12 : Δ ∣ (B₁ - B₂) * ordPlace v U :=
        ⟨-α, by linear_combination -hcramer₁⟩
      have hdvd_A12 : Δ ∣ (A₁ - A₂) * ordPlace v U :=
        ⟨β, by linear_combination hcramer₂⟩
      have hd12_raw := dvd_of_det_dvd_mul_pair hΔ hg12_dvd hdvd_A12 hdvd_B12
      rw [hA12_eq, hB12_eq] at hd12_raw
      have hU_dvd : ((trinomialPivotDivisorU n₁ m₁ n₂ m₂ n₃ m₃ : ℕ) : ℤ) ∣ ordPlace v U :=
        dvd_trans (natCast_dvd_of_dvd (Nat.gcd_dvd_right _ _)) hd12_raw
      have hV_dvd : ((trinomialPivotDivisorV n₁ m₁ n₂ m₂ n₃ m₃ : ℕ) : ℤ) ∣ ordPlace v V := by
        rw [← huv]
        exact dvd_trans (natCast_dvd_of_dvd (Nat.gcd_dvd_right _ _)) hd12_raw
      exact ⟨hU_dvd, hV_dvd⟩
  exact ⟨hUV,
    ⟨hU_ne, fun v hv => (hord_both v hv).1⟩,
    ⟨hV_ne, fun v hv => (hord_both v hv).2⟩⟩
private lemma absoluteLogHeight_zpow {K : Type*} [Field K] [NumberField K]
    (x : K) (k : ℤ) :
    absoluteLogHeight (x ^ k) = (k.natAbs : ℝ) * absoluteLogHeight x := by
  rcases Int.eq_nat_or_neg k with ⟨d, rfl | rfl⟩
  · rw [Int.natAbs_natCast, zpow_natCast, absoluteLogHeight_pow]
  · rw [Int.natAbs_neg, Int.natAbs_natCast, zpow_neg, zpow_natCast,
      absoluteLogHeight_inv, absoluteLogHeight_pow]

private lemma cramer_height_recovery {K : Type*} [Field K] [NumberField K]
    {n₁ m₁ n₂ m₂ n₃ m₃ : ℕ}
    (hΔ : trinomialExpDet n₁ m₁ n₂ m₂ n₃ m₃ ≠ 0)
    {a₁ a₂ a₃ : K} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (ha₃ : a₃ ≠ 0) :
    ∃ (K₀ K₁ : ℝ), 0 ≤ K₀ ∧ 0 ≤ K₁ ∧
      ∀ {x y : K}, x ≠ 0 → y ≠ 0 →
        let U := -(a₁ * x ^ n₁ * y ^ m₁) / (a₃ * x ^ n₃ * y ^ m₃)
        let V := -(a₂ * x ^ n₂ * y ^ m₂) / (a₃ * x ^ n₃ * y ^ m₃)
        max (absoluteLogHeight x) (absoluteLogHeight y) ≤
          K₀ + K₁ * max (absoluteLogHeight U) (absoluteLogHeight V) := by
  let A₁ : ℤ := (n₁ : ℤ) - (n₃ : ℤ)
  let B₁ : ℤ := (m₁ : ℤ) - (m₃ : ℤ)
  let A₂ : ℤ := (n₂ : ℤ) - (n₃ : ℤ)
  let B₂ : ℤ := (m₂ : ℤ) - (m₃ : ℤ)
  let Δ : ℤ := trinomialExpDet n₁ m₁ n₂ m₂ n₃ m₃
  let H_c : ℝ := 1 + absoluteLogHeight (-a₃ / a₁) + absoluteLogHeight (-a₃ / a₂)
  let E_max : ℝ := ((A₁.natAbs + B₁.natAbs + A₂.natAbs + B₂.natAbs : ℕ) : ℝ)
  have hHc_nn : 0 ≤ H_c := by
    have h1 := absoluteLogHeight_nonneg (-a₃ / a₁)
    have h2 := absoluteLogHeight_nonneg (-a₃ / a₂)
    dsimp only [H_c]; linarith
  have hE_nn : 0 ≤ E_max := Nat.cast_nonneg _
  refine ⟨1 + E_max * H_c, E_max, by positivity, hE_nn, fun {x y} hx hy => ?_⟩
  intro U V
  have hlog2_le : Real.log 2 ≤ 1 := by
    have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    exact (Real.log_le_iff_le_exp (by norm_num)).mpr this
  let U' : K := (-a₃ / a₁) * U
  let V' : K := (-a₃ / a₂) * V
  have hx3 : x ^ n₃ ≠ 0 := pow_ne_zero n₃ hx
  have hy3 : y ^ m₃ ≠ 0 := pow_ne_zero m₃ hy
  have hU'_eq : U' = x ^ A₁ * y ^ B₁ := by
    dsimp only [U', U, A₁, B₁]
    rw [zpow_sub₀ hx, zpow_sub₀ hy, zpow_natCast, zpow_natCast, zpow_natCast, zpow_natCast]
    field_simp [ha₁, ha₃, hx3, hy3]
  have hV'_eq : V' = x ^ A₂ * y ^ B₂ := by
    dsimp only [V', V, A₂, B₂]
    rw [zpow_sub₀ hx, zpow_sub₀ hy, zpow_natCast, zpow_natCast, zpow_natCast, zpow_natCast]
    field_simp [ha₂, ha₃, hx3, hy3]
  have hx_Δ : x ^ Δ = U' ^ B₂ * V' ^ (-B₁) := by
    calc
      x ^ Δ
        = x ^ (A₁ * B₂ + A₂ * (-B₁)) * y ^ (B₁ * B₂ + B₂ * (-B₁)) := by
            have hx_exp : A₁ * B₂ + A₂ * (-B₁) = Δ := by
              dsimp only [Δ, trinomialExpDet, A₁, B₁, A₂, B₂]; ring
            have hy_exp : B₁ * B₂ + B₂ * (-B₁) = 0 := by ring
            rw [hx_exp, hy_exp, zpow_zero, mul_one]
      _ = (x ^ (A₁ * B₂) * y ^ (B₁ * B₂)) * (x ^ (A₂ * (-B₁)) * y ^ (B₂ * (-B₁))) := by
            rw [zpow_add₀ hx, zpow_add₀ hy]; ring
      _ = (x ^ A₁ * y ^ B₁) ^ B₂ * (x ^ A₂ * y ^ B₂) ^ (-B₁) := by
            rw [mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul]
      _ = U' ^ B₂ * V' ^ (-B₁) := by rw [← hU'_eq, ← hV'_eq]
  have hy_Δ : y ^ Δ = U' ^ (-A₂) * V' ^ A₁ := by
    calc
      y ^ Δ
        = x ^ (A₁ * (-A₂) + A₂ * A₁) * y ^ (B₁ * (-A₂) + B₂ * A₁) := by
            have hx_exp : A₁ * (-A₂) + A₂ * A₁ = 0 := by ring
            have hy_exp : B₁ * (-A₂) + B₂ * A₁ = Δ := by
              dsimp only [Δ, trinomialExpDet, A₁, B₁, A₂, B₂]; ring
            rw [hx_exp, hy_exp, zpow_zero, one_mul]
      _ = (x ^ (A₁ * (-A₂)) * y ^ (B₁ * (-A₂))) * (x ^ (A₂ * A₁) * y ^ (B₂ * A₁)) := by
            rw [zpow_add₀ hx, zpow_add₀ hy]; ring
      _ = (x ^ A₁ * y ^ B₁) ^ (-A₂) * (x ^ A₂ * y ^ B₂) ^ A₁ := by
            rw [mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul]
      _ = U' ^ (-A₂) * V' ^ A₁ := by rw [← hU'_eq, ← hV'_eq]
  let M_UV : ℝ := max (absoluteLogHeight U) (absoluteLogHeight V)
  have hM_nn : 0 ≤ M_UV := le_trans (absoluteLogHeight_nonneg U) (le_max_left _ _)
  have hU'_ht : absoluteLogHeight U' ≤ H_c + M_UV := by
    have h1 := absoluteLogHeight_mul_le (-a₃ / a₁) U
    have h2 : absoluteLogHeight U ≤ M_UV := le_max_left _ _
    have h3 := absoluteLogHeight_nonneg (-a₃ / a₂)
    dsimp only [H_c]
    linarith
  have hV'_ht : absoluteLogHeight V' ≤ H_c + M_UV := by
    have h1 := absoluteLogHeight_mul_le (-a₃ / a₂) V
    have h2 : absoluteLogHeight V ≤ M_UV := le_max_right _ _
    have h3 := absoluteLogHeight_nonneg (-a₃ / a₁)
    dsimp only [H_c]
    linarith
  have hΔ_ge1 : (1 : ℝ) ≤ (Δ.natAbs : ℝ) := by
    exact_mod_cast (Int.natAbs_pos.mpr hΔ)
  have hpair_le :
      ∀ (p q : ℤ), ((p.natAbs : ℝ) + (q.natAbs : ℝ)) ≤ E_max →
        absoluteLogHeight (U' ^ p * V' ^ q) ≤ (1 + E_max * H_c) + E_max * M_UV := by
    intro p q hpq
    have hm := absoluteLogHeight_mul_le (U' ^ p) (V' ^ q)
    rw [absoluteLogHeight_zpow, absoluteLogHeight_zpow] at hm
    have hp_nn : (0 : ℝ) ≤ (p.natAbs : ℝ) := Nat.cast_nonneg _
    have hq_nn : (0 : ℝ) ≤ (q.natAbs : ℝ) := Nat.cast_nonneg _
    have hsum_nn : 0 ≤ H_c + M_UV := add_nonneg hHc_nn hM_nn
    have hm1 : (p.natAbs : ℝ) * absoluteLogHeight U' ≤ (p.natAbs : ℝ) * (H_c + M_UV) :=
      mul_le_mul_of_nonneg_left hU'_ht hp_nn
    have hm2 : (q.natAbs : ℝ) * absoluteLogHeight V' ≤ (q.natAbs : ℝ) * (H_c + M_UV) :=
      mul_le_mul_of_nonneg_left hV'_ht hq_nn
    have hm3 : ((p.natAbs : ℝ) + (q.natAbs : ℝ)) * (H_c + M_UV) ≤ E_max * (H_c + M_UV) :=
      mul_le_mul_of_nonneg_right hpq hsum_nn
    linarith
  have hx_ht : absoluteLogHeight x ≤ (1 + E_max * H_c) + E_max * M_UV := by
    have h1 : absoluteLogHeight x ≤ (Δ.natAbs : ℝ) * absoluteLogHeight x := by
      have hx_nn := absoluteLogHeight_nonneg x
      nlinarith only [hΔ_ge1, hx_nn]
    rw [← absoluteLogHeight_zpow x Δ, hx_Δ] at h1
    refine h1.trans (hpair_le B₂ (-B₁) ?_)
    rw [Int.natAbs_neg]; dsimp only [E_max]; push_cast
    linarith [Nat.cast_nonneg (α := ℝ) A₁.natAbs, Nat.cast_nonneg (α := ℝ) A₂.natAbs]
  have hy_ht : absoluteLogHeight y ≤ (1 + E_max * H_c) + E_max * M_UV := by
    have h1 : absoluteLogHeight y ≤ (Δ.natAbs : ℝ) * absoluteLogHeight y := by
      have hy_nn := absoluteLogHeight_nonneg y
      nlinarith only [hΔ_ge1, hy_nn]
    rw [← absoluteLogHeight_zpow y Δ, hy_Δ] at h1
    refine h1.trans (hpair_le (-A₂) A₁ ?_)
    rw [Int.natAbs_neg]; dsimp only [E_max]; push_cast
    linarith [Nat.cast_nonneg (α := ℝ) B₁.natAbs, Nat.cast_nonneg (α := ℝ) B₂.natAbs]
  exact max_le hx_ht hy_ht
private lemma cramer_one_pole_pivot_siegel_subexponential.{u}
    {K : Type u} [Field K] [NumberField K]
    {n₁ m₁ n₂ m₂ n₃ m₃ : ℕ}
    (hΔ : trinomialExpDet n₁ m₁ n₂ m₂ n₃ m₃ ≠ 0)
    (hqU : 2 ≤ trinomialPivotDivisorU n₁ m₁ n₂ m₂ n₃ m₃)
    (hqV : 2 ≤ trinomialPivotDivisorV n₁ m₁ n₂ m₂ n₃ m₃)
    (hsum : 5 ≤ trinomialPivotDivisorU n₁ m₁ n₂ m₂ n₃ m₃ +
      trinomialPivotDivisorV n₁ m₁ n₂ m₂ n₃ m₃)
    {a₁ a₂ a₃ : K} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (ha₃ : a₃ ≠ 0) :
    let T_bad := trinomialCoeffSupport ha₁ ha₂ ha₃
    ∃ (C₀ C₁ : ℝ), 0 < C₀ ∧ 0 < C₁ ∧
      ∀ (S : Finset (FinitePlace K)) {x y : K},
        x ≠ 0 → y ≠ 0 →
        a₁ * x ^ n₁ * y ^ m₁ + a₂ * x ^ n₂ * y ^ m₂ + a₃ * x ^ n₃ * y ^ m₃ = 0 →
        IsSIntegral (S ∪ T_bad) (-(a₁ * x ^ n₁ * y ^ m₁) / (a₃ * x ^ n₃ * y ^ m₃)) →
        IsSIntegral (S ∪ T_bad) (-(a₂ * x ^ n₂ * y ^ m₂) / (a₃ * x ^ n₃ * y ^ m₃)) →
        let W₀ := max (siegelLogConductor S) 16
        max (absoluteLogHeight x) (absoluteLogHeight y) ≤
          C₀ * Real.exp (C₁ * subexpPsi W₀) := by
  intro T_bad
  obtain ⟨B₀, B₁, hB₀, hB₁, hB_bd⟩ :=
    kummer_etale_belyi_one_pole_subexponential hqU hqV hsum T_bad
  obtain ⟨K₀, K₁, hK₀, hK₁, hrec⟩ := cramer_height_recovery hΔ ha₁ ha₂ ha₃
  refine ⟨1 + K₀ + K₁ * B₀, B₁, by positivity, hB₁,
    fun S {x y} hx hy heq hU_int hV_int => ?_⟩
  intro W₀
  obtain ⟨hUV, hU_div, hV_div⟩ := cramer_pivot_divisible_outside hΔ ha₁ ha₂ ha₃ hx hy heq
  have hUV_ht := hB_bd S _ _ hUV hU_int hV_int hU_div hV_div
  have hxy_ht := hrec hx hy
  have hexp_ge1 : 1 ≤ Real.exp (B₁ * subexpPsi W₀) := by
    have hpsi2 := subexpPsi_ge_2 (le_max_right (siegelLogConductor S) 16)
    exact Real.one_le_exp (mul_nonneg hB₁.le (by linarith))
  have hmul : K₁ * max (absoluteLogHeight (-(a₁ * x ^ n₁ * y ^ m₁) / (a₃ * x ^ n₃ * y ^ m₃)))
        (absoluteLogHeight (-(a₂ * x ^ n₂ * y ^ m₂) / (a₃ * x ^ n₃ * y ^ m₃))) ≤
      (K₁ * B₀) * Real.exp (B₁ * subexpPsi W₀) := by
    have := mul_le_mul_of_nonneg_left hUV_ht hK₁
    linarith
  have hK₀_le : (1 + K₀) ≤ (1 + K₀) * Real.exp (B₁ * subexpPsi W₀) := by
    nlinarith only [hK₀, hexp_ge1]
  linarith

private lemma cramer_two_poles_pivot_siegel_subexponential.{u}
    {K : Type u} [Field K] [NumberField K]
    {n₁ m₁ n₂ m₂ n₃ m₃ : ℕ}
    (hΔ : trinomialExpDet n₁ m₁ n₂ m₂ n₃ m₃ ≠ 0)
    (hqV : 2 ≤ trinomialPivotDivisorV n₁ m₁ n₂ m₂ n₃ m₃)
    {a₁ a₂ a₃ : K} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (ha₃ : a₃ ≠ 0) :
    let T_bad := trinomialCoeffSupport ha₁ ha₂ ha₃
    ∃ (C₀ C₁ : ℝ), 0 < C₀ ∧ 0 < C₁ ∧
      ∀ (S : Finset (FinitePlace K)) {x y : K},
        x ≠ 0 → y ≠ 0 →
        a₁ * x ^ n₁ * y ^ m₁ + a₂ * x ^ n₂ * y ^ m₂ + a₃ * x ^ n₃ * y ^ m₃ = 0 →
        IsSUnit (S ∪ T_bad) (-(a₁ * x ^ n₁ * y ^ m₁) / (a₃ * x ^ n₃ * y ^ m₃)) →
        let W₀ := max (siegelLogConductor S) 16
        max (absoluteLogHeight x) (absoluteLogHeight y) ≤
          C₀ * Real.exp (C₁ * subexpPsi W₀) := by
  intro T_bad
  obtain ⟨B₀, B₁, hB₀, hB₁, hB_bd⟩ :=
    kummer_etale_belyi_two_poles_subexponential hqV T_bad
  obtain ⟨K₀, K₁, hK₀, hK₁, hrec⟩ := cramer_height_recovery hΔ ha₁ ha₂ ha₃
  refine ⟨1 + K₀ + K₁ * B₀, B₁, by positivity, hB₁,
    fun S {x y} hx hy heq hU_unit => ?_⟩
  intro W₀
  obtain ⟨hUV, _, hV_div⟩ := cramer_pivot_divisible_outside hΔ ha₁ ha₂ ha₃ hx hy heq
  have hUV_ht := hB_bd S _ _ hUV hU_unit hV_div
  have hxy_ht := hrec hx hy
  have hexp_ge1 : 1 ≤ Real.exp (B₁ * subexpPsi W₀) := by
    have hpsi2 := subexpPsi_ge_2 (le_max_right (siegelLogConductor S) 16)
    exact Real.one_le_exp (mul_nonneg hB₁.le (by linarith))
  have hmul : K₁ * max (absoluteLogHeight (-(a₁ * x ^ n₁ * y ^ m₁) / (a₃ * x ^ n₃ * y ^ m₃)))
        (absoluteLogHeight (-(a₂ * x ^ n₂ * y ^ m₂) / (a₃ * x ^ n₃ * y ^ m₃))) ≤
      (K₁ * B₀) * Real.exp (B₁ * subexpPsi W₀) := by
    have := mul_le_mul_of_nonneg_left hUV_ht hK₁
    linarith
  have hK₀_le : (1 + K₀) ≤ (1 + K₀) * Real.exp (B₁ * subexpPsi W₀) := by
    nlinarith only [hK₀, hexp_ge1]
  linarith

private lemma isSUnit_pow {K : Type*} [Field K] [NumberField K]
    {S : Finset (FinitePlace K)} {x : K} (hx : IsSUnit S x) (n : ℕ) :
    IsSUnit S (x ^ n) :=
  ⟨pow_ne_zero n hx.1, fun v hv => by rw [map_pow, hx.2 v hv, one_pow]⟩

/-- **Sub-Exponential Effective Siegel Theorem for `S`-Unit Torus Points on General Trinomial Curves**:
For any algebraic number field `K`, any non-degenerate exponent triple
`(n₁, m₁), (n₂, m₂), (n₃, m₃) ∈ ℕ²` satisfying `trinomialExpDet n₁ m₁ n₂ m₂ n₃ m₃ ≠ 0`, and any
nonzero coefficients `a₁, a₂, a₃ ∈ K \ {0}`, there exist positive constants `C₀, C₁ > 0`
(independent of `S`, `x`, `y`, class numbers, and regulators) such that for every finite set
`S : Finset (FinitePlace K)` and every `S`-unit point `(x, y) ∈ (𝓞_{K, S}ˣ)²` on
`a₁ x^{n₁} y^{m₁} + a₂ x^{n₂} y^{m₂} + a₃ x^{n₃} y^{m₃} = 0`,
`max (absoluteLogHeight x) (absoluteLogHeight y) ≤ C₀ * exp (C₁ * subexpPsi (max (siegelLogConductor S) 16))`.

Holds unconditionally for all `Δ ≠ 0` without any Belyi exponent restriction on `(q_U, q_V)`, in
contrast to general four-or-more-term curves `Z ⊂ 𝔾_m²` where effective `S`-unit bounds are
equivalent to the `abc` conjecture (Corvaja, Lombardo, and Zannier, `arXiv:2411.17930v2`, 2024,
Remark 1.5, p. 3). -/
theorem trinomial_curve_sunit_torus_siegel_subexponential
    {K : Type*} [Field K] [NumberField K]
    {n₁ m₁ n₂ m₂ n₃ m₃ : ℕ}
    (hΔ : trinomialExpDet n₁ m₁ n₂ m₂ n₃ m₃ ≠ 0)
    {a₁ a₂ a₃ : K} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (ha₃ : a₃ ≠ 0) :
    ∃ (C₀ C₁ : ℝ), 0 < C₀ ∧ 0 < C₁ ∧
      ∀ (S : Finset (FinitePlace K)) (x y : K),
        IsSUnit S x →
        IsSUnit S y →
        a₁ * x ^ n₁ * y ^ m₁ + a₂ * x ^ n₂ * y ^ m₂ + a₃ * x ^ n₃ * y ^ m₃ = 0 →
        let W₀ := max (siegelLogConductor S) 16
        max (absoluteLogHeight x) (absoluteLogHeight y) ≤
          C₀ * Real.exp (C₁ * subexpPsi W₀) := by
  let T_bad : Finset (FinitePlace K) := trinomialCoeffSupport ha₁ ha₂ ha₃
  have ha₁_tb : IsSUnit T_bad a₁ :=
    (isSUnit_sUnitSupport ha₁).mono (Finset.subset_union_left.trans Finset.subset_union_left)
  have ha₂_tb : IsSUnit T_bad a₂ :=
    (isSUnit_sUnitSupport ha₂).mono (Finset.subset_union_right.trans Finset.subset_union_left)
  have ha₃_tb : IsSUnit T_bad a₃ :=
    (isSUnit_sUnitSupport ha₃).mono Finset.subset_union_right
  let d_K : ℕ := Module.finrank ℚ K
  obtain ⟨C_abc, hCabc_eq, hCabc_pos⟩ :
      ∃ c : ℝ, c = uniformAbcConst d_K ∧ 0 < c := ⟨_, rfl, uniformAbcConst_pos d_K⟩
  let D_K : ℝ := |(NumberField.discr K : ℝ)| ^ (C_abc / (d_K : ℝ))
  have hDK_pos : 0 < D_K := by
    have hd1 : (0 : ℝ) < |(NumberField.discr K : ℝ)| := by
      have h1 : (1 : ℤ) ≤ |NumberField.discr K| := Int.one_le_abs (NumberField.discr_ne_zero K)
      have h2 : (1 : ℝ) ≤ |(NumberField.discr K : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast h1
      linarith
    exact Real.rpow_pos_of_pos hd1 _
  let B_bad : ℝ := siegelLogConductor T_bad
  have hB_nn : 0 ≤ B_bad := siegelLogConductor_nonneg T_bad
  let M_aff : ℝ := (1 + B_bad + 1) * (2 * (1 + B_bad + 1) + 1)
  have hMaff_pos : 0 < M_aff := by dsimp only [M_aff]; nlinarith only [hB_nn]
  obtain ⟨K₀, K₁, hK₀, hK₁, hrec⟩ := cramer_height_recovery hΔ ha₁ ha₂ ha₃
  let C₁ : ℝ := C_abc * M_aff
  let C₀ : ℝ := 1 + K₀ + K₁ * (1 + D_K)
  refine ⟨C₀, C₁, by positivity, mul_pos hCabc_pos hMaff_pos,
    fun S x y hx_su hy_su heq => ?_⟩
  intro W₀
  let S' : Finset (FinitePlace K) := S ∪ T_bad
  have hx' : IsSUnit S' x := hx_su.mono Finset.subset_union_left
  have hy' : IsSUnit S' y := hy_su.mono Finset.subset_union_left
  let T₁ : K := a₁ * x ^ n₁ * y ^ m₁
  let T₂ : K := a₂ * x ^ n₂ * y ^ m₂
  let T₃ : K := a₃ * x ^ n₃ * y ^ m₃
  have hT₁_su : IsSUnit S' T₁ :=
    ((ha₁_tb.mono Finset.subset_union_right).mul (isSUnit_pow hx' n₁)).mul (isSUnit_pow hy' m₁)
  have hT₂_su : IsSUnit S' T₂ :=
    ((ha₂_tb.mono Finset.subset_union_right).mul (isSUnit_pow hx' n₂)).mul (isSUnit_pow hy' m₂)
  have hT₃_su : IsSUnit S' T₃ :=
    ((ha₃_tb.mono Finset.subset_union_right).mul (isSUnit_pow hx' n₃)).mul (isSUnit_pow hy' m₃)
  let U : K := -T₁ / T₃
  let V : K := -T₂ / T₃
  have hUV : U + V = 1 := by
    dsimp only [U, V]
    rw [← add_div, div_eq_one_iff_eq hT₃_su.1]
    dsimp only [T₁, T₂, T₃]; linear_combination -heq
  have h1_sub_U : 1 - U = V := by rw [← hUV]; ring
  have hU_su : IsSUnit S' U := (hT₁_su.neg).div hT₃_su
  have hV_su : IsSUnit S' V := (hT₂_su.neg).div hT₃_su
  have h1U_su : IsSUnit S' (1 - U) := by rwa [h1_sub_U]
  have hU_ne1 : U ≠ 1 := fun h => hV_su.1 (by rw [← h1_sub_U, h, sub_self])
  have habc := uniform_number_field_abc_discriminant_polynomial d_K le_rfl hU_su.1 hU_ne1
  rw [← hCabc_eq] at habc
  have hrad : logarithmicRadical U ≤ 1 * siegelLogConductor S + B_bad := by
    have h1 := logarithmicRadical_le_siegelLogConductor hU_su.1 hU_ne1 hU_su h1U_su
    have h2 := siegelLogConductor_union_le S T_bad
    dsimp only [S', B_bad] at h1 ⊢; linarith
  have hpsi_le : subexpPsi (max (logarithmicRadical U) 16) ≤ M_aff * subexpPsi W₀ :=
    subexpPsi_affine_le (by norm_num) hB_nn hrad
  have hexp_le :
      Real.exp (C_abc * subexpPsi (max (logarithmicRadical U) 16)) ≤
        Real.exp (C₁ * subexpPsi W₀) := by
    refine Real.exp_le_exp.mpr ?_
    have := mul_le_mul_of_nonneg_left hpsi_le hCabc_pos.le
    dsimp only [C₁]; linarith
  have hU_ht : absoluteLogHeight U ≤ D_K * Real.exp (C₁ * subexpPsi W₀) :=
    habc.trans (mul_le_mul_of_nonneg_left hexp_le hDK_pos.le)
  have hlog2_le : Real.log 2 ≤ 1 := by
    have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    exact (Real.log_le_iff_le_exp (by norm_num)).mpr this
  have hV_ht : absoluteLogHeight V ≤ 1 + absoluteLogHeight U := by
    rw [← h1_sub_U]
    have h1 := absoluteLogHeight_sub_le (1 : K) U
    rw [absoluteLogHeight_one] at h1
    linarith
  have hexp_ge1 : 1 ≤ Real.exp (C₁ * subexpPsi W₀) := by
    have hpsi2 := subexpPsi_ge_2 (le_max_right (siegelLogConductor S) 16)
    exact Real.one_le_exp (mul_nonneg (mul_pos hCabc_pos hMaff_pos).le (by linarith))
  have hUV_max : max (absoluteLogHeight U) (absoluteLogHeight V) ≤
      (1 + D_K) * Real.exp (C₁ * subexpPsi W₀) := by
    have h1_le : (1 : ℝ) ≤ 1 * Real.exp (C₁ * subexpPsi W₀) := by linarith
    refine max_le ?_ ?_ <;> linarith
  have hxy_ht := hrec hx_su.1 hy_su.1
  have hmul : K₁ * max (absoluteLogHeight U) (absoluteLogHeight V) ≤
      (K₁ * (1 + D_K)) * Real.exp (C₁ * subexpPsi W₀) := by
    have := mul_le_mul_of_nonneg_left hUV_max hK₁
    linarith
  have hK₀_le : (1 + K₀) ≤ (1 + K₀) * Real.exp (C₁ * subexpPsi W₀) := by
    nlinarith only [hK₀, hexp_ge1]
  dsimp only [C₀]
  linarith
/-! ## Section 3: True `S`-Integral Siegel Theorems for Normalized Newton-Polygon Trinomial Curves -/

/-- Newton-polygon one-pole-branch pivot divisibility pair `(q_U, q_V)` for true `S`-integral
points `(x, y) ∈ 𝓞_{K, S}²` on `a₁ x^n + a₂ x^r y^s + a₃ y^m = 0`:
pivots on `a₁ x^n` when `n ≤ r`, on `a₃ y^m` when `r < n` and `m ≤ s`, and on `a₂ x^r y^s`
in the concave interior regime `r < n`, `s < m`, `r m + s n < n m`. -/
def newtonOnePolePivotDivisors (n r s m : ℕ) : ℕ × ℕ :=
  if n ≤ r then
    (trinomialPivotDivisorU r s 0 m n 0, trinomialPivotDivisorV r s 0 m n 0)
  else if m ≤ s then
    (trinomialPivotDivisorU n 0 r s 0 m, trinomialPivotDivisorV n 0 r s 0 m)
  else
    (trinomialPivotDivisorU n 0 0 m r s, trinomialPivotDivisorV n 0 0 m r s)

private lemma normalized_trinomial_zero_or {K : Type*} [Field K]
    {n r s m : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) (hs : 1 ≤ s) (hm : 1 ≤ m)
    {a₁ a₂ a₃ x y : K} (ha₁ : a₁ ≠ 0) (ha₃ : a₃ ≠ 0)
    (heq : a₁ * x ^ n + a₂ * x ^ r * y ^ s + a₃ * y ^ m = 0) :
    (x = 0 ∧ y = 0) ∨ (x ≠ 0 ∧ y ≠ 0) := by
  by_cases hx : x = 0
  · left
    refine ⟨hx, ?_⟩
    rw [hx, zero_pow (by omega : n ≠ 0), zero_pow (by omega : r ≠ 0)] at heq
    simp only [mul_zero, zero_mul, zero_add] at heq
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp heq).resolve_left ha₃)
  · by_cases hy : y = 0
    · left
      refine ⟨?_, hy⟩
      rw [hy, zero_pow (by omega : s ≠ 0), zero_pow (by omega : m ≠ 0)] at heq
      simp only [mul_zero, add_zero] at heq
      exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp heq).resolve_left ha₁)
    · exact Or.inr ⟨hx, hy⟩

private lemma newton_trinomial_local_tie_trichotomy {K : Type*} [Field K] [NumberField K]
    {n r s m : ℕ}
    {a₁ a₂ a₃ x y : K} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (ha₃ : a₃ ≠ 0)
    (hx : x ≠ 0) (hy : y ≠ 0)
    (heq : a₁ * x ^ n + a₂ * x ^ r * y ^ s + a₃ * y ^ m = 0)
    {v : FinitePlace K} (hv1 : v a₁ = 1) (hv2 : v a₂ = 1) (hv3 : v a₃ = 1) :
    let α := ordPlace v x
    let β := ordPlace v y
    let e₁ := (n : ℤ) * α
    let e₂ := (r : ℤ) * α + (s : ℤ) * β
    let e₃ := (m : ℤ) * β
    (e₁ = e₃ ∧ e₃ ≤ e₂) ∨ (e₂ = e₃ ∧ e₃ < e₁) ∨ (e₁ = e₂ ∧ e₁ < e₃) := by
  let T₁ : K := a₁ * x ^ n
  let T₂ : K := a₂ * x ^ r * y ^ s
  let T₃ : K := a₃ * y ^ m
  have hT₁ : T₁ ≠ 0 := mul_ne_zero ha₁ (pow_ne_zero n hx)
  have hT₂ : T₂ ≠ 0 := mul_ne_zero (mul_ne_zero ha₂ (pow_ne_zero r hx)) (pow_ne_zero s hy)
  have hT₃ : T₃ ≠ 0 := mul_ne_zero ha₃ (pow_ne_zero m hy)
  let U₀ : K := -T₁ / T₃
  let V₀ : K := -T₂ / T₃
  have hU₀ : U₀ ≠ 0 := div_ne_zero (neg_ne_zero.mpr hT₁) hT₃
  have hV₀ : V₀ ≠ 0 := div_ne_zero (neg_ne_zero.mpr hT₂) hT₃
  have hUV₀ : U₀ + V₀ = 1 := by
    dsimp only [U₀, V₀]
    rw [← add_div, div_eq_one_iff_eq hT₃]
    dsimp only [T₁, T₂, T₃]; linear_combination -heq
  have he₁ : ordPlace v T₁ = (n : ℤ) * ordPlace v x := by
    dsimp only [T₁]
    rw [ordPlace_mul v ha₁ (pow_ne_zero n hx), ordPlace_eq_zero_of_apply_eq_one v hv1,
      zero_add, ordPlace_pow v hx n]
  have he₂ : ordPlace v T₂ = (r : ℤ) * ordPlace v x + (s : ℤ) * ordPlace v y := by
    dsimp only [T₂]
    rw [ordPlace_mul v (mul_ne_zero ha₂ (pow_ne_zero r hx)) (pow_ne_zero s hy),
      ordPlace_mul v ha₂ (pow_ne_zero r hx), ordPlace_eq_zero_of_apply_eq_one v hv2,
      zero_add, ordPlace_pow v hx r, ordPlace_pow v hy s]
  have he₃ : ordPlace v T₃ = (m : ℤ) * ordPlace v y := by
    dsimp only [T₃]
    rw [ordPlace_mul v ha₃ (pow_ne_zero m hy), ordPlace_eq_zero_of_apply_eq_one v hv3,
      zero_add, ordPlace_pow v hy m]
  have hu_ord : ordPlace v U₀ = (n : ℤ) * ordPlace v x - (m : ℤ) * ordPlace v y := by
    dsimp only [U₀]
    rw [ordPlace_div_eq_sub v (neg_ne_zero.mpr hT₁) hT₃, ordPlace_neg v hT₁, he₁, he₃]
  have hv_ord :
      ordPlace v V₀ = ((r : ℤ) * ordPlace v x + (s : ℤ) * ordPlace v y) -
        (m : ℤ) * ordPlace v y := by
    dsimp only [V₀]
    rw [ordPlace_div_eq_sub v (neg_ne_zero.mpr hT₂) hT₃, ordPlace_neg v hT₂, he₂, he₃]
  rcases ordPlace_add_eq_one_trichotomy v hU₀ hV₀ hUV₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; rw [hu_ord] at h1; rw [hv_ord] at h2; omega
  · right; left; rw [hv_ord] at h1; rw [hu_ord] at h2; omega
  · right; right; rw [hu_ord, hv_ord] at h1; rw [hu_ord] at h2; omega

private lemma newton_one_pole_ratios_sIntegral {K : Type*} [Field K] [NumberField K]
    {n r s m : ℕ} (hm : 1 ≤ m)
    {a₁ a₂ a₃ x y : K} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (ha₃ : a₃ ≠ 0)
    (hx : x ≠ 0) (hy : y ≠ 0)
    (heq : a₁ * x ^ n + a₂ * x ^ r * y ^ s + a₃ * y ^ m = 0)
    {S : Finset (FinitePlace K)} (hx_int : IsSIntegral S x) (hy_int : IsSIntegral S y) :
    (n ≤ r →
      IsSIntegral (S ∪ trinomialCoeffSupport ha₂ ha₃ ha₁)
        (-(a₂ * x ^ r * y ^ s) / (a₁ * x ^ n * y ^ 0)) ∧
      IsSIntegral (S ∪ trinomialCoeffSupport ha₂ ha₃ ha₁)
        (-(a₃ * x ^ 0 * y ^ m) / (a₁ * x ^ n * y ^ 0))) ∧
    (m ≤ s →
      IsSIntegral (S ∪ trinomialCoeffSupport ha₁ ha₂ ha₃)
        (-(a₁ * x ^ n * y ^ 0) / (a₃ * x ^ 0 * y ^ m)) ∧
      IsSIntegral (S ∪ trinomialCoeffSupport ha₁ ha₂ ha₃)
        (-(a₂ * x ^ r * y ^ s) / (a₃ * x ^ 0 * y ^ m))) ∧
    (r * m + s * n < n * m →
      IsSIntegral (S ∪ trinomialCoeffSupport ha₁ ha₃ ha₂)
        (-(a₁ * x ^ n * y ^ 0) / (a₂ * x ^ r * y ^ s)) ∧
      IsSIntegral (S ∪ trinomialCoeffSupport ha₁ ha₃ ha₂)
        (-(a₃ * x ^ 0 * y ^ m) / (a₂ * x ^ r * y ^ s))) := by
  have hT₁ : a₁ * x ^ n ≠ 0 := mul_ne_zero ha₁ (pow_ne_zero n hx)
  have hT₂ : a₂ * x ^ r * y ^ s ≠ 0 :=
    mul_ne_zero (mul_ne_zero ha₂ (pow_ne_zero r hx)) (pow_ne_zero s hy)
  have hT₃ : a₃ * y ^ m ≠ 0 := mul_ne_zero ha₃ (pow_ne_zero m hy)
  have hloc : ∀ {v : FinitePlace K}, v ∉ S → v a₁ = 1 → v a₂ = 1 → v a₃ = 1 →
      let α := ordPlace v x
      let β := ordPlace v y
      0 ≤ α ∧ 0 ≤ β ∧
        ordPlace v (a₁ * x ^ n) = (n : ℤ) * α ∧
        ordPlace v (a₂ * x ^ r * y ^ s) = (r : ℤ) * α + (s : ℤ) * β ∧
        ordPlace v (a₃ * y ^ m) = (m : ℤ) * β := by
    intro v hvS hv1 hv2 hv3
    refine ⟨(ordPlace_nonneg_iff_apply_le_one v hx).mpr (hx_int v hvS),
      (ordPlace_nonneg_iff_apply_le_one v hy).mpr (hy_int v hvS), ?_, ?_, ?_⟩
    · rw [ordPlace_mul v ha₁ (pow_ne_zero n hx), ordPlace_eq_zero_of_apply_eq_one v hv1,
        zero_add, ordPlace_pow v hx n]
    · rw [ordPlace_mul v (mul_ne_zero ha₂ (pow_ne_zero r hx)) (pow_ne_zero s hy),
        ordPlace_mul v ha₂ (pow_ne_zero r hx), ordPlace_eq_zero_of_apply_eq_one v hv2,
        zero_add, ordPlace_pow v hx r, ordPlace_pow v hy s]
    · rw [ordPlace_mul v ha₃ (pow_ne_zero m hy), ordPlace_eq_zero_of_apply_eq_one v hv3,
        zero_add, ordPlace_pow v hy m]
  refine ⟨fun hnr => ⟨?_, ?_⟩, fun hms => ⟨?_, ?_⟩, fun hconc => ⟨?_, ?_⟩⟩
  · intro v hv
    rw [Finset.mem_union, not_or] at hv
    obtain ⟨hv2, hv3, hv1⟩ := trinomialCoeffSupport_apply_eq_one ha₂ ha₃ ha₁ hv.2
    obtain ⟨hα, hβ, he₁, he₂, he₃⟩ := hloc hv.1 hv1 hv2 hv3
    have htie := newton_trinomial_local_tie_trichotomy ha₁ ha₂ ha₃ hx hy heq hv1 hv2 hv3
    have hle12 : (n : ℤ) * ordPlace v x ≤ (r : ℤ) * ordPlace v x + (s : ℤ) * ordPlace v y := by
      have h1 : (n : ℤ) * ordPlace v x ≤ (r : ℤ) * ordPlace v x :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hnr) hα
      have h2 : 0 ≤ (s : ℤ) * ordPlace v y := mul_nonneg (Nat.cast_nonneg s) hβ
      linarith
    simp only [pow_zero, mul_one]
    refine (ordPlace_nonneg_iff_apply_le_one v (div_ne_zero (neg_ne_zero.mpr hT₂) hT₁)).mp ?_
    rw [ordPlace_div_eq_sub v (neg_ne_zero.mpr hT₂) hT₁, ordPlace_neg v hT₂, he₂, he₁]
    omega
  · intro v hv
    rw [Finset.mem_union, not_or] at hv
    obtain ⟨hv2, hv3, hv1⟩ := trinomialCoeffSupport_apply_eq_one ha₂ ha₃ ha₁ hv.2
    obtain ⟨hα, hβ, he₁, he₂, he₃⟩ := hloc hv.1 hv1 hv2 hv3
    have htie := newton_trinomial_local_tie_trichotomy ha₁ ha₂ ha₃ hx hy heq hv1 hv2 hv3
    have hle12 : (n : ℤ) * ordPlace v x ≤ (r : ℤ) * ordPlace v x + (s : ℤ) * ordPlace v y := by
      have h1 : (n : ℤ) * ordPlace v x ≤ (r : ℤ) * ordPlace v x :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hnr) hα
      have h2 : 0 ≤ (s : ℤ) * ordPlace v y := mul_nonneg (Nat.cast_nonneg s) hβ
      linarith
    simp only [pow_zero, mul_one]
    refine (ordPlace_nonneg_iff_apply_le_one v (div_ne_zero (neg_ne_zero.mpr hT₃) hT₁)).mp ?_
    rw [ordPlace_div_eq_sub v (neg_ne_zero.mpr hT₃) hT₁, ordPlace_neg v hT₃, he₃, he₁]
    rcases htie with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  · intro v hv
    rw [Finset.mem_union, not_or] at hv
    obtain ⟨hv1, hv2, hv3⟩ := trinomialCoeffSupport_apply_eq_one ha₁ ha₂ ha₃ hv.2
    obtain ⟨hα, hβ, he₁, he₂, he₃⟩ := hloc hv.1 hv1 hv2 hv3
    have htie := newton_trinomial_local_tie_trichotomy ha₁ ha₂ ha₃ hx hy heq hv1 hv2 hv3
    have hle32 : (m : ℤ) * ordPlace v y ≤ (r : ℤ) * ordPlace v x + (s : ℤ) * ordPlace v y := by
      have h1 : (m : ℤ) * ordPlace v y ≤ (s : ℤ) * ordPlace v y :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hms) hβ
      have h2 : 0 ≤ (r : ℤ) * ordPlace v x := mul_nonneg (Nat.cast_nonneg r) hα
      linarith
    simp only [pow_zero, mul_one]
    refine (ordPlace_nonneg_iff_apply_le_one v (div_ne_zero (neg_ne_zero.mpr hT₁) hT₃)).mp ?_
    rw [ordPlace_div_eq_sub v (neg_ne_zero.mpr hT₁) hT₃, ordPlace_neg v hT₁, he₁, he₃]
    rcases htie with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  · intro v hv
    rw [Finset.mem_union, not_or] at hv
    obtain ⟨hv1, hv2, hv3⟩ := trinomialCoeffSupport_apply_eq_one ha₁ ha₂ ha₃ hv.2
    obtain ⟨hα, hβ, he₁, he₂, he₃⟩ := hloc hv.1 hv1 hv2 hv3
    have hle32 : (m : ℤ) * ordPlace v y ≤ (r : ℤ) * ordPlace v x + (s : ℤ) * ordPlace v y := by
      have h1 : (m : ℤ) * ordPlace v y ≤ (s : ℤ) * ordPlace v y :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hms) hβ
      have h2 : 0 ≤ (r : ℤ) * ordPlace v x := mul_nonneg (Nat.cast_nonneg r) hα
      linarith
    simp only [pow_zero, mul_one]
    refine (ordPlace_nonneg_iff_apply_le_one v (div_ne_zero (neg_ne_zero.mpr hT₂) hT₃)).mp ?_
    rw [ordPlace_div_eq_sub v (neg_ne_zero.mpr hT₂) hT₃, ordPlace_neg v hT₂, he₂, he₃]
    omega
  · intro v hv
    rw [Finset.mem_union, not_or] at hv
    obtain ⟨hv1, hv3, hv2⟩ := trinomialCoeffSupport_apply_eq_one ha₁ ha₃ ha₂ hv.2
    obtain ⟨hα, hβ, he₁, he₂, he₃⟩ := hloc hv.1 hv1 hv2 hv3
    have htie := newton_trinomial_local_tie_trichotomy ha₁ ha₂ ha₃ hx hy heq hv1 hv2 hv3
    have hle21 : (r : ℤ) * ordPlace v x + (s : ℤ) * ordPlace v y ≤ (n : ℤ) * ordPlace v x := by
      rcases htie with ⟨h13, h32⟩ | ⟨h23, h31⟩ | ⟨h12, _⟩
      · have hconc_z : ((r * m + s * n : ℕ) : ℤ) < ((n * m : ℕ) : ℤ) := by exact_mod_cast hconc
        have hm_pos : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
        have hmul := mul_le_mul_of_nonneg_left (h13.trans_le h32) hm_pos.le
        have hrew : (m : ℤ) * ((r : ℤ) * ordPlace v x + (s : ℤ) * ordPlace v y) =
            ((r * m + s * n : ℕ) : ℤ) * ordPlace v x := by
          push_cast; linear_combination -(s : ℤ) * h13
        have hrewL : (m : ℤ) * ((n : ℤ) * ordPlace v x) = ((n * m : ℕ) : ℤ) * ordPlace v x := by
          push_cast; ring
        rw [hrewL, hrew] at hmul
        have hα0 : ordPlace v x = 0 := by nlinarith only [hmul, hconc_z, hα]
        have hβ0 : ordPlace v y = 0 := by
          rw [hα0, mul_zero] at h13
          nlinarith only [h13, hm_pos]
        rw [hα0, hβ0]; simp
      · omega
      · omega
    simp only [pow_zero, mul_one]
    refine (ordPlace_nonneg_iff_apply_le_one v (div_ne_zero (neg_ne_zero.mpr hT₁) hT₂)).mp ?_
    rw [ordPlace_div_eq_sub v (neg_ne_zero.mpr hT₁) hT₂, ordPlace_neg v hT₁, he₁, he₂]
    omega
  · intro v hv
    rw [Finset.mem_union, not_or] at hv
    obtain ⟨hv1, hv3, hv2⟩ := trinomialCoeffSupport_apply_eq_one ha₁ ha₃ ha₂ hv.2
    obtain ⟨hα, hβ, he₁, he₂, he₃⟩ := hloc hv.1 hv1 hv2 hv3
    have htie := newton_trinomial_local_tie_trichotomy ha₁ ha₂ ha₃ hx hy heq hv1 hv2 hv3
    have hle23 : (r : ℤ) * ordPlace v x + (s : ℤ) * ordPlace v y ≤ (m : ℤ) * ordPlace v y := by
      rcases htie with ⟨h13, h32⟩ | ⟨h23, _⟩ | ⟨h12, h13⟩
      · have hconc_z : ((r * m + s * n : ℕ) : ℤ) < ((n * m : ℕ) : ℤ) := by exact_mod_cast hconc
        have hm_pos : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
        have hmul := mul_le_mul_of_nonneg_left (h13.trans_le h32) hm_pos.le
        have hrew : (m : ℤ) * ((r : ℤ) * ordPlace v x + (s : ℤ) * ordPlace v y) =
            ((r * m + s * n : ℕ) : ℤ) * ordPlace v x := by
          push_cast; linear_combination -(s : ℤ) * h13
        have hrewL : (m : ℤ) * ((n : ℤ) * ordPlace v x) = ((n * m : ℕ) : ℤ) * ordPlace v x := by
          push_cast; ring
        rw [hrewL, hrew] at hmul
        have hα0 : ordPlace v x = 0 := by nlinarith only [hmul, hconc_z, hα]
        have hβ0 : ordPlace v y = 0 := by
          rw [hα0, mul_zero] at h13
          nlinarith only [h13, hm_pos]
        rw [hα0, hβ0]; simp
      · omega
      · omega
    simp only [pow_zero, mul_one]
    refine (ordPlace_nonneg_iff_apply_le_one v (div_ne_zero (neg_ne_zero.mpr hT₃) hT₂)).mp ?_
    rw [ordPlace_div_eq_sub v (neg_ne_zero.mpr hT₃) hT₂, ordPlace_neg v hT₃, he₃, he₂]
    omega
private lemma newton_two_poles_ratio_sUnit {K : Type*} [Field K] [NumberField K]
    {n r s m : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hconv : n * m < r * m + s * n)
    {a₁ a₂ a₃ x y : K} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (ha₃ : a₃ ≠ 0)
    (hx : x ≠ 0) (hy : y ≠ 0)
    (heq : a₁ * x ^ n + a₂ * x ^ r * y ^ s + a₃ * y ^ m = 0)
    {S : Finset (FinitePlace K)} (hx_int : IsSIntegral S x) (hy_int : IsSIntegral S y) :
    IsSUnit (S ∪ trinomialCoeffSupport ha₁ ha₂ ha₃)
      (-(a₁ * x ^ n * y ^ 0) / (a₃ * x ^ 0 * y ^ m)) ∧
    IsSUnit (S ∪ trinomialCoeffSupport ha₃ ha₂ ha₁)
      (-(a₃ * x ^ 0 * y ^ m) / (a₁ * x ^ n * y ^ 0)) := by
  have hT₁ : a₁ * x ^ n ≠ 0 := mul_ne_zero ha₁ (pow_ne_zero n hx)
  have hT₃ : a₃ * y ^ m ≠ 0 := mul_ne_zero ha₃ (pow_ne_zero m hy)
  have heq_ord : ∀ {v : FinitePlace K}, v ∉ S → v a₁ = 1 → v a₂ = 1 → v a₃ = 1 →
      ordPlace v (a₁ * x ^ n) = ordPlace v (a₃ * y ^ m) := by
    intro v hvS hv1 hv2 hv3
    have hα : 0 ≤ ordPlace v x := (ordPlace_nonneg_iff_apply_le_one v hx).mpr (hx_int v hvS)
    have hβ : 0 ≤ ordPlace v y := (ordPlace_nonneg_iff_apply_le_one v hy).mpr (hy_int v hvS)
    have he₁ : ordPlace v (a₁ * x ^ n) = (n : ℤ) * ordPlace v x := by
      rw [ordPlace_mul v ha₁ (pow_ne_zero n hx), ordPlace_eq_zero_of_apply_eq_one v hv1,
        zero_add, ordPlace_pow v hx n]
    have he₃ : ordPlace v (a₃ * y ^ m) = (m : ℤ) * ordPlace v y := by
      rw [ordPlace_mul v ha₃ (pow_ne_zero m hy), ordPlace_eq_zero_of_apply_eq_one v hv3,
        zero_add, ordPlace_pow v hy m]
    have hconv_z : ((n * m : ℕ) : ℤ) < ((r * m + s * n : ℕ) : ℤ) := by exact_mod_cast hconv
    have hr_pos : (0 : ℤ) < (r : ℤ) := by exact_mod_cast hr
    have hs_pos : (0 : ℤ) < (s : ℤ) := by exact_mod_cast hs
    rcases newton_trinomial_local_tie_trichotomy ha₁ ha₂ ha₃ hx hy heq hv1 hv2 hv3 with
      ⟨h13, _⟩ | ⟨h23, h31⟩ | ⟨h12, h13⟩
    · rw [he₁, he₃]; exact h13
    · exfalso
      have hmul := mul_lt_mul_of_pos_left h31 hr_pos
      have hrewR : (r : ℤ) * ((n : ℤ) * ordPlace v x) =
          (((n * m : ℕ) : ℤ) - ((s * n : ℕ) : ℤ)) * ordPlace v y := by
        push_cast; linear_combination (n : ℤ) * h23
      have hrewL : (r : ℤ) * ((m : ℤ) * ordPlace v y) = ((r * m : ℕ) : ℤ) * ordPlace v y := by
        push_cast; ring
      rw [hrewL, hrewR] at hmul
      push_cast at hconv_z hmul
      nlinarith only [hmul, hconv_z, hβ]
    · exfalso
      have hmul := mul_lt_mul_of_pos_left h13 hs_pos
      have hrewR : (s : ℤ) * ((m : ℤ) * ordPlace v y) =
          (((n * m : ℕ) : ℤ) - ((r * m : ℕ) : ℤ)) * ordPlace v x := by
        push_cast; linear_combination -(m : ℤ) * h12
      have hrewL : (s : ℤ) * ((n : ℤ) * ordPlace v x) = ((s * n : ℕ) : ℤ) * ordPlace v x := by
        push_cast; ring
      rw [hrewL, hrewR] at hmul
      push_cast at hconv_z hmul
      nlinarith only [hmul, hconv_z, hα]
  constructor
  · simp only [pow_zero, mul_one]
    refine ⟨div_ne_zero (neg_ne_zero.mpr hT₁) hT₃, fun v hv => ?_⟩
    rw [Finset.mem_union, not_or] at hv
    obtain ⟨hv1, hv2, hv3⟩ := trinomialCoeffSupport_apply_eq_one ha₁ ha₂ ha₃ hv.2
    refine apply_eq_one_of_ordPlace_eq_zero v (div_ne_zero (neg_ne_zero.mpr hT₁) hT₃) ?_
    rw [ordPlace_div_eq_sub v (neg_ne_zero.mpr hT₁) hT₃, ordPlace_neg v hT₁,
      heq_ord hv.1 hv1 hv2 hv3, sub_self]
  · simp only [pow_zero, mul_one]
    refine ⟨div_ne_zero (neg_ne_zero.mpr hT₃) hT₁, fun v hv => ?_⟩
    rw [Finset.mem_union, not_or] at hv
    obtain ⟨hv3, hv2, hv1⟩ := trinomialCoeffSupport_apply_eq_one ha₃ ha₂ ha₁ hv.2
    refine apply_eq_one_of_ordPlace_eq_zero v (div_ne_zero (neg_ne_zero.mpr hT₃) hT₁) ?_
    rw [ordPlace_div_eq_sub v (neg_ne_zero.mpr hT₃) hT₁, ordPlace_neg v hT₃,
      heq_ord hv.1 hv1 hv2 hv3, sub_self]

/-- **One-Pole-Branch Corvaja–Lombardo–Zannier Trinomial Curve Sub-Exponential Siegel Theorem**:
For any algebraic number field `K`, any positive exponents `n, r, s, m ≥ 1` with
`n * m ≠ r * m + s * n` in the one-pole Newton-polygon regime
`n ≤ r ∨ m ≤ s ∨ r * m + s * n < n * m` whose pivot divisibility pair
`(q_U, q_V) = newtonOnePolePivotDivisors n r s m` satisfies `2 ≤ q_U`, `2 ≤ q_V`, and
`5 ≤ q_U + q_V`, and any nonzero coefficients `a₁, a₂, a₃ ∈ K \ {0}`, there exist positive
constants `C₀, C₁ > 0` (independent of `S`, `x`, `y`, class numbers, and regulators) such that
every true `S`-integral solution `(x, y) ∈ 𝓞_{K, S} × 𝓞_{K, S}` to
`a₁ * x ^ n + a₂ * x ^ r * y ^ s + a₃ * y ^ m = 0` satisfies
`max (absoluteLogHeight x) (absoluteLogHeight y) ≤ C₀ * exp (C₁ * subexpPsi (max (siegelLogConductor S) 16))`.

Upgrades the qualitative Baker-type decidability theorem of Corvaja, Lombardo, and Zannier
(`arXiv:2411.17930v2`, Dec 2024, Theorem 1.14, one-pole regime) and Grechuk, Grechuk, and Wilcox
(*J. Number Theory* 253, 2023) to a class-number-free, regulator-free sub-exponential bound over
arbitrary number fields. -/
theorem corvaja_lombardo_zannier_trinomial_one_pole_siegel_subexponential.{u}
    {K : Type u} [Field K] [NumberField K]
    {n r s m : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) (hs : 1 ≤ s) (hm : 1 ≤ m)
    (hΔ_ne : n * m ≠ r * m + s * n)
    (hreg : n ≤ r ∨ m ≤ s ∨ r * m + s * n < n * m)
    (hqU : 2 ≤ (newtonOnePolePivotDivisors n r s m).1)
    (hqV : 2 ≤ (newtonOnePolePivotDivisors n r s m).2)
    (hsum : 5 ≤ (newtonOnePolePivotDivisors n r s m).1 + (newtonOnePolePivotDivisors n r s m).2)
    {a₁ a₂ a₃ : K} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (ha₃ : a₃ ≠ 0) :
    ∃ (C₀ C₁ : ℝ), 0 < C₀ ∧ 0 < C₁ ∧
      ∀ (S : Finset (FinitePlace K)) (x y : K),
        IsSIntegral S x →
        IsSIntegral S y →
        a₁ * x ^ n + a₂ * x ^ r * y ^ s + a₃ * y ^ m = 0 →
        let W₀ := max (siegelLogConductor S) 16
        max (absoluteLogHeight x) (absoluteLogHeight y) ≤
          C₀ * Real.exp (C₁ * subexpPsi W₀) := by
  have hdet_z : ((n * m : ℕ) : ℤ) ≠ ((r * m + s * n : ℕ) : ℤ) := by exact_mod_cast hΔ_ne
  push_cast at hdet_z
  by_cases hnr : n ≤ r
  · simp only [newtonOnePolePivotDivisors, hnr, ↓reduceIte] at hqU hqV hsum
    have hdet : trinomialExpDet r s 0 m n 0 ≠ 0 := by
      dsimp only [trinomialExpDet]; intro h0; apply hdet_z; linear_combination -h0
    obtain ⟨C₀, C₁, hC₀, hC₁, hbd⟩ :=
      cramer_one_pole_pivot_siegel_subexponential hdet hqU hqV hsum ha₂ ha₃ ha₁
    refine ⟨C₀, C₁, hC₀, hC₁, fun S x y hx_int hy_int heq => ?_⟩
    intro W₀
    rcases normalized_trinomial_zero_or hn hr hs hm ha₁ ha₃ heq with ⟨rfl, rfl⟩ | ⟨hx, hy⟩
    · rw [absoluteLogHeight_zero, max_self]; positivity
    · obtain ⟨h1, _, _⟩ :=
        newton_one_pole_ratios_sIntegral hm ha₁ ha₂ ha₃ hx hy heq hx_int hy_int
      have heq' : a₂ * x ^ r * y ^ s + a₃ * x ^ 0 * y ^ m + a₁ * x ^ n * y ^ 0 = 0 := by
        simp only [pow_zero, mul_one]; linear_combination heq
      exact hbd S hx hy heq' (h1 hnr).1 (h1 hnr).2
  · by_cases hms : m ≤ s
    · simp only [newtonOnePolePivotDivisors, hnr, hms, ↓reduceIte] at hqU hqV hsum
      have hdet : trinomialExpDet n 0 r s 0 m ≠ 0 := by
        dsimp only [trinomialExpDet]; intro h0; apply hdet_z; linear_combination -h0
      obtain ⟨C₀, C₁, hC₀, hC₁, hbd⟩ :=
        cramer_one_pole_pivot_siegel_subexponential hdet hqU hqV hsum ha₁ ha₂ ha₃
      refine ⟨C₀, C₁, hC₀, hC₁, fun S x y hx_int hy_int heq => ?_⟩
      intro W₀
      rcases normalized_trinomial_zero_or hn hr hs hm ha₁ ha₃ heq with ⟨rfl, rfl⟩ | ⟨hx, hy⟩
      · rw [absoluteLogHeight_zero, max_self]; positivity
      · obtain ⟨_, h2, _⟩ :=
          newton_one_pole_ratios_sIntegral hm ha₁ ha₂ ha₃ hx hy heq hx_int hy_int
        have heq' : a₁ * x ^ n * y ^ 0 + a₂ * x ^ r * y ^ s + a₃ * x ^ 0 * y ^ m = 0 := by
          simp only [pow_zero, mul_one]; exact heq
        exact hbd S hx hy heq' (h2 hms).1 (h2 hms).2
    · have hconc : r * m + s * n < n * m := by
        rcases hreg with h | h | h
        · exact absurd h hnr
        · exact absurd h hms
        · exact h
      simp only [newtonOnePolePivotDivisors, hnr, hms, ↓reduceIte] at hqU hqV hsum
      have hdet : trinomialExpDet n 0 0 m r s ≠ 0 := by
        dsimp only [trinomialExpDet]; intro h0; apply hdet_z; linear_combination h0
      obtain ⟨C₀, C₁, hC₀, hC₁, hbd⟩ :=
        cramer_one_pole_pivot_siegel_subexponential hdet hqU hqV hsum ha₁ ha₃ ha₂
      refine ⟨C₀, C₁, hC₀, hC₁, fun S x y hx_int hy_int heq => ?_⟩
      intro W₀
      rcases normalized_trinomial_zero_or hn hr hs hm ha₁ ha₃ heq with ⟨rfl, rfl⟩ | ⟨hx, hy⟩
      · rw [absoluteLogHeight_zero, max_self]; positivity
      · obtain ⟨_, _, h3⟩ :=
          newton_one_pole_ratios_sIntegral hm ha₁ ha₂ ha₃ hx hy heq hx_int hy_int
        have heq' : a₁ * x ^ n * y ^ 0 + a₃ * x ^ 0 * y ^ m + a₂ * x ^ r * y ^ s = 0 := by
          simp only [pow_zero, mul_one]; linear_combination heq
        exact hbd S hx hy heq' (h3 hconc).1 (h3 hconc).2
/-- **Two-Pole-Branch Corvaja–Lombardo–Zannier Trinomial Curve Sub-Exponential Siegel Theorem**:
For any algebraic number field `K`, any exponents `1 ≤ r < n` and `1 ≤ s < m` in the convex
two-pole Newton-polygon regime `n * m < r * m + s * n` satisfying either
`2 ≤ trinomialPivotDivisorV n 0 r s 0 m` or `2 ≤ trinomialPivotDivisorV 0 m r s n 0`, and any
nonzero coefficients `a₁, a₂, a₃ ∈ K \ {0}`, there exist positive constants `C₀, C₁ > 0`
(independent of `S`, `x`, `y`, class numbers, and regulators) such that every true `S`-integral
solution `(x, y) ∈ 𝓞_{K, S} × 𝓞_{K, S}` to `a₁ * x ^ n + a₂ * x ^ r * y ^ s + a₃ * y ^ m = 0`
satisfies
`max (absoluteLogHeight x) (absoluteLogHeight y) ≤ C₀ * exp (C₁ * subexpPsi (max (siegelLogConductor S) 16))`.

Applies even when one of the pivot divisibility exponents equals `1` (where one-pole Belyi descent
fails), because non-Archimedean minimum-tie balancing forces `-(a₁ x^n) / (a₃ y^m)` to be an
`(S ∪ T_bad)`-unit outside the pole locus. -/
theorem corvaja_lombardo_zannier_trinomial_two_poles_siegel_subexponential.{u}
    {K : Type u} [Field K] [NumberField K]
    {n r s m : ℕ} (hr : 1 ≤ r) (hrn : r < n) (hs : 1 ≤ s) (hsm : s < m)
    (hconv : n * m < r * m + s * n)
    (hqV : 2 ≤ trinomialPivotDivisorV n 0 r s 0 m ∨ 2 ≤ trinomialPivotDivisorV 0 m r s n 0)
    {a₁ a₂ a₃ : K} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (ha₃ : a₃ ≠ 0) :
    ∃ (C₀ C₁ : ℝ), 0 < C₀ ∧ 0 < C₁ ∧
      ∀ (S : Finset (FinitePlace K)) (x y : K),
        IsSIntegral S x →
        IsSIntegral S y →
        a₁ * x ^ n + a₂ * x ^ r * y ^ s + a₃ * y ^ m = 0 →
        let W₀ := max (siegelLogConductor S) 16
        max (absoluteLogHeight x) (absoluteLogHeight y) ≤
          C₀ * Real.exp (C₁ * subexpPsi W₀) := by
  have hn : 1 ≤ n := by omega
  have hm : 1 ≤ m := by omega
  have hdet_z : ((n * m : ℕ) : ℤ) ≠ ((r * m + s * n : ℕ) : ℤ) := by
    exact_mod_cast hconv.ne
  push_cast at hdet_z
  rcases hqV with hqV3 | hqV1
  · have hdet : trinomialExpDet n 0 r s 0 m ≠ 0 := by
      dsimp only [trinomialExpDet]; intro h0; apply hdet_z; linear_combination -h0
    obtain ⟨C₀, C₁, hC₀, hC₁, hbd⟩ :=
      cramer_two_poles_pivot_siegel_subexponential hdet hqV3 ha₁ ha₂ ha₃
    refine ⟨C₀, C₁, hC₀, hC₁, fun S x y hx_int hy_int heq => ?_⟩
    intro W₀
    rcases normalized_trinomial_zero_or hn hr hs hm ha₁ ha₃ heq with ⟨rfl, rfl⟩ | ⟨hx, hy⟩
    · rw [absoluteLogHeight_zero, max_self]; positivity
    · have hu :=
        (newton_two_poles_ratio_sUnit hr hs hconv ha₁ ha₂ ha₃ hx hy heq hx_int hy_int).1
      have heq' : a₁ * x ^ n * y ^ 0 + a₂ * x ^ r * y ^ s + a₃ * x ^ 0 * y ^ m = 0 := by
        simp only [pow_zero, mul_one]; exact heq
      exact hbd S hx hy heq' hu
  · have hdet : trinomialExpDet 0 m r s n 0 ≠ 0 := by
      dsimp only [trinomialExpDet]; intro h0; apply hdet_z; linear_combination h0
    obtain ⟨C₀, C₁, hC₀, hC₁, hbd⟩ :=
      cramer_two_poles_pivot_siegel_subexponential hdet hqV1 ha₃ ha₂ ha₁
    refine ⟨C₀, C₁, hC₀, hC₁, fun S x y hx_int hy_int heq => ?_⟩
    intro W₀
    rcases normalized_trinomial_zero_or hn hr hs hm ha₁ ha₃ heq with ⟨rfl, rfl⟩ | ⟨hx, hy⟩
    · rw [absoluteLogHeight_zero, max_self]; positivity
    · have hu :=
        (newton_two_poles_ratio_sUnit hr hs hconv ha₁ ha₂ ha₃ hx hy heq hx_int hy_int).2
      have heq' : a₃ * x ^ 0 * y ^ m + a₂ * x ^ r * y ^ s + a₁ * x ^ n * y ^ 0 = 0 := by
        simp only [pow_zero, mul_one]; linear_combination heq
      exact hbd S hx hy heq' hu

/-- **Sub-Exponential Effective Siegel Theorem for One-Punctured Genus-2 Masser–Zannier Quartics**:
For any algebraic number field `K` and any nonzero coefficients `a, b ∈ K \ {0}`, the genus-2
one-punctured affine curve `y⁴ + a x y + b x³ = 0` (Corvaja, Lombardo, and Zannier,
`arXiv:2411.17930v2`, Dec 2024, §1.2.1; single place at infinity `[1 : 0 : 0]` on its normalization,
`Δ = 5`, `(q_U, q_V) = (5, 5)`) admits explicit class-number-free, regulator-free constants
`C₀, C₁ > 0` such that every `S`-integral point `(x, y) ∈ 𝓞_{K, S} × 𝓞_{K, S}` satisfies
`max (absoluteLogHeight x) (absoluteLogHeight y) ≤ C₀ * exp (C₁ * subexpPsi (max (siegelLogConductor S) 16))`. -/
theorem masser_zannier_genus2_one_punctured_quartic_siegel_subexponential.{u}
    {K : Type u} [Field K] [NumberField K]
    {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ (C₀ C₁ : ℝ), 0 < C₀ ∧ 0 < C₁ ∧
      ∀ (S : Finset (FinitePlace K)) (x y : K),
        IsSIntegral S x →
        IsSIntegral S y →
        y ^ 4 + a * x * y + b * x ^ 3 = 0 →
        let W₀ := max (siegelLogConductor S) 16
        max (absoluteLogHeight x) (absoluteLogHeight y) ≤
          C₀ * Real.exp (C₁ * subexpPsi W₀) := by
  obtain ⟨C₀, C₁, hC₀, hC₁, hbd⟩ :=
    corvaja_lombardo_zannier_trinomial_one_pole_siegel_subexponential
      (n := 3) (r := 1) (s := 1) (m := 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (Or.inr (Or.inr (by norm_num)))
      (by decide) (by decide) (by decide)
      hb ha (one_ne_zero : (1 : K) ≠ 0)
  refine ⟨C₀, C₁, hC₀, hC₁, fun S x y hx hy heq => hbd S x y hx hy ?_⟩
  linear_combination heq

/-- **Sub-Exponential Effective Siegel Theorem for Smooth Plane Non-Hyperelliptic Genus-3 Klein Quartics**:
For any algebraic number field `K` and any nonzero coefficients `a, b ∈ K \ {0}`, the smooth
projective plane non-hyperelliptic genus-3 Klein quartic `X³ Y + a Y³ Z + b X Z³ = 0` punctured at
its two rational flexes `[0 : 1 : 0]` and `[1 : 0 : 0]` on `Z = 0` (`x³ y + a y³ + b x = 0`,
`Δ = 7`, `(q_U, q_V) = (7, 7)`) admits explicit class-number-free, regulator-free constants
`C₀, C₁ > 0` such that every `S`-integral point `(x, y) ∈ 𝓞_{K, S} × 𝓞_{K, S}` satisfies
`max (absoluteLogHeight x) (absoluteLogHeight y) ≤ C₀ * exp (C₁ * subexpPsi (max (siegelLogConductor S) 16))`. -/
theorem klein_genus3_nonhyperelliptic_quartic_siegel_subexponential.{u}
    {K : Type u} [Field K] [NumberField K]
    {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ (C₀ C₁ : ℝ), 0 < C₀ ∧ 0 < C₁ ∧
      ∀ (S : Finset (FinitePlace K)) (x y : K),
        IsSIntegral S x →
        IsSIntegral S y →
        x ^ 3 * y + a * y ^ 3 + b * x = 0 →
        let W₀ := max (siegelLogConductor S) 16
        max (absoluteLogHeight x) (absoluteLogHeight y) ≤
          C₀ * Real.exp (C₁ * subexpPsi W₀) := by
  obtain ⟨C₀, C₁, hC₀, hC₁, hbd⟩ :=
    corvaja_lombardo_zannier_trinomial_one_pole_siegel_subexponential
      (n := 1) (r := 3) (s := 1) (m := 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (Or.inl (by norm_num))
      (by decide) (by decide) (by decide)
      hb (one_ne_zero : (1 : K) ≠ 0) ha
  refine ⟨C₀, C₁, hC₀, hC₁, fun S x y hx hy heq => hbd S x y hx hy ?_⟩
  linear_combination heq

/-- **Sub-Exponential Effective Siegel Theorem for Two-Pole-Branch Genus-2 Degree-9 Trinomial Curves**:
For any algebraic number field `K` and any nonzero coefficients `a, b ∈ K \ {0}`, the geometric
genus-2 trinomial curve `x⁷ + a x⁵ y⁴ + b y⁹ = 0` (`n * m = 63 < 73 = r * m + s * n`, `|Δ| = 10`,
where one-pole pivot divisibility gives `q_U = gcd(2, 5) = 1` so one-pole Belyi descent fails,
whereas two-pole pivot divisibility gives `q_V = gcd(10, 5) = 5 ≥ 2`) admits explicit
class-number-free, regulator-free constants `C₀, C₁ > 0` such that every `S`-integral point
`(x, y) ∈ 𝓞_{K, S} × 𝓞_{K, S}` satisfies
`max (absoluteLogHeight x) (absoluteLogHeight y) ≤ C₀ * exp (C₁ * subexpPsi (max (siegelLogConductor S) 16))`. -/
theorem degree9_genus2_two_pole_trinomial_siegel_subexponential.{u}
    {K : Type u} [Field K] [NumberField K]
    {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ (C₀ C₁ : ℝ), 0 < C₀ ∧ 0 < C₁ ∧
      ∀ (S : Finset (FinitePlace K)) (x y : K),
        IsSIntegral S x →
        IsSIntegral S y →
        x ^ 7 + a * x ^ 5 * y ^ 4 + b * y ^ 9 = 0 →
        let W₀ := max (siegelLogConductor S) 16
        max (absoluteLogHeight x) (absoluteLogHeight y) ≤
          C₀ * Real.exp (C₁ * subexpPsi W₀) := by
  obtain ⟨C₀, C₁, hC₀, hC₁, hbd⟩ :=
    corvaja_lombardo_zannier_trinomial_two_poles_siegel_subexponential
      (n := 7) (r := 5) (s := 4) (m := 9)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (Or.inl (by decide))
      (one_ne_zero : (1 : K) ≠ 0) ha hb
  refine ⟨C₀, C₁, hC₀, hC₁, fun S x y hx hy heq => hbd S x y hx hy ?_⟩
  linear_combination heq

end TruthMines.EtaleCoverAndTrinomialCurveSiegel
