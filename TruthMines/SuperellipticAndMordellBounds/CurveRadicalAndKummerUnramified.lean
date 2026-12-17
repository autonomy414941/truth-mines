import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import TruthMines.Core.NumberTheory.DedekindIdealAndDiscriminantBounds
import TruthMines.SzpiroAndEffectiveShafarevich.LinearDiscriminantUniformAbc
import TruthMines.SzpiroAndEffectiveShafarevich.WeierstrassMinimalDiscriminantAndModel
import TruthMines.UniformAbcAndHyperbolicSiegelSubexponential.HyperellipticAndSuperellipticSiegelSubexponential

/-!
# Curve Radicals, Sub-Exponential Conductor Decoupling, and Pointwise Kummer Unramifiedness

This module develops the local valuation, root-height, sub-exponential conductor-decoupling, and
`differentIdeal` tower-unramifiedness infrastructure underlying the curve- and field-uniform height
bounds of `TruthMines.SuperellipticAndMordellBounds` for general hyperelliptic equations
`f(x) = b y^2`, superelliptic equations `f(x) = b y^m` (`m ≥ 3`), and Mordell equations
`y^2 = x^3 + k` across bounded-degree algebraic number fields `[K : ℚ] ≤ d_max`.

## Main Definitions and Theorems

1. **Intrinsic Bad-Place Sets & Squarefree Radicals (`curveBadPlaces`, `curveRadicalNorm`,
   `paramBadPlaces`, `paramRadicalNorm`)**:
   - `polyCoeffPoleSupport f`: finite places `v` of `K` at which some coefficient of `f` fails
     `v`-integrality (`1 < v (f.coeff i)`).
   - `curveBadPlaces f b`: finite places of `K` at which some coefficient of `f` has a pole or one
     of `f.leadingCoeff`, `b`, `f.discr` fails to be a `v`-adic unit (completely independent of the
     `S`-integral place set `S`).
   - `curveRadicalNorm f b`: squarefree product `∏ v ∈ curveBadPlaces f b, N(v)`.
   - `exp_subexpPsi_conductor_decouple`: yields constants `C_dec, C_S > 0` (depending only on
     `C_exp, C_add, d_max, ε`) such that whenever `R ≤ d_max * r_K + log P_T + C_add` (`0 ≤ r_K`,
     `1 ≤ P_T`), `exp (C_exp * subexpPsi (max R 16)) ≤ C_dec * P_T ^ ε * exp (C_S * subexpPsi (max r_K 16))`.
2. **Root Height Bound & General Non-Monic Root-Difference Product**:
   - `root_absoluteLogHeight_le_sum_coeff`: bounds `h_L(α)` for any root `α ∈ L` of `f : K[X]`
     (`1 ≤ f.natDegree`) by `log (f.natDegree) + ∑ j ∈ Finset.range (f.natDegree + 1), h_K(f.coeff j)`.
   - `leadingCoeff_pow_mul_prod_root_diffs_eq_discr`: resultant-derivative root-difference product
     formula for arbitrary (not necessarily monic) separable polynomials.
3. **Pointwise Ratio Valuation `m`-Divisibility & Stepwise `differentIdeal` Unramifiedness**:
   - `ordPlace_root_sub_ratio_dvd_of_eval_eq_mul_pow`: for any `(x, y)` with `f.eval x = b * y^m`
     and any finite place `w` of `L` above `v ∉ curveBadPlaces f b` (**including** `v ∈ S \ curveBadPlaces f b`),
     `(m : ℤ) ∣ ordPlace w ((x - α₁) / (x - α₂))`.
   - `prime_dvd_differentIdeal_tower_or`, `not_prime_dvd_differentIdeal_of_separable_root_step`,
     `not_prime_dvd_differentIdeal_of_cyclotomic_step`, and `not_prime_dvd_differentIdeal_of_kummer_step`.
-/

set_option autoImplicit false

noncomputable section

open scoped Classical BigOperators NumberField Polynomial nonZeroDivisors
open NumberField Polynomial
open TruthMines.NumberFieldSubexponentialAbc
open TruthMines.UniformAbcAndHyperbolicSiegelSubexponential
open TruthMines.SzpiroAndEffectiveShafarevich

namespace TruthMines.SuperellipticAndMordellBounds

/-! ## Section 1: Intrinsic Bad-Place Sets, Squarefree Radicals, and Conductor Decoupling -/

/-- Finite places `v` of `K` where at least one coefficient of `f : K[X]` is not `v`-integral
(`1 < v (f.coeff i)`). -/
def polyCoeffPoleSupport {K : Type*} [Field K] [NumberField K] (f : K[X]) :
    Finset (FinitePlace K) :=
  (Finset.range (f.natDegree + 1)).biUnion fun i =>
    if h : f.coeff i = 0 then ∅
    else (sUnitSupport (f.coeff i) h).filter fun v => 1 < v (f.coeff i)

lemma notMem_polyCoeffPoleSupport_iff {K : Type*} [Field K] [NumberField K]
    (f : K[X]) (v : FinitePlace K) :
    v ∉ polyCoeffPoleSupport f ↔ ∀ i : ℕ, v (f.coeff i) ≤ 1 := by
  constructor
  · intro hnot i
    by_cases hi : i ≤ f.natDegree
    · by_cases hci : f.coeff i = 0
      · rw [hci, map_zero]; exact zero_le_one
      · by_contra hgt
        push Not at hgt
        have hv1 : v (f.coeff i) ≠ 1 := ne_of_gt hgt
        have hmem_supp : v ∈ sUnitSupport (f.coeff i) hci :=
          (mem_sUnitSupport_iff hci v).mpr hv1
        apply hnot
        rw [polyCoeffPoleSupport, Finset.mem_biUnion]
        refine ⟨i, Finset.mem_range.mpr (by omega), ?_⟩
        simp only [hci, ↓reduceDIte, Finset.mem_filter]
        exact ⟨hmem_supp, hgt⟩
    · push Not at hi
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hi, map_zero]
      exact zero_le_one
  · intro hall hmem
    rw [polyCoeffPoleSupport, Finset.mem_biUnion] at hmem
    rcases hmem with ⟨i, _, hmem_i⟩
    by_cases hci : f.coeff i = 0
    · simp [hci] at hmem_i
    · simp only [hci, ↓reduceDIte, Finset.mem_filter] at hmem_i
      linarith [hall i, hmem_i.2]

/-- Intrinsic bad finite places of a polynomial-multiplier curve `(f, b)`: places where `f` has a
non-integral coefficient, or where `f.leadingCoeff`, `b`, or `f.discr` fails to be a local unit.
Crucially, `curveBadPlaces f b` is completely independent of the `S`-integral place set `S`. -/
def curveBadPlaces {K : Type*} [Field K] [NumberField K] (f : K[X]) (b : K) :
    Finset (FinitePlace K) :=
  polyCoeffPoleSupport f ∪
    (if ha : f.leadingCoeff = 0 then ∅ else sUnitSupport f.leadingCoeff ha) ∪
    (if hb : b = 0 then ∅ else sUnitSupport b hb) ∪
    (if hd : f.discr = 0 then ∅ else sUnitSupport f.discr hd)

/-- Squarefree product of prime-ideal norms over `curveBadPlaces f b`. -/
def curveRadicalNorm {K : Type*} [Field K] [NumberField K] (f : K[X]) (b : K) : ℝ :=
  ∏ v ∈ curveBadPlaces f b, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)

lemma one_le_finset_prod_absNorm {K : Type*} [Field K] [NumberField K]
    (T : Finset (FinitePlace K)) :
    (1 : ℝ) ≤ ∏ v ∈ T, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
  induction T using Finset.cons_induction with
  | empty => simp
  | cons v t _ ih =>
    rw [Finset.prod_cons]
    have hv1 : (1 : ℝ) ≤ (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
      exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le
    exact one_le_mul_of_one_le_of_one_le hv1 ih

lemma one_le_curveRadicalNorm {K : Type*} [Field K] [NumberField K] (f : K[X]) (b : K) :
    1 ≤ curveRadicalNorm f b :=
  one_le_finset_prod_absNorm (curveBadPlaces f b)

lemma notMem_curveBadPlaces {K : Type*} [Field K] [NumberField K]
    {f : K[X]} (hf : f ≠ 0) {b : K} (hb : b ≠ 0) (hd : f.discr ≠ 0)
    {v : FinitePlace K} (hv : v ∉ curveBadPlaces f b) :
    (∀ i : ℕ, v (f.coeff i) ≤ 1) ∧
      v f.leadingCoeff = 1 ∧
      v b = 1 ∧
      v f.discr = 1 := by
  have ha : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf
  have h1 : v ∉ polyCoeffPoleSupport f := fun h =>
    hv (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
  have h2 : v ∉ sUnitSupport f.leadingCoeff ha := fun h => by
    apply hv
    refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
    simpa [ha] using h
  have h3 : v ∉ sUnitSupport b hb := fun h => by
    apply hv
    refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
    simpa [hb] using h
  have h4 : v ∉ sUnitSupport f.discr hd := fun h => by
    apply hv
    refine Finset.mem_union_right _ ?_
    simpa [hd] using h
  refine ⟨(notMem_polyCoeffPoleSupport_iff f v).mp h1, ?_, ?_, ?_⟩
  · exact by_contra fun hne => h2 ((mem_sUnitSupport_iff ha v).mpr hne)
  · exact by_contra fun hne => h3 ((mem_sUnitSupport_iff hb v).mpr hne)
  · exact by_contra fun hne => h4 ((mem_sUnitSupport_iff hd v).mpr hne)

/-- Intrinsic non-unit finite-place support of a Mordell parameter `k : K`. -/
def paramBadPlaces {K : Type*} [Field K] [NumberField K] (k : K) :
    Finset (FinitePlace K) :=
  if hk : k = 0 then ∅ else sUnitSupport k hk

/-- Squarefree product of prime-ideal norms over `paramBadPlaces k`. -/
def paramRadicalNorm {K : Type*} [Field K] [NumberField K] (k : K) : ℝ :=
  ∏ v ∈ paramBadPlaces k, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)

lemma one_le_paramRadicalNorm {K : Type*} [Field K] [NumberField K] (k : K) :
    1 ≤ paramRadicalNorm k :=
  one_le_finset_prod_absNorm (paramBadPlaces k)

lemma notMem_paramBadPlaces {K : Type*} [Field K] [NumberField K]
    {k : K} (hk : k ≠ 0) {v : FinitePlace K} (hv : v ∉ paramBadPlaces k) :
    v k = 1 := by
  have hv' : v ∉ sUnitSupport k hk := by simpa [paramBadPlaces, hk] using hv
  exact by_contra fun hne => hv' ((mem_sUnitSupport_iff hk v).mpr hne)

lemma finrank_mul_siegelLogConductor_eq_log_prod {K : Type*} [Field K] [NumberField K]
    (T : Finset (FinitePlace K)) :
    (Module.finrank ℚ K : ℝ) * siegelLogConductor T =
      Real.log (∏ v ∈ T, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) := by
  have hnK : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := finrank_rat_cast_pos K
  unfold siegelLogConductor
  rw [mul_div_cancel₀ _ hnK.ne', Real.log_prod]
  intro v _
  have h1 : (1 : ℝ) ≤ (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
    exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le
  linarith

lemma prod_absNorm_sUnitSupport_natCast_le {K : Type*} [Field K] [NumberField K]
    {N : ℕ} (hN : 1 ≤ N) :
    (∏ v ∈ sUnitSupport (N : K) (Nat.cast_ne_zero.mpr (by omega)),
        (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤
      (N : ℝ) ^ (2 * Module.finrank ℚ K) := by
  have hN_ne : (N : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN_rpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hnK : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := finrank_rat_cast_pos K
  have hcond := siegelLogConductor_sUnitSupport_le (x := (N : K)) hN_ne
  have hh_le : absoluteLogHeight (N : K) ≤ Real.log (N : ℝ) := by
    simpa using absoluteLogHeight_natCast_le (K := K) N
  have hmul :
      (Module.finrank ℚ K : ℝ) * siegelLogConductor (sUnitSupport (N : K) hN_ne) ≤
        ((2 * Module.finrank ℚ K : ℕ) : ℝ) * Real.log (N : ℝ) := by
    calc
      (Module.finrank ℚ K : ℝ) * siegelLogConductor (sUnitSupport (N : K) hN_ne)
        ≤ (Module.finrank ℚ K : ℝ) * (2 * Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (hcond.trans (by linarith)) hnK.le
      _ = ((2 * Module.finrank ℚ K : ℕ) : ℝ) * Real.log (N : ℝ) := by
          push_cast; ring
  rw [finrank_mul_siegelLogConductor_eq_log_prod] at hmul
  have hprod_pos :
      (0 : ℝ) < ∏ v ∈ sUnitSupport (N : K) hN_ne,
        (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
    zero_lt_one.trans_le (one_le_finset_prod_absNorm _)
  have hexp := Real.exp_le_exp.mpr hmul
  rwa [Real.exp_log hprod_pos, Real.exp_nat_mul, Real.exp_log hN_rpos] at hexp

private lemma log_le_sqrt_of_one_le_real {u : ℝ} (hu : 1 ≤ u) :
    Real.log u ≤ Real.sqrt u := by
  let q : ℝ := Real.sqrt (Real.sqrt u)
  have hsu_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr (zero_lt_one.trans_le hu)
  have hq_pos : 0 < q := Real.sqrt_pos.mpr hsu_pos
  have hq_sq : q ^ (2 : ℕ) = Real.sqrt u := Real.sq_sqrt hsu_pos.le
  have hu_eq : u = q ^ (4 : ℕ) := by
    calc
      u = (Real.sqrt u) ^ (2 : ℕ) := (Real.sq_sqrt (zero_le_one.trans hu)).symm
      _ = (q ^ (2 : ℕ)) ^ (2 : ℕ) := by rw [hq_sq]
      _ = q ^ (4 : ℕ) := by ring
  have hlog_q : Real.log q ≤ q - 1 := by
    have h := Real.add_one_le_exp (Real.log q)
    rw [Real.exp_log hq_pos] at h
    linarith
  have hlog_u : Real.log u = 4 * Real.log q := by
    rw [hu_eq, Real.log_pow]
    norm_num
  have hquad : 4 * (q - 1) ≤ q ^ (2 : ℕ) := by
    have hsq : 0 ≤ (q - 2) ^ (2 : ℕ) := sq_nonneg (q - 2)
    nlinarith
  nlinarith [hlog_q, hlog_u, hquad, hq_sq]

/-- **Sub-Exponential Conductor Decoupling Lemma**:
For every `C_exp > 0`, `C_add ≥ 0`, `d_max : ℕ`, and `ε > 0`, there exist constants
`C_dec > 0` and `C_S > 0` (depending only on `C_exp, C_add, d_max, ε`) such that whenever
`R ≤ (d_max : ℝ) * r_K + Real.log P_T + C_add` with `0 ≤ r_K` and `1 ≤ P_T`,
`Real.exp (C_exp * subexpPsi (max R 16)) ≤ C_dec * P_T ^ ε * Real.exp (C_S * subexpPsi (max r_K 16))`. -/
lemma exp_subexpPsi_conductor_decouple {C_exp C_add : ℝ} (hC_exp : 0 < C_exp)
    (hC_add : 0 ≤ C_add) (d_max : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (C_dec C_S : ℝ), 0 < C_dec ∧ 0 < C_S ∧
      ∀ {R r_K P_T : ℝ},
        0 ≤ r_K →
        1 ≤ P_T →
        R ≤ (d_max : ℝ) * r_K + Real.log P_T + C_add →
        Real.exp (C_exp * subexpPsi (max R 16)) ≤
          C_dec * P_T ^ ε * Real.exp (C_S * subexpPsi (max r_K 16)) := by
  let M_aff : ℝ :=
    (2 * (d_max : ℝ) + C_add + 1) * (2 * (2 * (d_max : ℝ) + C_add + 1) + 1)
  let C_S : ℝ := C_exp * M_aff + 1
  have hCS_pos : 0 < C_S := by
    dsimp only [C_S, M_aff]
    positivity
  let W_thr : ℝ := max 16 (Real.exp ((4 * C_exp / ε) ^ (2 : ℕ) + 1))
  let C_dec : ℝ := Real.exp (C_exp * W_thr + (ε / 2) * C_add)
  have hCdec_pos : 0 < C_dec := Real.exp_pos _
  refine ⟨C_dec, C_S, hCdec_pos, hCS_pos, ?_⟩
  intro R r_K P_T hrK hPT hR
  have hlogPT_nn : 0 ≤ Real.log P_T := Real.log_nonneg hPT
  have hPT_pow_ge1 : 1 ≤ P_T ^ ε := Real.one_le_rpow hPT hε.le
  have hexp_S_ge1 : 1 ≤ Real.exp (C_S * subexpPsi (max r_K 16)) := by
    have hpsi2 : 2 ≤ subexpPsi (max r_K 16) := subexpPsi_ge_2 (le_max_right _ _)
    exact Real.one_le_exp (mul_nonneg hCS_pos.le (by linarith))
  have hWthr_ge16 : 16 ≤ W_thr := le_max_left _ _
  have hCdec_ge1 : 1 ≤ C_dec := by
    dsimp only [C_dec]
    apply Real.one_le_exp
    nlinarith [hC_exp, hWthr_ge16, hε, hC_add]
  rcases le_or_gt (Real.log P_T) ((d_max : ℝ) * r_K) with hle | hgt
  · have hR_aff : R ≤ (2 * (d_max : ℝ)) * r_K + C_add := by linarith
    have h2d_nn : (0 : ℝ) ≤ 2 * (d_max : ℝ) := by positivity
    have hpsi_aff :
        subexpPsi (max R 16) ≤ M_aff * subexpPsi (max r_K 16) :=
      subexpPsi_affine_le h2d_nn hC_add hR_aff
    have hexp_le :
        Real.exp (C_exp * subexpPsi (max R 16)) ≤
          Real.exp (C_S * subexpPsi (max r_K 16)) := by
      apply Real.exp_le_exp.mpr
      have hpsi_nn : 0 ≤ subexpPsi (max r_K 16) := by
        linarith [subexpPsi_ge_2 (le_max_right r_K 16)]
      have h1 := mul_le_mul_of_nonneg_left hpsi_aff hC_exp.le
      dsimp only [C_S]
      nlinarith
    calc
      Real.exp (C_exp * subexpPsi (max R 16))
        ≤ 1 * 1 * Real.exp (C_S * subexpPsi (max r_K 16)) := by linarith
      _ ≤ C_dec * P_T ^ ε * Real.exp (C_S * subexpPsi (max r_K 16)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hCdec_ge1 hPT_pow_ge1 zero_le_one (zero_le_one.trans hCdec_ge1))
            (Real.exp_pos _).le
  · have hR_V : R ≤ 2 * Real.log P_T + C_add := by linarith
    let W₂ : ℝ := max (2 * Real.log P_T + C_add) 16
    have hW₂_ge16 : 16 ≤ W₂ := le_max_right _ _
    have hmax_le : max R 16 ≤ W₂ := max_le (hR_V.trans (le_max_left _ _)) hW₂_ge16
    have hpsi_mono : subexpPsi (max R 16) ≤ subexpPsi W₂ :=
      subexpPsi_mono (le_max_right R 16) hmax_le
    rcases le_or_gt W₂ W_thr with hsmall | hlarge
    · have hlogW₂_ge2 : 2 ≤ Real.log W₂ :=
        log_16_ge_2.trans (Real.log_le_log (by norm_num) hW₂_ge16)
      have hratio_le1 : Real.log (Real.log W₂) / Real.log W₂ ≤ 1 := by
        rw [div_le_one (by linarith)]
        have h := Real.add_one_le_exp (Real.log (Real.log W₂))
        rw [Real.exp_log (by linarith)] at h
        linarith
      have hpsi_le_W : subexpPsi W₂ ≤ W_thr := by
        unfold subexpPsi
        rw [mul_div_assoc]
        calc
          W₂ * (Real.log (Real.log W₂) / Real.log W₂)
            ≤ W₂ * 1 := mul_le_mul_of_nonneg_left hratio_le1 (by linarith)
          _ ≤ W_thr := by linarith
      have hexp_le_Cdec : Real.exp (C_exp * subexpPsi (max R 16)) ≤ C_dec := by
        dsimp only [C_dec]
        apply Real.exp_le_exp.mpr
        have h1 : C_exp * subexpPsi (max R 16) ≤ C_exp * W_thr :=
          mul_le_mul_of_nonneg_left (hpsi_mono.trans hpsi_le_W) hC_exp.le
        nlinarith [h1, hε, hC_add]
      calc
        Real.exp (C_exp * subexpPsi (max R 16))
          ≤ C_dec * 1 * 1 := by linarith
        _ ≤ C_dec * P_T ^ ε * Real.exp (C_S * subexpPsi (max r_K 16)) :=
            mul_le_mul
              (mul_le_mul_of_nonneg_left hPT_pow_ge1 hCdec_pos.le)
              hexp_S_ge1 zero_le_one (mul_nonneg hCdec_pos.le (by linarith))
    · have hW₂_eq : W₂ = 2 * Real.log P_T + C_add := by
        dsimp only [W₂]
        by_contra hne
        have hlt16 : 2 * Real.log P_T + C_add < 16 :=
          lt_of_not_ge fun hge => hne (max_eq_left hge)
        have h16 : max (2 * Real.log P_T + C_add) 16 = 16 := max_eq_right hlt16.le
        dsimp only [W₂] at hlarge
        linarith [hWthr_ge16, hlarge, h16]
      have hexp_lt : Real.exp ((4 * C_exp / ε) ^ (2 : ℕ) + 1) < W₂ :=
        lt_of_le_of_lt (le_max_right _ _) hlarge
      have hlogW₂_gt : (4 * C_exp / ε) ^ (2 : ℕ) + 1 ≤ Real.log W₂ := by
        have h := Real.log_le_log (Real.exp_pos _) hexp_lt.le
        rwa [Real.log_exp] at h
      have hlogW₂_ge1 : 1 ≤ Real.log W₂ := by
        have : 0 ≤ (4 * C_exp / ε) ^ (2 : ℕ) := sq_nonneg _
        linarith
      have hsr_ge : 4 * C_exp / ε ≤ Real.sqrt (Real.log W₂) := by
        have h1 : (4 * C_exp / ε) ^ (2 : ℕ) ≤ Real.log W₂ := by linarith
        have h2 := Real.sqrt_le_sqrt h1
        rwa [Real.sqrt_sq (by positivity)] at h2
      have hsr_pos : 0 < Real.sqrt (Real.log W₂) := Real.sqrt_pos.mpr (by linarith)
      have hratio_sr : Real.log (Real.log W₂) / Real.log W₂ ≤ 1 / Real.sqrt (Real.log W₂) := by
        have hsq := log_le_sqrt_of_one_le_real hlogW₂_ge1
        rw [div_le_div_iff₀ (by linarith) hsr_pos, one_mul]
        calc
          Real.log (Real.log W₂) * Real.sqrt (Real.log W₂)
            ≤ Real.sqrt (Real.log W₂) * Real.sqrt (Real.log W₂) :=
              mul_le_mul_of_nonneg_right hsq hsr_pos.le
          _ = Real.log W₂ := Real.mul_self_sqrt (by linarith)
      have hC_ratio : C_exp * (Real.log (Real.log W₂) / Real.log W₂) ≤ ε / 2 := by
        have h1 : 1 / Real.sqrt (Real.log W₂) ≤ ε / (4 * C_exp) := by
          rw [div_le_div_iff₀ hsr_pos (by positivity), one_mul]
          have h2 := (div_le_iff₀ hε).mp hsr_ge
          linarith
        calc
          C_exp * (Real.log (Real.log W₂) / Real.log W₂)
            ≤ C_exp * (1 / Real.sqrt (Real.log W₂)) :=
              mul_le_mul_of_nonneg_left hratio_sr hC_exp.le
          _ ≤ C_exp * (ε / (4 * C_exp)) := mul_le_mul_of_nonneg_left h1 hC_exp.le
          _ = ε / 4 := by field_simp [hC_exp.ne']
          _ ≤ ε / 2 := by linarith
      have hprod_psi :
          C_exp * subexpPsi W₂ ≤ ε * Real.log P_T + (ε / 2) * C_add := by
        unfold subexpPsi
        have hrw :
            C_exp * (W₂ * Real.log (Real.log W₂) / Real.log W₂) =
              (C_exp * (Real.log (Real.log W₂) / Real.log W₂)) * W₂ := by ring
        rw [hrw]
        calc
          (C_exp * (Real.log (Real.log W₂) / Real.log W₂)) * W₂
            ≤ (ε / 2) * W₂ := mul_le_mul_of_nonneg_right hC_ratio (by linarith)
          _ = ε * Real.log P_T + (ε / 2) * C_add := by rw [hW₂_eq]; ring
      have hexp_le_prod :
          Real.exp (C_exp * subexpPsi (max R 16)) ≤ C_dec * P_T ^ ε := by
        have h1 : C_exp * subexpPsi (max R 16) ≤ C_exp * subexpPsi W₂ :=
          mul_le_mul_of_nonneg_left hpsi_mono hC_exp.le
        have hPT_pos : 0 < P_T := zero_lt_one.trans_le hPT
        have hrpow : P_T ^ ε = Real.exp (ε * Real.log P_T) := by
          rw [Real.rpow_def_of_pos hPT_pos, mul_comm]
        rw [hrpow]
        dsimp only [C_dec]
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hW_nn : 0 ≤ C_exp * W_thr := mul_nonneg hC_exp.le (by linarith)
        linarith
      calc
        Real.exp (C_exp * subexpPsi (max R 16))
          ≤ (C_dec * P_T ^ ε) * 1 := by linarith
        _ ≤ C_dec * P_T ^ ε * Real.exp (C_S * subexpPsi (max r_K 16)) :=
            mul_le_mul_of_nonneg_left hexp_S_ge1 (mul_nonneg hCdec_pos.le (by linarith))

/-! ## Section 2: Root Height Bound, Non-Monic Root-Difference Product, and Ratio `m`-Divisibility -/

private def posLogFinSupport {L : Type*} [Field L] [NumberField L] (z : L) :
    Finset (FinitePlace L) :=
  if hz : z = 0 then ∅ else sUnitSupport z hz

private lemma logHeight₁_eq_sum_of_posLogFinSupport_subset {L : Type*} [Field L] [NumberField L]
    (z : L) {S_all : Finset (FinitePlace L)} (hsub : posLogFinSupport z ⊆ S_all) :
    Height.logHeight₁ z =
      (∑ w : InfinitePlace L, (w.mult : ℝ) * Real.posLog (w z)) +
        ∑ v ∈ S_all, Real.posLog (v z) := by
  rw [NumberField.logHeight₁_eq z]
  congr 1
  refine finsum_eq_sum_of_support_subset _ fun v hv => ?_
  rw [Function.mem_support] at hv
  by_cases hz : z = 0
  · subst hz
    rw [map_zero, Real.posLog_zero] at hv
    exact False.elim (hv rfl)
  · have hv1 : v z ≠ 1 := fun h1 => hv (by rw [h1, Real.posLog_one])
    have hmem : v ∈ posLogFinSupport z := by
      simp only [posLogFinSupport, hz, ↓reduceDIte]
      exact (mem_sUnitSupport_iff hz v).mpr hv1
    exact Finset.mem_coe.mpr (hsub hmem)

private lemma finset_one_le_prod_max_one {ι : Type*} (S : Finset ι) (F : ι → ℝ) :
    (1 : ℝ) ≤ ∏ i ∈ S, max 1 (F i) := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons b u _ ihu =>
    rw [Finset.prod_cons]
    exact one_le_mul_of_one_le_of_one_le (le_max_left 1 _) ihu

private lemma finset_prod_max_one_le_prod_max_one {ι : Type*} (S : Finset ι)
    (F₁ F₂ : ι → ℝ) (h : ∀ i ∈ S, max 1 (F₁ i) ≤ max 1 (F₂ i)) :
    (∏ i ∈ S, max 1 (F₁ i)) ≤ ∏ i ∈ S, max 1 (F₂ i) := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons a t _ ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    exact mul_le_mul
      (h a (Finset.mem_cons_self a t))
      (ih fun b hb => h b (Finset.mem_cons_of_mem hb))
      (Finset.prod_nonneg fun _ _ => zero_le_one.trans (le_max_left 1 _))
      (zero_le_one.trans (le_max_left 1 _))

private lemma finset_prod_le_one_of_nonneg_of_le_one {ι : Type*} (S : Finset ι)
    (F : ι → ℝ) (h0 : ∀ i ∈ S, 0 ≤ F i) (h1 : ∀ i ∈ S, F i ≤ 1) :
    (∏ i ∈ S, F i) ≤ 1 := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons a t _ ih =>
    rw [Finset.prod_cons]
    calc
      F a * ∏ i ∈ t, F i ≤ 1 * 1 :=
        mul_le_mul (h1 a (Finset.mem_cons_self a t))
          (ih (fun b hb => h0 b (Finset.mem_cons_of_mem hb))
              (fun b hb => h1 b (Finset.mem_cons_of_mem hb)))
          (Finset.prod_nonneg fun b hb => h0 b (Finset.mem_cons_of_mem hb))
          zero_le_one
      _ = 1 := mul_one 1

private lemma infinitePlace_finset_sum_le_sum {L ι : Type*} [Field L] [NumberField L]
    (w : InfinitePlace L) (S : Finset ι) (g : ι → L) :
    w (∑ i ∈ S, g i) ≤ ∑ i ∈ S, w (g i) := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons a t _ ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    exact (w.val.add_le _ _).trans (add_le_add_right ih _)

private lemma finitePlace_finset_sum_le_prod_max_one {L ι : Type*} [Field L] [NumberField L]
    (v : FinitePlace L) (I : Finset ι) (g : ι → L) :
    v (∑ i ∈ I, g i) ≤ ∏ i ∈ I, max 1 (v (g i)) := by
  induction I using Finset.cons_induction with
  | empty => simp
  | cons a t _ ih =>
    rw [Finset.sum_cons, Finset.prod_cons]
    have h1 : v (g a) ≤ max 1 (v (g a)) * ∏ i ∈ t, max 1 (v (g i)) := by
      calc
        v (g a) ≤ max 1 (v (g a)) := le_max_right 1 _
        _ ≤ max 1 (v (g a)) * ∏ i ∈ t, max 1 (v (g i)) :=
            le_mul_of_one_le_right (zero_le_one.trans (le_max_left 1 _))
              (finset_one_le_prod_max_one t fun i => v (g i))
    have h2 : v (∑ i ∈ t, g i) ≤ max 1 (v (g a)) * ∏ i ∈ t, max 1 (v (g i)) := by
      calc
        v (∑ i ∈ t, g i) ≤ ∏ i ∈ t, max 1 (v (g i)) := ih
        _ ≤ max 1 (v (g a)) * ∏ i ∈ t, max 1 (v (g i)) :=
            le_mul_of_one_le_left (Finset.prod_nonneg fun _ _ => zero_le_one.trans (le_max_left 1 _))
              (le_max_left 1 _)
    exact (FinitePlace.add_le v _ _).trans (max_le h1 h2)

private lemma infinitePlace_finset_sum_le_card_mul_prod_max_one {L ι : Type*}
    [Field L] [NumberField L] (w : InfinitePlace L) (I : Finset ι) (g : ι → L) :
    w (∑ i ∈ I, g i) ≤ (I.card : ℝ) * ∏ i ∈ I, max 1 (w (g i)) := by
  have hprod_ge : ∀ k ∈ I, w (g k) ≤ ∏ i ∈ I, max 1 (w (g i)) := by
    intro k hk
    rw [← Finset.mul_prod_erase I _ hk]
    calc
      w (g k) ≤ max 1 (w (g k)) := le_max_right 1 _
      _ ≤ max 1 (w (g k)) * ∏ i ∈ I.erase k, max 1 (w (g i)) :=
          le_mul_of_one_le_right (zero_le_one.trans (le_max_left 1 _))
            (finset_one_le_prod_max_one (I.erase k) fun i => w (g i))
  calc
    w (∑ i ∈ I, g i) ≤ ∑ i ∈ I, w (g i) := infinitePlace_finset_sum_le_sum w I g
    _ ≤ ∑ _i ∈ I, (∏ j ∈ I, max 1 (w (g j))) := Finset.sum_le_sum hprod_ge
    _ = (I.card : ℝ) * ∏ j ∈ I, max 1 (w (g j)) := by simp

/-- **Root Weil Height Bound**:
For any number-field extension `K ⊆ L`, any polynomial `f : K[X]` with `1 ≤ f.natDegree`, and any
root `α : L` of `f.map (algebraMap K L)`,
`absoluteLogHeight α ≤ Real.log (f.natDegree : ℝ) + 2 * [K : ℚ] * ∑ j ∈ Finset.range (f.natDegree + 1), absoluteLogHeight (f.coeff j)`. -/
theorem root_absoluteLogHeight_le_sum_coeff {K L : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] {f : K[X]} (hr1 : 1 ≤ f.natDegree)
    {α : L} (hroot : Polynomial.eval α (f.map (algebraMap K L)) = 0) :
    absoluteLogHeight α ≤
      Real.log (f.natDegree : ℝ) +
        2 * (Module.finrank ℚ K : ℝ) *
          ∑ j ∈ Finset.range (f.natDegree + 1), absoluteLogHeight (f.coeff j) := by
  let φ := algebraMap K L
  let r : ℕ := f.natDegree
  have hf_ne : f ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hr1; omega
  have ha₀_ne : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf_ne
  have hφa₀_ne : φ f.leadingCoeff ≠ 0 := (map_ne_zero φ).mpr ha₀_ne
  have hsum_eq :
      φ f.leadingCoeff * α ^ r = -∑ j ∈ Finset.range r, φ (f.coeff j) * α ^ j := by
    have hev : (∑ j ∈ Finset.range (r + 1), φ (f.coeff j) * α ^ j) = 0 := by
      have h1 := Polynomial.eval_eq_sum_range (p := f.map φ) α
      have hdeg_L : (f.map φ).natDegree = r := f.natDegree_map_eq_of_injective φ.injective
      rw [hdeg_L] at h1
      rw [← hroot, h1]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Polynomial.coeff_map]
    rw [Finset.sum_range_succ] at hev
    have hlead : f.coeff r = f.leadingCoeff := rfl
    rw [hlead] at hev
    exact eq_neg_of_add_eq_zero_right hev
  let S_all : Finset (FinitePlace L) :=
    posLogFinSupport α ∪ posLogFinSupport (φ f.leadingCoeff)⁻¹ ∪
      (Finset.range r).biUnion fun j => posLogFinSupport (φ (f.coeff j))
  have hfin_pt :
      ∀ v : FinitePlace L,
        Real.posLog (v α) ≤
          Real.posLog (v (φ f.leadingCoeff)⁻¹) +
            ∑ j ∈ Finset.range r, Real.posLog (v (φ (f.coeff j))) := by
    intro v
    have hnn_rhs :
        0 ≤ Real.posLog (v (φ f.leadingCoeff)⁻¹) +
          ∑ j ∈ Finset.range r, Real.posLog (v (φ (f.coeff j))) :=
      add_nonneg Real.posLog_nonneg (Finset.sum_nonneg fun _ _ => Real.posLog_nonneg)
    rcases le_or_gt (v α) 1 with hle1 | hgt1
    · rw [Real.posLog_eq_log_max_one (apply_nonneg v α), max_eq_left hle1, Real.log_one]
      exact hnn_rhs
    · have hα_pos : 0 < v α := zero_lt_one.trans hgt1
      have hpow_pos : 0 < (v α) ^ (r - 1) := pow_pos hα_pos _
      have h1 : v (φ f.leadingCoeff) * (v α) ^ r =
          v (∑ j ∈ Finset.range r, φ (f.coeff j) * α ^ j) := by
        have h := congrArg v hsum_eq
        rwa [map_mul, map_pow, map_neg_eq_map] at h
      have h2 :
          v (∑ j ∈ Finset.range r, φ (f.coeff j) * α ^ j) ≤
            (v α) ^ (r - 1) * ∏ j ∈ Finset.range r, max 1 (v (φ (f.coeff j))) := by
        have hsum_ub :=
          finitePlace_finset_sum_le_prod_max_one v (Finset.range r)
            (fun j => (φ (f.coeff j) * α ^ j) / α ^ (r - 1))
        have hα_ne : α ≠ 0 := by intro h0; rw [h0, map_zero] at hgt1; linarith
        have hpull :
            (∑ j ∈ Finset.range r, φ (f.coeff j) * α ^ j) =
              α ^ (r - 1) * ∑ j ∈ Finset.range r, (φ (f.coeff j) * α ^ j) / α ^ (r - 1) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [mul_div_cancel₀ _ (pow_ne_zero _ hα_ne)]
        rw [hpull, map_mul, map_pow]
        refine mul_le_mul_of_nonneg_left (hsum_ub.trans ?_) hpow_pos.le
        refine finset_prod_max_one_le_prod_max_one (Finset.range r) _ _ fun j hj => ?_
        have hj_le : j ≤ r - 1 := by have := Finset.mem_range.mp hj; omega
        rw [map_div₀, map_mul, map_pow, map_pow]
        have hpow_le : (v α) ^ j ≤ (v α) ^ (r - 1) :=
          pow_le_pow_right₀ hgt1.le hj_le
        have hdiv_le : v (φ (f.coeff j)) * (v α) ^ j / (v α) ^ (r - 1) ≤ v (φ (f.coeff j)) := by
          rw [div_le_iff₀ hpow_pos]
          exact mul_le_mul_of_nonneg_left hpow_le (apply_nonneg v _)
        exact max_le (le_max_left 1 _) (hdiv_le.trans (le_max_right 1 _))
      have hva₀_pos : 0 < v (φ f.leadingCoeff) := FinitePlace.pos_iff.mpr hφa₀_ne
      have hvα_le :
          max 1 (v α) ≤
            max 1 (v (φ f.leadingCoeff)⁻¹) *
              ∏ j ∈ Finset.range r, max 1 (v (φ (f.coeff j))) := by
        rw [max_eq_right hgt1.le]
        have hr1' : 1 ≤ r := hr1
        have hr_eq : r = r - 1 + 1 := (Nat.sub_add_cancel hr1').symm
        have hr_pow : (v α) ^ r = v α * (v α) ^ (r - 1) := by
          conv_lhs => rw [hr_eq, pow_succ, mul_comm]
        rw [hr_pow] at h1
        have h3 : v (φ f.leadingCoeff) * v α * (v α) ^ (r - 1) ≤
            (∏ j ∈ Finset.range r, max 1 (v (φ (f.coeff j)))) * (v α) ^ (r - 1) := by
          linarith
        have h4 : v (φ f.leadingCoeff) * v α ≤
            ∏ j ∈ Finset.range r, max 1 (v (φ (f.coeff j))) :=
          le_of_mul_le_mul_right h3 hpow_pos
        have h5 : v α ≤ (v (φ f.leadingCoeff))⁻¹ *
            ∏ j ∈ Finset.range r, max 1 (v (φ (f.coeff j))) := by
          rw [inv_mul_eq_div, le_div_iff₀ hva₀_pos, mul_comm]
          exact h4
        rw [map_inv₀]
        exact h5.trans (mul_le_mul_of_nonneg_right (le_max_right 1 _)
          (Finset.prod_nonneg fun _ _ => zero_le_one.trans (le_max_left 1 _)))
      rw [Real.posLog_eq_log_max_one (apply_nonneg v α),
        Real.posLog_eq_log_max_one (apply_nonneg v _)]
      have hlog := Real.log_le_log (zero_lt_one.trans_le (le_max_left 1 _)) hvα_le
      rw [Real.log_mul (zero_lt_one.trans_le (le_max_left 1 _)).ne'
          (Finset.prod_pos fun _ _ => zero_lt_one.trans_le (le_max_left 1 _)).ne',
        Real.log_prod fun _ _ => (zero_lt_one.trans_le (le_max_left 1 _)).ne'] at hlog
      refine hlog.trans (add_le_add_right (Finset.sum_le_sum fun j _ => ?_) _)
      rw [Real.posLog_eq_log_max_one (apply_nonneg v _)]
  have harch_pt :
      ∀ w : InfinitePlace L,
        Real.posLog (w α) ≤
          Real.log (r : ℝ) + Real.posLog (w (φ f.leadingCoeff)⁻¹) +
            ∑ j ∈ Finset.range r, Real.posLog (w (φ (f.coeff j))) := by
    intro w
    have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
    have hlogr_nn : 0 ≤ Real.log (r : ℝ) := Real.log_nonneg hr_ge1
    rcases le_or_gt (w α) 1 with hle1 | hgt1
    · rw [Real.posLog_eq_log_max_one (apply_nonneg w α), max_eq_left hle1, Real.log_one]
      exact add_nonneg (add_nonneg hlogr_nn Real.posLog_nonneg)
        (Finset.sum_nonneg fun _ _ => Real.posLog_nonneg)
    · have hα_pos : 0 < w α := zero_lt_one.trans hgt1
      have hpow_pos : 0 < (w α) ^ (r - 1) := pow_pos hα_pos _
      have hα_ne : α ≠ 0 := by intro h0; rw [h0, map_zero] at hgt1; linarith
      have h1 : w (φ f.leadingCoeff) * (w α) ^ r =
          w (∑ j ∈ Finset.range r, φ (f.coeff j) * α ^ j) := by
        have h := congrArg w hsum_eq
        have hw_neg :
            w (-∑ j ∈ Finset.range r, φ (f.coeff j) * α ^ j) =
              w (∑ j ∈ Finset.range r, φ (f.coeff j) * α ^ j) :=
          w.val.map_neg _
        rwa [map_mul, map_pow, hw_neg] at h
      have h2 :
          w (∑ j ∈ Finset.range r, φ (f.coeff j) * α ^ j) ≤
            (w α) ^ (r - 1) * ((r : ℝ) * ∏ j ∈ Finset.range r, max 1 (w (φ (f.coeff j)))) := by
        have hsum_ub :=
          infinitePlace_finset_sum_le_card_mul_prod_max_one w (Finset.range r)
            (fun j => (φ (f.coeff j) * α ^ j) / α ^ (r - 1))
        rw [Finset.card_range] at hsum_ub
        have hpull :
            (∑ j ∈ Finset.range r, φ (f.coeff j) * α ^ j) =
              α ^ (r - 1) * ∑ j ∈ Finset.range r, (φ (f.coeff j) * α ^ j) / α ^ (r - 1) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [mul_div_cancel₀ _ (pow_ne_zero _ hα_ne)]
        rw [hpull, map_mul, map_pow]
        refine mul_le_mul_of_nonneg_left (hsum_ub.trans ?_) hpow_pos.le
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg r)
        refine finset_prod_max_one_le_prod_max_one (Finset.range r) _ _ fun j hj => ?_
        have hj_le : j ≤ r - 1 := by have := Finset.mem_range.mp hj; omega
        rw [map_div₀, map_mul, map_pow, map_pow]
        have hpow_le : (w α) ^ j ≤ (w α) ^ (r - 1) :=
          pow_le_pow_right₀ hgt1.le hj_le
        have hdiv_le : w (φ (f.coeff j)) * (w α) ^ j / (w α) ^ (r - 1) ≤ w (φ (f.coeff j)) := by
          rw [div_le_iff₀ hpow_pos]
          exact mul_le_mul_of_nonneg_left hpow_le (apply_nonneg w _)
        exact max_le (le_max_left 1 _) (hdiv_le.trans (le_max_right 1 _))
      have hwa₀_pos : 0 < w (φ f.leadingCoeff) := InfinitePlace.pos_iff.mpr hφa₀_ne
      have hwα_le :
          max 1 (w α) ≤
            (r : ℝ) * max 1 (w (φ f.leadingCoeff)⁻¹) *
              ∏ j ∈ Finset.range r, max 1 (w (φ (f.coeff j))) := by
        rw [max_eq_right hgt1.le]
        have hr1' : 1 ≤ r := hr1
        have hr_eq : r = r - 1 + 1 := (Nat.sub_add_cancel hr1').symm
        have hr_pow : (w α) ^ r = w α * (w α) ^ (r - 1) := by
          conv_lhs => rw [hr_eq, pow_succ, mul_comm]
        rw [hr_pow] at h1
        have h3 : w (φ f.leadingCoeff) * w α * (w α) ^ (r - 1) ≤
            ((r : ℝ) * ∏ j ∈ Finset.range r, max 1 (w (φ (f.coeff j)))) * (w α) ^ (r - 1) := by
          linarith
        have h4 : w (φ f.leadingCoeff) * w α ≤
            (r : ℝ) * ∏ j ∈ Finset.range r, max 1 (w (φ (f.coeff j))) :=
          le_of_mul_le_mul_right h3 hpow_pos
        have h5 : w α ≤ (w (φ f.leadingCoeff))⁻¹ *
            ((r : ℝ) * ∏ j ∈ Finset.range r, max 1 (w (φ (f.coeff j)))) := by
          rw [inv_mul_eq_div, le_div_iff₀ hwa₀_pos, mul_comm]
          exact h4
        rw [map_inv₀]
        have h6 : (w (φ f.leadingCoeff))⁻¹ *
            ((r : ℝ) * ∏ j ∈ Finset.range r, max 1 (w (φ (f.coeff j)))) =
            (r : ℝ) * (w (φ f.leadingCoeff))⁻¹ *
              ∏ j ∈ Finset.range r, max 1 (w (φ (f.coeff j))) := by ring
        rw [h6] at h5
        exact h5.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_max_right 1 _) (Nat.cast_nonneg r))
          (Finset.prod_nonneg fun _ _ => zero_le_one.trans (le_max_left 1 _)))
      rw [Real.posLog_eq_log_max_one (apply_nonneg w α),
        Real.posLog_eq_log_max_one (apply_nonneg w _)]
      have hlog := Real.log_le_log (zero_lt_one.trans_le (le_max_left 1 _)) hwα_le
      rw [Real.log_mul (mul_pos (zero_lt_one.trans_le hr_ge1)
            (zero_lt_one.trans_le (le_max_left 1 _))).ne'
          (Finset.prod_pos fun _ _ => zero_lt_one.trans_le (le_max_left 1 _)).ne',
        Real.log_mul (zero_lt_one.trans_le hr_ge1).ne'
          (zero_lt_one.trans_le (le_max_left 1 _)).ne',
        Real.log_prod fun _ _ => (zero_lt_one.trans_le (le_max_left 1 _)).ne'] at hlog
      refine hlog.trans (add_le_add_right (Finset.sum_le_sum fun j _ => ?_) _)
      rw [Real.posLog_eq_log_max_one (apply_nonneg w _)]
  have hsub_α : posLogFinSupport α ⊆ S_all :=
    Finset.subset_union_left.trans Finset.subset_union_left
  have hsub_a₀ : posLogFinSupport (φ f.leadingCoeff)⁻¹ ⊆ S_all :=
    Finset.subset_union_right.trans Finset.subset_union_left
  have hsub_j : ∀ j ∈ Finset.range r, posLogFinSupport (φ (f.coeff j)) ⊆ S_all :=
    fun j hj =>
      (Finset.subset_biUnion_of_mem (fun k => posLogFinSupport (φ (f.coeff k))) hj).trans
        Finset.subset_union_right
  have hH_α := logHeight₁_eq_sum_of_posLogFinSupport_subset α hsub_α
  have hH_a₀ := logHeight₁_eq_sum_of_posLogFinSupport_subset (φ f.leadingCoeff)⁻¹ hsub_a₀
  have harch_sum :
      (∑ w : InfinitePlace L, (w.mult : ℝ) * Real.posLog (w α)) ≤
        (Module.finrank ℚ L : ℝ) * Real.log (r : ℝ) +
          (∑ w : InfinitePlace L, (w.mult : ℝ) * Real.posLog (w (φ f.leadingCoeff)⁻¹)) +
          ∑ j ∈ Finset.range r,
            ∑ w : InfinitePlace L, (w.mult : ℝ) * Real.posLog (w (φ (f.coeff j))) := by
    have hstep :
        (∑ w : InfinitePlace L, (w.mult : ℝ) * Real.posLog (w α)) ≤
          ∑ w : InfinitePlace L,
            ((w.mult : ℝ) * Real.log (r : ℝ) +
              (w.mult : ℝ) * Real.posLog (w (φ f.leadingCoeff)⁻¹) +
              ∑ j ∈ Finset.range r, (w.mult : ℝ) * Real.posLog (w (φ (f.coeff j)))) := by
      refine Finset.sum_le_sum fun w _ => ?_
      have hw := mul_le_mul_of_nonneg_left (harch_pt w) (Nat.cast_nonneg w.mult)
      rw [mul_add, mul_add, Finset.mul_sum] at hw
      exact hw
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
      Finset.sum_comm (s := Finset.univ)] at hstep
    have hmult : (∑ w : InfinitePlace L, (w.mult : ℝ)) = (Module.finrank ℚ L : ℝ) := by
      exact_mod_cast InfinitePlace.sum_mult_eq (K := L)
    rwa [hmult] at hstep
  have hfin_sum :
      (∑ v ∈ S_all, Real.posLog (v α)) ≤
        (∑ v ∈ S_all, Real.posLog (v (φ f.leadingCoeff)⁻¹)) +
          ∑ j ∈ Finset.range r, ∑ v ∈ S_all, Real.posLog (v (φ (f.coeff j))) := by
    calc
      (∑ v ∈ S_all, Real.posLog (v α))
        ≤ ∑ v ∈ S_all,
            (Real.posLog (v (φ f.leadingCoeff)⁻¹) +
              ∑ j ∈ Finset.range r, Real.posLog (v (φ (f.coeff j)))) :=
          Finset.sum_le_sum fun v _ => hfin_pt v
      _ = (∑ v ∈ S_all, Real.posLog (v (φ f.leadingCoeff)⁻¹)) +
            ∑ j ∈ Finset.range r, ∑ v ∈ S_all, Real.posLog (v (φ (f.coeff j))) := by
          rw [Finset.sum_add_distrib, Finset.sum_comm]
  have hH_j_sum :
      (∑ j ∈ Finset.range r, Height.logHeight₁ (φ (f.coeff j))) =
        (∑ j ∈ Finset.range r,
          ∑ w : InfinitePlace L, (w.mult : ℝ) * Real.posLog (w (φ (f.coeff j)))) +
          ∑ j ∈ Finset.range r, ∑ v ∈ S_all, Real.posLog (v (φ (f.coeff j))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    exact logHeight₁_eq_sum_of_posLogFinSupport_subset _ (hsub_j j hj)
  have hH_total :
      Height.logHeight₁ α ≤
        (Module.finrank ℚ L : ℝ) * Real.log (r : ℝ) +
          Height.logHeight₁ (φ f.leadingCoeff)⁻¹ +
          ∑ j ∈ Finset.range r, Height.logHeight₁ (φ (f.coeff j)) := by
    linarith [hH_α, hH_a₀, hH_j_sum, harch_sum, hfin_sum]
  have hnL : (0 : ℝ) < (Module.finrank ℚ L : ℝ) := finrank_rat_cast_pos L
  have hdiv :
      absoluteLogHeight α ≤
        Real.log (r : ℝ) +
          absoluteLogHeight (φ f.leadingCoeff)⁻¹ +
          ∑ j ∈ Finset.range r, absoluteLogHeight (φ (f.coeff j)) := by
    unfold absoluteLogHeight
    have hd := div_le_div_of_nonneg_right hH_total hnL.le
    rw [add_div, add_div, mul_div_cancel_left₀ _ hnL.ne', Finset.sum_div] at hd
    exact hd
  rw [absoluteLogHeight_inv] at hdiv
  have hsum_succ :
      absoluteLogHeight (φ f.leadingCoeff) +
          (∑ j ∈ Finset.range r, absoluteLogHeight (φ (f.coeff j))) =
        ∑ j ∈ Finset.range (r + 1), absoluteLogHeight (φ (f.coeff j)) := by
    rw [Finset.sum_range_succ, add_comm]
    rfl
  have hbc :
      (∑ j ∈ Finset.range (r + 1), absoluteLogHeight (φ (f.coeff j))) ≤
        2 * (Module.finrank ℚ K : ℝ) *
          ∑ j ∈ Finset.range (r + 1), absoluteLogHeight (f.coeff j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => absoluteLogHeight_baseChange_le (f.coeff j)
  linarith [hdiv, hsum_succ, hbc]

/-- Exists a finite place `𝔔 : FinitePlace G` lying over `w : FinitePlace L` along `[Algebra L G]`. -/
lemma exists_lift_finitePlace (G : Type*) {L : Type*} [Field L] [NumberField L]
    [Field G] [NumberField G] [Algebra L G] (w : FinitePlace L) :
    ∃ 𝔔 : FinitePlace G, restrictFinitePlace L 𝔔 = w := by
  have _ : IsScalarTower ℤ (𝓞 L) (𝓞 G) :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext_int _ _)
  have _ : Algebra.IsIntegral (𝓞 L) (𝓞 G) := by
    refine ⟨fun x => ?_⟩
    have hxZ : IsIntegral ℤ x := Algebra.IsIntegral.isIntegral x
    exact hxZ.tower_top
  have hinj : Function.Injective (algebraMap (𝓞 L) (𝓞 G)) := by
    intro a b hab
    apply IsFractionRing.injective (𝓞 L) L
    apply (algebraMap L G).injective
    exact congrArg (algebraMap (𝓞 G) G) hab
  have hker : RingHom.ker (algebraMap (𝓞 L) (𝓞 G)) ≤ w.maximalIdeal.asIdeal := by
    intro a ha
    rw [RingHom.mem_ker, map_eq_zero_iff _ hinj] at ha
    rw [ha]
    exact w.maximalIdeal.asIdeal.zero_mem
  have hne_bot : w.maximalIdeal.asIdeal ≠ ⊥ := w.maximalIdeal.ne_bot
  obtain ⟨Q, hQ_prime, hQ_under⟩ :=
    w.maximalIdeal.asIdeal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := 𝓞 G) hker
  have hQ_ne_bot : Q ≠ ⊥ := by
    intro hbot
    apply hne_bot
    rw [← hQ_under, hbot]
    ext a
    simp only [Ideal.mem_comap, Ideal.mem_bot, map_eq_zero_iff _ hinj]
  let Q_sp : IsDedekindDomain.HeightOneSpectrum (𝓞 G) := ⟨Q, hQ_prime, hQ_ne_bot⟩
  let 𝔔 : FinitePlace G := FinitePlace.equivHeightOneSpectrum.symm Q_sp
  refine ⟨𝔔, ?_⟩
  have hQ_max : 𝔔.maximalIdeal = Q_sp := FinitePlace.equivHeightOneSpectrum.apply_symm_apply Q_sp
  have hw_sp :
      (⟨𝔔.maximalIdeal.asIdeal.under (𝓞 L),
        Ideal.comap_isPrime (algebraMap (𝓞 L) (𝓞 G)) 𝔔.maximalIdeal.asIdeal,
        Ideal.under_ne_bot (𝓞 L) 𝔔.maximalIdeal.ne_bot⟩ :
          IsDedekindDomain.HeightOneSpectrum (𝓞 L)) = w.maximalIdeal := by
    ext1
    dsimp only
    rw [hQ_max]
    exact hQ_under
  unfold restrictFinitePlace
  rw [hw_sp]
  exact FinitePlace.equivHeightOneSpectrum.symm_apply_apply w

lemma restrictFinitePlace_tower (K E M : Type*) [Field K] [NumberField K]
    [Field E] [NumberField E] [Field M] [NumberField M]
    [Algebra K E] [Algebra E M] [Algebra K M] [IsScalarTower K E M]
    (𝔓 : FinitePlace M) :
    restrictFinitePlace K (restrictFinitePlace E 𝔓) = restrictFinitePlace K 𝔓 := by
  have _ : IsScalarTower (𝓞 K) (𝓞 E) (𝓞 M) := by
    refine IsScalarTower.of_algebraMap_eq fun a => ?_
    apply IsFractionRing.injective (𝓞 M) M
    simp only [← NumberField.RingOfIntegers.coe_eq_algebraMap]
    exact IsScalarTower.algebraMap_apply K E M (a : K)
  unfold restrictFinitePlace
  congr 1
  ext1
  dsimp only
  have hmid :
      (FinitePlace.equivHeightOneSpectrum.symm
        ⟨𝔓.maximalIdeal.asIdeal.under (𝓞 E),
          Ideal.comap_isPrime (algebraMap (𝓞 E) (𝓞 M)) 𝔓.maximalIdeal.asIdeal,
          Ideal.under_ne_bot (𝓞 E) 𝔓.maximalIdeal.ne_bot⟩).maximalIdeal.asIdeal =
      𝔓.maximalIdeal.asIdeal.under (𝓞 E) := by
    have h := FinitePlace.equivHeightOneSpectrum.apply_symm_apply
      (⟨𝔓.maximalIdeal.asIdeal.under (𝓞 E),
        Ideal.comap_isPrime (algebraMap (𝓞 E) (𝓞 M)) 𝔓.maximalIdeal.asIdeal,
        Ideal.under_ne_bot (𝓞 E) 𝔓.maximalIdeal.ne_bot⟩ :
          IsDedekindDomain.HeightOneSpectrum (𝓞 E))
    exact congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal h
  rw [hmid]
  ext a
  simp [Ideal.under, Ideal.mem_comap, IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 E) (𝓞 M)]

/-- General root-difference product formula for arbitrary (not necessarily monic) separable
polynomials `f : K[X]` (`1 ≤ f.natDegree`) splitting over `G`:
`(φ f.leadingCoeff) ^ (2 * r - 2) * ∏ α ∈ R, ∏ β ∈ R.erase α, (α - β) = (-1) ^ (r * (r - 1) / 2) * φ f.discr`. -/
lemma leadingCoeff_pow_mul_prod_root_diffs_eq_discr
    {K G : Type*} [Field K] [Field G] [Algebra K G]
    {f : K[X]} (hsep : f.Separable) (hr1 : 1 ≤ f.natDegree)
    (hsp : (f.map (algebraMap K G)).Splits) :
    (algebraMap K G f.leadingCoeff) ^ (2 * f.natDegree - 2) *
        (∏ α ∈ (f.map (algebraMap K G)).roots.toFinset,
          ∏ β ∈ (f.map (algebraMap K G)).roots.toFinset.erase α, (α - β)) =
      (-1 : G) ^ (f.natDegree * (f.natDegree - 1) / 2) * algebraMap K G f.discr := by
  let φ := algebraMap K G
  let f_G := f.map φ
  let R := f_G.roots.toFinset
  let r := f.natDegree
  change (φ f.leadingCoeff) ^ (2 * r - 2) * (∏ α ∈ R, ∏ β ∈ R.erase α, (α - β)) =
    (-1 : G) ^ (r * (r - 1) / 2) * φ f.discr
  have hf_ne : f ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hr1; omega
  have ha₀_ne : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf_ne
  have hφa₀_ne : φ f.leadingCoeff ≠ 0 := (map_ne_zero φ).mpr ha₀_ne
  have hdeg_pos : 0 < f.degree := Polynomial.natDegree_pos_iff_degree_pos.mp hr1
  have hres_K := Polynomial.resultant_deriv hdeg_pos
  change Polynomial.resultant f f.derivative r (r - 1) =
    (-1 : K) ^ (r * (r - 1) / 2) * f.leadingCoeff * f.discr at hres_K
  have hmap_res :
      Polynomial.resultant f_G f_G.derivative r (r - 1) =
        (-1 : G) ^ (r * (r - 1) / 2) * φ f.leadingCoeff * φ f.discr := by
    have hderiv_map : f_G.derivative = f.derivative.map φ := Polynomial.derivative_map f φ
    dsimp only [f_G] at hderiv_map ⊢
    rw [hderiv_map, Polynomial.resultant_map_map, hres_K, map_mul, map_mul,
      map_pow, map_neg, map_one]
  have hr_G : f_G.natDegree = r := f.natDegree_map_eq_of_injective φ.injective
  have hlead_G : f_G.leadingCoeff = φ f.leadingCoeff :=
    Polynomial.leadingCoeff_map_of_injective φ.injective f
  have hsep_G : f_G.Separable := hsep.map
  have hnodup : f_G.roots.Nodup := Polynomial.nodup_roots hsep_G
  have hderiv_deg : f_G.derivative.natDegree ≤ r - 1 := by
    have h := Polynomial.natDegree_derivative_le f_G
    omega
  have hres_G := Polynomial.resultant_eq_prod_eval f_G f_G.derivative (r - 1) hderiv_deg hsp
  rw [hr_G, hlead_G, multiset_map_prod_eq_finset_prod hnodup] at hres_G
  let P_mon : G[X] := Polynomial.C (φ f.leadingCoeff)⁻¹ * f_G
  have hfG_eq : f_G = Polynomial.C (φ f.leadingCoeff) * P_mon := by
    dsimp only [P_mon]
    rw [← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hφa₀_ne, Polynomial.C_1, one_mul]
  have hmon_P : P_mon.Monic := by
    rw [Polynomial.Monic.def]
    dsimp only [P_mon]
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hlead_G, inv_mul_cancel₀ hφa₀_ne]
  have hsp_P : P_mon.Splits :=
    hsp.of_dvd (Polynomial.map_ne_zero hf_ne)
      ⟨Polynomial.C (φ f.leadingCoeff), by rw [mul_comm]; exact hfG_eq⟩
  have hroots_P : P_mon.roots = f_G.roots := by
    dsimp only [P_mon]
    exact Polynomial.roots_C_mul f_G (inv_ne_zero hφa₀_ne)
  have hnodup_P : P_mon.roots.Nodup := hroots_P ▸ hnodup
  have hR_card : R.card = r := by
    dsimp only [R]
    rw [Multiset.toFinset_card_of_nodup hnodup, ← hsp.natDegree_eq_card_roots, hr_G]
  have hinner :
      (∏ α ∈ R, f_G.derivative.eval α) =
        (φ f.leadingCoeff) ^ r * ∏ α ∈ R, ∏ β ∈ R.erase α, (α - β) := by
    have hpt :
        ∀ α ∈ R,
          f_G.derivative.eval α =
            φ f.leadingCoeff * ∏ β ∈ R.erase α, (α - β) := by
      intro α hα
      have hα_P : α ∈ P_mon.roots := by
        rw [hroots_P]; exact Multiset.mem_toFinset.mp hα
      have hd_eq : f_G.derivative = Polynomial.C (φ f.leadingCoeff) * P_mon.derivative := by
        conv_lhs => rw [hfG_eq]
        rw [Polynomial.derivative_C_mul]
      rw [hd_eq, Polynomial.eval_mul, Polynomial.eval_C,
        hsp_P.eval_root_derivative hmon_P hα_P,
        multiset_map_prod_eq_finset_prod (hnodup_P.erase α)]
      have hto : (P_mon.roots.erase α).toFinset = R.erase α := by
        rw [hroots_P]
        ext x
        simp only [R, Multiset.mem_toFinset, Finset.mem_erase]
        rw [← Multiset.count_pos, ← Multiset.count_pos]
        by_cases hxa : x = α
        · subst hxa
          have hle1 : Multiset.count x f_G.roots ≤ 1 :=
            Multiset.nodup_iff_count_le_one.mp hnodup x
          have hc0 : Multiset.count x f_G.roots - 1 = 0 := Nat.sub_eq_zero_of_le hle1
          rw [Multiset.count_erase_self, hc0]
          simp
        · rw [Multiset.count_erase_of_ne hxa]
          simp [hxa]
      rw [hto]
    rw [Finset.prod_congr rfl hpt, Finset.prod_mul_distrib, Finset.prod_const, hR_card]
  rw [hinner] at hres_G
  have hcomb :
      (φ f.leadingCoeff) ^ (r - 1) *
          ((φ f.leadingCoeff) ^ r * ∏ α ∈ R, ∏ β ∈ R.erase α, (α - β)) =
        φ f.leadingCoeff *
          ((φ f.leadingCoeff) ^ (2 * r - 2) * ∏ α ∈ R, ∏ β ∈ R.erase α, (α - β)) := by
    rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_succ']
    have hexp : r - 1 + r = 2 * r - 2 + 1 := by omega
    rw [hexp]
  have heq :
      φ f.leadingCoeff *
          ((φ f.leadingCoeff) ^ (2 * r - 2) * ∏ α ∈ R, ∏ β ∈ R.erase α, (α - β)) =
        φ f.leadingCoeff * ((-1 : G) ^ (r * (r - 1) / 2) * φ f.discr) := by
    rw [← hcomb, ← hres_G, hmap_res]
    ring
  exact mul_left_cancel₀ hφa₀_ne heq

/-- At any finite place `𝔔 : FinitePlace G` of a splitting field `G` of `f : K[X]` whose
restriction `v = restrictFinitePlace K 𝔔` lies outside `curveBadPlaces f b` (`b ≠ 0`, `1 ≤ deg f`,
`f` separable), every root `β ∈ (f.map (algebraMap K G)).roots.toFinset` satisfies `𝔔 β ≤ 1`, and
every pair of distinct roots `β₁ ≠ β₂` satisfies `𝔔 (β₁ - β₂) = 1`. -/
lemma splitting_roots_integral_and_unit_diffs_outside_curveBadPlaces
    {K G : Type*} [Field K] [NumberField K] [Field G] [NumberField G] [Algebra K G]
    {f : K[X]} (hsep : f.Separable) (hr1 : 1 ≤ f.natDegree)
    {b : K} (hb : b ≠ 0)
    (hsp : (f.map (algebraMap K G)).Splits)
    (𝔔 : FinitePlace G) (hv : restrictFinitePlace K 𝔔 ∉ curveBadPlaces f b) :
    (∀ β ∈ (f.map (algebraMap K G)).roots.toFinset, 𝔔 β ≤ 1) ∧
    (∀ β₁ ∈ (f.map (algebraMap K G)).roots.toFinset,
      ∀ β₂ ∈ (f.map (algebraMap K G)).roots.toFinset, β₁ ≠ β₂ → 𝔔 (β₁ - β₂) = 1) := by
  let φ := algebraMap K G
  let R := (f.map φ).roots.toFinset
  let v := restrictFinitePlace K 𝔔
  let r := f.natDegree
  change (∀ β ∈ R, 𝔔 β ≤ 1) ∧ (∀ β₁ ∈ R, ∀ β₂ ∈ R, β₁ ≠ β₂ → 𝔔 (β₁ - β₂) = 1)
  have hf_ne : f ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hr1; omega
  have hdiscr_ne : f.discr ≠ 0 := by
    have hprod := leadingCoeff_pow_mul_prod_root_diffs_eq_discr hsep hr1 hsp
    intro hd0
    rw [hd0, map_zero, mul_zero] at hprod
    have ha₀_ne : φ f.leadingCoeff ≠ 0 :=
      (map_ne_zero φ).mpr (Polynomial.leadingCoeff_ne_zero.mpr hf_ne)
    rcases mul_eq_zero.mp hprod with hpow | hpr
    · exact pow_ne_zero _ ha₀_ne hpow
    · rw [Finset.prod_eq_zero_iff] at hpr
      rcases hpr with ⟨α, _, hpr2⟩
      rw [Finset.prod_eq_zero_iff] at hpr2
      rcases hpr2 with ⟨β, hβ, hdiff⟩
      exact (Finset.ne_of_mem_erase hβ) (sub_eq_zero.mp hdiff).symm
  obtain ⟨hcoeff_v, ha₀_v, _, hdiscr_v⟩ := notMem_curveBadPlaces hf_ne hb hdiscr_ne hv
  have h𝔔_coeff : ∀ j : ℕ, 𝔔 (φ (f.coeff j)) ≤ 1 :=
    fun j => (finitePlace_algebraMap_le_one_iff 𝔔 (f.coeff j)).mpr (hcoeff_v j)
  have h𝔔_a₀ : 𝔔 (φ f.leadingCoeff) = 1 :=
    (finitePlace_algebraMap_eq_one_iff 𝔔 f.leadingCoeff).mpr ha₀_v
  have h𝔔_discr : 𝔔 (φ f.discr) = 1 :=
    (finitePlace_algebraMap_eq_one_iff 𝔔 f.discr).mpr hdiscr_v
  have hroots_le1 : ∀ β ∈ R, 𝔔 β ≤ 1 := by
    intro β hβ
    by_contra hgt1
    push Not at hgt1
    have hβ_pos : 0 < 𝔔 β := zero_lt_one.trans hgt1
    have hpow_pos : 0 < (𝔔 β) ^ (r - 1) := pow_pos hβ_pos _
    have hβ_ne : β ≠ 0 := by intro h0; rw [h0, map_zero] at hgt1; linarith
    have heval : Polynomial.eval β (f.map φ) = 0 :=
      (Polynomial.mem_roots (Polynomial.map_ne_zero hf_ne)).mp (Multiset.mem_toFinset.mp hβ)
    have hsum_eq :
        φ f.leadingCoeff * β ^ r = -∑ j ∈ Finset.range r, φ (f.coeff j) * β ^ j := by
      have hev : (∑ j ∈ Finset.range (r + 1), φ (f.coeff j) * β ^ j) = 0 := by
        have h1 := Polynomial.eval_eq_sum_range (p := f.map φ) β
        rw [f.natDegree_map_eq_of_injective φ.injective] at h1
        rw [← heval, h1]
        exact Finset.sum_congr rfl fun j _ => by rw [Polynomial.coeff_map]
      rw [Finset.sum_range_succ] at hev
      exact eq_neg_of_add_eq_zero_right hev
    have h1 : (𝔔 β) ^ r = 𝔔 (∑ j ∈ Finset.range r, φ (f.coeff j) * β ^ j) := by
      have h := congrArg 𝔔 hsum_eq
      rw [map_mul, h𝔔_a₀, one_mul, map_pow, map_neg_eq_map] at h
      exact h
    have hpull :
        (∑ j ∈ Finset.range r, φ (f.coeff j) * β ^ j) =
          β ^ (r - 1) * ∑ j ∈ Finset.range r, (φ (f.coeff j) * β ^ j) / β ^ (r - 1) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [mul_div_cancel₀ _ (pow_ne_zero _ hβ_ne)]
    have hsum_le1 :
        𝔔 (∑ j ∈ Finset.range r, (φ (f.coeff j) * β ^ j) / β ^ (r - 1)) ≤ 1 := by
      refine (finitePlace_finset_sum_le_prod_max_one 𝔔 (Finset.range r) _).trans ?_
      have hterm1 :
          ∀ j ∈ Finset.range r,
            max 1 (𝔔 ((φ (f.coeff j) * β ^ j) / β ^ (r - 1))) = 1 := by
        intro j hj
        have hj_le : j ≤ r - 1 := by have := Finset.mem_range.mp hj; omega
        apply max_eq_left
        rw [map_div₀, map_mul, map_pow, map_pow, div_le_one hpow_pos]
        calc
          𝔔 (φ (f.coeff j)) * (𝔔 β) ^ j
            ≤ 1 * (𝔔 β) ^ (r - 1) :=
              mul_le_mul (h𝔔_coeff j) (pow_le_pow_right₀ hgt1.le hj_le)
                (pow_nonneg (apply_nonneg 𝔔 β) j) zero_le_one
          _ = (𝔔 β) ^ (r - 1) := one_mul _
      rw [Finset.prod_congr rfl hterm1, Finset.prod_const_one]
    rw [hpull, map_mul, map_pow] at h1
    have hr1' : 1 ≤ r := hr1
    have hr_eq : r = r - 1 + 1 := (Nat.sub_add_cancel hr1').symm
    have hr_pow : (𝔔 β) ^ r = 𝔔 β * (𝔔 β) ^ (r - 1) := by
      conv_lhs => rw [hr_eq, pow_succ, mul_comm]
    rw [hr_pow] at h1
    have hle : 𝔔 β * (𝔔 β) ^ (r - 1) ≤ 1 * (𝔔 β) ^ (r - 1) := by
      nlinarith [h1, hsum_le1, hpow_pos]
    linarith [le_of_mul_le_mul_right hle hpow_pos, hgt1]
  refine ⟨hroots_le1, ?_⟩
  intro β₁ hβ₁ β₂ hβ₂ hne
  have hdiff_le1 : ∀ α₁ ∈ R, ∀ α₂ ∈ R, 𝔔 (α₁ - α₂) ≤ 1 := by
    intro α₁ hα₁ α₂ hα₂
    rw [sub_eq_add_neg]
    have h := FinitePlace.add_le 𝔔 α₁ (-α₂)
    rw [map_neg_eq_map] at h
    exact h.trans (max_le (hroots_le1 α₁ hα₁) (hroots_le1 α₂ hα₂))
  have hprod_eq := congrArg 𝔔 (leadingCoeff_pow_mul_prod_root_diffs_eq_discr hsep hr1 hsp)
  change 𝔔 ((φ f.leadingCoeff) ^ (2 * r - 2) * (∏ α ∈ R, ∏ β ∈ R.erase α, (α - β))) =
    𝔔 ((-1 : G) ^ (r * (r - 1) / 2) * φ f.discr) at hprod_eq
  have hsign1 : 𝔔 ((-1 : G) ^ (r * (r - 1) / 2)) = 1 := by
    rw [map_pow, map_neg_eq_map, map_one, one_pow]
  rw [map_mul, map_pow, h𝔔_a₀, one_pow, one_mul, map_mul, hsign1, one_mul, h𝔔_discr] at hprod_eq
  rw [map_prod] at hprod_eq
  have hβ₂_er : β₂ ∈ R.erase β₁ := Finset.mem_erase.mpr ⟨hne.symm, hβ₂⟩
  have houter_le1 : ∀ α ∈ R, 𝔔 (∏ β ∈ R.erase α, (α - β)) ≤ 1 := by
    intro α hα
    rw [map_prod]
    exact finset_prod_le_one_of_nonneg_of_le_one (R.erase α) _
      (fun _ _ => apply_nonneg 𝔔 _)
      (fun β hβ => hdiff_le1 α hα β (Finset.mem_of_mem_erase hβ))
  have houter_β₁_eq1 : 𝔔 (∏ β ∈ R.erase β₁, (β₁ - β)) = 1 := by
    rw [← Finset.mul_prod_erase R _ hβ₁] at hprod_eq
    have hrest_le1 : (∏ α ∈ R.erase β₁, 𝔔 (∏ β ∈ R.erase α, (α - β))) ≤ 1 :=
      finset_prod_le_one_of_nonneg_of_le_one (R.erase β₁) _
        (fun _ _ => apply_nonneg 𝔔 _)
        (fun α hα => houter_le1 α (Finset.mem_of_mem_erase hα))
    have h1 := houter_le1 β₁ hβ₁
    have hnn1 : 0 ≤ 𝔔 (∏ β ∈ R.erase β₁, (β₁ - β)) := apply_nonneg 𝔔 _
    nlinarith [hprod_eq, h1, hrest_le1, hnn1]
  rw [map_prod, ← Finset.mul_prod_erase (R.erase β₁) _ hβ₂_er] at houter_β₁_eq1
  have hrest2_le1 : (∏ β ∈ (R.erase β₁).erase β₂, 𝔔 (β₁ - β)) ≤ 1 :=
    finset_prod_le_one_of_nonneg_of_le_one ((R.erase β₁).erase β₂) _
      (fun _ _ => apply_nonneg 𝔔 _)
      (fun β hβ => hdiff_le1 β₁ hβ₁ β (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hβ)))
  have h12 := hdiff_le1 β₁ hβ₁ β₂ hβ₂
  have hnn12 : 0 ≤ 𝔔 (β₁ - β₂) := apply_nonneg 𝔔 _
  nlinarith [houter_β₁_eq1, h12, hrest2_le1, hnn12]

lemma ordPlace_eq_zero_of_finitePlace_eq_one {L : Type*} [Field L] [NumberField L]
    (w : FinitePlace L) {z : L} (hz1 : w z = 1) :
    ordPlace w z = 0 := by
  have hz : z ≠ 0 := by intro h0; rw [h0, map_zero] at hz1; norm_num at hz1
  exact ordPlace_eq_zero_of_notMem_sUnitSupport hz
    (fun hmem => ((mem_sUnitSupport_iff hz w).mp hmem) hz1)

/-- **Pointwise Ratio Valuation `m`-Divisibility Outside `curveBadPlaces f b`**:
For any tower `K ⊆ L ⊆ G` where `f : K[X]` (`2 ≤ f.natDegree`, `f.Separable`) splits over `G`, any
two distinct roots `α₁ ≠ α₂` of `f.map (algebraMap K L)` in `L`, any `b ∈ K \ {0}`, `m : ℕ`, and
any solution `(x, y) ∈ K × K` to `f.eval x = b * y ^ m` with `algebraMap K L x ≠ α₁` and
`algebraMap K L x ≠ α₂`, at **every** finite place `w : FinitePlace L` with
`restrictFinitePlace K w ∉ curveBadPlaces f b` (including places lying over `S \ curveBadPlaces f b`),
`(m : ℤ) ∣ ordPlace w ((algebraMap K L x - α₁) / (algebraMap K L x - α₂))`. -/
theorem ordPlace_root_sub_ratio_dvd_of_eval_eq_mul_pow
    {K L G : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field G] [NumberField G] [Algebra K L] [Algebra L G] [Algebra K G]
    [IsScalarTower K L G]
    {f : K[X]} (hsep : f.Separable) (hr2 : 2 ≤ f.natDegree)
    {b : K} (hb : b ≠ 0) {m : ℕ} (hm1 : 1 ≤ m)
    (hsp : (f.map (algebraMap K G)).Splits)
    {α₁ α₂ : L} (hα₁ : Polynomial.eval α₁ (f.map (algebraMap K L)) = 0)
    (hα₂ : Polynomial.eval α₂ (f.map (algebraMap K L)) = 0)
    {x y : K} (heq : f.eval x = b * y ^ m)
    (hx₁ : algebraMap K L x ≠ α₁) (hx₂ : algebraMap K L x ≠ α₂)
    (w : FinitePlace L) (hv : restrictFinitePlace K w ∉ curveBadPlaces f b) :
    (m : ℤ) ∣ ordPlace w ((algebraMap K L x - α₁) / (algebraMap K L x - α₂)) := by
  let φ := algebraMap K L
  let ψ := algebraMap L G
  let χ := algebraMap K G
  have hχ_eq : χ = ψ.comp φ :=
    RingHom.ext fun z => IsScalarTower.algebraMap_apply K L G z
  have hr1 : 1 ≤ f.natDegree := by omega
  have hf_ne : f ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hr1; omega
  have ha₀_ne : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf_ne
  obtain ⟨𝔔, h𝔔_w⟩ := exists_lift_finitePlace G w
  have h𝔔_v : restrictFinitePlace K 𝔔 ∉ curveBadPlaces f b := by
    rw [← restrictFinitePlace_tower K L G 𝔔, h𝔔_w]
    exact hv
  obtain ⟨hroots_int, hroots_diff⟩ :=
    splitting_roots_integral_and_unit_diffs_outside_curveBadPlaces hsep hr1 hb hsp 𝔔 h𝔔_v
  let R := (f.map χ).roots.toFinset
  have hmem_R : ∀ α : L, Polynomial.eval α (f.map φ) = 0 → ψ α ∈ R := by
    intro α hα
    dsimp only [R]
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.map_ne_zero hf_ne),
      Polynomial.IsRoot.def, hχ_eq, ← Polynomial.map_map, Polynomial.eval_map,
      Polynomial.eval₂_hom, hα, map_zero]
  have hα₁_R : ψ α₁ ∈ R := hmem_R α₁ hα₁
  have hα₂_R : ψ α₂ ∈ R := hmem_R α₂ hα₂
  have hw_α₁ : w α₁ ≤ 1 := by
    rw [← h𝔔_w, ← finitePlace_algebraMap_le_one_iff]
    exact hroots_int (ψ α₁) hα₁_R
  have hw_α₂ : w α₂ ≤ 1 := by
    rw [← h𝔔_w, ← finitePlace_algebraMap_le_one_iff]
    exact hroots_int (ψ α₂) hα₂_R
  have hsub₁_ne : φ x - α₁ ≠ 0 := sub_ne_zero.mpr hx₁
  have hsub₂_ne : φ x - α₂ ≠ 0 := sub_ne_zero.mpr hx₂
  by_cases hy0 : y = 0
  · have hfx0 : Polynomial.eval (φ x) (f.map φ) = 0 := by
      rw [Polynomial.eval_map, Polynomial.eval₂_hom, heq, hy0,
        zero_pow (by omega : m ≠ 0), mul_zero, map_zero]
    have hφx_R : ψ (φ x) ∈ R := hmem_R (φ x) hfx0
    have hu1 : 𝔔 (ψ (φ x - α₁)) = 1 := by
      rw [map_sub]
      exact hroots_diff _ hφx_R _ hα₁_R (fun h => hx₁ (ψ.injective h))
    have hu2 : 𝔔 (ψ (φ x - α₂)) = 1 := by
      rw [map_sub]
      exact hroots_diff _ hφx_R _ hα₂_R (fun h => hx₂ (ψ.injective h))
    have hw1 : w (φ x - α₁) = 1 := by
      rw [← h𝔔_w, ← finitePlace_algebraMap_eq_one_iff]; exact hu1
    have hw2 : w (φ x - α₂) = 1 := by
      rw [← h𝔔_w, ← finitePlace_algebraMap_eq_one_iff]; exact hu2
    have hdiv1 : w ((φ x - α₁) / (φ x - α₂)) = 1 := by rw [map_div₀, hw1, hw2, div_one]
    rw [ordPlace_eq_zero_of_finitePlace_eq_one w hdiv1]
    exact dvd_zero (m : ℤ)
  · rcases lt_or_ge 1 (w (φ x)) with hgt1 | hle1
    · have hw1 : w (φ x - α₁) = w (φ x) :=
        finitePlace_sub_eq_left_of_gt w (hw_α₁.trans_lt hgt1)
      have hw2 : w (φ x - α₂) = w (φ x) :=
        finitePlace_sub_eq_left_of_gt w (hw_α₂.trans_lt hgt1)
      have hx_pos : 0 < w (φ x) := zero_lt_one.trans hgt1
      have hdiv1 : w ((φ x - α₁) / (φ x - α₂)) = 1 := by
        rw [map_div₀, hw1, hw2, div_self hx_pos.ne']
      rw [ordPlace_eq_zero_of_finitePlace_eq_one w hdiv1]
      exact dvd_zero (m : ℤ)
    · have hsingle :
          ∀ α : L,
            Polynomial.eval α (f.map φ) = 0 →
            w α ≤ 1 →
            φ x ≠ α →
            (m : ℤ) ∣ ordPlace w (φ x - α) := by
        intro α hα hw_α hne_xα
        have hdiff_le1 : w (φ x - α) ≤ 1 := by
          rw [sub_eq_add_neg]
          have h := FinitePlace.add_le w (φ x) (-α)
          rw [map_neg_eq_map] at h
          exact h.trans (max_le hle1 hw_α)
        rcases eq_or_lt_of_le hdiff_le1 with heq1 | hlt1
        · rw [ordPlace_eq_zero_of_finitePlace_eq_one w heq1]
          exact dvd_zero (m : ℤ)
        · obtain ⟨Q₁, hQ₁⟩ := Polynomial.dvd_iff_isRoot.mpr hα
          have hmap_Q₁ :
              f.map χ = (X - Polynomial.C (ψ α)) * (Q₁.map ψ) := by
            rw [hχ_eq, ← Polynomial.map_map, hQ₁, Polynomial.map_mul,
              Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
          have hnodup : (f.map χ).roots.Nodup := Polynomial.nodup_roots hsep.map
          have hlead_G : (f.map χ).leadingCoeff = χ f.leadingCoeff :=
            Polynomial.leadingCoeff_map_of_injective χ.injective f
          have hprod_G :
              f.map χ =
                Polynomial.C (χ f.leadingCoeff) *
                  ∏ β ∈ R, (X - Polynomial.C β) := by
            have h1 := hsp.eq_prod_roots
            rw [hlead_G] at h1
            conv_lhs => rw [h1]
            congr 1
            dsimp only [R]
            have hmap_ms :
                (Multiset.map (fun a : G => X - Polynomial.C a) (f.map χ).roots).prod =
                  ∏ β ∈ (f.map χ).roots.toFinset, (X - Polynomial.C β) :=
              multiset_map_prod_eq_finset_prod hnodup (fun a : G => X - Polynomial.C a)
            exact hmap_ms
          have hα_in_R : ψ α ∈ R := hmem_R α hα
          rw [← Finset.mul_prod_erase R _ hα_in_R] at hprod_G
          have hprod_G' :
              (X - Polynomial.C (ψ α)) * (Q₁.map ψ) =
                (X - Polynomial.C (ψ α)) *
                  (Polynomial.C (χ f.leadingCoeff) *
                    ∏ β ∈ R.erase (ψ α), (X - Polynomial.C β)) := by
            rw [← hmap_Q₁, hprod_G]
            ring
          have hQ₁_eq :
              Q₁.map ψ =
                Polynomial.C (χ f.leadingCoeff) *
                  ∏ β ∈ R.erase (ψ α), (X - Polynomial.C β) :=
            mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero (ψ α)) hprod_G'
          have heval_Q₁ :
              ψ (Q₁.eval (φ x)) =
                χ f.leadingCoeff * ∏ β ∈ R.erase (ψ α), (ψ (φ x) - β) := by
            have h := congrArg (Polynomial.eval (ψ (φ x))) hQ₁_eq
            simpa [Polynomial.eval_map, Polynomial.eval₂_hom, Polynomial.eval_mul,
              Polynomial.eval_C, Polynomial.eval_prod] using h
          have hdiscr_ne : f.discr ≠ 0 := by
            have hpr := leadingCoeff_pow_mul_prod_root_diffs_eq_discr hsep hr1 hsp
            intro hd0; rw [hd0, map_zero, mul_zero] at hpr
            rcases mul_eq_zero.mp hpr with hp | hp2
            · exact pow_ne_zero _ ((map_ne_zero χ).mpr ha₀_ne) hp
            · rw [Finset.prod_eq_zero_iff] at hp2
              rcases hp2 with ⟨γ1, _, hp3⟩
              rw [Finset.prod_eq_zero_iff] at hp3
              rcases hp3 with ⟨γ2, hγ2, h0⟩
              exact (Finset.ne_of_mem_erase hγ2) (sub_eq_zero.mp h0).symm
          obtain ⟨_, _, hb_v, _⟩ := notMem_curveBadPlaces hf_ne hb hdiscr_ne hv
          have h𝔔_a₀ : 𝔔 (χ f.leadingCoeff) = 1 :=
            (finitePlace_algebraMap_eq_one_iff 𝔔 f.leadingCoeff).mpr
              (notMem_curveBadPlaces hf_ne hb hdiscr_ne h𝔔_v).2.1
          have h𝔔_xα_lt1 : 𝔔 (ψ (φ x) - ψ α) < 1 := by
            by_contra hge1
            push Not at hge1
            have hle_G : 𝔔 (ψ (φ x - α)) ≤ 1 := by
              rw [finitePlace_algebraMap_le_one_iff, h𝔔_w]; exact hlt1.le
            rw [map_sub] at hle_G
            have heq_G : 𝔔 (ψ (φ x - α)) = 1 := by
              rw [map_sub]; exact le_antisymm hle_G hge1
            rw [finitePlace_algebraMap_eq_one_iff, h𝔔_w] at heq_G
            linarith
          have h𝔔_Q₁ : 𝔔 (ψ (Q₁.eval (φ x))) = 1 := by
            rw [heval_Q₁, map_mul, h𝔔_a₀, one_mul, map_prod]
            have hterm1 : ∀ β ∈ R.erase (ψ α), 𝔔 (ψ (φ x) - β) = 1 := by
              intro β hβ
              have hne_αβ : ψ α ≠ β := (Finset.ne_of_mem_erase hβ).symm
              have hdiff1 : 𝔔 (ψ α - β) = 1 :=
                hroots_diff (ψ α) hα_in_R β (Finset.mem_of_mem_erase hβ) hne_αβ
              have hrw : ψ (φ x) - β = (ψ α - β) - (ψ α - ψ (φ x)) := by ring
              have hlt_neg : 𝔔 (ψ α - ψ (φ x)) < 𝔔 (ψ α - β) := by
                have hn : ψ α - ψ (φ x) = -(ψ (φ x) - ψ α) := by ring
                rw [hn, map_neg_eq_map, hdiff1]
                exact h𝔔_xα_lt1
              rw [hrw, finitePlace_sub_eq_left_of_gt 𝔔 hlt_neg, hdiff1]
            rw [Finset.prod_congr rfl hterm1, Finset.prod_const_one]
          have hw_Q₁ : w (Q₁.eval (φ x)) = 1 := by
            rw [← h𝔔_w, ← finitePlace_algebraMap_eq_one_iff]; exact h𝔔_Q₁
          have hQ₁_ne : Q₁.eval (φ x) ≠ 0 := by
            intro h0; rw [h0, map_zero] at hw_Q₁; norm_num at hw_Q₁
          have hprod_eval :
              (φ x - α) * Q₁.eval (φ x) = φ b * (φ y) ^ m := by
            have h1 := congrArg (Polynomial.eval (φ x)) hQ₁
            simp only [Polynomial.eval_map, Polynomial.eval₂_hom, heq, map_mul, map_pow,
              Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
              Polynomial.eval_C] at h1
            exact h1.symm
          have hw_b : w (φ b) = 1 :=
            (finitePlace_algebraMap_eq_one_iff w b).mpr hb_v
          have hφb_ne : φ b ≠ 0 := (map_ne_zero φ).mpr hb
          have hφy_ne : φ y ≠ 0 := (map_ne_zero φ).mpr hy0
          have hord_eq :
              ordPlace w ((φ x - α) * Q₁.eval (φ x)) =
                ordPlace w (φ b * (φ y) ^ m) := by rw [hprod_eval]
          rw [ordPlace_mul w (sub_ne_zero.mpr hne_xα) hQ₁_ne,
            ordPlace_eq_zero_of_finitePlace_eq_one w hw_Q₁, add_zero,
            ordPlace_mul w hφb_ne (pow_ne_zero m hφy_ne),
            ordPlace_eq_zero_of_finitePlace_eq_one w hw_b, zero_add,
            ordPlace_pow w hφy_ne m] at hord_eq
          exact ⟨ordPlace w (φ y), hord_eq⟩
      rw [ordPlace_div w hsub₁_ne hsub₂_ne]
      exact dvd_sub (hsingle α₁ hα₁ hw_α₁ hx₁) (hsingle α₂ hα₂ hw_α₂ hx₂)

/-! ## Section 3: Stepwise `differentIdeal` Unramifiedness and Serre Discriminant Bound -/

/-- For any number-field extension `E₀ ⊆ E₁`, any primitive integral element `τ ∈ 𝓞 E₁` with
`Algebra.adjoin E₀ {algebraMap (𝓞 E₁) E₁ τ} = ⊤`, and any monic polynomial `P ∈ (𝓞 E₀)[X]`
vanishing at `τ`, `aeval τ (derivative P)` belongs to `differentIdeal (𝓞 E₀) (𝓞 E₁)`. -/
lemma aeval_derivative_mem_differentIdeal_of_monic_root
    (E₀ E₁ : Type*) [Field E₀] [NumberField E₀] [Field E₁] [NumberField E₁] [Algebra E₀ E₁]
    (τ : 𝓞 E₁) (hadj : Algebra.adjoin E₀ ({algebraMap (𝓞 E₁) E₁ τ} : Set E₁) = ⊤)
    (P : (𝓞 E₀)[X]) (hP_monic : P.Monic) (hP_eval : Polynomial.aeval τ P = 0) :
    Polynomial.aeval τ (Polynomial.derivative P) ∈ differentIdeal (𝓞 E₀) (𝓞 E₁) := by
  let _ : Algebra (𝓞 E₀) E₁ := ((algebraMap E₀ E₁).comp (algebraMap (𝓞 E₀) E₀)).toAlgebra
  have _ : IsScalarTower (𝓞 E₀) E₀ E₁ := IsScalarTower.of_algebraMap_eq' rfl
  have _ : IsScalarTower (𝓞 E₀) (𝓞 E₁) E₁ :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have _ : Algebra.IsSeparable E₀ E₁ := Algebra.IsSeparable.of_integral E₀ E₁
  have hτ_int : IsIntegral (𝓞 E₀) τ := ⟨P, hP_monic, by simpa [Polynomial.aeval_def] using hP_eval⟩
  obtain ⟨G, hPG⟩ := minpoly.isIntegrallyClosed_dvd hτ_int hP_eval
  have hderiv :
      Polynomial.derivative P =
        Polynomial.derivative (minpoly (𝓞 E₀) τ) * G +
          minpoly (𝓞 E₀) τ * Polynomial.derivative G := by
    rw [hPG, Polynomial.derivative_mul]
  have heval_d :
      Polynomial.aeval τ (Polynomial.derivative P) =
        Polynomial.aeval τ (Polynomial.derivative (minpoly (𝓞 E₀) τ)) *
          Polynomial.aeval τ G := by
    rw [hderiv, map_add, map_mul, map_mul, minpoly.aeval (𝓞 E₀) τ, zero_mul, add_zero]
  rw [heval_d]
  exact Ideal.mul_mem_right _ _ (aeval_derivative_mem_differentIdeal (𝓞 E₀) E₀ E₁ τ hadj)

/-- Asserts that no height-one prime `𝔓` of `𝓞 E` lying outside `T_K : Finset (FinitePlace K)`
divides `differentIdeal (𝓞 K) (𝓞 E)`. -/
def IsUnramifiedOutside (K E : Type*) [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] (T_K : Finset (FinitePlace K)) : Prop :=
  ∀ 𝔓 : IsDedekindDomain.HeightOneSpectrum (𝓞 E),
    𝔓.asIdeal ∣ differentIdeal (𝓞 K) (𝓞 E) →
    restrictFinitePlace K (FinitePlace.equivHeightOneSpectrum.symm 𝔓) ∈ T_K

lemma isUnramifiedOutside_self (K : Type*) [Field K] [NumberField K]
    (T_K : Finset (FinitePlace K)) :
    IsUnramifiedOutside K K T_K := by
  intro 𝔓 hdvd
  exfalso
  have hadj1 : Algebra.adjoin K ({algebraMap (𝓞 K) K (1 : 𝓞 K)} : Set K) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x = algebraMap K K x := rfl
    rw [hx]
    exact Subalgebra.algebraMap_mem _ x
  let P1 : (𝓞 K)[X] := X - 1
  have h1_mem :=
    aeval_derivative_mem_differentIdeal_of_monic_root K K (1 : 𝓞 K) hadj1 P1
      (Polynomial.monic_X_sub_C 1) (by simp [P1])
  have hderiv1 : Polynomial.derivative P1 = 1 := by simp [P1]
  rw [hderiv1, map_one] at h1_mem
  have h1_in_𝔓 : (1 : 𝓞 K) ∈ 𝔓.asIdeal := (Ideal.dvd_iff_le.mp hdvd) h1_mem
  exact 𝔓.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1_in_𝔓)

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra in
/-- Tower composition of `IsUnramifiedOutside`: if `E₀ / K` is unramified outside `T_K` and no
prime `𝔓` of `𝓞 E₁` above `v ∉ T_K` divides `differentIdeal (𝓞 E₀) (𝓞 E₁)`, then `E₁ / K` is
unramified outside `T_K`. -/
lemma isUnramifiedOutside_step (K E₀ E₁ : Type*) [Field K] [NumberField K]
    [Field E₀] [NumberField E₀] [Field E₁] [NumberField E₁]
    [Algebra K E₀] [Algebra E₀ E₁] [Algebra K E₁] [IsScalarTower K E₀ E₁]
    {T_K : Finset (FinitePlace K)}
    (hbase : IsUnramifiedOutside K E₀ T_K)
    (hstep :
      ∀ 𝔓 : IsDedekindDomain.HeightOneSpectrum (𝓞 E₁),
        restrictFinitePlace K (FinitePlace.equivHeightOneSpectrum.symm 𝔓) ∉ T_K →
        ¬ (𝔓.asIdeal ∣ differentIdeal (𝓞 E₀) (𝓞 E₁))) :
    IsUnramifiedOutside K E₁ T_K := by
  have _ : IsScalarTower (𝓞 K) (𝓞 E₀) (𝓞 E₁) := by
    refine IsScalarTower.of_algebraMap_eq fun a => ?_
    apply IsFractionRing.injective (𝓞 E₁) E₁
    simp only [← NumberField.RingOfIntegers.coe_eq_algebraMap]
    exact IsScalarTower.algebraMap_apply K E₀ E₁ (a : K)
  intro 𝔓 hdvd
  by_contra hnot
  have htower :
      differentIdeal (𝓞 K) (𝓞 E₁) =
        differentIdeal (𝓞 E₀) (𝓞 E₁) *
          (differentIdeal (𝓞 K) (𝓞 E₀)).map (algebraMap (𝓞 E₀) (𝓞 E₁)) :=
    differentIdeal_eq_differentIdeal_mul_differentIdeal (𝓞 K) (𝓞 E₀) (𝓞 E₁)
  have hle :
      differentIdeal (𝓞 E₀) (𝓞 E₁) *
          (differentIdeal (𝓞 K) (𝓞 E₀)).map (algebraMap (𝓞 E₀) (𝓞 E₁)) ≤
        𝔓.asIdeal := by
    rw [← htower]
    exact Ideal.dvd_iff_le.mp hdvd
  rcases 𝔓.isPrime.mul_le.mp hle with hle_top | hle_bot
  · exact hstep 𝔓 hnot (Ideal.dvd_iff_le.mpr hle_top)
  · let 𝔭₀ : IsDedekindDomain.HeightOneSpectrum (𝓞 E₀) :=
      ⟨𝔓.asIdeal.under (𝓞 E₀),
        Ideal.comap_isPrime (algebraMap (𝓞 E₀) (𝓞 E₁)) 𝔓.asIdeal,
        Ideal.under_ne_bot (𝓞 E₀) 𝔓.ne_bot⟩
    have hdvd₀ : 𝔭₀.asIdeal ∣ differentIdeal (𝓞 K) (𝓞 E₀) :=
      Ideal.dvd_iff_le.mpr (Ideal.map_le_iff_le_comap.mp hle_bot)
    have hmem₀ := hbase 𝔭₀ hdvd₀
    let w₁ : FinitePlace E₁ := FinitePlace.equivHeightOneSpectrum.symm 𝔓
    have hw₀_eq : restrictFinitePlace E₀ w₁ = FinitePlace.equivHeightOneSpectrum.symm 𝔭₀ := by
      dsimp only [w₁, restrictFinitePlace, 𝔭₀]
      congr 1
      ext1
      have h := FinitePlace.equivHeightOneSpectrum.apply_symm_apply 𝔓
      exact congrArg (fun q : IsDedekindDomain.HeightOneSpectrum (𝓞 E₁) =>
        q.asIdeal.under (𝓞 E₀)) h
    rw [← hw₀_eq, restrictFinitePlace_tower K E₀ E₁ w₁] at hmem₀
    exact hnot hmem₀

lemma algebra_adjoin_simple_scale_eq_top {E₀ E₁ : Type*} [Field E₀] [Field E₁]
    [Algebra E₀ E₁] [FiniteDimensional E₀ E₁]
    {α : E₁} (hadj : IntermediateField.adjoin E₀ ({α} : Set E₁) = ⊤)
    {c : E₀} (hc : c ≠ 0) :
    Algebra.adjoin E₀ ({algebraMap E₀ E₁ c * α} : Set E₁) = ⊤ := by
  have hadj_alg : Algebra.adjoin E₀ ({α} : Set E₁) = ⊤ := by
    have halg : IsAlgebraic E₀ α := Algebra.IsAlgebraic.isAlgebraic α
    have hsub := IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic halg
    rw [← hsub, hadj]
    rfl
  let S_adj : Subalgebra E₀ E₁ := Algebra.adjoin E₀ ({algebraMap E₀ E₁ c * α} : Set E₁)
  rw [eq_top_iff, ← hadj_alg, Algebra.adjoin_le_iff]
  intro x hx
  change x ∈ S_adj
  rw [Set.mem_singleton_iff.mp hx]
  have hmem_cα : algebraMap E₀ E₁ c * α ∈ S_adj :=
    Algebra.subset_adjoin (Set.mem_singleton _)
  have hα_eq : α = algebraMap E₀ E₁ c⁻¹ * (algebraMap E₀ E₁ c * α) := by
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
  rw [hα_eq]
  exact Subalgebra.mul_mem S_adj (Subalgebra.algebraMap_mem S_adj c⁻¹) hmem_cα

lemma exists_ringOfIntegers_denom_clear {L : Type*} [Field L] [NumberField L]
    (w : FinitePlace L) {x : L} (hx : w x ≤ 1) :
    ∃ (a s : 𝓞 L),
      s ∉ w.maximalIdeal.asIdeal ∧
      w ((s : 𝓞 L) : L) = 1 ∧
      ((s : 𝓞 L) : L) * x = ((a : 𝓞 L) : L) := by
  have hval : w.maximalIdeal.valuation L x ≤ 1 :=
    (heightOne_valuation_le_one_iff_finitePlace_le_one w x).mpr hx
  obtain ⟨a, d, hd_eq⟩ := w.maximalIdeal.exists_primeCompl_mul_eq_of_integer x hval
  have hs_not : d.1 ∉ w.maximalIdeal.asIdeal := d.2
  have hs_v1 : w ((d.1 : 𝓞 L) : L) = 1 := by
    rw [← FinitePlace.norm_embedding_eq, NumberField.RingOfIntegers.coe_eq_algebraMap]
    exact (FinitePlace.norm_eq_one_iff_notMem L w.maximalIdeal d.1).mpr hs_not
  refine ⟨a, d.1, hs_not, hs_v1, ?_⟩
  rw [mul_comm]
  simpa [NumberField.RingOfIntegers.coe_eq_algebraMap] using hd_eq

private lemma coe_aeval_ringOfIntegers_eq_eval₂
    {E₀ E₁ : Type*} [Field E₀] [NumberField E₀] [Field E₁] [NumberField E₁] [Algebra E₀ E₁]
    (τ : 𝓞 E₁) (P : (𝓞 E₀)[X]) :
    algebraMap (𝓞 E₁) E₁ (Polynomial.aeval τ P) =
      Polynomial.eval₂ ((algebraMap E₀ E₁).comp (algebraMap (𝓞 E₀) E₀))
        ((τ : 𝓞 E₁) : E₁) P := by
  rw [Polynomial.aeval_def, Polynomial.hom_eval₂, ← NumberField.RingOfIntegers.coe_eq_algebraMap]
  congr 1

/-- **Stepwise Unramifiedness 1 (Separable Polynomial Root Adjunction)**:
In a tower `K ⊆ E₀ ⊆ E₁ ⊆ G` where `f : K[X]` (`1 ≤ f.natDegree`, `f.Separable`) splits over `G`
and `E₁ = E₀(α)` for a root `α : E₁` of `f.map (algebraMap K E₁)`, no height-one prime `𝔓` of
`𝓞 E₁` above `v ∉ curveBadPlaces f b` (`b ≠ 0`) divides `differentIdeal (𝓞 E₀) (𝓞 E₁)`. -/
lemma not_prime_dvd_differentIdeal_of_separable_root_step
    {K E₀ E₁ G : Type*} [Field K] [NumberField K]
    [Field E₀] [NumberField E₀] [Field E₁] [NumberField E₁] [Field G] [NumberField G]
    [Algebra K E₀] [Algebra E₀ E₁] [Algebra E₁ G] [Algebra K E₁] [Algebra K G] [Algebra E₀ G]
    [IsScalarTower K E₀ E₁] [IsScalarTower K E₁ G] [IsScalarTower E₀ E₁ G]
    {f : K[X]} (hsep : f.Separable) (hr1 : 1 ≤ f.natDegree)
    {b : K} (hb : b ≠ 0) (hsp : (f.map (algebraMap K G)).Splits)
    {α : E₁} (hα : Polynomial.eval α (f.map (algebraMap K E₁)) = 0)
    (hadj : IntermediateField.adjoin E₀ ({α} : Set E₁) = ⊤)
    (𝔓 : IsDedekindDomain.HeightOneSpectrum (𝓞 E₁))
    (hv : restrictFinitePlace K (FinitePlace.equivHeightOneSpectrum.symm 𝔓) ∉ curveBadPlaces f b) :
    ¬ (𝔓.asIdeal ∣ differentIdeal (𝓞 E₀) (𝓞 E₁)) := by
  intro hdvd
  let w₁ : FinitePlace E₁ := FinitePlace.equivHeightOneSpectrum.symm 𝔓
  have hw₁_max : w₁.maximalIdeal = 𝔓 := FinitePlace.equivHeightOneSpectrum.apply_symm_apply 𝔓
  let v : FinitePlace K := restrictFinitePlace K w₁
  have hv_good : v ∉ curveBadPlaces f b := hv
  let r : ℕ := f.natDegree
  have hf_ne : f ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hr1; omega
  have ha₀_ne : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf_ne
  have hdiscr_ne : f.discr ≠ 0 := by
    have hpr := leadingCoeff_pow_mul_prod_root_diffs_eq_discr hsep hr1 hsp
    intro hd0; rw [hd0, map_zero, mul_zero] at hpr
    rcases mul_eq_zero.mp hpr with hp | hp2
    · exact pow_ne_zero _ ((map_ne_zero (algebraMap K G)).mpr ha₀_ne) hp
    · rw [Finset.prod_eq_zero_iff] at hp2
      rcases hp2 with ⟨γ1, _, hp3⟩
      rw [Finset.prod_eq_zero_iff] at hp3
      rcases hp3 with ⟨γ2, hγ2, h0⟩
      exact (Finset.ne_of_mem_erase hγ2) (sub_eq_zero.mp h0).symm
  obtain ⟨hcoeff_v, ha₀_v, _, _⟩ := notMem_curveBadPlaces hf_ne hb hdiscr_ne hv_good
  -- Clear `v`-denominators of `f.coeff j` (`0 ≤ j ≤ r`) simultaneously in `𝓞 K`
  have hclear_all :
      ∃ (s : 𝓞 K) (A : ℕ → 𝓞 K),
        s ∉ v.maximalIdeal.asIdeal ∧
        v ((s : 𝓞 K) : K) = 1 ∧
        ∀ j ≤ r, ((s : 𝓞 K) : K) * f.coeff j = ((A j : 𝓞 K) : K) := by
    have hpt : ∀ j : ℕ, ∃ a d : 𝓞 K,
        d ∉ v.maximalIdeal.asIdeal ∧ v ((d : 𝓞 K) : K) = 1 ∧
          ((d : 𝓞 K) : K) * f.coeff j = ((a : 𝓞 K) : K) :=
      fun j => exists_ringOfIntegers_denom_clear v (hcoeff_v j)
    choose a_fn d_fn hd_not hd_v1 hd_eq using hpt
    let s : 𝓞 K := ∏ i ∈ Finset.range (r + 1), d_fn i
    have hs_v1 : v ((s : 𝓞 K) : K) = 1 := by
      dsimp only [s]
      push_cast
      rw [map_prod]
      rw [Finset.prod_congr rfl fun i _ => hd_v1 i, Finset.prod_const_one]
    have hs_not : s ∉ v.maximalIdeal.asIdeal := by
      rw [← FinitePlace.norm_eq_one_iff_notMem K v.maximalIdeal s,
        FinitePlace.norm_embedding_eq, ← NumberField.RingOfIntegers.coe_eq_algebraMap]
      exact hs_v1
    let A : ℕ → 𝓞 K := fun j => a_fn j * ∏ i ∈ (Finset.range (r + 1)).erase j, d_fn i
    refine ⟨s, A, hs_not, hs_v1, fun j hj => ?_⟩
    have hj_mem : j ∈ Finset.range (r + 1) := Finset.mem_range.mpr (by omega)
    have hs_split : s = d_fn j * ∏ i ∈ (Finset.range (r + 1)).erase j, d_fn i :=
      (Finset.mul_prod_erase (Finset.range (r + 1)) d_fn hj_mem).symm
    dsimp only [A]
    rw [hs_split]
    push_cast
    calc
      (((d_fn j : 𝓞 K) : K) * ∏ x ∈ (Finset.range (r + 1)).erase j, ((d_fn x : 𝓞 K) : K)) *
          f.coeff j
        = (((d_fn j : 𝓞 K) : K) * f.coeff j) *
            ∏ x ∈ (Finset.range (r + 1)).erase j, ((d_fn x : 𝓞 K) : K) := by ring
      _ = ((a_fn j : 𝓞 K) : K) *
            ∏ x ∈ (Finset.range (r + 1)).erase j, ((d_fn x : 𝓞 K) : K) := by rw [hd_eq j]
  obtain ⟨s, A, _, hs_v1, hA_eq⟩ := hclear_all
  let Ar : 𝓞 K := A r
  have hAr_coe : ((Ar : 𝓞 K) : K) = ((s : 𝓞 K) : K) * f.leadingCoeff := (hA_eq r le_rfl).symm
  have hAr_v1 : v ((Ar : 𝓞 K) : K) = 1 := by
    rw [hAr_coe, map_mul, hs_v1, ha₀_v, mul_one]
  have hAr_ne_K : ((Ar : 𝓞 K) : K) ≠ 0 := by
    intro h0; rw [h0, map_zero] at hAr_v1; norm_num at hAr_v1
  -- Monic polynomial `P_Z ∈ (𝓞 E₀)[X]` vanishing at `t := algebraMap K E₁ Ar * α`
  let ι₀ : 𝓞 K →+* 𝓞 E₀ := algebraMap (𝓞 K) (𝓞 E₀)
  let P_Z : (𝓞 E₀)[X] :=
    X ^ r + ∑ j ∈ Finset.range r,
      Polynomial.C (ι₀ (A j * Ar ^ (r - 1 - j))) * X ^ j
  have hPZ_monic : P_Z.Monic := by
    refine Polynomial.monic_X_pow_add ?_
    rw [Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj_ne : j ≠ m := by have := Finset.mem_range.mp hj; omega
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      ite_eq_right_iff.mpr fun h => False.elim (hj_ne h.symm), mul_zero]
  let t : E₁ := algebraMap K E₁ ((Ar : 𝓞 K) : K) * α
  have hι₀_coe : ∀ c : 𝓞 K, ((ι₀ c : 𝓞 E₀) : E₀) = algebraMap K E₀ ((c : 𝓞 K) : K) :=
    fun _ => rfl
  have ht_eval_E₁ :
      t ^ r + ∑ j ∈ Finset.range r,
          algebraMap E₀ E₁ (((ι₀ (A j * Ar ^ (r - 1 - j)) : 𝓞 E₀) : E₀)) * t ^ j = 0 := by
    have hev : (∑ j ∈ Finset.range (r + 1), algebraMap K E₁ (f.coeff j) * α ^ j) = 0 := by
      have h1 := Polynomial.eval_eq_sum_range (p := f.map (algebraMap K E₁)) α
      rw [f.natDegree_map_eq_of_injective (algebraMap K E₁).injective] at h1
      rw [← hα, h1]
      exact Finset.sum_congr rfl fun j _ => by rw [Polynomial.coeff_map]
    rw [Finset.sum_range_succ] at hev
    have hmul_ev :=
      congrArg (fun u : E₁ =>
        algebraMap K E₁ (((s : 𝓞 K) : K) * ((Ar : 𝓞 K) : K) ^ (r - 1)) * u) hev
    simp only [mul_zero] at hmul_ev
    rw [← hmul_ev, mul_add, Finset.mul_sum]
    have hlead_term :
        algebraMap K E₁ (((s : 𝓞 K) : K) * ((Ar : 𝓞 K) : K) ^ (r - 1)) *
            (algebraMap K E₁ (f.coeff r) * α ^ r) = t ^ r := by
      dsimp only [t]
      have hcr : f.coeff r = f.leadingCoeff := rfl
      rw [hcr, mul_pow, ← mul_assoc, ← map_mul,
        show (((s : 𝓞 K) : K) * ((Ar : 𝓞 K) : K) ^ (r - 1)) * f.leadingCoeff =
          (((s : 𝓞 K) : K) * f.leadingCoeff) * ((Ar : 𝓞 K) : K) ^ (r - 1) by ring,
        ← hAr_coe, ← pow_succ', Nat.sub_add_cancel hr1, map_pow]
    rw [add_comm, hlead_term]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_le : j ≤ r - 1 := by have := Finset.mem_range.mp hj; omega
    rw [hι₀_coe, ← IsScalarTower.algebraMap_apply K E₀ E₁]
    dsimp only [t]
    rw [mul_pow, ← mul_assoc, ← mul_assoc, ← map_pow, ← map_mul, ← map_mul]
    congr 2
    push_cast
    calc
      ((A j : 𝓞 K) : K) * ((Ar : 𝓞 K) : K) ^ (r - 1 - j) * ((Ar : 𝓞 K) : K) ^ j
        = (((s : 𝓞 K) : K) * f.coeff j) *
            (((Ar : 𝓞 K) : K) ^ (r - 1 - j) * ((Ar : 𝓞 K) : K) ^ j) := by
          rw [hA_eq j (by omega)]; ring
      _ = (((s : 𝓞 K) : K) * ((Ar : 𝓞 K) : K) ^ (r - 1)) * f.coeff j := by
          rw [← pow_add, Nat.sub_add_cancel hj_le]; ring
  have ht_int_E₀ : IsIntegral (𝓞 E₀) t := by
    refine ⟨P_Z, hPZ_monic, ?_⟩
    dsimp only [P_Z]
    have hcomp : algebraMap (𝓞 E₀) E₁ = (algebraMap E₀ E₁).comp (algebraMap (𝓞 E₀) E₀) := rfl
    simpa [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C, hcomp,
      NumberField.RingOfIntegers.coe_eq_algebraMap] using ht_eval_E₁
  have ht_int_Z : IsIntegral ℤ t := isIntegral_trans _ ht_int_E₀
  let τ : 𝓞 E₁ := ⟨t, ht_int_Z⟩
  have hτ_eval : Polynomial.aeval τ P_Z = 0 := by
    have hτ_coe : ((τ : 𝓞 E₁) : E₁) = t := rfl
    apply IsFractionRing.injective (𝓞 E₁) E₁
    rw [map_zero, coe_aeval_ringOfIntegers_eq_eval₂, hτ_coe]
    dsimp only [P_Z]
    simpa [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      NumberField.RingOfIntegers.coe_eq_algebraMap] using ht_eval_E₁
  have hadj_τ : Algebra.adjoin E₀ ({algebraMap (𝓞 E₁) E₁ τ} : Set E₁) = ⊤ := by
    have ht_eq : algebraMap (𝓞 E₁) E₁ τ =
        algebraMap E₀ E₁ (algebraMap K E₀ ((Ar : 𝓞 K) : K)) * α := by
      change t = _
      dsimp only [t]
      rw [IsScalarTower.algebraMap_apply K E₀ E₁]
    rw [ht_eq]
    exact algebra_adjoin_simple_scale_eq_top hadj ((_root_.map_ne_zero (algebraMap K E₀)).mpr hAr_ne_K)
  have hderiv_mem :=
    aeval_derivative_mem_differentIdeal_of_monic_root E₀ E₁ τ hadj_τ P_Z hPZ_monic hτ_eval
  have hderiv_in_𝔓 : Polynomial.aeval τ (Polynomial.derivative P_Z) ∈ 𝔓.asIdeal :=
    (Ideal.dvd_iff_le.mp hdvd) hderiv_mem
  have hw₁_lt1 :
      w₁ (algebraMap (𝓞 E₁) E₁ (Polynomial.aeval τ (Polynomial.derivative P_Z))) < 1 := by
    by_contra hge1
    push Not at hge1
    have hle1 :
        w₁ (algebraMap (𝓞 E₁) E₁ (Polynomial.aeval τ (Polynomial.derivative P_Z))) ≤ 1 := by
      rw [← FinitePlace.norm_embedding_eq, hw₁_max]
      exact FinitePlace.norm_le_one E₁ 𝔓 _
    have heq1 := le_antisymm hle1 hge1
    rw [← FinitePlace.norm_embedding_eq, hw₁_max,
      FinitePlace.norm_eq_one_iff_notMem E₁ 𝔓] at heq1
    exact heq1 hderiv_in_𝔓
  -- Lift `w₁` to `𝔔 : FinitePlace G` and evaluate `P_Z'` in `G` as a `𝔔`-adic unit!
  obtain ⟨𝔔, h𝔔_w₁⟩ := exists_lift_finitePlace G w₁
  have h𝔔_v : restrictFinitePlace K 𝔔 ∉ curveBadPlaces f b := by
    rw [← restrictFinitePlace_tower K E₁ G 𝔔, h𝔔_w₁]
    exact hv_good
  obtain ⟨_, hroots_diff⟩ :=
    splitting_roots_integral_and_unit_diffs_outside_curveBadPlaces hsep hr1 hb hsp 𝔔 h𝔔_v
  let ψ : E₁ →+* G := algebraMap E₁ G
  let χ : K →+* G := algebraMap K G
  have hχ_eq : χ = ψ.comp (algebraMap K E₁) :=
    RingHom.ext fun z => IsScalarTower.algebraMap_apply K E₁ G z
  have _ : IsScalarTower K E₀ G := IsScalarTower.of_algebraMap_eq fun z => by
    rw [IsScalarTower.algebraMap_apply K E₁ G, IsScalarTower.algebraMap_apply K E₀ E₁,
      ← IsScalarTower.algebraMap_apply E₀ E₁ G]
  let P_G : G[X] := P_Z.map ((algebraMap E₀ G).comp (algebraMap (𝓞 E₀) E₀))
  have hPG_eq :
      P_G =
        X ^ r + ∑ j ∈ Finset.range r,
          Polynomial.C (χ (((A j : 𝓞 K) : K) * ((Ar : 𝓞 K) : K) ^ (r - 1 - j))) * X ^ j := by
    dsimp only [P_G, P_Z]
    simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 2
    change algebraMap E₀ G (((ι₀ (A j * Ar ^ (r - 1 - j)) : 𝓞 E₀) : E₀)) = _
    rw [hι₀_coe, ← IsScalarTower.algebraMap_apply K E₀ G]
    change χ (((A j * Ar ^ (r - 1 - j) : 𝓞 K) : K)) = _
    push_cast
    rfl
  -- Relate `P_G.comp (C (χ Ar) * X)` to `C (χ (s * Ar^(r-1))) * f.map χ`
  let R := (f.map χ).roots.toFinset
  have hnodup : (f.map χ).roots.Nodup := Polynomial.nodup_roots hsep.map
  have hlead_G : (f.map χ).leadingCoeff = χ f.leadingCoeff :=
    Polynomial.leadingCoeff_map_of_injective χ.injective f
  have hAr_pow_r :
      ((Ar : 𝓞 K) : K) ^ r = ((Ar : 𝓞 K) : K) * ((Ar : 𝓞 K) : K) ^ (r - 1) := by
    have hr1' : 1 ≤ r := hr1
    rw [← mul_comm (((Ar : 𝓞 K) : K) ^ (r - 1)), ← pow_succ, Nat.sub_add_cancel hr1']
  have hPG_prod :
      P_G = ∏ β ∈ R, (X - Polynomial.C (χ ((Ar : 𝓞 K) : K) * β)) := by
    have hscale :
        P_G.comp (Polynomial.C (χ ((Ar : 𝓞 K) : K)) * X) =
          Polynomial.C (χ (((s : 𝓞 K) : K) * ((Ar : 𝓞 K) : K) ^ (r - 1))) * (f.map χ) := by
      rw [hPG_eq, Polynomial.add_comp, Polynomial.pow_comp, Polynomial.X_comp,
        Polynomial.sum_comp]
      have hf_sum :
          f.map χ = ∑ j ∈ Finset.range (r + 1), Polynomial.C (χ (f.coeff j)) * X ^ j := by
        ext k
        simp only [Polynomial.coeff_map, Polynomial.finsetSum_coeff,
          Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq, Finset.mem_range]
        split_ifs with hk
        · rfl
        · push Not at hk
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
      rw [hf_sum, Finset.sum_range_succ, mul_add, add_comm (Polynomial.C _ * _)]
      congr 1
      · rw [mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul]
        congr 2
        have hcr : f.coeff r = f.leadingCoeff := rfl
        rw [hcr, ← map_pow, ← map_mul]
        congr 1
        calc
          ((Ar : 𝓞 K) : K) ^ r
            = ((Ar : 𝓞 K) : K) * ((Ar : 𝓞 K) : K) ^ (r - 1) := hAr_pow_r
          _ = (((s : 𝓞 K) : K) * f.leadingCoeff) * ((Ar : 𝓞 K) : K) ^ (r - 1) := by
              rw [hAr_coe]
          _ = (((s : 𝓞 K) : K) * ((Ar : 𝓞 K) : K) ^ (r - 1)) * f.leadingCoeff := by ring
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj_le : j ≤ r - 1 := by have := Finset.mem_range.mp hj; omega
        have hK_eq :
            (((A j : 𝓞 K) : K) * ((Ar : 𝓞 K) : K) ^ (r - 1 - j)) * ((Ar : 𝓞 K) : K) ^ j =
              (((s : 𝓞 K) : K) * ((Ar : 𝓞 K) : K) ^ (r - 1)) * f.coeff j := by
          calc
            (((A j : 𝓞 K) : K) * ((Ar : 𝓞 K) : K) ^ (r - 1 - j)) * ((Ar : 𝓞 K) : K) ^ j
              = (((s : 𝓞 K) : K) * f.coeff j) *
                  (((Ar : 𝓞 K) : K) ^ (r - 1 - j) * ((Ar : 𝓞 K) : K) ^ j) := by
                rw [hA_eq j (by omega)]; ring
            _ = (((s : 𝓞 K) : K) * ((Ar : 𝓞 K) : K) ^ (r - 1)) * f.coeff j := by
                rw [← pow_add, Nat.sub_add_cancel hj_le]; ring
        have hG_eq := congrArg (fun u : K => Polynomial.C (χ u) * (X : G[X]) ^ j) hK_eq
        simpa [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
          mul_pow, map_mul, map_pow, Polynomial.C_mul, Polynomial.C_pow, mul_assoc] using hG_eq
    have hf_prod :
        f.map χ = Polynomial.C (χ f.leadingCoeff) * ∏ β ∈ R, (X - Polynomial.C β) := by
      have h1 := hsp.eq_prod_roots
      rw [hlead_G] at h1
      conv_lhs => rw [h1]
      congr 1
      exact multiset_map_prod_eq_finset_prod hnodup (fun a : G => X - Polynomial.C a)
    have hR_card : R.card = r := by
      dsimp only [R]
      rw [Multiset.toFinset_card_of_nodup hnodup, ← hsp.natDegree_eq_card_roots,
        f.natDegree_map_eq_of_injective χ.injective]
    have rhs_prod :
        (∏ β ∈ R, (X - Polynomial.C (χ ((Ar : 𝓞 K) : K) * β))).comp
            (Polynomial.C (χ ((Ar : 𝓞 K) : K)) * X) =
          Polynomial.C (χ (((s : 𝓞 K) : K) * ((Ar : 𝓞 K) : K) ^ (r - 1))) * (f.map χ) := by
      rw [Polynomial.prod_comp]
      have hterm :
          ∀ β ∈ R,
            (X - Polynomial.C (χ ((Ar : 𝓞 K) : K) * β)).comp
                (Polynomial.C (χ ((Ar : 𝓞 K) : K)) * X) =
              Polynomial.C (χ ((Ar : 𝓞 K) : K)) * (X - Polynomial.C β) := by
        intro β _
        rw [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, Polynomial.C_mul,
          mul_sub]
      rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const,
        hR_card, ← Polynomial.C_pow, hf_prod, ← mul_assoc, ← Polynomial.C_mul]
      congr 2
      rw [← map_pow, ← map_mul]
      congr 1
      calc
        ((Ar : 𝓞 K) : K) ^ r
          = ((Ar : 𝓞 K) : K) * ((Ar : 𝓞 K) : K) ^ (r - 1) := hAr_pow_r
        _ = (((s : 𝓞 K) : K) * ((Ar : 𝓞 K) : K) ^ (r - 1)) * f.leadingCoeff := by
            rw [hAr_coe]; ring
    have hcomp_eq :
        P_G.comp (Polynomial.C (χ ((Ar : 𝓞 K) : K)) * X) =
          (∏ β ∈ R, (X - Polynomial.C (χ ((Ar : 𝓞 K) : K) * β))).comp
            (Polynomial.C (χ ((Ar : 𝓞 K) : K)) * X) :=
      hscale.trans rhs_prod.symm
    have hAr_G_ne : χ ((Ar : 𝓞 K) : K) ≠ 0 := (map_ne_zero χ).mpr hAr_ne_K
    have hinv_comp :=
      congrArg (fun Q : G[X] => Q.comp (Polynomial.C (χ ((Ar : 𝓞 K) : K))⁻¹ * X)) hcomp_eq
    have hid_comp :
        (Polynomial.C (χ ((Ar : 𝓞 K) : K)) * X).comp
            (Polynomial.C (χ ((Ar : 𝓞 K) : K))⁻¹ * X) = X := by
      rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp, ← mul_assoc,
        ← Polynomial.C_mul, mul_inv_cancel₀ hAr_G_ne, Polynomial.C_1, one_mul]
    simpa [Polynomial.comp_assoc, hid_comp] using hinv_comp
  -- Evaluate `P_G.derivative` at `ψ t = χ Ar * ψ α`
  have hα_in_R : ψ α ∈ R := by
    dsimp only [R]
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.map_ne_zero hf_ne),
      Polynomial.IsRoot.def, hχ_eq, ← Polynomial.map_map, Polynomial.eval_map,
      Polynomial.eval₂_hom, hα, map_zero]
  have hPG_deriv_eval :
      P_G.derivative.eval (ψ t) =
        ∏ β ∈ R.erase (ψ α), (χ ((Ar : 𝓞 K) : K) * (ψ α - β)) := by
    have hsplit_α :
        P_G =
          (X - Polynomial.C (χ ((Ar : 𝓞 K) : K) * ψ α)) *
            ∏ β ∈ R.erase (ψ α), (X - Polynomial.C (χ ((Ar : 𝓞 K) : K) * β)) := by
      rw [hPG_prod, ← Finset.mul_prod_erase R _ hα_in_R]
    have hψt_eq : ψ t = χ ((Ar : 𝓞 K) : K) * ψ α := by
      dsimp only [t]
      rw [map_mul, ← IsScalarTower.algebraMap_apply K E₁ G]
    rw [hsplit_α, Polynomial.derivative_mul, Polynomial.derivative_sub,
      Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, one_mul,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, hψt_eq, sub_self, zero_mul, add_zero,
      Polynomial.eval_prod]
    refine Finset.prod_congr rfl fun β _ => ?_
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, ← mul_sub]
  have hmap_deriv :
      ψ (algebraMap (𝓞 E₁) E₁ (Polynomial.aeval τ (Polynomial.derivative P_Z))) =
        P_G.derivative.eval (ψ t) := by
    rw [coe_aeval_ringOfIntegers_eq_eval₂, Polynomial.hom_eval₂]
    have h2 : ψ.comp ((algebraMap E₀ E₁).comp (algebraMap (𝓞 E₀) E₀)) =
        (algebraMap E₀ G).comp (algebraMap (𝓞 E₀) E₀) := by
      ext x
      simp only [RingHom.coe_comp, Function.comp_apply]
      exact (IsScalarTower.algebraMap_apply E₀ E₁ G _).symm
    rw [h2]
    dsimp only [P_G, τ]
    rw [Polynomial.derivative_map, Polynomial.eval_map]
    rfl
  have h𝔔_Ar : 𝔔 (χ ((Ar : 𝓞 K) : K)) = 1 := by
    rw [finitePlace_algebraMap_eq_one_iff]
    have hv_eq : restrictFinitePlace K 𝔔 = v := by
      rw [← restrictFinitePlace_tower K E₁ G 𝔔, h𝔔_w₁]
    rw [hv_eq]
    exact hAr_v1
  have h𝔔_deriv_eq1 :
      𝔔 (ψ (algebraMap (𝓞 E₁) E₁ (Polynomial.aeval τ (Polynomial.derivative P_Z)))) = 1 := by
    rw [hmap_deriv, hPG_deriv_eval, map_prod]
    have hterm1 :
        ∀ β ∈ R.erase (ψ α), 𝔔 (χ ((Ar : 𝓞 K) : K) * (ψ α - β)) = 1 := by
      intro β hβ
      rw [map_mul, h𝔔_Ar, one_mul]
      exact hroots_diff (ψ α) hα_in_R β (Finset.mem_of_mem_erase hβ)
        (Finset.ne_of_mem_erase hβ).symm
    rw [Finset.prod_congr rfl hterm1, Finset.prod_const_one]
  rw [finitePlace_algebraMap_eq_one_iff, h𝔔_w₁] at h𝔔_deriv_eq1
  linarith [hw₁_lt1, h𝔔_deriv_eq1]

/-- **Stepwise Unramifiedness 2 (Cyclotomic Root Adjunction)**:
If `E₁ = E₀(ζ)` with `ζ ^ m = 1` (`1 ≤ m`), then no height-one prime `𝔓` of `𝓞 E₁` whose
restriction `v` to `K` satisfies `v (m : K) = 1` divides `differentIdeal (𝓞 E₀) (𝓞 E₁)`. -/
lemma not_prime_dvd_differentIdeal_of_cyclotomic_step
    {K E₀ E₁ : Type*} [Field K] [NumberField K]
    [Field E₀] [NumberField E₀] [Field E₁] [NumberField E₁]
    [Algebra K E₀] [Algebra E₀ E₁] [Algebra K E₁] [IsScalarTower K E₀ E₁]
    {m : ℕ} (hm1 : 1 ≤ m) {ζ : E₁} (hζ : ζ ^ m = 1)
    (hadj : IntermediateField.adjoin E₀ ({ζ} : Set E₁) = ⊤)
    (𝔓 : IsDedekindDomain.HeightOneSpectrum (𝓞 E₁))
    (hvm : (restrictFinitePlace K (FinitePlace.equivHeightOneSpectrum.symm 𝔓)) (m : K) = 1) :
    ¬ (𝔓.asIdeal ∣ differentIdeal (𝓞 E₀) (𝓞 E₁)) := by
  intro hdvd
  let w₁ : FinitePlace E₁ := FinitePlace.equivHeightOneSpectrum.symm 𝔓
  have hw₁_max : w₁.maximalIdeal = 𝔓 := FinitePlace.equivHeightOneSpectrum.apply_symm_apply 𝔓
  have hζ_int : IsIntegral ℤ ζ :=
    ⟨X ^ m - 1, Polynomial.monic_X_pow_sub_C 1 (by omega), by simp [hζ]⟩
  let τ : 𝓞 E₁ := ⟨ζ, hζ_int⟩
  have hadj_τ : Algebra.adjoin E₀ ({algebraMap (𝓞 E₁) E₁ τ} : Set E₁) = ⊤ := by
    have h1 := algebra_adjoin_simple_scale_eq_top hadj (c := (1 : E₀)) one_ne_zero
    rw [map_one, one_mul] at h1
    exact h1
  let P_Z : (𝓞 E₀)[X] := X ^ m - 1
  have hPZ_monic : P_Z.Monic := Polynomial.monic_X_pow_sub_C 1 (by omega)
  have hτ_eval : Polynomial.aeval τ P_Z = 0 := by
    have hτ_coe : ((τ : 𝓞 E₁) : E₁) = ζ := rfl
    apply IsFractionRing.injective (𝓞 E₁) E₁
    rw [map_zero, coe_aeval_ringOfIntegers_eq_eval₂, hτ_coe]
    dsimp only [P_Z]
    simpa [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_one, sub_eq_zero] using hζ
  have hderiv_mem :=
    aeval_derivative_mem_differentIdeal_of_monic_root E₀ E₁ τ hadj_τ P_Z hPZ_monic hτ_eval
  have hderiv_in_𝔓 : Polynomial.aeval τ (Polynomial.derivative P_Z) ∈ 𝔓.asIdeal :=
    (Ideal.dvd_iff_le.mp hdvd) hderiv_mem
  have hval_deriv :
      algebraMap (𝓞 E₁) E₁ (Polynomial.aeval τ (Polynomial.derivative P_Z)) =
        (m : E₁) * ζ ^ (m - 1) := by
    dsimp only [P_Z]
    rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_one,
      sub_zero]
    simp only [map_mul, map_natCast, map_pow, Polynomial.aeval_X]
    rfl
  have hw₁_m : w₁ (m : E₁) = 1 := by
    have hmap : (m : E₁) = algebraMap K E₁ (m : K) := by simp
    rw [hmap, finitePlace_algebraMap_eq_one_iff]
    exact hvm
  have hw₁_ζ : w₁ ζ = 1 := by
    have h1 : (w₁ ζ) ^ m = 1 := by rw [← map_pow, hζ, map_one]
    have hnn : 0 ≤ w₁ ζ := apply_nonneg w₁ ζ
    rcases lt_trichotomy (w₁ ζ) 1 with hlt | heq | hgt
    · have hp : (w₁ ζ) ^ m < 1 := pow_lt_one₀ hnn hlt (by omega)
      linarith
    · exact heq
    · have hp : 1 < (w₁ ζ) ^ m := one_lt_pow₀ hgt (by omega)
      linarith
  have hw₁_deriv_eq1 :
      w₁ (algebraMap (𝓞 E₁) E₁ (Polynomial.aeval τ (Polynomial.derivative P_Z))) = 1 := by
    rw [hval_deriv, map_mul, hw₁_m, one_mul, map_pow, hw₁_ζ, one_pow]
  rw [← FinitePlace.norm_embedding_eq, hw₁_max,
    FinitePlace.norm_eq_one_iff_notMem E₁ 𝔓] at hw₁_deriv_eq1
  exact hw₁_deriv_eq1 hderiv_in_𝔓

/-- **Stepwise Unramifiedness 3 (Pointwise Kummer `m`-th Root Adjunction)**:
If `E₁ = E₀(ρ)` with `ρ ^ m = algebraMap E₀ E₁ γ` (`1 ≤ m`, `γ ≠ 0`), then no height-one prime `𝔓`
of `𝓞 E₁` whose restrictions `v` to `K` and `w₀` to `E₀` satisfy `v (m : K) = 1` and
`(m : ℤ) ∣ ordPlace w₀ γ` divides `differentIdeal (𝓞 E₀) (𝓞 E₁)`. -/
lemma not_prime_dvd_differentIdeal_of_kummer_step
    {K E₀ E₁ : Type*} [Field K] [NumberField K]
    [Field E₀] [NumberField E₀] [Field E₁] [NumberField E₁]
    [Algebra K E₀] [Algebra E₀ E₁] [Algebra K E₁] [IsScalarTower K E₀ E₁]
    {m : ℕ} (hm1 : 1 ≤ m) {γ : E₀} (hγ : γ ≠ 0)
    {ρ : E₁} (hρ : ρ ^ m = algebraMap E₀ E₁ γ)
    (hadj : IntermediateField.adjoin E₀ ({ρ} : Set E₁) = ⊤)
    (𝔓 : IsDedekindDomain.HeightOneSpectrum (𝓞 E₁))
    (hvm : (restrictFinitePlace K (FinitePlace.equivHeightOneSpectrum.symm 𝔓)) (m : K) = 1)
    (hdvd_ord :
      (m : ℤ) ∣ ordPlace (restrictFinitePlace E₀ (FinitePlace.equivHeightOneSpectrum.symm 𝔓)) γ) :
    ¬ (𝔓.asIdeal ∣ differentIdeal (𝓞 E₀) (𝓞 E₁)) := by
  intro hdvd
  let w₁ : FinitePlace E₁ := FinitePlace.equivHeightOneSpectrum.symm 𝔓
  have hw₁_max : w₁.maximalIdeal = 𝔓 := FinitePlace.equivHeightOneSpectrum.apply_symm_apply 𝔓
  let w₀ : FinitePlace E₀ := restrictFinitePlace E₀ w₁
  rcases hdvd_ord with ⟨k, hk_ord⟩
  obtain ⟨π, hπ_ne, hπ_ord⟩ := exists_place_uniformizer w₀
  let γ_w : E₀ := γ * (π ^ (-k)) ^ m
  have hγw_ne : γ_w ≠ 0 :=
    mul_ne_zero hγ (pow_ne_zero m (zpow_ne_zero (-k) hπ_ne))
  have hγw_v1 : w₀ γ_w = 1 := by
    have hgt : (1 : ℝ) < (Ideal.absNorm w₀.maximalIdeal.asIdeal : ℝ) := by
      exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm w₀.maximalIdeal
    have hpos : (0 : ℝ) < (Ideal.absNorm w₀.maximalIdeal.asIdeal : ℝ) := zero_lt_one.trans hgt
    dsimp only [γ_w]
    rw [map_mul, map_pow, map_zpow₀,
      finitePlace_eq_absNorm_zpow_neg_ordPlace w₀ hγ,
      finitePlace_eq_absNorm_zpow_neg_ordPlace w₀ hπ_ne,
      hπ_ord, ← zpow_mul, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ hpos.ne', hk_ord]
    have hexp0 : -((m : ℤ) * k) + (-1 * -k) * (m : ℤ) = 0 := by ring
    rw [hexp0, zpow_zero]
  obtain ⟨a, s, _, hs_v1, hs_eq⟩ := exists_ringOfIntegers_denom_clear w₀ hγw_v1.le
  have hs_ne : ((s : 𝓞 E₀) : E₀) ≠ 0 := by
    intro h0; rw [h0, map_zero] at hs_v1; norm_num at hs_v1
  have ha_v1 : w₀ ((a : 𝓞 E₀) : E₀) = 1 := by
    rw [← hs_eq, map_mul, hs_v1, hγw_v1, mul_one]
  let c : E₀ := ((s : 𝓞 E₀) : E₀) * π ^ (-k)
  have hc_ne : c ≠ 0 := mul_ne_zero hs_ne (zpow_ne_zero (-k) hπ_ne)
  let t : E₁ := algebraMap E₀ E₁ c * ρ
  have ht_pow :
      t ^ m = algebraMap E₀ E₁ (((s ^ (m - 1) * a : 𝓞 E₀) : E₀)) := by
    have hsm : ((s : 𝓞 E₀) : E₀) ^ m = ((s : 𝓞 E₀) : E₀) ^ (m - 1) * ((s : 𝓞 E₀) : E₀) := by
      rw [← pow_succ, Nat.sub_add_cancel hm1]
    dsimp only [t, c]
    rw [mul_pow, hρ, ← map_pow, ← map_mul]
    congr 1
    push_cast
    calc
      (((s : 𝓞 E₀) : E₀) * π ^ (-k)) ^ m * γ
        = ((s : 𝓞 E₀) : E₀) ^ m * γ_w := by dsimp only [γ_w]; ring
      _ = (((s : 𝓞 E₀) : E₀) ^ (m - 1) * ((s : 𝓞 E₀) : E₀)) * γ_w := by rw [hsm]
      _ = ((s : 𝓞 E₀) : E₀) ^ (m - 1) * (((s : 𝓞 E₀) : E₀) * γ_w) := by ring
      _ = ((s : 𝓞 E₀) : E₀) ^ (m - 1) * ((a : 𝓞 E₀) : E₀) := by rw [hs_eq]
  let P_Z : (𝓞 E₀)[X] := X ^ m - Polynomial.C (s ^ (m - 1) * a)
  have hPZ_monic : P_Z.Monic := Polynomial.monic_X_pow_sub_C _ (by omega)
  have ht_int_E₀ : IsIntegral (𝓞 E₀) t := by
    refine ⟨P_Z, hPZ_monic, ?_⟩
    dsimp only [P_Z]
    have hcomp : algebraMap (𝓞 E₀) E₁ = (algebraMap E₀ E₁).comp (algebraMap (𝓞 E₀) E₀) := rfl
    simpa [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_C, hcomp, NumberField.RingOfIntegers.coe_eq_algebraMap,
      sub_eq_zero] using ht_pow
  let τ : 𝓞 E₁ := ⟨t, isIntegral_trans _ ht_int_E₀⟩
  have hτ_eval : Polynomial.aeval τ P_Z = 0 := by
    have hτ_coe : ((τ : 𝓞 E₁) : E₁) = t := rfl
    apply IsFractionRing.injective (𝓞 E₁) E₁
    rw [map_zero, coe_aeval_ringOfIntegers_eq_eval₂, hτ_coe]
    dsimp only [P_Z]
    simpa [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_C, NumberField.RingOfIntegers.coe_eq_algebraMap, sub_eq_zero] using ht_pow
  have hadj_τ : Algebra.adjoin E₀ ({algebraMap (𝓞 E₁) E₁ τ} : Set E₁) = ⊤ :=
    algebra_adjoin_simple_scale_eq_top hadj hc_ne
  have hderiv_mem :=
    aeval_derivative_mem_differentIdeal_of_monic_root E₀ E₁ τ hadj_τ P_Z hPZ_monic hτ_eval
  have hderiv_in_𝔓 : Polynomial.aeval τ (Polynomial.derivative P_Z) ∈ 𝔓.asIdeal :=
    (Ideal.dvd_iff_le.mp hdvd) hderiv_mem
  have hval_deriv :
      algebraMap (𝓞 E₁) E₁ (Polynomial.aeval τ (Polynomial.derivative P_Z)) =
        (m : E₁) * t ^ (m - 1) := by
    dsimp only [P_Z]
    rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_C,
      sub_zero]
    simp only [map_mul, map_natCast, map_pow, Polynomial.aeval_X]
    rfl
  have hw₁_m : w₁ (m : E₁) = 1 := by
    have hmap : (m : E₁) = algebraMap K E₁ (m : K) := by simp
    rw [hmap, finitePlace_algebraMap_eq_one_iff]
    exact hvm
  have hw₁_tm : w₁ (t ^ m) = 1 := by
    rw [ht_pow, finitePlace_algebraMap_eq_one_iff]
    change w₀ (((s ^ (m - 1) * a : 𝓞 E₀) : E₀)) = 1
    push_cast
    rw [map_mul, map_pow, hs_v1, one_pow, one_mul, ha_v1]
  have hw₁_t : w₁ t = 1 := by
    rw [map_pow] at hw₁_tm
    have hnn : 0 ≤ w₁ t := apply_nonneg w₁ t
    rcases lt_trichotomy (w₁ t) 1 with hlt | heq | hgt
    · have hp : (w₁ t) ^ m < 1 := pow_lt_one₀ hnn hlt (by omega)
      linarith
    · exact heq
    · have hp : 1 < (w₁ t) ^ m := one_lt_pow₀ hgt (by omega)
      linarith
  have hw₁_deriv_eq1 :
      w₁ (algebraMap (𝓞 E₁) E₁ (Polynomial.aeval τ (Polynomial.derivative P_Z))) = 1 := by
    rw [hval_deriv, map_mul, hw₁_m, one_mul, map_pow, hw₁_t, one_pow]
  rw [← FinitePlace.norm_embedding_eq, hw₁_max,
    FinitePlace.norm_eq_one_iff_notMem E₁ 𝔓] at hw₁_deriv_eq1
  exact hw₁_deriv_eq1 hderiv_in_𝔓

/-- **Serre Discriminant Bound Packaging for `IsUnramifiedOutside`**:
If `M / K` is unramified outside `T_K : Finset (FinitePlace K)`, `[M : K] ≤ M_deg`, and
`[K : ℚ] ≤ d_max`, then
`|(NumberField.discr M : ℝ)| ≤ (M_deg ^ (M_deg * (M_deg * d_max) ^ 2) : ℝ) * |(NumberField.discr K : ℝ)| ^ M_deg * (∏ v ∈ T_K, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ (M_deg - 1)`. -/
theorem discr_le_of_isUnramifiedOutside
    (K M : Type*) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
    {T_K : Finset (FinitePlace K)} (hunram : IsUnramifiedOutside K M T_K)
    {M_deg d_max : ℕ} (hdeg_rel : Module.finrank K M ≤ M_deg)
    (hdeg_K : Module.finrank ℚ K ≤ d_max) :
    |(NumberField.discr M : ℝ)| ≤
      ((M_deg ^ (M_deg * (M_deg * d_max) ^ 2) : ℕ) : ℝ) *
        |(NumberField.discr K : ℝ)| ^ M_deg *
        (∏ v ∈ T_K, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ (M_deg - 1) := by
  have _ : IsScalarTower ℚ K M := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  let m : ℕ := Module.finrank K M
  have hm_pos : 1 ≤ m := Module.finrank_pos
  have hMdeg_pos : 1 ≤ M_deg := hm_pos.trans hdeg_rel
  let n_M : ℕ := Module.finrank ℚ M
  have hnM_le : n_M ≤ M_deg * d_max := by
    have hmul : n_M = Module.finrank ℚ K * m := (Module.finrank_mul_finrank ℚ K M).symm
    rw [hmul, mul_comm]
    exact Nat.mul_le_mul hdeg_rel hdeg_K
  let S_spec : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :=
    T_K.image FinitePlace.equivHeightOneSpectrum
  have hserre :=
    TruthMines.Core.natAbs_discr_le_of_unramified_outside (K := K) (L := M) S_spec fun 𝔓 hdvd _ => by
      have hv_mem := hunram 𝔓 hdvd
      let w_M : FinitePlace M := FinitePlace.equivHeightOneSpectrum.symm 𝔓
      let v_sp : IsDedekindDomain.HeightOneSpectrum (𝓞 K) :=
        ⟨w_M.maximalIdeal.asIdeal.under (𝓞 K),
          Ideal.comap_isPrime (algebraMap (𝓞 K) (𝓞 M)) w_M.maximalIdeal.asIdeal,
          Ideal.under_ne_bot (𝓞 K) w_M.maximalIdeal.ne_bot⟩
      let v : FinitePlace K := restrictFinitePlace K w_M
      refine ⟨v.maximalIdeal, Finset.mem_image_of_mem _ hv_mem, ?_⟩
      have h1 : v.maximalIdeal = v_sp := FinitePlace.equivHeightOneSpectrum.apply_symm_apply v_sp
      have h2 : w_M.maximalIdeal = 𝔓 := FinitePlace.equivHeightOneSpectrum.apply_symm_apply 𝔓
      rw [h1]
      dsimp only [v_sp, Ideal.under]
      rw [h2]
  have hprod_spec :
      (∏ v_sp ∈ S_spec, (Ideal.absNorm v_sp.asIdeal : ℝ)) =
        ∏ v ∈ T_K, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
    dsimp only [S_spec]
    rw [Finset.prod_image fun _ _ _ _ h => FinitePlace.equivHeightOneSpectrum.injective h]
    rfl
  rw [hprod_spec] at hserre
  have habs_M : |(NumberField.discr M : ℝ)| = ((NumberField.discr M).natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have habs_K : |(NumberField.discr K : ℝ)| = ((NumberField.discr K).natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [← habs_M, ← habs_K] at hserre
  have hDK_ge1 : (1 : ℝ) ≤ |(NumberField.discr K : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |NumberField.discr K| := Int.one_le_abs (NumberField.discr_ne_zero K)
    rw [← Int.cast_abs]; exact_mod_cast h1
  have hTK_ge1 : (1 : ℝ) ≤ ∏ v ∈ T_K, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
    one_le_finset_prod_absNorm T_K
  have hconst_le :
      ((m : ℝ) ^ (m * n_M ^ 2)) ≤ ((M_deg ^ (M_deg * (M_deg * d_max) ^ 2) : ℕ) : ℝ) := by
    have hnat : m ^ (m * n_M ^ 2) ≤ M_deg ^ (M_deg * (M_deg * d_max) ^ 2) := by
      calc
        m ^ (m * n_M ^ 2)
          ≤ M_deg ^ (m * n_M ^ 2) := Nat.pow_le_pow_left hdeg_rel _
        _ ≤ M_deg ^ (M_deg * (M_deg * d_max) ^ 2) :=
            Nat.pow_le_pow_right hMdeg_pos
              (Nat.mul_le_mul hdeg_rel (Nat.pow_le_pow_left hnM_le 2))
    exact_mod_cast hnat
  have hDK_pow : |(NumberField.discr K : ℝ)| ^ m ≤ |(NumberField.discr K : ℝ)| ^ M_deg :=
    pow_le_pow_right₀ hDK_ge1 hdeg_rel
  have hTK_pow :
      (∏ v ∈ T_K, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ (m - 1) ≤
        (∏ v ∈ T_K, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ (M_deg - 1) :=
    pow_le_pow_right₀ hTK_ge1 (Nat.sub_le_sub_right hdeg_rel 1)
  calc
    |(NumberField.discr M : ℝ)|
      ≤ (m : ℝ) ^ (m * n_M ^ 2) * |(NumberField.discr K : ℝ)| ^ m *
          (∏ v ∈ T_K, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ (m - 1) := hserre
    _ ≤ ((M_deg ^ (M_deg * (M_deg * d_max) ^ 2) : ℕ) : ℝ) *
          |(NumberField.discr K : ℝ)| ^ M_deg *
          (∏ v ∈ T_K, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ (M_deg - 1) :=
        mul_le_mul
          (mul_le_mul hconst_le hDK_pow (pow_nonneg (zero_le_one.trans hDK_ge1) _) (by positivity))
          hTK_pow (pow_nonneg (zero_le_one.trans hTK_ge1) _) (by positivity)

end TruthMines.SuperellipticAndMordellBounds
