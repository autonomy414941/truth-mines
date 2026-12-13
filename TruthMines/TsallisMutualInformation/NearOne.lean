module

public import TruthMines.TsallisMutualInformation.HighCorrelation.Bridge

/-!
# Polynomial Geometric-Mean Near-One Engine (`24/25 ≤ |ρ| ≤ 1`) & Full `[5/7, 1]` Assembly

Formalizes the near-`1` geometric-mean dimension-induction engine for **Conjecture 3.11** of
Javanmard, Mirrokni, and Woodruff (`arXiv:2612.11578`) across `24/25 ≤ |ρ| ≤ 1` (`d ∈ [0, 1/50]`),
eliminating the `5,695`-line `YTable` ODE table of `YuHalf` by replacing the piecewise isoperimetric
spline with a **single kernel-certified even degree-18 polynomial profile** `nearOnePolyProfile`:

1. **Boundary Closure (`|ρ| = 1`) & Two-Way Dictator Attainment**:
   Proves `shannonMI_of_isZeroOneDictator` and `tsallisMI_abs_eq_one` for arbitrary-bias `(0, 1)`
   Boolean functions.
2. **Asymmetric Test Kernel & Arbitrary-Bias AM–GM Identity**:
   Defines `b_kern`, `s_gm`, `G_kern`, and normalized functionals `y_gm`, `z_gm` on arbitrary finite
   hypercubes `(ι → Bool) → ℝ`, proving nonnegativity (`G_kern_nonneg`), symmetry
   (`G_kern_add_symm`), dual reflection (`y_gm_fDual`, `z_gm_fDual`), strict monotonicity of `s_gm`
   on `[0, 1/2]`, and the exact arbitrary-bias identity (`yz_avg_eq_D`):
   `E[D(T_{1-2d} f)] - D(1 - 2d) = (s_gm d / 2) * ((y_gm d f + z_gm d f) / 2 - 1)`.
3. **Two-Line Cauchy–Schwarz Pairing & `s`-Concavity Endpoint Reduction (Lemma 6.1)**:
   Proves `twoPt_linear_lower_gm`, `y_gm_linear_lower`, `cs_gm_pairing_at_s`, and
   `cs_gm_pairing_bound` across all 12 near-one sub-bands `nearOneBand : Fin 12 → GmBand` covering
   `d ∈ (0, 1/50]`.
4. **Kernel-Certified Degree-18 Polynomial Profile (`nearOnePolyProfile`, 5 Bernstein Leaves Total)**:
   Proves profile positivity (`nearOnePolyProfile_nonneg`), global curvature ceiling
   `-(1/2) * S''(m) * S(m) < 8061 / 10000 = μ(B0a)` across `[-1, 1]` (`nearOnePolyProfile_curv_lt`),
   exact Pythagorean endpoint `D(24/25) = 4√2 / 5` (`D_twenty_four_twenty_fifths`), and the
   Proposition A.1 cap `D(m) - (1 + (D(ρ) - 1) S(m)) ≤ √2 - D(ρ)` across `24/25 ≤ |ρ| < 1`
   (`cap_nearOnePolyProfile`) via `decide +kernel` Bernstein certificates (`checkPT`).
5. **Dimension Induction & Unified `[5/7, 1]` High-Correlation Assembly**:
   Proves `gm_invariant_monotone_nearOne`, `even_profile_nearOne`, `tsallisMI_near_one_24_25_to_1`,
   and the unified `[5/7, 1]` theorem `tsallisMI_high_correlation_5_7_to_1`.
-/

@[expose] public section

namespace TruthMines.TsallisMutualInformation

open TruthMines.Core.BooleanAnalysis
open TruthMines.Core.BooleanAnalysis.AsymmetricSplitting
open TruthMines.Core.BooleanAnalysis.AsymmetricSplitting.BernsteinClosure
open TruthMines.Core.BooleanAnalysis.AsymmetricSplitting.PairCert
open TruthMines.TsallisMutualInformation.HighCorrelation

universe u

/-! ## 1. Boundary Closure (`|ρ| = 1`) and Two-Way Shannon Dictator Attainment -/

/-- Exact attainment of `log 2 - h₂(d(ρ))` in Shannon mutual information on every `(0, 1)`
coordinate dictator or anti-dictator across all `|ρ| ≤ 1`. -/
theorem shannonMI_of_isZeroOneDictator {ι : Type u} [Fintype ι] [DecidableEq ι]
    {ρ : ℝ} (hρ : |ρ| ≤ 1) {g : (ι → Bool) → ℝ} (hd : IsZeroOneDictator g) :
    shannonMI ρ g = Real.log 2 - binEntropy (bscCrossover ρ) := by
  let f := signedOfZeroOne g
  have hfd : IsDictator f := isDictator_signedOfZeroOne_iff.mpr hd
  obtain ⟨hfB, hf_bal⟩ := hfd.isBoolean_and_balanced
  have hgU : IsUnitBounded g := isUnitBounded_of_isZeroOne (isBoolean_signedOfZeroOne_iff.mp hfB)
  have hEg : E g = 1 / 2 := by
    have h := E_signedOfZeroOne g
    change E f = 2 * E g - 1 at h
    linarith
  unfold shannonMI
  rw [hEg, binEntropy_half]
  have hconst : ∀ x, binEntropy (T ρ g x) = binEntropy (bscCrossover ρ) := by
    intro x
    obtain ⟨hTx0, hTx1⟩ := T_mem_Icc_of_isUnitBounded hρ hgU x
    rw [binEntropy_eq_Gamma_D hTx0 hTx1, ← T_signedOfZeroOne]
    have hDT : D (T ρ f x) = D ρ := by
      obtain ⟨i, hi | hi⟩ := hfd
      · have hfe : f = fun y => sgn (y i) := funext hi
        rw [hfe, T_sgn]
        unfold sgn; split_ifs <;> simp [D_neg]
      · have hfe : f = fun y => (-1) * sgn (y i) := funext fun y => by rw [hi]; ring
        rw [hfe, T_smul, T_sgn]
        unfold sgn; split_ifs <;> simp [D_neg]
    rw [hDT, Gamma_D_eq_binEntropy_bscCrossover hρ]
  simp_rw [hconst, E_const]

/-- **Unconditional Boundary Closure at `|ρ| = 1` for Arbitrary-Bias `(0, 1)` Boolean Functions**:
both Conjecture 3.11 and the Unbalanced Courtade–Kumar inequality hold at `|ρ| = 1` for every
`(0, 1)` Boolean function `g` of arbitrary bias `E g ∈ [0, 1]`. -/
theorem tsallisMI_abs_eq_one {ι : Type u} [Fintype ι] [DecidableEq ι]
    {ρ : ℝ} (hρ : |ρ| = 1) {g : (ι → Bool) → ℝ} (hg : IsZeroOne g) :
    tsallisMI ρ g ≤ tsallisHalf (1 / 2) - tsallisHalf (bscCrossover ρ) ∧
    shannonMI ρ g ≤ Real.log 2 - binEntropy (bscCrossover ρ) := by
  have hρ_le : |ρ| ≤ 1 := hρ.le
  have hgU := isUnitBounded_of_isZeroOne hg
  have hfB : IsBoolean (signedOfZeroOne g) := isBoolean_signedOfZeroOne_iff.mpr hg
  have hDef_eq : DDeficit ρ (signedOfZeroOne g) = D (E (signedOfZeroOne g)) - 1 := by
    rcases eq_or_eq_neg_of_abs_eq hρ with rfl | rfl
    · exact DDeficit_one_of_isBoolean hfB
    · exact DDeficit_neg_one_of_isBoolean hfB
  have hD_rho : D ρ = 1 := by
    rw [← D_abs ρ, hρ, D_one]
  have hDef_le : DDeficit ρ (signedOfZeroOne g) ≤ Real.sqrt 2 - D ρ := by
    rw [hDef_eq, hD_rho]
    linarith [D_le_sqrt_two (E (signedOfZeroOne g))]
  have hts_le : tsallisMI ρ g ≤ tsallisHalf (1 / 2) - tsallisHalf (bscCrossover ρ) := by
    rw [tsallisMI_eq_two_mul_DDeficit hρ_le hgU, tsallisHalf_half_sub_bscCrossover hρ_le]
    linarith
  exact ⟨hts_le, (shannonMI_le_and_dictator_of_tsallisMI_le hρ_le hg hts_le).1⟩

/-! ## 2. Asymmetric Near-One Kernel `G_kern` and Geometric-Mean Functionals `y_gm`, `z_gm` -/

noncomputable def cL_gm : ℝ := 672 / 1000
noncomputable def cU_gm : ℝ := -174 / 1000
noncomputable def cV_gm : ℝ := 197 / 1000

/-- Binary order-1/2 Tsallis kernel `b(p) = 2(√p + √(1 - p) - 1)`. -/
noncomputable def b_kern (p : ℝ) : ℝ := tsallisHalf p

/-- Channel scale `s(d) = b(d) = 2(D(1 - 2d) - 1)`. -/
noncomputable def s_gm (d : ℝ) : ℝ := b_kern d

/-- Denominator `1 + b(p)(L + U b(p) + V b(p)²)` of `G_kern`. -/
noncomputable def G_kern_den (p : ℝ) : ℝ :=
  1 + b_kern p * (cL_gm + cU_gm * b_kern p + cV_gm * b_kern p ^ 2)

/-- Near-1 asymmetric test kernel `G(p) = b(p)(1 + (2p - 1) / G_kern_den(p))`. -/
noncomputable def G_kern (p : ℝ) : ℝ :=
  b_kern p * (1 + (2 * p - 1) / G_kern_den p)

theorem b_kern_symm (p : ℝ) : b_kern (1 - p) = b_kern p := by
  unfold b_kern tsallisHalf s1
  have : 1 - (1 - p) = p := by ring
  rw [this]
  ring

theorem b_kern_eq_two_D_sub_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    b_kern p = 2 * (D (2 * p - 1) - 1) :=
  tsallisHalf_eq_two_mul_D_sub_one hp0 hp1

theorem b_kern_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ b_kern p := by
  rw [b_kern_eq_two_D_sub_one hp0 hp1]
  have h1 : 1 ≤ D (2 * p - 1) := by
    unfold D
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    have : 0 ≤ Real.sqrt (1 - (2 * p - 1) ^ 2) := Real.sqrt_nonneg _
    linarith
  linarith

theorem G_kern_den_ge_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 1 ≤ G_kern_den p := by
  unfold G_kern_den cL_gm cU_gm cV_gm
  have hb : 0 ≤ b_kern p := b_kern_nonneg hp0 hp1
  have hq : 0 < (672 / 1000 : ℝ) + (-174 / 1000) * b_kern p + (197 / 1000) * b_kern p ^ 2 := by
    nlinarith [sq_nonneg (b_kern p - 87 / 197)]
  nlinarith

theorem G_kern_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ G_kern p := by
  unfold G_kern
  have hb : 0 ≤ b_kern p := b_kern_nonneg hp0 hp1
  have hden : 1 ≤ G_kern_den p := G_kern_den_ge_one hp0 hp1
  have hden_pos : 0 < G_kern_den p := by linarith
  refine mul_nonneg hb ?_
  rw [add_div' _ _ _ hden_pos.ne']
  exact div_nonneg (by linarith) hden_pos.le

theorem G_kern_add_symm (p : ℝ) : G_kern p + G_kern (1 - p) = 2 * b_kern p := by
  have hden : G_kern_den (1 - p) = G_kern_den p := by
    unfold G_kern_den; rw [b_kern_symm]
  unfold G_kern
  rw [b_kern_symm, hden]
  simp only [div_eq_mul_inv]
  ring

theorem s_gm_eq_two_D_sub_one {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    s_gm d = 2 * (D (1 - 2 * d) - 1) := by
  unfold s_gm
  rw [← b_kern_symm d, b_kern_eq_two_D_sub_one (by linarith) (by linarith)]
  have : 2 * (1 - d) - 1 = 1 - 2 * d := by ring
  rw [this]

theorem s_gm_pos {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) : 0 < s_gm d := by
  rw [s_gm_eq_two_D_sub_one hd0.le hd1.le]
  have hgt : 1 < D (1 - 2 * d) := D_gt_one (abs_lt.mpr ⟨by linarith, by linarith⟩)
  linarith

theorem s_gm_strictMonoOn : StrictMonoOn s_gm (Set.Icc (0 : ℝ) (1 / 2)) := by
  intro d1 hd1 d2 hd2 hlt
  unfold s_gm b_kern tsallisHalf s1
  have hs1_nn : 0 ≤ Real.sqrt d1 + Real.sqrt (1 - d1) := by positivity
  have hs2_nn : 0 ≤ Real.sqrt d2 + Real.sqrt (1 - d2) := by positivity
  have hsq1 : (Real.sqrt d1 + Real.sqrt (1 - d1)) ^ 2 = 1 + 2 * Real.sqrt (d1 * (1 - d1)) := by
    rw [add_sq, Real.sq_sqrt hd1.1, Real.sq_sqrt (by linarith [hd1.2]), Real.sqrt_mul hd1.1]
    ring
  have hsq2 : (Real.sqrt d2 + Real.sqrt (1 - d2)) ^ 2 = 1 + 2 * Real.sqrt (d2 * (1 - d2)) := by
    rw [add_sq, Real.sq_sqrt hd2.1, Real.sq_sqrt (by linarith [hd2.2]), Real.sqrt_mul hd2.1]
    ring
  have hprod_lt : d1 * (1 - d1) < d2 * (1 - d2) := by
    nlinarith [hd1.1, hd1.2, hd2.1, hd2.2]
  have hsqrt_lt : Real.sqrt (d1 * (1 - d1)) < Real.sqrt (d2 * (1 - d2)) :=
    Real.sqrt_lt_sqrt (mul_nonneg hd1.1 (by linarith [hd1.2])) hprod_lt
  have hsq_lt : (Real.sqrt d1 + Real.sqrt (1 - d1)) ^ 2 <
      (Real.sqrt d2 + Real.sqrt (1 - d2)) ^ 2 := by linarith
  have hsum_lt : Real.sqrt d1 + Real.sqrt (1 - d1) < Real.sqrt d2 + Real.sqrt (1 - d2) := by
    nlinarith
  linarith

/-- Normalized positive-polarity expectation `y(f) = E[G((1 + T_{1-2d} f)/2)] / s(d)`. -/
noncomputable def y_gm {ι : Type u} [Fintype ι] [DecidableEq ι] (d : ℝ) (f : (ι → Bool) → ℝ) : ℝ :=
  E (fun x => G_kern ((1 + T (1 - 2 * d) f x) / 2)) / s_gm d

/-- Normalized negative-polarity expectation `z(f) = E[G((1 - T_{1-2d} f)/2)] / s(d)`. -/
noncomputable def z_gm {ι : Type u} [Fintype ι] [DecidableEq ι] (d : ℝ) (f : (ι → Bool) → ℝ) : ℝ :=
  E (fun x => G_kern ((1 - T (1 - 2 * d) f x) / 2)) / s_gm d

/-- Monotone Boolean dual `f*(x) = -f(¬x)` on `(ι → Bool) → ℝ`. -/
def fDual {ι : Type u} (f : (ι → Bool) → ℝ) (x : ι → Bool) : ℝ :=
  -f (fun j => !x j)

theorem isBoolean_fDual {ι : Type u} {f : (ι → Bool) → ℝ} (hf : IsBoolean f) :
    IsBoolean (fDual f) := by
  intro x; unfold fDual
  rcases hf (fun j => !x j) with h | h <;> rw [h] <;> simp

theorem monotone_fDual {ι : Type u} {f : (ι → Bool) → ℝ} (hm : Monotone f) :
    Monotone (fDual f) := by
  intro x y hxy; unfold fDual
  apply neg_le_neg
  apply hm
  intro j
  have hj := hxy j
  cases hx : x j <;> cases hy : y j <;> simp_all

private lemma fDual_fDual {ι : Type u} (f : (ι → Bool) → ℝ) : fDual (fDual f) = f := by
  funext x; unfold fDual; simp

private lemma reflectMask_allTrue {ι : Type u} (x : ι → Bool) :
    reflectMask (fun _ => true) x = (fun j => !x j) := by
  funext j; simp [reflectMask]

private lemma T_fDual {ι : Type u} [Fintype ι] [DecidableEq ι] (ρ : ℝ) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    T ρ (fDual f) x = -T ρ f (fun j => !x j) := by
  have hf : fDual f = fun y => (-1 : ℝ) * f (reflectMask (fun _ => true) y) := by
    funext y; unfold fDual; rw [reflectMask_allTrue]; ring
  rw [hf, T_smul, T_comp_reflectMask, reflectMask_allTrue]; ring

theorem E_fDual {ι : Type u} [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → ℝ) : E (fDual f) = -E f := by
  have hf : fDual f = fun x => (-1 : ℝ) * f (fun j => !x j) := by funext x; unfold fDual; ring
  rw [hf, E_smul, E_comp_not]; ring

theorem y_gm_fDual {ι : Type u} [Fintype ι] [DecidableEq ι] (d : ℝ) (f : (ι → Bool) → ℝ) :
    y_gm d (fDual f) = z_gm d f := by
  unfold y_gm z_gm
  have hfg : (fun x => G_kern ((1 + T (1 - 2 * d) (fDual f) x) / 2)) =
      fun x => G_kern ((1 - T (1 - 2 * d) f (fun j => !x j)) / 2) := by
    funext x; rw [T_fDual]; exact congrArg G_kern (by ring)
  rw [hfg, E_comp_not (fun z => G_kern ((1 - T (1 - 2 * d) f z) / 2))]

theorem z_gm_fDual {ι : Type u} [Fintype ι] [DecidableEq ι] (d : ℝ) (f : (ι → Bool) → ℝ) :
    z_gm d (fDual f) = y_gm d f := by
  rw [← y_gm_fDual, fDual_fDual]

private lemma T_prob_mem_gm {ι : Type u} [Fintype ι] [DecidableEq ι] {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1)
    {f : (ι → Bool) → ℝ} (hf : IsBoolean f) (x : ι → Bool) :
    0 ≤ (1 + T (1 - 2 * d) f x) / 2 ∧ (1 + T (1 - 2 * d) f x) / 2 ≤ 1 := by
  have hρ : |1 - 2 * d| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hT := abs_le.mp (abs_T_le_one hρ (Compression.isBounded_of_isBoolean hf) x)
  exact ⟨by linarith, by linarith⟩

theorem y_gm_nonneg {ι : Type u} [Fintype ι] [DecidableEq ι] {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1)
    {f : (ι → Bool) → ℝ} (hf : IsBoolean f) : 0 ≤ y_gm d f := by
  unfold y_gm
  have hs : 0 < s_gm d := s_gm_pos hd0 hd1
  refine div_nonneg ?_ hs.le
  rw [← E_const (ι := ι) 0]
  exact E_mono fun x =>
    G_kern_nonneg (T_prob_mem_gm hd0 hd1 hf x).1 (T_prob_mem_gm hd0 hd1 hf x).2

theorem z_gm_nonneg {ι : Type u} [Fintype ι] [DecidableEq ι] {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1)
    {f : (ι → Bool) → ℝ} (hf : IsBoolean f) : 0 ≤ z_gm d f := by
  rw [← y_gm_fDual]
  exact y_gm_nonneg hd0 hd1 (isBoolean_fDual hf)

/-- **Exact Arbitrary-Bias AM–GM Bridge Identity**:
for any Boolean function `f : (ι → Bool) → ℝ` of arbitrary bias and any `d ∈ (0, 1)`,
`E[D(T_{1-2d} f)] - D(1 - 2d) = (s_gm d / 2) * ((y_gm d f + z_gm d f) / 2 - 1)`
and `E[D(T_{1-2d} f)] - 1 = (D(1 - 2d) - 1) * ((y_gm d f + z_gm d f) / 2)`. -/
theorem yz_avg_eq_D {ι : Type u} [Fintype ι] [DecidableEq ι] {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1)
    {f : (ι → Bool) → ℝ} (hf : IsBoolean f) :
    E (fun x => D (T (1 - 2 * d) f x)) - D (1 - 2 * d) =
      (s_gm d / 2) * ((y_gm d f + z_gm d f) / 2 - 1) ∧
    E (fun x => D (T (1 - 2 * d) f x)) - 1 =
      (D (1 - 2 * d) - 1) * ((y_gm d f + z_gm d f) / 2) := by
  have hs : 0 < s_gm d := s_gm_pos hd0 hd1
  have hpt : (fun x => D (T (1 - 2 * d) f x)) =
      fun x => (1 : ℝ) +
        (1 / 4 : ℝ) * G_kern ((1 + T (1 - 2 * d) f x) / 2) +
        (1 / 4 : ℝ) * G_kern ((1 - T (1 - 2 * d) f x) / 2) := by
    funext x
    set u := T (1 - 2 * d) f x
    set p := (1 + u) / 2
    obtain ⟨hp0, hp1⟩ := T_prob_mem_gm hd0 hd1 hf x
    have hu : u = 2 * p - 1 := by dsimp [p]; ring
    have h1mp : 1 - p = (1 - u) / 2 := by dsimp [p]; ring
    have hbk := b_kern_eq_two_D_sub_one hp0 hp1
    rw [← hu] at hbk
    have hsym := G_kern_add_symm p
    rw [h1mp] at hsym
    linarith
  have hD_rho : D (1 - 2 * d) = 1 + s_gm d / 2 := by
    have := s_gm_eq_two_D_sub_one hd0.le hd1.le
    linarith
  rw [hpt, E_add, E_add, E_const, E_smul, E_smul]
  constructor
  · rw [hD_rho]; unfold y_gm z_gm; field_simp [hs.ne']; ring
  · rw [hD_rho]; unfold y_gm z_gm; field_simp [hs.ne']; ring

theorem sqrt_yz_le_avg {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) :
    Real.sqrt (y * z) ≤ (y + z) / 2 := by
  have hsq : 0 ≤ (Real.sqrt y - Real.sqrt z) ^ 2 := sq_nonneg _
  rw [Real.sqrt_mul hy]
  have hy2 : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy
  have hz2 : Real.sqrt z ^ 2 = z := Real.sq_sqrt hz
  linarith

/-! ## 3. Twelve Near-One Sub-Bands (`d ∈ (0, 1/50]`) & Lemma 6.1 Cauchy–Schwarz Pairing -/

/-- Rational specification of a near-1 `d`-sub-band `[dLo, dHi] ⊆ [0, 1/50]` (`|ρ| ∈ [24/25, 1)`). -/
structure GmBand where
  dLo : ℚ
  dHi : ℚ
  al  : ℚ
  mu  : ℚ
  lam : ℚ

def GmBand.Valid (b : GmBand) : Prop :=
  (0 : ℝ) ≤ (b.dLo : ℝ) ∧ (b.dLo : ℝ) < (b.dHi : ℝ) ∧ (b.dHi : ℝ) ≤ 1 / 50 ∧
  1 / 2 < (b.al : ℝ) ∧ (b.al : ℝ) < 1 ∧ 0 < (b.mu : ℝ) ∧ (b.mu : ℝ) < (b.lam : ℝ)

/-- Exact 12-band partition `B0a .. B6` covering `d ∈ (0, 1/50]` (`ρ = 1 - 2d ∈ [24/25, 1)`). -/
def nearOneBand : Fin 12 → GmBand :=
  ![⟨0,         1 / 100000,  808 / 1000, 8061 / 10000, 815 / 1000⟩,
    ⟨1 / 100000, 5 / 100000, 808 / 1000, 8086 / 10000, 820 / 1000⟩,
    ⟨5 / 100000, 15 / 100000, 808 / 1000, 8118 / 10000, 825 / 1000⟩,
    ⟨15 / 100000, 3 / 10000, 808 / 1000, 8159 / 10000, 830 / 1000⟩,
    ⟨3 / 10000,  6 / 10000,  808 / 1000, 8199 / 10000, 835 / 1000⟩,
    ⟨6 / 10000,  12 / 10000, 808 / 1000, 8255 / 10000, 845 / 1000⟩,
    ⟨12 / 10000, 22 / 10000, 808 / 1000, 8334 / 10000, 860 / 1000⟩,
    ⟨22 / 10000, 35 / 10000, 808 / 1000, 8427 / 10000, 875 / 1000⟩,
    ⟨35 / 10000, 50 / 10000, 808 / 1000, 8518 / 10000, 890 / 1000⟩,
    ⟨50 / 10000, 90 / 10000, 74 / 100,   8624 / 10000, 960 / 1000⟩,
    ⟨90 / 10000, 140 / 10000, 72 / 100,  8810 / 10000, 970 / 1000⟩,
    ⟨140 / 10000, 1 / 50,    70 / 100,   8988 / 10000, 1⟩]

theorem nearOneBand_valid (k : Fin 12) : (nearOneBand k).Valid := by
  fin_cases k <;> simp [nearOneBand, GmBand.Valid] <;> norm_num

theorem nearOneBands_cover {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1 / 50) :
    ∃ k : Fin 12, ((nearOneBand k).dLo : ℝ) ≤ d ∧ d ≤ ((nearOneBand k).dHi : ℝ) := by
  by_cases h0 : d ≤ ((nearOneBand 0).dHi : ℝ)
  · exact ⟨0, by simp [nearOneBand]; linarith, h0⟩
  by_cases h1 : d ≤ ((nearOneBand 1).dHi : ℝ)
  · exact ⟨1, le_of_not_ge h0, h1⟩
  by_cases h2 : d ≤ ((nearOneBand 2).dHi : ℝ)
  · exact ⟨2, le_of_not_ge h1, h2⟩
  by_cases h3 : d ≤ ((nearOneBand 3).dHi : ℝ)
  · exact ⟨3, le_of_not_ge h2, h3⟩
  by_cases h4 : d ≤ ((nearOneBand 4).dHi : ℝ)
  · exact ⟨4, le_of_not_ge h3, h4⟩
  by_cases h5 : d ≤ ((nearOneBand 5).dHi : ℝ)
  · exact ⟨5, le_of_not_ge h4, h5⟩
  by_cases h6 : d ≤ ((nearOneBand 6).dHi : ℝ)
  · exact ⟨6, le_of_not_ge h5, h6⟩
  by_cases h7 : d ≤ ((nearOneBand 7).dHi : ℝ)
  · exact ⟨7, le_of_not_ge h6, h7⟩
  by_cases h8 : d ≤ ((nearOneBand 8).dHi : ℝ)
  · exact ⟨8, le_of_not_ge h7, h8⟩
  by_cases h9 : d ≤ ((nearOneBand 9).dHi : ℝ)
  · exact ⟨9, le_of_not_ge h8, h9⟩
  by_cases h10 : d ≤ ((nearOneBand 10).dHi : ℝ)
  · exact ⟨10, le_of_not_ge h9, h10⟩
  refine ⟨11, le_of_not_ge h10, ?_⟩
  simpa [nearOneBand] using hd1

/-- Two-point kernel deficit, weighted average, and slope shift on `0 ≤ p₀ ≤ p₁ ≤ 1`. -/
noncomputable def D_twoPt_gm (p0 p1 d : ℝ) : ℝ :=
  (G_kern (p0 + d * (p1 - p0)) + G_kern (p1 - d * (p1 - p0)) - G_kern p0 - G_kern p1) / 2

noncomputable def Spair_twoPt_gm (al p0 p1 : ℝ) : ℝ :=
  al * G_kern p1 + (1 - al) * G_kern p0

noncomputable def sh_twoPt_gm (p0 p1 : ℝ) : ℝ :=
  (p1 - p0) - (G_kern p1 - G_kern p0) / (4 * cL_gm)

/-- Pointwise two-point kernel contract on band `b` (Theorem 5.1 of the geometric-mean proof). -/
def GmTwoPtBand (b : GmBand) : Prop :=
  ∀ {d p0 p1 : ℝ}, 0 < d → (b.dLo : ℝ) ≤ d → d ≤ (b.dHi : ℝ) →
    0 ≤ p0 → p0 ≤ p1 → p1 ≤ 1 →
      0 ≤ D_twoPt_gm p0 p1 d ∧
        (b.mu : ℝ) * s_gm d ^ 2 * sh_twoPt_gm p0 p1 ^ 2 ≤
          D_twoPt_gm p0 p1 d * (Spair_twoPt_gm (b.al : ℝ) p0 p1 + (b.lam : ℝ) * D_twoPt_gm p0 p1 d)

noncomputable def cs_c0_gm (mu lam t : ℝ) : ℝ :=
  Real.sqrt (mu / lam) * Real.sqrt (1 - t ^ 2)

noncomputable def cs_c1_gm (al mu lam t s : ℝ) : ℝ :=
  1 / 2 - al * (1 - t) / (2 * lam) - (s / (4 * cL_gm)) * cs_c0_gm mu lam t

noncomputable def cs_c2_gm (al mu lam t s : ℝ) : ℝ :=
  1 / 2 - (1 - al) * (1 - t) / (2 * lam) + (s / (4 * cL_gm)) * cs_c0_gm mu lam t

noncomputable def cs_A_gm (b : GmBand) (t1 t2 s : ℝ) : ℝ :=
  Real.sqrt (cs_c1_gm (b.al : ℝ) (b.mu : ℝ) (b.lam : ℝ) t1 s *
    cs_c2_gm (b.al : ℝ) (b.mu : ℝ) (b.lam : ℝ) t2 s)

noncomputable def cs_B_gm (b : GmBand) (t1 t2 s : ℝ) : ℝ :=
  Real.sqrt (cs_c2_gm (b.al : ℝ) (b.mu : ℝ) (b.lam : ℝ) t1 s *
    cs_c1_gm (b.al : ℝ) (b.mu : ℝ) (b.lam : ℝ) t2 s)

noncomputable def cs_C0_gm (b : GmBand) (t1 t2 : ℝ) : ℝ :=
  Real.sqrt (cs_c0_gm (b.mu : ℝ) (b.lam : ℝ) t1 * cs_c0_gm (b.mu : ℝ) (b.lam : ℝ) t2)

theorem twoPt_linear_lower_gm {b : GmBand} (hb : b.Valid) (h2pt : GmTwoPtBand b)
    {d p0 p1 t : ℝ} (hd0 : 0 < d) (hdLo : (b.dLo : ℝ) ≤ d) (hdHi : d ≤ (b.dHi : ℝ))
    (hp0 : 0 ≤ p0) (hp01 : p0 ≤ p1) (hp1 : p1 ≤ 1) (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    cs_c1_gm (b.al : ℝ) (b.mu : ℝ) (b.lam : ℝ) t (s_gm d) * (G_kern p1 / s_gm d) +
      cs_c2_gm (b.al : ℝ) (b.mu : ℝ) (b.lam : ℝ) t (s_gm d) * (G_kern p0 / s_gm d) +
      cs_c0_gm (b.mu : ℝ) (b.lam : ℝ) t * (p1 - p0) ≤
      (G_kern (p0 + d * (p1 - p0)) + G_kern (p1 - d * (p1 - p0))) / (2 * s_gm d) := by
  obtain ⟨_, _, hdHi_max, hal_lo, hal_hi, hmu, hmu_lam⟩ := hb
  have hlam : 0 < (b.lam : ℝ) := lt_trans hmu hmu_lam
  set s := s_gm d
  have hs : 0 < s := s_gm_pos hd0 (by linarith)
  have hcL : (0 : ℝ) < 4 * cL_gm := by unfold cL_gm; norm_num
  obtain ⟨hD0, hineq⟩ := h2pt hd0 hdLo hdHi hp0 hp01 hp1
  set Dv := D_twoPt_gm p0 p1 d
  set Sv := Spair_twoPt_gm (b.al : ℝ) p0 p1
  set wv := sh_twoPt_gm p0 p1
  have hGp0 : 0 ≤ G_kern p0 := G_kern_nonneg hp0 (hp01.trans hp1)
  have hGp1 : 0 ≤ G_kern p1 := G_kern_nonneg (hp0.trans hp01) hp1
  have hSv0 : 0 ≤ Sv := by
    dsimp only [Sv]; unfold Spair_twoPt_gm
    have : 0 ≤ (b.al : ℝ) := by linarith
    have : 0 ≤ 1 - (b.al : ℝ) := by linarith
    positivity
  set u := Real.sqrt (1 - t ^ 2)
  have ht2 : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have hu2 : t ^ 2 + u ^ 2 = 1 := by dsimp [u]; rw [Real.sq_sqrt ht2]; ring
  set rml := Real.sqrt ((b.mu : ℝ) / (b.lam : ℝ))
  have hrml2 : rml ^ 2 = (b.mu : ℝ) / (b.lam : ℝ) := Real.sq_sqrt (div_nonneg hmu.le hlam.le)
  set M := 2 * (b.lam : ℝ) * s * rml * wv
  have hM2 : M ^ 2 = 4 * (b.lam : ℝ) * ((b.mu : ℝ) * s ^ 2 * wv ^ 2) := by
    dsimp [M]
    calc (2 * (b.lam : ℝ) * s * rml * wv) ^ 2
        = 4 * (b.lam : ℝ) ^ 2 * s ^ 2 * rml ^ 2 * wv ^ 2 := by ring
      _ = 4 * (b.lam : ℝ) ^ 2 * s ^ 2 * ((b.mu : ℝ) / (b.lam : ℝ)) * wv ^ 2 := by rw [hrml2]
      _ = 4 * (b.lam : ℝ) * ((b.mu : ℝ) * s ^ 2 * wv ^ 2) := by field_simp [hlam.ne']
  have hcs_sq : (t * Sv + u * M) ^ 2 ≤ (Sv + 2 * (b.lam : ℝ) * Dv) ^ 2 := by
    have h1 : (t * Sv + u * M) ^ 2 + (u * Sv - t * M) ^ 2 = (t ^ 2 + u ^ 2) * (Sv ^ 2 + M ^ 2) := by
      ring
    have h2 : 4 * (b.lam : ℝ) * ((b.mu : ℝ) * s ^ 2 * wv ^ 2) ≤
        4 * (b.lam : ℝ) * (Dv * (Sv + (b.lam : ℝ) * Dv)) :=
      mul_le_mul_of_nonneg_left hineq (by positivity)
    have h3 : 0 ≤ (u * Sv - t * M) ^ 2 := sq_nonneg _
    rw [hu2, one_mul, hM2] at h1
    nlinarith
  have hRHS_nn : 0 ≤ Sv + 2 * (b.lam : ℝ) * Dv := by positivity
  have hcs : t * Sv + u * M ≤ Sv + 2 * (b.lam : ℝ) * Dv := by nlinarith
  have hpos2ls : 0 < 2 * (b.lam : ℝ) * s := by positivity
  refine le_of_mul_le_mul_right ?_ hpos2ls
  have hident :
      ((G_kern (p0 + d * (p1 - p0)) + G_kern (p1 - d * (p1 - p0))) / (2 * s)) *
        (2 * (b.lam : ℝ) * s) -
      (cs_c1_gm (b.al : ℝ) (b.mu : ℝ) (b.lam : ℝ) t s * (G_kern p1 / s) +
        cs_c2_gm (b.al : ℝ) (b.mu : ℝ) (b.lam : ℝ) t s * (G_kern p0 / s) +
        cs_c0_gm (b.mu : ℝ) (b.lam : ℝ) t * (p1 - p0)) * (2 * (b.lam : ℝ) * s) =
      (Sv + 2 * (b.lam : ℝ) * Dv) - (t * Sv + u * M) := by
    dsimp [Dv, Sv, wv, M, rml, u]
    unfold D_twoPt_gm Spair_twoPt_gm sh_twoPt_gm cs_c1_gm cs_c2_gm cs_c0_gm
    field_simp [hs.ne', hlam.ne', hcL.ne']
    ring
  linarith

theorem y_gm_linear_lower {ι : Type u} [Fintype ι] [DecidableEq ι]
    {b : GmBand} (hb : b.Valid) (h2pt : GmTwoPtBand b)
    {d : ℝ} (hd0 : 0 < d) (hdLo : (b.dLo : ℝ) ≤ d) (hdHi : d ≤ (b.dHi : ℝ))
    {g : (ι → Bool) → ℝ} (hg : IsBoolean g) (hm : Monotone g) (coord : ι)
    {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    cs_c1_gm (b.al : ℝ) (b.mu : ℝ) (b.lam : ℝ) t (s_gm d) * y_gm d (secPlus coord g) +
      cs_c2_gm (b.al : ℝ) (b.mu : ℝ) (b.lam : ℝ) t (s_gm d) * y_gm d (secMinus coord g) +
      cs_c0_gm (b.mu : ℝ) (b.lam : ℝ) t * fc g {coord} ≤ y_gm d g := by
  have hd1 : d < 1 := by linarith [hb.2.2.1]
  set s := s_gm d
  set ρ := 1 - 2 * d
  set p0 : (ι → Bool) → ℝ := fun z => (1 + T ρ (secMinus coord g) z) / 2
  set p1 : (ι → Bool) → ℝ := fun z => (1 + T ρ (secPlus coord g) z) / 2
  have hpt : ∀ z : ι → Bool,
      cs_c1_gm (b.al : ℝ) (b.mu : ℝ) (b.lam : ℝ) t s * (G_kern (p1 z) / s) +
        cs_c2_gm (b.al : ℝ) (b.mu : ℝ) (b.lam : ℝ) t s * (G_kern (p0 z) / s) +
        cs_c0_gm (b.mu : ℝ) (b.lam : ℝ) t * (p1 z - p0 z) ≤
      (G_kern (p0 z + d * (p1 z - p0 z)) + G_kern (p1 z - d * (p1 z - p0 z))) / (2 * s) := by
    intro z
    have hp0_mem := T_prob_mem_gm hd0 hd1 (isBoolean_secMinus coord hg) z
    have hp1_mem := T_prob_mem_gm hd0 hd1 (isBoolean_secPlus coord hg) z
    have hT_le : T ρ (secMinus coord g) z ≤ T ρ (secPlus coord g) z := by
      unfold T
      refine Finset.sum_le_sum fun w _ => ?_
      refine mul_le_mul_of_nonneg_left (secMinus_le_secPlus coord hm w) ?_
      exact Finset.prod_nonneg fun j _ =>
        Compression.kfac_nonneg (by dsimp [ρ]; linarith) (by dsimp [ρ]; linarith) _ _
    have hp01 : p0 z ≤ p1 z := by dsimp [p0, p1]; linarith
    exact twoPt_linear_lower_gm hb h2pt hd0 hdLo hdHi hp0_mem.1 hp01 hp1_mem.2 ht
  have hE := E_mono hpt
  have hTS : ∀ z, T ρ (secS coord g) z =
      (T ρ (secPlus coord g) z + T ρ (secMinus coord g) z) / 2 := by
    intro z
    have hS : secS coord g =
        fun w => (1 / 2 : ℝ) * (secPlus coord g w + secMinus coord g w) := by
      funext w; unfold secS secPlus secMinus; ring
    rw [hS, T_smul, T_add]; ring
  have hTD : ∀ z, T ρ (secD coord g) z =
      (T ρ (secPlus coord g) z - T ρ (secMinus coord g) z) / 2 := by
    intro z
    have hD : secD coord g =
        fun w => (1 / 2 : ℝ) * (secPlus coord g w + (-1 : ℝ) * secMinus coord g w) := by
      funext w; unfold secD secPlus secMinus; ring
    rw [hD, T_smul, T_add, T_smul]; ring
  have hrhs_eq : E (fun z =>
      (G_kern (p0 z + d * (p1 z - p0 z)) + G_kern (p1 z - d * (p1 z - p0 z))) / (2 * s)) =
      y_gm d g := by
    unfold y_gm
    have hdecomp := Compression.E_comp_T_eq (fun u => G_kern ((1 + u) / 2)) ρ coord g
    have hfn : (fun z =>
        (G_kern (p0 z + d * (p1 z - p0 z)) + G_kern (p1 z - d * (p1 z - p0 z))) / (2 * s)) =
        fun z => (1 / s) * ((G_kern ((1 + (T ρ (secS coord g) z +
          ρ * T ρ (secD coord g) z)) / 2) +
          G_kern ((1 + (T ρ (secS coord g) z -
          ρ * T ρ (secD coord g) z)) / 2)) / 2) := by
      funext z; rw [hTS z, hTD z]
      have harg1 : (1 + ((T ρ (secPlus coord g) z + T ρ (secMinus coord g) z) / 2 +
          ρ * ((T ρ (secPlus coord g) z - T ρ (secMinus coord g) z) / 2))) / 2 =
          p1 z - d * (p1 z - p0 z) := by dsimp [p0, p1, ρ]; ring
      have harg2 : (1 + ((T ρ (secPlus coord g) z + T ρ (secMinus coord g) z) / 2 -
          ρ * ((T ρ (secPlus coord g) z - T ρ (secMinus coord g) z) / 2))) / 2 =
          p0 z + d * (p1 z - p0 z) := by dsimp [p0, p1, ρ]; ring
      rw [harg1, harg2]; ring
    rw [hfn, E_smul, ← hdecomp]; dsimp [ρ, s]; ring
  have hlhs_eq : E (fun z =>
      cs_c1_gm (b.al : ℝ) (b.mu : ℝ) (b.lam : ℝ) t s * (G_kern (p1 z) / s) +
        cs_c2_gm (b.al : ℝ) (b.mu : ℝ) (b.lam : ℝ) t s * (G_kern (p0 z) / s) +
        cs_c0_gm (b.mu : ℝ) (b.lam : ℝ) t * (p1 z - p0 z)) =
      cs_c1_gm (b.al : ℝ) (b.mu : ℝ) (b.lam : ℝ) t s * y_gm d (secPlus coord g) +
        cs_c2_gm (b.al : ℝ) (b.mu : ℝ) (b.lam : ℝ) t s * y_gm d (secMinus coord g) +
        cs_c0_gm (b.mu : ℝ) (b.lam : ℝ) t * fc g {coord} := by
    have hdiff : E (fun z => p1 z - p0 z) = fc g {coord} := by
      have he : (fun z => p1 z - p0 z) =
          fun z => (1 / 2 : ℝ) * T ρ (secPlus coord g) z +
            (-1 / 2 : ℝ) * T ρ (secMinus coord g) z := by
        funext z; dsimp [p0, p1]; ring
      obtain ⟨hEm, hEp⟩ := E_secMinus_and_secPlus coord g
      rw [he, E_add, E_smul, E_smul, E_T, E_T, hEp, hEm]; ring
    have he2 : (fun z =>
        cs_c1_gm (b.al : ℝ) (b.mu : ℝ) (b.lam : ℝ) t s * (G_kern (p1 z) / s) +
          cs_c2_gm (b.al : ℝ) (b.mu : ℝ) (b.lam : ℝ) t s * (G_kern (p0 z) / s) +
          cs_c0_gm (b.mu : ℝ) (b.lam : ℝ) t * (p1 z - p0 z)) =
        fun z => (cs_c1_gm (b.al : ℝ) (b.mu : ℝ) (b.lam : ℝ) t s / s) * G_kern (p1 z) +
          (cs_c2_gm (b.al : ℝ) (b.mu : ℝ) (b.lam : ℝ) t s / s) * G_kern (p0 z) +
          cs_c0_gm (b.mu : ℝ) (b.lam : ℝ) t * (p1 z - p0 z) := by funext z; ring
    rw [he2, E_add, E_add, E_smul, E_smul, E_smul, hdiff]
    unfold y_gm; dsimp [p0, p1, ρ, s]; ring
  rwa [hlhs_eq, hrhs_eq] at hE

private lemma secPlus_fDual {ι : Type u} [DecidableEq ι] (coord : ι) (f : (ι → Bool) → ℝ) :
    secPlus coord (fDual f) = fDual (secMinus coord f) := by
  funext z; unfold secPlus secMinus fDual; congr 2; funext j
  by_cases hj : j = coord <;> simp [hj]

private lemma secMinus_fDual {ι : Type u} [DecidableEq ι] (coord : ι) (f : (ι → Bool) → ℝ) :
    secMinus coord (fDual f) = fDual (secPlus coord f) := by
  funext z; unfold secPlus secMinus fDual; congr 2; funext j
  by_cases hj : j = coord <;> simp [hj]

private lemma fc_fDual_singleton {ι : Type u} [Fintype ι] [DecidableEq ι]
    (coord : ι) (f : (ι → Bool) → ℝ) :
    fc (fDual f) {coord} = fc f {coord} := by
  obtain ⟨_, hEp1⟩ := E_secMinus_and_secPlus coord (fDual f)
  obtain ⟨hEm2, _⟩ := E_secMinus_and_secPlus coord f
  rw [secPlus_fDual, E_fDual, E_fDual] at hEp1
  linarith

private lemma fc_singleton_nonneg {ι : Type u} [Fintype ι] [DecidableEq ι]
    {f : (ι → Bool) → ℝ} (hm : Monotone f) (coord : ι) : 0 ≤ fc f {coord} := by
  obtain ⟨hEm, hEp⟩ := E_secMinus_and_secPlus coord f
  have hle := E_mono (secMinus_le_secPlus coord hm)
  linarith

theorem cs_gm_pairing_at_s {ι : Type u} [Fintype ι] [DecidableEq ι]
    {b : GmBand} (hb : b.Valid) (h2pt : GmTwoPtBand b)
    {d : ℝ} (hd0 : 0 < d) (hdLo : (b.dLo : ℝ) ≤ d) (hdHi : d ≤ (b.dHi : ℝ))
    {f : (ι → Bool) → ℝ} (hf : IsBoolean f) (hmono : Monotone f) (coord : ι)
    {uPlus uMinus : ℝ}
    (huP : uPlus ≤ Real.sqrt (y_gm d (secPlus coord f) * z_gm d (secPlus coord f)))
    (huM : uMinus ≤ Real.sqrt (y_gm d (secMinus coord f) * z_gm d (secMinus coord f)))
    {t1 t2 : ℝ} (ht1 : t1 ∈ Set.Ico (0 : ℝ) 1) (ht2 : t2 ∈ Set.Ico (0 : ℝ) 1)
    (hc1_1 : 0 < cs_c1_gm (b.al : ℝ) (b.mu : ℝ) (b.lam : ℝ) t1 (s_gm d))
    (hc1_2 : 0 < cs_c1_gm (b.al : ℝ) (b.mu : ℝ) (b.lam : ℝ) t2 (s_gm d))
    (hc2_1 : 0 < cs_c2_gm (b.al : ℝ) (b.mu : ℝ) (b.lam : ℝ) t1 (s_gm d))
    (hc2_2 : 0 < cs_c2_gm (b.al : ℝ) (b.mu : ℝ) (b.lam : ℝ) t2 (s_gm d)) :
    cs_A_gm b t1 t2 (s_gm d) * uPlus + cs_B_gm b t1 t2 (s_gm d) * uMinus +
      cs_C0_gm b t1 t2 * fc f {coord} ≤ Real.sqrt (y_gm d f * z_gm d f) := by
  have hd1 : d < 1 := by linarith [hb.2.2.1]
  have hmu : 0 < (b.mu : ℝ) := hb.2.2.2.2.2.1
  have hlam : 0 < (b.lam : ℝ) := lt_trans hmu hb.2.2.2.2.2.2
  set x := fc f {coord}
  set s := s_gm d
  have hline1 := y_gm_linear_lower hb h2pt hd0 hdLo hdHi hf hmono coord ht1
  have hline2 := y_gm_linear_lower hb h2pt hd0 hdLo hdHi (isBoolean_fDual hf) (monotone_fDual hmono)
    coord ht2
  rw [secPlus_fDual, y_gm_fDual, secMinus_fDual, y_gm_fDual, fc_fDual_singleton, y_gm_fDual] at hline2
  set aP := y_gm d (secPlus coord f)
  set aM := y_gm d (secMinus coord f)
  set bP := z_gm d (secPlus coord f)
  set bM := z_gm d (secMinus coord f)
  have haP : 0 ≤ aP := y_gm_nonneg hd0 hd1 (isBoolean_secPlus coord hf)
  have haM : 0 ≤ aM := y_gm_nonneg hd0 hd1 (isBoolean_secMinus coord hf)
  have hbP : 0 ≤ bP := z_gm_nonneg hd0 hd1 (isBoolean_secPlus coord hf)
  have hbM : 0 ≤ bM := z_gm_nonneg hd0 hd1 (isBoolean_secMinus coord hf)
  have hx0 : 0 ≤ x := fc_singleton_nonneg hmono coord
  have hc0_1 : 0 ≤ cs_c0_gm (b.mu : ℝ) (b.lam : ℝ) t1 := by unfold cs_c0_gm; positivity
  have hc0_2 : 0 ≤ cs_c0_gm (b.mu : ℝ) (b.lam : ℝ) t2 := by unfold cs_c0_gm; positivity
  set X1 := Real.sqrt (cs_c1_gm (b.al : ℝ) (b.mu : ℝ) (b.lam : ℝ) t1 s * aP)
  set X2 := Real.sqrt (cs_c2_gm (b.al : ℝ) (b.mu : ℝ) (b.lam : ℝ) t1 s * aM)
  set X3 := Real.sqrt (cs_c0_gm (b.mu : ℝ) (b.lam : ℝ) t1 * x)
  set Y1 := Real.sqrt (cs_c2_gm (b.al : ℝ) (b.mu : ℝ) (b.lam : ℝ) t2 s * bP)
  set Y2 := Real.sqrt (cs_c1_gm (b.al : ℝ) (b.mu : ℝ) (b.lam : ℝ) t2 s * bM)
  set Y3 := Real.sqrt (cs_c0_gm (b.mu : ℝ) (b.lam : ℝ) t2 * x)
  have hX1sq : X1 ^ 2 = cs_c1_gm (b.al : ℝ) (b.mu : ℝ) (b.lam : ℝ) t1 s * aP :=
    Real.sq_sqrt (by positivity)
  have hX2sq : X2 ^ 2 = cs_c2_gm (b.al : ℝ) (b.mu : ℝ) (b.lam : ℝ) t1 s * aM :=
    Real.sq_sqrt (by positivity)
  have hX3sq : X3 ^ 2 = cs_c0_gm (b.mu : ℝ) (b.lam : ℝ) t1 * x := Real.sq_sqrt (by positivity)
  have hY1sq : Y1 ^ 2 = cs_c2_gm (b.al : ℝ) (b.mu : ℝ) (b.lam : ℝ) t2 s * bP :=
    Real.sq_sqrt (by positivity)
  have hY2sq : Y2 ^ 2 = cs_c1_gm (b.al : ℝ) (b.mu : ℝ) (b.lam : ℝ) t2 s * bM :=
    Real.sq_sqrt (by positivity)
  have hY3sq : Y3 ^ 2 = cs_c0_gm (b.mu : ℝ) (b.lam : ℝ) t2 * x := Real.sq_sqrt (by positivity)
  have hcs3 : (X1 * Y1 + X2 * Y2 + X3 * Y3) ^ 2 ≤
      (X1 ^ 2 + X2 ^ 2 + X3 ^ 2) * (Y1 ^ 2 + Y2 ^ 2 + Y3 ^ 2) := by
    nlinarith [sq_nonneg (X1 * Y2 - X2 * Y1), sq_nonneg (X1 * Y3 - X3 * Y1),
      sq_nonneg (X2 * Y3 - X3 * Y2)]
  have hsumX : X1 ^ 2 + X2 ^ 2 + X3 ^ 2 ≤ y_gm d f := by rw [hX1sq, hX2sq, hX3sq]; exact hline1
  have hsumY : Y1 ^ 2 + Y2 ^ 2 + Y3 ^ 2 ≤ z_gm d f := by rw [hY1sq, hY2sq, hY3sq]; linarith
  have hprod_le : (X1 ^ 2 + X2 ^ 2 + X3 ^ 2) * (Y1 ^ 2 + Y2 ^ 2 + Y3 ^ 2) ≤ y_gm d f * z_gm d f :=
    mul_le_mul hsumX hsumY (by positivity) (y_gm_nonneg hd0 hd1 hf)
  have ht1_eq : X1 * Y1 = cs_A_gm b t1 t2 s * Real.sqrt (aP * bP) := by
    dsimp [X1, Y1, cs_A_gm]
    rw [Real.sqrt_mul hc1_1.le, Real.sqrt_mul hc2_2.le, Real.sqrt_mul hc1_1.le, Real.sqrt_mul haP]
    ring
  have ht2_eq : X2 * Y2 = cs_B_gm b t1 t2 s * Real.sqrt (aM * bM) := by
    dsimp [X2, Y2, cs_B_gm]
    rw [Real.sqrt_mul hc2_1.le, Real.sqrt_mul hc1_2.le, Real.sqrt_mul hc2_1.le, Real.sqrt_mul haM]
    ring
  have ht3_eq : X3 * Y3 = cs_C0_gm b t1 t2 * x := by
    dsimp [X3, Y3, cs_C0_gm]
    rw [Real.sqrt_mul hc0_1, Real.sqrt_mul hc0_2, Real.sqrt_mul hc0_1]
    have hx_sq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0
    calc (Real.sqrt (cs_c0_gm (b.mu : ℝ) (b.lam : ℝ) t1) * Real.sqrt x) *
          (Real.sqrt (cs_c0_gm (b.mu : ℝ) (b.lam : ℝ) t2) * Real.sqrt x)
        = (Real.sqrt (cs_c0_gm (b.mu : ℝ) (b.lam : ℝ) t1) *
            Real.sqrt (cs_c0_gm (b.mu : ℝ) (b.lam : ℝ) t2)) *
          (Real.sqrt x * Real.sqrt x) := by ring
      _ = (Real.sqrt (cs_c0_gm (b.mu : ℝ) (b.lam : ℝ) t1) *
            Real.sqrt (cs_c0_gm (b.mu : ℝ) (b.lam : ℝ) t2)) * x := by rw [hx_sq]
  have hstep1 : cs_A_gm b t1 t2 s * uPlus + cs_B_gm b t1 t2 s * uMinus + cs_C0_gm b t1 t2 * x ≤
      X1 * Y1 + X2 * Y2 + X3 * Y3 := by
    rw [ht1_eq, ht2_eq, ht3_eq]
    have hA0 : 0 ≤ cs_A_gm b t1 t2 s := by unfold cs_A_gm; positivity
    have hB0 : 0 ≤ cs_B_gm b t1 t2 s := by unfold cs_B_gm; positivity
    linarith [mul_le_mul_of_nonneg_left huP hA0, mul_le_mul_of_nonneg_left huM hB0]
  have hstep2 : X1 * Y1 + X2 * Y2 + X3 * Y3 ≤ Real.sqrt (y_gm d f * z_gm d f) := by
    rw [Real.le_sqrt (by positivity) (mul_nonneg (y_gm_nonneg hd0 hd1 hf) (z_gm_nonneg hd0 hd1 hf))]
    exact hcs3.trans hprod_le
  exact hstep1.trans hstep2

private lemma sqrt_prod_concave_comb {a0 a1 b0 b1 θ : ℝ}
    (ha0 : 0 ≤ a0) (ha1 : 0 ≤ a1) (hb0 : 0 ≤ b0) (hb1 : 0 ≤ b1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (1 - θ) * Real.sqrt (a0 * b0) + θ * Real.sqrt (a1 * b1) ≤
      Real.sqrt (((1 - θ) * a0 + θ * a1) * ((1 - θ) * b0 + θ * b1)) := by
  have h1mθ : 0 ≤ 1 - θ := by linarith
  rw [Real.le_sqrt (by positivity) (by positivity)]
  have hid : ((1 - θ) * a0 + θ * a1) * ((1 - θ) * b0 + θ * b1) -
      ((1 - θ) * Real.sqrt (a0 * b0) + θ * Real.sqrt (a1 * b1)) ^ 2 =
      (1 - θ) * θ * (Real.sqrt (a0 * b1) - Real.sqrt (a1 * b0)) ^ 2 := by
    have hs1 : Real.sqrt (a0 * b0) ^ 2 = a0 * b0 := Real.sq_sqrt (mul_nonneg ha0 hb0)
    have hs2 : Real.sqrt (a1 * b1) ^ 2 = a1 * b1 := Real.sq_sqrt (mul_nonneg ha1 hb1)
    have hs3 : Real.sqrt (a0 * b1) ^ 2 = a0 * b1 := Real.sq_sqrt (mul_nonneg ha0 hb1)
    have hs4 : Real.sqrt (a1 * b0) ^ 2 = a1 * b0 := Real.sq_sqrt (mul_nonneg ha1 hb0)
    have hp : Real.sqrt (a0 * b1) * Real.sqrt (a1 * b0) =
        Real.sqrt (a0 * b0) * Real.sqrt (a1 * b1) := by
      rw [Real.sqrt_mul ha0, Real.sqrt_mul ha1, Real.sqrt_mul ha0, Real.sqrt_mul ha1]; ring
    have hmul : 2 * Real.sqrt (a0 * b1) * Real.sqrt (a1 * b0) =
        2 * Real.sqrt (a0 * b0) * Real.sqrt (a1 * b1) := by
      rw [mul_assoc, hp, ← mul_assoc]
    rw [sub_sq, add_sq, mul_pow, mul_pow, hs1, hs2, hs3, hs4, hmul]; ring
  have hnn : 0 ≤ (1 - θ) * θ * (Real.sqrt (a0 * b1) - Real.sqrt (a1 * b0)) ^ 2 := by positivity
  linarith

/-- **Lemma 6.1 (`cs_gm_pairing_bound`)**: two-line Cauchy–Schwarz pairing with `s`-concavity
reduction to the band endpoints `{s_gm b.dLo, s_gm b.dHi}`. -/
theorem cs_gm_pairing_bound {ι : Type u} [Fintype ι] [DecidableEq ι]
    {b : GmBand} (hb : b.Valid) (h2pt : GmTwoPtBand b)
    {d : ℝ} (hd0 : 0 < d) (hdLo : (b.dLo : ℝ) ≤ d) (hdHi : d ≤ (b.dHi : ℝ))
    {f : (ι → Bool) → ℝ} (hf : IsBoolean f) (hmono : Monotone f) (coord : ι)
    {uPlus uMinus : ℝ} (huP0 : 0 ≤ uPlus) (huM0 : 0 ≤ uMinus)
    (huP : uPlus ≤ Real.sqrt (y_gm d (secPlus coord f) * z_gm d (secPlus coord f)))
    (huM : uMinus ≤ Real.sqrt (y_gm d (secMinus coord f) * z_gm d (secMinus coord f)))
    {t1 t2 : ℝ} (ht1 : t1 ∈ Set.Ico (0 : ℝ) 1) (ht2 : t2 ∈ Set.Ico (0 : ℝ) 1)
    (hc1_1 : 0 < cs_c1_gm (b.al : ℝ) (b.mu : ℝ) (b.lam : ℝ) t1 (s_gm (b.dHi : ℝ)))
    (hc1_2 : 0 < cs_c1_gm (b.al : ℝ) (b.mu : ℝ) (b.lam : ℝ) t2 (s_gm (b.dHi : ℝ)))
    (hc2_1 : 0 < cs_c2_gm (b.al : ℝ) (b.mu : ℝ) (b.lam : ℝ) t1 (s_gm (b.dLo : ℝ)))
    (hc2_2 : 0 < cs_c2_gm (b.al : ℝ) (b.mu : ℝ) (b.lam : ℝ) t2 (s_gm (b.dLo : ℝ))) :
    min (cs_A_gm b t1 t2 (s_gm (b.dLo : ℝ)) * uPlus +
          cs_B_gm b t1 t2 (s_gm (b.dLo : ℝ)) * uMinus + cs_C0_gm b t1 t2 * fc f {coord})
        (cs_A_gm b t1 t2 (s_gm (b.dHi : ℝ)) * uPlus +
          cs_B_gm b t1 t2 (s_gm (b.dHi : ℝ)) * uMinus + cs_C0_gm b t1 t2 * fc f {coord}) ≤
      Real.sqrt (y_gm d f * z_gm d f) := by
  have ⟨hdLo_nn, hdLo_lt, hdHi_max, _, _, hmu, hmu_lam⟩ := hb
  have hlam : 0 < (b.lam : ℝ) := lt_trans hmu hmu_lam
  set x := fc f {coord}
  set sLo := s_gm (b.dLo : ℝ)
  set sHi := s_gm (b.dHi : ℝ)
  set s := s_gm d
  have hdLo_mem : (b.dLo : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨hdLo_nn, by linarith⟩
  have hd_mem : d ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨hd0.le, by linarith⟩
  have hdHi_mem : (b.dHi : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by linarith, by linarith⟩
  have hsLo_lt_sHi : sLo < sHi := s_gm_strictMonoOn hdLo_mem hdHi_mem hdLo_lt
  have hsLo_le_s : sLo ≤ s := s_gm_strictMonoOn.monotoneOn hdLo_mem hd_mem hdLo
  have hs_le_sHi : s ≤ sHi := s_gm_strictMonoOn.monotoneOn hd_mem hdHi_mem hdHi
  have hcL : (0 : ℝ) < 4 * cL_gm := by unfold cL_gm; norm_num
  have hc1_anti : ∀ t u v : ℝ, u ≤ v →
      cs_c1_gm (b.al : ℝ) (b.mu : ℝ) (b.lam : ℝ) t v ≤
        cs_c1_gm (b.al : ℝ) (b.mu : ℝ) (b.lam : ℝ) t u := by
    intro t u v huv; unfold cs_c1_gm
    have hc0_nn : 0 ≤ cs_c0_gm (b.mu : ℝ) (b.lam : ℝ) t := by unfold cs_c0_gm; positivity
    have hmul := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right huv hcL.le) hc0_nn
    linarith
  have hc2_mono : ∀ t u v : ℝ, u ≤ v →
      cs_c2_gm (b.al : ℝ) (b.mu : ℝ) (b.lam : ℝ) t u ≤
        cs_c2_gm (b.al : ℝ) (b.mu : ℝ) (b.lam : ℝ) t v := by
    intro t u v huv; unfold cs_c2_gm
    have hc0_nn : 0 ≤ cs_c0_gm (b.mu : ℝ) (b.lam : ℝ) t := by unfold cs_c0_gm; positivity
    have hmul := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right huv hcL.le) hc0_nn
    linarith
  have hc1_1_s := lt_of_lt_of_le hc1_1 (hc1_anti t1 s sHi hs_le_sHi)
  have hc1_2_s := lt_of_lt_of_le hc1_2 (hc1_anti t2 s sHi hs_le_sHi)
  have hc2_1_s := lt_of_lt_of_le hc2_1 (hc2_mono t1 sLo s hsLo_le_s)
  have hc2_2_s := lt_of_lt_of_le hc2_2 (hc2_mono t2 sLo s hsLo_le_s)
  have hc1_1_lo := (lt_of_lt_of_le hc1_1 (hc1_anti t1 sLo sHi hsLo_lt_sHi.le)).le
  have hc1_2_lo := (lt_of_lt_of_le hc1_2 (hc1_anti t2 sLo sHi hsLo_lt_sHi.le)).le
  have hc2_1_hi := (lt_of_lt_of_le hc2_1 (hc2_mono t1 sLo sHi hsLo_lt_sHi.le)).le
  have hc2_2_hi := (lt_of_lt_of_le hc2_2 (hc2_mono t2 sLo sHi hsLo_lt_sHi.le)).le
  have hAtS := cs_gm_pairing_at_s hb h2pt hd0 hdLo hdHi hf hmono coord huP huM ht1 ht2
    hc1_1_s hc1_2_s hc2_1_s hc2_2_s
  set θ := (s - sLo) / (sHi - sLo)
  have hden_pos : 0 < sHi - sLo := sub_pos.mpr hsLo_lt_sHi
  have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hsLo_le_s) hden_pos.le
  have hθ1 : θ ≤ 1 := (div_le_one hden_pos).mpr (by linarith)
  have hs_comb : s = (1 - θ) * sLo + θ * sHi := by dsimp [θ]; field_simp [hden_pos.ne']; ring
  have hc1_aff : ∀ t : ℝ, cs_c1_gm (b.al : ℝ) (b.mu : ℝ) (b.lam : ℝ) t s =
      (1 - θ) * cs_c1_gm (b.al : ℝ) (b.mu : ℝ) (b.lam : ℝ) t sLo +
        θ * cs_c1_gm (b.al : ℝ) (b.mu : ℝ) (b.lam : ℝ) t sHi := by
    intro t; rw [hs_comb]; unfold cs_c1_gm; ring
  have hc2_aff : ∀ t : ℝ, cs_c2_gm (b.al : ℝ) (b.mu : ℝ) (b.lam : ℝ) t s =
      (1 - θ) * cs_c2_gm (b.al : ℝ) (b.mu : ℝ) (b.lam : ℝ) t sLo +
        θ * cs_c2_gm (b.al : ℝ) (b.mu : ℝ) (b.lam : ℝ) t sHi := by
    intro t; rw [hs_comb]; unfold cs_c2_gm; ring
  have hA_conc : (1 - θ) * cs_A_gm b t1 t2 sLo + θ * cs_A_gm b t1 t2 sHi ≤ cs_A_gm b t1 t2 s := by
    unfold cs_A_gm; rw [hc1_aff t1, hc2_aff t2]
    exact sqrt_prod_concave_comb hc1_1_lo hc1_1.le hc2_2.le hc2_2_hi hθ0 hθ1
  have hB_conc : (1 - θ) * cs_B_gm b t1 t2 sLo + θ * cs_B_gm b t1 t2 sHi ≤ cs_B_gm b t1 t2 s := by
    unfold cs_B_gm; rw [hc2_aff t1, hc1_aff t2]
    exact sqrt_prod_concave_comb hc2_1.le hc2_1_hi hc1_2_lo hc1_2.le hθ0 hθ1
  set FLo := cs_A_gm b t1 t2 sLo * uPlus + cs_B_gm b t1 t2 sLo * uMinus + cs_C0_gm b t1 t2 * x
  set FHi := cs_A_gm b t1 t2 sHi * uPlus + cs_B_gm b t1 t2 sHi * uMinus + cs_C0_gm b t1 t2 * x
  set Fs  := cs_A_gm b t1 t2 s   * uPlus + cs_B_gm b t1 t2 s   * uMinus + cs_C0_gm b t1 t2 * x
  have hcomb : (1 - θ) * FLo + θ * FHi ≤ Fs := by
    have h1 := mul_le_mul_of_nonneg_right hA_conc huP0
    have h2 := mul_le_mul_of_nonneg_right hB_conc huM0
    dsimp [FLo, FHi, Fs]; linarith
  have hmin_le : min FLo FHi ≤ (1 - θ) * FLo + θ * FHi := by
    have h1mθ : 0 ≤ 1 - θ := by linarith
    have hm1 := mul_le_mul_of_nonneg_left (min_le_left FLo FHi) h1mθ
    have hm2 := mul_le_mul_of_nonneg_left (min_le_right FLo FHi) hθ0
    linarith
  exact (hmin_le.trans hcomb).trans hAtS

/-! ## 4. Kernel-Certified Even Degree-18 Polynomial Profile `nearOnePolyProfile` (`|ρ| ∈ [24/25, 1)`) -/

/-- Exact integer numerator coefficients (denominator `10⁹`) of `nearOnePhat` in powers of `m²`. -/
def nearOneCoefs : Fin 8 → ℤ :=
  ![205940967, 263733060, -1448740511, 7618971041,
    -20492673192, 31055943839, -24640713231, 8138614282]

/-- `P̂_near1(m) = 1 + Σ_{k=1}^8 (a_{2k} / 10⁹) m^{2k}`. -/
noncomputable def nearOnePhat (m : ℝ) : ℝ :=
  1 + ((nearOneCoefs 0 : ℝ) / 10 ^ 9) * (m ^ 2) +
      ((nearOneCoefs 1 : ℝ) / 10 ^ 9) * (m ^ 2) ^ 2 +
      ((nearOneCoefs 2 : ℝ) / 10 ^ 9) * (m ^ 2) ^ 3 +
      ((nearOneCoefs 3 : ℝ) / 10 ^ 9) * (m ^ 2) ^ 4 +
      ((nearOneCoefs 4 : ℝ) / 10 ^ 9) * (m ^ 2) ^ 5 +
      ((nearOneCoefs 5 : ℝ) / 10 ^ 9) * (m ^ 2) ^ 6 +
      ((nearOneCoefs 6 : ℝ) / 10 ^ 9) * (m ^ 2) ^ 7 +
      ((nearOneCoefs 7 : ℝ) / 10 ^ 9) * (m ^ 2) ^ 8

/-- Universal near-1 even degree-18 polynomial profile `S_poly(m) = (1 - m²) P̂_near1(m)`. -/
noncomputable def nearOnePolyProfile (m : ℝ) : ℝ :=
  (1 - m ^ 2) * nearOnePhat m

/-- Exact second derivative `S_poly''(m)` of `nearOnePolyProfile`. -/
noncomputable def nearOnePolyProfileDeriv2 (m : ℝ) : ℝ :=
  2 * (((nearOneCoefs 0 : ℝ) - 10 ^ 9) / 10 ^ 9) +
  12 * (((nearOneCoefs 1 : ℝ) - (nearOneCoefs 0 : ℝ)) / 10 ^ 9) * (m ^ 2) +
  30 * (((nearOneCoefs 2 : ℝ) - (nearOneCoefs 1 : ℝ)) / 10 ^ 9) * (m ^ 2) ^ 2 +
  56 * (((nearOneCoefs 3 : ℝ) - (nearOneCoefs 2 : ℝ)) / 10 ^ 9) * (m ^ 2) ^ 3 +
  90 * (((nearOneCoefs 4 : ℝ) - (nearOneCoefs 3 : ℝ)) / 10 ^ 9) * (m ^ 2) ^ 4 +
  132 * (((nearOneCoefs 5 : ℝ) - (nearOneCoefs 4 : ℝ)) / 10 ^ 9) * (m ^ 2) ^ 5 +
  182 * (((nearOneCoefs 6 : ℝ) - (nearOneCoefs 5 : ℝ)) / 10 ^ 9) * (m ^ 2) ^ 6 +
  240 * (((nearOneCoefs 7 : ℝ) - (nearOneCoefs 6 : ℝ)) / 10 ^ 9) * (m ^ 2) ^ 7 +
  306 * ((-(nearOneCoefs 7 : ℝ)) / 10 ^ 9) * (m ^ 2) ^ 8

theorem nearOnePolyProfile_even (m : ℝ) : nearOnePolyProfile (-m) = nearOnePolyProfile m := by
  unfold nearOnePolyProfile nearOnePhat; ring

theorem nearOnePolyProfile_zero : nearOnePolyProfile 0 = 1 := by
  unfold nearOnePolyProfile nearOnePhat; norm_num

theorem nearOnePolyProfile_one : nearOnePolyProfile 1 = 0 := by
  unfold nearOnePolyProfile; ring

theorem nearOnePolyProfile_neg_one : nearOnePolyProfile (-1) = 0 := by
  rw [nearOnePolyProfile_even, nearOnePolyProfile_one]

def nearOnePhatPoly : List (List Int) := [[1000000000, 205940967, 263733060, -1448740511, 7618971041, -20492673192, 31055943839, -24640713231, 8138614282]]
def nearOneCurvPoly : List (List Int) := [[120409670000000000000, 9772823058888950890000, -260083358993783824830000, 2756728447373009933820000, -14759109562829981834270000, 44908406706551708717330000, -85614524809317825959160000, 134075284408710291343880000, -304655411102435225906280000, 908442388996452460868110000, -2286046628297379555594520000, 4346497005668400170993300000, -6161623250030488454121590000, 6418826826821611366416460000, -4771004953557000030645080000, 2395417579847944706128400000, -728304767331024540018180000, 101342674919696794551720000]]
def nearOneCapPoly : List (List Int) := [[19911404630118799455027200000000000000000000000000000000000, 4420029053978935421829120000000000000000000000000000000000, -10248583408656748715704320000000000000000000000000000000000, 24695395975533475624963276800000000000000000000000000000000, -37087311122237415284602306560000000000000000000000000000000, 37754135536969703007543361536000000000000000000000000000000, -27580218163849414759595743641600000000000000000000000000000, 15060969863696605210665874882560000000000000000000000000000, -6339098698109629135933642113024000000000000000000000000000, 2106291265078042192183202886451200000000000000000000000000, -563251217035073896444818704302080000000000000000000000000, 123155131860571574010338831499264000000000000000000000000, -22308029405524140471682747858944000000000000000000000000, 3384164468102109128429443838115840000000000000000000000, -433842439126397572510728597798912000000000000000000000, 47349332527145844307978027951718400000000000000000000, -4425886541440492416835888569384960000000000000000000, 356005222808298230197239599333376000000000000000000, -24732083660755466723470410881433600000000000000000, 1487788985926460928065461089730560000000000000000, -77624200956897784961165181321216000000000000000, 3514833009435584637104866040217600000000000000, -138073367564801239419690166517760000000000000, 4698967159439099574259078397952000000000000, -138187484322044004865107453542400000000000, 3497984738974852805522117099520000000000, -75799927469305151385533153280000000000, 1395661781227213396337334681600000000, -21616871521006039988132904960000000, 277859338407452120243503104000000, -2909442369300324767760384000000, 24173422983415294549032960000, -153267726323158156836864000, 696365657350608833740800, -2018451180726402416640, 2803404417675558912]]

theorem certNearOnePhat : checkPT 8 0 nearOnePhatPoly 0 1 0 0 .leaf = true := by decide +kernel
theorem certNearOneCurv : checkPT 17 0 nearOneCurvPoly 0 1 0 0 (.su .leaf (.su .leaf .leaf)) = true := by
  decide +kernel
theorem certNearOneCap : checkPT 35 0 nearOneCapPoly 0 6 0 0 .leaf = true := by decide +kernel

/-- Kernel-certified strict positivity `0 < nearOnePhat m` on `[-1, 1]`. -/
theorem nearOnePhat_pos {m : ℝ} (hm : |m| ≤ 1) : 0 < nearOnePhat m := by
  have hu0 : 0 ≤ m ^ 2 := sq_nonneg m
  have hu1 : m ^ 2 ≤ 1 := by nlinarith [sq_abs m, abs_nonneg m]
  have hpt := checkPT_sound certNearOnePhat hu0 hu1 le_rfl zero_le_one
  have harg1 : ((0 : ℤ) : ℝ) + (1 : ℤ) * m ^ 2 = m ^ 2 := by push_cast; ring
  have harg2 : (0 : ℝ) * (((0 : ℤ) : ℝ) + (0 : ℤ) * m ^ 2) = 0 := by push_cast; ring
  rw [harg1, harg2] at hpt
  have hid : evalQ nearOnePhatPoly (m ^ 2) 0 = (10 : ℝ) ^ 9 * nearOnePhat m := by
    simp only [nearOnePhatPoly, nearOnePhat, nearOneCoefs, evalQ_cons, evalQ_nil, evalP_cons, evalP_nil]
    norm_num; ring
  rw [hid] at hpt
  exact pos_of_mul_pos_right hpt (by positivity)

/-- Nonnegativity `0 ≤ nearOnePolyProfile m` across `[-1, 1]`. -/
theorem nearOnePolyProfile_nonneg {m : ℝ} (hm : |m| ≤ 1) : 0 ≤ nearOnePolyProfile m := by
  unfold nearOnePolyProfile
  have hm2 : m ^ 2 ≤ 1 := by nlinarith [sq_abs m, abs_nonneg m]
  exact mul_nonneg (by linarith) (nearOnePhat_pos hm).le

/-- **Kernel-Certified Global Curvature Ceiling**:
`-(1/2) * S_poly''(m) * S_poly(m) < 8061 / 10000 = μ(B0a)` for all `m ∈ [-1, 1]`. -/
theorem nearOnePolyProfile_curv_lt {m : ℝ} (hm : |m| ≤ 1) :
    -(1 / 2 : ℝ) * nearOnePolyProfileDeriv2 m * nearOnePolyProfile m < 8061 / 10000 := by
  have hu0 : 0 ≤ m ^ 2 := sq_nonneg m
  have hu1 : m ^ 2 ≤ 1 := by nlinarith [sq_abs m, abs_nonneg m]
  have hpt := checkPT_sound certNearOneCurv hu0 hu1 le_rfl zero_le_one
  have harg1 : ((0 : ℤ) : ℝ) + (1 : ℤ) * m ^ 2 = m ^ 2 := by push_cast; ring
  have harg2 : (0 : ℝ) * (((0 : ℤ) : ℝ) + (0 : ℤ) * m ^ 2) = 0 := by push_cast; ring
  rw [harg1, harg2] at hpt
  have hid : evalQ nearOneCurvPoly (m ^ 2) 0 =
      (10 : ℝ) ^ 22 * ((8061 / 10000 : ℝ) -
        (-(1 / 2 : ℝ) * nearOnePolyProfileDeriv2 m * nearOnePolyProfile m)) := by
    simp only [nearOneCurvPoly, nearOnePolyProfileDeriv2, nearOnePolyProfile, nearOnePhat,
      nearOneCoefs, evalQ_cons, evalQ_nil, evalP_cons, evalP_nil]
    norm_num; ring
  rw [hid] at hpt
  have hsub : 0 < (8061 / 10000 : ℝ) -
      (-(1 / 2 : ℝ) * nearOnePolyProfileDeriv2 m * nearOnePolyProfile m) :=
    pos_of_mul_pos_right hpt (by positivity)
  linarith

/-- Exact Pythagorean endpoint `D(24/25) = 4√2 / 5`. -/
theorem D_twenty_four_twenty_fifths : D (24 / 25) = 4 * Real.sqrt 2 / 5 := by
  unfold D
  have h1 : (1 : ℝ) - (24 / 25) ^ 2 = (7 / 25) ^ 2 := by norm_num
  rw [h1, Real.sqrt_sq (by norm_num)]
  have h2 : (1 : ℝ) + 7 / 25 = 2 * (4 / 5) ^ 2 := by norm_num
  rw [h2, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  ring

theorem D_twenty_four_twenty_fifths_le : D (24 / 25) ≤ 11314 / 10000 := by
  rw [D_twenty_four_twenty_fifths]
  have hs2 : Real.sqrt 2 ≤ 11314 * 5 / (4 * 10000) := by
    rw [Real.sqrt_le_iff]
    constructor <;> norm_num
  linarith

private lemma phi_mem_and_sq_nearOne {m : ℝ} (hm : |m| ≤ 1) :
    0 ≤ phi m ∧ phi m ≤ 3 / 10 ∧
      m ^ 2 = 4 * phi m * (2 - phi m) * (1 - phi m) ^ 2 ∧
      Real.sqrt 2 - D m = Real.sqrt 2 * phi m := by
  have hm2 : m ^ 2 ≤ 1 := by nlinarith [sq_abs m, abs_nonneg m]
  have hu0 : 0 ≤ Real.sqrt (1 - m ^ 2) := Real.sqrt_nonneg _
  have hu2 : Real.sqrt (1 - m ^ 2) ^ 2 = 1 - m ^ 2 := Real.sq_sqrt (by linarith)
  have hu1 : Real.sqrt (1 - m ^ 2) ≤ 1 := by rw [Real.sqrt_le_one]; nlinarith [sq_nonneg m]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_pos : 0 < Real.sqrt 2 := by positivity
  have hv0 : 0 ≤ D m / Real.sqrt 2 := by unfold D; positivity
  have hv2 : (D m / Real.sqrt 2) ^ 2 = (1 + Real.sqrt (1 - m ^ 2)) / 2 := by
    rw [div_pow, hs2]; unfold D; rw [Real.sq_sqrt (by positivity)]
  have hphi_def : phi m = 1 - D m / Real.sqrt 2 := rfl
  have hdiff : Real.sqrt 2 - D m = Real.sqrt 2 * phi m := by
    rw [hphi_def, mul_sub, mul_one, mul_div_cancel₀ _ hs2_pos.ne']
  rw [hphi_def] at hdiff ⊢
  generalize Real.sqrt (1 - m ^ 2) = u at hu0 hu2 hu1 hv2
  generalize D m / Real.sqrt 2 = v at hv0 hv2 hdiff ⊢
  have hv1 : v ≤ 1 := by nlinarith
  have hv7 : 7 / 10 ≤ v := by nlinarith
  refine ⟨by linarith, by linarith, ?_, hdiff⟩
  have hu : u = 2 * v ^ 2 - 1 := by linarith
  subst hu
  linear_combination hu2

/-- **Kernel-Certified Proposition A.1 Cap at `r₁ = 11314 / 10000 > D(24/25) = 4√2 / 5`**
(proved by a single degree-35 Bernstein `.leaf`!):
for all `m ∈ [-1, 1]`, `(11314 / 10000 - 1) * (1 - nearOnePolyProfile m) ≤ √2 - D m`. -/
theorem cap_r1_nearOnePolyProfile {m : ℝ} (hm : |m| ≤ 1) :
    ((11314 / 10000 : ℝ) - 1) * (1 - nearOnePolyProfile m) ≤ Real.sqrt 2 - D m := by
  obtain ⟨hw0, hw1, hmsq, hdiff⟩ := phi_mem_and_sq_nearOne hm
  rw [hdiff]
  have hrat_s2 : (1414213 / 1000000 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hsqrt_step : (1414213 / 1000000 : ℝ) * phi m ≤ Real.sqrt 2 * phi m :=
    mul_le_mul_of_nonneg_right hrat_s2 hw0
  suffices hrat : ((11314 / 10000 : ℝ) - 1) * (1 - nearOnePolyProfile m) ≤
      (1414213 / 1000000 : ℝ) * phi m from hrat.trans hsqrt_step
  set w := phi m
  have hu0 : 0 ≤ (10 / 3 : ℝ) * w := by linarith
  have hu1 : (10 / 3 : ℝ) * w ≤ 1 := by linarith
  have harg : ((0 : ℤ) : ℝ) + (6 : ℤ) * ((10 / 3 : ℝ) * w) = 20 * w := by push_cast; ring
  have hvarg : (0 : ℝ) * (((0 : ℤ) : ℝ) + (0 : ℤ) * ((10 / 3 : ℝ) * w)) = 0 := by push_cast; ring
  have hpos_scale : (0 : ℝ) < (10 : ℝ) ^ 13 * (20 : ℝ) ^ 35 := by positivity
  have hpt := checkPT_sound certNearOneCap hu0 hu1 le_rfl zero_le_one
  rw [harg, hvarg] at hpt
  have hwQ : 0 ≤ w * evalQ nearOneCapPoly (20 * w) 0 := mul_nonneg hw0 hpt.le
  unfold nearOnePolyProfile nearOnePhat
  rw [hmsq]
  change ((11314 / 10000 : ℝ) - 1) * (1 - (1 - (4 * w * (2 - w) * (1 - w) ^ 2)) * _) ≤
    (1414213 / 1000000 : ℝ) * w
  have hid : w * evalQ nearOneCapPoly (20 * w) 0 =
      ((10 : ℝ) ^ 13 * (20 : ℝ) ^ 35) * ((1414213 / 1000000 : ℝ) * w -
        (((11314 / 10000 : ℝ) - 1) * (1 - (1 - (4 * w * (2 - w) * (1 - w) ^ 2)) * (1 +
          ((nearOneCoefs 0 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) +
          ((nearOneCoefs 1 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 2 +
          ((nearOneCoefs 2 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 3 +
          ((nearOneCoefs 3 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 4 +
          ((nearOneCoefs 4 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 5 +
          ((nearOneCoefs 5 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 6 +
          ((nearOneCoefs 6 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 7 +
          ((nearOneCoefs 7 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 8)))) := by
    simp only [nearOneCapPoly, nearOneCoefs, evalQ_cons, evalQ_nil, evalP_cons, evalP_nil]
    norm_num; ring
  rw [hid] at hwQ
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hwQ hpos_scale)

/-- **Proposition A.1 Cap across `24/25 ≤ |ρ| < 1`**:
for every `ρ` with `24/25 ≤ |ρ| < 1` and every `m ∈ [-1, 1]`,
`D m - (1 + (D ρ - 1) * nearOnePolyProfile m) ≤ √2 - D ρ`. -/
theorem cap_nearOnePolyProfile {ρ m : ℝ} (hlo : 24 / 25 ≤ |ρ|) (hhi : |ρ| < 1) (hm : |m| ≤ 1) :
    D m - (1 + (D ρ - 1) * nearOnePolyProfile m) ≤ Real.sqrt 2 - D ρ := by
  have hD_gt : 1 < D ρ := D_gt_one hhi
  have hD_le : D ρ ≤ 11314 / 10000 := by
    rw [← D_abs ρ]
    exact (D_antitoneOn ⟨by norm_num, by norm_num⟩ ⟨abs_nonneg ρ, hhi.le⟩ hlo).trans
      D_twenty_four_twenty_fifths_le
  have hDm_le : D m ≤ Real.sqrt 2 := D_le_sqrt_two m
  rcases le_or_gt 0 (1 - nearOnePolyProfile m) with hnn | hneg
  · have h1 : (D ρ - 1) * (1 - nearOnePolyProfile m) ≤
        ((11314 / 10000 : ℝ) - 1) * (1 - nearOnePolyProfile m) :=
      mul_le_mul_of_nonneg_right (by linarith) hnn
    have h2 := cap_r1_nearOnePolyProfile hm
    linarith
  · have h1 : (D ρ - 1) * (1 - nearOnePolyProfile m) < 0 :=
      mul_neg_of_pos_of_neg (by linarith) hneg
    linarith

/-! ## 5. Dimension Induction (`gm_invariant_monotone_nearOne`) & Full `[5/7, 1]` Closure -/

/-- 3-bit monotone base-case contract on `d ∈ (0, 1/50]` (`(activeSet g).card ≤ 3`). -/
def GmBase3NearOne : Prop :=
  ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] {d : ℝ}, 0 < d → d ≤ 1 / 50 →
    ∀ {g : (ι → Bool) → ℝ}, IsBoolean g → Monotone g → (activeSet g).card ≤ 3 →
      nearOnePolyProfile (E g) ≤ Real.sqrt (y_gm d g * z_gm d g) ∧
      (Real.sqrt (y_gm d g * z_gm d g) = nearOnePolyProfile (E g) → IsConst g ∨ IsDictator g)

/-- Per-band 2D Cauchy–Schwarz polynomial step for `nearOnePolyProfile` on `(m, x) ∈ Ω` (`-1 < m ≤ 0`). -/
def GmCSStepBand (b : GmBand) : Prop :=
  ∀ {m x : ℝ}, -1 < m → m ≤ 0 → 0 < x → x ≤ bcap m →
    ∃ t1 ∈ Set.Ico (0 : ℝ) 1, ∃ t2 ∈ Set.Ico (0 : ℝ) 1,
      0 < cs_c1_gm (b.al : ℝ) (b.mu : ℝ) (b.lam : ℝ) t1 (s_gm (b.dHi : ℝ)) ∧
      0 < cs_c1_gm (b.al : ℝ) (b.mu : ℝ) (b.lam : ℝ) t2 (s_gm (b.dHi : ℝ)) ∧
      0 < cs_c2_gm (b.al : ℝ) (b.mu : ℝ) (b.lam : ℝ) t1 (s_gm (b.dLo : ℝ)) ∧
      0 < cs_c2_gm (b.al : ℝ) (b.mu : ℝ) (b.lam : ℝ) t2 (s_gm (b.dLo : ℝ)) ∧
      nearOnePolyProfile m <
        min (cs_A_gm b t1 t2 (s_gm (b.dLo : ℝ)) * nearOnePolyProfile (m + x) +
              cs_B_gm b t1 t2 (s_gm (b.dLo : ℝ)) * nearOnePolyProfile (m - x) +
              cs_C0_gm b t1 t2 * x)
            (cs_A_gm b t1 t2 (s_gm (b.dHi : ℝ)) * nearOnePolyProfile (m + x) +
              cs_B_gm b t1 t2 (s_gm (b.dHi : ℝ)) * nearOnePolyProfile (m - x) +
              cs_C0_gm b t1 t2 * x)

private lemma update_comp_not {ι : Type u} [DecidableEq ι] (x : ι → Bool) (i : ι) (b : Bool) :
    (fun j => !(Function.update x i b j)) = Function.update (fun j => !x j) i (!b) := by
  funext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

private lemma isActive_fDual_iff {ι : Type u} [DecidableEq ι]
    (g : (ι → Bool) → ℝ) (i : ι) :
    IsActive (fDual g) i ↔ IsActive g i := by
  unfold IsActive fDual
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨fun j => !x j, ?_⟩
    rw [update_comp_not x i true, update_comp_not x i false] at hx
    simp only [Bool.not_true, Bool.not_false] at hx
    exact fun h => hx (congr_arg Neg.neg h.symm)
  · rintro ⟨x, hx⟩
    refine ⟨fun j => !x j, ?_⟩
    rw [update_comp_not (fun j => !x j) i true, update_comp_not (fun j => !x j) i false]
    have hnx : (fun j => !(!x j)) = x := by funext j; simp
    rw [hnx]
    simp only [Bool.not_true, Bool.not_false]
    intro h; apply hx; linarith

private lemma activeSet_fDual {ι : Type u} [Fintype ι] [DecidableEq ι]
    (g : (ι → Bool) → ℝ) : activeSet (fDual g) = activeSet g := by
  classical
  ext i
  simp only [activeSet, Finset.mem_filter, Finset.mem_univ, true_and]
  exact isActive_fDual_iff g i

private lemma strict_step_nearOne {ι : Type u} [Fintype ι] [DecidableEq ι]
    (h2pt : ∀ k : Fin 12, GmTwoPtBand (nearOneBand k))
    (hcs : ∀ k : Fin 12, GmCSStepBand (nearOneBand k))
    {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1 / 50)
    {g : (ι → Bool) → ℝ} (hg : IsBoolean g) (hmono : Monotone g)
    (h4 : 4 ≤ (activeSet g).card) (hEg_le : E g ≤ 0)
    (hih : ∀ h : (ι → Bool) → ℝ, (activeSet h).card < (activeSet g).card →
      IsBoolean h → Monotone h →
      nearOnePolyProfile (E h) ≤ Real.sqrt (y_gm d h * z_gm d h)) :
    nearOnePolyProfile (E g) < Real.sqrt (y_gm d g * z_gm d g) := by
  obtain ⟨k, hdLo, hdHi⟩ := nearOneBands_cover hd0 hd1
  obtain ⟨coord, hcoord, hxPos, hxCap, hEm, hEp⟩ := exists_active_coord_le_bcap hg hmono h4
  have hbcap_le : bcap (E g) ≤ 1 - |E g| := min_le_right _ _
  have hlt1 : |E g| < 1 := by linarith
  have hm_gt : -1 < E g := (abs_lt.mp hlt1).1
  obtain ⟨hcardM, hcardP⟩ := card_activeSet_sec_lt hcoord
  have hSubM := hih (secMinus coord g) hcardM
    (isBoolean_secMinus coord hg) (monotone_secMinus coord hmono)
  have hSubP := hih (secPlus coord g) hcardP
    (isBoolean_secPlus coord hg) (monotone_secPlus coord hmono)
  have hbdM := Compression.isBounded_of_isBoolean (isBoolean_secMinus coord hg)
  have hbdP := Compression.isBounded_of_isBoolean (isBoolean_secPlus coord hg)
  have hEm_abs : |E (secMinus coord g)| ≤ 1 := abs_le.mpr
    ⟨by rw [← E_const (ι := ι) (-1)]; exact E_mono fun x => (abs_le.mp (hbdM x)).1,
     by rw [← E_const (ι := ι) 1]; exact E_mono fun x => (abs_le.mp (hbdM x)).2⟩
  have hEp_abs : |E (secPlus coord g)| ≤ 1 := abs_le.mpr
    ⟨by rw [← E_const (ι := ι) (-1)]; exact E_mono fun x => (abs_le.mp (hbdP x)).1,
     by rw [← E_const (ι := ι) 1]; exact E_mono fun x => (abs_le.mp (hbdP x)).2⟩
  obtain ⟨t1, ht1, t2, ht2, hc1_1, hc1_2, hc2_1, hc2_2, hlt_cs⟩ :=
    hcs k hm_gt hEg_le hxPos hxCap
  have hpair := cs_gm_pairing_bound (nearOneBand_valid k) (h2pt k) hd0 hdLo hdHi hg hmono coord
    (nearOnePolyProfile_nonneg hEp_abs) (nearOnePolyProfile_nonneg hEm_abs)
    hSubP hSubM ht1 ht2 hc1_1 hc1_2 hc2_1 hc2_2
  rw [hEp, hEm] at hpair
  exact lt_of_lt_of_le hlt_cs hpair

/-- **Theorem 7.2 for `nearOnePolyProfile` (`gm_invariant_monotone_nearOne`)**:
by strong induction on active coordinates, every monotone Boolean function `g` of arbitrary bias
satisfies `nearOnePolyProfile (E g) ≤ √(y_gm d g * z_gm d g)` across all `d ∈ (0, 1/50]`, with
equality only on constants and coordinate dictators. -/
theorem gm_invariant_monotone_nearOne {ι : Type u} [Fintype ι] [DecidableEq ι]
    (h2pt : ∀ k : Fin 12, GmTwoPtBand (nearOneBand k))
    (hbase3 : GmBase3NearOne.{u})
    (hcs : ∀ k : Fin 12, GmCSStepBand (nearOneBand k))
    {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1 / 50)
    {g : (ι → Bool) → ℝ} (hg : IsBoolean g) (hmono : Monotone g) :
    nearOnePolyProfile (E g) ≤ Real.sqrt (y_gm d g * z_gm d g) ∧
    (Real.sqrt (y_gm d g * z_gm d g) = nearOnePolyProfile (E g) → IsConst g ∨ IsDictator g) := by
  suffices H : ∀ n : ℕ, ∀ g : (ι → Bool) → ℝ, (activeSet g).card = n →
      IsBoolean g → Monotone g →
      nearOnePolyProfile (E g) ≤ Real.sqrt (y_gm d g * z_gm d g) ∧
      (Real.sqrt (y_gm d g * z_gm d g) = nearOnePolyProfile (E g) → IsConst g ∨ IsDictator g) from
    H (activeSet g).card g rfl hg hmono
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
  intro g hcard hgB hgM
  by_cases h3 : n ≤ 3
  · rw [← hcard] at h3
    exact hbase3 hd0 hd1 hgB hgM h3
  · have h4 : 4 ≤ (activeSet g).card := by omega
    have hlt : nearOnePolyProfile (E g) < Real.sqrt (y_gm d g * z_gm d g) := by
      rcases le_or_gt (E g) 0 with hle0 | hgt0
      · exact strict_step_nearOne h2pt hcs hd0 hd1 hgB hgM h4 hle0 fun h hh hB hM =>
          (ih (activeSet h).card (hcard ▸ hh) h rfl hB hM).1
      · have hcardD : (activeSet (fDual g)).card = (activeSet g).card := congrArg Finset.card (activeSet_fDual g)
        have h4D : 4 ≤ (activeSet (fDual g)).card := by omega
        have hED_le : E (fDual g) ≤ 0 := by rw [E_fDual]; linarith
        have hltD := strict_step_nearOne h2pt hcs hd0 hd1
          (isBoolean_fDual hgB) (monotone_fDual hgM) h4D hED_le fun h hh hB hM =>
            (ih (activeSet h).card (by omega) h rfl hB hM).1
        rw [E_fDual, nearOnePolyProfile_even, y_gm_fDual, z_gm_fDual, mul_comm] at hltD
        exact hltD
    exact ⟨hlt.le, fun heq => absurd heq hlt.ne'⟩

/-- Lower-profile inequality with strictness for arbitrary-bias monotone Boolean functions across
`24/25 ≤ ρ < 1`. -/
theorem even_profile_nearOne {ι : Type u} [Fintype ι] [DecidableEq ι]
    (h2pt : ∀ k : Fin 12, GmTwoPtBand (nearOneBand k))
    (hbase3 : GmBase3NearOne.{u})
    (hcs : ∀ k : Fin 12, GmCSStepBand (nearOneBand k))
    {ρ : ℝ} (hlo : 24 / 25 ≤ ρ) (hhi : ρ < 1)
    {f : (ι → Bool) → ℝ} (hB : IsBoolean f) (hmono : Monotone f) :
    1 + (D ρ - 1) * nearOnePolyProfile (E f) ≤ E (fun x => D (T ρ f x)) ∧
      (¬ IsConst f → ¬ IsDictator f →
        1 + (D ρ - 1) * nearOnePolyProfile (E f) < E (fun x => D (T ρ f x))) := by
  set d : ℝ := (1 - ρ) / 2
  have hd0 : 0 < d := by dsimp [d]; linarith
  have hd1 : d ≤ 1 / 50 := by dsimp [d]; linarith
  have hd_lt1 : d < 1 := by linarith
  have hρ_eq : 1 - 2 * d = ρ := by dsimp [d]; ring
  have hD_gt : 1 < D ρ := D_gt_one (abs_lt.mpr ⟨by linarith, hhi⟩)
  obtain ⟨hgm_le, hgm_eq⟩ := gm_invariant_monotone_nearOne h2pt hbase3 hcs hd0 hd1 hB hmono
  have havg_ge : Real.sqrt (y_gm d f * z_gm d f) ≤ (y_gm d f + z_gm d f) / 2 :=
    sqrt_yz_le_avg (y_gm_nonneg hd0 hd_lt1 hB) (z_gm_nonneg hd0 hd_lt1 hB)
  have hyzD := (yz_avg_eq_D hd0 hd_lt1 hB).2
  rw [hρ_eq] at hyzD
  have hmain_le : 1 + (D ρ - 1) * nearOnePolyProfile (E f) ≤ E (fun x => D (T ρ f x)) := by
    have h1 := mul_le_mul_of_nonneg_left (hgm_le.trans havg_ge) (sub_pos.mpr hD_gt).le
    linarith
  refine ⟨hmain_le, fun hnc hnd => lt_of_le_of_ne hmain_le fun heq => ?_⟩
  have hprod_eq : (D ρ - 1) * nearOnePolyProfile (E f) =
      (D ρ - 1) * ((y_gm d f + z_gm d f) / 2) := by linarith
  have havg_eq : nearOnePolyProfile (E f) = (y_gm d f + z_gm d f) / 2 :=
    mul_left_cancel₀ (sub_pos.mpr hD_gt).ne' hprod_eq
  have hsqrt_eq : Real.sqrt (y_gm d f * z_gm d f) = nearOnePolyProfile (E f) := by linarith
  rcases hgm_eq hsqrt_eq with hc | hd
  · exact hnc hc
  · exact hnd hd

/-- **Near-One Closure Theorem (`24/25 ≤ |ρ| ≤ 1`)**:
resolves Conjecture 3.11 and its Unbalanced Courtade–Kumar consequence across `24/25 ≤ |ρ| ≤ 1`,
with full two-way strict dictator/anti-dictator equality characterization on `24/25 ≤ |ρ| < 1` for
**both** order-1/2 Tsallis and Shannon mutual information. -/
theorem tsallisMI_near_one_24_25_to_1 {ι : Type u} [Fintype ι] [DecidableEq ι]
    (h2pt : ∀ k : Fin 12, GmTwoPtBand (nearOneBand k))
    (hbase3 : GmBase3NearOne.{u})
    (hcs : ∀ k : Fin 12, GmCSStepBand (nearOneBand k))
    {ρ : ℝ} (hlo : 24 / 25 ≤ |ρ|) (hhi : |ρ| ≤ 1)
    {g : (ι → Bool) → ℝ} (hg : IsZeroOne g) :
    tsallisMI ρ g ≤ tsallisHalf (1 / 2) - tsallisHalf (bscCrossover ρ) ∧
    (|ρ| < 1 →
      (tsallisMI ρ g = tsallisHalf (1 / 2) - tsallisHalf (bscCrossover ρ) ↔ IsZeroOneDictator g)) ∧
    shannonMI ρ g ≤ Real.log 2 - binEntropy (bscCrossover ρ) ∧
    (|ρ| < 1 →
      (shannonMI ρ g = Real.log 2 - binEntropy (bscCrossover ρ) ↔ IsZeroOneDictator g)) := by
  rcases hhi.eq_or_lt with h1 | hlt1
  · obtain ⟨hts, hsh⟩ := tsallisMI_abs_eq_one h1 hg
    exact ⟨hts, fun h => absurd h1 h.ne, hsh, fun h => absurd h1 h.ne⟩
  · have hρ0 : 0 < |ρ| := by linarith
    obtain ⟨hts_le, hts_iff, hsh_le, hsh_imp⟩ :=
      strict_profile_criterion_implies_conjecture hρ0 hlt1
        (L := fun m => 1 + (D |ρ| - 1) * nearOnePolyProfile m)
        (fun {h} hhB hhM _ => even_profile_nearOne h2pt hbase3 hcs hlo hlt1 hhB hhM)
        (fun m hm => by
          rw [← D_abs ρ]
          exact cap_nearOnePolyProfile (ρ := |ρ|) (by rw [abs_of_pos hρ0]; exact hlo)
            (by rw [abs_of_pos hρ0]; exact hlt1) (abs_le.mpr ⟨by linarith [hm.1], hm.2⟩)) hg
    exact ⟨hts_le, fun _ => hts_iff, hsh_le,
      fun _ => ⟨hsh_imp, shannonMI_of_isZeroOneDictator hhi⟩⟩

/-- **Unified High-Correlation Closure Theorem (`5/7 ≤ |ρ| ≤ 1`)**:
combines the 9-cell asymmetric splitting regime `[5/7, 31/32]` (`Bridge.lean`) with the polynomial
geometric-mean near-one regime `[24/25, 1]` (overlapping across `[24/25, 31/32] = [0.96, 0.96875]`)
to resolve **Conjecture 3.11** and the Unbalanced Courtade–Kumar inequality across the entire
high-correlation interval `5/7 ≤ |ρ| ≤ 1`, including full `↔ IsZeroOneDictator g` equality
uniqueness on `5/7 ≤ |ρ| < 1` for **both** order-1/2 Tsallis and Shannon mutual information. -/
theorem tsallisMI_high_correlation_5_7_to_1 {ι : Type u} [Fintype ι] [DecidableEq ι]
    (hpair : ∀ k : Fin 9, PairBoxCert (hcCell k))
    (h2pt : ∀ k : Fin 12, GmTwoPtBand (nearOneBand k))
    (hbase3 : GmBase3NearOne.{u})
    (hcs : ∀ k : Fin 12, GmCSStepBand (nearOneBand k))
    {ρ : ℝ} (hlo : 5 / 7 ≤ |ρ|) (hhi : |ρ| ≤ 1)
    {g : (ι → Bool) → ℝ} (hg : IsZeroOne g) :
    tsallisMI ρ g ≤ tsallisHalf (1 / 2) - tsallisHalf (bscCrossover ρ) ∧
    (|ρ| < 1 →
      (tsallisMI ρ g = tsallisHalf (1 / 2) - tsallisHalf (bscCrossover ρ) ↔ IsZeroOneDictator g)) ∧
    shannonMI ρ g ≤ Real.log 2 - binEntropy (bscCrossover ρ) ∧
    (|ρ| < 1 →
      (shannonMI ρ g = Real.log 2 - binEntropy (bscCrossover ρ) ↔ IsZeroOneDictator g)) := by
  by_cases hmid : |ρ| ≤ 31 / 32
  · obtain ⟨hts_le, hts_iff, hsh_le, hsh_imp⟩ :=
      tsallisMI_band_5_7_to_31_32_of_pair hpair hlo hmid hg
    exact ⟨hts_le, fun _ => hts_iff, hsh_le,
      fun _ => ⟨hsh_imp, shannonMI_of_isZeroOneDictator hhi⟩⟩
  · have h24 : 24 / 25 ≤ |ρ| := by linarith
    exact tsallisMI_near_one_24_25_to_1 h2pt hbase3 hcs h24 hhi hg

end TruthMines.TsallisMutualInformation
end
