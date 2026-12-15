module

public import TruthMines.TwinPrimeParityBarrier.ConcreteDyadicHyperbolaTiling

/-!
# Type-I Zero-$\tau$-Loss Coefficient Bounds, $E_0 < z$ Smoothness Collapse, and Sub-Bombieri–Vinogradov Discharge

This module establishes three unconditional structural results on the Type-I and Regime-I sides
of the exact six-term Vaughan–Hyperbola decomposition:

1. **Exact $E_0 < z$ Smoothness Collapse on Regime I
   (`smoothShortOddModuli_eq_filter_squarefree_of_lt`,
   `oddSieveWeight_smoothShortOddModuli_eq_filter_squarefree_of_lt`,
   `eventually_R_scale_lt_quarterRough`)**:
   Whenever $E_0 < z$ (which holds for all large $N$ whenever $\theta_E < 27 / 100$), every prime
   divisor $p \mid e \le E_0$ automatically satisfies $p \le e \le E_0 < z$, so
   `smoothShortOddModuli z E₀ = (shortOddModuli E₀).filter Squarefree` identically.
2. **Sharp Zero-$\tau(d)$-Loss Unified Type-I Coefficient Bounds
   (`abs_vaughanUnifiedTypeIConst_le_one`, `abs_vaughanTypeICoeff_le_log`,
   `abs_vaughanUnifiedTypeILog_le_two_mul_log`, `abs_vaughanUnifiedTypeI_weight_le_nine`,
   `abs_vaughanTypeIOddSmoothSum_le_nine_mul_unweighted_ap`)**:
   Using $\sum_{b \mid d} \Lambda(b) = \log d$, proves $|vaughanTypeICoeff\; U_0\; V_0\; d| \le \log d$
   with **zero $\tau(d)$ loss**, so whenever $U_0 V_0 \le D^4$ ($2 \le D$), the combined Abel
   progression weight $|c_{\mathrm{const}}(d)| + |c_{\mathrm{log}}(d)| / \log D$ is bounded
   uniformly by the absolute constant **`9`**.
3. **Sub-Bombieri–Vinogradov Window `(θ_E, θ_{U₀}, θ_{V₀}, β) = (10/100, 14/100, 14/100, 27/100)`
   & Level-$X^{1/3}$ 1-Point Bombieri–Vinogradov Discharge of `vaughanTypeIOddSmoothSum`
   (`subBVCutoff`, `jointSubBVWindow_10_14_27`, `subBVCutoff_mul_cubed_le_quotient`,
   `vaughanTypeIOddSmoothSum_eventually_lt_of_levelThird_liouville_bv`)**:
   At `subBVCutoff N = 2^{⌊0.14 log₂ N⌋}`, $2 \theta_{U_0} = 28/100 > 27/100$ and
   $\theta_{U_0} - \theta_E = 4/100 > 0$ hold while $(U_0 V_0)^3 \le (N + 2) / e$ holds for **every**
   $N \ge 1$ and every $e \le R\_scale (10/100) N$, discharging `vaughanTypeIOddSmoothSum` to
   $< \varepsilon_0 \cdot \mathrm{twinSieveScale}\ C_2\ N$ from level-$X^{1/3}$ 1-point
   Bombieri–Vinogradov for `liouvilleSign`.
-/

@[expose] public section

namespace TruthMines.TwinPrimeParityBarrier

open scoped BigOperators ArithmeticFunction

/-! ### Part 1: Exact `E₀ < z` Smoothness Collapse on Regime-I Short Moduli -/

/-- Whenever `E₀ < z`, every prime divisor of `e ∈ Icc 1 E₀` satisfies `p ≤ e ≤ E₀ < z`, so the
`< z`-smoothness predicate on `smoothShortOddModuli z E₀` drops out identically. -/
theorem smoothShortOddModuli_eq_filter_squarefree_of_lt {z E₀ : ℕ} (hEz : E₀ < z) :
    smoothShortOddModuli z E₀ = (shortOddModuli E₀).filter Squarefree := by
  classical
  ext e
  unfold smoothShortOddModuli shortOddModuli
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨he1, heE⟩, hodd, hsq, _⟩
    exact ⟨⟨⟨he1, heE⟩, hodd⟩, hsq⟩
  · rintro ⟨⟨⟨he1, heE⟩, hodd⟩, hsq⟩
    refine ⟨⟨he1, heE⟩, hodd, hsq, ?_⟩
    intro p _ hpe
    have hpe_le : p ≤ e := Nat.le_of_dvd (by omega) hpe
    omega

/-- Whenever `E₀ < z`, `oddSieveWeight (smoothShortOddModuli z E₀)` coincides identically with
`oddSieveWeight ((shortOddModuli E₀).filter Squarefree)`. -/
theorem oddSieveWeight_smoothShortOddModuli_eq_filter_squarefree_of_lt
    {z E₀ : ℕ} (hEz : E₀ < z) (ρ : ℕ → ℝ) (k : ℕ) :
    oddSieveWeight (smoothShortOddModuli z E₀) ρ k =
      oddSieveWeight ((shortOddModuli E₀).filter Squarefree) ρ k := by
  classical
  rw [smoothShortOddModuli_eq_filter_squarefree_of_lt hEz]

/-- Whenever `0 ≤ θ_E < 27 / 100`, `R_scale θ_E N < ⌊N^{27/100}⌋₊` holds eventually. -/
theorem eventually_R_scale_lt_quarterRough
    {θ_E : ℝ} (hθ0 : 0 ≤ θ_E) (hθ : θ_E < 27 / 100) :
    ∀ᶠ N : ℕ in Filter.atTop, R_scale θ_E N < ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ := by
  let δ : ℝ := 27 / 100 - θ_E
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hrpow : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ δ) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_ge_atTop 2, hrpow.eventually_gt_atTop 3] with N hN2 hNδ
  have hN1_nat : 1 ≤ N := by omega
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN1_nat
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le zero_lt_one hN1
  have hE_le : ((R_scale θ_E N : ℕ) : ℝ) ≤ (N : ℝ) ^ θ_E := R_scale_cast_le_rpow hθ0 hN1_nat
  have h1_le_E : (1 : ℝ) ≤ (N : ℝ) ^ θ_E := Real.one_le_rpow hN1 hθ0
  have hgap : ((R_scale θ_E N + 1 : ℕ) : ℝ) ≤ (N : ℝ) ^ (27 / 100 : ℝ) := by
    have hmul : (N : ℝ) ^ (27 / 100 : ℝ) = (N : ℝ) ^ θ_E * (N : ℝ) ^ δ := by
      rw [← Real.rpow_add hN_pos]
      congr 1; dsimp [δ]; ring
    rw [hmul]
    push_cast
    nlinarith
  have hle_fl : R_scale θ_E N + 1 ≤ ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ := Nat.le_floor hgap
  omega

/-! ### Part 2: Sharp Zero-`τ(d)`-Loss Unified Type-I Coefficient Bounds -/

/-- Unconditional magnitude bound `|vaughanUnifiedTypeIConst V₀ d| ≤ 1`. -/
theorem abs_vaughanUnifiedTypeIConst_le_one (V₀ d : ℕ) :
    |vaughanUnifiedTypeIConst V₀ d| ≤ 1 := by
  unfold vaughanUnifiedTypeIConst
  split_ifs
  · simpa using abs_moebius_cast_le_one d
  · norm_num

/-- **Sharp Divisor-Free Bound `|vaughanTypeICoeff U₀ V₀ d| ≤ log d`**:
Using `(Λ * ζ)(d) = log d`, eliminates any `τ(d)` loss from Vaughan's first Type-I convolution
`-(Λ_{≤ U₀} * μ_{≤ V₀})(d)`. -/
theorem abs_vaughanTypeICoeff_le_log (U₀ V₀ d : ℕ) :
    |vaughanTypeICoeff U₀ V₀ d| ≤ Real.log (d : ℝ) := by
  unfold vaughanTypeICoeff
  rw [ArithmeticFunction.neg_apply, abs_neg, ArithmeticFunction.mul_apply]
  have hsum_le :
      |∑ x ∈ d.divisorsAntidiagonal,
        truncArith U₀ ArithmeticFunction.vonMangoldt x.1 *
          truncArith V₀ (ArithmeticFunction.moebius : ArithmeticFunction ℝ) x.2| ≤
        ∑ x ∈ d.divisorsAntidiagonal, ArithmeticFunction.vonMangoldt x.1 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    rw [abs_mul]
    have h1 : |truncArith U₀ ArithmeticFunction.vonMangoldt x.1| ≤
        ArithmeticFunction.vonMangoldt x.1 := by
      by_cases hx1 : x.1 ≤ U₀
      · rw [truncArith_apply_of_le hx1, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      · rw [truncArith_apply_of_gt (by omega), abs_zero]
        exact ArithmeticFunction.vonMangoldt_nonneg
    have h2 : |truncArith V₀ (ArithmeticFunction.moebius : ArithmeticFunction ℝ) x.2| ≤ 1 := by
      by_cases hx2 : x.2 ≤ V₀
      · rw [truncArith_apply_of_le hx2]
        simpa using abs_moebius_cast_le_one x.2
      · rw [truncArith_apply_of_gt (by omega), abs_zero]
        exact zero_le_one
    calc
      |truncArith U₀ ArithmeticFunction.vonMangoldt x.1| *
          |truncArith V₀ (ArithmeticFunction.moebius : ArithmeticFunction ℝ) x.2|
          ≤ ArithmeticFunction.vonMangoldt x.1 * 1 :=
            mul_le_mul h1 h2 (abs_nonneg _) ArithmeticFunction.vonMangoldt_nonneg
      _ = ArithmeticFunction.vonMangoldt x.1 := mul_one _
  have hanti :
      (∑ x ∈ d.divisorsAntidiagonal, ArithmeticFunction.vonMangoldt x.1) =
        Real.log (d : ℝ) := by
    rw [Nat.sum_divisorsAntidiagonal (fun a _ => ArithmeticFunction.vonMangoldt a)]
    rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.vonMangoldt_mul_zeta,
      ArithmeticFunction.log_apply]
  exact hsum_le.trans_eq hanti

/-- **Sharp Divisor-Free Bound `|vaughanUnifiedTypeILog U₀ V₀ d| ≤ 2 * log d`** (`1 ≤ d`). -/
theorem abs_vaughanUnifiedTypeILog_le_two_mul_log (U₀ V₀ : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    |vaughanUnifiedTypeILog U₀ V₀ d| ≤ 2 * Real.log (d : ℝ) := by
  unfold vaughanUnifiedTypeILog
  have hlog_nn : 0 ≤ Real.log (d : ℝ) :=
    Real.log_nonneg (Nat.one_le_cast.mpr hd)
  have h1 := abs_vaughanTypeICoeff_le_log U₀ V₀ d
  have h2 : |if d ≤ V₀ then ((ArithmeticFunction.moebius d : ℤ) : ℝ) * Real.log (d : ℝ) else 0| ≤
      Real.log (d : ℝ) := by
    split_ifs
    · rw [abs_mul, abs_of_nonneg hlog_nn]
      calc
        |((ArithmeticFunction.moebius d : ℤ) : ℝ)| * Real.log (d : ℝ)
            ≤ 1 * Real.log (d : ℝ) :=
              mul_le_mul_of_nonneg_right (by simpa using abs_moebius_cast_le_one d) hlog_nn
        _ = Real.log (d : ℝ) := one_mul _
    · rw [abs_zero]
      exact hlog_nn
  calc
    |vaughanTypeICoeff U₀ V₀ d -
        if d ≤ V₀ then ((ArithmeticFunction.moebius d : ℤ) : ℝ) * Real.log (d : ℝ) else 0|
        ≤ |vaughanTypeICoeff U₀ V₀ d| +
            |if d ≤ V₀ then ((ArithmeticFunction.moebius d : ℤ) : ℝ) * Real.log (d : ℝ) else 0| :=
          abs_sub _ _
    _ ≤ Real.log (d : ℝ) + Real.log (d : ℝ) := add_le_add h1 h2
    _ = 2 * Real.log (d : ℝ) := by ring

/-- **Absolute Constant-`9` Bound on the Unified Type-I Abel Progression Weight**:
Whenever `2 ≤ D`, `1 ≤ d`, and `(d : ℝ) ≤ (D : ℝ) ^ 4` (covering `d ≤ U₀ * V₀` for any cutoffs
with `θ_{U₀} + θ_{V₀} ≤ 4 * β = 1.08`), the combined Type-I Abel coefficient is at most `9`. -/
theorem abs_vaughanUnifiedTypeI_weight_le_nine
    (U₀ V₀ : ℕ) {D d : ℕ} (hD : 2 ≤ D) (hd : 1 ≤ d) (hd_hi : (d : ℝ) ≤ (D : ℝ) ^ 4) :
    |vaughanUnifiedTypeIConst V₀ d| +
      |vaughanUnifiedTypeILog U₀ V₀ d| / Real.log (D : ℝ) ≤ 9 := by
  have hlogD_pos : 0 < Real.log (D : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < D by omega))
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hlog_d_le : Real.log (d : ℝ) ≤ 4 * Real.log (D : ℝ) := by
    calc
      Real.log (d : ℝ) ≤ Real.log ((D : ℝ) ^ 4) := Real.log_le_log hd_pos hd_hi
      _ = 4 * Real.log (D : ℝ) := by rw [Real.log_pow]; push_cast; rfl
  have hc1 := abs_vaughanUnifiedTypeIConst_le_one V₀ d
  have hc2 := abs_vaughanUnifiedTypeILog_le_two_mul_log U₀ V₀ hd
  have hdiv_le : |vaughanUnifiedTypeILog U₀ V₀ d| / Real.log (D : ℝ) ≤ 8 := by
    rw [div_le_iff₀ hlogD_pos]
    linarith
  linarith

/-- **Zero-Loss Constant-`9` Unweighted Progression Bound on `vaughanTypeIOddSmoothSum`**:
Whenever `2 ≤ D` and `((U₀ * V₀ : ℕ) : ℝ) ≤ (D : ℝ) ^ 4`, `|vaughanTypeIOddSmoothSum|` is bounded
by `9 * ∑_{e ∈ smoothShortOddModuli z E₀} ∑_{d ≤ U₀ V₀, (d, e) = 1} M_sup e d`. -/
theorem abs_vaughanTypeIOddSmoothSum_le_nine_mul_unweighted_ap
    {z E₀ U₀ V₀ D N : ℕ} (hD : 2 ≤ D)
    (hUV_le : ((U₀ * V₀ : ℕ) : ℝ) ≤ (D : ℝ) ^ 4)
    (M_sup : ℕ → ℕ → ℝ)
    (hM_nn : ∀ e ∈ smoothShortOddModuli z E₀,
      ∀ d ∈ (Finset.Icc 1 (U₀ * V₀)).filter (fun d => Nat.Coprime d e), 0 ≤ M_sup e d)
    (hap : ∀ e ∈ smoothShortOddModuli z E₀,
      ∀ d ∈ (Finset.Icc 1 (U₀ * V₀)).filter (fun d => Nat.Coprime d e),
      ∀ K ∈ Finset.Ioc ((D + 2) / e) ((N + 2) / e),
        |∑ k ∈ apIoc ((D + 2) / e) K d (typeIResidue d e), (liouvilleSign k : ℝ)| ≤ M_sup e d) :
    |vaughanTypeIOddSmoothSum z E₀ U₀ V₀ D N| ≤
      9 * ∑ e ∈ smoothShortOddModuli z E₀,
        ∑ d ∈ (Finset.Icc 1 (U₀ * V₀)).filter (fun d => Nat.Coprime d e), M_sup e d := by
  unfold vaughanTypeIOddSmoothSum
  have hbase := abs_sum_unifiedTypeI_oddSieveWeight_le_unweighted_ap
    hD U₀ V₀ N (smoothShortOddModuli z E₀)
    (fun _ he => odd_of_mem_smoothShortOddModuli he)
    (fun e => (ArithmeticFunction.moebius e : ℝ)) M_sup hM_nn hap
  refine hbase.trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun e he => ?_
  have hinner_nn : 0 ≤ ∑ d ∈ (Finset.Icc 1 (U₀ * V₀)).filter (fun d => Nat.Coprime d e),
      9 * M_sup e d :=
    Finset.sum_nonneg fun d hd => mul_nonneg (by norm_num) (hM_nn e he d hd)
  calc
    |(ArithmeticFunction.moebius e : ℝ)| *
        (∑ d ∈ (Finset.Icc 1 (U₀ * V₀)).filter (fun d => Nat.Coprime d e),
          (|vaughanUnifiedTypeIConst V₀ d| +
            |vaughanUnifiedTypeILog U₀ V₀ d| / Real.log (D : ℝ)) * M_sup e d)
        ≤ |(ArithmeticFunction.moebius e : ℝ)| *
            (∑ d ∈ (Finset.Icc 1 (U₀ * V₀)).filter (fun d => Nat.Coprime d e),
              9 * M_sup e d) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun d hd => ?_) (abs_nonneg _)
          rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1 with ⟨hd1, hdUV⟩
          have hd_le_D4 : (d : ℝ) ≤ (D : ℝ) ^ 4 :=
            (Nat.cast_le.mpr hdUV).trans hUV_le
          exact mul_le_mul_of_nonneg_right
            (abs_vaughanUnifiedTypeI_weight_le_nine U₀ V₀ hD hd1 hd_le_D4)
            (hM_nn e he d hd)
    _ ≤ 1 * (∑ d ∈ (Finset.Icc 1 (U₀ * V₀)).filter (fun d => Nat.Coprime d e),
          9 * M_sup e d) :=
        mul_le_mul_of_nonneg_right (by simpa using abs_moebius_cast_le_one e) hinner_nn
    _ = 9 * ∑ d ∈ (Finset.Icc 1 (U₀ * V₀)).filter (fun d => Nat.Coprime d e), M_sup e d := by
        rw [one_mul, ← Finset.mul_sum]

/-! ### Part 3: Sub-Bombieri–Vinogradov Cutoff `(10/100, 14/100, 14/100, 27/100)` & Level-`X^{1/3}` Type-I Discharge -/

/-- Certified sub-Bombieri–Vinogradov exponent quadruple
`(θ_E, θ_{U₀}, θ_{V₀}, β) = (10/100, 14/100, 14/100, 27/100)`:
- `0 ≤ θ_E < θ_{U₀} < β = 27/100` (clears the `1 / (2 |V|)` Type-II dispersion floor and avoids
  any `n ≤ U₀` Vaughan truncation term on `(D, N]`);
- `β < θ_{U₀} + θ_{V₀} = 28/100` (keeps `(U₀ + 1)(V₀ + 1) > D` on the lower hyperbola);
- `3 * (θ_{U₀} + θ_{V₀}) = 84/100 < 90/100 = 1 - θ_E` (places **every** Type-I progression modulus
  `d ≤ U₀ * V₀` strictly inside level `X_e^{1/3}` where `X_e = (N + 2) / e`). -/
theorem jointSubBVWindow_10_14_27 :
    let θ_E : ℝ := 10 / 100
    let θ_U₀ : ℝ := 14 / 100
    let θ_V₀ : ℝ := 14 / 100
    let β : ℝ := 27 / 100
    0 ≤ θ_E ∧ θ_E < θ_U₀ ∧ θ_U₀ < β ∧ θ_E < θ_V₀ ∧
      β < θ_U₀ + θ_V₀ ∧ 3 * (θ_U₀ + θ_V₀) < 1 - θ_E := by
  norm_num

/-- Power-of-2 sub-BV Vaughan cutoff exponent `⌊0.14 * Nat.log 2 N⌋`. -/
def subBVCutoffExp (N : ℕ) : ℕ :=
  (14 * Nat.log 2 N) / 100

/-- Power-of-2 sub-BV Vaughan cutoff `2^{⌊0.14 * Nat.log 2 N⌋} ≍ N^{14/100}`. -/
def subBVCutoff (N : ℕ) : ℕ :=
  2 ^ subBVCutoffExp N

/-- Exact upper bound `(subBVCutoff N : ℝ) ≤ (N : ℝ) ^ (14 / 100)` for all `1 ≤ N`. -/
theorem subBVCutoff_cast_le_rpow {N : ℕ} (hN1 : 1 ≤ N) :
    (subBVCutoff N : ℝ) ≤ (N : ℝ) ^ (14 / 100 : ℝ) := by
  unfold subBVCutoff subBVCutoffExp
  let k := Nat.log 2 N
  have h2k_le : (2 : ℝ) ^ k ≤ (N : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (show N ≠ 0 by omega)
  have hexp_le : (((14 * k) / 100 : ℕ) : ℝ) ≤ (14 / 100 : ℝ) * (k : ℝ) := by
    have hnat : ((14 * k) / 100) * 100 ≤ 14 * k := Nat.div_mul_le_self (14 * k) 100
    have hr : ((((14 * k) / 100) * 100 : ℕ) : ℝ) ≤ ((14 * k : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    push_cast at hr
    linarith
  calc
    (((2 ^ ((14 * k) / 100) : ℕ)) : ℝ)
        = (2 : ℝ) ^ ((((14 * k) / 100 : ℕ) : ℝ)) := by
          push_cast; exact (Real.rpow_natCast (2 : ℝ) _).symm
    _ ≤ (2 : ℝ) ^ ((14 / 100 : ℝ) * (k : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le one_lt_two.le hexp_le
    _ = ((2 : ℝ) ^ k) ^ (14 / 100 : ℝ) := by
          rw [mul_comm, Real.rpow_mul zero_le_two, Real.rpow_natCast]
    _ ≤ (N : ℝ) ^ (14 / 100 : ℝ) :=
          Real.rpow_le_rpow (by positivity) h2k_le (by norm_num)

/-- **Universal Level-`X_e^{1/3}` Inclusion (`(subBVCutoff N * subBVCutoff N)^3 ≤ (N + 2) / e`)**:
Holds unconditionally for **every** `1 ≤ N` and **every** `1 ≤ e ≤ R_scale (10 / 100) N`. -/
theorem subBVCutoff_mul_cubed_le_quotient
    {N e : ℕ} (hN1 : 1 ≤ N) (he1 : 1 ≤ e) (heE : e ≤ R_scale (10 / 100) N) :
    (subBVCutoff N * subBVCutoff N) ^ 3 ≤ (N + 2) / e := by
  rw [Nat.le_div_iff_mul_le he1]
  have hN1_r : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN1
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le zero_lt_one hN1_r
  have hsub := subBVCutoff_cast_le_rpow hN1
  have hpow6 : (((subBVCutoff N * subBVCutoff N) ^ 3 : ℕ) : ℝ) ≤ (N : ℝ) ^ (84 / 100 : ℝ) := by
    have hrew : (((subBVCutoff N * subBVCutoff N) ^ 3 : ℕ) : ℝ) = (subBVCutoff N : ℝ) ^ 6 := by
      push_cast; ring
    rw [hrew]
    calc
      (subBVCutoff N : ℝ) ^ 6
          ≤ ((N : ℝ) ^ (14 / 100 : ℝ)) ^ 6 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hsub 6
      _ = (N : ℝ) ^ (84 / 100 : ℝ) := by
            rw [← Real.rpow_natCast ((N : ℝ) ^ (14 / 100 : ℝ)) 6,
              ← Real.rpow_mul hN_pos.le]
            congr 1; norm_num
  have he_r : (e : ℝ) ≤ (N : ℝ) ^ (10 / 100 : ℝ) :=
    (Nat.cast_le.mpr heE).trans (R_scale_cast_le_rpow (by norm_num) hN1)
  have hprod_r :
      ((((subBVCutoff N * subBVCutoff N) ^ 3 * e : ℕ)) : ℝ) ≤ ((N + 2 : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
    calc
      (((subBVCutoff N * subBVCutoff N) ^ 3 : ℕ) : ℝ) * (e : ℝ)
          ≤ (N : ℝ) ^ (84 / 100 : ℝ) * (N : ℝ) ^ (10 / 100 : ℝ) :=
            mul_le_mul hpow6 he_r (Nat.cast_nonneg _) (Real.rpow_nonneg hN_pos.le _)
      _ = (N : ℝ) ^ (94 / 100 : ℝ) := by
            rw [← Real.rpow_add hN_pos]; congr 1; norm_num
      _ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1_r (by norm_num)
      _ = (N : ℝ) := Real.rpow_one _
      _ ≤ (N : ℝ) + 2 := by linarith
  exact Nat.cast_le.mp hprod_r

/-- **Complete Discharge of `vaughanTypeIOddSmoothSum` from Level-`X^{1/3}` 1-Point
Bombieri–Vinogradov for `liouvilleSign`**:
At the sub-BV cutoffs `(θ_E, θ_{U₀}, θ_{V₀}, β) = (10/100, 14/100, 14/100, 27/100)`, every Type-I
modulus `d ≤ (subBVCutoff N)^2` satisfies `d^3 ≤ (N + 2) / e = X_e`. Consequently, classical
level-`X^{1/3}` 1-point Bombieri–Vinogradov for `liouvilleSign` (`∑_{d^3 ≤ X} M_BV(X, d) ≤
C_BV * X / (log X)^4`) forces `|vaughanTypeIOddSmoothSum| = O(N / (log N)^3) < ε₀ * W` for every
`ε₀ > 0`. -/
theorem vaughanTypeIOddSmoothSum_eventually_lt_of_levelThird_liouville_bv
    {C₂ C_BV ε₀ : ℝ} (hC₂ : 0 < C₂) (hCBV : 0 ≤ C_BV) (hε₀ : 0 < ε₀)
    (M_BV : ℕ → ℕ → ℝ)
    (hM_nn : ∀ X d : ℕ, 0 ≤ M_BV X d)
    (hM_ap : ∀ X A d r : ℕ, 1 ≤ d →
      ∀ K ∈ Finset.Ioc A X,
        |∑ k ∈ apIoc A K d r, (liouvilleSign k : ℝ)| ≤ M_BV X d)
    (hbv : ∀ᶠ X : ℕ in Filter.atTop,
      (∑ d ∈ (Finset.Icc 1 X).filter (fun d => d ^ 3 ≤ X), M_BV X d) ≤
        C_BV * (X : ℝ) / (Real.log (X : ℝ)) ^ 4) :
    ∀ᶠ N : ℕ in Filter.atTop,
      |vaughanTypeIOddSmoothSum
        ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (10 / 100) N)
        (subBVCutoff N) (subBVCutoff N)
        ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N| <
        ε₀ * twinSieveScale C₂ N := by
  rcases Filter.eventually_atTop.mp hbv with ⟨X₀, hX₀⟩
  let Dfn : ℕ → ℕ := fun N => ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
  have hr27 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (27 / 100 : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 27 / 100)).comp tendsto_natCast_atTop_atTop
  have hr40 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (40 / 100 : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 40 / 100)).comp tendsto_natCast_atTop_atTop
  have hr80 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (80 / 100 : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 80 / 100)).comp tendsto_natCast_atTop_atTop
  have hr50 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 2 : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
  have hlog_top : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  let K_const : ℝ := 576 * C_BV + 1
  filter_upwards [Filter.eventually_ge_atTop 4,
    hr27.eventually_ge_atTop 2,
    hr40.eventually_ge_atTop 2,
    hr80.eventually_ge_atTop 16,
    hr50.eventually_gt_atTop (max 2 (X₀ : ℝ)),
    hlog_top.eventually_gt_atTop (max 1 (K_const / (2 * C₂ * ε₀)))]
    with N hN4 h27 h40 h80 h50 hlog_big
  have hN1 : 1 ≤ N := by omega
  have hN1_r : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN1
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le zero_lt_one hN1_r
  have hlog1 : 1 < Real.log (N : ℝ) := (le_max_left _ _).trans_lt hlog_big
  have hlog_pos : 0 < Real.log (N : ℝ) := lt_trans zero_lt_one hlog1
  have hD2 : 2 ≤ Dfn N := Nat.le_floor h27
  -- Check `(subBVCutoff N * subBVCutoff N : ℝ) ≤ (Dfn N : ℝ)^4`:
  have hUV_le_D4 : (((subBVCutoff N * subBVCutoff N : ℕ)) : ℝ) ≤ ((Dfn N : ℕ) : ℝ) ^ 4 := by
    have hD_lo : (1 / 2 : ℝ) * (N : ℝ) ^ (27 / 100 : ℝ) ≤ (Dfn N : ℝ) := by
      have hlt : (N : ℝ) ^ (27 / 100 : ℝ) - 1 < (Dfn N : ℝ) := Nat.sub_one_lt_floor _
      linarith
    have hsub := subBVCutoff_cast_le_rpow hN1
    have hUV_hi : (((subBVCutoff N * subBVCutoff N : ℕ)) : ℝ) ≤ (N : ℝ) ^ (28 / 100 : ℝ) := by
      push_cast
      calc
        (subBVCutoff N : ℝ) * (subBVCutoff N : ℝ)
            ≤ (N : ℝ) ^ (14 / 100 : ℝ) * (N : ℝ) ^ (14 / 100 : ℝ) :=
              mul_le_mul hsub hsub (Nat.cast_nonneg _) (Real.rpow_nonneg hN_pos.le _)
        _ = (N : ℝ) ^ (28 / 100 : ℝ) := by
              rw [← Real.rpow_add hN_pos]; congr 1; norm_num
    have hD4_lo : (N : ℝ) ^ (28 / 100 : ℝ) ≤ ((Dfn N : ℕ) : ℝ) ^ 4 := by
      calc
        (N : ℝ) ^ (28 / 100 : ℝ)
            = (1 / 16 : ℝ) * (16 * (N : ℝ) ^ (28 / 100 : ℝ)) := by ring
        _ ≤ (1 / 16 : ℝ) * ((N : ℝ) ^ (80 / 100 : ℝ) * (N : ℝ) ^ (28 / 100 : ℝ)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right h80 (Real.rpow_nonneg hN_pos.le _)) (by norm_num)
        _ = (1 / 16 : ℝ) * (N : ℝ) ^ (108 / 100 : ℝ) := by
              rw [← Real.rpow_add hN_pos]; congr 2; norm_num
        _ = ((1 / 2 : ℝ) * (N : ℝ) ^ (27 / 100 : ℝ)) ^ 4 := by
              rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (27 / 100 : ℝ)) 4,
                ← Real.rpow_mul hN_pos.le]
              norm_num
        _ ≤ ((Dfn N : ℕ) : ℝ) ^ 4 :=
              pow_le_pow_left₀ (by positivity) hD_lo 4
    exact hUV_hi.trans hD4_lo
  -- Apply `abs_vaughanTypeIOddSmoothSum_le_nine_mul_unweighted_ap` with `M_sup e d := M_BV ((N+2)/e) d`:
  have hstep_ap := abs_vaughanTypeIOddSmoothSum_le_nine_mul_unweighted_ap
    (z := Dfn N) (E₀ := R_scale (10 / 100) N)
    (U₀ := subBVCutoff N) (V₀ := subBVCutoff N) (D := Dfn N) (N := N)
    hD2 hUV_le_D4
    (fun e d => M_BV ((N + 2) / e) d)
    (fun e _ d _ => hM_nn ((N + 2) / e) d)
    (fun e _ d hd K hK => by
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
      exact hM_ap ((N + 2) / e) ((Dfn N + 2) / e) d (typeIResidue d e) hd1 K hK)
  -- Bound each `e ∈ smoothShortOddModuli` via `hX₀ ((N + 2) / e)`:
  have he_each : ∀ e ∈ smoothShortOddModuli (Dfn N) (R_scale (10 / 100) N),
      (∑ d ∈ (Finset.Icc 1 (subBVCutoff N * subBVCutoff N)).filter (fun d => Nat.Coprime d e),
        M_BV ((N + 2) / e) d) ≤
        ((32 * C_BV * (N : ℝ)) / (Real.log (N : ℝ)) ^ 4) * (1 / (e : ℝ)) := by
    intro e he_mem
    have he_short := smoothShortOddModuli_subset_shortOddModuli (Dfn N) (R_scale (10 / 100) N) he_mem
    rcases Finset.mem_Icc.mp (Finset.mem_filter.mp he_short).1 with ⟨he1, heE⟩
    let Xe : ℕ := (N + 2) / e
    have hcub := subBVCutoff_mul_cubed_le_quotient hN1 he1 heE
    have hsub_d :
        (Finset.Icc 1 (subBVCutoff N * subBVCutoff N)).filter (fun d => Nat.Coprime d e) ⊆
          (Finset.Icc 1 Xe).filter (fun d => d ^ 3 ≤ Xe) := by
      intro d hd
      rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1 with ⟨hd1, hd_hi⟩
      have hd3 : d ^ 3 ≤ Xe := (Nat.pow_le_pow_left hd_hi 3).trans hcub
      have hd_le_d3 : d ≤ d ^ 3 := by
        calc d = d ^ 1 := (pow_one d).symm
          _ ≤ d ^ 3 := Nat.pow_le_pow_right hd1 (by decide)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, hd_le_d3.trans hd3⟩, hd3⟩
    -- Lower bound `(N : ℝ)^(1/2) < (Xe : ℝ)`:
    have he_pos : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr he1
    have he_rpow : (e : ℝ) ≤ (N : ℝ) ^ (10 / 100 : ℝ) :=
      (Nat.cast_le.mpr heE).trans (R_scale_cast_le_rpow (by norm_num) hN1)
    have hXe_gt_sqrt : (N : ℝ) ^ (1 / 2 : ℝ) < (Xe : ℝ) := by
      have hdiv_gt : N + 2 < (Xe + 1) * e := by
        dsimp [Xe]
        have hmod := Nat.div_add_mod (N + 2) e
        have hlt_m : (N + 2) % e < e := Nat.mod_lt _ he1
        linarith
      have hcast_gt : (N : ℝ) + 2 < ((Xe : ℝ) + 1) * (e : ℝ) := by
        exact_mod_cast hdiv_gt
      have hN_split :
          2 * (N : ℝ) ^ (1 / 2 : ℝ) * (e : ℝ) ≤ (N : ℝ) := by
        calc
          2 * (N : ℝ) ^ (1 / 2 : ℝ) * (e : ℝ)
              ≤ (N : ℝ) ^ (40 / 100 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) *
                  (N : ℝ) ^ (10 / 100 : ℝ) := by
                have h12 : 2 * (N : ℝ) ^ (1 / 2 : ℝ) ≤
                    (N : ℝ) ^ (40 / 100 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) :=
                  mul_le_mul_of_nonneg_right h40 (Real.rpow_nonneg hN_pos.le _)
                exact mul_le_mul h12 he_rpow he_pos.le (by positivity)
          _ = (N : ℝ) := by
                rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
                have : (40 / 100 : ℝ) + 1 / 2 + 10 / 100 = 1 := by norm_num
                rw [this, Real.rpow_one]
      have hsqrt_gt2 : (2 : ℝ) < (N : ℝ) ^ (1 / 2 : ℝ) := (le_max_left _ _).trans_lt h50
      have hmul_lt : ((N : ℝ) ^ (1 / 2 : ℝ) + 1) * (e : ℝ) < ((Xe : ℝ) + 1) * (e : ℝ) := by
        have : (N : ℝ) ^ (1 / 2 : ℝ) + 1 < 2 * (N : ℝ) ^ (1 / 2 : ℝ) := by linarith
        have : ((N : ℝ) ^ (1 / 2 : ℝ) + 1) * (e : ℝ) < 2 * (N : ℝ) ^ (1 / 2 : ℝ) * (e : ℝ) :=
          mul_lt_mul_of_pos_right this he_pos
        linarith
      have := lt_of_mul_lt_mul_right hmul_lt he_pos.le
      linarith
    have hX0_le : X₀ ≤ Xe := by
      have : (X₀ : ℝ) < (Xe : ℝ) := ((le_max_right _ _).trans_lt h50).trans hXe_gt_sqrt
      exact_mod_cast this.le
    have hlogXe_lo : (1 / 2 : ℝ) * Real.log (N : ℝ) ≤ Real.log (Xe : ℝ) := by
      calc
        (1 / 2 : ℝ) * Real.log (N : ℝ)
            = Real.log ((N : ℝ) ^ (1 / 2 : ℝ)) := (Real.log_rpow hN_pos (1 / 2 : ℝ)).symm
        _ ≤ Real.log (Xe : ℝ) :=
              Real.log_le_log (Real.rpow_pos_of_pos hN_pos _) hXe_gt_sqrt.le
    have hlogXe4_lo :
        (1 / 16 : ℝ) * (Real.log (N : ℝ)) ^ 4 ≤ (Real.log (Xe : ℝ)) ^ 4 := by
      calc
        (1 / 16 : ℝ) * (Real.log (N : ℝ)) ^ 4
            = ((1 / 2 : ℝ) * Real.log (N : ℝ)) ^ 4 := by ring
        _ ≤ (Real.log (Xe : ℝ)) ^ 4 :=
              pow_le_pow_left₀ (by positivity) hlogXe_lo 4
    have hXe_hi : (Xe : ℝ) ≤ (2 * (N : ℝ)) / (e : ℝ) := by
      rw [le_div_iff₀ he_pos]
      have hnat_mul : Xe * e ≤ N + 2 := Nat.div_mul_le_self (N + 2) e
      have hcast_mul : (Xe : ℝ) * (e : ℝ) ≤ (N : ℝ) + 2 := by exact_mod_cast hnat_mul
      have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 2 ≤ N by omega)
      linarith
    calc
      (∑ d ∈ (Finset.Icc 1 (subBVCutoff N * subBVCutoff N)).filter (fun d => Nat.Coprime d e),
          M_BV Xe d)
          ≤ ∑ d ∈ (Finset.Icc 1 Xe).filter (fun d => d ^ 3 ≤ Xe), M_BV Xe d :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_d (fun d _ _ => hM_nn Xe d)
      _ ≤ C_BV * (Xe : ℝ) / (Real.log (Xe : ℝ)) ^ 4 := hX₀ Xe hX0_le
      _ ≤ (C_BV * ((2 * (N : ℝ)) / (e : ℝ))) / ((1 / 16 : ℝ) * (Real.log (N : ℝ)) ^ 4) := by
            refine div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_left hXe_hi hCBV)
              (by positivity) hlogXe4_lo
      _ = ((32 * C_BV * (N : ℝ)) / (Real.log (N : ℝ)) ^ 4) * (1 / (e : ℝ)) := by
            have hlog_ne : Real.log (N : ℝ) ≠ 0 := ne_of_gt hlog_pos
            have he_ne : (e : ℝ) ≠ 0 := ne_of_gt he_pos
            field_simp [hlog_ne, he_ne]
            ring
  -- Sum over `e ∈ smoothShortOddModuli ⊆ Icc 1 E₀`:
  have hE_le_N : ((R_scale (10 / 100) N : ℕ) : ℝ) ≤ (N : ℝ) := by
    calc
      ((R_scale (10 / 100) N : ℕ) : ℝ) ≤ (N : ℝ) ^ (10 / 100 : ℝ) :=
        R_scale_cast_le_rpow (by norm_num) hN1
      _ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1_r (by norm_num)
      _ = (N : ℝ) := Real.rpow_one _
  have h1logE_le : 1 + Real.log ((R_scale (10 / 100) N : ℕ) : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    have hE_pos : (0 : ℝ) < ((R_scale (10 / 100) N : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (one_le_R_scale (10 / 100) N)
    have hle := Real.log_le_log hE_pos hE_le_N
    linarith
  have htot_le :
      |vaughanTypeIOddSmoothSum (Dfn N) (R_scale (10 / 100) N)
        (subBVCutoff N) (subBVCutoff N) (Dfn N) N| ≤
        (576 * C_BV) * ((N : ℝ) / (Real.log (N : ℝ)) ^ 3) := by
    have hsub_Icc :
        smoothShortOddModuli (Dfn N) (R_scale (10 / 100) N) ⊆
          Finset.Icc 1 (R_scale (10 / 100) N) :=
      (smoothShortOddModuli_subset_shortOddModuli _ _).trans (Finset.filter_subset _ _)
    calc
      |vaughanTypeIOddSmoothSum (Dfn N) (R_scale (10 / 100) N)
          (subBVCutoff N) (subBVCutoff N) (Dfn N) N|
          ≤ 9 * ∑ e ∈ smoothShortOddModuli (Dfn N) (R_scale (10 / 100) N),
              (((32 * C_BV * (N : ℝ)) / (Real.log (N : ℝ)) ^ 4) * (1 / (e : ℝ))) :=
            hstep_ap.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum he_each) (by norm_num))
      _ ≤ 9 * ∑ e ∈ Finset.Icc 1 (R_scale (10 / 100) N),
            (((32 * C_BV * (N : ℝ)) / (Real.log (N : ℝ)) ^ 4) * (1 / (e : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hsub_Icc (fun _ _ _ => by positivity))
            (by norm_num)
      _ = 9 * (((32 * C_BV * (N : ℝ)) / (Real.log (N : ℝ)) ^ 4) *
            ∑ e ∈ Finset.Icc 1 (R_scale (10 / 100) N), (1 / (e : ℝ))) := by
          rw [← Finset.mul_sum]
      _ ≤ 9 * (((32 * C_BV * (N : ℝ)) / (Real.log (N : ℝ)) ^ 4) *
            (2 * Real.log (N : ℝ))) := by
          have hharm := (harmonicSum_Icc_le_one_add_log (one_le_R_scale (10 / 100) N)).trans h1logE_le
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hharm (by positivity)) (by norm_num)
      _ = (576 * C_BV) * ((N : ℝ) / (Real.log (N : ℝ)) ^ 3) := by
          have hne : Real.log (N : ℝ) ≠ 0 := ne_of_gt hlog_pos
          field_simp [hne]; ring
  have hK_lt : K_const < 2 * C₂ * ε₀ * Real.log (N : ℝ) := by
    have hgt : K_const / (2 * C₂ * ε₀) < Real.log (N : ℝ) :=
      (le_max_right _ _).trans_lt hlog_big
    have := (div_lt_iff₀ (by positivity : 0 < 2 * C₂ * ε₀)).mp hgt
    linarith
  have hstrict :
      (576 * C_BV) * ((N : ℝ) / (Real.log (N : ℝ)) ^ 3) <
        ε₀ * twinSieveScale C₂ N := by
    unfold twinSieveScale
    have h576_lt : 576 * C_BV < 2 * C₂ * ε₀ * Real.log (N : ℝ) := by
      dsimp [K_const] at hK_lt; linarith
    calc
      (576 * C_BV) * ((N : ℝ) / (Real.log (N : ℝ)) ^ 3)
          = (576 * C_BV) * ((N : ℝ) / ((Real.log (N : ℝ)) ^ 2 * Real.log (N : ℝ))) := by ring
      _ < (2 * C₂ * ε₀ * Real.log (N : ℝ)) *
            ((N : ℝ) / ((Real.log (N : ℝ)) ^ 2 * Real.log (N : ℝ))) :=
          mul_lt_mul_of_pos_right h576_lt (by positivity)
      _ = ε₀ * (2 * C₂ * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) := by
          have hne : Real.log (N : ℝ) ≠ 0 := ne_of_gt hlog_pos
          field_simp [hne]
  exact htot_le.trans_lt hstrict

end TruthMines.TwinPrimeParityBarrier
