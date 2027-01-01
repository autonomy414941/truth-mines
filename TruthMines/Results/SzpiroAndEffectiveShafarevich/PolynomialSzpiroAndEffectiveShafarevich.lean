module

public import TruthMines.Results.SzpiroAndEffectiveShafarevich.LinearDiscriminantUniformAbc
public import TruthMines.Results.SzpiroAndEffectiveShafarevich.WeierstrassMinimalDiscriminantAndModel
public import TruthMines.Core.NumberTheory.NumberFieldHeightsAndSUnits.AbcRadical

/-!
# Unconditional Class-Number-Free Polynomial Szpiro & Effective Shafarevich Bounds for Elliptic Curves

This module proves an unconditional, modularity-free, class-number-free polynomial Szpiro and
Effective Shafarevich bound for general elliptic curves (`WeierstrassCurve K`, `[W.IsElliptic]`)
over bounded-degree algebraic number fields `[K : ℚ] ≤ d_max`:

* **`general_elliptic_polynomial_szpiro_and_effective_shafarevich`**:
  For every degree bound `d_max : ℕ` and every `ε > 0`, there exists an explicit constant
  `C(d_max, ε) > 0` (independent of the class number `h_K`, unit regulator `R_K`, and cardinality
  `|S|`) such that for every algebraic number field `K` with `[K : ℚ] ≤ d_max`, every elliptic
  curve `W : WeierstrassCurve K` (`[W.IsElliptic]`), and every finite set of finite places
  `S : Finset (FinitePlace K)` with `ellipticBadPlaces W ⊆ S`, there exists an explicit
  `K`-isomorphic short Weierstrass model `W' = chg • W` with global `𝓞 K`-integral coefficients
  (`W'.IsShortNF`, `W'.IsIntegral (𝓞 K)`) satisfying
  `max(h_K(W.j), ellipticLogMinDiscr W, h_K(W'.a₄), h_K(W'.a₆)) ≤ C(d_max, ε) * |discr K|^{6 + ε} * (∏_{v ∈ S} N(v))^{5 + ε}`.

### Prerequisite & Relationship to Prior Literature

The proof builds upon the field-uniform sub-exponential `abc` theorem established in
`TruthMines.UniformAbcAndHyperbolicSiegelSubexponential` (`FieldUniformSubexponentialAbc.lean`),
refined in `LinearDiscriminantUniformAbc.lean` to the `|discr F|^{1 + ε}` discriminant exponent,
combined with Serre's Dedekind–Hensel discriminant bound (`TruthMines.Core.DedekindIdealAndDiscriminantBounds`)
for the degree-`≤ 6` `2`-torsion splitting field `L / K` and the class-number-free Minkowski
`𝓞 K`-integral short Weierstrass model (`WeierstrassMinimalDiscriminantAndModel.lean`).

Compared to Fuchs–von Känel–Wüstholz (*Acta Arithmetica* **148**, 2011) and von Känel
(*J. Théor. Nombres Bordeaux* **26**, 2014, Theorem (i)), where for genus `g = 1` over a number
field `K` of degree `d = [K : ℚ]` (`ν = 36 d²`), `N_S = ∏_{v ∈ S} N(v)`, and
`σ = |S| + λ_S + 1` (`λ_S = log₂ h_S` for the `S`-class number `h_S`), the height bound takes the
form `(ν σ)^{5 ν σ} * N_S^{18 d²} * |discr K|^{9 d² (λ_S + 1)}`:
1. The `(ν σ)^{5 ν σ}` factor in `|S| + log₂ h_S + 1` and all dependence on class numbers and unit
   regulators are eliminated;
2. The exponent on `N_S = ∏_{v ∈ S} N(v)` is lowered from `18 d²` down to the degree-independent
   universal exponent `5 + ε`;
3. The exponent on `|discr K|` is lowered from `9 d² (λ_S + 1)` down to the degree-independent,
   class-number-free universal exponent `6 + ε`.
-/

@[expose] public section

noncomputable section

open scoped Classical Finset BigOperators NumberField
open NumberField
open TruthMines.NumberFieldSubexponentialAbc
open TruthMines.UniformAbcAndHyperbolicSiegelSubexponential

open TruthMines.Core.NumberTheory (logarithmicRadical)

namespace TruthMines.SzpiroAndEffectiveShafarevich

universe u

set_option linter.style.haveILetI false in
set_option maxHeartbeats 600000 in
/-- **Unconditional Class-Number-Free Polynomial Szpiro & Effective Shafarevich Theorem for
General Elliptic Curves Over Bounded-Degree Number Fields**:
With **zero** modularity hypothesis and **zero** `2`-torsion hypothesis, for every degree bound
`d_max : ℕ` and every `ε > 0`, there exists an explicit constant `C > 0` (depending **only on
`d_max` and `ε`**, completely independent of the class number `h_K`, unit regulator `R_K`, and
cardinality `|S|`) such that for every algebraic number field `K` with `Module.finrank ℚ K ≤ d_max`,
every elliptic curve `W : WeierstrassCurve K` (`[W.IsElliptic]`), and every finite set of finite
places `S : Finset (FinitePlace K)` outside which `W` has good reduction (`ellipticBadPlaces W ⊆ S`),
there exists an explicit `K`-isomorphic short Weierstrass model `W' = chg • W` with global
`𝓞 K`-integral coefficients (`W'.IsShortNF` and `W'.IsIntegral (𝓞 K)`) satisfying
`max (max (h_K(W.j)) (ellipticLogMinDiscr W)) (max (h_K(W'.a₄)) (h_K(W'.a₆))) ≤ C * |discr K|^{6 + ε} * (∏ v ∈ S, N(v))^{5 + ε}`. -/
theorem general_elliptic_polynomial_szpiro_and_effective_shafarevich
    (d_max : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K : Type u) [Field K] [NumberField K],
        Module.finrank ℚ K ≤ d_max →
        ∀ (W : WeierstrassCurve K) [W.IsElliptic]
          (S : Finset (FinitePlace K)),
          ellipticBadPlaces W ⊆ S →
          ∃ (chg : WeierstrassCurve.VariableChange K) (W' : WeierstrassCurve K),
            chg • W = W' ∧
            W'.IsShortNF ∧
            W'.IsIntegral (𝓞 K) ∧
            max (max (absoluteLogHeight W.j) (ellipticLogMinDiscr W))
              (max (absoluteLogHeight W'.a₄) (absoluteLogHeight W'.a₆)) ≤
                C * |(NumberField.discr K : ℝ)| ^ (6 + ε) *
                  (∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ (5 + ε) := by
  have hε12 : 0 < ε / 12 := by linarith
  obtain ⟨C_abc, hC_abc_pos, habc⟩ :=
    linear_discriminant_uniform_abc_eps_subexponential (6 * d_max) hε12 hε12
  let P_pref : ℝ :=
    ((6 : ℝ) ^ (216 * d_max ^ 2)) ^ (1 + ε / 12) *
      Real.exp ((ε / 6) * (d_max : ℝ) * Real.log 2)
  have hP_pref_pos : 0 < P_pref := by
    dsimp only [P_pref]
    exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)
  let C : ℝ := 78 * C_abc * P_pref + 576 * (d_max : ℝ) + 54 + 15 / ε
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC_pos, ?_⟩
  intro K _ _ hdeg W _ S hS
  let n_K : ℕ := Module.finrank ℚ K
  have hnK_ge1 : (1 : ℝ) ≤ (n_K : ℝ) := Nat.one_le_cast.mpr (finrank_rat_pos K)
  have hnK_rpos : (0 : ℝ) < (n_K : ℝ) := finrank_rat_cast_pos K
  have hnK_le_d : (n_K : ℝ) ≤ (d_max : ℝ) := by exact_mod_cast hdeg
  let D_K : ℝ := |(NumberField.discr K : ℝ)|
  have hDK_ge1 : (1 : ℝ) ≤ D_K := by
    have h1 : (1 : ℤ) ≤ |NumberField.discr K| := Int.one_le_abs (NumberField.discr_ne_zero K)
    dsimp only [D_K]
    rw [← Int.cast_abs]; exact_mod_cast h1
  have hDK_pos : 0 < D_K := zero_lt_one.trans_le hDK_ge1
  let N_S : ℝ := ∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
  have hv_ge1 : ∀ v : FinitePlace K, (1 : ℝ) ≤ (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
    fun v => by exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le
  have hNS_ge1 : 1 ≤ N_S := by
    have hnat : 1 ≤ ∏ v ∈ S, Ideal.absNorm v.maximalIdeal.asIdeal :=
      Finset.one_le_prod fun v _ =>
        (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le
    have hcast : ((1 : ℕ) : ℝ) ≤ ((∏ v ∈ S, Ideal.absNorm v.maximalIdeal.asIdeal : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    simpa [N_S, Nat.cast_prod] using hcast
  have hNS_pos : 0 < N_S := zero_lt_one.trans_le hNS_ge1
  have hn_cond_le_logNS : (n_K : ℝ) * ellipticLogRadConductor W ≤ Real.log N_S := by
    have hcond_sum :
        (n_K : ℝ) * ellipticLogRadConductor W =
          ∑ v ∈ ellipticBadPlaces W, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
      unfold ellipticLogRadConductor siegelLogConductor
      exact mul_div_cancel₀ _ hnK_rpos.ne'
    have hlog_prod :
        Real.log N_S = ∑ v ∈ S, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
      dsimp only [N_S]
      exact Real.log_prod fun v _ => (zero_lt_one.trans_le (hv_ge1 v)).ne'
    rw [hcond_sum, hlog_prod]
    exact Finset.sum_le_sum_of_subset_of_nonneg hS fun v _ _ =>
      Real.log_nonneg (hv_ge1 v)
  have hcond_le_logNS : ellipticLogRadConductor W ≤ Real.log N_S := by
    have hnn : 0 ≤ ellipticLogRadConductor W := ellipticLogRadConductor_nonneg W
    have h1 : ellipticLogRadConductor W ≤ (n_K : ℝ) * ellipticLogRadConductor W := by
      nlinarith
    exact h1.trans hn_cond_le_logNS
  have hexp5_cond_le :
      Real.exp (5 * (n_K : ℝ) * ellipticLogRadConductor W) ≤ N_S ^ (5 : ℝ) := by
    have h1 : 5 * (n_K : ℝ) * ellipticLogRadConductor W ≤ 5 * Real.log N_S := by
      linarith [hn_cond_le_logNS]
    calc
      Real.exp (5 * (n_K : ℝ) * ellipticLogRadConductor W)
        ≤ Real.exp (5 * Real.log N_S) := Real.exp_le_exp.mpr h1
      _ = N_S ^ (5 : ℝ) := by
          rw [Real.rpow_def_of_pos hNS_pos, mul_comm]
  obtain ⟨L, hFieldL, hNFL, hAlgKL, _, hm_le6, hmul_deg,
      lam, hlam0, hlam1, _, hjL_le, hrad_lam, hdiscr_L⟩ :=
    exists_twoTorsion_splitting_extension W
  letI : Field L := hFieldL
  letI : NumberField L := hNFL
  letI : Algebra K L := hAlgKL
  have hdegL : Module.finrank ℚ L ≤ 6 * d_max := by
    rw [hmul_deg]
    have : n_K * Module.finrank K L ≤ d_max * 6 := Nat.mul_le_mul hdeg hm_le6
    linarith
  have hnL_cast_le : (Module.finrank ℚ L : ℝ) ≤ 6 * (d_max : ℝ) := by
    exact_mod_cast hdegL
  have habc_lam := habc L hdegL lam hlam0 hlam1
  have hdiscrL_le_base :
      |(NumberField.discr L : ℝ)| ≤
        (6 : ℝ) ^ (216 * d_max ^ 2) * D_K ^ (6 : ℝ) * N_S ^ (5 : ℝ) := by
    have h6_pow : (6 : ℝ) ^ (216 * n_K ^ 2) ≤ (6 : ℝ) ^ (216 * d_max ^ 2) :=
      pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left 216 (Nat.pow_le_pow_left hdeg 2))
    have hDK_pow6 : D_K ^ (6 : ℕ) = D_K ^ (6 : ℝ) := (Real.rpow_natCast D_K 6).symm
    calc
      |(NumberField.discr L : ℝ)|
        ≤ (6 : ℝ) ^ (216 * n_K ^ 2) * D_K ^ (6 : ℕ) *
            Real.exp (5 * (n_K : ℝ) * ellipticLogRadConductor W) := hdiscr_L
      _ = (6 : ℝ) ^ (216 * n_K ^ 2) * D_K ^ (6 : ℝ) *
            Real.exp (5 * (n_K : ℝ) * ellipticLogRadConductor W) := by rw [hDK_pow6]
      _ ≤ (6 : ℝ) ^ (216 * d_max ^ 2) * D_K ^ (6 : ℝ) * N_S ^ (5 : ℝ) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_right h6_pow (Real.rpow_nonneg hDK_pos.le _))
            hexp5_cond_le (Real.exp_pos _).le
            (mul_nonneg (by positivity) (Real.rpow_nonneg hDK_pos.le _))
  have hdiscrL_rpow_le :
      |(NumberField.discr L : ℝ)| ^ (1 + ε / 12) ≤
        ((6 : ℝ) ^ (216 * d_max ^ 2)) ^ (1 + ε / 12) *
          D_K ^ (6 + ε / 2) * N_S ^ (5 + ε / 2) := by
    have hrpow :=
      Real.rpow_le_rpow (abs_nonneg _) hdiscrL_le_base (by linarith : 0 ≤ 1 + ε / 12)
    have hmul1 :
        ((6 : ℝ) ^ (216 * d_max ^ 2) * D_K ^ (6 : ℝ) * N_S ^ (5 : ℝ)) ^ (1 + ε / 12) =
          ((6 : ℝ) ^ (216 * d_max ^ 2)) ^ (1 + ε / 12) *
            (D_K ^ (6 : ℝ)) ^ (1 + ε / 12) * (N_S ^ (5 : ℝ)) ^ (1 + ε / 12) := by
      rw [Real.mul_rpow (mul_nonneg (by positivity) (Real.rpow_nonneg hDK_pos.le _))
            (Real.rpow_nonneg hNS_pos.le _),
        Real.mul_rpow (by positivity) (Real.rpow_nonneg hDK_pos.le _)]
    rw [hmul1, ← Real.rpow_mul hDK_pos.le, ← Real.rpow_mul hNS_pos.le] at hrpow
    have hexp_DK : (6 : ℝ) * (1 + ε / 12) = 6 + ε / 2 := by ring
    have hexp_NS : (5 : ℝ) * (1 + ε / 12) ≤ 5 + ε / 2 := by linarith
    rw [hexp_DK] at hrpow
    exact hrpow.trans
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hNS_ge1 hexp_NS)
        (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hDK_pos.le _)))
  have hexp_rad_le :
      Real.exp ((ε / 12) * logarithmicRadical lam) ≤
        Real.exp ((ε / 6) * (d_max : ℝ) * Real.log 2) * N_S ^ (ε / 2) := by
    have hlog2_nn : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
    have hrad_ub :
        logarithmicRadical lam ≤ Real.log N_S + 2 * (d_max : ℝ) * Real.log 2 := by
      calc
        logarithmicRadical lam
          ≤ (n_K : ℝ) * (ellipticLogRadConductor W + 2 * Real.log 2) := hrad_lam
        _ = (n_K : ℝ) * ellipticLogRadConductor W + 2 * (n_K : ℝ) * Real.log 2 := by ring
        _ ≤ Real.log N_S + 2 * (d_max : ℝ) * Real.log 2 :=
            add_le_add hn_cond_le_logNS
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hnK_le_d (by norm_num)) hlog2_nn)
    have hmul_ε :
        (ε / 12) * logarithmicRadical lam ≤
          (ε / 6) * (d_max : ℝ) * Real.log 2 + (ε / 12) * Real.log N_S := by
      nlinarith
    calc
      Real.exp ((ε / 12) * logarithmicRadical lam)
        ≤ Real.exp ((ε / 6) * (d_max : ℝ) * Real.log 2 + (ε / 12) * Real.log N_S) :=
          Real.exp_le_exp.mpr hmul_ε
      _ = Real.exp ((ε / 6) * (d_max : ℝ) * Real.log 2) * N_S ^ (ε / 12) := by
          rw [Real.exp_add, Real.rpow_def_of_pos hNS_pos, mul_comm (Real.log N_S)]
      _ ≤ Real.exp ((ε / 6) * (d_max : ℝ) * Real.log 2) * N_S ^ (ε / 2) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hNS_ge1 (by linarith))
            (Real.exp_pos _).le
  let M_main : ℝ := D_K ^ (6 + ε) * N_S ^ (5 + ε)
  have hDK_main_ge1 : 1 ≤ D_K ^ (6 + ε) := Real.one_le_rpow hDK_ge1 (by linarith)
  have hNS_main_ge1 : 1 ≤ N_S ^ (5 + ε) := Real.one_le_rpow hNS_ge1 (by linarith)
  have hM_main_ge1 : 1 ≤ M_main := one_le_mul_of_one_le_of_one_le hDK_main_ge1 hNS_main_ge1
  have hnL_hlam_le :
      (Module.finrank ℚ L : ℝ) * absoluteLogHeight lam ≤ C_abc * P_pref * M_main := by
    have hprod_le :
        |(NumberField.discr L : ℝ)| ^ (1 + ε / 12) *
            Real.exp ((ε / 12) * logarithmicRadical lam) ≤
          P_pref * M_main := by
      calc
        |(NumberField.discr L : ℝ)| ^ (1 + ε / 12) *
            Real.exp ((ε / 12) * logarithmicRadical lam)
          ≤ (((6 : ℝ) ^ (216 * d_max ^ 2)) ^ (1 + ε / 12) *
              D_K ^ (6 + ε / 2) * N_S ^ (5 + ε / 2)) *
              (Real.exp ((ε / 6) * (d_max : ℝ) * Real.log 2) * N_S ^ (ε / 2)) :=
            mul_le_mul hdiscrL_rpow_le hexp_rad_le (Real.exp_pos _).le
              (mul_nonneg
                (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hDK_pos.le _))
                (Real.rpow_nonneg hNS_pos.le _))
        _ = P_pref * (D_K ^ (6 + ε / 2) * (N_S ^ (5 + ε / 2) * N_S ^ (ε / 2))) := by
            dsimp only [P_pref]; ring
        _ = P_pref * (D_K ^ (6 + ε / 2) * N_S ^ (5 + ε)) := by
            rw [← Real.rpow_add hNS_pos]
            congr 3; ring
        _ ≤ P_pref * M_main :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow_of_exponent_le hDK_ge1 (by linarith))
                (Real.rpow_nonneg hNS_pos.le _))
              hP_pref_pos.le
    calc
      (Module.finrank ℚ L : ℝ) * absoluteLogHeight lam
        ≤ C_abc * (|(NumberField.discr L : ℝ)| ^ (1 + ε / 12) *
            Real.exp ((ε / 12) * logarithmicRadical lam)) := by
          have hrw :
              C_abc * |(NumberField.discr L : ℝ)| ^ (1 + ε / 12) *
                Real.exp ((ε / 12) * logarithmicRadical lam) =
              C_abc * (|(NumberField.discr L : ℝ)| ^ (1 + ε / 12) *
                Real.exp ((ε / 12) * logarithmicRadical lam)) := by ring
          exact habc_lam.trans_eq hrw
      _ ≤ C_abc * (P_pref * M_main) := mul_le_mul_of_nonneg_left hprod_le hC_abc_pos.le
      _ = C_abc * P_pref * M_main := by ring
  have hjK_le :
      absoluteLogHeight W.j ≤
        (26 * C_abc * P_pref + 192 * (d_max : ℝ)) * M_main := by
    have hdesc := absoluteLogHeight_le_baseChange (L := L) W.j
    have hnL_nn : (0 : ℝ) ≤ (Module.finrank ℚ L : ℝ) := Nat.cast_nonneg _
    have hstep1 :
        absoluteLogHeight W.j ≤
          26 * ((Module.finrank ℚ L : ℝ) * absoluteLogHeight lam) +
            32 * (Module.finrank ℚ L : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hjL_le (mul_nonneg zero_le_two hnL_nn)
      linarith [hdesc, hm]
    have hstep2 : 32 * (Module.finrank ℚ L : ℝ) ≤ 192 * (d_max : ℝ) * M_main := by
      calc
        32 * (Module.finrank ℚ L : ℝ)
          ≤ 32 * (6 * (d_max : ℝ)) := mul_le_mul_of_nonneg_left hnL_cast_le (by norm_num)
        _ = 192 * (d_max : ℝ) * 1 := by ring
        _ ≤ 192 * (d_max : ℝ) * M_main :=
            mul_le_mul_of_nonneg_left hM_main_ge1 (by positivity)
    linarith [hstep1, hnL_hlam_le, hstep2]
  obtain ⟨chg, W', hchg, hshort, hint, hmod⟩ := exists_integral_shortNF_model_height_le W
  have hmin := ellipticLogMinDiscr_le_j_add_conductor W
  have hdiv_logD :
      3 * Real.log D_K / (n_K : ℝ) ≤ 3 * Real.log D_K :=
    div_le_self (mul_nonneg (by norm_num) (Real.log_nonneg hDK_ge1)) hnK_ge1
  have hlogDK_le : 3 * Real.log D_K ≤ (3 / ε) * M_main := by
    have h := log_le_inv_mul_rpow hε hDK_ge1
    have hpow_le : D_K ^ ε ≤ D_K ^ (6 + ε) :=
      Real.rpow_le_rpow_of_exponent_le hDK_ge1 (by linarith)
    calc
      3 * Real.log D_K
        ≤ 3 * ((1 / ε) * D_K ^ ε) := mul_le_mul_of_nonneg_left h (by norm_num)
      _ = (3 / ε) * (D_K ^ ε * 1) := by ring
      _ ≤ (3 / ε) * M_main :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hpow_le hNS_main_ge1 zero_le_one (Real.rpow_nonneg hDK_pos.le _))
            (by positivity)
  have hlogNS_le : 12 * Real.log N_S ≤ (12 / ε) * M_main := by
    have h := log_le_inv_mul_rpow hε hNS_ge1
    have hpow_le : N_S ^ ε ≤ N_S ^ (5 + ε) :=
      Real.rpow_le_rpow_of_exponent_le hNS_ge1 (by linarith)
    calc
      12 * Real.log N_S
        ≤ 12 * ((1 / ε) * N_S ^ ε) := mul_le_mul_of_nonneg_left h (by norm_num)
      _ = (12 / ε) * (1 * N_S ^ ε) := by ring
      _ ≤ (12 / ε) * M_main :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hDK_main_ge1 hpow_le (Real.rpow_nonneg hNS_pos.le _)
              (Real.rpow_nonneg hDK_pos.le _))
            (by positivity)
  have h54_le : (54 : ℝ) ≤ 54 * M_main := by linarith
  have h_all :
      max (max (absoluteLogHeight W.j) (ellipticLogMinDiscr W))
        (max (absoluteLogHeight W'.a₄) (absoluteLogHeight W'.a₆)) ≤
          3 * Real.log D_K + 3 * absoluteLogHeight W.j + 12 * Real.log N_S + 54 := by
    have hj_nn : 0 ≤ absoluteLogHeight W.j := absoluteLogHeight_nonneg W.j
    have hmin_nn : 0 ≤ ellipticLogMinDiscr W := ellipticLogMinDiscr_nonneg W
    have hlogDK_nn : 0 ≤ Real.log D_K := Real.log_nonneg hDK_ge1
    have hlogNS_nn : 0 ≤ Real.log N_S := Real.log_nonneg hNS_ge1
    refine max_le (max_le ?_ ?_) ?_
    · linarith
    · linarith [hmin, hcond_le_logNS]
    · linarith [hmod, hdiv_logD, hmin, hcond_le_logNS]
  refine ⟨chg, W', hchg, hshort, hint, ?_⟩
  have hC_M :
      C * M_main =
        C * |(NumberField.discr K : ℝ)| ^ (6 + ε) *
          (∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ (5 + ε) := by
    dsimp only [M_main, D_K, N_S]; ring
  rw [← hC_M]
  dsimp only [C]
  have hdiv15 : (3 / ε) * M_main + (12 / ε) * M_main = (15 / ε) * M_main := by ring
  linarith [h_all, hjK_le, hlogDK_le, hlogNS_le, h54_le, hdiv15]

end TruthMines.SzpiroAndEffectiveShafarevich
