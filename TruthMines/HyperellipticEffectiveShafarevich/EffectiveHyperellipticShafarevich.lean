import TruthMines.SzpiroAndEffectiveShafarevich.WeierstrassMinimalDiscriminantAndModel
import TruthMines.HyperellipticEffectiveShafarevich.ThreeRootSplittingAndProjectiveInvariants

/-!
# Class-Number-Free Polynomial Effective Hyperelliptic Shafarevich Theorem for All Genera

This module proves the general-genus Effective Hyperelliptic Shafarevich height theorem for odd
Weierstrass hyperelliptic curves (hyperelliptic curves of genus `g ≥ 1` with a `K`-rational
Weierstrass point), improving Rafael von Känel's Theorem (i) (*J. Théor. Nombres Bordeaux*
**26**(2), 2014, 507–530, p. 511):

1. **Class-Number-Free Weighted Minkowski `𝓞 K`-Integral Depressed Model
   (`exists_integral_depressed_hyperelliptic_model_height_le`)**:
   For every genus `g ≥ 1` (`n = 2g + 1`), every algebraic number field `K`, every finite set of
   places `S : Finset (FinitePlace K)`, and every curve `W : OddHyperellipticCurve K g` having
   good reduction outside `S`, extracts via Minkowski's convex-body theorem on the weighted
   fractional ideal `𝔘 = ∏_v 𝔭_v^{-m_v}` (`m_v = min_{2 ≤ k ≤ n, c_k ≠ 0} ⌊ord_v(c_k) / (2k)⌋`)
   an explicit variable change `chg : OddHyperellipticChange K g` such that `W' = chg • W` is
   globally `𝓞 K`-integral and depressed (`W'.Q = 0` and `W'.P.coeff (2g) = 0`) with logarithmic
   Weil height bounded linearly in `log |discr K| / [K : ℚ]`, `siegelLogConductor S`, and
   `∑_{k=2}^n h_K(projectiveRootInvariant W.depressedCompletedPoly k)`, with **zero** dependence
   on class number `h_K` or unit regulator `R_K`.
2. **General-Genus Polynomial Effective Hyperelliptic Shafarevich Theorem
   (`odd_weierstrass_hyperelliptic_effective_shafarevich`)**:
   Combining `exists_integral_depressed_hyperelliptic_model_height_le` with
   `depressed_projective_invariants_height_bound` proves that for every genus `g ≥ 1`, degree
   bound `d_max : ℕ`, and `ε > 0`, there exists `C > 0` such that every `W : OddHyperellipticCurve K g`
   (`[K : ℚ] ≤ d_max`) with `W.HasGoodReductionOutside S` admits an isomorphic globally
   `𝓞 K`-integral depressed Weierstrass model `W' = chg • W` satisfying
   `∀ i : ℕ, absoluteLogHeight (W'.P.coeff i) ≤ C * |discr K|^{m_g + ε} * (∏ v ∈ S, N(v))^{m_g - 1 + ε}`
   with `m_g = (2g + 1)(2g)(2g - 1)`, eliminating von Känel's `(ν σ)^{5 ν σ}` prefactor and
   `λ_S = log₂ h_S` class-number exponent while lowering the `N_S` and `|discr K|` exponents from
   `3 m_g d²` and `(3/2) m_g d² (λ_S + 1)` to degree-independent `m_g - 1 + ε` and `m_g + ε`.
-/

set_option autoImplicit false

noncomputable section

open scoped Classical Finset BigOperators NumberField nonZeroDivisors Polynomial ENNReal NNReal
open NumberField Polynomial MeasureTheory
open TruthMines.NumberFieldSubexponentialAbc
open TruthMines.UniformAbcAndHyperbolicSiegelSubexponential
open TruthMines.SzpiroAndEffectiveShafarevich

namespace TruthMines.HyperellipticEffectiveShafarevich

/-! ## Section 1: Conductor Subadditivity, Shift Subleading Coefficients & Ultrametric Composition -/

lemma siegelLogConductor_union_le {K : Type*} [Field K] [NumberField K]
    (A B : Finset (FinitePlace K)) :
    siegelLogConductor (A ∪ B) ≤ siegelLogConductor A + siegelLogConductor B := by
  unfold siegelLogConductor
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (finrank_rat_cast_pos K).le
  have h1 := Finset.sum_union_inter
    (s₁ := A) (s₂ := B) (f := fun v => Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ))
  have h2 :
      0 ≤ ∑ v ∈ A ∩ B, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
    Finset.sum_nonneg fun v _ =>
      Real.log_nonneg (by exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le)
  linarith

lemma siegelLogConductor_sUnitSupport_natCast_le {K : Type*} [Field K] [NumberField K]
    {m : ℕ} (hm : m ≠ 0) :
    siegelLogConductor (sUnitSupport (m : K) (Nat.cast_ne_zero.mpr hm)) ≤ Real.log (m : ℝ) := by
  have hm_ne : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr hm
  let S_m := sUnitSupport (m : K) hm_ne
  have hd_pos : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := finrank_rat_cast_pos K
  unfold siegelLogConductor
  rw [div_le_iff₀ hd_pos]
  have hsum_le_ord :
      (∑ v ∈ S_m, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤
        ∑ v ∈ S_m,
          (ordPlace v (m : K) : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
    refine Finset.sum_le_sum fun v hv => ?_
    have hlog_nn : 0 ≤ Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le)
    have hord_nn : 0 ≤ ordPlace v (m : K) := by
      have hmZ : (m : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hm
      simpa using ordPlace_intCast_nonneg v hmZ
    have hord_ne : ordPlace v (m : K) ≠ 0 := by
      intro h0
      have hv1 := (finitePlace_eq_one_iff_ordPlace_eq_zero v hm_ne).mpr h0
      exact ((mem_sUnitSupport_iff hm_ne v).mp hv) hv1
    have hord_ge1 : (1 : ℝ) ≤ (ordPlace v (m : K) : ℝ) := by
      exact_mod_cast (show (1 : ℤ) ≤ ordPlace v (m : K) by omega)
    simpa using mul_le_mul_of_nonneg_right hord_ge1 hlog_nn
  have hpf_eq :
      (∑ v ∈ S_m,
          (ordPlace v (m : K) : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) =
        ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w (m : K)) := by
    have hpf := NumberField.prod_abs_eq_one hm_ne
    have hsupp : (fun v : FinitePlace K => v (m : K)).mulSupport ⊆ (S_m : Set (FinitePlace K)) := by
      intro v hv
      exact Finset.mem_coe.mpr ((mem_sUnitSupport_iff hm_ne v).mpr hv)
    rw [finprod_eq_prod_of_mulSupport_subset _ hsupp] at hpf
    have hw_pos : ∀ w : InfinitePlace K, 0 < w (m : K) := fun w => InfinitePlace.pos_iff.mpr hm_ne
    have hv_pos : ∀ v : FinitePlace K, 0 < v (m : K) := fun v => FinitePlace.pos_iff.mpr hm_ne
    have hlog := congrArg Real.log hpf
    rw [Real.log_one,
      Real.log_mul (Finset.prod_pos fun w _ => pow_pos (hw_pos w) _).ne'
        (Finset.prod_pos fun v _ => hv_pos v).ne',
      Real.log_prod (fun w _ => (pow_pos (hw_pos w) _).ne'),
      Real.log_prod (fun v _ => (hv_pos v).ne')] at hlog
    have hfin_rw :
        (∑ v ∈ S_m, Real.log (v (m : K))) =
          -∑ v ∈ S_m,
            (ordPlace v (m : K) : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [finitePlace_eq_absNorm_zpow_neg_ordPlace v hm_ne, Real.log_zpow]
      push_cast; ring
    have hinf_rw :
        (∑ w : InfinitePlace K, Real.log (w (m : K) ^ w.mult)) =
          ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w (m : K)) :=
      Finset.sum_congr rfl fun w _ => Real.log_pow _ _
    rw [hinf_rw, hfin_rw] at hlog
    linarith
  have hinf_le :
      (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w (m : K))) ≤
        Real.log (m : ℝ) * (Module.finrank ℚ K : ℝ) := by
    have hpt :
        ∀ w : InfinitePlace K,
          (w.mult : ℝ) * Real.log (w (m : K)) ≤ (w.mult : ℝ) * Real.log (m : ℝ) := by
      intro w
      exact mul_le_mul_of_nonneg_left
        (Real.log_le_log (InfinitePlace.pos_iff.mpr hm_ne) (infinitePlace_natCast_le w m))
        (Nat.cast_nonneg _)
    have hsum := Finset.sum_le_sum fun w (_ : w ∈ (Finset.univ : Finset (InfinitePlace K))) => hpt w
    rw [← Finset.sum_mul] at hsum
    have hmult : (∑ w : InfinitePlace K, (w.mult : ℝ)) = (Module.finrank ℚ K : ℝ) := by
      exact_mod_cast (InfinitePlace.sum_mult_eq (K := K))
    rw [hmult, mul_comm] at hsum
    exact hsum
  exact (hsum_le_ord.trans_eq hpf_eq).trans hinf_le

lemma coeff_X_add_C_pow_pred {F : Type*} [Field F] :
    ∀ (m : ℕ) (t : F), ((X + C t : F[X]) ^ (m + 1)).coeff m = ((m + 1 : ℕ) : F) * t
  | 0, t => by simp
  | m + 1, t => by
    rw [pow_succ ((X + C t : F[X])) (m + 1), mul_add, Polynomial.coeff_add,
      Polynomial.coeff_mul_X, coeff_X_add_C_pow_pred m t, Polynomial.coeff_mul_C]
    have hmon : ((X + C t : F[X]) ^ (m + 1)).Monic := (Polynomial.monic_X_add_C t).pow (m + 1)
    have hdeg : ((X + C t : F[X]) ^ (m + 1)).natDegree = m + 1 := by
      rw [(Polynomial.monic_X_add_C t).natDegree_pow (m + 1), Polynomial.natDegree_X_add_C, mul_one]
    have hlc : ((X + C t : F[X]) ^ (m + 1)).coeff (m + 1) = 1 := by
      have := hmon.leadingCoeff
      rwa [Polynomial.leadingCoeff, hdeg] at this
    rw [hlc]
    push_cast; ring

/-- For any monic polynomial `P : F[X]` of degree `n = P.natDegree ≥ 1` and any `t : F`,
`(P.comp (X + C t)).coeff (n - 1) = P.coeff (n - 1) + (n : F) * t`. -/
lemma coeff_comp_X_add_C_subleading {F : Type*} [Field F] {P : F[X]}
    (hmon : P.Monic) {n : ℕ} (hdeg : P.natDegree = n) (hn1 : 1 ≤ n) (t : F) :
    (P.comp (X + C t)).coeff (n - 1) = P.coeff (n - 1) + (n : F) * t := by
  have hsum_P := Polynomial.as_sum_range_C_mul_X_pow P
  rw [hdeg, Finset.sum_range_succ] at hsum_P
  have hn_succ : n = (n - 1) + 1 := by omega
  have hsplit_range :
      (∑ i ∈ Finset.range n, C (P.coeff i) * X ^ i) =
        (∑ i ∈ Finset.range (n - 1), C (P.coeff i) * X ^ i) +
          C (P.coeff (n - 1)) * X ^ (n - 1) := by
    conv_lhs => rw [hn_succ, Finset.sum_range_succ]
  have hlc : P.coeff n = 1 := by
    have := hmon.leadingCoeff
    rwa [Polynomial.leadingCoeff, hdeg] at this
  rw [hsplit_range, hlc, Polynomial.C_1, one_mul] at hsum_P
  have hcomp_sum :
      ∀ (m : ℕ),
        (∑ i ∈ Finset.range m, C (P.coeff i) * (X : F[X]) ^ i).comp (X + C t) =
          ∑ i ∈ Finset.range m, C (P.coeff i) * (X + C t) ^ i := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, Polynomial.add_comp, ih, Polynomial.mul_comp,
        Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp, Finset.sum_range_succ]
  conv_lhs => rw [hsum_P]
  rw [Polynomial.add_comp, Polynomial.add_comp, hcomp_sum (n - 1), Polynomial.mul_comp,
    Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.pow_comp,
    Polynomial.X_comp, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.finsetSum_coeff]
  have hlow_zero :
      (∑ i ∈ Finset.range (n - 1), (C (P.coeff i) * (X + C t) ^ i).coeff (n - 1)) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi_lt : i < n - 1 := Finset.mem_range.mp hi
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    have hmon_i : ((X + C t : F[X]) ^ i).Monic := (Polynomial.monic_X_add_C t).pow i
    have hdeg_i : ((X + C t : F[X]) ^ i).natDegree = i := by
      rw [(Polynomial.monic_X_add_C t).natDegree_pow i, Polynomial.natDegree_X_add_C, mul_one]
    exact (Polynomial.natDegree_C_mul_le _ _).trans_lt (hdeg_i.trans_lt hi_lt)
  have hmid :
      (C (P.coeff (n - 1)) * (X + C t) ^ (n - 1)).coeff (n - 1) = P.coeff (n - 1) := by
    rw [Polynomial.coeff_C_mul]
    have hmon_m : ((X + C t : F[X]) ^ (n - 1)).Monic := (Polynomial.monic_X_add_C t).pow (n - 1)
    have hdeg_m : ((X + C t : F[X]) ^ (n - 1)).natDegree = n - 1 := by
      rw [(Polynomial.monic_X_add_C t).natDegree_pow (n - 1), Polynomial.natDegree_X_add_C, mul_one]
    have hlc_m : ((X + C t : F[X]) ^ (n - 1)).coeff (n - 1) = 1 := by
      have := hmon_m.leadingCoeff
      rwa [Polynomial.leadingCoeff, hdeg_m] at this
    rw [hlc_m, mul_one]
  have htop : ((X + C t : F[X]) ^ n).coeff (n - 1) = (n : F) * t := by
    have h := coeff_X_add_C_pow_pred (n - 1) t
    rwa [← hn_succ] at h
  rw [hlow_zero, zero_add, hmid, htop]

/-- Ultrametric stability of `v`-integral polynomials under translation `P.comp (X + C t)` when
`v t ≤ 1`. -/
lemma finitePlace_comp_X_add_C_coeff_le_one {K : Type*} [Field K] [NumberField K]
    (v : FinitePlace K) {P : K[X]} (hP : ∀ i : ℕ, v (P.coeff i) ≤ 1)
    {t : K} (ht : v t ≤ 1) :
    ∀ i : ℕ, v ((P.comp (X + C t)).coeff i) ≤ 1 := by
  have hfinset_sum_le :
      ∀ {ι : Type} (A : Finset ι) (g : ι → K),
        (∀ a ∈ A, v (g a) ≤ 1) → v (∑ a ∈ A, g a) ≤ 1 := by
    intro ι A g
    induction A using Finset.cons_induction with
    | empty => intro _; simp
    | cons a B _ ih =>
      intro hAB
      rw [Finset.sum_cons]
      exact (FinitePlace.add_le v _ _).trans
        (max_le (hAB a (Finset.mem_cons_self a B))
          (ih fun b hb => hAB b (Finset.mem_cons_of_mem hb)))
  have hmul_poly :
      ∀ {Q₁ Q₂ : K[X]},
        (∀ i : ℕ, v (Q₁.coeff i) ≤ 1) →
        (∀ i : ℕ, v (Q₂.coeff i) ≤ 1) →
        ∀ i : ℕ, v ((Q₁ * Q₂).coeff i) ≤ 1 := by
    intro Q₁ Q₂ hQ₁ hQ₂ i
    rw [Polynomial.coeff_mul]
    refine hfinset_sum_le (Finset.antidiagonal i) _ fun p _ => ?_
    rw [map_mul]
    exact (mul_le_mul (hQ₁ p.1) (hQ₂ p.2) (apply_nonneg v _) zero_le_one).trans (by norm_num)
  have hlin_le : ∀ i : ℕ, v ((X + C t : K[X]).coeff i) ≤ 1 := by
    intro i
    rw [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C]
    refine (FinitePlace.add_le v _ _).trans (max_le ?_ ?_)
    · split_ifs <;> simp
    · split_ifs
      · exact ht
      · simp
  have hpow_le : ∀ (m : ℕ) (i : ℕ), v (((X + C t : K[X]) ^ m).coeff i) ≤ 1 := by
    intro m
    induction m with
    | zero =>
      intro i
      rw [pow_zero, Polynomial.coeff_one]
      split_ifs <;> simp
    | succ k ih =>
      intro i
      rw [pow_succ]
      exact hmul_poly ih hlin_le i
  have hcomp_eq :
      P.comp (X + C t) =
        ∑ j ∈ Finset.range (P.natDegree + 1), C (P.coeff j) * (X + C t) ^ j := by
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow P]
    have hrec :
        ∀ m : ℕ,
          (∑ j ∈ Finset.range m, C (P.coeff j) * (X : K[X]) ^ j).comp (X + C t) =
            ∑ j ∈ Finset.range m, C (P.coeff j) * (X + C t) ^ j := by
      intro m
      induction m with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, Polynomial.add_comp, ih, Polynomial.mul_comp,
          Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp, Finset.sum_range_succ]
    exact hrec (P.natDegree + 1)
  intro i
  rw [hcomp_eq, Polynomial.finsetSum_coeff]
  refine hfinset_sum_le (Finset.range (P.natDegree + 1)) _ fun j _ => ?_
  rw [Polynomial.coeff_C_mul, map_mul]
  exact (mul_le_mul (hP j) (hpow_le j i) (apply_nonneg v _) zero_le_one).trans (by norm_num)

/-- Every depressed monic separable polynomial `f₁ : F[X]` of degree `n ≥ 3`
(`f₁.coeff (n - 1) = 0`) has at least one nonzero coefficient `f₁.coeff (n - k) ≠ 0`
for `k ∈ Finset.Icc 2 n`. -/
lemma exists_mem_Icc_sub_coeff_ne_zero_of_depressed_separable {F : Type*} [Field F]
    {f₁ : F[X]} (hmon : f₁.Monic) (hsep : f₁.Separable)
    {n : ℕ} (hdeg : f₁.natDegree = n) (hn3 : 3 ≤ n) (hsub : f₁.coeff (n - 1) = 0) :
    ∃ k ∈ Finset.Icc 2 n, f₁.coeff (n - k) ≠ 0 := by
  by_contra hall
  push Not at hall
  have hf_eq : f₁ = X ^ n := by
    ext i
    rw [Polynomial.coeff_X_pow]
    by_cases hin : i = n
    · subst hin
      simp only [↓reduceIte]
      have := hmon.leadingCoeff
      rwa [Polynomial.leadingCoeff, hdeg] at this
    · simp only [hin, ↓reduceIte]
      by_cases hgt : n < i
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hgt)
      · by_cases hi1 : i = n - 1
        · rwa [hi1]
        · have hi_le : i ≤ n - 2 := by omega
          have hk_mem : n - i ∈ Finset.Icc 2 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          have hsub_eq : n - (n - i) = i := by omega
          simpa [hsub_eq] using hall (n - i) hk_mem
  obtain ⟨a, b, hab⟩ := hsep
  have hev := congrArg (Polynomial.eval (0 : F)) hab
  rw [hf_eq, Polynomial.derivative_X_pow, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    zero_pow (by omega : n ≠ 0), mul_zero, zero_add,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    zero_pow (by omega : n - 1 ≠ 0), mul_zero, mul_zero, Polynomial.eval_one] at hev
  exact zero_ne_one hev

/-! ## Section 2: Class-Number-Free Weighted Minkowski `𝓞 K`-Integral Depressed Model -/

universe u

set_option linter.style.haveILetI false in
set_option maxHeartbeats 800000 in
/-- **Class-Number-Free Weighted Minkowski `𝓞 K`-Integral Depressed Model Theorem**:
For every genus `g ≥ 1` (`n = 2g + 1`), every algebraic number field `K`, every finite set of
places `S : Finset (FinitePlace K)`, and every odd-degree hyperelliptic curve
`W : OddHyperellipticCurve K g` satisfying `W.HasGoodReductionOutside S`, there exists an explicit
variable change `chg : OddHyperellipticChange K g` such that `W' := chg • W` satisfies
`W'.IsDepressed` (`W'.Q = 0` and `W'.P.coeff (2g) = 0`), `W'.IsGlobalIntegral`, and
`∀ i : ℕ, absoluteLogHeight (W'.P.coeff i) ≤ (2 * (n : ℝ)) * (Real.log 3 + Real.log |(NumberField.discr K : ℝ)| / (2 * (Module.finrank ℚ K : ℝ)) + siegelLogConductor S + Real.log ((2 * n : ℕ) : ℝ) + (1 / ((n * (n - 1) : ℕ) : ℝ)) * ∑ k ∈ Finset.Icc 2 n, absoluteLogHeight (projectiveRootInvariant W.depressedCompletedPoly k))`. -/
theorem exists_integral_depressed_hyperelliptic_model_height_le
    {K : Type u} [Field K] [NumberField K] {g : ℕ} (hg : 1 ≤ g)
    (W : OddHyperellipticCurve K g) (S : Finset (FinitePlace K))
    (hgood : W.HasGoodReductionOutside S) :
    let n : ℕ := 2 * g + 1
    ∃ chg : OddHyperellipticChange K g,
      (chg • W).IsDepressed ∧
      (chg • W).IsGlobalIntegral ∧
      ∀ i : ℕ,
        absoluteLogHeight ((chg • W).P.coeff i) ≤
          (2 * (n : ℝ)) *
            (Real.log 3 +
              Real.log |(NumberField.discr K : ℝ)| / (2 * (Module.finrank ℚ K : ℝ)) +
              siegelLogConductor S +
              Real.log ((2 * n : ℕ) : ℝ) +
              (1 / ((n * (n - 1) : ℕ) : ℝ)) *
                ∑ k ∈ Finset.Icc 2 n,
                  absoluteLogHeight
                    (projectiveRootInvariant (OddHyperellipticChange.depressedCompletedPoly W) k)) := by
  intro n
  have hn3 : 3 ≤ n := by dsimp only [n]; omega
  let N_pairs : ℕ := n * (n - 1)
  have hN_pairs_pos : 0 < N_pairs := by
    dsimp only [N_pairs]
    exact Nat.mul_pos (by omega) (by omega)
  have hN_pairs_rpos : (0 : ℝ) < (N_pairs : ℝ) := by exact_mod_cast hN_pairs_pos
  let d : ℕ := Module.finrank ℚ K
  have hd_pos : 0 < d := Module.finrank_pos
  have hd_rpos : (0 : ℝ) < (d : ℝ) := finrank_rat_cast_pos K
  have hdiscr_ge1 : (1 : ℝ) ≤ |(NumberField.discr K : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |NumberField.discr K| := Int.one_le_abs (NumberField.discr_ne_zero K)
    rw [← Int.cast_abs]; exact_mod_cast h1
  have hdiscr_pos : 0 < |(NumberField.discr K : ℝ)| := zero_lt_one.trans_le hdiscr_ge1
  let f₁ : K[X] := OddHyperellipticChange.depressedCompletedPoly W
  have hf₁_mon : f₁.Monic := OddHyperellipticChange.depressedCompletedPoly_monic W
  have hf₁_sep : f₁.Separable := OddHyperellipticChange.depressedCompletedPoly_separable W
  have hf₁_deg : f₁.natDegree = n := OddHyperellipticChange.depressedCompletedPoly_natDegree W
  have hf₁_sub : f₁.coeff (n - 1) = 0 := by
    have hsub : n - 1 = 2 * g := by dsimp only [n]; omega
    rw [hsub]; exact OddHyperellipticChange.depressedCompletedPoly_coeff_two_mul_g W
  let Δ₁ : K := f₁.discr
  have hΔ₁ : Δ₁ ≠ 0 := by
    dsimp only [Δ₁, f₁]
    rw [OddHyperellipticChange.depressedCompletedPoly_discr W]
    exact W.completedPoly_discr_ne_zero
  -- 1. Nonempty index set `T_nz` of nonzero depressed coefficients and weighted exponent `m_exp v`
  let T_nz : Finset ℕ := (Finset.Icc 2 n).filter fun k => f₁.coeff (n - k) ≠ 0
  have hT_ne : T_nz.Nonempty := by
    obtain ⟨k, hk, hne⟩ :=
      exists_mem_Icc_sub_coeff_ne_zero_of_depressed_separable hf₁_mon hf₁_sep hf₁_deg hn3 hf₁_sub
    exact ⟨k, Finset.mem_filter.mpr ⟨hk, hne⟩⟩
  let m_exp : FinitePlace K → ℤ := fun v =>
    T_nz.inf' hT_ne fun k => ⌊(ordPlace v (f₁.coeff (n - k)) : ℝ) / (2 * (k : ℝ))⌋
  have hm_le_ord :
      ∀ (v : FinitePlace K) {k : ℕ}, k ∈ T_nz →
        2 * (k : ℤ) * m_exp v ≤ ordPlace v (f₁.coeff (n - k)) := by
    intro v k hk
    have hk_ge2 : 2 ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
    have h2k_pos : (0 : ℝ) < 2 * (k : ℝ) := by
      have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
      linarith
    have hinf_le :
        m_exp v ≤ ⌊(ordPlace v (f₁.coeff (n - k)) : ℝ) / (2 * (k : ℝ))⌋ :=
      Finset.inf'_le _ hk
    have hreal :
        (m_exp v : ℝ) ≤ (ordPlace v (f₁.coeff (n - k)) : ℝ) / (2 * (k : ℝ)) :=
      ( (Int.cast_le.mpr hinf_le).trans (Int.floor_le _) )
    have hmul : 2 * (k : ℝ) * (m_exp v : ℝ) ≤ (ordPlace v (f₁.coeff (n - k)) : ℝ) := by
      have h := (le_div_iff₀ h2k_pos).mp hreal
      linarith
    exact_mod_cast hmul
  have h2n_ne : ((2 * n : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let S_bad : Finset (FinitePlace K) := S ∪ sUnitSupport ((2 * n : ℕ) : K) h2n_ne
  let coeffSupp : ℕ → Finset (FinitePlace K) := fun k =>
    if hk : f₁.coeff (n - k) ≠ 0 then sUnitSupport (f₁.coeff (n - k)) hk else ∅
  let S_supp : Finset (FinitePlace K) :=
    S_bad ∪ sUnitSupport Δ₁ hΔ₁ ∪ T_nz.biUnion coeffSupp
  have hm_zero_outside : ∀ v : FinitePlace K, v ∉ S_supp → m_exp v = 0 := by
    intro v hv_not
    have hzero_k :
        ∀ k ∈ T_nz, ⌊(ordPlace v (f₁.coeff (n - k)) : ℝ) / (2 * (k : ℝ))⌋ = 0 := by
      intro k hk
      have hk_ne : f₁.coeff (n - k) ≠ 0 := (Finset.mem_filter.mp hk).2
      have hv_not_k : v ∉ sUnitSupport (f₁.coeff (n - k)) hk_ne := by
        intro hvk
        apply hv_not
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k, hk, ?_⟩)
        simpa [coeffSupp, hk_ne] using hvk
      rw [ordPlace_eq_zero_of_notMem_sUnitSupport hk_ne hv_not_k]
      simp
    refine le_antisymm ?_ ?_
    · obtain ⟨k₀, hk₀⟩ := hT_ne
      exact (Finset.inf'_le _ hk₀).trans_eq (hzero_k k₀ hk₀)
    · exact Finset.le_inf' hT_ne _ fun k hk => (hzero_k k hk).ge
  -- Helper for pure-scaling coefficients
  have hcomp_scale_coeff :
      ∀ (P : K[X]) (a : K) (j : ℕ), (P.comp (C a * X)).coeff j = P.coeff j * a ^ j := by
    intro P a j
    induction P using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, hp, hq, add_mul]
    | monomial m c =>
      rw [Polynomial.monomial_comp, mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul,
        Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_monomial]
      by_cases hmj : m = j
      · subst hmj; simp
      · simp [hmj, Ne.symm hmj]
  -- 2. Zero-floor-loss local bound outside `S_bad`
  have hm_outside_Sbad :
      ∀ v : FinitePlace K, v ∉ S_bad →
        -(2 * (N_pairs : ℤ)) * m_exp v ≤ -ordPlace v Δ₁ := by
    intro v hv_not_bad
    have hv_notS : v ∉ S := fun h => hv_not_bad (Finset.mem_union_left _ h)
    have hv_not2n : v ∉ sUnitSupport ((2 * n : ℕ) : K) h2n_ne :=
      fun h => hv_not_bad (Finset.mem_union_right _ h)
    have hv2n : v ((2 * n : ℕ) : K) = 1 :=
      by_contra fun hne => hv_not2n ((mem_sUnitSupport_iff h2n_ne v).mpr hne)
    have hv_nat_le1 : ∀ m : ℕ, v (m : K) ≤ 1 := fun m => by
      have hcoe : (m : K) = algebraMap (𝓞 K) K (m : 𝓞 K) := by norm_cast
      rw [hcoe, ← FinitePlace.norm_embedding_eq]
      exact FinitePlace.norm_le_one K v.maximalIdeal (m : 𝓞 K)
    have hv2_le1 : v (2 : K) ≤ 1 := by simpa using hv_nat_le1 2
    have hvn_le1 : v (n : K) ≤ 1 := hv_nat_le1 n
    have hv2_pos : 0 < v (2 : K) := FinitePlace.pos_iff.mpr two_ne_zero
    have hvn_pos : 0 < v (n : K) := FinitePlace.pos_iff.mpr (Nat.cast_ne_zero.mpr (by omega))
    have hv2_mul_vn : v (2 : K) * v (n : K) = 1 := by
      rw [← map_mul]
      simpa [Nat.cast_mul] using hv2n
    have hv2 : v (2 : K) = 1 := by nlinarith
    have hvn : v (n : K) = 1 := by nlinarith
    obtain ⟨chg, hg_coeff, hg_discr⟩ :=
      W.exists_local_completedPoly_unit_discr_of_hasGoodReductionAt (hgood v hv_notS) hv2
    let u_v : K := (chg.u : K)
    have hu_v : u_v ≠ 0 := chg.u.ne_zero
    let a_v : K := u_v ^ 2
    have ha_v : a_v ≠ 0 := pow_ne_zero 2 hu_v
    let δ_v : K := chg.r - OddHyperellipticChange.traceCenter W
    let t_v : K := a_v⁻¹ * δ_v
    let f_1v : K[X] := affineScalePoly f₁ a_v 0
    let g_v : K[X] := (chg • W).completedPoly
    have hgv_eq_scale : g_v = affineScalePoly f₁ a_v δ_v := by
      dsimp only [g_v, f₁, a_v, u_v, δ_v]
      rw [OddHyperellipticChange.smul_completedPoly,
        OddHyperellipticChange.depressedCompletedPoly_eq_affineScale W,
        affineScalePoly_comp_mul W.completedPoly ha_v one_ne_zero
          (chg.r - OddHyperellipticChange.traceCenter W)
          (OddHyperellipticChange.traceCenter W),
        one_mul, one_mul, sub_add_cancel]
    have hgv_comp : g_v = f_1v.comp (X + C t_v) := by
      have h1 : f_1v.comp (X + C t_v) = affineScalePoly f_1v 1 t_v := by
        unfold affineScalePoly; simp
      rw [h1]
      dsimp only [f_1v]
      rw [affineScalePoly_comp_mul f₁ one_ne_zero ha_v t_v 0, mul_one, add_zero]
      dsimp only [t_v]
      rw [mul_inv_cancel_left₀ ha_v, hgv_eq_scale]
    have hf1v_mon : f_1v.Monic := affineScalePoly_monic hf₁_mon ha_v 0
    have hf1v_deg : f_1v.natDegree = n := by
      dsimp only [f_1v]; rw [affineScalePoly_natDegree f₁ ha_v 0, hf₁_deg]
    have hf1v_sub : f_1v.coeff (n - 1) = 0 := by
      dsimp only [f_1v, affineScalePoly]
      rw [hf₁_deg, Polynomial.C_0, add_zero, Polynomial.coeff_C_mul,
        hcomp_scale_coeff f₁ a_v (n - 1), hf₁_sub, zero_mul, mul_zero]
    have hgv_sub : g_v.coeff (n - 1) = (n : K) * t_v := by
      rw [hgv_comp, coeff_comp_X_add_C_subleading hf1v_mon hf1v_deg (by omega) t_v,
        hf1v_sub, zero_add]
    have hvt_le1 : v t_v ≤ 1 := by
      have h1 : v (g_v.coeff (n - 1)) ≤ 1 := hg_coeff (n - 1)
      rwa [hgv_sub, map_mul, hvn, one_mul] at h1
    have hf1v_back : f_1v = g_v.comp (X + C (-t_v)) := by
      rw [hgv_comp, Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp,
        Polynomial.C_comp]
      have hlin : X + C (-t_v) + C t_v = (X : K[X]) := by
        rw [add_assoc, ← Polynomial.C_add, neg_add_cancel, Polynomial.C_0, add_zero]
      rw [hlin, Polynomial.comp_X]
    have hf1v_int : ∀ i : ℕ, v (f_1v.coeff i) ≤ 1 := by
      rw [hf1v_back]
      exact finitePlace_comp_X_add_C_coeff_le_one v hg_coeff
        (by rw [map_neg_eq_map]; exact hvt_le1)
    -- Deduce `ordPlace v u_v ≤ m_exp v`
    let r_v : ℤ := ordPlace v u_v
    have hord_uv_inv : ordPlace v (u_v⁻¹) = -r_v := by
      have h1 := ordPlace_mul v hu_v (inv_ne_zero hu_v)
      rw [mul_inv_cancel₀ hu_v,
        ordPlace_eq_zero_of_notMem_sUnitSupport one_ne_zero (by simp [mem_sUnitSupport_iff])] at h1
      dsimp only [r_v]; omega
    have hrv_le_m : r_v ≤ m_exp v := by
      refine Finset.le_inf' hT_ne _ fun k hk => ?_
      have hk_le_n : k ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2
      have hk_ge2 : 2 ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
      have hck_ne : f₁.coeff (n - k) ≠ 0 := (Finset.mem_filter.mp hk).2
      have hf1v_ck_eq : f_1v.coeff (n - k) = (u_v⁻¹) ^ (2 * k) * f₁.coeff (n - k) := by
        dsimp only [f_1v, affineScalePoly, a_v]
        rw [hf₁_deg, Polynomial.C_0, add_zero, Polynomial.coeff_C_mul,
          hcomp_scale_coeff f₁ (u_v ^ 2) (n - k)]
        have hsplit : ((u_v ^ 2)⁻¹) ^ n = ((u_v ^ 2)⁻¹) ^ k * ((u_v ^ 2)⁻¹) ^ (n - k) := by
          rw [← pow_add, Nat.add_sub_of_le hk_le_n]
        rw [hsplit, mul_comm (f₁.coeff (n - k)), mul_assoc (((u_v ^ 2)⁻¹) ^ k),
          ← mul_assoc (((u_v ^ 2)⁻¹) ^ (n - k)), ← mul_pow, inv_mul_cancel₀ ha_v, one_pow,
          one_mul, inv_pow, ← pow_mul, inv_pow]
      have hf1v_ck_ne : f_1v.coeff (n - k) ≠ 0 := by
        rw [hf1v_ck_eq]
        exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hu_v)) hck_ne
      have hord_nn : 0 ≤ ordPlace v (f_1v.coeff (n - k)) :=
        (finitePlace_le_one_iff_ordPlace_nonneg v hf1v_ck_ne).mp (hf1v_int (n - k))
      rw [hf1v_ck_eq, ordPlace_mul v (pow_ne_zero _ (inv_ne_zero hu_v)) hck_ne,
        ordPlace_pow v (inv_ne_zero hu_v) (2 * k), hord_uv_inv] at hord_nn
      have h2kr : 2 * (k : ℤ) * r_v ≤ ordPlace v (f₁.coeff (n - k)) := by
        push_cast at hord_nn; linarith
      refine Int.le_floor.mpr ?_
      have h2k_pos : (0 : ℝ) < 2 * (k : ℝ) := by
        have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
        linarith
      rw [le_div_iff₀ h2k_pos]
      have hr : (2 : ℝ) * (k : ℝ) * (r_v : ℝ) ≤ (ordPlace v (f₁.coeff (n - k)) : ℝ) := by
        exact_mod_cast h2kr
      linarith
    have hgv_discr_eq : g_v.discr = (u_v⁻¹) ^ (2 * N_pairs) * Δ₁ := by
      rw [hgv_eq_scale, affineScalePoly_discr hf₁_mon hf₁_sep (by rw [hf₁_deg]; omega) ha_v δ_v,
        hf₁_deg]
      dsimp only [a_v, N_pairs, Δ₁]
      rw [inv_pow, ← pow_mul, inv_pow]
    have hgv_discr_ne : g_v.discr ≠ 0 := by
      rw [hgv_discr_eq]
      exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hu_v)) hΔ₁
    have hord_gv_discr : ordPlace v g_v.discr = 0 :=
      (finitePlace_eq_one_iff_ordPlace_eq_zero v hgv_discr_ne).mp hg_discr
    rw [hgv_discr_eq, ordPlace_mul v (pow_ne_zero _ (inv_ne_zero hu_v)) hΔ₁,
      ordPlace_pow v (inv_ne_zero hu_v) (2 * N_pairs), hord_uv_inv] at hord_gv_discr
    have hrel : ordPlace v Δ₁ = 2 * (N_pairs : ℤ) * r_v := by
      push_cast at hord_gv_discr; linarith
    have hmul_le : 2 * (N_pairs : ℤ) * r_v ≤ 2 * (N_pairs : ℤ) * m_exp v :=
      Int.mul_le_mul_of_nonneg_left hrv_le_m (by positivity)
    linarith
  -- 3. Floor-loss bound inside `S_bad` via `projectiveRootInvariant f₁ k_v`
  have hm_inside_Sbad :
      ∀ v : FinitePlace K,
        (2 * (N_pairs : ℝ)) *
            (((-m_exp v : ℤ) : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤
          -(ordPlace v Δ₁ : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) +
            (2 * (N_pairs : ℝ)) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) +
            ∑ k ∈ Finset.Icc 2 n,
              Real.posLog (v (projectiveRootInvariant f₁ k)) := by
    intro v
    have hlog_nn : 0 ≤ Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le)
    have hex_min :
        ∃ k_v ∈ T_nz,
          m_exp v = ⌊(ordPlace v (f₁.coeff (n - k_v)) : ℝ) / (2 * (k_v : ℝ))⌋ :=
      Finset.exists_mem_eq_inf' hT_ne fun k =>
        ⌊(ordPlace v (f₁.coeff (n - k)) : ℝ) / (2 * (k : ℝ))⌋
    obtain ⟨k_v, hkv_T, hkv_eq⟩ := hex_min
    have hkv_Icc : k_v ∈ Finset.Icc 2 n := (Finset.mem_filter.mp hkv_T).1
    have hkv_ge2 : 2 ≤ k_v := (Finset.mem_Icc.mp hkv_Icc).1
    have hkv_rpos : (0 : ℝ) < (k_v : ℝ) := by exact_mod_cast (show 0 < k_v by omega)
    have hkv_ge1 : (1 : ℝ) ≤ (k_v : ℝ) := by exact_mod_cast (show 1 ≤ k_v by omega)
    have hck_ne : f₁.coeff (n - k_v) ≠ 0 := (Finset.mem_filter.mp hkv_T).2
    let J_kv : K := projectiveRootInvariant f₁ k_v
    have hJ_eq : (f₁.coeff (n - k_v)) ^ N_pairs = Δ₁ ^ k_v * J_kv := by
      dsimp only [J_kv, projectiveRootInvariant, N_pairs, Δ₁]
      rw [hf₁_deg, mul_div_cancel₀ _ (pow_ne_zero k_v hΔ₁)]
    have hJ_ne : J_kv ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hJ_eq
      exact pow_ne_zero N_pairs hck_ne hJ_eq
    have hord_id :
        (N_pairs : ℤ) * ordPlace v (f₁.coeff (n - k_v)) =
          (k_v : ℤ) * ordPlace v Δ₁ + ordPlace v J_kv := by
      have h1 := congrArg (ordPlace v) hJ_eq
      rw [ordPlace_pow v hck_ne N_pairs, ordPlace_mul v (pow_ne_zero k_v hΔ₁) hJ_ne,
        ordPlace_pow v hΔ₁ k_v] at h1
      exact h1
    have hfloor_gt :
        (ordPlace v (f₁.coeff (n - k_v)) : ℝ) / (2 * (k_v : ℝ)) - 1 < (m_exp v : ℝ) := by
      rw [hkv_eq]; exact Int.sub_one_lt_floor _
    have hneg_m_le :
        (2 * (N_pairs : ℝ)) * ((-m_exp v : ℤ) : ℝ) ≤
          -(ordPlace v Δ₁ : ℝ) + 2 * (N_pairs : ℝ) +
            ((max (0 : ℤ) (-ordPlace v J_kv) : ℤ) : ℝ) := by
      have hord_real :
          (N_pairs : ℝ) * (ordPlace v (f₁.coeff (n - k_v)) : ℝ) =
            (k_v : ℝ) * (ordPlace v Δ₁ : ℝ) + (ordPlace v J_kv : ℝ) := by
        exact_mod_cast hord_id
      have h1 :
          (2 * (N_pairs : ℝ)) * ((-m_exp v : ℤ) : ℝ) ≤
            2 * (N_pairs : ℝ) -
              ((N_pairs : ℝ) * (ordPlace v (f₁.coeff (n - k_v)) : ℝ)) / (k_v : ℝ) := by
        have hm_mul := mul_lt_mul_of_pos_left hfloor_gt (by positivity : (0 : ℝ) < 2 * (N_pairs : ℝ))
        have hsimpl :
            (2 * (N_pairs : ℝ)) * ((ordPlace v (f₁.coeff (n - k_v)) : ℝ) / (2 * (k_v : ℝ)) - 1) =
              ((N_pairs : ℝ) * (ordPlace v (f₁.coeff (n - k_v)) : ℝ)) / (k_v : ℝ) -
                2 * (N_pairs : ℝ) := by
          field_simp [hkv_rpos.ne']
        rw [hsimpl] at hm_mul
        push_cast at hm_mul ⊢
        linarith
      have h2 :
          ((N_pairs : ℝ) * (ordPlace v (f₁.coeff (n - k_v)) : ℝ)) / (k_v : ℝ) =
            (ordPlace v Δ₁ : ℝ) + (ordPlace v J_kv : ℝ) / (k_v : ℝ) := by
        rw [hord_real, add_div, mul_div_cancel_left₀ _ hkv_rpos.ne']
      have h3 :
          -(ordPlace v J_kv : ℝ) / (k_v : ℝ) ≤
            ((max (0 : ℤ) (-ordPlace v J_kv) : ℤ) : ℝ) := by
        have hmax_nn : (0 : ℝ) ≤ ((max (0 : ℤ) (-ordPlace v J_kv) : ℤ) : ℝ) := by
          exact_mod_cast le_max_left (0 : ℤ) (-ordPlace v J_kv)
        have hle_max : -(ordPlace v J_kv : ℝ) ≤ ((max (0 : ℤ) (-ordPlace v J_kv) : ℤ) : ℝ) := by
          have : (-ordPlace v J_kv : ℤ) ≤ max (0 : ℤ) (-ordPlace v J_kv) := le_max_right _ _
          exact_mod_cast this
        rw [div_le_iff₀ hkv_rpos]
        nlinarith
      rw [neg_div] at h3
      linarith
    have hmul_log := mul_le_mul_of_nonneg_right hneg_m_le hlog_nn
    have hpos_kv :
        ((max (0 : ℤ) (-ordPlace v J_kv) : ℤ) : ℝ) *
            Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) =
          Real.posLog (v J_kv) :=
      max_zero_neg_ordPlace_mul_log_eq_posLog v hJ_ne
    have hle_sum :
        Real.posLog (v J_kv) ≤
          ∑ k ∈ Finset.Icc 2 n, Real.posLog (v (projectiveRootInvariant f₁ k)) :=
      Finset.single_le_sum (f := fun k => Real.posLog (v (projectiveRootInvariant f₁ k)))
        (fun _ _ => Real.posLog_nonneg) hkv_Icc
    linarith
  -- 4. Fractional ideal `𝔘` and log-norm bound via the Product Formula on `Δ₁`
  let 𝔘 : (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
    ∏ v ∈ S_supp, (primeUnitIdeal v) ^ (-m_exp v)
  let L_norm : ℝ :=
    ∑ v ∈ S_supp, ((-m_exp v : ℤ) : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
  have hL_norm_bound :
      (2 * (N_pairs : ℝ)) * L_norm ≤
        -(∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w Δ₁)) +
          (2 * (N_pairs : ℝ)) * ((d : ℝ) * siegelLogConductor S_bad) +
          (d : ℝ) * ∑ k ∈ Finset.Icc 2 n,
            absoluteLogHeight (projectiveRootInvariant f₁ k) := by
    have hsplit_sum :
        (2 * (N_pairs : ℝ)) * L_norm ≤
          (∑ v ∈ S_supp,
              -(ordPlace v Δ₁ : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) +
            (∑ v ∈ S_bad,
              ((2 * (N_pairs : ℝ)) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) +
                ∑ k ∈ Finset.Icc 2 n,
                  Real.posLog (v (projectiveRootInvariant f₁ k)))) := by
      dsimp only [L_norm]
      rw [Finset.mul_sum]
      let extra : FinitePlace K → ℝ := fun v =>
        if v ∈ S_bad then
          (2 * (N_pairs : ℝ)) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) +
            ∑ k ∈ Finset.Icc 2 n, Real.posLog (v (projectiveRootInvariant f₁ k))
        else 0
      have hper_v :
          ∀ v ∈ S_supp,
            (2 * (N_pairs : ℝ)) *
                (((-m_exp v : ℤ) : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤
              -(ordPlace v Δ₁ : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) +
                extra v := by
        intro v _
        dsimp only [extra]
        by_cases hv : v ∈ S_bad
        · simp only [hv, ↓reduceIte]
          simpa only [add_assoc] using hm_inside_Sbad v
        · simp only [hv, ↓reduceIte, add_zero]
          have hlog_nn : 0 ≤ Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
            Real.log_nonneg (by exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le)
          have h1 : (-(2 * (N_pairs : ℤ)) * m_exp v : ℝ) ≤ (-ordPlace v Δ₁ : ℝ) := by
            exact_mod_cast hm_outside_Sbad v hv
          have hm := mul_le_mul_of_nonneg_right h1 hlog_nn
          push_cast at hm ⊢
          linarith
      have hsum1 := (Finset.sum_le_sum hper_v).trans_eq (Finset.sum_add_distrib)
      have hsub_bad : S_bad ⊆ S_supp :=
        Finset.subset_union_left.trans Finset.subset_union_left
      have hextra_eq :
          (∑ v ∈ S_supp, extra v) =
            ∑ v ∈ S_bad,
              ((2 * (N_pairs : ℝ)) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) +
                ∑ k ∈ Finset.Icc 2 n, Real.posLog (v (projectiveRootInvariant f₁ k))) := by
        rw [← Finset.sum_subset hsub_bad (fun v _ hv => by simp [extra, hv])]
        refine Finset.sum_congr rfl fun v hv => by simp [extra, hv]
      rwa [hextra_eq] at hsum1
    have hpf_Δ₁ :
        (∑ v ∈ S_supp,
            (ordPlace v Δ₁ : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) =
          ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w Δ₁) := by
      have hpf := NumberField.prod_abs_eq_one hΔ₁
      have hsub_Δ : sUnitSupport Δ₁ hΔ₁ ⊆ S_supp :=
        Finset.subset_union_right.trans Finset.subset_union_left
      have hsupp : (fun v : FinitePlace K => v Δ₁).mulSupport ⊆ (S_supp : Set (FinitePlace K)) := by
        intro v hv
        exact Finset.mem_coe.mpr (hsub_Δ ((mem_sUnitSupport_iff hΔ₁ v).mpr hv))
      rw [finprod_eq_prod_of_mulSupport_subset _ hsupp] at hpf
      have hw_pos : ∀ w : InfinitePlace K, 0 < w Δ₁ := fun w => InfinitePlace.pos_iff.mpr hΔ₁
      have hv_pos : ∀ v : FinitePlace K, 0 < v Δ₁ := fun v => FinitePlace.pos_iff.mpr hΔ₁
      have hlog := congrArg Real.log hpf
      rw [Real.log_one,
        Real.log_mul (Finset.prod_pos fun w _ => pow_pos (hw_pos w) _).ne'
          (Finset.prod_pos fun v _ => hv_pos v).ne',
        Real.log_prod (fun w _ => (pow_pos (hw_pos w) _).ne'),
        Real.log_prod (fun v _ => (hv_pos v).ne')] at hlog
      have hfin_rw :
          (∑ v ∈ S_supp, Real.log (v Δ₁)) =
            -∑ v ∈ S_supp,
              (ordPlace v Δ₁ : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [finitePlace_eq_absNorm_zpow_neg_ordPlace v hΔ₁, Real.log_zpow]
        push_cast; ring
      have hinf_rw :
          (∑ w : InfinitePlace K, Real.log (w Δ₁ ^ w.mult)) =
            ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w Δ₁) :=
        Finset.sum_congr rfl fun w _ => Real.log_pow _ _
      rw [hinf_rw, hfin_rw] at hlog
      linarith
    have hneg_sum :
        (∑ v ∈ S_supp,
            -(ordPlace v Δ₁ : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) =
          -(∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w Δ₁)) := by
      have h1 :
          (∑ v ∈ S_supp,
              -(ordPlace v Δ₁ : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) =
            -(∑ v ∈ S_supp,
              (ordPlace v Δ₁ : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun _ _ => by ring
      rw [h1, hpf_Δ₁]
    have hcond_Sbad :
        (∑ v ∈ S_bad,
            (2 * (N_pairs : ℝ)) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) =
          (2 * (N_pairs : ℝ)) * ((d : ℝ) * siegelLogConductor S_bad) := by
      rw [← Finset.mul_sum]
      congr 1
      unfold siegelLogConductor
      dsimp only [d]
      exact (mul_div_cancel₀ _ hd_rpos.ne').symm
    have hJ_fin_sum :
        (∑ v ∈ S_bad, ∑ k ∈ Finset.Icc 2 n,
            Real.posLog (v (projectiveRootInvariant f₁ k))) ≤
          (d : ℝ) * ∑ k ∈ Finset.Icc 2 n,
            absoluteLogHeight (projectiveRootInvariant f₁ k) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      exact (sum_posLog_finitePlace_le_logHeight₁ S_bad _).trans
        (le_of_eq (logHeight₁_eq_finrank_mul_absoluteLogHeight _))
    rw [Finset.sum_add_distrib, hneg_sum, hcond_Sbad] at hsplit_sum
    linarith
  -- 5. Archimedean invariant scale `M_arch w = max_{k ∈ T_nz} w(c_k)^{1/(2k)}`
  let M_arch : InfinitePlace K → ℝ := fun w =>
    T_nz.sup' hT_ne fun k => (w (f₁.coeff (n - k))) ^ (1 / (2 * (k : ℝ)))
  have hM_pos : ∀ w : InfinitePlace K, 0 < M_arch w := by
    intro w
    obtain ⟨k₀, hk₀⟩ := hT_ne
    have hck₀ : f₁.coeff (n - k₀) ≠ 0 := (Finset.mem_filter.mp hk₀).2
    exact lt_of_lt_of_le
      (Real.rpow_pos_of_pos (InfinitePlace.pos_iff.mpr hck₀) _)
      (Finset.le_sup' (fun k => (w (f₁.coeff (n - k))) ^ (1 / (2 * (k : ℝ)))) hk₀)
  have hM_coeff :
      ∀ (w : InfinitePlace K) {k : ℕ}, k ∈ Finset.Icc 2 n →
        w (f₁.coeff (n - k)) ≤ (M_arch w) ^ (2 * k) := by
    intro w k hk
    by_cases hck : f₁.coeff (n - k) = 0
    · rw [hck, map_zero]
      exact pow_nonneg (hM_pos w).le _
    · have hk_T : k ∈ T_nz := Finset.mem_filter.mpr ⟨hk, hck⟩
      have hk_ge2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
      have h2k_ne : (2 * (k : ℝ)) ≠ 0 := by
        have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
        linarith
      have h1 : (w (f₁.coeff (n - k))) ^ (1 / (2 * (k : ℝ))) ≤ M_arch w :=
        Finset.le_sup' (fun j => (w (f₁.coeff (n - j))) ^ (1 / (2 * (j : ℝ)))) hk_T
      have h2 := pow_le_pow_left₀ (Real.rpow_nonneg (apply_nonneg w _) _) h1 (2 * k)
      have h3 : (((w (f₁.coeff (n - k))) ^ (1 / (2 * (k : ℝ)))) ^ (2 * k)) =
          w (f₁.coeff (n - k)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (apply_nonneg w _)]
        have hexp : (1 / (2 * (k : ℝ))) * ((2 * k : ℕ) : ℝ) = 1 := by
          push_cast; field_simp [h2k_ne]
        rw [hexp, Real.rpow_one]
      rwa [h3] at h2
  have hM_log_bound :
      ∀ w : InfinitePlace K,
        (2 * (N_pairs : ℝ)) * Real.log (M_arch w) ≤
          Real.log (w Δ₁) +
            ∑ k ∈ Finset.Icc 2 n, Real.posLog (w (projectiveRootInvariant f₁ k)) := by
    intro w
    obtain ⟨k_w, hkw_T, hkw_eq⟩ :=
      Finset.exists_mem_eq_sup' hT_ne (fun k => (w (f₁.coeff (n - k))) ^ (1 / (2 * (k : ℝ))))
    have hkw_Icc : k_w ∈ Finset.Icc 2 n := (Finset.mem_filter.mp hkw_T).1
    have hkw_ge2 : 2 ≤ k_w := (Finset.mem_Icc.mp hkw_Icc).1
    have hkw_rpos : (0 : ℝ) < (k_w : ℝ) := by exact_mod_cast (show 0 < k_w by omega)
    have hkw_ge1 : (1 : ℝ) ≤ (k_w : ℝ) := by exact_mod_cast (show 1 ≤ k_w by omega)
    have hck_ne : f₁.coeff (n - k_w) ≠ 0 := (Finset.mem_filter.mp hkw_T).2
    have hw_ck_pos : 0 < w (f₁.coeff (n - k_w)) := InfinitePlace.pos_iff.mpr hck_ne
    have hw_Δ_pos : 0 < w Δ₁ := InfinitePlace.pos_iff.mpr hΔ₁
    let J_kw : K := projectiveRootInvariant f₁ k_w
    have hJ_eq : (f₁.coeff (n - k_w)) ^ N_pairs = Δ₁ ^ k_w * J_kw := by
      dsimp only [J_kw, projectiveRootInvariant, N_pairs, Δ₁]
      rw [hf₁_deg, mul_div_cancel₀ _ (pow_ne_zero k_w hΔ₁)]
    have hJ_ne : J_kw ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hJ_eq
      exact pow_ne_zero N_pairs hck_ne hJ_eq
    have hw_J_pos : 0 < w J_kw := InfinitePlace.pos_iff.mpr hJ_ne
    have hlog_M :
        (2 * (N_pairs : ℝ)) * Real.log (M_arch w) =
          ((N_pairs : ℝ) * Real.log (w (f₁.coeff (n - k_w)))) / (k_w : ℝ) := by
      change (2 * (N_pairs : ℝ)) *
        Real.log (T_nz.sup' hT_ne fun k => (w (f₁.coeff (n - k))) ^ (1 / (2 * (k : ℝ)))) = _
      rw [hkw_eq, Real.log_rpow hw_ck_pos]
      field_simp [hkw_rpos.ne']
    have hlog_id :
        (N_pairs : ℝ) * Real.log (w (f₁.coeff (n - k_w))) =
          (k_w : ℝ) * Real.log (w Δ₁) + Real.log (w J_kw) := by
      have hw_id : (w (f₁.coeff (n - k_w))) ^ N_pairs = (w Δ₁) ^ k_w * w J_kw := by
        rw [← map_pow, hJ_eq, map_mul, map_pow]
      have hl := congrArg Real.log hw_id
      rwa [Real.log_pow, Real.log_mul (pow_pos hw_Δ_pos k_w).ne' hw_J_pos.ne',
        Real.log_pow] at hl
    rw [hlog_M, hlog_id, add_div, mul_div_cancel_left₀ _ hkw_rpos.ne']
    have hJ_le_posLog : Real.log (w J_kw) / (k_w : ℝ) ≤ Real.posLog (w J_kw) := by
      have h1 : Real.log (w J_kw) ≤ Real.posLog (w J_kw) := le_max_right 0 (Real.log (w J_kw))
      have h2 : 0 ≤ Real.posLog (w J_kw) := Real.posLog_nonneg
      rw [div_le_iff₀ hkw_rpos]
      nlinarith
    have hle_sum :
        Real.posLog (w J_kw) ≤
          ∑ k ∈ Finset.Icc 2 n, Real.posLog (w (projectiveRootInvariant f₁ k)) :=
      Finset.single_le_sum (f := fun k => Real.posLog (w (projectiveRootInvariant f₁ k)))
        (fun _ _ => Real.posLog_nonneg) hkw_Icc
    linarith
  let S_M : ℝ := ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (M_arch w)
  have hS_M_bound :
      (2 * (N_pairs : ℝ)) * S_M ≤
        (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w Δ₁)) +
          (d : ℝ) * ∑ k ∈ Finset.Icc 2 n,
            absoluteLogHeight (projectiveRootInvariant f₁ k) := by
    have h1 :
        (2 * (N_pairs : ℝ)) * S_M =
          ∑ w : InfinitePlace K, (w.mult : ℝ) * ((2 * (N_pairs : ℝ)) * Real.log (M_arch w)) := by
      dsimp only [S_M]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ => by ring
    have h2 :
        (∑ w : InfinitePlace K, (w.mult : ℝ) * ((2 * (N_pairs : ℝ)) * Real.log (M_arch w))) ≤
          ∑ w : InfinitePlace K,
            (w.mult : ℝ) *
              (Real.log (w Δ₁) +
                ∑ k ∈ Finset.Icc 2 n, Real.posLog (w (projectiveRootInvariant f₁ k))) :=
      Finset.sum_le_sum fun w _ =>
        mul_le_mul_of_nonneg_left (hM_log_bound w) (Nat.cast_nonneg _)
    have h3 :
        (∑ w : InfinitePlace K,
            (w.mult : ℝ) *
              (Real.log (w Δ₁) +
                ∑ k ∈ Finset.Icc 2 n, Real.posLog (w (projectiveRootInvariant f₁ k)))) =
          (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w Δ₁)) +
            ∑ k ∈ Finset.Icc 2 n,
              ∑ w : InfinitePlace K,
                (w.mult : ℝ) * Real.posLog (w (projectiveRootInvariant f₁ k)) := by
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib]
      congr 1
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    have hJ_inf_sum :
        (∑ k ∈ Finset.Icc 2 n,
            ∑ w : InfinitePlace K,
              (w.mult : ℝ) * Real.posLog (w (projectiveRootInvariant f₁ k))) ≤
          (d : ℝ) * ∑ k ∈ Finset.Icc 2 n,
            absoluteLogHeight (projectiveRootInvariant f₁ k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      have hLH := NumberField.logHeight₁_eq (projectiveRootInvariant f₁ k)
      have hfin_nn : 0 ≤ ∑ᶠ v : FinitePlace K, Real.posLog (v (projectiveRootInvariant f₁ k)) :=
        finsum_nonneg fun _ => Real.posLog_nonneg
      have hle :
          (∑ w : InfinitePlace K,
              (w.mult : ℝ) * Real.posLog (w (projectiveRootInvariant f₁ k))) ≤
            Height.logHeight₁ (projectiveRootInvariant f₁ k) := by linarith
      exact hle.trans (le_of_eq (logHeight₁_eq_finrank_mul_absoluteLogHeight _))
    linarith
  -- 6. Minkowski convex-body extraction on `𝔘`
  let B_scale : ℝ :=
    Real.log 3 + Real.log |(NumberField.discr K : ℝ)| / (2 * (d : ℝ)) +
      (L_norm + S_M) / (d : ℝ)
  let rad_real : InfinitePlace K → ℝ := fun w => Real.exp (B_scale - Real.log (M_arch w))
  let rad_nn : InfinitePlace K → ℝ≥0 := fun w => ⟨rad_real w, (Real.exp_pos _).le⟩
  have hrad_prod :
      (∏ w : InfinitePlace K, (rad_real w) ^ w.mult) =
        (3 : ℝ) ^ d * Real.sqrt |(NumberField.discr K : ℝ)| *
          ((FractionalIdeal.absNorm 𝔘.1 : ℚ) : ℝ) := by
    have hprod_exp :
        (∏ w : InfinitePlace K, (rad_real w) ^ w.mult) =
          Real.exp (∑ w : InfinitePlace K, (w.mult : ℝ) * (B_scale - Real.log (M_arch w))) := by
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun w _ => ?_
      dsimp only [rad_real]
      rw [← Real.exp_nat_mul]
    rw [hprod_exp]
    have hsum_mult : (∑ w : InfinitePlace K, (w.mult : ℝ)) = (d : ℝ) := by
      exact_mod_cast (InfinitePlace.sum_mult_eq (K := K))
    have hsum_lin :
        (∑ w : InfinitePlace K, (w.mult : ℝ) * (B_scale - Real.log (M_arch w))) =
          (d : ℝ) * Real.log 3 + (1 / 2) * Real.log |(NumberField.discr K : ℝ)| + L_norm := by
      have hexp : ∀ w : InfinitePlace K,
          (w.mult : ℝ) * (B_scale - Real.log (M_arch w)) =
            (w.mult : ℝ) * B_scale - (w.mult : ℝ) * Real.log (M_arch w) := fun _ => by ring
      simp_rw [hexp]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_mult]
      change (d : ℝ) * B_scale - S_M = _
      dsimp only [B_scale]
      field_simp [hd_rpos.ne']
      ring
    rw [hsum_lin, Real.exp_add, Real.exp_add]
    have h3 : Real.exp ((d : ℝ) * Real.log 3) = (3 : ℝ) ^ d := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    have hD : Real.exp ((1 / 2) * Real.log |(NumberField.discr K : ℝ)|) =
        Real.sqrt |(NumberField.discr K : ℝ)| := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hdiscr_pos]; ring_nf
    rw [h3, hD, absNorm_prod_primeUnitIdeal_zpow]
  have hmink_lt :
      mixedEmbedding.minkowskiBound K 𝔘 < volume (mixedEmbedding.convexBodyLT K rad_nn) := by
    have hId_pos : 0 < ((FractionalIdeal.absNorm 𝔘.1 : ℚ) : ℝ) := by
      rw [absNorm_prod_primeUnitIdeal_zpow]; exact Real.exp_pos _
    have hlhs_le :
        mixedEmbedding.minkowskiBound K 𝔘 ≤
          ENNReal.ofReal
            ((2 : ℝ) ^ d * Real.sqrt |(NumberField.discr K : ℝ)| *
              ((FractionalIdeal.absNorm 𝔘.1 : ℚ) : ℝ)) := by
      dsimp only [mixedEmbedding.minkowskiBound]
      rw [mixedEmbedding.volume_fundamentalDomain_fractionalIdealLatticeBasis,
        mixedEmbedding.volume_fundamentalDomain_latticeBasis]
      have hfin_dim : Module.finrank ℝ (mixedEmbedding.mixedSpace K) = d :=
        mixedEmbedding.finrank K
      have hinv_le : ((2 : ℝ≥0∞)⁻¹ ^ InfinitePlace.nrComplexPlaces K) ≤ 1 :=
        pow_le_one₀ (by positivity) (ENNReal.inv_le_one.mpr (by norm_num))
      have hsq :
          (↑(NNReal.sqrt ‖NumberField.discr K‖₊) : ℝ≥0∞) =
            ENNReal.ofReal (Real.sqrt |(NumberField.discr K : ℝ)|) := by
        rw [← ENNReal.ofReal_coe_nnreal, Real.coe_sqrt, coe_nnnorm, Int.norm_eq_abs]
      have hpow2 : ((2 : ℝ≥0∞) ^ Module.finrank ℝ (mixedEmbedding.mixedSpace K)) =
          ENNReal.ofReal ((2 : ℝ) ^ d) := by
        rw [hfin_dim, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
      calc
        ENNReal.ofReal ↑(FractionalIdeal.absNorm 𝔘.1) *
            ((2 : ℝ≥0∞)⁻¹ ^ InfinitePlace.nrComplexPlaces K * ↑(NNReal.sqrt ‖NumberField.discr K‖₊)) *
            (2 : ℝ≥0∞) ^ Module.finrank ℝ (mixedEmbedding.mixedSpace K)
          ≤ ENNReal.ofReal ↑(FractionalIdeal.absNorm 𝔘.1) *
              (1 * ENNReal.ofReal (Real.sqrt |(NumberField.discr K : ℝ)|)) *
              ENNReal.ofReal ((2 : ℝ) ^ d) := by
            rw [hsq, hpow2]; gcongr
        _ = ENNReal.ofReal
              ((2 : ℝ) ^ d * Real.sqrt |(NumberField.discr K : ℝ)| *
                ((FractionalIdeal.absNorm 𝔘.1 : ℚ) : ℝ)) := by
            rw [one_mul, ← ENNReal.ofReal_mul hId_pos.le,
              ← ENNReal.ofReal_mul (mul_nonneg hId_pos.le (Real.sqrt_nonneg _))]
            congr 1; ring
    have hrhs_ge :
        ENNReal.ofReal
          ((3 : ℝ) ^ d * Real.sqrt |(NumberField.discr K : ℝ)| *
            ((FractionalIdeal.absNorm 𝔘.1 : ℚ) : ℝ)) ≤
          volume (mixedEmbedding.convexBodyLT K rad_nn) := by
      rw [mixedEmbedding.convexBodyLT_volume]
      have hfac : (1 : ℝ≥0∞) ≤ ↑(mixedEmbedding.convexBodyLTFactor K) := by
        exact_mod_cast mixedEmbedding.one_le_convexBodyLTFactor K
      have hprod_nn :
          ((∏ w : InfinitePlace K, (rad_nn w) ^ w.mult : ℝ≥0) : ℝ≥0∞) =
            ENNReal.ofReal
              ((3 : ℝ) ^ d * Real.sqrt |(NumberField.discr K : ℝ)| *
                ((FractionalIdeal.absNorm 𝔘.1 : ℚ) : ℝ)) := by
        rw [← ENNReal.ofReal_coe_nnreal]; congr 1; push_cast; exact hrad_prod
      rw [hprod_nn]
      calc
        ENNReal.ofReal
            ((3 : ℝ) ^ d * Real.sqrt |(NumberField.discr K : ℝ)| *
              ((FractionalIdeal.absNorm 𝔘.1 : ℚ) : ℝ))
          = 1 * ENNReal.ofReal
              ((3 : ℝ) ^ d * Real.sqrt |(NumberField.discr K : ℝ)| *
                ((FractionalIdeal.absNorm 𝔘.1 : ℚ) : ℝ)) := (one_mul _).symm
        _ ≤ ↑(mixedEmbedding.convexBodyLTFactor K) *
              ENNReal.ofReal
                ((3 : ℝ) ^ d * Real.sqrt |(NumberField.discr K : ℝ)| *
                  ((FractionalIdeal.absNorm 𝔘.1 : ℚ) : ℝ)) := by gcongr
    have h2lt3 : (2 : ℝ) ^ d < (3 : ℝ) ^ d :=
      pow_lt_pow_left₀ (by norm_num) (by norm_num) hd_pos.ne'
    have hstrict :
        (2 : ℝ) ^ d * Real.sqrt |(NumberField.discr K : ℝ)| *
            ((FractionalIdeal.absNorm 𝔘.1 : ℚ) : ℝ) <
          (3 : ℝ) ^ d * Real.sqrt |(NumberField.discr K : ℝ)| *
            ((FractionalIdeal.absNorm 𝔘.1 : ℚ) : ℝ) := by
      have hpos : 0 < Real.sqrt |(NumberField.discr K : ℝ)| *
          ((FractionalIdeal.absNorm 𝔘.1 : ℚ) : ℝ) :=
        mul_pos (Real.sqrt_pos.mpr hdiscr_pos) hId_pos
      nlinarith
    exact (hlhs_le.trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hstrict)).trans_le hrhs_ge
  obtain ⟨u_tilde, hu_mem, hu_ne, hu_arch⟩ :=
    mixedEmbedding.exists_ne_zero_mem_ideal_lt K 𝔘 hmink_lt
  -- 7. Verify `W' := (toDepressedScale W hu_ne) • W` is depressed, `𝓞 K`-integral, and height-bounded
  let chg : OddHyperellipticChange K g := OddHyperellipticChange.toDepressedScale W hu_ne
  let W' : OddHyperellipticCurve K g := chg • W
  have hW'_dep : W'.IsDepressed := OddHyperellipticChange.toDepressedScale_isDepressed W hu_ne
  have hord_u : ∀ v : FinitePlace K, -m_exp v ≤ ordPlace v u_tilde := by
    intro v
    have hle_sp : FractionalIdeal.spanSingleton (𝓞 K)⁰ u_tilde ≤ 𝔘.1 :=
      FractionalIdeal.spanSingleton_le_iff_mem.mpr hu_mem
    have hcnt := FractionalIdeal.count_mono K v.maximalIdeal
      (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hu_ne) hle_sp
    rw [count_prod_primeUnitIdeal_zpow] at hcnt
    change (if v ∈ S_supp then -m_exp v else 0) ≤ ordPlace v u_tilde at hcnt
    by_cases hv : v ∈ S_supp
    · simpa [hv] using hcnt
    · simp only [hv, ↓reduceIte] at hcnt
      rw [hm_zero_outside v hv, neg_zero]
      exact hcnt
  have hP_fin : ∀ (i : ℕ) (v : FinitePlace K), v (W'.P.coeff i) ≤ 1 := by
    intro i v
    by_cases hgt : n < i
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (W'.natDegree_P.trans_lt hgt), map_zero]
      exact zero_le_one
    · by_cases hieq : i = n
      · subst hieq
        have hlc : W'.P.coeff n = 1 := by
          have := W'.monic_P.leadingCoeff
          rwa [Polynomial.leadingCoeff, W'.natDegree_P] at this
        rw [hlc, map_one]
      · by_cases hi_sub : i = 2 * g
        · rw [hi_sub, hW'_dep.2, map_zero]
          exact zero_le_one
        · have hi_le : i ≤ n - 2 := by dsimp only [n] at hgt hieq ⊢; omega
          let k : ℕ := n - i
          have hk_Icc : k ∈ Finset.Icc 2 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          have hi_eq : i = n - k := by omega
          have h2sub : 2 * (2 * g + 1 - i) = 2 * k := rfl
          dsimp only [W', chg]
          rw [OddHyperellipticChange.toDepressedScale_coeff_P W hu_ne i (not_lt.mp hgt),
            h2sub, hi_eq]
          change v (u_tilde ^ (2 * k) * f₁.coeff (n - k)) ≤ 1
          by_cases hck : f₁.coeff (n - k) = 0
          · rw [hck, mul_zero, map_zero]; exact zero_le_one
          · have hk_T : k ∈ T_nz := Finset.mem_filter.mpr ⟨hk_Icc, hck⟩
            have hprod_ne : u_tilde ^ (2 * k) * f₁.coeff (n - k) ≠ 0 :=
              mul_ne_zero (pow_ne_zero _ hu_ne) hck
            rw [finitePlace_le_one_iff_ordPlace_nonneg v hprod_ne,
              ordPlace_mul v (pow_ne_zero _ hu_ne) hck, ordPlace_pow v hu_ne (2 * k)]
            have hu_v := hord_u v
            have hm_v := hm_le_ord v hk_T
            have hmul_u : -(2 * (k : ℤ) * m_exp v) ≤ ((2 * k : ℕ) : ℤ) * ordPlace v u_tilde := by
              have h1 : (-(m_exp v) : ℤ) * (2 * (k : ℤ)) ≤ ordPlace v u_tilde * (2 * (k : ℤ)) :=
                Int.mul_le_mul_of_nonneg_right hu_v (by positivity)
              push_cast
              linarith
            omega
  have hW'_glob : W'.IsGlobalIntegral := by
    refine ⟨fun i => exists_ringOfIntegers_of_forall_finitePlace_le_one (hP_fin i), fun i => ?_⟩
    rw [hW'_dep.1, Polynomial.coeff_zero]
    exact ⟨0, map_zero _⟩
  -- Bound `B_scale ≤ B_upper` with `0 < B_upper`
  let B_upper : ℝ :=
    Real.log 3 +
      Real.log |(NumberField.discr K : ℝ)| / (2 * (d : ℝ)) +
      siegelLogConductor S +
      Real.log ((2 * n : ℕ) : ℝ) +
      (1 / (N_pairs : ℝ)) *
        ∑ k ∈ Finset.Icc 2 n, absoluteLogHeight (projectiveRootInvariant f₁ k)
  have hB_upper_nn : 0 ≤ B_upper := by
    have hl3 : 0 ≤ Real.log (3 : ℝ) := Real.log_nonneg (by norm_num)
    have hlD : 0 ≤ Real.log |(NumberField.discr K : ℝ)| / (2 * (d : ℝ)) :=
      div_nonneg (Real.log_nonneg hdiscr_ge1) (by positivity)
    have hcond_nn : 0 ≤ siegelLogConductor S := by
      unfold siegelLogConductor
      refine div_nonneg (Finset.sum_nonneg fun v _ => ?_) hd_rpos.le
      exact Real.log_nonneg (by exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le)
    have hl2n : 0 ≤ Real.log ((2 * n : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * n by omega))
    have hsum_nn :
        0 ≤ (1 / (N_pairs : ℝ)) *
            ∑ k ∈ Finset.Icc 2 n, absoluteLogHeight (projectiveRootInvariant f₁ k) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => absoluteLogHeight_nonneg _)
    dsimp only [B_upper]
    linarith
  have hB_scale_le : B_scale ≤ B_upper := by
    have hcond_Sbad_le :
        siegelLogConductor S_bad ≤ siegelLogConductor S + Real.log ((2 * n : ℕ) : ℝ) :=
      (siegelLogConductor_union_le S _).trans
        (add_le_add_right (siegelLogConductor_sUnitSupport_natCast_le (by omega)) _)
    have hL_SM :
        (L_norm + S_M) / (d : ℝ) ≤
          siegelLogConductor S_bad +
            (1 / (N_pairs : ℝ)) *
              ∑ k ∈ Finset.Icc 2 n, absoluteLogHeight (projectiveRootInvariant f₁ k) := by
      rw [div_le_iff₀ hd_rpos]
      have hcomb :
          (2 * (N_pairs : ℝ)) * (L_norm + S_M) ≤
            (2 * (N_pairs : ℝ)) * ((d : ℝ) * siegelLogConductor S_bad) +
              2 * ((d : ℝ) * ∑ k ∈ Finset.Icc 2 n,
                absoluteLogHeight (projectiveRootInvariant f₁ k)) := by
        linarith [hL_norm_bound, hS_M_bound]
      have hdiv :
          L_norm + S_M ≤
            ((2 * (N_pairs : ℝ)) * ((d : ℝ) * siegelLogConductor S_bad) +
                2 * ((d : ℝ) * ∑ k ∈ Finset.Icc 2 n,
                  absoluteLogHeight (projectiveRootInvariant f₁ k))) /
              (2 * (N_pairs : ℝ)) :=
        (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (N_pairs : ℝ))).mpr (by linarith [hcomb])
      have hrhs_eq :
          ((2 * (N_pairs : ℝ)) * ((d : ℝ) * siegelLogConductor S_bad) +
              2 * ((d : ℝ) * ∑ k ∈ Finset.Icc 2 n,
                absoluteLogHeight (projectiveRootInvariant f₁ k))) /
            (2 * (N_pairs : ℝ)) =
          (siegelLogConductor S_bad +
              (1 / (N_pairs : ℝ)) *
                ∑ k ∈ Finset.Icc 2 n, absoluteLogHeight (projectiveRootInvariant f₁ k)) *
            (d : ℝ) := by
        field_simp [hN_pairs_rpos.ne']
      rwa [hrhs_eq] at hdiv
    dsimp only [B_scale, B_upper]
    linarith
  let B_top : ℝ := (2 * (n : ℝ)) * B_upper
  have hB_top_nn : 0 ≤ B_top := mul_nonneg (by positivity) hB_upper_nn
  have hrm_prod : ∀ w : InfinitePlace K, rad_real w * M_arch w = Real.exp B_scale := by
    intro w
    dsimp only [rad_real]
    rw [Real.exp_sub, Real.exp_log (hM_pos w), div_mul_cancel₀ _ (hM_pos w).ne']
  refine ⟨chg, hW'_dep, hW'_glob, fun i => ?_⟩
  by_cases hgt : n < i
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (W'.natDegree_P.trans_lt hgt),
      absoluteLogHeight_zero]
    exact hB_top_nn
  · by_cases hieq : i = n
    · subst hieq
      have hlc : W'.P.coeff n = 1 := by
        have := W'.monic_P.leadingCoeff
        rwa [Polynomial.leadingCoeff, W'.natDegree_P] at this
      rw [hlc, absoluteLogHeight_one]
      exact hB_top_nn
    · by_cases hi_sub : i = 2 * g
      · rw [hi_sub, hW'_dep.2, absoluteLogHeight_zero]
        exact hB_top_nn
      · have hi_le : i ≤ n - 2 := by dsimp only [n] at hgt hieq ⊢; omega
        let k : ℕ := n - i
        have hk_Icc : k ∈ Finset.Icc 2 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hk_le_n : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk_Icc).2
        have hi_eq : i = n - k := by omega
        have h2sub : 2 * (2 * g + 1 - i) = 2 * k := rfl
        refine absoluteLogHeight_le_of_forall_finitePlace_le_one (hP_fin i) hB_top_nn fun w => ?_
        dsimp only [W', chg]
        rw [OddHyperellipticChange.toDepressedScale_coeff_P W hu_ne i (not_lt.mp hgt),
          h2sub, hi_eq, map_mul, map_pow]
        have hwu : (w u_tilde) ^ (2 * k) ≤ (rad_real w) ^ (2 * k) :=
          pow_le_pow_left₀ (apply_nonneg w u_tilde) (hu_arch w).le (2 * k)
        have h1 : (w u_tilde) ^ (2 * k) * w (f₁.coeff (n - k)) ≤
            (rad_real w) ^ (2 * k) * (M_arch w) ^ (2 * k) :=
          mul_le_mul hwu (hM_coeff w hk_Icc) (apply_nonneg w _)
            (pow_nonneg (Real.exp_pos _).le _)
        have h2 : (rad_real w) ^ (2 * k) * (M_arch w) ^ (2 * k) =
            Real.exp (((2 * k : ℕ) : ℝ) * B_scale) := by
          rw [← mul_pow, hrm_prod w, ← Real.exp_nat_mul]
        have h3 : ((2 * k : ℕ) : ℝ) * B_scale ≤ B_top := by
          have ha : ((2 * k : ℕ) : ℝ) * B_scale ≤ ((2 * k : ℕ) : ℝ) * B_upper :=
            mul_le_mul_of_nonneg_left hB_scale_le (Nat.cast_nonneg _)
          have hb : ((2 * k : ℕ) : ℝ) * B_upper ≤ (2 * (n : ℝ)) * B_upper := by
            have hc : ((2 * k : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by push_cast; linarith
            exact mul_le_mul_of_nonneg_right hc hB_upper_nn
          exact ha.trans hb
        exact (h1.trans_eq h2).trans (Real.exp_le_exp.mpr h3)

/-! ## Section 3: General-Genus Polynomial Effective Hyperelliptic Shafarevich Theorem -/

/-- **General-Genus Class-Number-Free Polynomial Effective Hyperelliptic Shafarevich Theorem**
(improving Rafael von Känel, *J. Théor. Nombres Bordeaux* **26**(2), 2014, Theorem (i), p. 511):
For every genus `g ≥ 1`, degree bound `d_max : ℕ`, and `ε > 0`, with
`m_g := (2 * g + 1) * (2 * g) * (2 * g - 1)`, there exists an explicit constant `C > 0`
(depending **only on `g`, `d_max`, and `ε`**, with **zero** dependence on the class number `h_K`,
`S`-class number `h_S`, unit regulator `R_K`, or cardinality `|S|`) such that for every algebraic
number field `K` (`[K : ℚ] ≤ d_max`), every finite set of places `S : Finset (FinitePlace K)`,
and every odd Weierstrass hyperelliptic curve `W : OddHyperellipticCurve K g` satisfying
`W.HasGoodReductionOutside S`, there exists an explicit variable change
`chg : OddHyperellipticChange K g` whose transformed model `W' := chg • W` is depressed
(`W'.Q = 0` and `W'.P.coeff (2 * g) = 0`), globally `𝓞 K`-integral (`W'.IsGlobalIntegral`), and
satisfies
`∀ i : ℕ, absoluteLogHeight (W'.P.coeff i) ≤ C * |discr K|^{m_g + ε} * (∏ v ∈ S, N(v))^{m_g - 1 + ε}`. -/
theorem odd_weierstrass_hyperelliptic_effective_shafarevich
    (g : ℕ) (hg : 1 ≤ g) (d_max : ℕ) {ε : ℝ} (hε : 0 < ε) :
    let m_g : ℕ := (2 * g + 1) * (2 * g) * (2 * g - 1)
    ∃ C : ℝ, 0 < C ∧
      ∀ {K : Type u} [Field K] [NumberField K],
        Module.finrank ℚ K ≤ d_max →
        ∀ (S : Finset (FinitePlace K)) (W : OddHyperellipticCurve K g),
          W.HasGoodReductionOutside S →
          ∃ chg : OddHyperellipticChange K g,
            (chg • W).IsDepressed ∧
            (chg • W).IsGlobalIntegral ∧
            ∀ i : ℕ,
              absoluteLogHeight ((chg • W).P.coeff i) ≤
                C * |(NumberField.discr K : ℝ)| ^ ((m_g : ℝ) + ε) *
                  (∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^
                    (((m_g - 1 : ℕ) : ℝ) + ε) := by
  intro m_g
  let n : ℕ := 2 * g + 1
  have hn3 : 3 ≤ n := by dsimp only [n]; omega
  have hmn_eq : n * (n - 1) * (n - 2) = m_g := by
    dsimp only [n, m_g]
    have h1 : 2 * g + 1 - 1 = 2 * g := by omega
    have h2 : 2 * g + 1 - 2 = 2 * g - 1 := by omega
    rw [h1, h2]
  have hlog2_nn : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
  obtain ⟨C_inv, hC_inv_pos, hinv_bound⟩ :=
    depressed_projective_invariants_height_bound.{u} n hn3 d_max hlog2_nn hε
  let C_tot : ℝ :=
    (2 * (n : ℝ)) * (Real.log 3 + 1 + 1 + Real.log ((2 * n : ℕ) : ℝ) + C_inv) + 1
  have hC_tot_pos : 0 < C_tot := by
    have hl3 : 0 ≤ Real.log (3 : ℝ) := Real.log_nonneg (by norm_num)
    have hl2n : 0 ≤ Real.log ((2 * n : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * n by omega))
    dsimp only [C_tot]
    positivity
  refine ⟨C_tot, hC_tot_pos, ?_⟩
  intro K _ _ hdeg_K S W hgood
  obtain ⟨chg, hdep, hglob, hcoeff_le⟩ :=
    exists_integral_depressed_hyperelliptic_model_height_le hg W S hgood
  -- Apply `hinv_bound` to `f₁ := OddHyperellipticChange.depressedCompletedPoly W` with `S_rad := S ∪ sUnitSupport 2`
  let f₁ : K[X] := OddHyperellipticChange.depressedCompletedPoly W
  let S_rad : Finset (FinitePlace K) := S ∪ sUnitSupport (2 : K) two_ne_zero
  have hcond_rad : siegelLogConductor S_rad ≤ siegelLogConductor S + Real.log 2 := by
    have h1 := siegelLogConductor_union_le S (sUnitSupport (2 : K) two_ne_zero)
    have h2 := siegelLogConductor_sUnitSupport_natCast_le (K := K) (m := 2) (by norm_num)
    simpa [S_rad] using h1.trans (add_le_add_right h2 _)
  have hlocal_from_good :
      ∀ v : FinitePlace K, v ∉ S → v (2 : K) = 1 →
        ∃ (a_v b_v : K), a_v ≠ 0 ∧
          (∀ i : ℕ, v ((affineScalePoly f₁ a_v b_v).coeff i) ≤ 1) ∧
          v (affineScalePoly f₁ a_v b_v).discr = 1 := by
    intro v hv_notS hv2
    obtain ⟨c_v, hc_coeff, hc_discr⟩ :=
      W.exists_local_completedPoly_unit_discr_of_hasGoodReductionAt (hgood v hv_notS) hv2
    let a_v : K := ((c_v.u : K)) ^ 2
    have ha_v : a_v ≠ 0 := pow_ne_zero 2 c_v.u.ne_zero
    let b_v : K := c_v.r - OddHyperellipticChange.traceCenter W
    have heq_poly : affineScalePoly f₁ a_v b_v = (c_v • W).completedPoly := by
      dsimp only [f₁, a_v, b_v]
      rw [OddHyperellipticChange.smul_completedPoly,
        OddHyperellipticChange.depressedCompletedPoly_eq_affineScale W,
        affineScalePoly_comp_mul W.completedPoly ha_v one_ne_zero
          (c_v.r - OddHyperellipticChange.traceCenter W)
          (OddHyperellipticChange.traceCenter W),
        one_mul, one_mul, sub_add_cancel]
    exact ⟨a_v, b_v, ha_v, fun i => by rw [heq_poly]; exact hc_coeff i,
      by rw [heq_poly]; exact hc_discr⟩
  have hlocal_rad :
      ∀ v : FinitePlace K, v ∉ S_rad →
        ∃ (a_v b_v : K), a_v ≠ 0 ∧
          (∀ i : ℕ, v ((affineScalePoly f₁ a_v b_v).coeff i) ≤ 1) ∧
          v (affineScalePoly f₁ a_v b_v).discr = 1 := by
    intro v hv_not_rad
    have hv_notS : v ∉ S := fun h => hv_not_rad (Finset.mem_union_left _ h)
    have hv_not2 : v ∉ sUnitSupport (2 : K) two_ne_zero :=
      fun h => hv_not_rad (Finset.mem_union_right _ h)
    have hv2 : v (2 : K) = 1 :=
      by_contra fun hne => hv_not2 ((mem_sUnitSupport_iff two_ne_zero v).mpr hne)
    exact hlocal_from_good v hv_notS hv2
  have hf₁_sub : f₁.coeff (n - 1) = 0 := by
    have hsub : n - 1 = 2 * g := by dsimp only [n]; omega
    rw [hsub]; exact OddHyperellipticChange.depressedCompletedPoly_coeff_two_mul_g W
  have hJ_sum := hinv_bound hdeg_K f₁
    (OddHyperellipticChange.depressedCompletedPoly_monic W)
    (OddHyperellipticChange.depressedCompletedPoly_separable W)
    (OddHyperellipticChange.depressedCompletedPoly_natDegree W) hf₁_sub
    S S_rad hcond_rad hlocal_from_good hlocal_rad
  rw [hmn_eq] at hJ_sum
  -- Absorb `log |discr K| / (2d)`, `siegelLogConductor S`, and constants into `M_main`
  let D_K : ℝ := |(NumberField.discr K : ℝ)|
  have hDK_ge1 : (1 : ℝ) ≤ D_K := by
    have h1 : (1 : ℤ) ≤ |NumberField.discr K| := Int.one_le_abs (NumberField.discr_ne_zero K)
    dsimp only [D_K]; rw [← Int.cast_abs]; exact_mod_cast h1
  let N_S : ℝ := ∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
  have hv_ge1 : ∀ v : FinitePlace K, (1 : ℝ) ≤ (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
    fun v => by exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le
  have hNS_ge1 : (1 : ℝ) ≤ N_S := by
    have hnat : 1 ≤ ∏ v ∈ S, Ideal.absNorm v.maximalIdeal.asIdeal :=
      Finset.one_le_prod fun v _ =>
        (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le
    have hc : ((1 : ℕ) : ℝ) ≤ ((∏ v ∈ S, Ideal.absNorm v.maximalIdeal.asIdeal : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    simpa [N_S, Nat.cast_prod] using hc
  have hmg_ge6 : 6 ≤ m_g := by
    rw [← hmn_eq]
    calc
      6 = 3 * 2 * 1 := rfl
      _ ≤ n * (n - 1) * (n - 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul hn3 (by omega)) (by omega)
  let M_main : ℝ := D_K ^ ((m_g : ℝ) + ε) * N_S ^ (((m_g - 1 : ℕ) : ℝ) + ε)
  have hM_ge1 : 1 ≤ M_main :=
    one_le_mul_of_one_le_of_one_le
      (Real.one_le_rpow hDK_ge1 (by positivity))
      (Real.one_le_rpow hNS_ge1 (by positivity))
  have hlogD_le_M : Real.log D_K / (2 * (Module.finrank ℚ K : ℝ)) ≤ M_main := by
    have hd_ge1 : (1 : ℝ) ≤ 2 * (Module.finrank ℚ K : ℝ) := by
      have : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K))
      linarith
    have h1 : Real.log D_K / (2 * (Module.finrank ℚ K : ℝ)) ≤ Real.log D_K :=
      div_le_self (Real.log_nonneg hDK_ge1) hd_ge1
    have h2 : Real.log D_K ≤ D_K := by
      linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hDK_ge1)]
    have h3 : D_K ≤ D_K ^ ((m_g : ℝ) + ε) := by
      conv_lhs => rw [← Real.rpow_one D_K]
      exact Real.rpow_le_rpow_of_exponent_le hDK_ge1 (by
        have : (6 : ℝ) ≤ (m_g : ℝ) := by exact_mod_cast hmg_ge6
        linarith)
    have h4 : D_K ^ ((m_g : ℝ) + ε) ≤ M_main :=
      le_mul_of_one_le_right (Real.rpow_nonneg (zero_le_one.trans hDK_ge1) _)
        (Real.one_le_rpow hNS_ge1 (by positivity))
    exact ((h1.trans h2).trans h3).trans h4
  have hcond_le_M : siegelLogConductor S ≤ M_main := by
    have hd_ge1 : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := by
      exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K))
    have hsum_eq :
        (∑ v ∈ S, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) = Real.log N_S :=
      (Real.log_prod fun v _ => (zero_lt_one.trans_le (hv_ge1 v)).ne').symm
    have h1 : siegelLogConductor S ≤ Real.log N_S := by
      unfold siegelLogConductor
      rw [hsum_eq]
      exact div_le_self (Real.log_nonneg hNS_ge1) hd_ge1
    have h2 : Real.log N_S ≤ N_S := by
      linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hNS_ge1)]
    have h3 : N_S ≤ N_S ^ (((m_g - 1 : ℕ) : ℝ) + ε) := by
      conv_lhs => rw [← Real.rpow_one N_S]
      exact Real.rpow_le_rpow_of_exponent_le hNS_ge1 (by
        have : (5 : ℝ) ≤ ((m_g - 1 : ℕ) : ℝ) := by
          exact_mod_cast (show 5 ≤ m_g - 1 by omega)
        linarith)
    have h4 : N_S ^ (((m_g - 1 : ℕ) : ℝ) + ε) ≤ M_main :=
      le_mul_of_one_le_left (Real.rpow_nonneg (zero_le_one.trans hNS_ge1) _)
        (Real.one_le_rpow hDK_ge1 (by positivity))
    exact ((h1.trans h2).trans h3).trans h4
  have hJ_div_le :
      (1 / ((n * (n - 1) : ℕ) : ℝ)) *
          (∑ k ∈ Finset.Icc 2 n, absoluteLogHeight (projectiveRootInvariant f₁ k)) ≤
        C_inv * M_main := by
    have hN_ge1 : (1 : ℝ) ≤ ((n * (n - 1) : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ n * (n - 1) by
        calc 1 ≤ 3 * 2 := by norm_num
        _ ≤ n * (n - 1) := Nat.mul_le_mul hn3 (by omega))
    have hinv_le1 : (1 / ((n * (n - 1) : ℕ) : ℝ)) ≤ 1 := div_le_one_of_le₀ hN_ge1 (by positivity)
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.Icc 2 n, absoluteLogHeight (projectiveRootInvariant f₁ k) :=
      Finset.sum_nonneg fun _ _ => absoluteLogHeight_nonneg _
    calc
      (1 / ((n * (n - 1) : ℕ) : ℝ)) *
          (∑ k ∈ Finset.Icc 2 n, absoluteLogHeight (projectiveRootInvariant f₁ k))
        ≤ 1 * (∑ k ∈ Finset.Icc 2 n, absoluteLogHeight (projectiveRootInvariant f₁ k)) :=
          mul_le_mul_of_nonneg_right hinv_le1 hsum_nn
      _ = ∑ k ∈ Finset.Icc 2 n, absoluteLogHeight (projectiveRootInvariant f₁ k) := one_mul _
      _ ≤ C_inv * M_main := by
          have hrw : C_inv * D_K ^ ((m_g : ℝ) + ε) * N_S ^ (((m_g - 1 : ℕ) : ℝ) + ε) =
              C_inv * M_main := by dsimp only [M_main]; ring
          rwa [← hrw]
  refine ⟨chg, hdep, hglob, fun i => ?_⟩
  have hi := hcoeff_le i
  have hl3 : 0 ≤ Real.log (3 : ℝ) := Real.log_nonneg (by norm_num)
  have hl2n : 0 ≤ Real.log ((2 * n : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * n by omega))
  have hl3_M : Real.log 3 ≤ Real.log 3 * M_main := le_mul_of_one_le_right hl3 hM_ge1
  have hl2n_M : Real.log ((2 * n : ℕ) : ℝ) ≤ Real.log ((2 * n : ℕ) : ℝ) * M_main :=
    le_mul_of_one_le_right hl2n hM_ge1
  have hinner :
      Real.log 3 + Real.log D_K / (2 * (Module.finrank ℚ K : ℝ)) + siegelLogConductor S +
          Real.log ((2 * n : ℕ) : ℝ) +
          (1 / ((n * (n - 1) : ℕ) : ℝ)) *
            ∑ k ∈ Finset.Icc 2 n, absoluteLogHeight (projectiveRootInvariant f₁ k) ≤
        (Real.log 3 + 1 + 1 + Real.log ((2 * n : ℕ) : ℝ) + C_inv) * M_main := by
    linarith
  have hmul_2n := mul_le_mul_of_nonneg_left hinner (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ))
  have hC_eq :
      C_tot * M_main =
        C_tot * |(NumberField.discr K : ℝ)| ^ ((m_g : ℝ) + ε) *
          (∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ (((m_g - 1 : ℕ) : ℝ) + ε) := by
    dsimp only [M_main, D_K, N_S]; ring
  rw [← hC_eq]
  show _ ≤
    ((2 * (n : ℝ)) *
        (Real.log 3 + 1 + 1 + Real.log ((2 * n : ℕ) : ℝ) + C_inv) + 1) * M_main
  nlinarith [hi, hmul_2n, hM_ge1]

end TruthMines.HyperellipticEffectiveShafarevich
