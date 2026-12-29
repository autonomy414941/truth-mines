module

public import TruthMines.Results.Pi3CongruentSelmerAsymptotics.HyperbolicUnlinkedPlanes
public import TruthMines.Core.NumberTheory.Sieve.DivisorHarmonicBounds
public import TruthMines.Core.NumberTheory.Arith.Prime.Tauberian
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Primorial
public import Mathlib.NumberTheory.LSeries.PrimesInAP
public import Mathlib.NumberTheory.LSeries.SumCoeff
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Multiplicative Sieve Bounds and Admissible Sample Asymptotic Lower Bound

This module establishes the unconditional multiplicative-sieve upper bounds and the sample-size
lower bound required for the asymptotic `2`-Selmer moments on `S(X, h)` (`h ∈ {5, 13}`):

1. **Dirichlet Prime-Power Reciprocal Asymptotics (`exists_prime_ap_rpow_bounds`)**:
   Integrating Mathlib's `ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux` over `[x, 2]`
   for `x ∈ (1, 2]` proves
   `∑_{p ≤ N, p ≡ a (mod q)} p^{-x} = (1 / φ(q)) log(1 / (x - 1)) + O(1)`
   uniformly in `N` (from above) and for sufficiently large `N` (from below).
2. **Upper Sieve Bounds (`O(X (log X)^{-5/8})`)**:
   Using the Wirsing–Chebyshev identity `log n = ∑_{p ∣ n} log p` together with Rankin's evaluation
   at `x = 1 + 1 / log Y`, proves:
   - `∑_{n ∈ allSampleFinset Y} (3/4)^{ω(n)} ≤ C · Y · (1 + log Y)^{-5/8}` for all `Y ≥ 1`,
   - `∑_{n ∈ pi3SampleFinset h X} (1/2)^{ω_{5 mod 12}(n)} ≤ C · X · (log X)^{-5/8}` for `X ≥ 3`,
   - `∑_{n ∈ pi3SampleFinset h X} 1_{ω_{5 mod 12}(n) = 0} ≤ C · X · (log X)^{-5/8}` for `X ≥ 3`,
   - `∑_{1 ≤ m ≤ M, Squarefree m} 4^{ω(m)} / m ≤ (1 + log M)^4` via `M#` and
     `TruthMines.Core.NumberTheory.Sieve.sum_pow_cardDistinctFactors_div_self_le_log_pow`.
3. **Sample Lower Bound (`# S(X, h) ≥ c₀ X / √(log X)`)**:
   Combining a two-point Rankin lower bound `∑_{m ∈ allSampleFinset Y} 1 / m ≥ c₁ √(log Y)` with
   the Wiener–Ikehara Prime Number Theorem in arithmetic progressions modulo `24` via
   `PIT.Tauberian.tendsto_of_slowDecrease` proves `# S(X, h) ≥ c₀ X / √(log X)`, guaranteeing that
   `O(X (log X)^{-5/8} (log log X)^4)` is `O(# S(X, h) · (log X)^{-1/8} (log log X)^4) = o(# S(X, h))`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.Pi3CongruentSelmerAsymptotics

open Filter MeasureTheory Set Real Asymptotics
open scoped BigOperators Topology Classical ArithmeticFunction

/-! ## Section 1: Real `s → 1⁺` Prime Reciprocal Asymptotics in Arithmetic Progressions -/

private theorem integral_log_mul_rpow_neg {p : ℕ} (_hp : 2 ≤ p) (x : ℝ) :
    (∫ u in x..(2 : ℝ), Real.log (p : ℝ) * (p : ℝ) ^ (-u)) =
      (p : ℝ) ^ (-x) - (p : ℝ) ^ (-(2 : ℝ)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  let F : ℝ → ℝ := fun u ↦ -Real.exp (-u * Real.log (p : ℝ))
  let f : ℝ → ℝ := fun u ↦ Real.log (p : ℝ) * Real.exp (-u * Real.log (p : ℝ))
  have hFp (u : ℝ) : Real.exp (-u * Real.log (p : ℝ)) = (p : ℝ) ^ (-u) := by
    rw [Real.rpow_def_of_pos hp_pos, mul_comm]
  have hderiv : ∀ u ∈ Set.uIcc x 2, HasDerivAt F (f u) u := by
    intro u _
    have h1 : HasDerivAt (fun t : ℝ ↦ -t * Real.log (p : ℝ)) (-Real.log (p : ℝ)) u := by
      simpa using ((hasDerivAt_id u).neg.mul_const (Real.log (p : ℝ)))
    have h2 : HasDerivAt F (-(-Real.log (p : ℝ) * Real.exp (-u * Real.log (p : ℝ)))) u :=
      (h1.exp.neg).congr_deriv (by ring)
    exact h2.congr_deriv (by dsimp [f]; ring)
  have hint : IntervalIntegrable f volume x 2 :=
    (Continuous.intervalIntegrable (by fun_prop) x 2)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hcongr :
      (∫ u in x..(2 : ℝ), Real.log (p : ℝ) * (p : ℝ) ^ (-u)) = ∫ u in x..(2 : ℝ), f u := by
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    dsimp [f]; rw [hFp]
  rw [hcongr, hFTC]
  dsimp [F]
  rw [hFp, hFp]
  ring

private theorem sum_inv_sq_primes_le_two (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    (∑ p ∈ S, (p : ℝ) ^ (-(2 : ℝ))) ≤ 2 := by
  by_cases hne : S.Nonempty
  · let M := S.max' hne
    have hsub : S ⊆ Finset.Icc 2 M := by
      intro p hp
      exact Finset.mem_Icc.mpr ⟨(hS p hp).two_le, Finset.le_max' S p hp⟩
    calc (∑ p ∈ S, (p : ℝ) ^ (-(2 : ℝ)))
        ≤ ∑ n ∈ Finset.Icc 2 M, (n : ℝ) ^ (-(2 : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ ≤ ∑ n ∈ Finset.Icc 2 M, ((1 : ℝ) / ((n : ℝ) - 1) - 1 / (n : ℝ)) := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          have hn2 : (2 : ℝ) ≤ (n : ℝ) := by
            exact_mod_cast (Finset.mem_Icc.mp hn).1
          have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
          have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
          rw [show (n : ℝ) ^ (-(2 : ℝ)) = 1 / ((n : ℝ) * (n : ℝ)) by
            rw [Real.rpow_neg hn_pos.le, Real.rpow_two, sq, one_div]]
          have htel : (1 : ℝ) / ((n : ℝ) - 1) - 1 / (n : ℝ) =
              1 / (((n : ℝ) - 1) * (n : ℝ)) := by
            field_simp; ring
          rw [htel]
          gcongr
          linarith
      _ ≤ 2 := by
          have htel_sum : ∀ K : ℕ, 1 ≤ K →
              (∑ n ∈ Finset.Icc 2 K, ((1 : ℝ) / ((n : ℝ) - 1) - 1 / (n : ℝ))) =
                1 - 1 / (K : ℝ) := by
            intro K hK
            induction K, hK using Nat.le_induction with
            | base => simp
            | succ k hk ih =>
              have hIcc : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
                ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              have hnot : (k + 1) ∉ Finset.Icc 2 k := by simp
              rw [hIcc, Finset.sum_insert hnot, ih]
              push_cast; ring
          have hM1 : 1 ≤ M := by
            obtain ⟨p₀, hp₀⟩ := hne
            exact le_trans (by have := (hS p₀ hp₀).two_le; omega) (Finset.le_max' S p₀ hp₀)
          rw [htel_sum M hM1]
          have : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
          linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    norm_num

/-- Two-sided `O(1)`-accurate Dirichlet prime reciprocal estimates on `(1, 2]` for any invertible
residue class `a : ZMod q`, obtained by integrating `LFunctionResidueClassAux` over `[x, 2]`. -/
theorem exists_prime_ap_rpow_bounds {q : ℕ} [NeZero q] (a : ZMod q) (ha : IsUnit a) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Set.Ioc (1 : ℝ) 2,
      (∀ N : ℕ,
        (∑ p ∈ (Finset.Icc 1 N).filter (fun p : ℕ ↦ p.Prime ∧ (p : ZMod q) = a),
          (p : ℝ) ^ (-x)) ≤
          (q.totient : ℝ)⁻¹ * Real.log ((x - 1)⁻¹) + C) ∧
      (∃ N : ℕ,
        (q.totient : ℝ)⁻¹ * Real.log ((x - 1)⁻¹) - C ≤
          ∑ p ∈ (Finset.Icc 1 N).filter (fun p : ℕ ↦ p.Prime ∧ (p : ZMod q) = a),
            (p : ℝ) ^ (-x)) := by
  open ArithmeticFunction.vonMangoldt in
  have hH : ∀ {u : ℝ}, 1 < u →
      (∑' n : ℕ, residueClass a n / (n : ℝ) ^ u) =
        (LFunctionResidueClassAux a (u : ℂ)).re + (q.totient : ℝ)⁻¹ / (u - 1) := by
    intro u hu
    have hu_re : (u : ℂ) ∈ {s : ℂ | 1 < s.re} := by
      simp [hu]
    refine Complex.ofReal_injective ?_
    simp only [Complex.ofReal_tsum, Complex.ofReal_div,
      Complex.ofReal_cpow (Nat.cast_nonneg _), Complex.ofReal_natCast,
      Complex.ofReal_add, Complex.ofReal_inv, Complex.ofReal_sub, Complex.ofReal_one]
    simp_rw [← LFunctionResidueClassAux_real ha hu,
      eqOn_LFunctionResidueClassAux ha hu_re,
      sub_add_cancel, LSeries, LSeries.term]
    refine tsum_congr fun n ↦ ?_
    split_ifs with hn
    · simp [hn]
    · rfl
  have hcont : ContinuousOn (fun u : ℝ ↦ (LFunctionResidueClassAux a (u : ℂ)).re) (Set.Icc 1 2) :=
    Complex.continuous_re.continuousOn.comp (t := Set.univ)
      (continuousOn_LFunctionResidueClassAux a) (fun _ _ ↦ trivial)
      |>.comp Complex.continuous_ofReal.continuousOn fun u hu ↦ by
        simpa only [Set.mem_ofPred_eq, Complex.ofReal_re] using hu.1
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  have hB_abs : ∀ u ∈ Set.Icc (1 : ℝ) 2, |(LFunctionResidueClassAux a (u : ℂ)).re| ≤ |B| := by
    intro u hu
    have := hB u hu
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_abs_self B)
  have hnp_sum : Summable (fun n : ℕ ↦ (if n.Prime then 0 else residueClass a n) / (n : ℝ)) :=
    summable_residueClass_non_primes_div a
  let C_np : ℝ := ∑' n : ℕ, (if n.Prime then 0 else residueClass a n) / (n : ℝ)
  have hC_np_nn : 0 ≤ C_np :=
    tsum_nonneg fun n ↦ by
      split_ifs
      · positivity
      · exact div_nonneg (residueClass_nonneg a n) (Nat.cast_nonneg n)
  let C : ℝ := |B| + C_np + 4
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun x hx ↦ ⟨?_, ?_⟩⟩
  · -- Upper bound uniformly for every N : ℕ
    intro N
    let S := (Finset.Icc 1 N).filter (fun p : ℕ ↦ p.Prime ∧ (p : ZMod q) = a)
    have hpt : ∀ u ∈ Set.Icc x 2,
        (∑ p ∈ S, Real.log (p : ℝ) * (p : ℝ) ^ (-u)) ≤
          (q.totient : ℝ)⁻¹ / (u - 1) + |B| := by
      intro u hu
      have hu1 : 1 < u := lt_of_lt_of_le hx.1 hu.1
      have hsum_u : Summable (fun n : ℕ ↦ residueClass a n / (n : ℝ) ^ u) :=
        LSeries.summable_real_of_abscissaOfAbsConv_lt
          ((abscissaOfAbsConv_residueClass_le_one a).trans_lt (by exact_mod_cast hu1))
      have hfin_le :
          (∑ p ∈ S, Real.log (p : ℝ) * (p : ℝ) ^ (-u)) ≤
            ∑' n : ℕ, residueClass a n / (n : ℝ) ^ u := by
        calc (∑ p ∈ S, Real.log (p : ℝ) * (p : ℝ) ^ (-u))
            = ∑ p ∈ S, residueClass a p / (p : ℝ) ^ u := by
              refine Finset.sum_congr rfl fun p hp ↦ ?_
              have hpP : p.Prime := (Finset.mem_filter.mp hp).2.1
              have hpA : (p : ZMod q) = a := (Finset.mem_filter.mp hp).2.2
              have hrc : residueClass a p = Real.log (p : ℝ) := by
                rw [residueClass, Set.indicator_of_mem (by simpa using hpA),
                  ArithmeticFunction.vonMangoldt_apply_prime hpP]
              rw [hrc, Real.rpow_neg (Nat.cast_nonneg p), div_eq_mul_inv]
          _ ≤ ∑' n : ℕ, residueClass a n / (n : ℝ) ^ u :=
              hsum_u.sum_le_tsum S (fun n _ ↦
                div_nonneg (residueClass_nonneg a n) (Real.rpow_nonneg (Nat.cast_nonneg n) u))
      rw [hH hu1] at hfin_le
      have habs := (le_abs_self _).trans (hB_abs u ⟨hu1.le, hu.2⟩)
      linarith
    -- Integrate over u ∈ [x, 2]
    have hcont_term : ∀ p ∈ S, Continuous (fun u : ℝ ↦ Real.log (p : ℝ) * (p : ℝ) ^ (-u)) := by
      intro p hp
      have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.mem_filter.mp hp).2.1.ne_zero
      exact continuous_const.mul ((Real.continuous_const_rpow hp0).comp continuous_neg)
    have hint_lhs : IntervalIntegrable
        (fun u : ℝ ↦ ∑ p ∈ S, Real.log (p : ℝ) * (p : ℝ) ^ (-u)) volume x 2 :=
      (continuous_finsetSum S hcont_term).intervalIntegrable x 2
    have hint_rhs : IntervalIntegrable
        (fun u : ℝ ↦ (q.totient : ℝ)⁻¹ / (u - 1) + |B|) volume x 2 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hx.2]
      refine ContinuousOn.add ?_ continuousOn_const
      refine continuousOn_const.div (continuousOn_id.sub continuousOn_const) fun u hu ↦ ?_
      have : 1 < u := lt_of_lt_of_le hx.1 hu.1
      linarith
    have hint_le := intervalIntegral.integral_mono_on hx.2 hint_lhs hint_rhs hpt
    have hlhs_eval :
        (∫ u in x..(2 : ℝ), ∑ p ∈ S, Real.log (p : ℝ) * (p : ℝ) ^ (-u)) =
          (∑ p ∈ S, (p : ℝ) ^ (-x)) - (∑ p ∈ S, (p : ℝ) ^ (-(2 : ℝ))) := by
      rw [intervalIntegral.integral_finsetSum (fun p hp ↦ (hcont_term p hp).intervalIntegrable x 2)]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      exact integral_log_mul_rpow_neg (Finset.mem_filter.mp hp).2.1.two_le x
    have hrhs_eval :
        (∫ u in x..(2 : ℝ), ((q.totient : ℝ)⁻¹ / (u - 1) + |B|)) =
          (q.totient : ℝ)⁻¹ * Real.log ((x - 1)⁻¹) + |B| * (2 - x) := by
      have hint1 : IntervalIntegrable (fun u : ℝ ↦ (q.totient : ℝ)⁻¹ * (u - 1)⁻¹) volume x 2 := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le hx.2]
        refine continuousOn_const.mul (ContinuousOn.inv₀
          (continuousOn_id.sub continuousOn_const) fun u hu ↦ ?_)
        linarith [hx.1, hu.1]
      have heq_fn : (fun u : ℝ ↦ (q.totient : ℝ)⁻¹ / (u - 1) + |B|) =
          (fun u : ℝ ↦ (q.totient : ℝ)⁻¹ * (u - 1)⁻¹ + |B|) := by
        ext u; rw [div_eq_mul_inv]
      rw [heq_fn, intervalIntegral.integral_add hint1 intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right (·⁻¹) 1,
        integral_inv_of_pos (by linarith [hx.1]) (by norm_num),
        intervalIntegral.integral_const, smul_eq_mul]
      have hdiv : ((2 : ℝ) - 1) / (x - 1) = (x - 1)⁻¹ := by ring
      rw [hdiv]
      ring
    rw [hlhs_eval, hrhs_eval] at hint_le
    have hsq2 : (∑ p ∈ S, (p : ℝ) ^ (-(2 : ℝ))) ≤ 2 :=
      sum_inv_sq_primes_le_two S (fun p hp ↦ (Finset.mem_filter.mp hp).2.1)
    have h2x : |B| * (2 - x) ≤ |B| := by
      nlinarith [abs_nonneg B, hx.1, hx.2]
    dsimp [C]
    linarith
  · -- Lower bound for a sufficiently large finite cutoff N
    have hsum_x : Summable (fun n : ℕ ↦ residueClass a n / (n : ℝ) ^ x) :=
      LSeries.summable_real_of_abscissaOfAbsConv_lt
        ((abscissaOfAbsConv_residueClass_le_one a).trans_lt (by exact_mod_cast hx.1))
    -- Pick N large enough that the tail above N at exponent x is ≤ 1
    have htend : Tendsto
        (fun N : ℕ ↦ ∑ n ∈ Finset.range (N + 1), residueClass a n / (n : ℝ) ^ x)
        atTop (𝓝 (∑' n : ℕ, residueClass a n / (n : ℝ) ^ x)) :=
      (hsum_x.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
    have hev := htend.eventually (Metric.ball_mem_nhds _ zero_lt_one)
    obtain ⟨N, hN_ball⟩ := hev.exists
    rw [Real.dist_eq, abs_sub_comm] at hN_ball
    let S := (Finset.Icc 1 N).filter (fun p : ℕ ↦ p.Prime ∧ (p : ZMod q) = a)
    have htail_le1 :
        (∑' n : ℕ, residueClass a n / (n : ℝ) ^ x) -
          (∑ n ∈ Finset.range (N + 1), residueClass a n / (n : ℝ) ^ x) ≤ 1 := by
      linarith [(le_abs_self _).trans hN_ball.le]
    -- Pointwise lower bound for every u ∈ [x, 2]
    have hpt : ∀ u ∈ Set.Icc x 2,
        (q.totient : ℝ)⁻¹ / (u - 1) - (|B| + C_np + 1) ≤
          ∑ p ∈ S, Real.log (p : ℝ) * (p : ℝ) ^ (-u) := by
      intro u hu
      have hu1 : 1 < u := lt_of_lt_of_le hx.1 hu.1
      have hsum_u : Summable (fun n : ℕ ↦ residueClass a n / (n : ℝ) ^ u) :=
        LSeries.summable_real_of_abscissaOfAbsConv_lt
          ((abscissaOfAbsConv_residueClass_le_one a).trans_lt (by exact_mod_cast hu1))
      -- Split tsum at Finset.range (N + 1)
      have hsplit_u :
          (∑' n : ℕ, residueClass a n / (n : ℝ) ^ u) ≤
            (∑ n ∈ Finset.range (N + 1), residueClass a n / (n : ℝ) ^ u) + 1 := by
        have hdiff_mono :
            (∑' n : ℕ, residueClass a n / (n : ℝ) ^ u) -
              (∑ n ∈ Finset.range (N + 1), residueClass a n / (n : ℝ) ^ u) ≤
            (∑' n : ℕ, residueClass a n / (n : ℝ) ^ x) -
              (∑ n ∈ Finset.range (N + 1), residueClass a n / (n : ℝ) ^ x) := by
          rw [← hsum_u.sum_add_tsum_compl (s := Finset.range (N + 1)),
            ← hsum_x.sum_add_tsum_compl (s := Finset.range (N + 1)),
            add_sub_cancel_left, add_sub_cancel_left]
          refine Summable.tsum_le_tsum ?_ (hsum_u.subtype _) (hsum_x.subtype _)
          intro ⟨n, _⟩
          dsimp
          rcases n.eq_zero_or_pos with rfl | hn_pos
          · simp
          · refine div_le_div_of_nonneg_left (residueClass_nonneg a n)
              (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn_pos) x) ?_
            exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn_pos) hu.1
        linarith
      -- Split Finset.range (N + 1) into primes (which lie in S) and non-primes (bounded by C_np)
      have hfin_split :
          (∑ n ∈ Finset.range (N + 1), residueClass a n / (n : ℝ) ^ u) ≤
            (∑ p ∈ S, Real.log (p : ℝ) * (p : ℝ) ^ (-u)) + C_np := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (N + 1)) Nat.Prime]
        have hprimes_eq :
            (∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime,
              residueClass a p / (p : ℝ) ^ u) =
            ∑ p ∈ S, Real.log (p : ℝ) * (p : ℝ) ^ (-u) := by
          rw [← Finset.sum_filter_add_sum_filter_not
            ((Finset.range (N + 1)).filter Nat.Prime) (fun p : ℕ ↦ (p : ZMod q) = a)]
          have hzero :
              (∑ p ∈ ((Finset.range (N + 1)).filter Nat.Prime).filter
                (fun p : ℕ ↦ ¬(p : ZMod q) = a),
                residueClass a p / (p : ℝ) ^ u) = 0 := by
            refine Finset.sum_eq_zero fun p hp ↦ ?_
            have hna : (p : ZMod q) ≠ a := (Finset.mem_filter.mp hp).2
            rw [residueClass, Set.indicator_of_notMem (by simpa using hna), zero_div]
          rw [hzero, add_zero]
          have hset_eq :
              ((Finset.range (N + 1)).filter Nat.Prime).filter (fun p : ℕ ↦ (p : ZMod q) = a) = S := by
            ext p
            simp only [S, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
            constructor
            · rintro ⟨⟨h1, hpP⟩, ha'⟩
              exact ⟨⟨hpP.pos, by omega⟩, hpP, ha'⟩
            · rintro ⟨⟨_, h2⟩, hpP, ha'⟩
              exact ⟨⟨by omega, hpP⟩, ha'⟩
          rw [hset_eq]
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          have hpP : p.Prime := (Finset.mem_filter.mp hp).2.1
          have hpA : (p : ZMod q) = a := (Finset.mem_filter.mp hp).2.2
          rw [residueClass, Set.indicator_of_mem (by simpa using hpA),
            ArithmeticFunction.vonMangoldt_apply_prime hpP,
            Real.rpow_neg (Nat.cast_nonneg p), div_eq_mul_inv]
        have hnonp_le :
            (∑ n ∈ (Finset.range (N + 1)).filter (fun n ↦ ¬n.Prime),
              residueClass a n / (n : ℝ) ^ u) ≤ C_np := by
          calc (∑ n ∈ (Finset.range (N + 1)).filter (fun n ↦ ¬n.Prime),
                  residueClass a n / (n : ℝ) ^ u)
              ≤ ∑ n ∈ (Finset.range (N + 1)).filter (fun n ↦ ¬n.Prime),
                  (if n.Prime then 0 else residueClass a n) / (n : ℝ) := by
                refine Finset.sum_le_sum fun n hn ↦ ?_
                have hnotP : ¬n.Prime := (Finset.mem_filter.mp hn).2
                simp only [hnotP, ↓reduceIte]
                rcases n.eq_zero_or_pos with rfl | hn_pos
                · simp
                · refine div_le_div_of_nonneg_left (residueClass_nonneg a n)
                    (Nat.cast_pos.mpr hn_pos) ?_
                  conv_lhs => rw [← Real.rpow_one (n : ℝ)]
                  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn_pos) hu1.le
            _ ≤ C_np :=
                hnp_sum.sum_le_tsum _ fun n _ ↦ by
                  split_ifs
                  · positivity
                  · exact div_nonneg (residueClass_nonneg a n) (Nat.cast_nonneg n)
        linarith
      have hlow_u : (q.totient : ℝ)⁻¹ / (u - 1) - |B| ≤
          ∑' n : ℕ, residueClass a n / (n : ℝ) ^ u := by
        rw [hH hu1]
        have := neg_abs_le (LFunctionResidueClassAux a (u : ℂ)).re
        have := hB_abs u ⟨hu1.le, hu.2⟩
        linarith
      linarith
    -- Integrate over u ∈ [x, 2]
    have hcont_term : ∀ p ∈ S, Continuous (fun u : ℝ ↦ Real.log (p : ℝ) * (p : ℝ) ^ (-u)) := by
      intro p hp
      have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.mem_filter.mp hp).2.1.ne_zero
      exact continuous_const.mul ((Real.continuous_const_rpow hp0).comp continuous_neg)
    have hint_lhs : IntervalIntegrable
        (fun u : ℝ ↦ (q.totient : ℝ)⁻¹ / (u - 1) - (|B| + C_np + 1)) volume x 2 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hx.2]
      refine ContinuousOn.sub ?_ continuousOn_const
      refine continuousOn_const.div (continuousOn_id.sub continuousOn_const) fun u hu ↦ ?_
      linarith [hx.1, hu.1]
    have hint_rhs : IntervalIntegrable
        (fun u : ℝ ↦ ∑ p ∈ S, Real.log (p : ℝ) * (p : ℝ) ^ (-u)) volume x 2 :=
      (continuous_finsetSum S hcont_term).intervalIntegrable x 2
    have hint_le := intervalIntegral.integral_mono_on hx.2 hint_lhs hint_rhs hpt
    have hrhs_eval :
        (∫ u in x..(2 : ℝ), ∑ p ∈ S, Real.log (p : ℝ) * (p : ℝ) ^ (-u)) =
          (∑ p ∈ S, (p : ℝ) ^ (-x)) - (∑ p ∈ S, (p : ℝ) ^ (-(2 : ℝ))) := by
      rw [intervalIntegral.integral_finsetSum
        (fun p hp ↦ (hcont_term p hp).intervalIntegrable x 2), ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p hp ↦
        integral_log_mul_rpow_neg (Finset.mem_filter.mp hp).2.1.two_le x
    have hlhs_eval :
        (∫ u in x..(2 : ℝ), ((q.totient : ℝ)⁻¹ / (u - 1) - (|B| + C_np + 1))) =
          (q.totient : ℝ)⁻¹ * Real.log ((x - 1)⁻¹) - (|B| + C_np + 1) * (2 - x) := by
      have hint1 : IntervalIntegrable (fun u : ℝ ↦ (q.totient : ℝ)⁻¹ * (u - 1)⁻¹) volume x 2 := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le hx.2]
        refine continuousOn_const.mul (ContinuousOn.inv₀
          (continuousOn_id.sub continuousOn_const) fun u hu ↦ ?_)
        linarith [hx.1, hu.1]
      have heq_fn : (fun u : ℝ ↦ (q.totient : ℝ)⁻¹ / (u - 1) - (|B| + C_np + 1)) =
          (fun u : ℝ ↦ (q.totient : ℝ)⁻¹ * (u - 1)⁻¹ - (|B| + C_np + 1)) := by
        ext u; rw [div_eq_mul_inv]
      rw [heq_fn, intervalIntegral.integral_sub hint1 intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right (·⁻¹) 1,
        integral_inv_of_pos (by linarith [hx.1]) (by norm_num),
        intervalIntegral.integral_const, smul_eq_mul]
      have hdiv : ((2 : ℝ) - 1) / (x - 1) = (x - 1)⁻¹ := by ring
      rw [hdiv]; ring
    rw [hlhs_eval, hrhs_eval] at hint_le
    have hsq_nn : (0 : ℝ) ≤ ∑ p ∈ S, (p : ℝ) ^ (-(2 : ℝ)) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    have h2x : (|B| + C_np + 1) * (2 - x) ≤ |B| + C_np + 1 := by
      nlinarith [abs_nonneg B, hC_np_nn, hx.1, hx.2]
    refine ⟨N, ?_⟩
    dsimp [C]
    linarith

/-! ## Section 2: General Multiplicative Wirsing–Chebyshev Sieve and `O(X (log X)^{-5/8})` Bounds -/

/-- Unconstrained `1 mod 4` squarefree admissibility predicate (`n` squarefree, all prime factors
`p ≡ 1 (mod 4)`). -/
def AdmissibleAll (n : ℕ) : Prop :=
  Squarefree n ∧ ∀ p : ℕ, p.Prime → p ∣ n → p % 4 = 1

/-- Finite sample `S_all(Y) = {1 ≤ n ≤ Y : AdmissibleAll n}`. -/
noncomputable def allSampleFinset (Y : ℕ) : Finset ℕ :=
  (Finset.Icc 1 Y).filter AdmissibleAll

theorem pi3SampleFinset_subset_allSampleFinset (h X : ℕ) :
    pi3SampleFinset h X ⊆ allSampleFinset X := by
  intro n hn
  rw [mem_pi3SampleFinset_iff] at hn
  rw [allSampleFinset, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨⟨hn.1, hn.2.1⟩, hn.2.2.1, hn.2.2.2.2⟩

theorem AdmissibleAll.of_dvd {n d : ℕ} (hn : AdmissibleAll n) (hd : d ∣ n) :
    AdmissibleAll d :=
  ⟨hn.1.squarefree_of_dvd hd, fun p hp hpd ↦ hn.2 p hp (dvd_trans hpd hd)⟩

theorem AdmissibleAll.mul {a b : ℕ} (ha : AdmissibleAll a) (hb : AdmissibleAll b)
    (hcop : Nat.Coprime a b) : AdmissibleAll (a * b) := by
  refine ⟨(Nat.squarefree_mul hcop).mpr ⟨ha.1, hb.1⟩, fun p hp hdvd ↦ ?_⟩
  rcases hp.prime.dvd_mul.mp hdvd with hpa | hpb
  · exact ha.2 p hp hpa
  · exact hb.2 p hp hpb

theorem AdmissibleAll.mod24_mem {n : ℕ} (hn : AdmissibleAll n) :
    n % 24 ∈ ({1, 5, 13, 17} : Finset ℕ) := by
  have hprod : ∏ p ∈ n.primeFactors, p = n := Nat.prod_primeFactors_of_squarefree hn.1
  rw [← hprod]
  have hmem_primes : ∀ p ∈ n.primeFactors, p % 24 ∈ ({1, 5, 13, 17} : Finset ℕ) := by
    intro p hp
    have hpP := Nat.prime_of_mem_primeFactors hp
    have hp4 := hn.2 p hpP (Nat.dvd_of_mem_primeFactors hp)
    have hp_ne3 : p ≠ 3 := by omega
    have hnot3 : ¬(3 ∣ p) := fun hd ↦
      hp_ne3 (((Nat.dvd_prime hpP).mp hd).resolve_left (by decide)).symm
    have : p % 3 ≠ 0 := fun h0 ↦ hnot3 (Nat.dvd_of_mod_eq_zero h0)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  revert hmem_primes
  refine Finset.induction_on n.primeFactors ?_ ?_
  · intro _; decide
  · intro p s hps ih hmem
    rw [Finset.prod_insert hps, Nat.mul_mod]
    have hp24 := hmem p (Finset.mem_insert_self p s)
    have hs24 := ih (fun q hq ↦ hmem q (Finset.mem_insert_of_mem hq))
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp24 hs24 ⊢
    rcases hp24 with h1 | h1 | h1 | h1 <;>
      rcases hs24 with h2 | h2 | h2 | h2 <;>
      (rw [h1, h2]; decide)

theorem AdmissibleAll.mul_self_mod24 {n : ℕ} (hn : AdmissibleAll n) :
    (n * n) % 24 = 1 := by
  have hm := hn.mod24_mem
  rw [Nat.mul_mod]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with h | h | h | h <;> rw [h]

/-- General finite squarefree sub-product inequality: for any finite set of primes `P`, any
non-negative prime weights `g : ℕ → ℝ`, and any finite set `A` of positive squarefree integers
whose prime factors lie in `P`, `∑ m ∈ A, (∏ p ∈ m.primeFactors, g p) ≤ ∏ p ∈ P, (1 + g p)`. -/
private theorem sum_squarefree_prod_le_euler (P : Finset ℕ)
    (hP_prime : ∀ p ∈ P, p.Prime) (g : ℕ → ℝ) (hg : ∀ p ∈ P, 0 ≤ g p) :
    ∀ A : Finset ℕ,
      (∀ m ∈ A, Squarefree m ∧ m ≠ 0 ∧ m.primeFactors ⊆ P) →
      (∑ m ∈ A, ∏ p ∈ m.primeFactors, g p) ≤ ∏ p ∈ P, (1 + g p) := by
  induction P using Finset.induction_on with
  | empty =>
    intro A hA
    have hsub1 : A ⊆ {1} := by
      intro m hm
      obtain ⟨hsq, _, hpf⟩ := hA m hm
      have hemp : m.primeFactors = ∅ := Finset.subset_empty.mp hpf
      have h1 : m = 1 := by
        rw [← Nat.prod_primeFactors_of_squarefree hsq, hemp, Finset.prod_empty]
      exact Finset.mem_singleton.mpr h1
    calc (∑ m ∈ A, ∏ p ∈ m.primeFactors, g p)
        ≤ ∑ m ∈ ({1} : Finset ℕ), ∏ p ∈ m.primeFactors, g p :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun m hm _ ↦ by
            rcases Finset.mem_singleton.mp hm with rfl
            simp
      _ = 1 := by simp
      _ = ∏ p ∈ (∅ : Finset ℕ), (1 + g p) := by simp
  | @insert q P hqP ih =>
    have hq_prime : q.Prime := hP_prime q (Finset.mem_insert_self q P)
    have hP' : ∀ p ∈ P, p.Prime := fun p hp ↦ hP_prime p (Finset.mem_insert_of_mem hp)
    have hg' : ∀ p ∈ P, 0 ≤ g p := fun p hp ↦ hg p (Finset.mem_insert_of_mem hp)
    have hq_nn : 0 ≤ g q := hg q (Finset.mem_insert_self q P)
    intro A hA
    rw [← Finset.sum_filter_add_sum_filter_not A (fun m ↦ q ∣ m)]
    let A₁ := A.filter (fun m ↦ q ∣ m)
    let A₀ := A.filter (fun m ↦ ¬q ∣ m)
    have h0 : (∑ m ∈ A₀, ∏ p ∈ m.primeFactors, g p) ≤ ∏ p ∈ P, (1 + g p) := by
      refine ih hP' hg' A₀ fun m hm ↦ ?_
      obtain ⟨hmA, hnotq⟩ := Finset.mem_filter.mp hm
      obtain ⟨hsq, hm0, hsub⟩ := hA m hmA
      refine ⟨hsq, hm0, fun p hp ↦ ?_⟩
      rcases Finset.mem_insert.mp (hsub hp) with rfl | hpP
      · exact absurd (Nat.dvd_of_mem_primeFactors hp) hnotq
      · exact hpP
    have h1 : (∑ m ∈ A₁, ∏ p ∈ m.primeFactors, g p) ≤ g q * ∏ p ∈ P, (1 + g p) := by
      let B := A₁.image (· / q)
      have hinj : ∀ m₁ ∈ A₁, ∀ m₂ ∈ A₁, m₁ / q = m₂ / q → m₁ = m₂ := by
        intro m₁ hm₁ m₂ hm₂ heq
        have hd₁ := (Finset.mem_filter.mp hm₁).2
        have hd₂ := (Finset.mem_filter.mp hm₂).2
        rw [← Nat.div_mul_cancel hd₁, heq, Nat.div_mul_cancel hd₂]
      have hpf_div : ∀ m ∈ A₁, m.primeFactors = insert q (m / q).primeFactors ∧
          q ∉ (m / q).primeFactors ∧ Squarefree (m / q) ∧ m / q ≠ 0 ∧
          (m / q).primeFactors ⊆ P := by
        intro m hm
        obtain ⟨hmA, hqm⟩ := Finset.mem_filter.mp hm
        obtain ⟨hsq, hm0, hsub⟩ := hA m hmA
        have hd_eq : (m / q) * q = m := Nat.div_mul_cancel hqm
        have hsq_d : Squarefree (m / q) := hsq.squarefree_of_dvd ⟨q, hd_eq.symm⟩
        have hd0 : m / q ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hd_eq; exact hm0 hd_eq.symm
        have hnot_qd : ¬(q ∣ m / q) := by
          intro hqd
          rcases hqd with ⟨k, hk⟩
          have : q * q ∣ m := ⟨k, by rw [← hd_eq, hk]; ring⟩
          exact hq_prime.not_isUnit (hsq q this)
        have hq_not_pf : q ∉ (m / q).primeFactors :=
          fun hmem ↦ hnot_qd (Nat.dvd_of_mem_primeFactors hmem)
        have hpf_eq : m.primeFactors = insert q (m / q).primeFactors := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert, ne_eq, hm0, hd0, not_false_eq_true,
            and_true]
          constructor
          · rintro ⟨hpP, hpm⟩
            rw [← hd_eq] at hpm
            rcases hpP.prime.dvd_mul.mp hpm with hpd | hpq
            · exact Or.inr ⟨hpP, hpd⟩
            · exact Or.inl (((Nat.dvd_prime hq_prime).mp hpq).resolve_left hpP.ne_one)
          · rintro (rfl | ⟨hpP, hpd⟩)
            · exact ⟨hq_prime, hqm⟩
            · exact ⟨hpP, dvd_trans hpd ⟨q, hd_eq.symm⟩⟩
        have hsub_d : (m / q).primeFactors ⊆ P := by
          intro p hp
          have hp_ins : p ∈ insert q P := hsub (hpf_eq ▸ Finset.mem_insert_of_mem hp)
          rcases Finset.mem_insert.mp hp_ins with rfl | hpP
          · exact absurd hp hq_not_pf
          · exact hpP
        exact ⟨hpf_eq, hq_not_pf, hsq_d, hd0, hsub_d⟩
      have hrew :
          (∑ m ∈ A₁, ∏ p ∈ m.primeFactors, g p) =
            g q * ∑ d ∈ B, ∏ p ∈ d.primeFactors, g p := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun m _ ↦ m / q) ?_ ?_ ?_ ?_
        · intro m hm; exact Finset.mem_image_of_mem _ hm
        · exact hinj
        · intro d hd
          rcases Finset.mem_image.mp hd with ⟨m, hm, rfl⟩
          exact ⟨m, hm, rfl⟩
        · intro m hm
          obtain ⟨hpf_eq, hq_not, _⟩ := hpf_div m hm
          rw [hpf_eq, Finset.prod_insert hq_not]
      rw [hrew]
      refine mul_le_mul_of_nonneg_left (ih hP' hg' B fun d hd ↦ ?_) hq_nn
      rcases Finset.mem_image.mp hd with ⟨m, hm, rfl⟩
      obtain ⟨_, _, hsq_d, hd0, hsub_d⟩ := hpf_div m hm
      exact ⟨hsq_d, hd0, hsub_d⟩
    rw [Finset.prod_insert hqP]
    linarith

/-- Exact finite Euler product expansion over all `2^{|P|}` squarefree products of `P`. -/
private theorem euler_prod_le_sum_allSample (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p % 4 = 1) (x : ℝ) :
    (∏ p ∈ P, (1 + (p : ℝ) ^ (-x))) ≤
      ∑ m ∈ allSampleFinset (∏ p ∈ P, p), (m : ℝ) ^ (-x) := by
  have hcomm : (∏ p ∈ P, (1 + (p : ℝ) ^ (-x))) = ∏ p ∈ P, ((p : ℝ) ^ (-x) + 1) :=
    Finset.prod_congr rfl fun p _ ↦ add_comm _ _
  rw [hcomm, Finset.prod_add]
  have hrpow_prod : ∀ S : Finset ℕ,
      (∏ p ∈ S, (p : ℝ) ^ (-x)) = ((∏ p ∈ S, p : ℕ) : ℝ) ^ (-x) := by
    intro S
    rw [Nat.cast_prod]
    induction S using Finset.induction_on with
    | empty => simp
    | @insert p S hpS ihS =>
      rw [Finset.prod_insert hpS, Finset.prod_insert hpS,
        Real.mul_rpow (by positivity) (Finset.prod_nonneg fun _ _ ↦ by positivity), ihS]
  have hsum_pow :
      (∑ S ∈ P.powerset, (∏ p ∈ S, (p : ℝ) ^ (-x)) * (∏ _p ∈ P \ S, (1 : ℝ))) =
        ∑ S ∈ P.powerset, ((∏ p ∈ S, p : ℕ) : ℝ) ^ (-x) := by
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Finset.prod_const_one, mul_one, hrpow_prod S]
  rw [hsum_pow]
  have hmaps : ∀ S ∈ P.powerset, (∏ p ∈ S, p) ∈ allSampleFinset (∏ p ∈ P, p) := by
    intro S hS
    have hSP : S ⊆ P := Finset.mem_powerset.mp hS
    have hpos_all : ∀ p ∈ P, 0 < p := fun p hp ↦ (hP p hp).1.pos
    have hprod_pos : 1 ≤ ∏ p ∈ S, p :=
      Nat.succ_le_of_lt (Finset.prod_pos fun p hp ↦ hpos_all p (hSP hp))
    have hprod_le : ∏ p ∈ S, p ≤ ∏ p ∈ P, p := by
      have hdvd : (∏ p ∈ S, p) ∣ (∏ p ∈ P, p) := by
        rw [← Finset.prod_sdiff hSP]
        exact dvd_mul_left _ _
      exact Nat.le_of_dvd (Finset.prod_pos hpos_all) hdvd
    have hAdm : AdmissibleAll (∏ p ∈ S, p) := by
      have hsub : ∀ T : Finset ℕ, T ⊆ P → AdmissibleAll (∏ p ∈ T, p) := by
        intro T
        induction T using Finset.induction_on with
        | empty =>
          intro _
          exact ⟨squarefree_one, fun p hp hd ↦ absurd hd hp.not_dvd_one⟩
        | @insert q T hqT ih =>
          intro hTP
          rw [Finset.prod_insert hqT]
          have hqP := hP q (hTP (Finset.mem_insert_self q T))
          have hq_adm : AdmissibleAll q :=
            ⟨hqP.1.squarefree, fun p hp hd ↦ by
              have : p = q := ((Nat.dvd_prime hqP.1).mp hd).resolve_left hp.ne_one
              rw [this]; exact hqP.2⟩
          have hT_adm := ih (fun r hr ↦ hTP (Finset.mem_insert_of_mem hr))
          have hcop : Nat.Coprime q (∏ p ∈ T, p) :=
            Nat.Coprime.prod_right fun r hr ↦
              (Nat.coprime_primes hqP.1 (hP r (hTP (Finset.mem_insert_of_mem hr))).1).mpr
                fun heq ↦ hqT (heq ▸ hr)
          exact hq_adm.mul hT_adm hcop
      exact hsub S hSP
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hprod_pos, hprod_le⟩, hAdm⟩
  have hinj : ∀ S₁ ∈ P.powerset, ∀ S₂ ∈ P.powerset,
      (∏ p ∈ S₁, p) = (∏ p ∈ S₂, p) → S₁ = S₂ := by
    intro S₁ hS₁ S₂ hS₂ heq
    have hSP₁ := Finset.mem_powerset.mp hS₁
    have hSP₂ := Finset.mem_powerset.mp hS₂
    ext q
    constructor <;> intro hq
    · have hqP := (hP q (hSP₁ hq)).1
      have hdvd : q ∣ ∏ p ∈ S₂, p := heq ▸ Finset.dvd_prod_of_mem _ hq
      obtain ⟨r, hrS₂, hqr⟩ := Prime.exists_mem_finset_dvd hqP.prime hdvd
      have hrP := (hP r (hSP₂ hrS₂)).1
      have hqe : q = r := ((Nat.dvd_prime hrP).mp hqr).resolve_left hqP.ne_one
      rwa [hqe]
    · have hqP := (hP q (hSP₂ hq)).1
      have hdvd : q ∣ ∏ p ∈ S₁, p := heq.symm ▸ Finset.dvd_prod_of_mem _ hq
      obtain ⟨r, hrS₁, hqr⟩ := Prime.exists_mem_finset_dvd hqP.prime hdvd
      have hrP := (hP r (hSP₁ hrS₁)).1
      have hqe : q = r := ((Nat.dvd_prime hrP).mp hqr).resolve_left hqP.ne_one
      rwa [hqe]
  calc (∑ S ∈ P.powerset, ((∏ p ∈ S, p : ℕ) : ℝ) ^ (-x))
      = ∑ m ∈ P.powerset.image (fun S ↦ ∏ p ∈ S, p), (m : ℝ) ^ (-x) :=
        (Finset.sum_image (f := fun m : ℕ ↦ (m : ℝ) ^ (-x)) hinj).symm
    _ ≤ ∑ m ∈ allSampleFinset (∏ p ∈ P, p), (m : ℝ) ^ (-x) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ by positivity
        intro m hm
        rcases Finset.mem_image.mp hm with ⟨S, hS, rfl⟩
        exact hmaps S hS

/-- General Wirsing–Chebyshev + Rankin upper sieve inequality on `allSampleFinset Y`:
for any prime factor weight `f : ℕ → ℝ` with `0 ≤ f p ≤ 1`,
`∑_{n ∈ allSampleFinset Y} (∏_{p ∣ n} f p) ≤ √Y + (2 (log 4 + 4) e Y / log Y) ∏_{p ≤ Y, p ≡ 1 (4)} (1 + f p · p^{-(1 + 1 / log Y)})`. -/
private theorem sum_admissibleAll_mulWeight_le {f : ℕ → ℝ}
    (hf0 : ∀ p, 0 ≤ f p) (hf1 : ∀ p, f p ≤ 1) {Y : ℕ} (hY : 3 ≤ Y) :
    (∑ n ∈ allSampleFinset Y, ∏ p ∈ n.primeFactors, f p) ≤
      Real.sqrt (Y : ℝ) +
        (2 * (Real.log 4 + 4) * Real.exp 1 * (Y : ℝ) / Real.log (Y : ℝ)) *
          ∏ p ∈ (Finset.Icc 1 Y).filter (fun p ↦ p.Prime ∧ p % 4 = 1),
            (1 + f p * (p : ℝ) ^ (-(1 + (Real.log (Y : ℝ))⁻¹))) := by
  let w : ℕ → ℝ := fun n ↦ ∏ p ∈ n.primeFactors, f p
  have hw0 : ∀ n, 0 ≤ w n := fun n ↦ Finset.prod_nonneg fun p _ ↦ hf0 p
  have hw1 : ∀ n, w n ≤ 1 := fun n ↦ by
    dsimp [w]
    induction n.primeFactors using Finset.induction_on with
    | empty => simp
    | @insert p s hp ih =>
      rw [Finset.prod_insert hp]
      calc f p * ∏ q ∈ s, f q ≤ 1 * 1 := mul_le_mul (hf1 p) ih (Finset.prod_nonneg fun q _ ↦ hf0 q) zero_le_one
        _ = 1 := mul_one 1
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by positivity
  have hY_gt1 : (1 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 1 < Y)
  have hlogY_pos : 0 < Real.log (Y : ℝ) := Real.log_pos hY_gt1
  -- Split allSampleFinset Y into n ≤ ⌊√Y⌋₊ and n > ⌊√Y⌋₊
  rw [← Finset.sum_filter_add_sum_filter_not (allSampleFinset Y)
    (fun n : ℕ ↦ (n : ℝ) ≤ Real.sqrt (Y : ℝ))]
  have hsmall :
      (∑ n ∈ (allSampleFinset Y).filter (fun n : ℕ ↦ (n : ℝ) ≤ Real.sqrt (Y : ℝ)), w n) ≤
        Real.sqrt (Y : ℝ) := by
    have hsub : (allSampleFinset Y).filter (fun n : ℕ ↦ (n : ℝ) ≤ Real.sqrt (Y : ℝ)) ⊆
        Finset.Icc 1 ⌊Real.sqrt (Y : ℝ)⌋₊ := by
      intro n hn
      obtain ⟨hnA, hn_le⟩ := Finset.mem_filter.mp hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hnA).1).1
      exact Finset.mem_Icc.mpr ⟨hn1, Nat.le_floor hn_le⟩
    calc (∑ n ∈ (allSampleFinset Y).filter (fun n : ℕ ↦ (n : ℝ) ≤ Real.sqrt (Y : ℝ)), w n)
        ≤ ∑ _n ∈ Finset.Icc 1 ⌊Real.sqrt (Y : ℝ)⌋₊, (1 : ℝ) := by
          calc _ ≤ ∑ n ∈ (allSampleFinset Y).filter (fun n : ℕ ↦ (n : ℝ) ≤ Real.sqrt (Y : ℝ)), (1 : ℝ) :=
                Finset.sum_le_sum fun n _ ↦ hw1 n
            _ ≤ ∑ _n ∈ Finset.Icc 1 ⌊Real.sqrt (Y : ℝ)⌋₊, (1 : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ zero_le_one
      _ = (⌊Real.sqrt (Y : ℝ)⌋₊ : ℝ) := by simp
      _ ≤ Real.sqrt (Y : ℝ) := Nat.floor_le (Real.sqrt_nonneg _)
  -- On n > √Y, 1 ≤ (2 / log Y) * log n
  have hlarge_log :
      (∑ n ∈ (allSampleFinset Y).filter (fun n : ℕ ↦ ¬(n : ℝ) ≤ Real.sqrt (Y : ℝ)), w n) ≤
        (2 / Real.log (Y : ℝ)) * ∑ n ∈ allSampleFinset Y, w n * Real.log (n : ℝ) := by
    rw [Finset.mul_sum]
    calc (∑ n ∈ (allSampleFinset Y).filter (fun n : ℕ ↦ ¬(n : ℝ) ≤ Real.sqrt (Y : ℝ)), w n)
        ≤ ∑ n ∈ (allSampleFinset Y).filter (fun n : ℕ ↦ ¬(n : ℝ) ≤ Real.sqrt (Y : ℝ)),
            (2 / Real.log (Y : ℝ)) * (w n * Real.log (n : ℝ)) := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          have hgt : Real.sqrt (Y : ℝ) < (n : ℝ) := not_le.mp (Finset.mem_filter.mp hn).2
          have hlog_sq : Real.log (Y : ℝ) / 2 < Real.log (n : ℝ) := by
            have hsq : (Y : ℝ) < (n : ℝ) ^ 2 := by
              have := mul_lt_mul'' hgt hgt (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
              rwa [Real.mul_self_sqrt hY_pos.le, ← sq] at this
            have hlog2 := Real.log_lt_log hY_pos hsq
            rw [Real.log_pow, Nat.cast_ofNat] at hlog2
            linarith
          have hratio : 1 ≤ (2 / Real.log (Y : ℝ)) * Real.log (n : ℝ) := by
            rw [div_mul_eq_mul_div, one_le_div hlogY_pos]
            linarith
          calc w n = w n * 1 := (mul_one _).symm
            _ ≤ w n * ((2 / Real.log (Y : ℝ)) * Real.log (n : ℝ)) :=
              mul_le_mul_of_nonneg_left hratio (hw0 n)
            _ = (2 / Real.log (Y : ℝ)) * (w n * Real.log (n : ℝ)) := by ring
      _ ≤ ∑ n ∈ allSampleFinset Y, (2 / Real.log (Y : ℝ)) * (w n * Real.log (n : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun n hn _ ↦ by
            have hn1 : (1 : ℝ) ≤ (n : ℝ) :=
              by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
            exact mul_nonneg (by positivity) (mul_nonneg (hw0 n) (Real.log_nonneg hn1))
  -- Expand log n = ∑_{p ∈ n.primeFactors} log p and swap summation to (m = n / p, p)
  have hcheb :
      (∑ n ∈ allSampleFinset Y, w n * Real.log (n : ℝ)) ≤
        (Real.log 4 + 4) * (Y : ℝ) * ∑ m ∈ allSampleFinset Y, w m / (m : ℝ) := by
    have hlog_n : ∀ n ∈ allSampleFinset Y,
        w n * Real.log (n : ℝ) = ∑ p ∈ n.primeFactors, w n * Real.log (p : ℝ) := by
      intro n hn
      obtain ⟨_, hnA⟩ := Finset.mem_filter.mp hn
      have hprod : ((∏ p ∈ n.primeFactors, p : ℕ) : ℝ) = (n : ℝ) := by
        exact_mod_cast Nat.prod_primeFactors_of_squarefree hnA.1
      rw [← hprod, Nat.cast_prod,
        Real.log_prod (fun p hp ↦ Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero),
        Finset.mul_sum]
    rw [Finset.sum_congr rfl hlog_n, Finset.sum_sigma']
    -- Map (n, p) with p ∈ n.primeFactors to (n / p, p) in sigma over m ∈ allSampleFinset Y
    let T := (allSampleFinset Y).sigma fun m ↦
      (Finset.Ioc 0 (Y / m)).filter Nat.Prime
    have hinj_map : ∀ x ∈ ((allSampleFinset Y).sigma fun n ↦ n.primeFactors),
        (⟨x.1 / x.2, x.2⟩ : Σ _m : ℕ, ℕ) ∈ T ∧
          w x.1 * Real.log (x.2 : ℝ) ≤ w (x.1 / x.2) * Real.log (x.2 : ℝ) := by
      rintro ⟨n, p⟩ hx
      dsimp at hx ⊢
      rw [Finset.mem_sigma] at hx
      obtain ⟨hnY, hp_pf⟩ := hx
      obtain ⟨hnIcc, hnAdm⟩ := Finset.mem_filter.mp hnY
      obtain ⟨hn1, hn_leY⟩ := Finset.mem_Icc.mp hnIcc
      have hpP : p.Prime := Nat.prime_of_mem_primeFactors hp_pf
      have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors hp_pf
      let m := n / p
      have hmp : m * p = n := Nat.div_mul_cancel hpn
      have hm_pos : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd hn1 hpn) hpP.pos
      have hm_leY : m ≤ Y := le_trans (Nat.div_le_self n p) hn_leY
      have hmAdm : AdmissibleAll m := hnAdm.of_dvd ⟨p, hmp.symm⟩
      have hp_le_div : p ≤ Y / m :=
        (Nat.le_div_iff_mul_le hm_pos).mpr (by rw [mul_comm, hmp]; exact hn_leY)
      have hnot_pm : ¬(p ∣ m) := by
        intro hpm
        rcases hpm with ⟨k, hk⟩
        have : p * p ∣ n := ⟨k, by rw [← hmp, hk]; ring⟩
        exact hpP.not_isUnit (hnAdm.1 p this)
      have hpf_eq : n.primeFactors = insert p m.primeFactors := by
        ext q
        simp only [Nat.mem_primeFactors, Finset.mem_insert, ne_eq]
        have hn0 : n ≠ 0 := Nat.ne_of_gt hn1
        have hm0 : m ≠ 0 := Nat.ne_of_gt hm_pos
        simp only [hn0, hm0, not_false_eq_true, and_true]
        constructor
        · rintro ⟨hqP, hqn⟩
          rw [← hmp] at hqn
          rcases hqP.prime.dvd_mul.mp hqn with hqm | hqp
          · exact Or.inr ⟨hqP, hqm⟩
          · exact Or.inl (((Nat.dvd_prime hpP).mp hqp).resolve_left hqP.ne_one)
        · rintro (rfl | ⟨hqP, hqm⟩)
          · exact ⟨hpP, hpn⟩
          · exact ⟨hqP, dvd_trans hqm ⟨p, hmp.symm⟩⟩
      have hwn : w n = f p * w m := by
        dsimp [w]
        rw [hpf_eq, Finset.prod_insert (fun hmem ↦ hnot_pm (Nat.dvd_of_mem_primeFactors hmem))]
      refine ⟨Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm_pos, hm_leY⟩, hmAdm⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hpP.pos, hp_le_div⟩, hpP⟩⟩, ?_⟩
      change w n * Real.log (p : ℝ) ≤ w m * Real.log (p : ℝ)
      rw [hwn]
      have hlogp_nn : 0 ≤ Real.log (p : ℝ) :=
        Real.log_nonneg (by exact_mod_cast hpP.one_lt.le)
      calc (f p * w m) * Real.log (p : ℝ)
          ≤ (1 * w m) * Real.log (p : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hf1 p) (hw0 m)) hlogp_nn
        _ = w m * Real.log (p : ℝ) := by rw [one_mul]
    have hinj : ∀ x₁ ∈ ((allSampleFinset Y).sigma fun n ↦ n.primeFactors),
        ∀ x₂ ∈ ((allSampleFinset Y).sigma fun n ↦ n.primeFactors),
        (⟨x₁.1 / x₁.2, x₁.2⟩ : Σ _m : ℕ, ℕ) = ⟨x₂.1 / x₂.2, x₂.2⟩ → x₁ = x₂ := by
      rintro ⟨n₁, p₁⟩ hx₁ ⟨n₂, p₂⟩ hx₂ heq
      have hp_eq : p₁ = p₂ := congrArg Sigma.snd heq
      subst hp_eq
      have hdiv_eq : n₁ / p₁ = n₂ / p₁ := congrArg Sigma.fst heq
      have hd₁ : p₁ ∣ n₁ := Nat.dvd_of_mem_primeFactors (Finset.mem_sigma.mp hx₁).2
      have hd₂ : p₁ ∣ n₂ := Nat.dvd_of_mem_primeFactors (Finset.mem_sigma.mp hx₂).2
      have hn_eq : n₁ = n₂ := by
        rw [← Nat.div_mul_cancel hd₁, hdiv_eq, Nat.div_mul_cancel hd₂]
      subst hn_eq; rfl
    calc (∑ x ∈ ((allSampleFinset Y).sigma fun n ↦ n.primeFactors), w x.1 * Real.log (x.2 : ℝ))
        ≤ ∑ x ∈ ((allSampleFinset Y).sigma fun n ↦ n.primeFactors),
            w (x.1 / x.2) * Real.log (x.2 : ℝ) :=
          Finset.sum_le_sum fun x hx ↦ (hinj_map x hx).2
      _ = ∑ y ∈ (((allSampleFinset Y).sigma fun n ↦ n.primeFactors).image
            fun x ↦ (⟨x.1 / x.2, x.2⟩ : Σ _m : ℕ, ℕ)),
            w y.1 * Real.log (y.2 : ℝ) :=
          (Finset.sum_image (f := fun y : Σ _ : ℕ, ℕ ↦ w y.1 * Real.log (y.2 : ℝ)) hinj).symm
      _ ≤ ∑ y ∈ T, w y.1 * Real.log (y.2 : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun y hy _ ↦ ?_
          · intro y hy
            rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
            exact (hinj_map x hx).1
          · have hpP : y.2.Prime := (Finset.mem_filter.mp (Finset.mem_sigma.mp hy).2).2
            exact mul_nonneg (hw0 y.1) (Real.log_nonneg (by exact_mod_cast hpP.one_lt.le))
      _ = ∑ m ∈ allSampleFinset Y, w m *
            (∑ p ∈ (Finset.Ioc 0 (Y / m)).filter Nat.Prime, Real.log (p : ℝ)) := by
          dsimp [T]
          rw [Finset.sum_sigma]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          dsimp only
          exact (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ m ∈ allSampleFinset Y, w m * ((Real.log 4 + 4) * ((Y : ℝ) / (m : ℝ))) := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          refine mul_le_mul_of_nonneg_left ?_ (hw0 m)
          have hth : (∑ p ∈ (Finset.Ioc 0 (Y / m)).filter Nat.Prime, Real.log (p : ℝ)) ≤
              Chebyshev.psi ((Y / m : ℕ) : ℝ) := by
            rw [Chebyshev.psi, Nat.floor_natCast]
            calc (∑ p ∈ (Finset.Ioc 0 (Y / m)).filter Nat.Prime, Real.log (p : ℝ))
                = ∑ p ∈ (Finset.Ioc 0 (Y / m)).filter Nat.Prime,
                    ArithmeticFunction.vonMangoldt p :=
                  Finset.sum_congr rfl fun p hp ↦
                    (ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2).symm
              _ ≤ ∑ k ∈ Finset.Ioc 0 (Y / m), ArithmeticFunction.vonMangoldt k :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                    fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg
          have hpsi := Chebyshev.psi_le_const_mul_self (show (0 : ℝ) ≤ ((Y / m : ℕ) : ℝ) by positivity)
          have hdiv_le : ((Y / m : ℕ) : ℝ) ≤ (Y : ℝ) / (m : ℝ) :=
            Nat.cast_div_le
          have hconst_pos : 0 ≤ Real.log 4 + 4 := by positivity
          exact hth.trans (hpsi.trans (mul_le_mul_of_nonneg_left hdiv_le hconst_pos))
      _ = (Real.log 4 + 4) * (Y : ℝ) * ∑ m ∈ allSampleFinset Y, w m / (m : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ by ring
  -- Apply Rankin's trick at x = 1 + 1 / log Y: for 1 ≤ m ≤ Y, 1 / m ≤ e * m^{-x}
  let x : ℝ := 1 + (Real.log (Y : ℝ))⁻¹
  let P_Y := (Finset.Icc 1 Y).filter (fun p ↦ p.Prime ∧ p % 4 = 1)
  have hrankin :
      (∑ m ∈ allSampleFinset Y, w m / (m : ℝ)) ≤
        Real.exp 1 * ∏ p ∈ P_Y, (1 + f p * (p : ℝ) ^ (-x)) := by
    calc (∑ m ∈ allSampleFinset Y, w m / (m : ℝ))
        ≤ ∑ m ∈ allSampleFinset Y, Real.exp 1 * (w m * (m : ℝ) ^ (-x)) := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          obtain ⟨hmIcc, _⟩ := Finset.mem_filter.mp hm
          obtain ⟨hm1, hmY⟩ := Finset.mem_Icc.mp hmIcc
          have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
          have hlog_le : Real.log (m : ℝ) ≤ Real.log (Y : ℝ) :=
            Real.log_le_log hm_pos (by exact_mod_cast hmY)
          have hexp_le : Real.log (m : ℝ) * (Real.log (Y : ℝ))⁻¹ ≤ 1 := by
            rw [← div_eq_mul_inv, div_le_one hlogY_pos]; exact hlog_le
          have hm_rpow :
              (m : ℝ)⁻¹ ≤ Real.exp 1 * (m : ℝ) ^ (-x) := by
            rw [Real.rpow_def_of_pos hm_pos, show Real.log (m : ℝ) * (-x) =
              -Real.log (m : ℝ) - Real.log (m : ℝ) * (Real.log (Y : ℝ))⁻¹ by dsimp [x]; ring,
              ← Real.exp_add, show 1 + (-Real.log (m : ℝ) - Real.log (m : ℝ) * (Real.log (Y : ℝ))⁻¹) =
              -Real.log (m : ℝ) + (1 - Real.log (m : ℝ) * (Real.log (Y : ℝ))⁻¹) by ring,
              Real.exp_add, Real.exp_neg, Real.exp_log hm_pos]
            calc (m : ℝ)⁻¹ = (m : ℝ)⁻¹ * 1 := (mul_one _).symm
              _ ≤ (m : ℝ)⁻¹ * Real.exp (1 - Real.log (m : ℝ) * (Real.log (Y : ℝ))⁻¹) :=
                mul_le_mul_of_nonneg_left
                  (Real.one_le_exp (by linarith)) (by positivity)
          calc w m / (m : ℝ) = w m * (m : ℝ)⁻¹ := div_eq_mul_inv _ _
            _ ≤ w m * (Real.exp 1 * (m : ℝ) ^ (-x)) :=
              mul_le_mul_of_nonneg_left hm_rpow (hw0 m)
            _ = Real.exp 1 * (w m * (m : ℝ) ^ (-x)) := by ring
      _ = Real.exp 1 * ∑ m ∈ allSampleFinset Y, ∏ p ∈ m.primeFactors, (f p * (p : ℝ) ^ (-x)) := by
          rw [← Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          obtain ⟨_, hmAdm⟩ := Finset.mem_filter.mp hm
          rw [Finset.prod_mul_distrib]
          congr 1
          have hprod : ((∏ p ∈ m.primeFactors, p : ℕ) : ℝ) = (m : ℝ) := by
            exact_mod_cast Nat.prod_primeFactors_of_squarefree hmAdm.1
          rw [← hprod, Nat.cast_prod]
          induction m.primeFactors using Finset.induction_on with
          | empty => simp
          | @insert p s hp ih =>
            rw [Finset.prod_insert hp, Finset.prod_insert hp,
              Real.mul_rpow (by positivity) (Finset.prod_nonneg fun _ _ ↦ by positivity), ih]
      _ ≤ Real.exp 1 * ∏ p ∈ P_Y, (1 + f p * (p : ℝ) ^ (-x)) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos 1).le
          refine sum_squarefree_prod_le_euler P_Y
            (fun p hp ↦ (Finset.mem_filter.mp hp).2.1)
            (fun p ↦ f p * (p : ℝ) ^ (-x))
            (fun p _ ↦ mul_nonneg (hf0 p) (by positivity))
            (allSampleFinset Y) fun m hm ↦ ?_
          obtain ⟨hmIcc, hmAdm⟩ := Finset.mem_filter.mp hm
          obtain ⟨hm1, hmY⟩ := Finset.mem_Icc.mp hmIcc
          refine ⟨hmAdm.1, by omega, fun p hp ↦ ?_⟩
          have hpP := Nat.prime_of_mem_primeFactors hp
          have hpm := Nat.dvd_of_mem_primeFactors hp
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨hpP.pos, le_trans (Nat.le_of_dvd (by omega) hpm) hmY⟩,
             hpP, hmAdm.2 p hpP hpm⟩
  have hlarge :
      (∑ n ∈ (allSampleFinset Y).filter (fun n : ℕ ↦ ¬(n : ℝ) ≤ Real.sqrt (Y : ℝ)), w n) ≤
        (2 * (Real.log 4 + 4) * Real.exp 1 * (Y : ℝ) / Real.log (Y : ℝ)) *
          ∏ p ∈ P_Y, (1 + f p * (p : ℝ) ^ (-x)) := by
    have hpos1 : 0 ≤ 2 / Real.log (Y : ℝ) := by positivity
    have hpos2 : 0 ≤ (Real.log 4 + 4) * (Y : ℝ) := by positivity
    calc (∑ n ∈ (allSampleFinset Y).filter (fun n : ℕ ↦ ¬(n : ℝ) ≤ Real.sqrt (Y : ℝ)), w n)
        ≤ (2 / Real.log (Y : ℝ)) *
            ((Real.log 4 + 4) * (Y : ℝ) *
              (Real.exp 1 * ∏ p ∈ P_Y, (1 + f p * (p : ℝ) ^ (-x)))) :=
          hlarge_log.trans (mul_le_mul_of_nonneg_left
            (hcheb.trans (mul_le_mul_of_nonneg_left hrankin hpos2)) hpos1)
      _ = (2 * (Real.log 4 + 4) * Real.exp 1 * (Y : ℝ) / Real.log (Y : ℝ)) *
            ∏ p ∈ P_Y, (1 + f p * (p : ℝ) ^ (-x)) := by ring
  exact add_le_add hsmall hlarge

private theorem sqrt_le_mul_log_rpow_neg_five_eighths {Y : ℕ} (hY : 3 ≤ Y) :
    Real.sqrt (Y : ℝ) ≤ 4 * (Y : ℝ) * (Real.log (Y : ℝ)) ^ (-(5 : ℝ) / 8) := by
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (Y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Y))
  -- log Y ≤ (8 / 5) * Y ^ (2 / 5) (since log u / (2/5) for u = Y^(2/5) via Real.log_le_rpow_div)
  have hlog_le := Real.log_le_rpow_div hY_pos.le (by norm_num : (0 : ℝ) < 2 / 5)
  have hpow : (Real.log (Y : ℝ)) ^ ((5 : ℝ) / 8) ≤
      ((Y : ℝ) ^ ((2 : ℝ) / 5) / (2 / 5)) ^ ((5 : ℝ) / 8) :=
    Real.rpow_le_rpow hlog_pos.le hlog_le (by norm_num)
  have h52 : ((5 : ℝ) / 2) ^ ((5 : ℝ) / 8) ≤ 4 := by
    calc ((5 : ℝ) / 2) ^ ((5 : ℝ) / 8)
        ≤ ((5 : ℝ) / 2) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ ≤ 4 := by norm_num
  have hrhs_simp : ((Y : ℝ) ^ ((2 : ℝ) / 5) / (2 / 5)) ^ ((5 : ℝ) / 8) ≤
      4 * (Y : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [show (Y : ℝ) ^ ((2 : ℝ) / 5) / (2 / 5) = (5 / 2 : ℝ) * (Y : ℝ) ^ ((2 : ℝ) / 5) by ring,
      Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hY_pos.le,
      show ((2 : ℝ) / 5) * ((5 : ℝ) / 8) = (1 : ℝ) / 4 by norm_num]
    exact mul_le_mul_of_nonneg_right h52 (by positivity)
  have hpow_le : (Real.log (Y : ℝ)) ^ ((5 : ℝ) / 8) ≤ 4 * (Y : ℝ) ^ ((1 : ℝ) / 2) := by
    calc (Real.log (Y : ℝ)) ^ ((5 : ℝ) / 8)
        ≤ 4 * (Y : ℝ) ^ ((1 : ℝ) / 4) := hpow.trans hrhs_simp
      _ ≤ 4 * (Y : ℝ) ^ ((1 : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ Y)) (by norm_num))
          (by norm_num)
  rw [Real.sqrt_eq_rpow, show -(5 : ℝ) / 8 = -((5 : ℝ) / 8) by ring,
    Real.rpow_neg hlog_pos.le, ← div_eq_mul_inv,
    le_div_iff₀ (Real.rpow_pos_of_pos hlog_pos _)]
  calc (Y : ℝ) ^ (1 / 2 : ℝ) * (Real.log (Y : ℝ)) ^ ((5 : ℝ) / 8)
      ≤ (Y : ℝ) ^ (1 / 2 : ℝ) * (4 * (Y : ℝ) ^ ((1 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left hpow_le (by positivity)
    _ = 4 * ((Y : ℝ) ^ (1 / 2 : ℝ) * (Y : ℝ) ^ (1 / 2 : ℝ)) := by ring
    _ = 4 * (Y : ℝ) := by
        rw [← Real.rpow_add hY_pos]; norm_num

private theorem prod_one_add_le_exp_sum {ι : Type*} (s : Finset ι) (u : ι → ℝ)
    (hu : ∀ i ∈ s, 0 ≤ u i) :
    (∏ i ∈ s, (1 + u i)) ≤ Real.exp (∑ i ∈ s, u i) := by
  rw [Real.exp_sum]
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact mul_le_mul (by linarith [Real.add_one_le_exp (u i)])
      (ih fun j hj ↦ hu j (Finset.mem_insert_of_mem hj))
      (Finset.prod_nonneg fun j hj ↦ by linarith [hu j (Finset.mem_insert_of_mem hj)])
      (Real.exp_pos _).le

/-- **Uniform `(3/4)^{ω(n)}` Sieve Upper Bound on `allSampleFinset Y`**:
`∑_{n ∈ allSampleFinset Y} (3/4)^{ω(n)} ≤ C · Y · (1 + log Y)^{-5/8}` for **every** `Y ≥ 1`. -/
theorem sum_three_quarters_pow_omega_allSample_le :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℕ, 1 ≤ Y →
      (∑ n ∈ allSampleFinset Y, ((3 : ℝ) / 4) ^ n.primeFactors.card) ≤
        C * (Y : ℝ) * (1 + Real.log (Y : ℝ)) ^ (-(5 : ℝ) / 8) := by
  have hu4 : IsUnit (1 : ZMod 4) := isUnit_one
  obtain ⟨C₄, hC₄_pos, hC₄⟩ := exists_prime_ap_rpow_bounds (1 : ZMod 4) hu4
  have htot4 : Nat.totient 4 = 2 := by decide
  let K : ℝ := 4 + 2 * (Real.log 4 + 4) * Real.exp (1 + (3 / 4) * C₄)
  let C : ℝ := 8 * K
  refine ⟨C, by positivity, fun Y hY1 ↦ ?_⟩
  by_cases hY3 : 3 ≤ Y
  · have hY_pos : (0 : ℝ) < (Y : ℝ) := by positivity
    have hlog_ge1 : (1 : ℝ) ≤ Real.log (Y : ℝ) := by
      have h3_gt : Real.exp 1 ≤ (3 : ℝ) := by
        have := Real.exp_one_lt_d9; linarith
      have : Real.exp 1 ≤ (Y : ℝ) := h3_gt.trans (by exact_mod_cast hY3)
      exact (Real.le_log_iff_exp_le hY_pos).mpr this
    have hlog_pos : 0 < Real.log (Y : ℝ) := by linarith
    have hwir := sum_admissibleAll_mulWeight_le (f := fun _ ↦ (3 : ℝ) / 4)
      (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) hY3
    have hrew_w :
        (∑ n ∈ allSampleFinset Y, ∏ _p ∈ n.primeFactors, ((3 : ℝ) / 4)) =
          ∑ n ∈ allSampleFinset Y, ((3 : ℝ) / 4) ^ n.primeFactors.card :=
      Finset.sum_congr rfl fun n _ ↦ Finset.prod_const _
    rw [hrew_w] at hwir
    let x : ℝ := 1 + (Real.log (Y : ℝ))⁻¹
    have hx_mem : x ∈ Set.Ioc (1 : ℝ) 2 := by
      refine ⟨by dsimp [x]; linarith [inv_pos.mpr hlog_pos], ?_⟩
      dsimp [x]
      have : (Real.log (Y : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hlog_ge1
      linarith
    have hprime_set :
        (Finset.Icc 1 Y).filter (fun p ↦ p.Prime ∧ p % 4 = 1) =
          (Finset.Icc 1 Y).filter (fun p : ℕ ↦ p.Prime ∧ (p : ZMod 4) = 1) := by
      ext p; simp only [Finset.mem_filter]
      have hiff : p % 4 = 1 ↔ (p : ZMod 4) = ((1 : ℕ) : ZMod 4) :=
        (ZMod.natCast_eq_natCast_iff' p 1 4).symm
      rw [Nat.cast_one] at hiff
      tauto
    have hprod_bound :
        (∏ p ∈ (Finset.Icc 1 Y).filter (fun p ↦ p.Prime ∧ p % 4 = 1),
          (1 + ((3 : ℝ) / 4) * (p : ℝ) ^ (-x))) ≤
          Real.exp ((3 / 4) * C₄) * (Real.log (Y : ℝ)) ^ ((3 : ℝ) / 8) := by
      calc (∏ p ∈ (Finset.Icc 1 Y).filter (fun p ↦ p.Prime ∧ p % 4 = 1),
              (1 + ((3 : ℝ) / 4) * (p : ℝ) ^ (-x)))
          ≤ Real.exp (∑ p ∈ (Finset.Icc 1 Y).filter (fun p ↦ p.Prime ∧ p % 4 = 1),
              ((3 : ℝ) / 4) * (p : ℝ) ^ (-x)) :=
            prod_one_add_le_exp_sum _ _ fun _ _ ↦ by positivity
        _ = Real.exp (((3 : ℝ) / 4) *
              ∑ p ∈ (Finset.Icc 1 Y).filter (fun p : ℕ ↦ p.Prime ∧ (p : ZMod 4) = 1),
                (p : ℝ) ^ (-x)) := by
            rw [hprime_set, ← Finset.mul_sum]
        _ ≤ Real.exp (((3 : ℝ) / 4) *
              ((2 : ℝ)⁻¹ * Real.log ((x - 1)⁻¹) + C₄)) := by
            have hup := (hC₄ x hx_mem).1 Y
            rw [htot4, Nat.cast_ofNat] at hup
            exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hup (by norm_num))
        _ = Real.exp ((3 / 4) * C₄) * (Real.log (Y : ℝ)) ^ ((3 : ℝ) / 8) := by
            have hx1 : (x - 1)⁻¹ = Real.log (Y : ℝ) := by
              dsimp [x]; simp
            rw [hx1, show ((3 : ℝ) / 4) * ((2 : ℝ)⁻¹ * Real.log (Real.log (Y : ℝ)) + C₄) =
              (3 / 4) * C₄ + Real.log (Real.log (Y : ℝ)) * ((3 : ℝ) / 8) by ring,
              Real.exp_add, ← Real.rpow_def_of_pos hlog_pos]
    have hstep1 :
        (∑ n ∈ allSampleFinset Y, ((3 : ℝ) / 4) ^ n.primeFactors.card) ≤
          K * (Y : ℝ) * (Real.log (Y : ℝ)) ^ (-(5 : ℝ) / 8) := by
      have hsqrt := sqrt_le_mul_log_rpow_neg_five_eighths hY3
      have hlog_combine :
          (Real.log (Y : ℝ)) ^ ((3 : ℝ) / 8) / Real.log (Y : ℝ) =
            (Real.log (Y : ℝ)) ^ (-(5 : ℝ) / 8) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one (Real.log (Y : ℝ)),
          ← Real.rpow_add hlog_pos]
        norm_num
      have h2 :
          (2 * (Real.log 4 + 4) * Real.exp 1 * (Y : ℝ) / Real.log (Y : ℝ)) *
            (∏ p ∈ (Finset.Icc 1 Y).filter (fun p ↦ p.Prime ∧ p % 4 = 1),
              (1 + ((3 : ℝ) / 4) * (p : ℝ) ^ (-x))) ≤
          (2 * (Real.log 4 + 4) * Real.exp (1 + (3 / 4) * C₄)) *
            (Y : ℝ) * (Real.log (Y : ℝ)) ^ (-(5 : ℝ) / 8) := by
        calc _ ≤ (2 * (Real.log 4 + 4) * Real.exp 1 * (Y : ℝ) / Real.log (Y : ℝ)) *
                  (Real.exp ((3 / 4) * C₄) * (Real.log (Y : ℝ)) ^ ((3 : ℝ) / 8)) :=
                mul_le_mul_of_nonneg_left hprod_bound (by positivity)
          _ = (2 * (Real.log 4 + 4) * (Real.exp 1 * Real.exp ((3 / 4) * C₄))) *
                (Y : ℝ) * ((Real.log (Y : ℝ)) ^ ((3 : ℝ) / 8) / Real.log (Y : ℝ)) := by ring
          _ = (2 * (Real.log 4 + 4) * Real.exp (1 + (3 / 4) * C₄)) *
                (Y : ℝ) * (Real.log (Y : ℝ)) ^ (-(5 : ℝ) / 8) := by
                rw [← Real.exp_add, hlog_combine]
      dsimp [K]
      linarith
    -- Convert (log Y)^{-5/8} to (1 + log Y)^{-5/8} using 1 + log Y ≤ 2 log Y (so (log Y)^{-5/8} ≤ 2 (1 + log Y)^{-5/8})
    have h1log : (Real.log (Y : ℝ)) ^ (-(5 : ℝ) / 8) ≤
        8 * (1 + Real.log (Y : ℝ)) ^ (-(5 : ℝ) / 8) := by
      have hle2 : 1 + Real.log (Y : ℝ) ≤ 2 * Real.log (Y : ℝ) := by linarith
      have hrp : (1 + Real.log (Y : ℝ)) ^ ((5 : ℝ) / 8) ≤
          (2 * Real.log (Y : ℝ)) ^ ((5 : ℝ) / 8) :=
        Real.rpow_le_rpow (by positivity) hle2 (by norm_num)
      rw [Real.mul_rpow (by norm_num) hlog_pos.le] at hrp
      have h2pow : (2 : ℝ) ^ ((5 : ℝ) / 8) ≤ 8 := by
        calc (2 : ℝ) ^ ((5 : ℝ) / 8) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ ≤ 8 := by norm_num
      have hrp2 : (1 + Real.log (Y : ℝ)) ^ ((5 : ℝ) / 8) ≤
          8 * (Real.log (Y : ℝ)) ^ ((5 : ℝ) / 8) :=
        hrp.trans (mul_le_mul_of_nonneg_right h2pow (by positivity))
      have hpos1 : 0 < (1 + Real.log (Y : ℝ)) ^ ((5 : ℝ) / 8) :=
        Real.rpow_pos_of_pos (by positivity) _
      rw [show -(5 : ℝ) / 8 = -((5 : ℝ) / 8) by ring,
        Real.rpow_neg hlog_pos.le, Real.rpow_neg (by positivity),
        inv_le_iff_one_le_mul₀ (Real.rpow_pos_of_pos hlog_pos _),
        show 8 * ((1 + Real.log (Y : ℝ)) ^ ((5 : ℝ) / 8))⁻¹ * (Real.log (Y : ℝ)) ^ ((5 : ℝ) / 8) =
          (8 * (Real.log (Y : ℝ)) ^ ((5 : ℝ) / 8)) / (1 + Real.log (Y : ℝ)) ^ ((5 : ℝ) / 8) by ring,
        one_le_div hpos1]
      exact hrp2
    calc (∑ n ∈ allSampleFinset Y, ((3 : ℝ) / 4) ^ n.primeFactors.card)
        ≤ K * (Y : ℝ) * (8 * (1 + Real.log (Y : ℝ)) ^ (-(5 : ℝ) / 8)) :=
          hstep1.trans (mul_le_mul_of_nonneg_left h1log (by positivity))
      _ = C * (Y : ℝ) * (1 + Real.log (Y : ℝ)) ^ (-(5 : ℝ) / 8) := by dsimp [C]; ring
  · -- Small Y ∈ {1, 2}
    have hY_le2 : Y ≤ 2 := by omega
    have hsum_le : (∑ n ∈ allSampleFinset Y, ((3 : ℝ) / 4) ^ n.primeFactors.card) ≤ (Y : ℝ) := by
      calc (∑ n ∈ allSampleFinset Y, ((3 : ℝ) / 4) ^ n.primeFactors.card)
          ≤ ∑ _n ∈ Finset.Icc 1 Y, (1 : ℝ) := by
            calc _ ≤ ∑ _n ∈ allSampleFinset Y, (1 : ℝ) :=
                  Finset.sum_le_sum fun n _ ↦ pow_le_one₀ (by norm_num) (by norm_num)
              _ ≤ ∑ _n ∈ Finset.Icc 1 Y, (1 : ℝ) :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                    fun _ _ _ ↦ zero_le_one
        _ = (Y : ℝ) := by simp
    have h1log_le2 : 1 + Real.log (Y : ℝ) ≤ 4 := by
      have : Real.log (Y : ℝ) ≤ (Y : ℝ) :=
        (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
      have : (Y : ℝ) ≤ 2 := by exact_mod_cast hY_le2
      linarith
    have hrpow_ge : (4 : ℝ)⁻¹ ≤ (1 + Real.log (Y : ℝ)) ^ (-(5 : ℝ) / 8) := by
      have hpos : 0 < 1 + Real.log (Y : ℝ) := by
        have : 0 ≤ Real.log (Y : ℝ) := Real.log_nonneg (by exact_mod_cast hY1)
        linarith
      rw [show -(5 : ℝ) / 8 = -((5 : ℝ) / 8) by ring, Real.rpow_neg hpos.le]
      refine inv_anti₀ (Real.rpow_pos_of_pos hpos _) ?_
      calc (1 + Real.log (Y : ℝ)) ^ ((5 : ℝ) / 8)
          ≤ (4 : ℝ) ^ ((5 : ℝ) / 8) := Real.rpow_le_rpow hpos.le h1log_le2 (by norm_num)
        _ ≤ (4 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 4 := Real.rpow_one 4
    have hK_ge1 : 1 ≤ K := by
      dsimp [K]
      have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      have hexp : 0 < Real.exp (1 + (3 / 4) * C₄) := Real.exp_pos _
      nlinarith
    calc (∑ n ∈ allSampleFinset Y, ((3 : ℝ) / 4) ^ n.primeFactors.card)
        ≤ 1 * (Y : ℝ) := by linarith
      _ ≤ (8 * K * (4 : ℝ)⁻¹) * (Y : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ (8 * K) * (Y : ℝ) * (1 + Real.log (Y : ℝ)) ^ (-(5 : ℝ) / 8) := by
          have : (8 * K * (4 : ℝ)⁻¹) * (Y : ℝ) = (8 * K) * (Y : ℝ) * (4 : ℝ)⁻¹ := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_left hrpow_ge (by positivity)

/-- Corollary on `pi3SampleFinset h X`: `∑_{n ∈ S(X, h)} (3/4)^{ω(n)} ≤ C X (log X)^{-5/8}`. -/
theorem sum_three_quarters_pow_omega_le :
    ∃ C : ℝ, 0 < C ∧ ∀ h X : ℕ, 3 ≤ X →
      (∑ n ∈ pi3SampleFinset h X, ((3 : ℝ) / 4) ^ n.primeFactors.card) ≤
        C * (X : ℝ) * (Real.log (X : ℝ)) ^ (-(5 : ℝ) / 8) := by
  obtain ⟨C, hC_pos, hC⟩ := sum_three_quarters_pow_omega_allSample_le
  refine ⟨C, hC_pos, fun h X hX ↦ ?_⟩
  have hlog_pos : 0 < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hrp : (1 + Real.log (X : ℝ)) ^ (-(5 : ℝ) / 8) ≤
      (Real.log (X : ℝ)) ^ (-(5 : ℝ) / 8) := by
    rw [show -(5 : ℝ) / 8 = -((5 : ℝ) / 8) by ring,
      Real.rpow_neg (by positivity), Real.rpow_neg hlog_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hlog_pos _)
      (Real.rpow_le_rpow hlog_pos.le (by linarith) (by norm_num))
  calc (∑ n ∈ pi3SampleFinset h X, ((3 : ℝ) / 4) ^ n.primeFactors.card)
      ≤ ∑ n ∈ allSampleFinset X, ((3 : ℝ) / 4) ^ n.primeFactors.card :=
        Finset.sum_le_sum_of_subset_of_nonneg (pi3SampleFinset_subset_allSampleFinset h X)
          fun _ _ _ ↦ by positivity
    _ ≤ C * (X : ℝ) * (1 + Real.log (X : ℝ)) ^ (-(5 : ℝ) / 8) :=
        hC X (by omega)
    _ ≤ C * (X : ℝ) * (Real.log (X : ℝ)) ^ (-(5 : ℝ) / 8) :=
        mul_le_mul_of_nonneg_left hrp (by positivity)

/-- **Subleading Unlinked Plane Bound (`(1/2)^{ω_{5 mod 12}(n)}`)**:
`∑_{n ∈ S(X, h)} (1/2)^{ω_{5 mod 12}(n)} ≤ C · X · (log X)^{-5/8}` for `X ≥ 3`. -/
theorem sum_half_pow_omegaFiveMod12_le :
    ∃ C : ℝ, 0 < C ∧ ∀ h X : ℕ, 3 ≤ X →
      (∑ n ∈ pi3SampleFinset h X, ((2 : ℝ)⁻¹) ^ omegaFiveMod12 n) ≤
        C * (X : ℝ) * (Real.log (X : ℝ)) ^ (-(5 : ℝ) / 8) := by
  have hu1 : IsUnit (1 : ZMod 12) := isUnit_one
  have hu5 : IsUnit (5 : ZMod 12) :=
    isUnit_iff_exists_inv.mpr ⟨5, by decide⟩
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_prime_ap_rpow_bounds (1 : ZMod 12) hu1
  obtain ⟨C₅, hC₅_pos, hC₅⟩ := exists_prime_ap_rpow_bounds (5 : ZMod 12) hu5
  have htot12 : Nat.totient 12 = 4 := by decide
  let f : ℕ → ℝ := fun p ↦ if p % 12 = 5 then (2 : ℝ)⁻¹ else 1
  let K : ℝ := 4 + 2 * (Real.log 4 + 4) * Real.exp (1 + C₁ + C₅)
  refine ⟨K, by positivity, fun h X hX ↦ ?_⟩
  have hX_pos : (0 : ℝ) < (X : ℝ) := by positivity
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (X : ℝ) := by
    have h3_gt : Real.exp 1 ≤ (3 : ℝ) := by
      have := Real.exp_one_lt_d9; linarith
    exact (Real.le_log_iff_exp_le hX_pos).mpr (h3_gt.trans (by exact_mod_cast hX))
  have hlog_pos : 0 < Real.log (X : ℝ) := by linarith
  have hwir := sum_admissibleAll_mulWeight_le (f := f)
    (fun p ↦ by dsimp [f]; split_ifs <;> norm_num)
    (fun p ↦ by dsimp [f]; split_ifs <;> norm_num) hX
  have hrew_w : ∀ n : ℕ, (∏ p ∈ n.primeFactors, f p) = ((2 : ℝ)⁻¹) ^ omegaFiveMod12 n := by
    intro n
    dsimp [f, omegaFiveMod12]
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  simp_rw [hrew_w] at hwir
  let x : ℝ := 1 + (Real.log (X : ℝ))⁻¹
  have hx_mem : x ∈ Set.Ioc (1 : ℝ) 2 := by
    refine ⟨by dsimp [x]; linarith [inv_pos.mpr hlog_pos], ?_⟩
    dsimp [x]
    linarith [inv_le_one_of_one_le₀ hlog_ge1]
  -- Split primes p ≡ 1 (mod 4), p ≤ X into p ≡ 1 (mod 12) (weight 1) and p ≡ 5 (mod 12) (weight 1/2)
  let P4 := (Finset.Icc 1 X).filter (fun p : ℕ ↦ p.Prime ∧ p % 4 = 1)
  let P12_1 := (Finset.Icc 1 X).filter (fun p : ℕ ↦ p.Prime ∧ (p : ZMod 12) = 1)
  let P12_5 := (Finset.Icc 1 X).filter (fun p : ℕ ↦ p.Prime ∧ (p : ZMod 12) = 5)
  have hsum_split :
      (∑ p ∈ P4, f p * (p : ℝ) ^ (-x)) =
        (∑ p ∈ P12_1, (p : ℝ) ^ (-x)) + (2 : ℝ)⁻¹ * (∑ p ∈ P12_5, (p : ℝ) ^ (-x)) := by
    have hdisj : Disjoint P12_1 P12_5 := by
      rw [Finset.disjoint_left]
      intro p h1 h5
      have ha := (Finset.mem_filter.mp h1).2.2
      have hb := (Finset.mem_filter.mp h5).2.2
      rw [ha] at hb
      exact absurd hb (by decide)
    have hunion : P4 = P12_1 ∪ P12_5 := by
      ext p
      simp only [P4, P12_1, P12_5, Finset.mem_union, Finset.mem_filter]
      have hiff1 : p % 12 = 1 ↔ (p : ZMod 12) = ((1 : ℕ) : ZMod 12) :=
        (ZMod.natCast_eq_natCast_iff' p 1 12).symm
      have hiff5 : p % 12 = 5 ↔ (p : ZMod 12) = ((5 : ℕ) : ZMod 12) :=
        (ZMod.natCast_eq_natCast_iff' p 5 12).symm
      rw [Nat.cast_one] at hiff1
      have h5cast : ((5 : ℕ) : ZMod 12) = (5 : ZMod 12) := rfl
      rw [h5cast] at hiff5
      rw [← hiff1, ← hiff5]
      constructor
      · rintro ⟨hI, hpP, hp4⟩
        have hp_ne3 : p ≠ 3 := by omega
        have hnot3 : ¬(3 ∣ p) := fun hd ↦
          hp_ne3 (((Nat.dvd_prime hpP).mp hd).resolve_left (by decide)).symm
        have : p % 3 ≠ 0 := fun h0 ↦ hnot3 (Nat.dvd_of_mod_eq_zero h0)
        rcases (by omega : p % 12 = 1 ∨ p % 12 = 5) with h1 | h5
        · exact Or.inl ⟨hI, hpP, h1⟩
        · exact Or.inr ⟨hI, hpP, h5⟩
      · rintro (⟨hI, hpP, h1⟩ | ⟨hI, hpP, h5⟩) <;> exact ⟨hI, hpP, by omega⟩
    rw [hunion, Finset.sum_union hdisj, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hiff1 : p % 12 = 1 ↔ (p : ZMod 12) = ((1 : ℕ) : ZMod 12) :=
        (ZMod.natCast_eq_natCast_iff' p 1 12).symm
      have hm1 : p % 12 = 1 := hiff1.mpr (by simpa using (Finset.mem_filter.mp hp).2.2)
      dsimp [f]; rw [hm1]; simp
    · refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hiff5 : p % 12 = 5 ↔ (p : ZMod 12) = ((5 : ℕ) : ZMod 12) :=
        (ZMod.natCast_eq_natCast_iff' p 5 12).symm
      have hm5 : p % 12 = 5 := hiff5.mpr (by exact (Finset.mem_filter.mp hp).2.2)
      dsimp [f]; rw [hm5]; simp
  have hprod_bound :
      (∏ p ∈ P4, (1 + f p * (p : ℝ) ^ (-x))) ≤
        Real.exp (C₁ + C₅) * (Real.log (X : ℝ)) ^ ((3 : ℝ) / 8) := by
    have hup1 := (hC₁ x hx_mem).1 X
    have hup5 := (hC₅ x hx_mem).1 X
    rw [htot12, Nat.cast_ofNat] at hup1 hup5
    have hx1 : (x - 1)⁻¹ = Real.log (X : ℝ) := by dsimp [x]; simp
    calc (∏ p ∈ P4, (1 + f p * (p : ℝ) ^ (-x)))
        ≤ Real.exp (∑ p ∈ P4, f p * (p : ℝ) ^ (-x)) :=
          prod_one_add_le_exp_sum _ _ fun p _ ↦ by
            dsimp [f]; split_ifs <;> positivity
      _ ≤ Real.exp (((4 : ℝ)⁻¹ * Real.log ((x - 1)⁻¹) + C₁) +
            (2 : ℝ)⁻¹ * ((4 : ℝ)⁻¹ * Real.log ((x - 1)⁻¹) + C₅)) := by
          rw [hsum_split]
          exact Real.exp_le_exp.mpr (by linarith)
      _ ≤ Real.exp ((C₁ + C₅) + Real.log (Real.log (X : ℝ)) * ((3 : ℝ) / 8)) := by
          rw [hx1]
          exact Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (C₁ + C₅) * (Real.log (X : ℝ)) ^ ((3 : ℝ) / 8) := by
          rw [Real.exp_add, ← Real.rpow_def_of_pos hlog_pos]
  have hsqrt := sqrt_le_mul_log_rpow_neg_five_eighths hX
  have hlog_combine :
      (Real.log (X : ℝ)) ^ ((3 : ℝ) / 8) / Real.log (X : ℝ) =
        (Real.log (X : ℝ)) ^ (-(5 : ℝ) / 8) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one (Real.log (X : ℝ)),
      ← Real.rpow_add hlog_pos]
    norm_num
  have hsub_sum :
      (∑ n ∈ pi3SampleFinset h X, ((2 : ℝ)⁻¹) ^ omegaFiveMod12 n) ≤
        ∑ n ∈ allSampleFinset X, ((2 : ℝ)⁻¹) ^ omegaFiveMod12 n :=
    Finset.sum_le_sum_of_subset_of_nonneg (pi3SampleFinset_subset_allSampleFinset h X)
      fun _ _ _ ↦ by positivity
  have h2 :
      (2 * (Real.log 4 + 4) * Real.exp 1 * (X : ℝ) / Real.log (X : ℝ)) *
        (∏ p ∈ P4, (1 + f p * (p : ℝ) ^ (-x))) ≤
      (2 * (Real.log 4 + 4) * Real.exp (1 + C₁ + C₅)) *
        (X : ℝ) * (Real.log (X : ℝ)) ^ (-(5 : ℝ) / 8) := by
    calc _ ≤ (2 * (Real.log 4 + 4) * Real.exp 1 * (X : ℝ) / Real.log (X : ℝ)) *
              (Real.exp (C₁ + C₅) * (Real.log (X : ℝ)) ^ ((3 : ℝ) / 8)) :=
            mul_le_mul_of_nonneg_left hprod_bound (by positivity)
      _ = (2 * (Real.log 4 + 4) * (Real.exp 1 * Real.exp (C₁ + C₅))) *
            (X : ℝ) * ((Real.log (X : ℝ)) ^ ((3 : ℝ) / 8) / Real.log (X : ℝ)) := by ring
      _ = (2 * (Real.log 4 + 4) * Real.exp (1 + C₁ + C₅)) *
            (X : ℝ) * (Real.log (X : ℝ)) ^ (-(5 : ℝ) / 8) := by
            rw [← Real.exp_add, show 1 + (C₁ + C₅) = 1 + C₁ + C₅ by ring, hlog_combine]
  dsimp [K]
  linarith

/-- **Subleading Unlinked Plane Bound (`1_{ω_{5 mod 12}(n) = 0}`)**:
`∑_{n ∈ S(X, h)} 1_{ω_{5 mod 12}(n) = 0} ≤ C · X · (log X)^{-5/8}` for `X ≥ 3`. -/
theorem sum_omegaFiveMod12_eq_zero_le :
    ∃ C : ℝ, 0 < C ∧ ∀ h X : ℕ, 3 ≤ X →
      (∑ n ∈ pi3SampleFinset h X, if omegaFiveMod12 n = 0 then (1 : ℝ) else 0) ≤
        C * (X : ℝ) * (Real.log (X : ℝ)) ^ (-(5 : ℝ) / 8) := by
  obtain ⟨C, hC_pos, hC⟩ := sum_half_pow_omegaFiveMod12_le
  refine ⟨C, hC_pos, fun h X hX ↦ ?_⟩
  refine (Finset.sum_le_sum fun n _ ↦ ?_).trans (hC h X hX)
  by_cases hm : omegaFiveMod12 n = 0
  · simp [hm]
  · simp only [hm, ↓reduceIte]; positivity

/-- **Squarefree `4^{ω(m)} / m` Harmonic Cutoff Bound**:
`∑_{1 ≤ m ≤ M, Squarefree m} 4^{ω(m)} / m ≤ (1 + log M)^4` for all `M ≥ 1`. -/
theorem sum_four_pow_omega_div_self_le_log_pow_four {M : ℕ} (hM : 1 ≤ M) :
    (∑ m ∈ (Finset.Icc 1 M).filter Squarefree,
      ((4 : ℝ) ^ m.primeFactors.card) / (m : ℝ)) ≤
      (1 + Real.log (M : ℝ)) ^ 4 := by
  have hprim := TruthMines.Core.NumberTheory.Sieve.sum_pow_cardDistinctFactors_div_self_le_log_pow
    (P := primorial M) (k := 4) (M : ℝ) (by exact_mod_cast hM) (squarefree_primorial M)
  have hsub : (Finset.Icc 1 M).filter Squarefree ⊆ (primorial M).divisors := by
    intro m hm
    obtain ⟨hmIcc, hsq⟩ := Finset.mem_filter.mp hm
    obtain ⟨_, hmM⟩ := Finset.mem_Icc.mp hmIcc
    exact Nat.mem_divisors.mpr
      ⟨dvd_trans hsq.dvd_primorial (primorial_dvd_primorial hmM), primorial_ne_zero M⟩
  calc (∑ m ∈ (Finset.Icc 1 M).filter Squarefree, ((4 : ℝ) ^ m.primeFactors.card) / (m : ℝ))
      = ∑ m ∈ (Finset.Icc 1 M).filter Squarefree,
          if (m : ℝ) ≤ (M : ℝ) then
            (4 : ℝ) ^ (ArithmeticFunction.cardDistinctFactors m) / (m : ℝ)
          else 0 := by
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hmM : (m : ℝ) ≤ (M : ℝ) :=
          by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
        have hcard : m.primeFactors.card = ArithmeticFunction.cardDistinctFactors m := by
          rw [ArithmeticFunction.cardDistinctFactors_apply, ← List.card_toFinset]
          rfl
        simp [hmM, hcard]
    _ ≤ ∑ d ∈ (primorial M).divisors,
          if (d : ℝ) ≤ (M : ℝ) then
            (4 : ℝ) ^ (ArithmeticFunction.cardDistinctFactors d) / (d : ℝ)
          else 0 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun d _ _ ↦ by
          split_ifs <;> positivity
    _ ≤ (1 + Real.log (M : ℝ)) ^ 4 := by simpa using hprim

/-! ## Section 3: Two-Point Rankin Lower Bound on `∑_{m ∈ allSampleFinset Y} m⁻¹` -/

private theorem exp_sub_sq_le_one_add {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (t - t ^ 2) ≤ 1 + t := by
  have h1t_pos : 0 < 1 + t := by linarith
  have hinv_log := Real.log_le_sub_one_of_pos (inv_pos.mpr h1t_pos)
  rw [Real.log_inv] at hinv_log
  have hdiv : t / (1 + t) ≤ Real.log (1 + t) := by
    have : (1 + t)⁻¹ - 1 = -(t / (1 + t)) := by field_simp; ring
    linarith
  have hsub : t - t ^ 2 ≤ t / (1 + t) := by
    rw [le_div_iff₀ h1t_pos]
    have : 0 ≤ t ^ 3 := by positivity
    nlinarith
  calc Real.exp (t - t ^ 2)
      ≤ Real.exp (Real.log (1 + t)) := Real.exp_le_exp.mpr (hsub.trans hdiv)
    _ = 1 + t := Real.exp_log h1t_pos

/-- **Two-Point Rankin Harmonic Lower Bound**:
there exist `c₁ > 0` and `Y₀ : ℕ` such that for all `Y ≥ Y₀`,
`c₁ * √(log Y) ≤ ∑_{m ∈ allSampleFinset Y} m⁻¹`. -/
theorem sum_inv_allSampleFinset_lower_bound :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ Y₀ : ℕ, ∀ Y : ℕ, Y₀ ≤ Y →
      c₁ * Real.sqrt (Real.log (Y : ℝ)) ≤
        ∑ m ∈ allSampleFinset Y, (m : ℝ)⁻¹ := by
  have hu4 : IsUnit (1 : ZMod 4) := isUnit_one
  obtain ⟨C₄, hC₄_pos, hC₄⟩ := exists_prime_ap_rpow_bounds (1 : ZMod 4) hu4
  have htot4 : Nat.totient 4 = 2 := by decide
  let C_u : ℝ := Real.exp C₄
  let c_l : ℝ := Real.exp (-(C₄ + 2))
  have hCu_pos : 0 < C_u := Real.exp_pos _
  have hcl_pos : 0 < c_l := Real.exp_pos _
  -- Two-sided Dirichlet-series bounds on allSampleFinset for every x ∈ (1, 2]
  have hdir_upper : ∀ x ∈ Set.Ioc (1 : ℝ) 2, ∀ M : ℕ,
      (∑ m ∈ allSampleFinset M, (m : ℝ) ^ (-x)) ≤ C_u * ((x - 1)⁻¹) ^ ((1 : ℝ) / 2) := by
    intro x hx M
    let P_M := (Finset.Icc 1 M).filter (fun p ↦ p.Prime ∧ p % 4 = 1)
    have hrew : ∀ m ∈ allSampleFinset M,
        (m : ℝ) ^ (-x) = ∏ p ∈ m.primeFactors, (p : ℝ) ^ (-x) := by
      intro m hm
      obtain ⟨_, hmAdm⟩ := Finset.mem_filter.mp hm
      have hprod : ((∏ p ∈ m.primeFactors, p : ℕ) : ℝ) = (m : ℝ) := by
        exact_mod_cast Nat.prod_primeFactors_of_squarefree hmAdm.1
      rw [← hprod, Nat.cast_prod]
      induction m.primeFactors using Finset.induction_on with
      | empty => simp
      | @insert p s hp ih =>
        rw [Finset.prod_insert hp, Finset.prod_insert hp,
          Real.mul_rpow (by positivity) (Finset.prod_nonneg fun _ _ ↦ by positivity), ih]
    have hset_eq : P_M = (Finset.Icc 1 M).filter (fun p : ℕ ↦ p.Prime ∧ (p : ZMod 4) = 1) := by
      ext p; simp only [P_M, Finset.mem_filter]
      have hiff : p % 4 = 1 ↔ (p : ZMod 4) = ((1 : ℕ) : ZMod 4) :=
        (ZMod.natCast_eq_natCast_iff' p 1 4).symm
      rw [Nat.cast_one] at hiff
      tauto
    have hup := (hC₄ x hx).1 M
    rw [htot4, Nat.cast_ofNat] at hup
    have hx1_pos : 0 < (x - 1)⁻¹ := inv_pos.mpr (sub_pos.mpr hx.1)
    calc (∑ m ∈ allSampleFinset M, (m : ℝ) ^ (-x))
        = ∑ m ∈ allSampleFinset M, ∏ p ∈ m.primeFactors, (p : ℝ) ^ (-x) :=
          Finset.sum_congr rfl hrew
      _ ≤ ∏ p ∈ P_M, (1 + (p : ℝ) ^ (-x)) :=
          sum_squarefree_prod_le_euler P_M
            (fun p hp ↦ (Finset.mem_filter.mp hp).2.1)
            (fun p ↦ (p : ℝ) ^ (-x))
            (fun _ _ ↦ by positivity)
            (allSampleFinset M) fun m hm ↦ by
              obtain ⟨hmIcc, hmAdm⟩ := Finset.mem_filter.mp hm
              obtain ⟨hm1, hmM⟩ := Finset.mem_Icc.mp hmIcc
              refine ⟨hmAdm.1, by omega, fun p hp ↦ ?_⟩
              have hpP := Nat.prime_of_mem_primeFactors hp
              have hpm := Nat.dvd_of_mem_primeFactors hp
              exact Finset.mem_filter.mpr
                ⟨Finset.mem_Icc.mpr ⟨hpP.pos, le_trans (Nat.le_of_dvd (by omega) hpm) hmM⟩,
                 hpP, hmAdm.2 p hpP hpm⟩
      _ ≤ Real.exp (∑ p ∈ P_M, (p : ℝ) ^ (-x)) :=
          prod_one_add_le_exp_sum _ _ fun _ _ ↦ by positivity
      _ ≤ Real.exp ((2 : ℝ)⁻¹ * Real.log ((x - 1)⁻¹) + C₄) := by
          rw [hset_eq]; exact Real.exp_le_exp.mpr hup
      _ = C_u * ((x - 1)⁻¹) ^ ((1 : ℝ) / 2) := by
          dsimp [C_u]
          rw [add_comm, Real.exp_add,
            show (2 : ℝ)⁻¹ * Real.log ((x - 1)⁻¹) = Real.log ((x - 1)⁻¹) * ((1 : ℝ) / 2) by ring,
            ← Real.rpow_def_of_pos hx1_pos]
  have hdir_lower : ∀ x ∈ Set.Ioc (1 : ℝ) 2, ∃ M₀ : ℕ,
      c_l * ((x - 1)⁻¹) ^ ((1 : ℝ) / 2) ≤ ∑ m ∈ allSampleFinset M₀, (m : ℝ) ^ (-x) := by
    intro x hx
    obtain ⟨N, hN⟩ := (hC₄ x hx).2
    rw [htot4, Nat.cast_ofNat] at hN
    let P_N := (Finset.Icc 1 N).filter (fun p : ℕ ↦ p.Prime ∧ p % 4 = 1)
    have hset_eq : P_N = (Finset.Icc 1 N).filter (fun p : ℕ ↦ p.Prime ∧ (p : ZMod 4) = 1) := by
      ext p; simp only [P_N, Finset.mem_filter]
      have hiff : p % 4 = 1 ↔ (p : ZMod 4) = ((1 : ℕ) : ZMod 4) :=
        (ZMod.natCast_eq_natCast_iff' p 1 4).symm
      rw [Nat.cast_one] at hiff
      tauto
    have hx1_pos : 0 < (x - 1)⁻¹ := inv_pos.mpr (sub_pos.mpr hx.1)
    refine ⟨∏ p ∈ P_N, p, ?_⟩
    have hprod_ge :
        Real.exp ((∑ p ∈ P_N, (p : ℝ) ^ (-x)) - 2) ≤
          ∏ p ∈ P_N, (1 + (p : ℝ) ^ (-x)) := by
      have hsq_le : (∑ p ∈ P_N, ((p : ℝ) ^ (-x)) ^ 2) ≤ 2 := by
        calc (∑ p ∈ P_N, ((p : ℝ) ^ (-x)) ^ 2)
            ≤ ∑ p ∈ P_N, (p : ℝ) ^ (-(2 : ℝ)) := by
              refine Finset.sum_le_sum fun p hp ↦ ?_
              have hp1 : (1 : ℝ) ≤ (p : ℝ) :=
                by exact_mod_cast (Finset.mem_filter.mp hp).2.1.one_lt.le
              rw [sq, ← Real.rpow_add (by linarith [hp1])]
              exact Real.rpow_le_rpow_of_exponent_le hp1 (by linarith [hx.1])
          _ ≤ 2 := sum_inv_sq_primes_le_two P_N fun p hp ↦ (Finset.mem_filter.mp hp).2.1
      calc Real.exp ((∑ p ∈ P_N, (p : ℝ) ^ (-x)) - 2)
          ≤ Real.exp (∑ p ∈ P_N, ((p : ℝ) ^ (-x) - ((p : ℝ) ^ (-x)) ^ 2)) := by
            rw [Finset.sum_sub_distrib]
            exact Real.exp_le_exp.mpr (by linarith)
        _ = ∏ p ∈ P_N, Real.exp ((p : ℝ) ^ (-x) - ((p : ℝ) ^ (-x)) ^ 2) :=
            Real.exp_sum _ _
        _ ≤ ∏ p ∈ P_N, (1 + (p : ℝ) ^ (-x)) := by
            gcongr with p _
            exact exp_sub_sq_le_one_add (by positivity)
    calc c_l * ((x - 1)⁻¹) ^ ((1 : ℝ) / 2)
        = Real.exp (((2 : ℝ)⁻¹ * Real.log ((x - 1)⁻¹) - C₄) - 2) := by
          dsimp [c_l]
          rw [Real.rpow_def_of_pos hx1_pos, ← Real.exp_add]
          congr 1; ring
      _ ≤ Real.exp ((∑ p ∈ P_N, (p : ℝ) ^ (-x)) - 2) := by
          rw [hset_eq]; exact Real.exp_le_exp.mpr (by linarith)
      _ ≤ ∏ p ∈ P_N, (1 + (p : ℝ) ^ (-x)) := hprod_ge
      _ ≤ ∑ m ∈ allSampleFinset (∏ p ∈ P_N, p), (m : ℝ) ^ (-x) :=
          euler_prod_le_sum_allSample P_N (fun p hp ↦ (Finset.mem_filter.mp hp).2) x
  -- Choose A ≥ max(4, 8 * C_u / c_l + 1) so exp(-(A - 1)) * C_u ≤ c_l / (2 * √A)
  let A : ℝ := max 4 (8 * C_u / c_l + 1)
  have hA_ge4 : 4 ≤ A := le_max_left _ _
  have hA_pos : 0 < A := by linarith
  have hA_ratio : 8 * C_u / c_l ≤ A := by
    have : 8 * C_u / c_l + 1 ≤ A := le_max_right _ _
    linarith
  have hexp_tail : Real.exp (-(A - 1)) * C_u ≤ c_l / (2 * Real.sqrt A) := by
    have hexp_half : A / 2 ≤ Real.exp ((A - 1) / 2) := by
      have := Real.add_one_le_exp ((A - 1) / 2)
      linarith
    have hexp_sq : A ^ 2 / 4 ≤ Real.exp (A - 1) := by
      have h1 : (A / 2) ^ 2 ≤ (Real.exp ((A - 1) / 2)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hexp_half 2
      have h2 : (Real.exp ((A - 1) / 2)) ^ 2 = Real.exp (A - 1) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      linarith [show (A / 2) ^ 2 = A ^ 2 / 4 by ring]
    have hinv_exp : Real.exp (-(A - 1)) ≤ 4 / A ^ 2 := by
      rw [Real.exp_neg]
      have hpos : 0 < A ^ 2 / 4 := by positivity
      have := inv_anti₀ hpos hexp_sq
      simpa [inv_div] using this
    have hA_sqrt : A * Real.sqrt A ≤ A ^ 2 := by
      have hsq_le : Real.sqrt A ≤ A := by
        calc Real.sqrt A ≤ Real.sqrt (A ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
          _ = A := Real.sqrt_sq hA_pos.le
      nlinarith
    calc Real.exp (-(A - 1)) * C_u
        ≤ (4 / A ^ 2) * C_u := mul_le_mul_of_nonneg_right hinv_exp hCu_pos.le
      _ ≤ c_l / (2 * Real.sqrt A) := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
          have h1 : 8 * C_u ≤ c_l * A := by
            linarith [(div_le_iff₀ hcl_pos).mp hA_ratio]
          have h2 : 8 * C_u * Real.sqrt A ≤ c_l * A * Real.sqrt A :=
            mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg A)
          have h3 : c_l * (A * Real.sqrt A) ≤ c_l * A ^ 2 :=
            mul_le_mul_of_nonneg_left hA_sqrt hcl_pos.le
          linarith
  let c₁ : ℝ := c_l / (2 * Real.sqrt A)
  have hc₁_pos : 0 < c₁ := div_pos hcl_pos (mul_pos zero_lt_two (Real.sqrt_pos.mpr hA_pos))
  let Y₀ : ℕ := ⌈Real.exp A⌉₊ + 3
  refine ⟨c₁, hc₁_pos, Y₀, fun Y hY ↦ ?_⟩
  have hY_pos : (0 : ℝ) < (Y : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by dsimp [Y₀]; omega) hY)
  have hlogY_geA : A ≤ Real.log (Y : ℝ) := by
    have hexp_le : Real.exp A ≤ (Y : ℝ) := by
      calc Real.exp A ≤ (⌈Real.exp A⌉₊ : ℝ) := Nat.le_ceil _
        _ ≤ (Y₀ : ℝ) := by exact_mod_cast (Nat.le_add_right _ 3)
        _ ≤ (Y : ℝ) := by exact_mod_cast hY
    exact (Real.le_log_iff_exp_le hY_pos).mpr hexp_le
  have hlogY_pos : 0 < Real.log (Y : ℝ) := lt_of_lt_of_le hA_pos hlogY_geA
  let x : ℝ := 1 + A / Real.log (Y : ℝ)
  let x' : ℝ := 1 + 1 / Real.log (Y : ℝ)
  have hx_mem : x ∈ Set.Ioc (1 : ℝ) 2 := by
    refine ⟨lt_add_of_pos_right 1 (div_pos hA_pos hlogY_pos), ?_⟩
    dsimp [x]
    have : A / Real.log (Y : ℝ) ≤ 1 := (div_le_one hlogY_pos).mpr hlogY_geA
    linarith
  have hx'_mem : x' ∈ Set.Ioc (1 : ℝ) 2 := by
    refine ⟨lt_add_of_pos_right 1 (div_pos zero_lt_one hlogY_pos), ?_⟩
    dsimp [x']
    have : 1 / Real.log (Y : ℝ) ≤ 1 := (div_le_one hlogY_pos).mpr (by linarith)
    linarith
  obtain ⟨M₀, hM₀⟩ := hdir_lower x hx_mem
  let M : ℕ := max Y M₀
  have hYM : Y ≤ M := le_max_left Y M₀
  have hM₀M : M₀ ≤ M := le_max_right Y M₀
  have hsub_M₀ : allSampleFinset M₀ ⊆ allSampleFinset M := by
    intro m hm
    obtain ⟨hmI, hmA⟩ := Finset.mem_filter.mp hm
    obtain ⟨hm1, hmle⟩ := Finset.mem_Icc.mp hmI
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, le_trans hmle hM₀M⟩, hmA⟩
  have hlow_M :
      (c_l / Real.sqrt A) * Real.sqrt (Real.log (Y : ℝ)) ≤
        ∑ m ∈ allSampleFinset M, (m : ℝ) ^ (-x) := by
    have hx_inv : ((x - 1)⁻¹) ^ ((1 : ℝ) / 2) =
        Real.sqrt (Real.log (Y : ℝ)) / Real.sqrt A := by
      have hx1 : (x - 1)⁻¹ = Real.log (Y : ℝ) / A := by
        dsimp [x]; rw [add_sub_cancel_left, inv_div]
      rw [hx1, ← Real.sqrt_eq_rpow, Real.sqrt_div hlogY_pos.le]
    calc (c_l / Real.sqrt A) * Real.sqrt (Real.log (Y : ℝ))
        = c_l * (((x - 1)⁻¹) ^ ((1 : ℝ) / 2)) := by rw [hx_inv]; ring
      _ ≤ ∑ m ∈ allSampleFinset M₀, (m : ℝ) ^ (-x) := hM₀
      _ ≤ ∑ m ∈ allSampleFinset M, (m : ℝ) ^ (-x) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_M₀ fun _ _ _ ↦ by positivity
  -- Split allSampleFinset M into m ≤ Y and m > Y
  rw [← Finset.sum_filter_add_sum_filter_not (allSampleFinset M) (fun m ↦ m ≤ Y)] at hlow_M
  have hfilter_le : (allSampleFinset M).filter (fun m ↦ m ≤ Y) = allSampleFinset Y := by
    ext m
    simp only [allSampleFinset, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨hm1, _⟩, hmA⟩, hmY⟩; exact ⟨⟨hm1, hmY⟩, hmA⟩
    · rintro ⟨⟨hm1, hmY⟩, hmA⟩; exact ⟨⟨⟨hm1, le_trans hmY hYM⟩, hmA⟩, hmY⟩
  rw [hfilter_le] at hlow_M
  have hhead_le :
      (∑ m ∈ allSampleFinset Y, (m : ℝ) ^ (-x)) ≤
        ∑ m ∈ allSampleFinset Y, (m : ℝ)⁻¹ := by
    refine Finset.sum_le_sum fun m hm ↦ ?_
    have hm1 : (1 : ℝ) ≤ (m : ℝ) :=
      by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
    rw [← Real.rpow_neg_one (m : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hm1 (by linarith [hx_mem.1])
  have htail_le :
      (∑ m ∈ (allSampleFinset M).filter (fun m ↦ ¬m ≤ Y), (m : ℝ) ^ (-x)) ≤
        c₁ * Real.sqrt (Real.log (Y : ℝ)) := by
    have hpt_tail : ∀ m ∈ (allSampleFinset M).filter (fun m ↦ ¬m ≤ Y),
        (m : ℝ) ^ (-x) ≤ Real.exp (-(A - 1)) * (m : ℝ) ^ (-x') := by
      intro m hm
      have hm_gt : Y < m := not_le.mp (Finset.mem_filter.mp hm).2
      have hm_pos : (0 : ℝ) < (m : ℝ) :=
        Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le Y) hm_gt)
      have hlog_gt : Real.log (Y : ℝ) < Real.log (m : ℝ) :=
        Real.log_lt_log hY_pos (by exact_mod_cast hm_gt)
      rw [Real.rpow_def_of_pos hm_pos, Real.rpow_def_of_pos hm_pos, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hdiff : Real.log (m : ℝ) * (-x') - Real.log (m : ℝ) * (-x) =
          (A - 1) * (Real.log (m : ℝ) / Real.log (Y : ℝ)) := by
        dsimp [x, x']; ring
      have hrat_ge1 : 1 ≤ Real.log (m : ℝ) / Real.log (Y : ℝ) :=
        (one_le_div hlogY_pos).mpr hlog_gt.le
      have : A - 1 ≤ (A - 1) * (Real.log (m : ℝ) / Real.log (Y : ℝ)) := by
        nlinarith
      linarith
    have hx'_inv : ((x' - 1)⁻¹) ^ ((1 : ℝ) / 2) = Real.sqrt (Real.log (Y : ℝ)) := by
      have hx'1 : (x' - 1)⁻¹ = Real.log (Y : ℝ) := by dsimp [x']; simp
      rw [hx'1, ← Real.sqrt_eq_rpow]
    calc (∑ m ∈ (allSampleFinset M).filter (fun m ↦ ¬m ≤ Y), (m : ℝ) ^ (-x))
        ≤ ∑ m ∈ (allSampleFinset M).filter (fun m ↦ ¬m ≤ Y),
            Real.exp (-(A - 1)) * (m : ℝ) ^ (-x') :=
          Finset.sum_le_sum hpt_tail
      _ ≤ ∑ m ∈ allSampleFinset M, Real.exp (-(A - 1)) * (m : ℝ) ^ (-x') :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ ↦ mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ = Real.exp (-(A - 1)) * ∑ m ∈ allSampleFinset M, (m : ℝ) ^ (-x') :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ Real.exp (-(A - 1)) * (C_u * ((x' - 1)⁻¹) ^ ((1 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left (hdir_upper x' hx'_mem M) (Real.exp_pos _).le
      _ = (Real.exp (-(A - 1)) * C_u) * Real.sqrt (Real.log (Y : ℝ)) := by
          rw [hx'_inv]; ring
      _ ≤ c₁ * Real.sqrt (Real.log (Y : ℝ)) :=
          mul_le_mul_of_nonneg_right hexp_tail (Real.sqrt_nonneg _)
  have hdouble : (c_l / Real.sqrt A) * Real.sqrt (Real.log (Y : ℝ)) =
      2 * (c₁ * Real.sqrt (Real.log (Y : ℝ))) := by dsimp [c₁]; ring
  linarith

/-! ## Section 4: Wiener–Ikehara PNT Mod `24` and `# S(X, h) ≥ c₀ X / √(log X)` -/

private noncomputable def psiAP {q : ℕ} (a : ZMod q) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.Ioc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt.residueClass a k

private noncomputable def thetaAP {q : ℕ} (a : ZMod q) (x : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime,
    ArithmeticFunction.vonMangoldt.residueClass a p

private theorem psiAP_nonneg {q : ℕ} (a : ZMod q) (x : ℝ) : 0 ≤ psiAP a x :=
  Finset.sum_nonneg fun k _ ↦ ArithmeticFunction.vonMangoldt.residueClass_nonneg a k

private theorem psiAP_le_psi {q : ℕ} (a : ZMod q) (x : ℝ) :
    psiAP a x ≤ Chebyshev.psi x :=
  Finset.sum_le_sum fun k _ ↦ ArithmeticFunction.vonMangoldt.residueClass_le a k

private theorem psiAP_mono {q : ℕ} (a : ZMod q) : Monotone (psiAP a) := by
  intro x y hxy
  unfold psiAP
  by_cases hx0 : x < 0
  · rw [Nat.floor_of_nonpos hx0.le]; simp [Finset.sum_nonneg fun k _ ↦
      ArithmeticFunction.vonMangoldt.residueClass_nonneg a k]
  · refine Finset.sum_le_sum_of_subset_of_nonneg ?_
      (fun k _ _ ↦ ArithmeticFunction.vonMangoldt.residueClass_nonneg a k)
    exact Finset.Ioc_subset_Ioc_right (Nat.floor_mono hxy)

private theorem psiAP_ratio {q : ℕ} [NeZero q] (a : ZMod q) (ha : IsUnit a) :
    Tendsto (fun u : ℝ ↦ psiAP a u / u) atTop (𝓝 ((q.totient : ℝ)⁻¹)) := by
  open ArithmeticFunction.vonMangoldt in
  have hmang : ∀ {s : ℂ}, 1 < s.re →
      LFunctionResidueClassAux a s =
        s * (∫ t in Ioi (0 : ℝ), (psiAP a (Real.exp t) : ℂ) * Complex.exp (-s * t)) -
          (q.totient : ℂ)⁻¹ / (s - 1) := by
    intro s hs
    have eq_Icc (m : ℕ) : Finset.Icc 1 m = Finset.Ioc 0 m := Finset.Icc_succ_left_eq_Ioc _ _
    have hO : (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, residueClass a k) =O[atTop]
        fun n : ℕ ↦ (n : ℝ) ^ (1 : ℝ) := by
      refine Asymptotics.isBigO_of_le' (c := Real.log 4 + 4) _ fun n ↦ ?_
      have hψ := (psiAP_le_psi a (n : ℝ)).trans
        (Chebyshev.psi_le_const_mul_self (show (0 : ℝ) ≤ n by positivity))
      rw [eq_Icc, Real.rpow_one, Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ)),
        Real.norm_of_nonneg (Finset.sum_nonneg fun k _ ↦ residueClass_nonneg a k)]
      simpa only [psiAP, Nat.floor_natCast] using hψ
    rw [eqOn_LFunctionResidueClassAux ha hs]
    dsimp only
    rw [LSeries_eq_mul_integral_of_nonneg (residueClass a) zero_le_one hs hO
        (residueClass_nonneg a)]
    simp only [eq_Icc, ← Complex.ofReal_sum]
    congr 2
    have h := integral_comp_exp_Ioi
      (fun y : ℝ ↦ (psiAP a y : ℂ) * (y : ℂ) ^ (-(s + 1))) 0
    rw [Real.exp_zero] at h
    refine h.symm.trans ?_
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t _
    dsimp only
    rw [Complex.real_smul, Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos t).ne'),
      ← Complex.ofReal_log (Real.exp_pos t).le, Real.log_exp, Complex.ofReal_exp, mul_left_comm,
      ← Complex.exp_add]
    congr 2
    ring
  let pFn : ℝ → ℝ := fun t ↦ psiAP a (Real.exp t) * Real.exp (-t)
  have hp_nn : ∀ t, 0 ≤ pFn t := fun t ↦ mul_nonneg (psiAP_nonneg a _) (Real.exp_pos _).le
  have hp_le : ∀ t, pFn t ≤ Real.log 4 + 4 := fun t ↦ by
    dsimp [pFn]
    rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos t)]
    exact (psiAP_le_psi a _).trans (Chebyshev.psi_le_const_mul_self (Real.exp_pos t).le)
  have hp_meas : Measurable pFn :=
    ((psiAP_mono a).measurable.comp Real.measurable_exp).mul
      (Real.measurable_exp.comp measurable_id.neg)
  let c₀ : ℝ := (q.totient : ℝ)⁻¹
  let errFn : ℝ → ℝ := fun t ↦ pFn t - (Set.Ici (0 : ℝ)).indicator (fun _ ↦ c₀) t
  have herr_meas : Measurable errFn :=
    hp_meas.sub (measurable_const.indicator measurableSet_Ici)
  have herr_bnd : ∀ t, |errFn t| ≤ Real.log 4 + 4 + c₀ := fun t ↦ by
    have hc₀_nn : 0 ≤ c₀ := by dsimp [c₀]; positivity
    dsimp [errFn]
    rw [Set.indicator, abs_le]
    split_ifs <;> constructor <;> linarith [hp_nn t, hp_le t]
  have herr_neg : ∀ t : ℝ, t < 0 → errFn t = 0 := fun t ht ↦ by
    have hlt2 : Real.exp t < 2 := (Real.exp_lt_one_iff.mpr ht).trans one_lt_two
    have h0 : psiAP a (Real.exp t) = 0 :=
      le_antisymm ((psiAP_le_psi a _).trans (Chebyshev.psi_eq_zero_of_lt_two hlt2).le)
        (psiAP_nonneg a _)
    simp [errFn, pFn, h0, ht.not_ge]
  have herr_slow : ∀ ε : ℝ, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧ ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ x + δ → errFn x ≤ errFn y + ε := by
    intro ε hε
    have hc : ContinuousWithinAt (fun δ : ℝ ↦ (Real.log 4 + 4) * (Real.exp δ - 1)) (Ioi 0) 0 :=
      by fun_prop
    obtain ⟨δ, hδ, hh⟩ := (eventually_mem_nhdsWithin.and
      (hc.tendsto.eventually (gt_mem_nhds
        (show (Real.log 4 + 4) * (Real.exp 0 - 1) < ε by simpa)))).exists
    change (Real.log 4 + 4) * (Real.exp δ - 1) < ε at hh
    refine ⟨δ, hδ, fun x y hx hxy hyd ↦ ?_⟩
    have hb : pFn x ≤ pFn y * Real.exp δ := by
      dsimp [pFn]
      rw [mul_assoc, ← Real.exp_add]
      exact mul_le_mul (psiAP_mono a (Real.exp_le_exp.mpr hxy))
        (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (psiAP_nonneg a _)
    simp only [errFn, Set.indicator_of_mem (Set.mem_Ici.mpr hx),
      Set.indicator_of_mem (Set.mem_Ici.mpr (hx.trans hxy))]
    have hm := mul_le_mul_of_nonneg_right (hp_le y)
      (sub_nonneg.mpr (Real.one_le_exp (show 0 < δ from hδ).le))
    linarith
  let lapFn : ℂ → ℂ := fun s ↦ (LFunctionResidueClassAux a (s + 1) - (c₀ : ℂ)) / (s + 1)
  have hlap_cont : ContinuousOn lapFn {s : ℂ | 0 ≤ s.re} := by
    have hre : ∀ s ∈ {z : ℂ | 0 ≤ z.re}, 1 ≤ (s + 1).re := fun s hs ↦ by
      change 0 ≤ s.re at hs; simp; linarith
    refine ((ContinuousOn.comp (continuousOn_LFunctionResidueClassAux a)
      (continuousOn_id.add continuousOn_const) hre).sub continuousOn_const).div
      (continuousOn_id.add continuousOn_const) fun s hs h ↦ ?_
    have := hre s hs
    norm_num [h] at this
  have herr_lap : ∀ s : ℂ, 0 < s.re →
      lapFn s = ∫ t : ℝ, Complex.exp (-s * t) * (errFn t : ℂ) := by
    intro s hs
    have hs₁ : 1 < (s + 1).re := by simp; linarith
    have hs₀ : s ≠ 0 := by rintro rfl; simp at hs
    have hs1_ne : s + 1 ≠ 0 := by intro h; norm_num [h] at hs₁
    have hns : (-s).re < 0 := by simpa using hs
    let e : ℝ → ℂ := fun t ↦ Complex.exp (-s * t)
    have hi : IntegrableOn e (Ioi 0) := integrableOn_exp_mul_complex_Ioi hns 0
    have hp_int : IntegrableOn (fun t ↦ (pFn t : ℂ) * e t) (Ioi 0) :=
      Integrable.bdd_mul hi
        (Complex.continuous_ofReal.measurable.comp hp_meas).aestronglyMeasurable
        (ae_of_all _ fun t ↦ by
          rw [Complex.norm_real, Real.norm_of_nonneg (hp_nn t)]
          exact hp_le t)
    have hc_int : IntegrableOn (fun t ↦ (c₀ : ℂ) * e t) (Ioi 0) := hi.const_mul _
    have hind : (fun t : ℝ ↦ Complex.exp (-s * t) * (errFn t : ℂ)) =
        (Set.Ici (0 : ℝ)).indicator (fun t ↦ (pFn t : ℂ) * e t - (c₀ : ℂ) * e t) := by
      ext1 t
      by_cases ht : 0 ≤ t
      · simp only [errFn, Set.indicator_of_mem (Set.mem_Ici.mpr ht),
          Complex.ofReal_sub, e]
        ring
      · simp [herr_neg t (lt_of_not_ge ht), ht]
    have he (t : ℝ) : (pFn t : ℂ) * e t =
        (psiAP a (Real.exp t) : ℂ) * Complex.exp (-(s + 1) * t) := by
      dsimp only [pFn, e]
      rw [Complex.ofReal_mul, Real.exp_neg, Complex.ofReal_inv, Complex.ofReal_exp,
        show -(s + 1) * (t : ℂ) = -s * t - t by ring, Complex.exp_sub]
      field_simp [Complex.exp_ne_zero (t : ℂ)]
    rw [hind, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
      integral_sub hp_int hc_int]
    simp_rw [he]
    have hray : (∫ t in Ioi (0 : ℝ), (c₀ : ℂ) * e t) = (c₀ : ℂ) / s := by
      rw [integral_const_mul]
      dsimp only [e]
      rw [integral_exp_mul_complex_Ioi hns 0]
      simp [div_eq_mul_inv]
    have hm := hmang hs₁
    rw [add_sub_cancel_right] at hm
    have hc₀_cast : (c₀ : ℂ) = (q.totient : ℂ)⁻¹ := by
      dsimp [c₀]; push_cast; rfl
    rw [hray, hc₀_cast]
    dsimp [lapFn]
    rw [hc₀_cast, hm]
    field_simp
    ring
  have he : Tendsto errFn atTop (𝓝 0) :=
    TruthMines.Core.NumberTheory.Arith.Prime.PIT.Tauberian.tendsto_of_slowDecrease
      herr_meas herr_bnd herr_neg hlap_cont herr_lap herr_slow
  have hl := (he.comp Real.tendsto_log_atTop).add_const c₀
  rw [zero_add] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hx₀ : 0 < x := zero_lt_one.trans hx
  simp [errFn, Set.indicator, pFn, (Real.log_pos hx).le, Real.exp_neg, Real.exp_log hx₀,
    div_eq_mul_inv, c₀]

private theorem thetaAP_ratio {q : ℕ} [NeZero q] (a : ZMod q) (ha : IsUnit a) :
    Tendsto (fun u : ℝ ↦ thetaAP a u / u) atTop (𝓝 ((q.totient : ℝ)⁻¹)) := by
  have hdiff_le : ∀ u : ℝ,
      0 ≤ psiAP a u - thetaAP a u ∧ psiAP a u - thetaAP a u ≤ Chebyshev.psi u - Chebyshev.theta u := by
    intro u
    unfold psiAP thetaAP Chebyshev.psi Chebyshev.theta
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ioc 0 ⌊u⌋₊) Nat.Prime,
      add_sub_cancel_left]
    have hcheb_split :
        (∑ n ∈ Finset.Ioc 0 ⌊u⌋₊, ArithmeticFunction.vonMangoldt n) -
          (∑ p ∈ (Finset.Ioc 0 ⌊u⌋₊).filter Nat.Prime, Real.log (p : ℝ)) =
        ∑ n ∈ (Finset.Ioc 0 ⌊u⌋₊).filter (fun n ↦ ¬n.Prime),
          ArithmeticFunction.vonMangoldt n := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ioc 0 ⌊u⌋₊) Nat.Prime]
      have hp_eq :
          (∑ p ∈ (Finset.Ioc 0 ⌊u⌋₊).filter Nat.Prime, ArithmeticFunction.vonMangoldt p) =
            ∑ p ∈ (Finset.Ioc 0 ⌊u⌋₊).filter Nat.Prime, Real.log (p : ℝ) :=
        Finset.sum_congr rfl fun p hp ↦
          ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2
      rw [hp_eq, add_sub_cancel_left]
    rw [hcheb_split]
    exact ⟨Finset.sum_nonneg fun k _ ↦ ArithmeticFunction.vonMangoldt.residueClass_nonneg a k,
      Finset.sum_le_sum fun k _ ↦ ArithmeticFunction.vonMangoldt.residueClass_le a k⟩
  have hbigO : (fun u : ℝ ↦ psiAP a u - thetaAP a u) =O[atTop] Real.sqrt := by
    refine Asymptotics.IsBigO.trans ?_ Chebyshev.isBigO_psi_sub_theta_sqrt
    refine Asymptotics.isBigO_of_le atTop fun u ↦ ?_
    obtain ⟨h1, h2⟩ := hdiff_le u
    dsimp only [Pi.sub_apply]
    rw [Real.norm_of_nonneg h1, Real.norm_of_nonneg (h1.trans h2)]
    exact h2
  have hsqrt_o : Real.sqrt =o[atTop] (fun u : ℝ ↦ u) := by
    refine Asymptotics.isLittleO_iff_tendsto'
      (Eventually.of_forall fun x h ↦ by change x = 0 at h; simp [h]) |>.mpr ?_
    refine Real.tendsto_sqrt_atTop.inv_tendsto_atTop.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    dsimp; field_simp; exact (Real.sq_sqrt hx.le).symm
  have hp := (psiAP_ratio a ha).sub (hbigO.trans_isLittleO hsqrt_o).tendsto_div_nhds_zero
  rw [sub_zero] at hp
  exact hp.congr fun u ↦ by simp [sub_div]

private theorem prime_count_mod24_eventually :
    ∃ Y₁ : ℝ, 16 ≤ Y₁ ∧ ∀ r ∈ ({1, 5, 13, 17} : Finset ℕ), ∀ y : ℝ, Y₁ ≤ y →
      y / (16 * Real.log y) ≤
        (((Finset.Ioc 0 ⌊y⌋₊).filter (fun p ↦ p.Prime ∧ p % 24 = r)).card : ℝ) := by
  have hunit : ∀ r ∈ ({1, 5, 13, 17} : Finset ℕ), IsUnit ((r : ℕ) : ZMod 24) := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact isUnit_iff_exists_inv.mpr ⟨1, by decide⟩
    · exact isUnit_iff_exists_inv.mpr ⟨5, by decide⟩
    · exact isUnit_iff_exists_inv.mpr ⟨13, by decide⟩
    · exact isUnit_iff_exists_inv.mpr ⟨17, by decide⟩
  have htot24 : ((Nat.totient 24 : ℝ)⁻¹) = (1 : ℝ) / 8 := by
    have : Nat.totient 24 = 8 := by decide
    rw [this]; norm_num
  have hev_r : ∀ r ∈ ({1, 5, 13, 17} : Finset ℕ),
      ∀ᶠ y : ℝ in atTop, (1 : ℝ) / 16 ≤ thetaAP ((r : ℕ) : ZMod 24) y / y := by
    intro r hr
    have ht := thetaAP_ratio ((r : ℕ) : ZMod 24) (hunit r hr)
    rw [htot24] at ht
    exact ht.eventually (Ici_mem_nhds (by norm_num : (1 : ℝ) / 16 < 1 / 8))
  have hev_all : ∀ᶠ y : ℝ in atTop,
      16 ≤ y ∧ ∀ r ∈ ({1, 5, 13, 17} : Finset ℕ),
        (1 : ℝ) / 16 ≤ thetaAP ((r : ℕ) : ZMod 24) y / y := by
    refine (eventually_ge_atTop (16 : ℝ)).and ?_
    rw [Finset.eventually_all]
    exact hev_r
  obtain ⟨Y₁, hY₁⟩ := (eventually_atTop.mp hev_all)
  refine ⟨max 16 Y₁, le_max_left _ _, fun r hr y hy ↦ ?_⟩
  have hy_geY₁ : Y₁ ≤ y := (le_max_right 16 Y₁).trans hy
  have hy_ge16 : (16 : ℝ) ≤ y := (le_max_left 16 Y₁).trans hy
  have hy_pos : 0 < y := by linarith
  have hlog_pos : 0 < Real.log y := Real.log_pos (by linarith)
  have hth_ge : y / 16 ≤ thetaAP ((r : ℕ) : ZMod 24) y := by
    have := (hY₁ y hy_geY₁).2 r hr
    rwa [le_div_iff₀ hy_pos, show (1 : ℝ) / 16 * y = y / 16 by ring] at this
  have hr_lt : r < 24 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> omega
  have hth_le : thetaAP ((r : ℕ) : ZMod 24) y ≤
      Real.log y * (((Finset.Ioc 0 ⌊y⌋₊).filter (fun p ↦ p.Prime ∧ p % 24 = r)).card : ℝ) := by
    unfold thetaAP
    have hset :
        (Finset.Ioc 0 ⌊y⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ (p : ZMod 24) = ((r : ℕ) : ZMod 24)) =
          (Finset.Ioc 0 ⌊y⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ p % 24 = r) := by
      ext p; simp only [Finset.mem_filter]
      rw [ZMod.natCast_eq_natCast_iff' p r 24, Nat.mod_eq_of_lt hr_lt]
    calc (∑ p ∈ (Finset.Ioc 0 ⌊y⌋₊).filter Nat.Prime,
            ArithmeticFunction.vonMangoldt.residueClass ((r : ℕ) : ZMod 24) p)
        = ∑ p ∈ (Finset.Ioc 0 ⌊y⌋₊).filter
            (fun p : ℕ ↦ p.Prime ∧ (p : ZMod 24) = ((r : ℕ) : ZMod 24)),
            Real.log (p : ℝ) := by
          rw [← Finset.sum_filter_add_sum_filter_not ((Finset.Ioc 0 ⌊y⌋₊).filter Nat.Prime)
            (fun p : ℕ ↦ (p : ZMod 24) = ((r : ℕ) : ZMod 24))]
          have hz : (∑ p ∈ ((Finset.Ioc 0 ⌊y⌋₊).filter Nat.Prime).filter
              (fun p : ℕ ↦ ¬(p : ZMod 24) = ((r : ℕ) : ZMod 24)),
              ArithmeticFunction.vonMangoldt.residueClass ((r : ℕ) : ZMod 24) p) = 0 :=
            Finset.sum_eq_zero fun p hp ↦ by
              rw [ArithmeticFunction.vonMangoldt.residueClass,
                Set.indicator_of_notMem (by simpa using (Finset.mem_filter.mp hp).2)]
          rw [hz, add_zero, Finset.filter_filter]
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          obtain ⟨_, hpP, hpA⟩ := Finset.mem_filter.mp hp
          rw [ArithmeticFunction.vonMangoldt.residueClass,
            Set.indicator_of_mem (by simpa using hpA),
            ArithmeticFunction.vonMangoldt_apply_prime hpP]
      _ ≤ ∑ _p ∈ (Finset.Ioc 0 ⌊y⌋₊).filter (fun p ↦ p.Prime ∧ p % 24 = r), Real.log y := by
          rw [hset]
          refine Finset.sum_le_sum fun p hp ↦ ?_
          obtain ⟨hpI, hpP, _⟩ := Finset.mem_filter.mp hp
          have hp_le : (p : ℝ) ≤ y :=
            (by exact_mod_cast (Finset.mem_Ioc.mp hpI).2 : (p : ℝ) ≤ (⌊y⌋₊ : ℝ)).trans
              (Nat.floor_le hy_pos.le)
          exact Real.log_le_log (by exact_mod_cast hpP.pos) hp_le
      _ = Real.log y *
            (((Finset.Ioc 0 ⌊y⌋₊).filter (fun p ↦ p.Prime ∧ p % 24 = r)).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [div_le_iff₀ (by positivity)]
  have : y / 16 ≤
      Real.log y * (((Finset.Ioc 0 ⌊y⌋₊).filter (fun p ↦ p.Prime ∧ p % 24 = r)).card : ℝ) :=
    hth_ge.trans hth_le
  linarith

/-- **Unconditional Lower Bound on `# S(X, h)` (`# S(X, h) ≥ c₀ X / √(log X)`)**:
There exist an explicit positive constant `c₀ > 0` and threshold `X₀ : ℕ` such that for
`h ∈ {5, 13}` and every `X ≥ X₀`,
`c₀ * X / √(log X) ≤ # S(X, h)`. -/
theorem card_pi3SampleFinset_lower_bound :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ X₀ : ℕ, ∀ {h : ℕ}, (h = 5 ∨ h = 13) →
      ∀ X : ℕ, X₀ ≤ X →
        c₀ * (X : ℝ) / Real.sqrt (Real.log (X : ℝ)) ≤
          ((pi3SampleFinset h X).card : ℝ) := by
  obtain ⟨c₁, hc₁_pos, Y₀, hY₀⟩ := sum_inv_allSampleFinset_lower_bound
  obtain ⟨Y₁, hY₁_ge16, hY₁⟩ := prime_count_mod24_eventually
  -- Asymptotic threshold where X^{1/4} ≥ max(Y₀ + 2, 16), X^{3/4} / 2 ≥ Y₁, and 64 X^{3/4} log X ≤ X
  have hevX : ∀ᶠ X : ℕ in atTop,
      ((Y₀ + 2 : ℕ) : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) ∧
      (16 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 8) ∧
      2 * Y₁ ≤ (X : ℝ) ^ ((3 : ℝ) / 4) ∧
      64 * (X : ℝ) ^ ((3 : ℝ) / 4) * Real.log (X : ℝ) ≤ (X : ℝ) := by
    have ht1 : Tendsto (fun X : ℕ ↦ (X : ℝ) ^ ((1 : ℝ) / 4)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    have ht8 : Tendsto (fun X : ℕ ↦ (X : ℝ) ^ ((1 : ℝ) / 8)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    have ht3 : Tendsto (fun X : ℕ ↦ (X : ℝ) ^ ((3 : ℝ) / 4)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    have hlog_sub : ∀ᶠ X : ℕ in atTop,
        64 * (X : ℝ) ^ ((3 : ℝ) / 4) * Real.log (X : ℝ) ≤ (X : ℝ) := by
      filter_upwards [ht8.eventually_ge_atTop (512 : ℝ), eventually_ge_atTop 16] with X hX8 hX16
      have hX_pos : (0 : ℝ) < (X : ℝ) := by positivity
      have hlog_le := Real.log_le_rpow_div hX_pos.le (by norm_num : (0 : ℝ) < 1 / 8)
      have hlog_8 : 64 * Real.log (X : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := by
        calc 64 * Real.log (X : ℝ)
            ≤ 64 * (8 * (X : ℝ) ^ ((1 : ℝ) / 8)) := by linarith
          _ = 512 * (X : ℝ) ^ ((1 : ℝ) / 8) := by ring
          _ ≤ (X : ℝ) ^ ((1 : ℝ) / 8) * (X : ℝ) ^ ((1 : ℝ) / 8) :=
              mul_le_mul_of_nonneg_right hX8 (by positivity)
          _ = (X : ℝ) ^ ((1 : ℝ) / 4) := by
              rw [← Real.rpow_add hX_pos]; norm_num
      calc 64 * (X : ℝ) ^ ((3 : ℝ) / 4) * Real.log (X : ℝ)
          = (X : ℝ) ^ ((3 : ℝ) / 4) * (64 * Real.log (X : ℝ)) := by ring
        _ ≤ (X : ℝ) ^ ((3 : ℝ) / 4) * (X : ℝ) ^ ((1 : ℝ) / 4) :=
            mul_le_mul_of_nonneg_left hlog_8 (by positivity)
        _ = (X : ℝ) := by
            rw [← Real.rpow_add hX_pos]; norm_num
    exact (ht1.eventually_ge_atTop _).and
      ((ht8.eventually_ge_atTop 16).and ((ht3.eventually_ge_atTop _).and hlog_sub))
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hevX
  let c₀ : ℝ := c₁ / 256
  refine ⟨c₀, by positivity, max 16 X₀, fun {h} hh X hX ↦ ?_⟩
  obtain ⟨hZ_ge, hX8_ge, hY1_le, hsub_log⟩ := hX₀ X ((le_max_right 16 X₀).trans hX)
  have hX16 : 16 ≤ X := (le_max_left 16 X₀).trans hX
  have hX_pos : (0 : ℝ) < (X : ℝ) := by positivity
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  let Z : ℕ := ⌊(X : ℝ) ^ ((1 : ℝ) / 4)⌋₊
  let W : ℕ := ⌊Real.sqrt (X : ℝ)⌋₊
  have hZ_Y₀ : Y₀ ≤ Z := by
    have : (Y₀ : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := by push_cast at hZ_ge; linarith
    exact Nat.le_floor this
  have hZ_le_W : Z ≤ W := by
    refine Nat.floor_mono ?_
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ X)) (by norm_num)
  have hZ_le_rpow : (Z : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := Nat.floor_le (by positivity)
  have hW_le_sqrt : (W : ℝ) ≤ Real.sqrt (X : ℝ) := Nat.floor_le (Real.sqrt_nonneg _)
  -- Build injective family of pairs (m, p) ↦ m * p ∈ pi3SampleFinset h X
  let P_of : ℕ → Finset ℕ := fun m ↦
    (Finset.Ioc W (X / m)).filter (fun p ↦ p.Prime ∧ p % 24 = (m * h) % 24)
  let Pairs := (allSampleFinset Z).sigma P_of
  have hmaps : ∀ q ∈ Pairs, q.1 * q.2 ∈ pi3SampleFinset h X := by
    rintro ⟨m, p⟩ hq
    rw [Finset.mem_sigma] at hq
    obtain ⟨hmZ, hpP_of⟩ := hq
    obtain ⟨hmIcc, hmAdm⟩ := Finset.mem_filter.mp hmZ
    obtain ⟨hm1, hm_leZ⟩ := Finset.mem_Icc.mp hmIcc
    obtain ⟨hpIoc, hpP, hp24⟩ := Finset.mem_filter.mp hpP_of
    obtain ⟨hWp, hp_div⟩ := Finset.mem_Ioc.mp hpIoc
    have hmp_pos : 1 ≤ m * p := Nat.mul_pos hm1 hpP.pos
    have hmp_leX : m * p ≤ X := by
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hm1).mp hp_div
    have hm_lt_p : m < p := lt_of_le_of_lt (le_trans hm_leZ hZ_le_W) hWp
    have hnot_pm : ¬(p ∣ m) := fun hd ↦ not_lt_of_ge (Nat.le_of_dvd hm1 hd) hm_lt_p
    have hcop : Nat.Coprime m p := (hpP.coprime_iff_not_dvd.mpr hnot_pm).symm
    have hsq_mp : Squarefree (m * p) := (Nat.squarefree_mul hcop).mpr ⟨hmAdm.1, hpP.squarefree⟩
    have hmod24 : (m * p) % 24 = h := by
      have hm_sq : (m * m) % 24 = 1 := hmAdm.mul_self_mod24
      have hh_lt : h < 24 := by rcases hh with rfl | rfl <;> omega
      dsimp only at hp24
      calc (m * p) % 24
          = ((m % 24) * (p % 24)) % 24 := Nat.mul_mod m p 24
        _ = ((m % 24) * ((m * h) % 24)) % 24 := by rw [hp24]
        _ = (m * (m * h)) % 24 := (Nat.mul_mod m (m * h) 24).symm
        _ = ((m * m) * h) % 24 := by rw [mul_assoc]
        _ = (((m * m) % 24) * (h % 24)) % 24 := Nat.mul_mod (m * m) h 24
        _ = h := by rw [hm_sq, one_mul, Nat.mod_eq_of_lt hh_lt, Nat.mod_eq_of_lt hh_lt]
    have hp4 : p % 4 = 1 := by
      have hm24 := hmAdm.mod24_mem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm24
      have : (m * h) % 24 ∈ ({1, 5, 13, 17} : Finset ℕ) := by
        rw [Nat.mul_mod]
        rcases hm24 with h1 | h1 | h1 | h1 <;> rcases hh with rfl | rfl <;>
          simp only [Finset.mem_insert, Finset.mem_singleton] <;> omega
      rw [← hp24] at this
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h1 | h1 | h1 | h1 <;> omega
    have hprimes4 : ∀ q : ℕ, q.Prime → q ∣ m * p → q % 4 = 1 := by
      intro q hqP hqd
      rcases hqP.prime.dvd_mul.mp hqd with hqm | hqp
      · exact hmAdm.2 q hqP hqm
      · have : q = p := ((Nat.dvd_prime hpP).mp hqp).resolve_left hqP.ne_one
        rwa [this]
    exact mem_pi3SampleFinset_iff.mpr ⟨hmp_pos, hmp_leX, hsq_mp, hmod24, hprimes4⟩
  have hinj : ∀ q₁ ∈ Pairs, ∀ q₂ ∈ Pairs, q₁.1 * q₁.2 = q₂.1 * q₂.2 → q₁ = q₂ := by
    rintro ⟨m₁, p₁⟩ hq₁ ⟨m₂, p₂⟩ hq₂ heq
    rw [Finset.mem_sigma] at hq₁ hq₂
    have hm₂_leW : m₂ ≤ W :=
      le_trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hq₂.1).1).2 hZ_le_W
    have hm₂_pos : 1 ≤ m₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq₂.1).1).1
    have hp₁_gtW : W < p₁ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq₁.2).1).1
    have hp₁P : p₁.Prime := (Finset.mem_filter.mp hq₁.2).2.1
    have hp₂P : p₂.Prime := (Finset.mem_filter.mp hq₂.2).2.1
    have hdvd : p₁ ∣ m₂ * p₂ := ⟨m₁, by rw [← heq, mul_comm]⟩
    have hp_eq : p₁ = p₂ := by
      rcases hp₁P.prime.dvd_mul.mp hdvd with hpm₂ | hpp₂
      · exfalso
        exact not_lt_of_ge (le_trans (Nat.le_of_dvd hm₂_pos hpm₂) hm₂_leW) hp₁_gtW
      · exact ((Nat.dvd_prime hp₂P).mp hpp₂).resolve_left hp₁P.ne_one
    subst hp_eq
    have hm_eq : m₁ = m₂ := Nat.eq_of_mul_eq_mul_right hp₁P.pos heq
    subst hm_eq; rfl
  -- Lower bound each fiber #(P_of m) for m ∈ allSampleFinset Z
  have hfiber_lb : ∀ m ∈ allSampleFinset Z,
      (X : ℝ) / (64 * Real.log (X : ℝ)) * (m : ℝ)⁻¹ ≤ ((P_of m).card : ℝ) := by
    intro m hmZ
    obtain ⟨hmIcc, hmAdm⟩ := Finset.mem_filter.mp hmZ
    obtain ⟨hm1, hm_leZ⟩ := Finset.mem_Icc.mp hmIcc
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hm_le_rpow : (m : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) :=
      (by exact_mod_cast hm_leZ : (m : ℝ) ≤ (Z : ℝ)).trans hZ_le_rpow
    let r := (m * h) % 24
    have hr_mem : r ∈ ({1, 5, 13, 17} : Finset ℕ) := by
      have hm24 := hmAdm.mod24_mem
      dsimp [r]; rw [Nat.mul_mod]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm24 ⊢
      rcases hm24 with h1 | h1 | h1 | h1 <;> rcases hh with rfl | rfl <;> omega
    let y : ℝ := ((X / m : ℕ) : ℝ)
    -- Show y ≥ (X : ℝ) / (2 * m) ≥ X^{3/4} / 2 ≥ Y₁
    have hXm_ge2 : (2 : ℝ) * (m : ℝ) ≤ (X : ℝ) := by
      have hX34_ge16 : (16 : ℝ) ≤ (X : ℝ) ^ ((3 : ℝ) / 4) := by
        calc (16 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 8) := hX8_ge
          _ ≤ (X : ℝ) ^ ((3 : ℝ) / 4) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ X)) (by norm_num)
      calc (2 : ℝ) * (m : ℝ)
          ≤ 16 * (X : ℝ) ^ ((1 : ℝ) / 4) := by linarith [show (0 : ℝ) < (X : ℝ) ^ ((1 : ℝ) / 4) by positivity]
        _ ≤ (X : ℝ) ^ ((3 : ℝ) / 4) * (X : ℝ) ^ ((1 : ℝ) / 4) :=
            mul_le_mul_of_nonneg_right hX34_ge16 (by positivity)
        _ = (X : ℝ) := by rw [← Real.rpow_add hX_pos]; norm_num
    have hy_ge_half : (X : ℝ) / (2 * (m : ℝ)) ≤ y := by
      dsimp [y]
      have hdiv_mod : (X : ℝ) < ((X / m : ℕ) + 1 : ℝ) * (m : ℝ) := by
        have : X < (X / m + 1) * m := by
          rw [mul_comm]; exact Nat.lt_mul_div_succ X hm1
        exact_mod_cast this
      have : (X : ℝ) / (m : ℝ) - 1 ≤ ((X / m : ℕ) : ℝ) := by
        rw [div_sub_one hm_pos.ne', div_le_iff₀ hm_pos]
        linarith
      have h1_le : 1 ≤ (X : ℝ) / (2 * (m : ℝ)) :=
        (one_le_div (by positivity)).mpr hXm_ge2
      have : (X : ℝ) / (m : ℝ) = 2 * ((X : ℝ) / (2 * (m : ℝ))) := by ring
      linarith
    have hy_ge_X34 : (X : ℝ) ^ ((3 : ℝ) / 4) / 2 ≤ (X : ℝ) / (2 * (m : ℝ)) := by
      have : (X : ℝ) ^ ((3 : ℝ) / 4) * (m : ℝ) ≤ (X : ℝ) := by
        calc (X : ℝ) ^ ((3 : ℝ) / 4) * (m : ℝ)
            ≤ (X : ℝ) ^ ((3 : ℝ) / 4) * (X : ℝ) ^ ((1 : ℝ) / 4) :=
              mul_le_mul_of_nonneg_left hm_le_rpow (by positivity)
          _ = (X : ℝ) := by rw [← Real.rpow_add hX_pos]; norm_num
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith
    have hy_ge_Y1 : Y₁ ≤ y := (by linarith : Y₁ ≤ (X : ℝ) ^ ((3 : ℝ) / 4) / 2).trans
      (hy_ge_X34.trans hy_ge_half)
    have hy_pos : 0 < y := lt_of_lt_of_le (by linarith) hy_ge_Y1
    have hy_le_X : y ≤ (X : ℝ) := by
      dsimp [y]; exact_mod_cast Nat.div_le_self X m
    have hlogy_pos : 0 < Real.log y := Real.log_pos (by linarith)
    have hlogy_le : Real.log y ≤ Real.log (X : ℝ) := Real.log_le_log hy_pos hy_le_X
    -- Apply prime_count_mod24_eventually at y = (X / m : ℕ)
    have hpnt := hY₁ r hr_mem y hy_ge_Y1
    rw [Nat.floor_natCast] at hpnt
    -- Relate #(Ioc W (X / m)) ≥ #(Ioc 0 (X / m)) - W
    have hcard_diff :
        (((Finset.Ioc 0 (X / m)).filter (fun p ↦ p.Prime ∧ p % 24 = r)).card : ℝ) - (W : ℝ) ≤
          ((P_of m).card : ℝ) := by
      let S_all := (Finset.Ioc 0 (X / m)).filter (fun p ↦ p.Prime ∧ p % 24 = r)
      let S_low := (Finset.Ioc 0 W).filter (fun p ↦ p.Prime ∧ p % 24 = r)
      have hsub_union : S_all ⊆ S_low ∪ P_of m := by
        intro p hp
        obtain ⟨hpI, hpC⟩ := Finset.mem_filter.mp hp
        obtain ⟨hp0, hpXm⟩ := Finset.mem_Ioc.mp hpI
        by_cases hleW : p ≤ W
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp0, hleW⟩, hpC⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hpXm⟩, hpC⟩)
      have hcard_nat : S_all.card ≤ W + (P_of m).card := by
        calc S_all.card ≤ (S_low ∪ P_of m).card := Finset.card_le_card hsub_union
          _ ≤ S_low.card + (P_of m).card := Finset.card_union_le _ _
          _ ≤ (Finset.Ioc 0 W).card + (P_of m).card :=
              Nat.add_le_add_right (Finset.card_filter_le _ _) _
          _ = W + (P_of m).card := by simp
      have hcard_real : (S_all.card : ℝ) ≤ (W : ℝ) + ((P_of m).card : ℝ) := by
        exact_mod_cast hcard_nat
      linarith
    have hpnt2 :
        (X : ℝ) / (32 * (m : ℝ) * Real.log (X : ℝ)) ≤ y / (16 * Real.log y) := by
      calc (X : ℝ) / (32 * (m : ℝ) * Real.log (X : ℝ))
          = ((X : ℝ) / (2 * (m : ℝ))) / (16 * Real.log (X : ℝ)) := by ring
        _ ≤ y / (16 * Real.log (X : ℝ)) :=
            div_le_div_of_nonneg_right hy_ge_half (by positivity)
        _ ≤ y / (16 * Real.log y) :=
            div_le_div_of_nonneg_left hy_pos.le (by positivity) (by linarith)
    have hW_small : (W : ℝ) ≤ (X : ℝ) / (64 * (m : ℝ) * Real.log (X : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      calc (W : ℝ) * (64 * (m : ℝ) * Real.log (X : ℝ))
          ≤ (X : ℝ) ^ ((1 : ℝ) / 2) * (64 * (X : ℝ) ^ ((1 : ℝ) / 4) * Real.log (X : ℝ)) := by
            rw [← Real.sqrt_eq_rpow]
            exact mul_le_mul hW_le_sqrt
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hm_le_rpow (by norm_num)) hlogX_pos.le)
              (by positivity) (Real.sqrt_nonneg _)
        _ = 64 * ((X : ℝ) ^ ((1 : ℝ) / 2) * (X : ℝ) ^ ((1 : ℝ) / 4)) * Real.log (X : ℝ) := by ring
        _ = 64 * (X : ℝ) ^ ((3 : ℝ) / 4) * Real.log (X : ℝ) := by
            rw [← Real.rpow_add hX_pos]; norm_num
        _ ≤ (X : ℝ) := hsub_log
    have hcomb : (X : ℝ) / (64 * Real.log (X : ℝ)) * (m : ℝ)⁻¹ =
        (X : ℝ) / (32 * (m : ℝ) * Real.log (X : ℝ)) -
          (X : ℝ) / (64 * (m : ℝ) * Real.log (X : ℝ)) := by ring
    linarith
  -- Sum over all pairs (m, p) ∈ Pairs
  have hlogZ_lb : Real.sqrt (Real.log (X : ℝ)) / 4 ≤ Real.sqrt (Real.log (Z : ℝ)) := by
    have hZ_ge_X8 : (X : ℝ) ^ ((1 : ℝ) / 8) ≤ (Z : ℝ) := by
      have h1 : (X : ℝ) ^ ((1 : ℝ) / 8) + 1 ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := by
        have hsq : (X : ℝ) ^ ((1 : ℝ) / 8) * (X : ℝ) ^ ((1 : ℝ) / 8) =
            (X : ℝ) ^ ((1 : ℝ) / 4) := by
          rw [← Real.rpow_add hX_pos]; norm_num
        nlinarith [hX8_ge]
      have hlt := Nat.lt_floor_add_one ((X : ℝ) ^ ((1 : ℝ) / 4))
      change _ < (Z : ℝ) + 1 at hlt
      linarith
    have hlogZ_ge : Real.log (X : ℝ) / 16 ≤ Real.log (Z : ℝ) := by
      have hZ_pos : (0 : ℝ) < (Z : ℝ) :=
        lt_of_lt_of_le (by positivity) hZ_ge_X8
      have h1 := Real.log_le_log (by positivity) hZ_ge_X8
      rw [Real.log_rpow hX_pos] at h1
      linarith
    have hsq := Real.sqrt_le_sqrt hlogZ_ge
    rwa [Real.sqrt_div hlogX_pos.le, show Real.sqrt 16 = 4 by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at hsq
  have hcard_ge_pairs : (Pairs.card : ℝ) ≤ ((pi3SampleFinset h X).card : ℝ) := by
    have hnat : Pairs.card ≤ (pi3SampleFinset h X).card := by
      calc Pairs.card = (Pairs.image (fun q ↦ q.1 * q.2)).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (pi3SampleFinset h X).card :=
            Finset.card_le_card fun n hn ↦ by
              rcases Finset.mem_image.mp hn with ⟨q, hq, rfl⟩
              exact hmaps q hq
    exact_mod_cast hnat
  have hpairs_sum :
      (Pairs.card : ℝ) = ∑ m ∈ allSampleFinset Z, ((P_of m).card : ℝ) := by
    dsimp [Pairs]
    rw [Finset.card_sigma, Nat.cast_sum]
  calc c₀ * (X : ℝ) / Real.sqrt (Real.log (X : ℝ))
      = ((X : ℝ) / (64 * Real.log (X : ℝ))) *
          (c₁ * (Real.sqrt (Real.log (X : ℝ)) / 4)) := by
        dsimp [c₀]
        have hsq_eq : Real.sqrt (Real.log (X : ℝ)) * Real.sqrt (Real.log (X : ℝ)) =
            Real.log (X : ℝ) := Real.mul_self_sqrt hlogX_pos.le
        have hsq_ne : Real.sqrt (Real.log (X : ℝ)) ≠ 0 :=
          (Real.sqrt_pos.mpr hlogX_pos).ne'
        field_simp [hlogX_pos.ne', hsq_ne]
        nlinarith [hsq_eq]
    _ ≤ ((X : ℝ) / (64 * Real.log (X : ℝ))) * (c₁ * Real.sqrt (Real.log (Z : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hlogZ_lb hc₁_pos.le) (by positivity)
    _ ≤ ((X : ℝ) / (64 * Real.log (X : ℝ))) * (∑ m ∈ allSampleFinset Z, (m : ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_left (hY₀ Z hZ_Y₀) (by positivity)
    _ = ∑ m ∈ allSampleFinset Z, ((X : ℝ) / (64 * Real.log (X : ℝ)) * (m : ℝ)⁻¹) :=
        Finset.mul_sum _ _ _
    _ ≤ ∑ m ∈ allSampleFinset Z, ((P_of m).card : ℝ) :=
        Finset.sum_le_sum hfiber_lb
    _ ≤ ((pi3SampleFinset h X).card : ℝ) := by
        rw [← hpairs_sum]; exact hcard_ge_pairs

end TruthMines.Results.Pi3CongruentSelmerAsymptotics
