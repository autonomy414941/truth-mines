module

public import TruthMines.Core.NumberTheory.Arith.Prime.Tauberian
public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import Mathlib.NumberTheory.LSeries.Dirichlet
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import TruthMines.TwinPrimeParityBarrier.RosserMainTermDischargeAndZeroAuxPintzTwoThirds

/-!
# Endpoint Half-Threshold (`ϑ > 1/2`) Full Twin-Prime Asymptotic, Complementary `θ_ord + ϑ > 1` Reduction, Sub-Half (`ϑ < 1/2`) Central-Window Parity Decomposition, and Semiprime Motohashi Specialization

This module resolves all items raised in Early Draft Feedback #28 (`#issuecomment-7773172926`):

1. **Part 1 — Unconditional First-Principles Tauberian Evaluation of the Odd Möbius–Totient
   Goldston–Yıldırım Hinge Sum (`→ 2 * twinPrimeConstantC2`)**:
   - Proves the uniform elementary bounds `|∑_{1 ≤ d ≤ N} μ(d) / d| ≤ 1` and
     `|goldstonYildirimSum X| = |∑_{1 ≤ d ≤ X} (μ(d) / d) log(X / d)| ≤ 4` for all `X : ℝ`,
     together with exact `1`-Lipschitz slow decrease `|S_GY(e^y) - S_GY(e^x)| ≤ y - x` on `[0, ∞)`
     (avoiding the unbounded-coefficient `|a_d| = O(log d)` gap in Murty–Vatwani 2017, p. 650).
   - Evaluates the Laplace transform of `S_GY(e^t) - 1` against Mathlib's entire pole-removed
     zeta function `riemannZeta₁ (s + 1)` and `riemannZeta_ne_zero_of_one_le_re`, applying
     `TruthMines.Core.NumberTheory.Arith.Prime.PIT.Tauberian.tendsto_of_slowDecrease` to prove
     `goldstonYildirimSum X → 1` (`tendsto_goldstonYildirimSum`), transferring homogeneously to
     odd moduli `goldstonYildirimOddSum X → 2` (`tendsto_goldstonYildirimOddSum`), and convolving
     with the radical-supported Dirichlet kernel `hTwinKernel` to prove unconditionally
     `∑_{1 ≤ d ≤ R, d odd} (μ(d) / φ(d)) log(R / d) → 2 * twinPrimeConstantC2`
     (`tendsto_oddMoebiusTotientHingeSum`).
2. **Part 2 — Decoupled Single-Sequence Endpoint Hypotheses (`PintzEndpointPrimeBV θ_ord` &
   `PintzEndpointShiftedLiouvilleBV ϑ`), Standalone Eq. (1.2)-Free Prefix Bridge, and Exact
   Goldston–Yıldırım / Liouville–Square Hinge Decomposition**:
   - Decouples `PintzVerbatimTwoSequenceBV ϑ` into `PintzEndpointPrimeBV θ_ord` (Eq. (1.2) alone)
     and `PintzEndpointShiftedLiouvilleBV ϑ` (Eq. (1.4) alone), and proves the standalone
     polylogarithmic-grid prefix bridge `pintzEndpointShiftedLiouvilleBV_implies_prefixBV` for
     every `0 < ϑ ≤ 1` with **zero** reliance on Eq. (1.2).
   - Proves `moebius_eq_liouvilleSign_mul_sum_sq_divisors` (`μ(d) = λ(d) ∑_{b^2 ∣ d} μ(b)`) and
     the exact hinge identity `vonMangoldt_eq_truncMoebiusHinge_sub_liouvilleSquareSum`, together
     with explicit bounds on prime-power errors, small-square modulus fiber multiplicity (`≤ B`),
     large-square-factor tails (`b > B`), and monotone-weight partial summation (`1 ≤ b ≤ B`).
3. **Part 3 — Complementary Single-Sequence Master Theorem (`θ_ord + ϑ > 1`) and Zero-Auxiliary
   `ϑ > 1/2` Full Hardy–Littlewood Twin-Prime Asymptotic**:
   - Proves `tendsto_twinChebyshevPsi2_and_twinPrimeCount_of_complementaryEndpointBV`: whenever
     `0 < θ_ord ≤ 1`, `0 < ϑ ≤ 1`, and `1 < θ_ord + ϑ`, `PintzEndpointPrimeBV θ_ord` and
     `PintzEndpointShiftedLiouvilleBV ϑ` together imply the **full twin-prime asymptotic**
     `(∑_{n = 1}^N Λ(n) Λ(n + 2)) / N → 2 * twinPrimeConstantC2`,
     `(twinPrimeCount N) * (log N)^2 / N → 2 * twinPrimeConstantC2`, and `TwinPrimeConjecture`.
   - Specializing `θ_ord = ϑ` yields
     `tendsto_twinPrimeAsymptotic_and_conjecture_of_pintzVerbatimTwoSequenceBV_gt_half`: for
     **every `ϑ > 1 / 2`**, `PintzVerbatimTwoSequenceBV ϑ` **alone** (with zero auxiliary
     hypotheses) implies the full Hardy–Littlewood twin-prime asymptotic `2 C_2` and
     `TwinPrimeConjecture` (superseding `ϑ > 2 / 3` and `ϑ ≥ 0.605` within Pintz's 2-sequence
     endpoint model, while specializing `θ_ord = 1 / 2` isolates `PintzEndpointShiftedLiouvilleBV ϑ`
     for `ϑ > 1 / 2` alongside classical Bombieri–Vinogradov).
4. **Part 4 — Sub-Half (`ϑ < 1/2`) Reflected Central-Window Parity Decomposition Beyond
   Murty–Vatwani and Concrete Semiprime Specialization of `MotohashiPrimeBoundedConvolutionBV`**:
   - Proves the exact sub-square-root (`d < m^{1/2 - h}`) reflected identity
     `vonMangoldt_div_log_eq_subHalfReflected_add_centralResidual` on all squarefree `m ≥ 2`
     (cf. Shmalo 2026, `doi:10.5281/zenodo.25222068`), certifying that the central-divisor residual
     vanishes identically on **all primes** and **all even-`ω` squarefree composites (including
     100% of semiprimes `q_1 q_2`)**, isolating the `< 1/2` parity obstruction strictly to
     odd-`ω ≥ 3` composites with divisors in `(m^h, m^{1 - h})`.
   - Restricts `MotohashiPrimeBoundedConvolutionBV` strictly to the fixed ordered-semiprime
     indicator `orderedSemiprimeIndicator` (`MotohashiPrimeSemiprimeConvolutionBV`, removing
     uniformity over arbitrary `[0, 1]`-valued `β`) and wires it into the `< 1/2` switched-triprime
     route.
-/

@[expose] public section

namespace TruthMines.TwinPrimeParityBarrier

open Filter Topology ArithmeticFunction MeasureTheory Set
open scoped BigOperators Classical

private lemma ite_true_p52 {α : Sort*} {P : Prop} {_ : Decidable P} (h : P) {a b : α} :
    (if P then a else b) = a :=
  ite_eq_left_iff.mpr fun h' => absurd h h'

private lemma ite_false_p52 {α : Sort*} {P : Prop} {_ : Decidable P} (h : ¬ P) {a b : α} :
    (if P then a else b) = b :=
  ite_eq_right_iff.mpr fun h' => absurd h' h


/-! ### Part 1: Unconditional First-Principles Tauberian Evaluation of the Odd Möbius–Totient
Goldston–Yıldırım Hinge Sum (`→ 2 * twinPrimeConstantC2`) -/

/-- Partial Möbius reciprocal sum `G(N) = ∑_{1 ≤ d ≤ N} μ(d) / d`. -/
noncomputable def moebiusReciprocalSum (N : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ)

/-- Goldston–Yıldırım truncated logarithmic Möbius sum
`S_GY(X) = ∑_{1 ≤ d ≤ ⌊X⌋₊} (μ(d) / d) log(X / d)` (`= 0` for `X < 1`). -/
noncomputable def goldstonYildirimSum (X : ℝ) : ℝ :=
  if X < 1 then 0
  else ∑ d ∈ Finset.Icc 1 ⌊X⌋₊,
    ((ArithmeticFunction.moebius d : ℝ) / (d : ℝ)) * Real.log (X / (d : ℝ))

/-- Odd-modulus Goldston–Yıldırım truncated logarithmic Möbius sum
`S_{GY,odd}(X) = ∑_{1 ≤ d ≤ ⌊X⌋₊, d odd} (μ(d) / d) log(X / d)` (`= 0` for `X < 1`). -/
noncomputable def goldstonYildirimOddSum (X : ℝ) : ℝ :=
  if X < 1 then 0
  else ∑ d ∈ (Finset.Icc 1 ⌊X⌋₊).filter (fun d => d % 2 = 1),
    ((ArithmeticFunction.moebius d : ℝ) / (d : ℝ)) * Real.log (X / (d : ℝ))

/-- Odd Möbius–totient Goldston–Yıldırım hinge sum
`∑_{1 ≤ d ≤ ⌊R⌋₊, d odd} (μ(d) / φ(d)) log(R / d)` (`= 0` for `R < 1`). -/
noncomputable def oddMoebiusTotientHingeSum (R : ℝ) : ℝ :=
  if R < 1 then 0
  else ∑ d ∈ (Finset.Icc 1 ⌊R⌋₊).filter (fun d => d % 2 = 1),
    ((ArithmeticFunction.moebius d : ℝ) / (Nat.totient d : ℝ)) * Real.log (R / (d : ℝ))

private lemma sum_divisors_moebius_real {m : ℕ} (hm : 1 ≤ m) :
    (∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℝ)) = if m = 1 then 1 else 0 := by
  have hz : (∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℤ)) = if m = 1 then 1 else 0 := by
    have hmul : (ArithmeticFunction.moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) m =
        (1 : ArithmeticFunction ℤ) m := by
      rw [ArithmeticFunction.moebius_mul_coe_zeta]
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun d k =>
      (ArithmeticFunction.moebius d : ℤ) *
        (ArithmeticFunction.zeta : ArithmeticFunction ℤ) k)] at hmul
    have h1 : ∀ d ∈ m.divisors, (ArithmeticFunction.zeta : ArithmeticFunction ℤ) (m / d) = 1 := by
      intro d hd
      have hdvd := (Nat.mem_divisors.mp hd).1
      have hpos : 0 < m / d := Nat.div_pos (Nat.le_of_dvd hm hdvd)
        (Nat.pos_of_dvd_of_pos hdvd hm)
      simp [ArithmeticFunction.zeta_apply, hpos.ne']
    have hsum : (∑ d ∈ m.divisors,
        (ArithmeticFunction.moebius d : ℤ) *
          (ArithmeticFunction.zeta : ArithmeticFunction ℤ) (m / d)) =
        ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℤ) :=
      Finset.sum_congr rfl fun d hd => by rw [h1 d hd, mul_one]
    rw [hsum] at hmul
    rw [hmul, ArithmeticFunction.one_apply]
  exact_mod_cast hz

private lemma card_multiples_Icc_eq_div {N d : ℕ} (hd : 1 ≤ d) :
    ((Finset.Icc 1 N).filter (fun m => d ∣ m)).card = N / d := by
  have hbij : (Finset.Icc 1 (N / d)).image (fun k => d * k) =
      (Finset.Icc 1 N).filter (fun m => d ∣ m) := by
    ext m
    simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_filter]
    constructor
    · rintro ⟨k, ⟨hk1, hkhi⟩, rfl⟩
      refine ⟨⟨Nat.mul_pos hd hk1, ?_⟩, dvd_mul_right d k⟩
      calc d * k ≤ d * (N / d) := Nat.mul_le_mul_left d hkhi
        _ ≤ N := Nat.mul_div_le N d
    · rintro ⟨⟨hm1, hmN⟩, ⟨k, rfl⟩⟩
      have hk1 : 1 ≤ k := by
        by_contra hk0
        have : k = 0 := by omega
        subst this; simp at hm1
      exact ⟨k, ⟨hk1, (Nat.le_div_iff_mul_le hd).mpr (by rwa [mul_comm])⟩, rfl⟩
  rw [← hbij, Finset.card_image_of_injective _ (fun k₁ k₂ h => Nat.eq_of_mul_eq_mul_left hd h),
    Nat.card_Icc, Nat.add_sub_cancel]

/-- Exact Legendre–Möbius floor identity `∑_{1 ≤ d ≤ N} μ(d) ⌊N / d⌋ = 1` for all `N ≥ 1`. -/
theorem sum_Icc_moebius_mul_div_eq_one {N : ℕ} (hN : 1 ≤ N) :
    (∑ d ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius d : ℝ) * ((N / d : ℕ) : ℝ)) = 1 := by
  have hrew : ∀ d ∈ Finset.Icc 1 N,
      (ArithmeticFunction.moebius d : ℝ) * ((N / d : ℕ) : ℝ) =
        ∑ m ∈ (Finset.Icc 1 N).filter (fun m => d ∣ m), (ArithmeticFunction.moebius d : ℝ) := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    rw [Finset.sum_const, nsmul_eq_mul, card_multiples_Icc_eq_div hd1, mul_comm]
  rw [Finset.sum_congr rfl hrew]
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  have hinner : ∀ m ∈ Finset.Icc 1 N,
      (∑ d ∈ Finset.Icc 1 N, if d ∣ m then (ArithmeticFunction.moebius d : ℝ) else 0) =
        if m = 1 then 1 else 0 := by
    intro m hm
    rcases Finset.mem_Icc.mp hm with ⟨hm1, hmN⟩
    rw [← Finset.sum_filter]
    have hdiv : (Finset.Icc 1 N).filter (fun d => d ∣ m) = m.divisors := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨_, hdvd⟩; exact ⟨hdvd, by omega⟩
      · rintro ⟨hdvd, _⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hdvd hm1, (Nat.le_of_dvd hm1 hdvd).trans hmN⟩, hdvd⟩
    rw [hdiv, sum_divisors_moebius_real hm1]
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
  have h1 : (Finset.Icc 1 N).filter (fun m => m = 1) = {1} := by
    ext m; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]; omega
  rw [h1, Finset.sum_singleton]

private lemma abs_moebius_real_le_one (d : ℕ) :
    |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
  have hz : |(ArithmeticFunction.moebius d : ℤ)| ≤ 1 := ArithmeticFunction.abs_moebius_le_one
  exact_mod_cast hz

/-- **Elementary Uniform Bound `|∑_{1 ≤ d ≤ N} μ(d) / d| ≤ 1` for All `N : ℕ`**:
Proved directly from `∑_{1 ≤ d ≤ N} μ(d) ⌊N / d⌋ = 1` and vanishing of the `d = 1` fractional part. -/
theorem abs_moebiusReciprocalSum_le_one (N : ℕ) :
    |moebiusReciprocalSum N| ≤ 1 := by
  rcases N with _ | N
  · unfold moebiusReciprocalSum; simp
  · rcases N with _ | m
    · unfold moebiusReciprocalSum
      have h1 : Finset.Icc 1 1 = {1} := rfl
      rw [h1, Finset.sum_singleton]; simp
    · set N := m + 2
      have hN2 : 2 ≤ N := by omega
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      have hdiff : (N : ℝ) * moebiusReciprocalSum N - 1 =
          ∑ d ∈ Finset.Icc 2 N,
            (ArithmeticFunction.moebius d : ℝ) * (((N : ℝ) / (d : ℝ)) - ((N / d : ℕ) : ℝ)) := by
        rw [← sum_Icc_moebius_mul_div_eq_one (by omega : 1 ≤ N)]
        unfold moebiusReciprocalSum
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        have hsplit : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
          ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp)]
        have h1_zero :
            (N : ℝ) * ((ArithmeticFunction.moebius 1 : ℝ) / ((1 : ℕ) : ℝ)) -
              (ArithmeticFunction.moebius 1 : ℝ) * ((N / 1 : ℕ) : ℝ) = 0 := by
          simp
        rw [h1_zero, zero_add]
        refine Finset.sum_congr rfl fun d _ => ?_
        ring
      have habs_diff : |(N : ℝ) * moebiusReciprocalSum N - 1| ≤ ((N - 1 : ℕ) : ℝ) := by
        rw [hdiff]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ d ∈ Finset.Icc 2 N,
              |(ArithmeticFunction.moebius d : ℝ) * (((N : ℝ) / (d : ℝ)) - ((N / d : ℕ) : ℝ))|
            ≤ ∑ _d ∈ Finset.Icc 2 N, (1 : ℝ) := by
              refine Finset.sum_le_sum fun d hd => ?_
              have hd1 : 1 ≤ d := by have := (Finset.mem_Icc.mp hd).1; omega
              have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
              have hlo : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) := Nat.cast_div_le
              have hlt : (N : ℝ) / (d : ℝ) < ((N / d : ℕ) : ℝ) + 1 := by
                rw [div_lt_iff₀ hd_pos]
                have hdiv := Nat.lt_mul_div_succ N hd1
                have hr : (N : ℝ) < (d : ℝ) * (((N / d + 1 : ℕ) : ℝ)) := by exact_mod_cast hdiv
                push_cast at hr
                linarith only [hr]
              rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hlo)]
              exact (mul_le_of_le_one_left (sub_nonneg.mpr hlo) (abs_moebius_real_le_one d)).trans
                (by linarith)
          _ = ((N - 1 : ℕ) : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc]
              exact_mod_cast (show N + 1 - 2 = N - 1 by omega)
      have hcast_sub : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
      rw [hcast_sub, abs_le] at habs_diff
      have hN2_r : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
      rw [abs_le]
      constructor
      · have hlo : -(N : ℝ) ≤ (N : ℝ) * moebiusReciprocalSum N := by linarith
        have hlo' : (-1 : ℝ) * (N : ℝ) ≤ moebiusReciprocalSum N * (N : ℝ) := by linarith
        exact le_of_mul_le_mul_right hlo' hN_pos
      · have hhi : (N : ℝ) * moebiusReciprocalSum N ≤ (N : ℝ) := by linarith
        exact le_of_mul_le_mul_left (by simpa using hhi) hN_pos

private noncomputable def harmonicRealP52 (M : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ)

private lemma log_succ_sub_log_bounds {m : ℕ} (hm : 1 ≤ m) :
    1 / (((m + 1 : ℕ) : ℝ)) ≤ Real.log (((m + 1 : ℕ) : ℝ)) - Real.log (m : ℝ) ∧
      Real.log (((m + 1 : ℕ) : ℝ)) - Real.log (m : ℝ) ≤ 1 / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  constructor
  · have hexp := Real.add_one_le_exp (-1 / ((m + 1 : ℕ) : ℝ))
    have hlhs : -1 / ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) / ((m + 1 : ℕ) : ℝ) := by
      rw [hcast]; field_simp [hm1_pos.ne']; ring
    rw [hlhs] at hexp
    have hlog := Real.log_le_log (div_pos hm_pos hm1_pos) hexp
    rw [Real.log_exp, Real.log_div hm_pos.ne' hm1_pos.ne'] at hlog
    have hneg : -(1 / ((m + 1 : ℕ) : ℝ)) = -1 / ((m + 1 : ℕ) : ℝ) := by ring
    linarith
  · have hexp := Real.add_one_le_exp (1 / (m : ℝ))
    have hlhs : 1 / (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) / (m : ℝ) := by
      rw [hcast]; field_simp [hm_pos.ne']; ring
    rw [hlhs] at hexp
    have hlog := Real.log_le_log (div_pos hm1_pos hm_pos) hexp
    rw [Real.log_exp, Real.log_div hm1_pos.ne' hm_pos.ne'] at hlog
    linarith

private lemma exists_harmonicRealP52_gamma_bracket :
    ∃ γ₀ : ℝ, 0 ≤ γ₀ ∧ γ₀ ≤ 1 ∧
      ∀ M : ℕ, 1 ≤ M →
        harmonicRealP52 M - Real.log (((M + 1 : ℕ) : ℝ)) ≤ γ₀ ∧
        γ₀ ≤ harmonicRealP52 M - Real.log (M : ℝ) := by
  let a : ℕ → ℝ := fun k => harmonicRealP52 (k + 1) - Real.log (((k + 1 : ℕ) : ℝ))
  let b : ℕ → ℝ := fun k => harmonicRealP52 (k + 1) - Real.log (((k + 2 : ℕ) : ℝ))
  have hsucc : ∀ m : ℕ, 1 ≤ m →
      harmonicRealP52 (m + 1) = harmonicRealP52 m + 1 / (((m + 1 : ℕ) : ℝ)) := by
    intro m hm
    unfold harmonicRealP52
    have hsp : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsp, Finset.sum_insert (by simp), add_comm]
  have ha_anti : Antitone a := by
    refine antitone_nat_of_succ_le fun k => ?_
    dsimp [a]
    rw [hsucc (k + 1) (by omega)]
    have hbnd := (log_succ_sub_log_bounds (by omega : 1 ≤ k + 1)).1
    linarith
  have hb_mono : Monotone b := by
    refine monotone_nat_of_le_succ fun k => ?_
    dsimp [b]
    rw [hsucc (k + 1) (by omega)]
    have hbnd := (log_succ_sub_log_bounds (by omega : 1 ≤ k + 2)).2
    have h1 : (((k + 2 : ℕ) + 1 : ℕ) : ℝ) = ((k + 3 : ℕ) : ℝ) := by norm_cast
    have h2 : (((k + 1 : ℕ) + 2 : ℕ) : ℝ) = ((k + 3 : ℕ) : ℝ) := by norm_cast
    rw [h1] at hbnd; rw [h2]
    linarith
  have hb_le_a_same : ∀ k : ℕ, b k ≤ a k := by
    intro k
    dsimp [a, b]
    have hlt : Real.log (((k + 1 : ℕ) : ℝ)) ≤ Real.log (((k + 2 : ℕ) : ℝ)) :=
      Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (show k + 1 ≤ k + 2 by omega))
    linarith
  have hb_le_a_all : ∀ j k : ℕ, b j ≤ a k := by
    intro j k
    by_cases hjk : j ≤ k
    · exact (hb_mono hjk).trans (hb_le_a_same k)
    · exact (hb_le_a_same j).trans (ha_anti (by omega))
  have hb0_nn : 0 ≤ b 0 := by
    dsimp [b, harmonicRealP52]
    have h1 : Finset.Icc 1 1 = {1} := rfl
    rw [h1, Finset.sum_singleton]
    have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
      have hexp := Real.add_one_le_exp (1 : ℝ)
      have hlog := Real.log_le_log (by norm_num) hexp
      rw [Real.log_exp] at hlog
      norm_num at hlog
      exact hlog
    norm_num; exact hlog2
  have ha0_eq : a 0 = 1 := by
    dsimp [a, harmonicRealP52]
    have h1 : Finset.Icc 1 1 = {1} := rfl
    rw [h1, Finset.sum_singleton]; simp
  have hbdd : BddBelow (Set.range a) := by
    refine ⟨b 0, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact hb_le_a_all 0 k
  set γ₀ : ℝ := ⨅ k : ℕ, a k
  have hγ_lo : ∀ j : ℕ, b j ≤ γ₀ := fun j => le_ciInf (fun k => hb_le_a_all j k)
  have hγ_hi : ∀ k : ℕ, γ₀ ≤ a k := fun k => ciInf_le hbdd k
  refine ⟨γ₀, hb0_nn.trans (hγ_lo 0), (hγ_hi 0).trans_eq ha0_eq, ?_⟩
  intro M hM
  refine ⟨?_, ?_⟩
  · have hlo := hγ_lo (M - 1)
    dsimp [b] at hlo
    rwa [Nat.sub_add_cancel hM, show M - 1 + 2 = M + 1 by omega] at hlo
  · have hhi := hγ_hi (M - 1)
    dsimp [a] at hhi
    rwa [Nat.sub_add_cancel hM] at hhi

private lemma sum_Icc_moebius_div_mul_harmonicRealP52 {N : ℕ} (hN : 1 ≤ N) :
    (∑ d ∈ Finset.Icc 1 N,
      ((ArithmeticFunction.moebius d : ℝ) / (d : ℝ)) * harmonicRealP52 (N / d)) = 1 := by
  unfold harmonicRealP52
  have hrew : ∀ d ∈ Finset.Icc 1 N,
      ((ArithmeticFunction.moebius d : ℝ) / (d : ℝ)) *
        (∑ k ∈ Finset.Icc 1 (N / d), (1 : ℝ) / (k : ℝ)) =
        ∑ m ∈ (Finset.Icc 1 N).filter (fun m => d ∣ m),
          (ArithmeticFunction.moebius d : ℝ) / (m : ℝ) := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
    rw [Finset.mul_sum]
    have hbij : (Finset.Icc 1 (N / d)).image (fun k => d * k) =
        (Finset.Icc 1 N).filter (fun m => d ∣ m) := by
      ext m
      simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_filter]
      constructor
      · rintro ⟨k, ⟨hk1, hkhi⟩, rfl⟩
        refine ⟨⟨Nat.mul_pos hd1 hk1, ?_⟩, dvd_mul_right d k⟩
        calc d * k ≤ d * (N / d) := Nat.mul_le_mul_left d hkhi
          _ ≤ N := Nat.mul_div_le N d
      · rintro ⟨⟨hm1, hmN⟩, ⟨k, rfl⟩⟩
        have hk1 : 1 ≤ k := by
          by_contra hk0
          have : k = 0 := by omega
          subst this; simp at hm1
        exact ⟨k, ⟨hk1, (Nat.le_div_iff_mul_le hd1).mpr (by rwa [mul_comm])⟩, rfl⟩
    rw [← hbij, Finset.sum_image (fun k₁ _ k₂ _ h => Nat.eq_of_mul_eq_mul_left hd1 h)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Nat.cast_mul]
    ring
  rw [Finset.sum_congr rfl hrew]
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  have hinner : ∀ m ∈ Finset.Icc 1 N,
      (∑ d ∈ Finset.Icc 1 N, if d ∣ m then (ArithmeticFunction.moebius d : ℝ) / (m : ℝ) else 0) =
        if m = 1 then 1 else 0 := by
    intro m hm
    rcases Finset.mem_Icc.mp hm with ⟨hm1, hmN⟩
    rw [← Finset.sum_filter, ← Finset.sum_div]
    have hdiv : (Finset.Icc 1 N).filter (fun d => d ∣ m) = m.divisors := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨_, hdvd⟩; exact ⟨hdvd, by omega⟩
      · rintro ⟨hdvd, _⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hdvd hm1, (Nat.le_of_dvd hm1 hdvd).trans hmN⟩, hdvd⟩
    rw [hdiv, sum_divisors_moebius_real hm1]
    split_ifs with hm_eq1
    · subst hm_eq1; simp
    · simp
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
  have h1 : (Finset.Icc 1 N).filter (fun m => m = 1) = {1} := by
    ext m; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]; omega
  rw [h1, Finset.sum_singleton]

/-- **Elementary Uniform Bound `|goldstonYildirimSum X| ≤ 4` for All `X : ℝ`**:
Avoids the unbounded-coefficient (`|a_d| = O(log d)`) hypothesis gap in Murty–Vatwani (2017, p. 650). -/
theorem abs_goldstonYildirimSum_le_four (X : ℝ) :
    |goldstonYildirimSum X| ≤ 4 := by
  unfold goldstonYildirimSum
  by_cases hX1 : X < 1
  · rw [ite_true_p52 hX1, abs_zero]; norm_num
  · rw [ite_false_p52 hX1]
    have h1_le_X : 1 ≤ X := not_lt.mp hX1
    have hX_pos : 0 < X := lt_of_lt_of_le zero_lt_one h1_le_X
    set N := ⌊X⌋₊
    have hN1 : 1 ≤ N := Nat.floor_pos.mpr h1_le_X
    have hN_le_X : (N : ℝ) ≤ X := Nat.floor_le hX_pos.le
    have hX_lt_N1 : X < ((N + 1 : ℕ) : ℝ) := by
      simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one X
    rcases exists_harmonicRealP52_gamma_bracket with ⟨γ₀, hγ_nn, hγ_le1, hbr⟩
    have hid :
        1 - (∑ d ∈ Finset.Icc 1 N,
            ((ArithmeticFunction.moebius d : ℝ) / (d : ℝ)) * Real.log (X / (d : ℝ))) -
          γ₀ * moebiusReciprocalSum N =
        ∑ d ∈ Finset.Icc 1 N,
          ((ArithmeticFunction.moebius d : ℝ) / (d : ℝ)) *
            ((harmonicRealP52 (N / d) - Real.log (X / (d : ℝ))) - γ₀) := by
      rw [← sum_Icc_moebius_div_mul_harmonicRealP52 hN1]
      unfold moebiusReciprocalSum
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      ring
    have hrem :
        |∑ d ∈ Finset.Icc 1 N,
          ((ArithmeticFunction.moebius d : ℝ) / (d : ℝ)) *
            ((harmonicRealP52 (N / d) - Real.log (X / (d : ℝ))) - γ₀)| ≤ 2 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ d ∈ Finset.Icc 1 N,
            |((ArithmeticFunction.moebius d : ℝ) / (d : ℝ)) *
              ((harmonicRealP52 (N / d) - Real.log (X / (d : ℝ))) - γ₀)|
          ≤ ∑ _d ∈ Finset.Icc 1 N, (2 / X) := by
            refine Finset.sum_le_sum fun d hd => ?_
            rcases Finset.mem_Icc.mp hd with ⟨hd1, hdN⟩
            have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
            set M := N / d
            have hM1 : 1 ≤ M := Nat.div_pos hdN hd1
            have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
            have hM_le_Xd : (M : ℝ) ≤ X / (d : ℝ) := by
              rw [le_div_iff₀ hd_pos]
              have hmul : M * d ≤ N := Nat.div_mul_le_self N d
              exact (show (M : ℝ) * (d : ℝ) ≤ (N : ℝ) by exact_mod_cast hmul).trans hN_le_X
            have hXd_le_M1 : X / (d : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by
              rw [div_le_iff₀ hd_pos]
              have hlt_nat : N < d * (M + 1) := Nat.lt_mul_div_succ N hd1
              have hle_nat : N + 1 ≤ (M + 1) * d := by rw [mul_comm]; omega
              exact hX_lt_N1.le.trans (by exact_mod_cast hle_nat)
            have hlog_lo : Real.log (M : ℝ) ≤ Real.log (X / (d : ℝ)) :=
              Real.log_le_log hM_pos hM_le_Xd
            have hlog_hi : Real.log (X / (d : ℝ)) ≤ Real.log (((M + 1 : ℕ) : ℝ)) :=
              Real.log_le_log (div_pos hX_pos hd_pos) hXd_le_M1
            rcases hbr M hM1 with ⟨hb_γ, hγ_a⟩
            have hw_gap : Real.log (((M + 1 : ℕ) : ℝ)) - Real.log (M : ℝ) ≤ 1 / (M : ℝ) :=
              (log_succ_sub_log_bounds hM1).2
            have hdiff_abs : |(harmonicRealP52 M - Real.log (X / (d : ℝ))) - γ₀| ≤ 1 / (M : ℝ) := by
              rw [abs_le]
              constructor <;> linarith
            have h1M_le : 1 / (M : ℝ) ≤ 2 * (d : ℝ) / X := by
              rw [div_le_div_iff₀ hM_pos hX_pos, one_mul]
              have hXd : X ≤ ((M + 1 : ℕ) : ℝ) * (d : ℝ) :=
                (div_le_iff₀ hd_pos).mp hXd_le_M1
              have hM1_2M : ((M + 1 : ℕ) : ℝ) ≤ 2 * (M : ℝ) := by
                have : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM1
                push_cast; linarith
              calc X ≤ ((M + 1 : ℕ) : ℝ) * (d : ℝ) := hXd
                _ ≤ (2 * (M : ℝ)) * (d : ℝ) := mul_le_mul_of_nonneg_right hM1_2M hd_pos.le
                _ = 2 * (d : ℝ) * (M : ℝ) := by ring
            rw [abs_mul, abs_div, abs_of_nonneg hd_pos.le]
            calc (|(ArithmeticFunction.moebius d : ℝ)| / (d : ℝ)) *
                  |(harmonicRealP52 M - Real.log (X / (d : ℝ))) - γ₀|
                ≤ (1 / (d : ℝ)) * (2 * (d : ℝ) / X) := by
                  refine mul_le_mul
                    (div_le_div_of_nonneg_right (abs_moebius_real_le_one d) hd_pos.le)
                    (hdiff_abs.trans h1M_le) (abs_nonneg _) (by positivity)
              _ = 2 / X := by field_simp [hd_pos.ne']
        _ = (N : ℝ) * (2 / X) := by
            rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
        _ ≤ 2 := by
            rw [mul_div_assoc', div_le_iff₀ hX_pos]
            linarith only [hN_le_X]
    rw [← hid] at hrem
    have hγG : |γ₀ * moebiusReciprocalSum N| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg hγ_nn]
      exact (mul_le_of_le_one_left (abs_nonneg _) hγ_le1).trans
        (abs_moebiusReciprocalSum_le_one N)
    have htri := abs_le.mp hrem
    have hγG' := abs_le.mp hγG
    rw [abs_le]
    constructor <;> linarith

private lemma goldstonYildirimSum_sub_on_unit_interval
    {M : ℕ} (hM : 1 ≤ M) {X : ℝ} (hlo : (M : ℝ) ≤ X) (hhi : X ≤ ((M + 1 : ℕ) : ℝ)) :
    goldstonYildirimSum X - goldstonYildirimSum (M : ℝ) =
      (Real.log X - Real.log (M : ℝ)) * moebiusReciprocalSum M := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hX_ge1 : (1 : ℝ) ≤ X := (Nat.one_le_cast.mpr hM).trans hlo
  have hX_pos : (0 : ℝ) < X := lt_of_lt_of_le zero_lt_one hX_ge1
  have hM_ge1 : ¬ (M : ℝ) < 1 := not_lt.mpr (Nat.one_le_cast.mpr hM)
  have hX_not_lt1 : ¬ X < 1 := not_lt.mpr hX_ge1
  unfold goldstonYildirimSum
  rw [ite_false_p52 hX_not_lt1, ite_false_p52 hM_ge1, Nat.floor_natCast]
  rcases eq_or_lt_of_le hhi with rfl | hlt
  · rw [Nat.floor_natCast]
    have hsp : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
      ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsp, Finset.sum_insert (by simp)]
    have htop_zero :
        ((ArithmeticFunction.moebius (M + 1) : ℝ) / (((M + 1 : ℕ) : ℝ))) *
          Real.log (((M + 1 : ℕ) : ℝ) / (((M + 1 : ℕ) : ℝ))) = 0 := by
      have hne : (((M + 1 : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [div_self hne, Real.log_one, mul_zero]
    rw [htop_zero, zero_add, ← Finset.sum_sub_distrib]
    unfold moebiusReciprocalSum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hd).1
    have h1_pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [Real.log_div h1_pos.ne' hd_pos.ne', Real.log_div hM_pos.ne' hd_pos.ne']
    ring
  · have hlt' : X < (M : ℝ) + 1 := by simpa [Nat.cast_add, Nat.cast_one] using hlt
    have hfl : ⌊X⌋₊ = M := (Nat.floor_eq_iff hX_pos.le).mpr ⟨hlo, hlt'⟩
    rw [hfl, ← Finset.sum_sub_distrib]
    unfold moebiusReciprocalSum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hd).1
    rw [Real.log_div hX_pos.ne' hd_pos.ne', Real.log_div hM_pos.ne' hd_pos.ne']
    ring

/-- **Exact `1`-Lipschitz Continuity of `goldstonYildirimSum` in Logarithmic Coordinates**:
For all `1 ≤ X ≤ Y`, `|goldstonYildirimSum Y - goldstonYildirimSum X| ≤ log Y - log X`. -/
theorem abs_goldstonYildirimSum_sub_le_log_sub {X Y : ℝ} (hX1 : 1 ≤ X) (hXY : X ≤ Y) :
    |goldstonYildirimSum Y - goldstonYildirimSum X| ≤ Real.log Y - Real.log X := by
  have hX_pos : 0 < X := lt_of_lt_of_le zero_lt_one hX1
  have hY_pos : 0 < Y := lt_of_lt_of_le hX_pos hXY
  set N₁ := ⌊X⌋₊
  set N₂ := ⌊Y⌋₊
  have hN₁_pos : 1 ≤ N₁ := Nat.floor_pos.mpr hX1
  have hN₁_le_N₂ : N₁ ≤ N₂ := Nat.floor_mono hXY
  have hN₁_X : (N₁ : ℝ) ≤ X := Nat.floor_le hX_pos.le
  have hX_N₁1 : X ≤ ((N₁ + 1 : ℕ) : ℝ) := by
    simpa [Nat.cast_add, Nat.cast_one] using (Nat.lt_floor_add_one X).le
  have hN₂_Y : (N₂ : ℝ) ≤ Y := Nat.floor_le hY_pos.le
  have hY_N₂1 : Y ≤ ((N₂ + 1 : ℕ) : ℝ) := by
    simpa [Nat.cast_add, Nat.cast_one] using (Nat.lt_floor_add_one Y).le
  rcases eq_or_lt_of_le hN₁_le_N₂ with heq | hlt
  · have hY_N₁1 : Y ≤ ((N₁ + 1 : ℕ) : ℝ) := by simpa [heq] using hY_N₂1
    have hdiff : goldstonYildirimSum Y - goldstonYildirimSum X =
        (Real.log Y - Real.log X) * moebiusReciprocalSum N₁ := by
      have h1 := goldstonYildirimSum_sub_on_unit_interval (M := N₁) (X := Y)
        hN₁_pos (hN₁_X.trans hXY) hY_N₁1
      have h2 := goldstonYildirimSum_sub_on_unit_interval (M := N₁) (X := X)
        hN₁_pos hN₁_X hX_N₁1
      linarith
    rw [hdiff, abs_mul, abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hX_pos hXY))]
    exact mul_le_of_le_one_right (sub_nonneg.mpr (Real.log_le_log hX_pos hXY))
      (abs_moebiusReciprocalSum_le_one N₁)
  · have htel_S : ∀ K : ℕ, N₁ + 1 ≤ K →
        goldstonYildirimSum (K : ℝ) - goldstonYildirimSum ((N₁ + 1 : ℕ) : ℝ) =
          ∑ m ∈ Finset.Ico (N₁ + 1) K,
            (goldstonYildirimSum (((m + 1 : ℕ) : ℝ)) - goldstonYildirimSum (m : ℝ)) := by
      intro K hK
      induction K, hK using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        rw [Finset.sum_Ico_succ_top hk, ← ih]
        ring
    have htel_log : ∀ K : ℕ, N₁ + 1 ≤ K →
        Real.log (K : ℝ) - Real.log (((N₁ + 1 : ℕ) : ℝ)) =
          ∑ m ∈ Finset.Ico (N₁ + 1) K,
            (Real.log (((m + 1 : ℕ) : ℝ)) - Real.log (m : ℝ)) := by
      intro K hK
      induction K, hK using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        rw [Finset.sum_Ico_succ_top hk, ← ih]
        ring
    have hN11_le : N₁ + 1 ≤ N₂ := hlt
    have hdecomp :
        goldstonYildirimSum Y - goldstonYildirimSum X =
          (goldstonYildirimSum (((N₁ + 1 : ℕ) : ℝ)) - goldstonYildirimSum X) +
          (goldstonYildirimSum (N₂ : ℝ) - goldstonYildirimSum (((N₁ + 1 : ℕ) : ℝ))) +
          (goldstonYildirimSum Y - goldstonYildirimSum (N₂ : ℝ)) := by ring
    have hleft :
        |goldstonYildirimSum (((N₁ + 1 : ℕ) : ℝ)) - goldstonYildirimSum X| ≤
          Real.log (((N₁ + 1 : ℕ) : ℝ)) - Real.log X := by
      have h1 := goldstonYildirimSum_sub_on_unit_interval (M := N₁) (X := ((N₁ + 1 : ℕ) : ℝ))
        hN₁_pos (by exact_mod_cast (Nat.le_succ N₁)) (le_refl _)
      have h2 := goldstonYildirimSum_sub_on_unit_interval (M := N₁) (X := X)
        hN₁_pos hN₁_X hX_N₁1
      have hd : goldstonYildirimSum (((N₁ + 1 : ℕ) : ℝ)) - goldstonYildirimSum X =
          (Real.log (((N₁ + 1 : ℕ) : ℝ)) - Real.log X) * moebiusReciprocalSum N₁ := by linarith
      have hnn : 0 ≤ Real.log (((N₁ + 1 : ℕ) : ℝ)) - Real.log X :=
        sub_nonneg.mpr (Real.log_le_log hX_pos hX_N₁1)
      rw [hd, abs_mul, abs_of_nonneg hnn]
      exact mul_le_of_le_one_right hnn (abs_moebiusReciprocalSum_le_one N₁)
    have hmid :
        |goldstonYildirimSum (N₂ : ℝ) - goldstonYildirimSum (((N₁ + 1 : ℕ) : ℝ))| ≤
          Real.log (N₂ : ℝ) - Real.log (((N₁ + 1 : ℕ) : ℝ)) := by
      rw [htel_S N₂ hN11_le, htel_log N₂ hN11_le]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm => ?_)
      have hm1 : 1 ≤ m := by have := (Finset.mem_Ico.mp hm).1; omega
      have h1 := goldstonYildirimSum_sub_on_unit_interval (M := m) (X := ((m + 1 : ℕ) : ℝ))
        hm1 (by exact_mod_cast (Nat.le_succ m)) (le_refl _)
      have hnn : 0 ≤ Real.log (((m + 1 : ℕ) : ℝ)) - Real.log (m : ℝ) :=
        sub_nonneg.mpr (Real.log_le_log (Nat.cast_pos.mpr hm1)
          (by exact_mod_cast (Nat.le_succ m)))
      rw [h1, abs_mul, abs_of_nonneg hnn]
      exact mul_le_of_le_one_right hnn (abs_moebiusReciprocalSum_le_one m)
    have hright :
        |goldstonYildirimSum Y - goldstonYildirimSum (N₂ : ℝ)| ≤
          Real.log Y - Real.log (N₂ : ℝ) := by
      have hN₂_pos : 1 ≤ N₂ := by omega
      have h1 := goldstonYildirimSum_sub_on_unit_interval (M := N₂) (X := Y)
        hN₂_pos hN₂_Y hY_N₂1
      have hnn : 0 ≤ Real.log Y - Real.log (N₂ : ℝ) :=
        sub_nonneg.mpr (Real.log_le_log (Nat.cast_pos.mpr hN₂_pos) hN₂_Y)
      rw [h1, abs_mul, abs_of_nonneg hnn]
      exact mul_le_of_le_one_right hnn (abs_moebiusReciprocalSum_le_one N₂)
    rw [hdecomp]
    calc |(goldstonYildirimSum (((N₁ + 1 : ℕ) : ℝ)) - goldstonYildirimSum X) +
            (goldstonYildirimSum (N₂ : ℝ) - goldstonYildirimSum (((N₁ + 1 : ℕ) : ℝ))) +
            (goldstonYildirimSum Y - goldstonYildirimSum (N₂ : ℝ))|
        ≤ |goldstonYildirimSum (((N₁ + 1 : ℕ) : ℝ)) - goldstonYildirimSum X| +
            |goldstonYildirimSum (N₂ : ℝ) - goldstonYildirimSum (((N₁ + 1 : ℕ) : ℝ))| +
            |goldstonYildirimSum Y - goldstonYildirimSum (N₂ : ℝ)| := by
          refine (abs_add_le _ _).trans ?_
          exact add_le_add (abs_add_le _ _) (le_refl _)
      _ ≤ (Real.log (((N₁ + 1 : ℕ) : ℝ)) - Real.log X) +
            (Real.log (N₂ : ℝ) - Real.log (((N₁ + 1 : ℕ) : ℝ))) +
            (Real.log Y - Real.log (N₂ : ℝ)) :=
          add_le_add (add_le_add hleft hmid) hright
      _ = Real.log Y - Real.log X := by ring

private noncomputable def goldstonYildirimError (t : ℝ) : ℝ :=
  if t < 0 then 0 else goldstonYildirimSum (Real.exp t) - 1

private noncomputable def goldstonYildirimTrunc (D : ℕ) (t : ℝ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 D,
    ((ArithmeticFunction.moebius d : ℝ) / (d : ℝ)) * max 0 (t - Real.log (d : ℝ))

private noncomputable def goldstonYildirimTruncError (D : ℕ) (t : ℝ) : ℝ :=
  if t < 0 then 0 else goldstonYildirimTrunc D t - 1

private lemma goldstonYildirimTrunc_eq_of_exp_le {D : ℕ} {t : ℝ}
    (ht : 0 ≤ t) (hD : ⌊Real.exp t⌋₊ ≤ D) :
    goldstonYildirimTrunc D t = goldstonYildirimSum (Real.exp t) := by
  have hexp_ge1 : (1 : ℝ) ≤ Real.exp t := Real.one_le_exp ht
  have hexp_not_lt1 : ¬ Real.exp t < 1 := not_lt.mpr hexp_ge1
  unfold goldstonYildirimTrunc goldstonYildirimSum
  rw [ite_false_p52 hexp_not_lt1]
  have hsub : Finset.Icc 1 ⌊Real.exp t⌋₊ ⊆ Finset.Icc 1 D :=
    Finset.Icc_subset_Icc_right hD
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun d hd => ?_
    rcases Finset.mem_Icc.mp hd with ⟨hd1, hdfl⟩
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
    have hd_le_exp : (d : ℝ) ≤ Real.exp t := (Nat.le_floor_iff (Real.exp_pos t).le).mp hdfl
    have hlog_le : Real.log (d : ℝ) ≤ t := (Real.log_le_iff_le_exp hd_pos).mpr hd_le_exp
    rw [max_eq_right (sub_nonneg.mpr hlog_le),
      Real.log_div (Real.exp_pos t).ne' hd_pos.ne', Real.log_exp]
  · intro d hdD hnot
    rcases Finset.mem_Icc.mp hdD with ⟨hd1, _⟩
    have hd_gt : ⌊Real.exp t⌋₊ < d := by
      rw [Finset.mem_Icc] at hnot; omega
    have hexp_lt : Real.exp t < (d : ℝ) := Nat.lt_of_floor_lt hd_gt
    have ht_lt : t < Real.log (d : ℝ) :=
      (Real.lt_log_iff_exp_lt (Nat.cast_pos.mpr hd1)).mpr hexp_lt
    rw [max_eq_left (by linarith : t - Real.log (d : ℝ) ≤ 0), mul_zero]

private lemma abs_goldstonYildirimTrunc_le {D : ℕ} (hD : 1 ≤ D) {t : ℝ} (ht : 0 ≤ t) :
    |goldstonYildirimTrunc D t| ≤ t + 4 := by
  by_cases hle : t ≤ Real.log (D : ℝ)
  · have hexp_le : Real.exp t ≤ (D : ℝ) := by
      have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
      exact (Real.le_log_iff_exp_le hD_pos).mp hle
    have hfl_le : ⌊Real.exp t⌋₊ ≤ D := by
      have : (⌊Real.exp t⌋₊ : ℝ) ≤ (D : ℝ) := (Nat.floor_le (Real.exp_pos t).le).trans hexp_le
      exact_mod_cast this
    rw [goldstonYildirimTrunc_eq_of_exp_le ht hfl_le]
    have h4 := abs_goldstonYildirimSum_le_four (Real.exp t)
    linarith
  · have hgt : Real.log (D : ℝ) < t := not_le.mp hle
    have hD_ge1 : (1 : ℝ) ≤ (D : ℝ) := Nat.one_le_cast.mpr hD
    have hlogD_nn : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg hD_ge1
    have hD_not_lt1 : ¬ (D : ℝ) < 1 := not_lt.mpr hD_ge1
    have hlin : goldstonYildirimTrunc D t =
        (t - Real.log (D : ℝ)) * moebiusReciprocalSum D + goldstonYildirimSum (D : ℝ) := by
      unfold goldstonYildirimTrunc moebiusReciprocalSum goldstonYildirimSum
      rw [ite_false_p52 hD_not_lt1, Nat.floor_natCast, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d hd => ?_
      rcases Finset.mem_Icc.mp hd with ⟨hd1, hdD⟩
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
      have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
      have hlogd_le : Real.log (d : ℝ) ≤ Real.log (D : ℝ) :=
        Real.log_le_log hd_pos (Nat.cast_le.mpr hdD)
      rw [max_eq_right (by linarith : 0 ≤ t - Real.log (d : ℝ)),
        Real.log_div hD_pos.ne' hd_pos.ne']
      ring
    rw [hlin]
    have h1 : |(t - Real.log (D : ℝ)) * moebiusReciprocalSum D| ≤ t - Real.log (D : ℝ) := by
      rw [abs_mul, abs_of_nonneg (by linarith)]
      exact mul_le_of_le_one_right (by linarith) (abs_moebiusReciprocalSum_le_one D)
    have h2 := abs_goldstonYildirimSum_le_four (D : ℝ)
    calc |(t - Real.log (D : ℝ)) * moebiusReciprocalSum D + goldstonYildirimSum (D : ℝ)|
        ≤ |(t - Real.log (D : ℝ)) * moebiusReciprocalSum D| + |goldstonYildirimSum (D : ℝ)| :=
          abs_add_le _ _
      _ ≤ (t - Real.log (D : ℝ)) + 4 := add_le_add h1 h2
      _ ≤ t + 4 := by linarith

private lemma integrable_exp_neg_mul_linear {σ : ℝ} (hσ : 0 < σ) (a C₀ C₁ : ℝ) :
    IntegrableOn (fun t : ℝ => Real.exp (-σ * t) * (C₀ * (t - a) + C₁)) (Set.Ioi a) volume := by
  set τ : ℝ := σ / 2
  have hτ : 0 < τ := half_pos hσ
  have hexp_int : IntegrableOn (fun t : ℝ => Real.exp (-τ * t)) (Set.Ioi a) volume := by
    have hc := (integrableOn_exp_mul_complex_Ioi (a := -(τ : ℂ)) (by simp [τ]; linarith) a).norm
    have hfun : (fun t : ℝ => ‖Complex.exp (-(τ : ℂ) * (t : ℂ))‖) =
        (fun t : ℝ => Real.exp (-τ * t)) := by
      ext t
      rw [Complex.norm_exp]
      congr 1
      simp
    rwa [hfun] at hc
  set M : ℝ := (|C₀| / τ + |C₁|) * Real.exp (-τ * a)
  have hmeas : Measurable (fun t : ℝ => Real.exp (-σ * t) * (C₀ * (t - a) + C₁)) := by fun_prop
  refine (hexp_int.const_mul M).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hta : 0 ≤ t - a := sub_nonneg.mpr (Set.mem_Ioi.mp ht).le
  have hlin_exp : t - a ≤ (1 / τ) * Real.exp (τ * (t - a)) := by
    have h1 := Real.add_one_le_exp (τ * (t - a))
    have h2 : (t - a) * τ ≤ Real.exp (τ * (t - a)) := by linarith
    rw [one_div_mul_eq_div, le_div_iff₀ hτ]
    exact h2
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have habs_lin : |C₀ * (t - a) + C₁| ≤ (|C₀| / τ + |C₁|) * Real.exp (τ * (t - a)) := by
    have h1 : |C₀ * (t - a) + C₁| ≤ |C₀| * (t - a) + |C₁| := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg hta]
    have hge1 : (1 : ℝ) ≤ Real.exp (τ * (t - a)) := Real.one_le_exp (mul_nonneg hτ.le hta)
    calc |C₀ * (t - a) + C₁|
        ≤ |C₀| * (t - a) + |C₁| := h1
      _ ≤ |C₀| * ((1 / τ) * Real.exp (τ * (t - a))) + |C₁| * Real.exp (τ * (t - a)) :=
          add_le_add (mul_le_mul_of_nonneg_left hlin_exp (abs_nonneg _))
            (le_mul_of_one_le_right (abs_nonneg _) hge1)
      _ = (|C₀| / τ + |C₁|) * Real.exp (τ * (t - a)) := by ring
  calc Real.exp (-σ * t) * |C₀ * (t - a) + C₁|
      ≤ Real.exp (-σ * t) * ((|C₀| / τ + |C₁|) * Real.exp (τ * (t - a))) :=
        mul_le_mul_of_nonneg_left habs_lin (Real.exp_pos _).le
    _ = M * Real.exp (-τ * t) := by
        dsimp [M, τ]
        have hexp_eq :
            Real.exp (-σ * t) * Real.exp ((σ / 2) * (t - a)) =
              Real.exp (-(σ / 2) * a) * Real.exp (-(σ / 2) * t) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        calc Real.exp (-σ * t) * ((|C₀| / (σ / 2) + |C₁|) * Real.exp ((σ / 2) * (t - a)))
            = (|C₀| / (σ / 2) + |C₁|) * (Real.exp (-σ * t) * Real.exp ((σ / 2) * (t - a))) := by
              ring
          _ = (|C₀| / (σ / 2) + |C₁|) *
                (Real.exp (-(σ / 2) * a) * Real.exp (-(σ / 2) * t)) := by rw [hexp_eq]
          _ = ((|C₀| / (σ / 2) + |C₁|) * Real.exp (-(σ / 2) * a)) *
                Real.exp (-(σ / 2) * t) := by ring

private lemma integral_ray_hinge_complex {s : ℂ} (hs : 0 < s.re) (a : ℝ) :
    (∫ t : ℝ, Complex.exp (-s * (t : ℂ)) * (((max 0 (t - a) : ℝ) : ℂ))) =
      Complex.exp (-s * (a : ℂ)) / s ^ 2 := by
  have hs_ne : s ≠ 0 := by intro h; subst h; simp at hs
  have hs2_ne : s ^ 2 ≠ 0 := pow_ne_zero 2 hs_ne
  have hind :
      (fun t : ℝ => Complex.exp (-s * (t : ℂ)) * (((max 0 (t - a) : ℝ) : ℂ))) =
        (Set.Ici a).indicator (fun t : ℝ => Complex.exp (-s * (t : ℂ)) * (((t - a : ℝ) : ℂ))) := by
    ext t
    by_cases hta : a ≤ t
    · rw [Set.indicator_of_mem (Set.mem_Ici.mpr hta), max_eq_right (sub_nonneg.mpr hta)]
    · have hlt : t - a ≤ 0 := by linarith
      rw [Set.indicator_of_notMem (by simpa using hta), max_eq_left hlt,
        Complex.ofReal_zero, mul_zero]
  rw [hind, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
  let F : ℝ → ℂ := fun t =>
    -((((t - a : ℝ) : ℂ) / s + 1 / s ^ 2) * Complex.exp (-s * (t : ℂ)))
  let F' : ℝ → ℂ := fun t => Complex.exp (-s * (t : ℂ)) * (((t - a : ℝ) : ℂ))
  have hcont : Continuous F := by
    dsimp [F]; fun_prop
  have hderiv : ∀ x ∈ Set.Ioi a, HasDerivAt F (F' x) x := by
    intro x _
    have hd_cast : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) x := by
      simpa using (hasDerivAt_id x).ofReal_comp
    have hd_sub : HasDerivAt (fun t : ℝ => ((t - a : ℝ) : ℂ)) (1 : ℂ) x := by
      have hfun : (fun t : ℝ => ((t - a : ℝ) : ℂ)) = (fun t : ℝ => (t : ℂ) - (a : ℂ)) := by
        ext t; push_cast; rfl
      rw [hfun]; exact hd_cast.sub_const (a : ℂ)
    have hd_poly : HasDerivAt (fun t : ℝ => ((t - a : ℝ) : ℂ) / s + 1 / s ^ 2) (1 / s) x :=
      (hd_sub.div_const s).add_const (1 / s ^ 2)
    have hd_exp : HasDerivAt (fun t : ℝ => Complex.exp (-s * (t : ℂ)))
        (Complex.exp (-s * (x : ℂ)) * (-s)) x := by
      have hlin : HasDerivAt (fun t : ℝ => -s * (t : ℂ)) (-s) x := by
        simpa using hd_cast.const_mul (-s)
      exact hlin.cexp
    have hmul := (hd_poly.mul hd_exp).neg
    refine hmul.congr_deriv ?_
    dsimp [F']
    field_simp [hs_ne, hs2_ne]
    ring
  have hint : IntegrableOn F' (Set.Ioi a) volume := by
    have hreal := integrable_exp_neg_mul_linear hs a 1 0
    have hmeas : Measurable F' := by dsimp [F']; fun_prop
    refine hreal.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hta : 0 ≤ t - a := sub_nonneg.mpr (Set.mem_Ioi.mp ht).le
    dsimp [F']
    rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hta]
    have hre : (-s * (t : ℂ)).re = -s.re * t := by simp
    rw [hre]; linarith
  have htend : Tendsto F atTop (𝓝 (0 : ℂ)) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    set τ : ℝ := s.re / 2
    have hτ : 0 < τ := half_pos hs
    have hns_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs_ne
    set C_dom : ℝ := ((1 / ‖s‖) / τ + 1 / ‖s‖ ^ 2) * Real.exp (-τ * a)
    have hzero : Tendsto (fun t : ℝ => C_dom * Real.exp (-τ * t)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => -τ * t) atTop atBot :=
        Tendsto.neg_mul_atTop (by linarith : -τ < 0) tendsto_const_nhds tendsto_id
      simpa using (Real.tendsto_exp_atBot.comp h1).const_mul C_dom
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hzero
    filter_upwards [eventually_ge_atTop a] with t hta
    have hsub_nn : 0 ≤ t - a := sub_nonneg.mpr hta
    have hlin_exp : t - a ≤ (1 / τ) * Real.exp (τ * (t - a)) := by
      have h1 := Real.add_one_le_exp (τ * (t - a))
      have h2 : (t - a) * τ ≤ Real.exp (τ * (t - a)) := by linarith
      rw [one_div_mul_eq_div, le_div_iff₀ hτ]
      exact h2
    have hge1 : (1 : ℝ) ≤ Real.exp (τ * (t - a)) := Real.one_le_exp (mul_nonneg hτ.le hsub_nn)
    dsimp [F]
    rw [norm_neg, norm_mul, Complex.norm_exp]
    have hre : (-s * (t : ℂ)).re = -s.re * t := by simp
    rw [hre]
    have hpoly : ‖((t - a : ℝ) : ℂ) / s + 1 / s ^ 2‖ ≤
        ((1 / ‖s‖) / τ + 1 / ‖s‖ ^ 2) * Real.exp (τ * (t - a)) := by
      have h1 : ‖((t - a : ℝ) : ℂ) / s + 1 / s ^ 2‖ ≤ (t - a) / ‖s‖ + 1 / ‖s‖ ^ 2 := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_div, norm_div, norm_one, norm_pow, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg hsub_nn]
      have h1' : (t - a) / ‖s‖ + 1 / ‖s‖ ^ 2 = (1 / ‖s‖) * (t - a) + (1 / ‖s‖ ^ 2) * 1 := by ring
      calc ‖((t - a : ℝ) : ℂ) / s + 1 / s ^ 2‖
          ≤ (1 / ‖s‖) * (t - a) + (1 / ‖s‖ ^ 2) * 1 := h1.trans_eq h1'
        _ ≤ (1 / ‖s‖) * ((1 / τ) * Real.exp (τ * (t - a))) +
              (1 / ‖s‖ ^ 2) * Real.exp (τ * (t - a)) :=
            add_le_add (mul_le_mul_of_nonneg_left hlin_exp (by positivity))
              (mul_le_mul_of_nonneg_left hge1 (by positivity))
        _ = ((1 / ‖s‖) / τ + 1 / ‖s‖ ^ 2) * Real.exp (τ * (t - a)) := by ring
    calc ‖((t - a : ℝ) : ℂ) / s + 1 / s ^ 2‖ * Real.exp (-s.re * t)
        ≤ (((1 / ‖s‖) / τ + 1 / ‖s‖ ^ 2) * Real.exp (τ * (t - a))) * Real.exp (-s.re * t) :=
          mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
      _ = C_dom * Real.exp (-τ * t) := by
          dsimp [C_dom, τ]
          have hexp_eq :
              Real.exp ((s.re / 2) * (t - a)) * Real.exp (-s.re * t) =
                Real.exp (-(s.re / 2) * a) * Real.exp (-(s.re / 2) * t) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          calc (((1 / ‖s‖) / (s.re / 2) + 1 / ‖s‖ ^ 2) * Real.exp ((s.re / 2) * (t - a))) *
                Real.exp (-s.re * t)
              = ((1 / ‖s‖) / (s.re / 2) + 1 / ‖s‖ ^ 2) *
                  (Real.exp ((s.re / 2) * (t - a)) * Real.exp (-s.re * t)) := by ring
            _ = ((1 / ‖s‖) / (s.re / 2) + 1 / ‖s‖ ^ 2) *
                  (Real.exp (-(s.re / 2) * a) * Real.exp (-(s.re / 2) * t)) := by rw [hexp_eq]
            _ = C_dom * Real.exp (-(s.re / 2) * t) := by dsimp [C_dom, τ]; ring
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto
    hcont.continuousAt.continuousWithinAt hderiv hint htend
  rw [hftc]
  dsimp [F]
  simp only [sub_self, Complex.ofReal_zero, zero_div, zero_add]
  ring

private lemma moebius_div_mul_exp_eq_lseries_term {d : ℕ} (hd : 1 ≤ d) (s : ℂ) :
    (((ArithmeticFunction.moebius d : ℝ) / (d : ℝ) : ℝ) : ℂ) *
      Complex.exp (-s * ((Real.log (d : ℝ) : ℂ))) =
      LSeries.term (fun n => (ArithmeticFunction.moebius n : ℂ)) (s + 1) d := by
  have hd_ne0 : d ≠ 0 := by omega
  have hd_pos_r : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hd_ne0_c : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_ne0
  rw [LSeries.term_of_ne_zero hd_ne0, Complex.cpow_def_of_ne_zero hd_ne0_c]
  have hlog : Complex.log (d : ℂ) = (Real.log (d : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log hd_pos_r.le]
  rw [hlog]
  have hexp :
      Complex.exp ((Real.log (d : ℝ) : ℂ) * (s + 1)) =
        (d : ℂ) * Complex.exp (s * (Real.log (d : ℝ) : ℂ)) := by
    rw [mul_add, mul_one, Complex.exp_add, mul_comm (Real.log (d : ℝ) : ℂ) s]
    have hed : Complex.exp (Real.log (d : ℝ) : ℂ) = (d : ℂ) := by
      rw [← Complex.ofReal_exp, Real.exp_log hd_pos_r, Complex.ofReal_natCast]
    rw [hed, mul_comm]
  rw [hexp, Complex.ofReal_div, Complex.ofReal_intCast, Complex.ofReal_natCast]
  have hexp_ne : Complex.exp (s * (Real.log (d : ℝ) : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have hinv : Complex.exp (-s * (Real.log (d : ℝ) : ℂ)) =
      (Complex.exp (s * (Real.log (d : ℝ) : ℂ)))⁻¹ := by
    rw [neg_mul, Complex.exp_neg]
  rw [hinv]
  field_simp [hd_ne0_c, hexp_ne]

private lemma integral_goldstonYildirimTruncError {D : ℕ} (_hD : 1 ≤ D) {s : ℂ} (hs : 0 < s.re) :
    (∫ t : ℝ, Complex.exp (-s * (t : ℂ)) * (goldstonYildirimTruncError D t : ℂ)) =
      (∑ d ∈ Finset.Icc 1 D,
        LSeries.term (fun n => (ArithmeticFunction.moebius n : ℂ)) (s + 1) d) / s ^ 2 -
      1 / s := by
  have hs_ne : s ≠ 0 := by intro h; subst h; simp at hs
  let ray0 : ℝ → ℂ := (Set.Ici (0 : ℝ)).indicator (fun t => Complex.exp (-s * (t : ℂ)))
  let hingeTerm (d : ℕ) : ℝ → ℂ := fun t =>
    (((ArithmeticFunction.moebius d : ℝ) / (d : ℝ) : ℝ) : ℂ) *
      (Complex.exp (-s * (t : ℂ)) * (((max 0 (t - Real.log (d : ℝ)) : ℝ) : ℂ)))
  have hray0_int : Integrable ray0 :=
    IntegrableOn.integrable_indicator
      ((integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr
        (integrableOn_exp_mul_complex_Ioi (a := -s) (by simpa) 0)) measurableSet_Ici
  have hray0_eval : (∫ t : ℝ, ray0 t) = 1 / s := by
    dsimp [ray0]
    rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
      integral_exp_mul_complex_Ioi (a := -s) (by simpa) 0]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq]
  have hhinge_int : ∀ d ∈ Finset.Icc 1 D, Integrable (hingeTerm d) := by
    intro d hd
    set a := Real.log (d : ℝ)
    have hind :
        (fun t : ℝ => Complex.exp (-s * (t : ℂ)) * (((max 0 (t - a) : ℝ) : ℂ))) =
          (Set.Ici a).indicator (fun t : ℝ => Complex.exp (-s * (t : ℂ)) * (((t - a : ℝ) : ℂ))) := by
      ext t
      by_cases hta : a ≤ t
      · rw [Set.indicator_of_mem (Set.mem_Ici.mpr hta), max_eq_right (sub_nonneg.mpr hta)]
      · rw [Set.indicator_of_notMem (by simpa using hta), max_eq_left (by linarith),
          Complex.ofReal_zero, mul_zero]
    have hint_on : IntegrableOn
        (fun t : ℝ => Complex.exp (-s * (t : ℂ)) * (((t - a : ℝ) : ℂ))) (Set.Ioi a) volume := by
      have hreal := integrable_exp_neg_mul_linear hs a 1 0
      have hmeas : Measurable (fun t : ℝ => Complex.exp (-s * (t : ℂ)) * (((t - a : ℝ) : ℂ))) := by
        fun_prop
      refine hreal.mono' hmeas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hta : 0 ≤ t - a := sub_nonneg.mpr (Set.mem_Ioi.mp ht).le
      rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hta]
      have hre : (-s * (t : ℂ)).re = -s.re * t := by simp
      rw [hre]; linarith
    have hint_base : Integrable
        (fun t : ℝ => Complex.exp (-s * (t : ℂ)) * (((max 0 (t - a) : ℝ) : ℂ))) := by
      rw [hind]
      exact IntegrableOn.integrable_indicator
        ((integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr hint_on) measurableSet_Ici
    exact hint_base.const_mul _
  have hfun_eq :
      (fun t : ℝ => Complex.exp (-s * (t : ℂ)) * (goldstonYildirimTruncError D t : ℂ)) =
        (fun t : ℝ => (∑ d ∈ Finset.Icc 1 D, hingeTerm d t) - ray0 t) := by
    ext t
    by_cases ht : t < 0
    · have hnot : t ∉ Set.Ici (0 : ℝ) := by simpa using ht
      unfold goldstonYildirimTruncError
      rw [ite_true_p52 ht, Complex.ofReal_zero, mul_zero]
      dsimp [ray0, hingeTerm]
      rw [Set.indicator_of_notMem hnot, sub_zero]
      symm
      refine Finset.sum_eq_zero fun d hd => ?_
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have hlog_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hd1)
      rw [max_eq_left (by linarith : t - Real.log (d : ℝ) ≤ 0),
        Complex.ofReal_zero, mul_zero, mul_zero]
    · have ht0 : 0 ≤ t := not_lt.mp ht
      unfold goldstonYildirimTruncError goldstonYildirimTrunc
      rw [ite_false_p52 ht, Complex.ofReal_sub, Complex.ofReal_one, mul_sub, mul_one]
      dsimp [ray0, hingeTerm]
      rw [Set.indicator_of_mem (Set.mem_Ici.mpr ht0)]
      congr 1
      rw [Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Complex.ofReal_mul]; ring
  rw [hfun_eq, integral_sub (integrable_finsetSum _ hhinge_int) hray0_int,
    integral_finsetSum _ hhinge_int, hray0_eval]
  congr 1
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
  dsimp [hingeTerm]
  rw [integral_const_mul, integral_ray_hinge_complex hs (Real.log (d : ℝ)),
    ← mul_div_assoc, moebius_div_mul_exp_eq_lseries_term hd1 s]

/-- **Unconditional First-Principles Tauberian Evaluation `goldstonYildirimSum X → 1`**:
Applies `TruthMines.Core.NumberTheory.Arith.Prime.PIT.Tauberian.tendsto_of_slowDecrease` to the
uniformly bounded (`≤ 5`) `1`-Lipschitz error `S_GY(e^t) - 1` using Mathlib's entire pole-removed
zeta function `riemannZeta₁ (s + 1)` and `riemannZeta_ne_zero_of_one_le_re`. -/
theorem tendsto_goldstonYildirimSum :
    Tendsto goldstonYildirimSum atTop (𝓝 1) := by
  let Z : ℂ → ℂ := fun s => riemannZeta₁ (s + 1)
  have hZ_diff : Differentiable ℂ Z :=
    differentiable_riemannZeta₁.comp (differentiable_id.add (differentiable_const 1))
  have hZ0 : Z 0 = 1 := by dsimp [Z]; rw [zero_add, riemannZeta₁_one]
  have hZ_eq : ∀ s : ℂ, s ≠ 0 → Z s = s * riemannZeta (s + 1) := by
    intro s hs
    have hs1 : s + 1 ≠ 1 := by
      intro h; apply hs; exact add_right_cancel (h.trans (zero_add 1).symm)
    have hzeta := riemannZeta_eq_inv_sub_mul hs1
    rw [add_sub_cancel_right] at hzeta
    dsimp [Z]
    rw [hzeta, mul_inv_cancel_left₀ hs]
  have hZ_ne : ∀ s ∈ {z : ℂ | 0 ≤ z.re}, Z s ≠ 0 := by
    intro s hs
    by_cases hs0 : s = 0
    · subst hs0; rw [hZ0]; exact one_ne_zero
    · rw [hZ_eq s hs0]
      have hre1 : 1 ≤ (s + 1).re := by
        have : 0 ≤ s.re := hs
        simp; linarith
      exact mul_ne_zero hs0 (riemannZeta_ne_zero_of_one_le_re hre1)
  let num : ℂ → ℂ := dslope (fun z : ℂ => 1 - Z z) 0
  have h1mZ_diff : Differentiable ℂ (fun z : ℂ => 1 - Z z) :=
    (differentiable_const (1 : ℂ)).sub hZ_diff
  have hnum_cont : ContinuousOn num Set.univ :=
    (continuousOn_dslope Filter.univ_mem).mpr
      ⟨h1mZ_diff.continuous.continuousOn, h1mZ_diff.differentiableAt⟩
  let L : ℂ → ℂ := fun s => num s / Z s
  have hL_cts : ContinuousOn L {s : ℂ | 0 ≤ s.re} :=
    (hnum_cont.mono (Set.subset_univ _)).div hZ_diff.continuous.continuousOn hZ_ne
  have hL_formula : ∀ s : ℂ, 0 < s.re → L s = 1 / (s ^ 2 * riemannZeta (s + 1)) - 1 / s := by
    intro s hs
    have hs0 : s ≠ 0 := by intro h; subst h; simp at hs
    have hre1 : 1 ≤ (s + 1).re := by simp; linarith
    have hzeta_ne : riemannZeta (s + 1) ≠ 0 := riemannZeta_ne_zero_of_one_le_re hre1
    dsimp [L, num]
    rw [dslope_of_ne _ hs0, slope_def_field, hZ0, sub_self, sub_zero, sub_zero, hZ_eq s hs0]
    field_simp [hs0, hzeta_ne]
  have hf_lip_on : ContinuousOn (fun t : ℝ => goldstonYildirimSum (Real.exp t) - 1) (Set.Ici 0) := by
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    refine ⟨ε, hε, fun y hy hdist => ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have hx0 : 0 ≤ x := hx
    have hy0 : 0 ≤ y := hy
    have hsub : (goldstonYildirimSum (Real.exp y) - 1) - (goldstonYildirimSum (Real.exp x) - 1) =
        goldstonYildirimSum (Real.exp y) - goldstonYildirimSum (Real.exp x) := by ring
    rw [hsub]
    by_cases hxy : x ≤ y
    · have hb := abs_goldstonYildirimSum_sub_le_log_sub (Real.one_le_exp hx0)
        (Real.exp_le_exp.mpr hxy)
      rw [Real.log_exp, Real.log_exp] at hb
      exact hb.trans_lt ((le_abs_self (y - x)).trans_lt hdist)
    · have hyx : y ≤ x := le_of_not_ge hxy
      have hb := abs_goldstonYildirimSum_sub_le_log_sub (Real.one_le_exp hy0)
        (Real.exp_le_exp.mpr hyx)
      rw [Real.log_exp, Real.log_exp, abs_sub_comm] at hb
      have h1 : x - y = |y - x| := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      exact (hb.trans_eq h1).trans_lt hdist
  have hf_meas : Measurable goldstonYildirimError := by
    have hfun : goldstonYildirimError =
        (Set.Ici (0 : ℝ)).indicator (fun t : ℝ => goldstonYildirimSum (Real.exp t) - 1) := by
      ext t
      unfold goldstonYildirimError
      by_cases ht : t < 0
      · rw [ite_true_p52 ht, Set.indicator_of_notMem (by simpa using ht)]
      · rw [ite_false_p52 ht, Set.indicator_of_mem (Set.mem_Ici.mpr (not_lt.mp ht))]
    rw [hfun]
    exact hf_lip_on.measurable_piecewise continuousOn_const measurableSet_Ici
  have hf_bound : ∀ t : ℝ, |goldstonYildirimError t| ≤ 5 := by
    intro t
    unfold goldstonYildirimError
    by_cases ht : t < 0
    · rw [ite_true_p52 ht, abs_zero]; norm_num
    · rw [ite_false_p52 ht]
      have h4 := abs_goldstonYildirimSum_le_four (Real.exp t)
      calc |goldstonYildirimSum (Real.exp t) - 1|
          ≤ |goldstonYildirimSum (Real.exp t)| + |(1 : ℝ)| := abs_sub _ _
        _ ≤ 4 + 1 := add_le_add h4 (by simp)
        _ = 5 := by norm_num
  have hf_neg : ∀ t < 0, goldstonYildirimError t = 0 := by
    intro t ht; unfold goldstonYildirimError; exact ite_true_p52 ht
  have hf_slow : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ x + δ →
        goldstonYildirimError x ≤ goldstonYildirimError y + ε := by
    intro ε hε
    refine ⟨ε, hε, fun x y hx hxy hyδ => ?_⟩
    have hy0 : 0 ≤ y := hx.trans hxy
    unfold goldstonYildirimError
    rw [ite_false_p52 (not_lt.mpr hx), ite_false_p52 (not_lt.mpr hy0)]
    have hb := abs_goldstonYildirimSum_sub_le_log_sub (Real.one_le_exp hx)
      (Real.exp_le_exp.mpr hxy)
    rw [Real.log_exp, Real.log_exp, abs_le] at hb
    linarith [hb.1]
  have hf_laplace : ∀ s : ℂ, 0 < s.re →
      L s = ∫ t : ℝ, Complex.exp (-s * (t : ℂ)) * (goldstonYildirimError t : ℂ) := by
    intro s hs
    let dom : ℝ → ℝ :=
      (Set.Ici (0 : ℝ)).indicator (fun t : ℝ => Real.exp (-s.re * t) * (t + 5))
    have hdom_int : Integrable dom := by
      have hon : IntegrableOn (fun t : ℝ => Real.exp (-s.re * t) * (t + 5)) (Set.Ioi 0) volume := by
        simpa using integrable_exp_neg_mul_linear hs 0 1 5
      exact IntegrableOn.integrable_indicator
        ((integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr hon) measurableSet_Ici
    have hdct :
        Tendsto
          (fun D : ℕ => ∫ t : ℝ, Complex.exp (-s * (t : ℂ)) * (goldstonYildirimTruncError (D + 1) t : ℂ))
          atTop
          (𝓝 (∫ t : ℝ, Complex.exp (-s * (t : ℂ)) * (goldstonYildirimError t : ℂ))) := by
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence dom ?_ ?_ hdom_int ?_
      · filter_upwards with D
        have htrunc_cont : Continuous (goldstonYildirimTrunc (D + 1)) := by
          unfold goldstonYildirimTrunc
          fun_prop
        have htrunc_meas : Measurable (goldstonYildirimTruncError (D + 1)) := by
          unfold goldstonYildirimTruncError
          exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
            measurable_const (htrunc_cont.measurable.sub measurable_const)
        exact (Measurable.mul (by fun_prop)
          (Complex.measurable_ofReal.comp htrunc_meas)).aestronglyMeasurable
      · filter_upwards with D
        filter_upwards with t
        by_cases ht : t < 0
        · dsimp [dom]
          rw [Set.indicator_of_notMem (by simpa using ht)]
          unfold goldstonYildirimTruncError
          rw [ite_true_p52 ht, Complex.ofReal_zero, mul_zero, norm_zero]
        · have ht0 : 0 ≤ t := not_lt.mp ht
          dsimp [dom]
          rw [Set.indicator_of_mem (Set.mem_Ici.mpr ht0), norm_mul, Complex.norm_exp,
            Complex.norm_real, Real.norm_eq_abs]
          have hre : (-s * (t : ℂ)).re = -s.re * t := by simp
          rw [hre]
          unfold goldstonYildirimTruncError
          rw [ite_false_p52 ht]
          have hb := abs_goldstonYildirimTrunc_le (Nat.succ_pos D) ht0
          have hb1 : |goldstonYildirimTrunc (D + 1) t - 1| ≤ t + 5 :=
            (abs_sub _ _).trans (by
              have h1 : |(1 : ℝ)| = 1 := abs_of_pos zero_lt_one
              rw [h1]; linarith)
          exact mul_le_mul_of_nonneg_left hb1 (Real.exp_pos _).le
      · filter_upwards with t
        apply tendsto_const_nhds.congr'
        by_cases ht : t < 0
        · filter_upwards with D
          unfold goldstonYildirimError goldstonYildirimTruncError
          rw [ite_true_p52 ht, ite_true_p52 ht]
        · have ht0 : 0 ≤ t := not_lt.mp ht
          filter_upwards [eventually_ge_atTop ⌊Real.exp t⌋₊] with D hD
          unfold goldstonYildirimError goldstonYildirimTruncError
          rw [ite_false_p52 ht, ite_false_p52 ht,
            goldstonYildirimTrunc_eq_of_exp_le ht0 (hD.trans (Nat.le_succ D))]
    have hs1_gt : 1 < (s + 1).re := by simp; linarith
    have hsum_moeb : LSeriesSummable (fun n => (ArithmeticFunction.moebius n : ℂ)) (s + 1) := by
      refine LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ => ?_) hs1_gt
      have hz : |(ArithmeticFunction.moebius n : ℤ)| ≤ 1 := ArithmeticFunction.abs_moebius_le_one
      rw [Complex.norm_intCast]
      exact_mod_cast hz
    have hpart :
        Tendsto
          (fun D : ℕ =>
            (∑ d ∈ Finset.Icc 1 (D + 1),
              LSeries.term (fun n => (ArithmeticFunction.moebius n : ℂ)) (s + 1) d) / s ^ 2 -
            1 / s)
          atTop
          (𝓝 ((LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) (s + 1)) / s ^ 2 - 1 / s)) := by
      have hrng := (hsum_moeb.tendsto_sum_tsum_nat.comp (tendsto_add_atTop_nat 2))
      have heq_sum : ∀ D : ℕ,
          (∑ d ∈ Finset.range (D + 2),
            LSeries.term (fun n => (ArithmeticFunction.moebius n : ℂ)) (s + 1) d) =
          (∑ d ∈ Finset.Icc 1 (D + 1),
            LSeries.term (fun n => (ArithmeticFunction.moebius n : ℂ)) (s + 1) d) := by
        intro D
        have hsp : Finset.range (D + 2) = insert 0 (Finset.Icc 1 (D + 1)) := by
          ext d; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hsp, Finset.sum_insert (by simp), LSeries.term_zero, zero_add]
      have hconv :
          Tendsto
            (fun D : ℕ =>
              ∑ d ∈ Finset.Icc 1 (D + 1),
                LSeries.term (fun n => (ArithmeticFunction.moebius n : ℂ)) (s + 1) d)
            atTop
            (𝓝 (LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) (s + 1))) :=
        hrng.congr fun D => heq_sum D
      exact (hconv.div_const (s ^ 2)).sub_const (1 / s)
    have hpart' :
        Tendsto
          (fun D : ℕ => ∫ t : ℝ, Complex.exp (-s * (t : ℂ)) * (goldstonYildirimTruncError (D + 1) t : ℂ))
          atTop
          (𝓝 ((LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) (s + 1)) / s ^ 2 - 1 / s)) :=
      hpart.congr fun D => (integral_goldstonYildirimTruncError (Nat.succ_pos D) hs).symm
    have hint_val := tendsto_nhds_unique hdct hpart'
    rw [hint_val, hL_formula s hs]
    have hmul := LSeries_one_mul_Lseries_moebius hs1_gt
    rw [LSeries_one_eq_riemannZeta hs1_gt] at hmul
    have hzeta_ne : riemannZeta (s + 1) ≠ 0 :=
      riemannZeta_ne_zero_of_one_le_re hs1_gt.le
    have hl_eq : LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) (s + 1) =
        1 / riemannZeta (s + 1) := by
      exact eq_one_div_of_mul_eq_one_right hmul
    rw [hl_eq]
    have hs_ne : s ≠ 0 := by intro h; subst h; simp at hs
    field_simp [hs_ne, hzeta_ne]
  have herr0 : Tendsto goldstonYildirimError atTop (𝓝 0) :=
    TruthMines.Core.NumberTheory.Arith.Prime.PIT.Tauberian.tendsto_of_slowDecrease
      hf_meas hf_bound hf_neg hL_cts hf_laplace hf_slow
  have hcomp := (herr0.comp Real.tendsto_log_atTop).add_const (1 : ℝ)
  rw [zero_add] at hcomp
  refine hcomp.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX1
  have hX_pos : 0 < X := lt_of_lt_of_le zero_lt_one hX1
  have hlog_nn : 0 ≤ Real.log X := Real.log_nonneg hX1
  dsimp [Function.comp]
  unfold goldstonYildirimError
  rw [ite_false_p52 (not_lt.mpr hlog_nn), Real.exp_log hX_pos, sub_add_cancel]

/-- Exact homogeneous odd-even relation
`S_GY(X) = S_{GY,odd}(X) - (1 / 2) * S_{GY,odd}(X / 2)` for all `X : ℝ`. -/
theorem goldstonYildirimSum_eq_odd_sub_half (X : ℝ) :
    goldstonYildirimSum X =
      goldstonYildirimOddSum X - (1 / 2 : ℝ) * goldstonYildirimOddSum (X / 2) := by
  by_cases hX1 : X < 1
  · have hX2 : X / 2 < 1 := by linarith
    unfold goldstonYildirimSum goldstonYildirimOddSum
    rw [ite_true_p52 hX1, ite_true_p52 hX1, ite_true_p52 hX2]
    ring
  · have h1_le_X : 1 ≤ X := not_lt.mp hX1
    by_cases hX2 : X < 2
    · have hhalf : X / 2 < 1 := by linarith
      have hfl1 : ⌊X⌋₊ = 1 :=
        (Nat.floor_eq_iff (by linarith)).mpr ⟨by simpa using h1_le_X, by norm_num; exact hX2⟩
      unfold goldstonYildirimSum goldstonYildirimOddSum
      rw [ite_false_p52 hX1, ite_false_p52 hX1, ite_true_p52 hhalf, hfl1]
      have hfilt : (Finset.Icc 1 1).filter (fun d => d % 2 = 1) = Finset.Icc 1 1 := by decide
      rw [hfilt]; ring
    · have h2_le_X : 2 ≤ X := not_lt.mp hX2
      have hnot_half : ¬ X / 2 < 1 := by linarith
      unfold goldstonYildirimSum goldstonYildirimOddSum
      rw [ite_false_p52 hX1, ite_false_p52 hX1, ite_false_p52 hnot_half]
      set N := ⌊X⌋₊
      have hfl_half : ⌊X / 2⌋₊ = N / 2 := by
        apply le_antisymm
        · have h2mul : ((2 * ⌊X / 2⌋₊ : ℕ) : ℝ) ≤ X := by
            have hf := Nat.floor_le (by linarith : (0 : ℝ) ≤ X / 2)
            push_cast; linarith
          have h2nat : 2 * ⌊X / 2⌋₊ ≤ N := Nat.le_floor h2mul
          omega
        · refine Nat.le_floor ?_
          have hmul : ((2 * (N / 2) : ℕ) : ℝ) ≤ X :=
            (Nat.cast_le.mpr (Nat.mul_div_le N 2)).trans (Nat.floor_le (by linarith))
          push_cast at hmul; linarith
      rw [hfl_half]
      have hpart :
          Finset.Icc 1 N =
            (Finset.Icc 1 N).filter (fun d => d % 2 = 1) ∪
              (Finset.Icc 1 N).filter (fun d => d % 2 = 0) := by
        ext d
        simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hd
          rcases Nat.mod_two_eq_zero_or_one d with h0 | h1
          · exact Or.inr ⟨hd, h0⟩
          · exact Or.inl ⟨hd, h1⟩
        · rintro (⟨hd, _⟩ | ⟨hd, _⟩) <;> exact hd
      have hdisj :
          Disjoint ((Finset.Icc 1 N).filter (fun d => d % 2 = 1))
            ((Finset.Icc 1 N).filter (fun d => d % 2 = 0)) := by
        rw [Finset.disjoint_left]
        intro d h1 h0
        have hm1 := (Finset.mem_filter.mp h1).2
        have hm0 := (Finset.mem_filter.mp h0).2
        omega
      conv_lhs => rw [hpart]
      rw [Finset.sum_union hdisj]
      have heven_img :
          (Finset.Icc 1 N).filter (fun d => d % 2 = 0) =
            (Finset.Icc 1 (N / 2)).image (fun m => 2 * m) := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
        constructor
        · rintro ⟨⟨hd1, hdN⟩, hev⟩
          refine ⟨d / 2, ⟨by omega, by omega⟩, by omega⟩
        · rintro ⟨m, ⟨hm1, hmhi⟩, rfl⟩
          exact ⟨⟨by omega, by omega⟩, by omega⟩
      rw [heven_img, Finset.sum_image (fun m₁ _ m₂ _ h => by omega)]
      have heven_eval :
          (∑ m ∈ Finset.Icc 1 (N / 2),
            ((ArithmeticFunction.moebius (2 * m) : ℝ) / (((2 * m : ℕ) : ℝ))) *
              Real.log (X / (((2 * m : ℕ) : ℝ)))) =
          -((1 / 2 : ℝ) *
            ∑ m ∈ (Finset.Icc 1 (N / 2)).filter (fun m => m % 2 = 1),
              ((ArithmeticFunction.moebius m : ℝ) / (m : ℝ)) *
                Real.log ((X / 2) / (m : ℝ))) := by
        rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        by_cases hm_odd : m % 2 = 1
        · rw [ite_true_p52 hm_odd]
          have hcop : Nat.Coprime 2 m :=
            Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
          have hmu : ArithmeticFunction.moebius (2 * m) = -ArithmeticFunction.moebius m := by
            rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
              ArithmeticFunction.moebius_apply_prime Nat.prime_two]
            ring
          rw [hmu]
          have hlog_eq : X / (((2 * m : ℕ) : ℝ)) = (X / 2) / (m : ℝ) := by push_cast; ring
          rw [hlog_eq]
          push_cast
          ring
        · rw [ite_false_p52 hm_odd]
          have hm_ev : m % 2 = 0 := by omega
          have hnot_sq : ¬ Squarefree (2 * m) := by
            intro hsq
            have hdvd : 2 * 2 ∣ 2 * m := ⟨m / 2, by omega⟩
            exact Nat.prime_two.not_isUnit (hsq 2 hdvd)
          rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnot_sq]
          simp
      rw [heven_eval]; ring

/-- Uniform bound `|goldstonYildirimOddSum X| ≤ 8` for all `X : ℝ`. -/
theorem abs_goldstonYildirimOddSum_le_eight (X : ℝ) :
    |goldstonYildirimOddSum X| ≤ 8 := by
  have hclaim : ∀ n : ℕ, ∀ Y : ℝ, ⌊Y⌋₊ ≤ n → |goldstonYildirimOddSum Y| ≤ 8 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro Y hYn
      by_cases hY1 : Y < 1
      · unfold goldstonYildirimOddSum; rw [ite_true_p52 hY1, abs_zero]; norm_num
      · have h1_le_Y : 1 ≤ Y := not_lt.mp hY1
        have hfl_pos : 1 ≤ ⌊Y⌋₊ := Nat.floor_pos.mpr h1_le_Y
        have hfl_half_lt : ⌊Y / 2⌋₊ < n := by
          have h2mul : ((2 * ⌊Y / 2⌋₊ : ℕ) : ℝ) ≤ Y := by
            have hf := Nat.floor_le (by linarith : (0 : ℝ) ≤ Y / 2)
            push_cast; linarith
          have h2nat : 2 * ⌊Y / 2⌋₊ ≤ ⌊Y⌋₊ := Nat.le_floor h2mul
          omega
        have hih := ih ⌊Y / 2⌋₊ hfl_half_lt (Y / 2) le_rfl
        have hrel := goldstonYildirimSum_eq_odd_sub_half Y
        have heq : goldstonYildirimOddSum Y =
            goldstonYildirimSum Y + (1 / 2 : ℝ) * goldstonYildirimOddSum (Y / 2) := by linarith
        rw [heq]
        calc |goldstonYildirimSum Y + (1 / 2 : ℝ) * goldstonYildirimOddSum (Y / 2)|
            ≤ |goldstonYildirimSum Y| + |(1 / 2 : ℝ) * goldstonYildirimOddSum (Y / 2)| :=
              abs_add_le _ _
          _ ≤ 4 + (1 / 2 : ℝ) * 8 := by
              rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
              exact add_le_add (abs_goldstonYildirimSum_le_four Y)
                (mul_le_mul_of_nonneg_left hih (by norm_num))
          _ = 8 := by norm_num
  exact hclaim ⌊X⌋₊ X le_rfl

/-- **Unconditional Odd-Modulus Goldston–Yıldırım Evaluation `goldstonYildirimOddSum X → 2`**. -/
theorem tendsto_goldstonYildirimOddSum :
    Tendsto goldstonYildirimOddSum atTop (𝓝 2) := by
  have htele : ∀ (K : ℕ) (X : ℝ),
      goldstonYildirimOddSum X =
        (∑ k ∈ Finset.range K, (1 / (2 : ℝ) ^ k) * goldstonYildirimSum (X / (2 : ℝ) ^ k)) +
          (1 / (2 : ℝ) ^ K) * goldstonYildirimOddSum (X / (2 : ℝ) ^ K) := by
    intro K
    induction K with
    | zero => intro X; simp
    | succ K ih =>
      intro X
      rw [Finset.sum_range_succ, ih X]
      have hrel := goldstonYildirimSum_eq_odd_sub_half (X / (2 : ℝ) ^ K)
      have hdiv : (X / (2 : ℝ) ^ K) / 2 = X / (2 : ℝ) ^ (K + 1) := by
        rw [div_div, pow_succ]
      rw [hdiv] at hrel
      have hpow : (1 / (2 : ℝ) ^ K) * (1 / 2 : ℝ) = 1 / (2 : ℝ) ^ (K + 1) := by
        rw [pow_succ]; field_simp
      calc (∑ x ∈ Finset.range K, 1 / (2 : ℝ) ^ x * goldstonYildirimSum (X / (2 : ℝ) ^ x)) +
              1 / (2 : ℝ) ^ K * goldstonYildirimOddSum (X / (2 : ℝ) ^ K)
          = (∑ x ∈ Finset.range K, 1 / (2 : ℝ) ^ x * goldstonYildirimSum (X / (2 : ℝ) ^ x)) +
              1 / (2 : ℝ) ^ K *
                (goldstonYildirimSum (X / (2 : ℝ) ^ K) +
                  (1 / 2 : ℝ) * goldstonYildirimOddSum (X / (2 : ℝ) ^ (K + 1))) := by
            congr 1; congr 1; linarith
        _ = ((∑ x ∈ Finset.range K, 1 / (2 : ℝ) ^ x * goldstonYildirimSum (X / (2 : ℝ) ^ x)) +
              1 / (2 : ℝ) ^ K * goldstonYildirimSum (X / (2 : ℝ) ^ K)) +
              ((1 / (2 : ℝ) ^ K) * (1 / 2 : ℝ)) *
                goldstonYildirimOddSum (X / (2 : ℝ) ^ (K + 1)) := by ring
        _ = (∑ x ∈ Finset.range K, 1 / (2 : ℝ) ^ x * goldstonYildirimSum (X / (2 : ℝ) ^ x) +
              1 / (2 : ℝ) ^ K * goldstonYildirimSum (X / (2 : ℝ) ^ K)) +
              1 / (2 : ℝ) ^ (K + 1) * goldstonYildirimOddSum (X / (2 : ℝ) ^ (K + 1)) := by
            rw [hpow]
  have hgeom2 : ∀ K : ℕ,
      (∑ k ∈ Finset.range K, (1 / (2 : ℝ) ^ k)) + 2 / (2 : ℝ) ^ K = 2 := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, pow_succ]
      have hp_ne : ((2 : ℝ) ^ K) ≠ 0 := pow_ne_zero K (by norm_num)
      have hsplit : 1 / (2 : ℝ) ^ K + 2 / ((2 : ℝ) ^ K * 2) = 2 / (2 : ℝ) ^ K := by
        field_simp [hp_ne]; ring
      linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK_big⟩ : ∃ K : ℕ, 20 / ε < (2 : ℝ) ^ K := by
    have hpow_inf : Tendsto (fun K : ℕ => (2 : ℝ) ^ K) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    exact (hpow_inf.eventually_gt_atTop (20 / ε)).exists
  have h2K_pos : (0 : ℝ) < (2 : ℝ) ^ K := pow_pos (by norm_num) K
  have htail_lt : 10 / (2 : ℝ) ^ K < ε / 2 := by
    rw [div_lt_iff₀ h2K_pos]
    have h1 := (div_lt_iff₀ hε).mp hK_big
    linarith
  rcases (Metric.tendsto_atTop.mp tendsto_goldstonYildirimSum) (ε / 4) (by positivity) with ⟨Y₀, hY₀⟩
  refine ⟨max 1 (Y₀ * (2 : ℝ) ^ K), fun X hX => ?_⟩
  rw [Real.dist_eq]
  have hdiff :
      goldstonYildirimOddSum X - 2 =
      (∑ k ∈ Finset.range K,
          (1 / (2 : ℝ) ^ k) * (goldstonYildirimSum (X / (2 : ℝ) ^ k) - 1)) +
        ((1 / (2 : ℝ) ^ K) * goldstonYildirimOddSum (X / (2 : ℝ) ^ K) - 2 / (2 : ℝ) ^ K) := by
    have ht := htele K X
    have hg := hgeom2 K
    have h1 : (∑ k ∈ Finset.range K,
        (1 / (2 : ℝ) ^ k) * (goldstonYildirimSum (X / (2 : ℝ) ^ k) - 1)) =
      (∑ k ∈ Finset.range K, (1 / (2 : ℝ) ^ k) * goldstonYildirimSum (X / (2 : ℝ) ^ k)) -
        (∑ k ∈ Finset.range K, (1 / (2 : ℝ) ^ k)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    linarith
  rw [hdiff]
  have hhead :
      |∑ k ∈ Finset.range K,
        (1 / (2 : ℝ) ^ k) * (goldstonYildirimSum (X / (2 : ℝ) ^ k) - 1)| ≤ ε / 2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k ∈ Finset.range K,
          |(1 / (2 : ℝ) ^ k) * (goldstonYildirimSum (X / (2 : ℝ) ^ k) - 1)|
        ≤ ∑ k ∈ Finset.range K, (1 / (2 : ℝ) ^ k) * (ε / 4) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk_lt : k < K := Finset.mem_range.mp hk
          have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos (by norm_num) k
          have h2k_le : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ K :=
            pow_le_pow_right₀ (by norm_num) hk_lt.le
          have hX_ge1 : 1 ≤ X := (le_max_left 1 _).trans hX
          have hX_pos : 0 < X := lt_of_lt_of_le zero_lt_one hX_ge1
          have hXk_ge : Y₀ ≤ X / (2 : ℝ) ^ k := by
            have hY0_2K : Y₀ * (2 : ℝ) ^ K ≤ X := (le_max_right 1 _).trans hX
            calc Y₀ = (Y₀ * (2 : ℝ) ^ K) / (2 : ℝ) ^ K := by field_simp [h2K_pos.ne']
              _ ≤ X / (2 : ℝ) ^ K := div_le_div_of_nonneg_right hY0_2K h2K_pos.le
              _ ≤ X / (2 : ℝ) ^ k := div_le_div_of_nonneg_left hX_pos.le h2k_pos h2k_le
          have hclose := (hY₀ (X / (2 : ℝ) ^ k) hXk_ge).le
          rw [Real.dist_eq] at hclose
          rw [abs_mul, abs_of_pos (div_pos zero_lt_one h2k_pos)]
          exact mul_le_mul_of_nonneg_left hclose (by positivity)
      _ = (∑ k ∈ Finset.range K, (1 / (2 : ℝ) ^ k)) * (ε / 4) := (Finset.sum_mul _ _ _).symm
      _ ≤ 2 * (ε / 4) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hg := hgeom2 K
          have hnn : 0 ≤ 2 / (2 : ℝ) ^ K := by positivity
          linarith
      _ = ε / 2 := by ring
  have htail :
      |(1 / (2 : ℝ) ^ K) * goldstonYildirimOddSum (X / (2 : ℝ) ^ K) - 2 / (2 : ℝ) ^ K| <
        ε / 2 := by
    have hb8 := abs_goldstonYildirimOddSum_le_eight (X / (2 : ℝ) ^ K)
    have h1 : |(1 / (2 : ℝ) ^ K) * goldstonYildirimOddSum (X / (2 : ℝ) ^ K) - 2 / (2 : ℝ) ^ K| ≤
        10 / (2 : ℝ) ^ K := by
      calc |(1 / (2 : ℝ) ^ K) * goldstonYildirimOddSum (X / (2 : ℝ) ^ K) - 2 / (2 : ℝ) ^ K|
          ≤ |(1 / (2 : ℝ) ^ K) * goldstonYildirimOddSum (X / (2 : ℝ) ^ K)| +
              |2 / (2 : ℝ) ^ K| := abs_sub _ _
        _ ≤ (1 / (2 : ℝ) ^ K) * 8 + 2 / (2 : ℝ) ^ K := by
            rw [abs_mul, abs_of_pos (div_pos zero_lt_one h2K_pos),
              abs_of_pos (div_pos (by norm_num) h2K_pos)]
            exact add_le_add
              (mul_le_mul_of_nonneg_left hb8 (div_nonneg zero_le_one h2K_pos.le)) le_rfl
        _ = 10 / (2 : ℝ) ^ K := by ring
    exact h1.trans_lt htail_lt
  exact (abs_add_le _ _).trans_lt (by linarith)

/-- **Radical-Supported Twin-Prime Dirichlet Convolution Kernel `hTwinKernel`** on odd positive
integers (`hTwinKernel a = ∏_{p ∈ a.primeFactors} (-1 / (p - 1))` for odd `a ≥ 1`, `0` otherwise),
satisfying `(hTwinKernel * μ)(d) = d * μ(d) / φ(d)` for all odd `d ≥ 1` and
`∑_{a ≥ 1} hTwinKernel a / a = ∏_{p ≥ 3} (1 - 1 / (p - 1)^2) = twinPrimeConstantC2`. -/
noncomputable def hTwinKernel (a : ℕ) : ℝ :=
  if a = 0 ∨ a % 2 = 0 then 0
  else ∏ p ∈ a.primeFactors, (-1 / ((p : ℝ) - 1))

theorem hTwinKernel_one : hTwinKernel 1 = 1 := by
  unfold hTwinKernel; simp

theorem hTwinKernel_even {a : ℕ} (hev : a % 2 = 0) : hTwinKernel a = 0 := by
  unfold hTwinKernel; simp [hev]

theorem hTwinKernel_mul_of_coprime {a b : ℕ} (hcop : Nat.Coprime a b) :
    hTwinKernel (a * b) = hTwinKernel a * hTwinKernel b := by
  by_cases ha0 : a = 0
  · subst ha0; simp [hTwinKernel]
  by_cases hb0 : b = 0
  · subst hb0; simp [hTwinKernel]
  by_cases ha_ev : a % 2 = 0
  · have hab_ev : (a * b) % 2 = 0 := by rw [Nat.mul_mod, ha_ev]; simp
    rw [hTwinKernel_even hab_ev, hTwinKernel_even ha_ev, zero_mul]
  by_cases hb_ev : b % 2 = 0
  · have hab_ev : (a * b) % 2 = 0 := by rw [Nat.mul_mod, hb_ev]; simp
    rw [hTwinKernel_even hab_ev, hTwinKernel_even hb_ev, mul_zero]
  have hab0 : a * b ≠ 0 := mul_ne_zero ha0 hb0
  have hab_odd : (a * b) % 2 ≠ 0 := by
    have ha1 : a % 2 = 1 := by omega
    have hb1 : b % 2 = 1 := by omega
    rw [Nat.mul_mod, ha1, hb1]; norm_num
  unfold hTwinKernel
  rw [ite_false_p52 (by tauto), ite_false_p52 (by tauto), ite_false_p52 (by tauto),
    Nat.Coprime.primeFactors_mul hcop, Finset.prod_union hcop.disjoint_primeFactors]

theorem hTwinKernel_prime_pow {p k : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p) :
    hTwinKernel (p ^ k) = if k = 0 then 1 else -1 / ((p : ℝ) - 1) := by
  cases k with
  | zero => simp [hTwinKernel_one]
  | succ m =>
    have hp_odd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with rfl | hodd
      · omega
      · exact hodd
    have hpk_odd : (p ^ (m + 1)) % 2 = 1 := by rw [Nat.pow_mod, hp_odd]; simp
    have hpk_ne0 : p ^ (m + 1) ≠ 0 := pow_ne_zero _ hp.ne_zero
    have hpf : (p ^ (m + 1)).primeFactors = {p} := by
      ext q
      simp only [Nat.mem_primeFactors, Finset.mem_singleton]
      constructor
      · rintro ⟨hq, hqdvd, _⟩
        exact ((hp.dvd_iff_eq hq.ne_one).mp (hq.dvd_of_dvd_pow hqdvd)).symm
      · intro hqp; rw [hqp]
        exact ⟨hp, dvd_pow_self p (Nat.succ_ne_zero m), hpk_ne0⟩
    unfold hTwinKernel
    rw [ite_false_p52 (by omega), hpf, Finset.prod_singleton, ite_false_p52 (Nat.succ_ne_zero m)]

private lemma divisors_mul_coprime_sum_p52 {a b : ℕ} (hcop : Nat.Coprime a b) (f : ℕ → ℝ) :
    (∑ d ∈ (a * b).divisors, f d) =
      ∑ x ∈ a.divisors, ∑ y ∈ b.divisors, f (x * y) := by
  have himg : (a * b).divisors = (a.divisors ×ˢ b.divisors).image (fun xy => xy.1 * xy.2) := by
    ext d
    simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_product]
    constructor
    · rintro ⟨hdvd, hab0⟩
      have ha0 : a ≠ 0 := left_ne_zero_of_mul hab0
      have hb0 : b ≠ 0 := right_ne_zero_of_mul hab0
      let x := Nat.gcd d a
      have hx_pos : 0 < x := Nat.gcd_pos_of_pos_right d (Nat.pos_of_ne_zero ha0)
      let y := d / x
      have hxy : x * y = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d a)
      have hxa : x ∣ a := Nat.gcd_dvd_right d a
      have hyb : y ∣ b := by
        have hcop_ya : Nat.Coprime y (a / x) := Nat.coprime_div_gcd_div_gcd hx_pos
        have hdvd_mul : x * y ∣ (x * (a / x)) * b := by
          rw [hxy, Nat.mul_div_cancel' hxa]; exact hdvd
        rw [mul_assoc] at hdvd_mul
        exact hcop_ya.dvd_of_dvd_mul_left ((Nat.mul_dvd_mul_iff_left hx_pos).mp hdvd_mul)
      exact ⟨(x, y), ⟨⟨hxa, ha0⟩, ⟨hyb, hb0⟩⟩, hxy⟩
    · rintro ⟨⟨x, y⟩, ⟨⟨hxa, ha0⟩, ⟨hyb, hb0⟩⟩, rfl⟩
      exact ⟨mul_dvd_mul hxa hyb, mul_ne_zero ha0 hb0⟩
  have hinj : Set.InjOn (fun xy : ℕ × ℕ => xy.1 * xy.2)
      (((a.divisors ×ˢ b.divisors : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) := by
    rintro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ heq
    dsimp only at heq
    rw [Finset.mem_coe] at h₁ h₂
    rcases Finset.mem_product.mp h₁ with ⟨hx₁, hy₁⟩
    rcases Finset.mem_product.mp h₂ with ⟨hx₂, hy₂⟩
    have hx₁a := (Nat.mem_divisors.mp hx₁).1
    have hy₁b := (Nat.mem_divisors.mp hy₁).1
    have hx₂a := (Nat.mem_divisors.mp hx₂).1
    have hy₂b := (Nat.mem_divisors.mp hy₂).1
    have hx12 : x₁ ∣ x₂ :=
      ((hcop.coprime_dvd_left hx₁a).coprime_dvd_right hy₂b).dvd_of_dvd_mul_right ⟨y₁, heq.symm⟩
    have hx21 : x₂ ∣ x₁ :=
      ((hcop.coprime_dvd_left hx₂a).coprime_dvd_right hy₁b).dvd_of_dvd_mul_right ⟨y₂, heq⟩
    have hxeq : x₁ = x₂ := Nat.dvd_antisymm hx12 hx21
    subst hxeq
    have hx_pos : 0 < x₁ :=
      Nat.pos_of_dvd_of_pos hx₁a (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hx₁).2)
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hx_pos heq)
  rw [himg, Finset.sum_image hinj, Finset.sum_product]

/-- **Exact Dirichlet Convolution Identity `(hTwinKernel * μ)(d) = d * μ(d) / φ(d)`**
for every odd positive integer `d` (`d % 2 = 1`), including non-squarefree odd `d` where both sides
vanish identically. -/
theorem sum_divisors_hTwinKernel_mul_moebius_odd {d : ℕ} (hodd : d % 2 = 1) :
    (∑ a ∈ d.divisors, hTwinKernel a * (ArithmeticFunction.moebius (d / a) : ℝ)) =
      (d : ℝ) * (ArithmeticFunction.moebius d : ℝ) / (Nat.totient d : ℝ) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    have hd1 : 1 ≤ d := by omega
    by_cases hd_eq1 : d = 1
    · subst hd_eq1
      simp [hTwinKernel_one]
    · have hd2 : 2 ≤ d := by omega
      let p := d.minFac
      have hp : Nat.Prime p := Nat.minFac_prime (by omega)
      have hp_dvd : p ∣ d := Nat.minFac_dvd d
      have hp3 : 3 ≤ p := by
        rcases hp.eq_two_or_odd with hp2 | _
        · exfalso; rw [hp2] at hp_dvd; omega
        · have := hp.two_le; omega
      let k := d.factorization p
      have hk1 : 1 ≤ k := hp.factorization_pos_of_dvd (by omega) hp_dvd
      have hpk_dvd : p ^ k ∣ d := Nat.ordProj_dvd d p
      let m := d / p ^ k
      have hd_fac : p ^ k * m = d := Nat.mul_div_cancel' hpk_dvd
      have hcop : Nat.Coprime (p ^ k) m :=
        (Nat.coprime_ordCompl hp (by omega : d ≠ 0)).pow_left k
      have hm_lt : m < d := by
        have hpk_gt1 : 1 < p ^ k := one_lt_pow₀ (by omega : 1 < p) (by omega : k ≠ 0)
        exact Nat.div_lt_self (by omega) hpk_gt1
      have hm_odd : m % 2 = 1 := by
        by_contra hnot
        have hm_ev : 2 ∣ m := Nat.dvd_of_mod_eq_zero (by omega)
        have hd_ev : 2 ∣ d := by rw [← hd_fac]; exact dvd_mul_of_dvd_right hm_ev _
        omega
      rw [← hd_fac, divisors_mul_coprime_sum_p52 hcop]
      have hconv_split :
          (∑ x ∈ (p ^ k).divisors, ∑ y ∈ m.divisors,
            hTwinKernel (x * y) * (ArithmeticFunction.moebius ((p ^ k * m) / (x * y)) : ℝ)) =
          (∑ x ∈ (p ^ k).divisors,
            hTwinKernel x * (ArithmeticFunction.moebius (p ^ k / x) : ℝ)) *
          (∑ y ∈ m.divisors,
            hTwinKernel y * (ArithmeticFunction.moebius (m / y) : ℝ)) := by
        rw [Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun x hx => ?_
        refine Finset.sum_congr rfl fun y hy => ?_
        have hxa := (Nat.mem_divisors.mp hx).1
        have hyb := (Nat.mem_divisors.mp hy).1
        have hcop_xy : Nat.Coprime x y :=
          (hcop.coprime_dvd_left hxa).coprime_dvd_right hyb
        have hdiv_xy : (p ^ k * m) / (x * y) = (p ^ k / x) * (m / y) := by
          rcases hxa with ⟨qx, hqx⟩
          rcases hyb with ⟨qy, hqy⟩
          have hx_pos : 0 < x := Nat.pos_of_dvd_of_pos ⟨qx, hqx⟩ (pow_pos hp.pos k)
          have hy_pos : 0 < y := Nat.pos_of_dvd_of_pos ⟨qy, hqy⟩ (by omega)
          have h1 : p ^ k * m = (x * y) * (qx * qy) := by
            calc p ^ k * m = (x * qx) * (y * qy) := by rw [← hqx, ← hqy]
              _ = (x * y) * (qx * qy) := by ring
          rw [h1, Nat.mul_div_right _ (Nat.mul_pos hx_pos hy_pos),
            hqx, Nat.mul_div_right _ hx_pos, hqy, Nat.mul_div_right _ hy_pos]
        have hcop_quot : Nat.Coprime (p ^ k / x) (m / y) :=
          (hcop.coprime_dvd_left (Nat.div_dvd_of_dvd hxa)).coprime_dvd_right
            (Nat.div_dvd_of_dvd hyb)
        rw [hTwinKernel_mul_of_coprime hcop_xy, hdiv_xy,
          ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_quot,
          Int.cast_mul]
        ring
      rw [hconv_split, ih m hm_lt hm_odd]
      have hrhs_split :
          (((p ^ k * m : ℕ) : ℝ) * (ArithmeticFunction.moebius (p ^ k * m) : ℝ)) /
            (Nat.totient (p ^ k * m) : ℝ) =
          ((((p ^ k : ℕ) : ℝ) * (ArithmeticFunction.moebius (p ^ k) : ℝ)) /
            (Nat.totient (p ^ k) : ℝ)) *
          (((m : ℝ) * (ArithmeticFunction.moebius m : ℝ)) / (Nat.totient m : ℝ)) := by
        rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
          Nat.totient_mul hcop]
        push_cast; ring
      rw [hrhs_split]
      congr 1
      rw [Nat.divisors_prime_pow hp, Finset.sum_map]
      dsimp
      rcases eq_or_lt_of_le hk1 with hkeq1 | hk_gt1
      · have hkeq1' : k = 1 := hkeq1.symm
        have hTwin_p : hTwinKernel p = -1 / ((p : ℝ) - 1) := by
          simpa using hTwinKernel_prime_pow (k := 1) hp hp3
        rw [hkeq1', Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
          pow_zero, pow_one, Nat.div_one, Nat.div_self hp.pos,
          hTwinKernel_one, hTwin_p,
          ArithmeticFunction.moebius_apply_prime hp, ArithmeticFunction.moebius_apply_one,
          Nat.totient_prime hp, Nat.cast_sub hp.pos, Nat.cast_one]
        have hpm1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
          have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
          linarith
        push_cast
        field_simp [hpm1_pos.ne']
        ring
      · have hk2 : 2 ≤ k := hk_gt1
        have hnot_sq : ¬ Squarefree (p ^ k) := by
          intro hsq
          have hdvd : p * p ∣ p ^ k := by simpa [sq] using Nat.pow_dvd_pow p hk2
          exact hp.not_isUnit (hsq p hdvd)
        rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnot_sq]
        simp only [Int.cast_zero, mul_zero, zero_div]
        have hsplit_k :
            (∑ j ∈ Finset.range (k + 1),
              hTwinKernel (p ^ j) * (ArithmeticFunction.moebius (p ^ k / p ^ j) : ℝ)) =
            (∑ j ∈ Finset.range (k - 1),
              hTwinKernel (p ^ j) * (ArithmeticFunction.moebius (p ^ k / p ^ j) : ℝ)) +
            hTwinKernel (p ^ (k - 1)) * (ArithmeticFunction.moebius (p ^ k / p ^ (k - 1)) : ℝ) +
            hTwinKernel (p ^ k) * (ArithmeticFunction.moebius (p ^ k / p ^ k) : ℝ) := by
          have hk_eq : k + 1 = (k - 1) + 1 + 1 := by omega
          conv_lhs => rw [hk_eq]
          rw [Finset.sum_range_succ, Finset.sum_range_succ]
          have hkm1 : k - 1 + 1 = k := by omega
          rw [hkm1]
        rw [hsplit_k]
        have hlow0 :
            (∑ j ∈ Finset.range (k - 1),
              hTwinKernel (p ^ j) * (ArithmeticFunction.moebius (p ^ k / p ^ j) : ℝ)) = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          have hj_lt : j < k - 1 := Finset.mem_range.mp hj
          have hdiv_pow : p ^ k / p ^ j = p ^ (k - j) := Nat.pow_div (by omega) hp.pos
          have hkj2 : 2 ≤ k - j := by omega
          have hnsq : ¬ Squarefree (p ^ (k - j)) := by
            intro hsq
            have hdvd : p * p ∣ p ^ (k - j) := by simpa [sq] using Nat.pow_dvd_pow p hkj2
            exact hp.not_isUnit (hsq p hdvd)
          rw [hdiv_pow, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]
          simp
        rw [hlow0, zero_add]
        have hdiv1 : p ^ k / p ^ (k - 1) = p := by
          rw [Nat.pow_div (by omega) hp.pos, show k - (k - 1) = 1 by omega, pow_one]
        have hdiv0 : p ^ k / p ^ k = 1 := Nat.div_self (pow_pos hp.pos k)
        rw [hdiv1, hdiv0, hTwinKernel_prime_pow hp hp3, hTwinKernel_prime_pow hp hp3,
          ite_false_p52 (by omega : k - 1 ≠ 0), ite_false_p52 (by omega : k ≠ 0),
          ArithmeticFunction.moebius_apply_prime hp, ArithmeticFunction.moebius_apply_one]
        push_cast; ring

/-- Exact convolution reindexing of `oddMoebiusTotientHingeSum R` in terms of `hTwinKernel` and
`goldstonYildirimOddSum (R / a)` for all `R ≥ 1`. -/
theorem oddMoebiusTotientHingeSum_eq_sum_hTwinKernel {R : ℝ} (hR : 1 ≤ R) :
    oddMoebiusTotientHingeSum R =
      ∑ a ∈ Finset.Icc 1 ⌊R⌋₊,
        (hTwinKernel a / (a : ℝ)) * goldstonYildirimOddSum (R / (a : ℝ)) := by
  have hR_not_lt1 : ¬ R < 1 := not_lt.mpr hR
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  unfold oddMoebiusTotientHingeSum
  rw [ite_false_p52 hR_not_lt1]
  set D := ⌊R⌋₊
  have hterm : ∀ d ∈ (Finset.Icc 1 D).filter (fun d => d % 2 = 1),
      ((ArithmeticFunction.moebius d : ℝ) / (Nat.totient d : ℝ)) * Real.log (R / (d : ℝ)) =
        ∑ a ∈ d.divisors,
          ((hTwinKernel a * (ArithmeticFunction.moebius (d / a) : ℝ)) / (d : ℝ)) *
            Real.log (R / (d : ℝ)) := by
    intro d hd
    rcases Finset.mem_filter.mp hd with ⟨hdIcc, hd_odd⟩
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hdIcc).1
    have hconv := sum_divisors_hTwinKernel_mul_moebius_odd hd_odd
    have hdiv :
        (ArithmeticFunction.moebius d : ℝ) / (Nat.totient d : ℝ) =
          (∑ a ∈ d.divisors, hTwinKernel a * (ArithmeticFunction.moebius (d / a) : ℝ)) /
            (d : ℝ) := by
      rw [hconv]; field_simp [hd_pos.ne']
    rw [hdiv, Finset.sum_div, Finset.sum_mul]
  rw [Finset.sum_congr rfl hterm]
  have hdiv_sub : ∀ d ∈ (Finset.Icc 1 D).filter (fun d => d % 2 = 1),
      (∑ a ∈ d.divisors,
        ((hTwinKernel a * (ArithmeticFunction.moebius (d / a) : ℝ)) / (d : ℝ)) *
          Real.log (R / (d : ℝ))) =
      ∑ a ∈ Finset.Icc 1 D,
        if a ∣ d then
          ((hTwinKernel a * (ArithmeticFunction.moebius (d / a) : ℝ)) / (d : ℝ)) *
            Real.log (R / (d : ℝ))
        else 0 := by
    intro d hd
    rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1 with ⟨hd1, hdD⟩
    rw [← Finset.sum_filter]
    congr 1
    ext a
    simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hdvd, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hdvd hd1, (Nat.le_of_dvd hd1 hdvd).trans hdD⟩, hdvd⟩
    · rintro ⟨_, hdvd⟩; exact ⟨hdvd, by omega⟩
  rw [Finset.sum_congr rfl hdiv_sub, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha => ?_
  rcases Finset.mem_Icc.mp ha with ⟨ha1, haD⟩
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha1
  have hRa_ge1 : (1 : ℝ) ≤ R / (a : ℝ) := by
    rw [one_le_div ha_pos]
    exact (Nat.cast_le.mpr haD).trans (Nat.floor_le hR_pos.le)
  by_cases ha_ev : a % 2 = 0
  · rw [hTwinKernel_even ha_ev, zero_div, zero_mul]
    refine Finset.sum_eq_zero fun d _ => ?_
    split_ifs <;> simp
  · have ha_odd : a % 2 = 1 := by omega
    unfold goldstonYildirimOddSum
    rw [ite_false_p52 (not_lt.mpr hRa_ge1), ← Finset.sum_filter]
    have hbij :
        ((Finset.Icc 1 ⌊R / (a : ℝ)⌋₊).filter (fun m => m % 2 = 1)).image (fun m => a * m) =
          ((Finset.Icc 1 D).filter (fun d => d % 2 = 1)).filter (fun d => a ∣ d) := by
      ext d
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨m, ⟨⟨hm1, hmhi⟩, hm_odd⟩, rfl⟩
        have ham_le_R : ((a * m : ℕ) : ℝ) ≤ R := by
          have hm_r : (m : ℝ) ≤ R / (a : ℝ) :=
            (Nat.floor_le (div_nonneg hR_pos.le ha_pos.le)).trans' (Nat.cast_le.mpr hmhi)
          push_cast
          exact (le_div_iff₀' ha_pos).mp hm_r
        have ham_odd : (a * m) % 2 = 1 := by rw [Nat.mul_mod, ha_odd, hm_odd]
        exact ⟨⟨⟨Nat.mul_pos ha1 hm1, Nat.le_floor ham_le_R⟩, ham_odd⟩, dvd_mul_right a m⟩
      · rintro ⟨⟨⟨hd1, hdD⟩, hd_odd⟩, ⟨m, rfl⟩⟩
        have hm1 : 1 ≤ m := by
          by_contra hm0
          have hm_eq0 : m = 0 := by omega
          rw [hm_eq0, mul_zero] at hd1
          omega
        have hm_le : m ≤ ⌊R / (a : ℝ)⌋₊ := by
          refine Nat.le_floor ?_
          rw [le_div_iff₀' ha_pos]
          exact (show (a : ℝ) * (m : ℝ) ≤ (D : ℝ) by exact_mod_cast hdD).trans
            (Nat.floor_le hR_pos.le)
        have hm_odd : m % 2 = 1 := by
          by_contra hnot
          have hm_ev : m % 2 = 0 := by omega
          rw [Nat.mul_mod, hm_ev] at hd_odd; simp at hd_odd
        exact ⟨m, ⟨⟨hm1, hm_le⟩, hm_odd⟩, rfl⟩
    rw [← hbij, Finset.sum_image (fun m₁ _ m₂ _ h => Nat.eq_of_mul_eq_mul_left ha1 h),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
    rw [Nat.mul_div_right m ha1]
    have hlog_eq : R / (((a * m : ℕ) : ℝ)) = (R / (a : ℝ)) / (m : ℝ) := by
      push_cast; rw [div_div]
    rw [hlog_eq]
    push_cast
    field_simp [ha_pos.ne', hm_pos.ne']

private lemma sum_divisors_prod_pow_multiplicative_p52
    {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) (E : ℕ)
    {f : ℕ → ℝ} (hf1 : f 1 = 1)
    (hfmul : ∀ a b : ℕ, Nat.Coprime a b → f (a * b) = f a * f b) :
    (∑ d ∈ (∏ p ∈ S, p ^ E).divisors, f d) =
      ∏ p ∈ S, (∑ j ∈ Finset.range (E + 1), f (p ^ j)) := by
  induction S using Finset.induction_on with
  | empty => simp [hf1]
  | @insert q T hqT ih =>
    have hq : Nat.Prime q := hS q (Finset.mem_insert_self q T)
    have hT : ∀ p ∈ T, Nat.Prime p := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime (q ^ E) (∏ p ∈ T, p ^ E) := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      have hp_pr : Nat.Prime p := hT p hp
      have hne : q ≠ p := fun heq => hqT (heq ▸ hp)
      exact ((hq.coprime_iff_not_dvd.mpr fun hdvd =>
        hne ((hp_pr.dvd_iff_eq hq.ne_one).mp hdvd).symm).pow_left E).pow_right E
    rw [Finset.prod_insert hqT, Finset.prod_insert hqT, ← ih hT,
      divisors_mul_coprime_sum_p52 hcop]
    have hmul_eq :
        (∑ x ∈ (q ^ E).divisors, ∑ y ∈ (∏ p ∈ T, p ^ E).divisors, f (x * y)) =
          (∑ x ∈ (q ^ E).divisors, f x) * (∑ y ∈ (∏ p ∈ T, p ^ E).divisors, f y) := by
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
      exact hfmul x y
        ((hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors hx)).coprime_dvd_right
          (Nat.dvd_of_mem_divisors hy))
    rw [hmul_eq]
    congr 1
    rw [Nat.divisors_prime_pow hq, Finset.sum_map]
    rfl

private lemma odd_mem_divisors_prod_pow_p52
    {A P E a : ℕ} (ha : a ∈ Finset.Icc 1 A) (ha_odd : a % 2 = 1)
    (hAP : A < P) (hAE : A ≤ E) :
    a ∈ (∏ p ∈ (Finset.Ico 3 P).filter Nat.Prime, p ^ E).divisors := by
  rcases Finset.mem_Icc.mp ha with ⟨ha1, haA⟩
  have ha_ne0 : a ≠ 0 := by omega
  let S := (Finset.Ico 3 P).filter Nat.Prime
  have hprod_ne0 : (∏ p ∈ S, p ^ E) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero E (Finset.mem_filter.mp hp).2.ne_zero
  rw [Nat.mem_divisors]
  refine ⟨?_, hprod_ne0⟩
  rw [← Nat.factorization_le_iff_dvd ha_ne0 hprod_ne0]
  intro p
  by_cases hp_in : p ∈ a.primeFactors
  · rcases Nat.mem_primeFactors.mp hp_in with ⟨hpp, hp_dvd, _⟩
    have hp3 : 3 ≤ p := by
      rcases hpp.eq_two_or_odd with rfl | _
      · exfalso; omega
      · have := hpp.two_le; omega
    have hp_le : p ≤ A := (Nat.le_of_dvd ha1 hp_dvd).trans haA
    have hpS : p ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hp3, by omega⟩, hpp⟩
    have hfac_leA : a.factorization p ≤ E := by
      have hpow_le : a.factorization p < p ^ (a.factorization p) :=
        Nat.lt_pow_self hpp.one_lt
      have hpow_dvd : p ^ (a.factorization p) ≤ a :=
        Nat.le_of_dvd ha1 (Nat.ordProj_dvd a p)
      omega
    have hprod_split : (∏ q ∈ S, q ^ E) = p ^ E * ∏ q ∈ S.erase p, q ^ E :=
      (Finset.mul_prod_erase S (fun q => q ^ E) hpS).symm
    have hE_le : E ≤ (∏ q ∈ S, q ^ E).factorization p := by
      rw [hprod_split,
        Nat.factorization_mul (pow_ne_zero E hpp.ne_zero)
          (Finset.prod_ne_zero_iff.mpr fun q hq =>
            pow_ne_zero E (Finset.mem_filter.mp (Finset.mem_erase.mp hq).2).2.ne_zero),
        Finsupp.add_apply, hpp.factorization_pow, Finsupp.single_eq_same]
      omega
    exact hfac_leA.trans hE_le
  · have hfa0 : a.factorization p = 0 := by
      rw [Nat.mem_primeFactors] at hp_in
      by_cases hpp : Nat.Prime p
      · exact Nat.factorization_eq_zero_of_not_dvd fun hdvd => hp_in ⟨hpp, hdvd, ha_ne0⟩
      · exact Nat.factorization_eq_zero_of_not_prime a hpp
    rw [hfa0]; exact Nat.zero_le _

private lemma sum_divisors_prod_pow_abs_hTwinKernel_div_sqrt_le (P E : ℕ) :
    (∑ a ∈ (∏ p ∈ (Finset.Ico 3 P).filter Nat.Prime, p ^ E).divisors,
      |hTwinKernel a| / Real.sqrt (a : ℝ)) ≤ Real.exp 20 := by
  let S := (Finset.Ico 3 P).filter Nat.Prime
  have hS : ∀ p ∈ S, Nat.Prime p := fun _ hp => (Finset.mem_filter.mp hp).2
  have hmult := sum_divisors_prod_pow_multiplicative_p52 hS E
    (f := fun a => |hTwinKernel a| / Real.sqrt (a : ℝ))
    (by simp [hTwinKernel_one])
    (fun a b hcop => by
      rw [hTwinKernel_mul_of_coprime hcop, abs_mul, Nat.cast_mul,
        Real.sqrt_mul (Nat.cast_nonneg a)]
      ring)
  rw [hmult]
  by_cases hP3 : P ≤ 3
  · have hempty : S = ∅ := by
      dsimp [S]; rw [Finset.Ico_eq_empty (by omega)]; simp
    rw [hempty, Finset.prod_empty, ← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by norm_num)
  · have hP4 : 3 < P := not_le.mp hP3
    have hfac_exp : ∀ p ∈ S,
        (∑ j ∈ Finset.range (E + 1), |hTwinKernel (p ^ j)| / Real.sqrt ((p ^ j : ℕ) : ℝ)) ≤
          Real.exp (10 * (1 / Real.sqrt (((p - 1 : ℕ) : ℝ)) - 1 / Real.sqrt (p : ℝ))) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hIco, hpp⟩
      have hp3 : 3 ≤ p := (Finset.mem_Ico.mp hIco).1
      have hp3_r : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
      have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
      have hpm1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      have hsp_gt : (3 / 2 : ℝ) < Real.sqrt (p : ℝ) := by
        have hsq : (3 / 2 : ℝ) ^ 2 < (p : ℝ) := by nlinarith
        exact (Real.lt_sqrt (by norm_num)).mpr hsq
      have hsp_pos : 0 < Real.sqrt (p : ℝ) := by linarith
      have hspm1_ge : (1 / 3 : ℝ) * Real.sqrt (p : ℝ) ≤ Real.sqrt (p : ℝ) - 1 := by linarith
      have hspm1_pos : 0 < Real.sqrt (p : ℝ) - 1 := by linarith
      have hgeom_le :
          (∑ j ∈ Finset.range E, (1 / Real.sqrt (p : ℝ)) ^ (j + 1)) ≤
            1 / (Real.sqrt (p : ℝ) - 1) := by
        set r : ℝ := 1 / Real.sqrt (p : ℝ)
        have hr_nn : 0 ≤ r := by positivity
        have hr_lt1 : r < 1 := by
          dsimp [r]; rw [div_lt_one hsp_pos]; linarith
        have h1mr_pos : 0 < 1 - r := by linarith
        have htel : ∀ M : ℕ, (1 - r) * (∑ j ∈ Finset.range M, r ^ (j + 1)) = r * (1 - r ^ M) := by
          intro M
          induction M with
          | zero => simp
          | succ m ihm =>
            rw [Finset.sum_range_succ, mul_add, ihm, pow_succ]; ring
        have hle_r : (1 - r) * (∑ j ∈ Finset.range E, r ^ (j + 1)) ≤ r := by
          rw [htel E]
          exact mul_le_of_le_one_right hr_nn (by linarith [pow_nonneg hr_nn E])
        have hdiv : (∑ j ∈ Finset.range E, r ^ (j + 1)) ≤ r / (1 - r) :=
          (le_div_iff₀' h1mr_pos).mpr hle_r
        have hreq : r / (1 - r) = 1 / (Real.sqrt (p : ℝ) - 1) := by
          dsimp [r]; field_simp [hsp_pos.ne', hspm1_pos.ne', h1mr_pos.ne']
        rwa [hreq] at hdiv
      have hsqrt_pow_p : ∀ n : ℕ, Real.sqrt (((p : ℝ)) ^ n) = (Real.sqrt (p : ℝ)) ^ n := by
        intro n
        induction n with
        | zero => simp
        | succ n ihn =>
          rw [pow_succ, Real.sqrt_mul (pow_nonneg hp_pos.le n), ihn, pow_succ]
      have hsum_split :
          (∑ j ∈ Finset.range (E + 1), |hTwinKernel (p ^ j)| / Real.sqrt ((p ^ j : ℕ) : ℝ)) =
            1 + (1 / ((p : ℝ) - 1)) *
              (∑ j ∈ Finset.range E, (1 / Real.sqrt (p : ℝ)) ^ (j + 1)) := by
        rw [Finset.sum_range_succ']
        simp only [pow_zero, hTwinKernel_one, abs_one, Nat.cast_one, Real.sqrt_one, div_one,
          add_comm _ (1 : ℝ)]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hTwinKernel_prime_pow hpp hp3, ite_false_p52 (Nat.succ_ne_zero j),
          abs_div, abs_neg, abs_one, abs_of_pos hpm1_pos, Nat.cast_pow,
          hsqrt_pow_p (j + 1), one_div_pow]
        ring
      have hterm_le :
          (1 / ((p : ℝ) - 1)) * (1 / (Real.sqrt (p : ℝ) - 1)) ≤
            10 * (1 / Real.sqrt (((p - 1 : ℕ) : ℝ)) - 1 / Real.sqrt (p : ℝ)) := by
        have hpm1_ge : (2 / 3 : ℝ) * (p : ℝ) ≤ (p : ℝ) - 1 := by linarith
        have hstep1 :
            (1 / ((p : ℝ) - 1)) * (1 / (Real.sqrt (p : ℝ) - 1)) ≤
              5 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
          have hden : (1 / 5 : ℝ) * ((p : ℝ) * Real.sqrt (p : ℝ)) ≤
              ((p : ℝ) - 1) * (Real.sqrt (p : ℝ) - 1) := by
            have hm := mul_le_mul hpm1_ge hspm1_ge (by positivity) hpm1_pos.le
            nlinarith
          rw [one_div_mul_one_div, div_le_div_iff₀ (mul_pos hpm1_pos hspm1_pos) (by positivity)]
          nlinarith
        have hcast_pm1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
        have hspm1_cast_pos : 0 < Real.sqrt (((p - 1 : ℕ) : ℝ)) :=
          Real.sqrt_pos.mpr (by rw [hcast_pm1]; exact hpm1_pos)
        have hstep2 :
            1 / ((p : ℝ) * Real.sqrt (p : ℝ)) ≤
              2 * (1 / Real.sqrt (((p - 1 : ℕ) : ℝ)) - 1 / Real.sqrt (p : ℝ)) := by
          have hsub_eq :
              1 / Real.sqrt (((p - 1 : ℕ) : ℝ)) - 1 / Real.sqrt (p : ℝ) =
                1 / (Real.sqrt (((p - 1 : ℕ) : ℝ)) * Real.sqrt (p : ℝ) *
                  (Real.sqrt (p : ℝ) + Real.sqrt (((p - 1 : ℕ) : ℝ)))) := by
            have hsum_pos : 0 < Real.sqrt (p : ℝ) + Real.sqrt (((p - 1 : ℕ) : ℝ)) := by positivity
            have hdiff_sq :
                (Real.sqrt (p : ℝ) - Real.sqrt (((p - 1 : ℕ) : ℝ))) *
                  (Real.sqrt (p : ℝ) + Real.sqrt (((p - 1 : ℕ) : ℝ))) = 1 := by
              have h1 : (Real.sqrt (p : ℝ)) ^ 2 = (p : ℝ) := Real.sq_sqrt hp_pos.le
              have h2 : (Real.sqrt (((p - 1 : ℕ) : ℝ))) ^ 2 = (p : ℝ) - 1 := by
                rw [Real.sq_sqrt (by positivity), hcast_pm1]
              nlinarith
            field_simp [hspm1_cast_pos.ne', hsp_pos.ne', hsum_pos.ne']
            linarith
          rw [hsub_eq]
          have hden_pos :
              0 < Real.sqrt (((p - 1 : ℕ) : ℝ)) * Real.sqrt (p : ℝ) *
                (Real.sqrt (p : ℝ) + Real.sqrt (((p - 1 : ℕ) : ℝ))) := by positivity
          rw [mul_one_div, div_le_div_iff₀ (mul_pos hp_pos hsp_pos) hden_pos]
          have hle_sp : Real.sqrt (((p - 1 : ℕ) : ℝ)) ≤ Real.sqrt (p : ℝ) :=
            Real.sqrt_le_sqrt (by rw [hcast_pm1]; linarith)
          have hsqp : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) :=
            Real.mul_self_sqrt hp_pos.le
          have hprod1 :
              Real.sqrt (((p - 1 : ℕ) : ℝ)) * Real.sqrt (p : ℝ) ≤ (p : ℝ) := by
            calc Real.sqrt (((p - 1 : ℕ) : ℝ)) * Real.sqrt (p : ℝ)
                ≤ Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) :=
                  mul_le_mul_of_nonneg_right hle_sp hsp_pos.le
              _ = (p : ℝ) := hsqp
          have hprod2 :
              Real.sqrt (p : ℝ) + Real.sqrt (((p - 1 : ℕ) : ℝ)) ≤ 2 * Real.sqrt (p : ℝ) := by
            linarith
          have hmul12 := mul_le_mul hprod1 hprod2 (by positivity) hp_pos.le
          linarith
        calc (1 / ((p : ℝ) - 1)) * (1 / (Real.sqrt (p : ℝ) - 1))
            ≤ 5 * (1 / ((p : ℝ) * Real.sqrt (p : ℝ))) := hstep1.trans_eq (by ring)
          _ ≤ 5 * (2 * (1 / Real.sqrt (((p - 1 : ℕ) : ℝ)) - 1 / Real.sqrt (p : ℝ))) :=
              mul_le_mul_of_nonneg_left hstep2 (by norm_num)
          _ = 10 * (1 / Real.sqrt (((p - 1 : ℕ) : ℝ)) - 1 / Real.sqrt (p : ℝ)) := by ring
      rw [hsum_split]
      have h1 :
          1 + (1 / ((p : ℝ) - 1)) * (∑ j ∈ Finset.range E, (1 / Real.sqrt (p : ℝ)) ^ (j + 1)) ≤
            1 + 10 * (1 / Real.sqrt (((p - 1 : ℕ) : ℝ)) - 1 / Real.sqrt (p : ℝ)) := by
        have hm := mul_le_mul_of_nonneg_left hgeom_le (by positivity : 0 ≤ 1 / ((p : ℝ) - 1))
        linarith
      exact h1.trans (Real.add_one_le_exp _ |>.trans_eq' (add_comm _ _))
    have hprod_le :
        (∏ p ∈ S, (∑ j ∈ Finset.range (E + 1),
          |hTwinKernel (p ^ j)| / Real.sqrt ((p ^ j : ℕ) : ℝ))) ≤
        ∏ p ∈ S, Real.exp (10 * (1 / Real.sqrt (((p - 1 : ℕ) : ℝ)) - 1 / Real.sqrt (p : ℝ))) := by
      have hind_prod : ∀ T : Finset ℕ, T ⊆ S →
          (∏ p ∈ T, (∑ j ∈ Finset.range (E + 1),
            |hTwinKernel (p ^ j)| / Real.sqrt ((p ^ j : ℕ) : ℝ))) ≤
          ∏ p ∈ T, Real.exp (10 * (1 / Real.sqrt (((p - 1 : ℕ) : ℝ)) - 1 / Real.sqrt (p : ℝ))) := by
        intro T
        induction T using Finset.induction_on with
        | empty => intro _; simp
        | @insert q U hqU ihU =>
          intro hsubT
          have hqS : q ∈ S := hsubT (Finset.mem_insert_self q U)
          have hUS : U ⊆ S := fun x hx => hsubT (Finset.mem_insert_of_mem hx)
          rw [Finset.prod_insert hqU, Finset.prod_insert hqU]
          exact mul_le_mul (hfac_exp q hqS) (ihU hUS)
            (Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
            (Real.exp_pos _).le
      exact hind_prod S (Finset.Subset.refl S)
    refine hprod_le.trans ?_
    rw [← Real.exp_sum]
    refine Real.exp_le_exp.mpr ?_
    have hsub_ico : S ⊆ Finset.Ico 3 P := Finset.filter_subset _ _
    have hterm_nn : ∀ m ∈ Finset.Ico 3 P,
        0 ≤ 10 * (1 / Real.sqrt (((m - 1 : ℕ) : ℝ)) - 1 / Real.sqrt (m : ℝ)) := by
      intro m hm
      have hm3 : 3 ≤ m := (Finset.mem_Ico.mp hm).1
      have hle : Real.sqrt (((m - 1 : ℕ) : ℝ)) ≤ Real.sqrt (m : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast (show m - 1 ≤ m by omega))
      have hpos : 0 < Real.sqrt (((m - 1 : ℕ) : ℝ)) :=
        Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
      have hdiv : 1 / Real.sqrt (m : ℝ) ≤ 1 / Real.sqrt (((m - 1 : ℕ) : ℝ)) :=
        one_div_le_one_div_of_le hpos hle
      linarith
    have hsum_ico :
        (∑ m ∈ Finset.Ico 3 P,
          10 * (1 / Real.sqrt (((m - 1 : ℕ) : ℝ)) - 1 / Real.sqrt (m : ℝ))) ≤ 20 := by
      have htele_ico : ∀ M : ℕ, 3 ≤ M →
          (∑ m ∈ Finset.Ico 3 M,
            10 * (1 / Real.sqrt (((m - 1 : ℕ) : ℝ)) - 1 / Real.sqrt (m : ℝ))) =
          10 * (1 / Real.sqrt ((2 : ℝ)) - 1 / Real.sqrt (((M - 1 : ℕ) : ℝ))) := by
        intro M hM
        induction M, hM using Nat.le_induction with
        | base => simp
        | succ k hk ih =>
          rw [Finset.sum_Ico_succ_top hk, ih]
          have hsub1 : k + 1 - 1 = k := by omega
          rw [hsub1]; ring
      rw [htele_ico P hP4.le]
      have hs2_ge1 : (1 : ℝ) ≤ Real.sqrt (2 : ℝ) := by
        rw [Real.le_sqrt zero_le_one (by norm_num)]; norm_num
      have hs2_inv : 1 / Real.sqrt (2 : ℝ) ≤ 1 := div_le_one_of_le₀ hs2_ge1 (by positivity)
      have hpos_end : 0 ≤ 1 / Real.sqrt (((P - 1 : ℕ) : ℝ)) := by positivity
      linarith
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub_ico fun m hm _ => hterm_nn m hm).trans
      hsum_ico

/-- Explicit `O(1 / √A)` convergence of partial sums `∑_{1 ≤ a ≤ A} hTwinKernel a / a` to
`twinPrimeConstantC2` (with zero `tsum` prerequisites). -/
theorem abs_sum_Icc_hTwinKernel_div_sub_twinPrimeConstantC2_le {A : ℕ} (hA : 1 ≤ A) :
    |(∑ a ∈ Finset.Icc 1 A, hTwinKernel a / (a : ℝ)) - twinPrimeConstantC2| ≤
      Real.exp 20 / Real.sqrt (A : ℝ) := by
  have hA_pos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr hA
  have hsqrtA_pos : 0 < Real.sqrt (A : ℝ) := Real.sqrt_pos.mpr hA_pos
  -- Step 1: For every `P > A` and `E ≥ A`, compare `Icc 1 A` with `Box(P, E)`:
  have hbox_gap : ∀ P E : ℕ, A < P → A ≤ E →
      |(∑ a ∈ Finset.Icc 1 A, hTwinKernel a / (a : ℝ)) -
        (∑ a ∈ (∏ p ∈ (Finset.Ico 3 P).filter Nat.Prime, p ^ E).divisors,
          hTwinKernel a / (a : ℝ))| ≤
      Real.exp 20 / Real.sqrt (A : ℝ) := by
    intro P E hAP hAE
    let Box := (∏ p ∈ (Finset.Ico 3 P).filter Nat.Prime, p ^ E).divisors
    let OddHead := (Finset.Icc 1 A).filter (fun a => a % 2 = 1)
    have hhead_eq :
        (∑ a ∈ Finset.Icc 1 A, hTwinKernel a / (a : ℝ)) =
          ∑ a ∈ OddHead, hTwinKernel a / (a : ℝ) := by
      dsimp [OddHead]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases hod : a % 2 = 1
      · rw [ite_true_p52 hod]
      · have hev : a % 2 = 0 := by omega
        rw [ite_false_p52 hod, hTwinKernel_even hev, zero_div]
    have hsub_box : OddHead ⊆ Box := by
      intro a ha
      rcases Finset.mem_filter.mp ha with ⟨haIcc, ha_odd⟩
      exact odd_mem_divisors_prod_pow_p52 haIcc ha_odd hAP hAE
    rw [hhead_eq]
    have hdiff_sdiff :
        (∑ a ∈ Box, hTwinKernel a / (a : ℝ)) - (∑ a ∈ OddHead, hTwinKernel a / (a : ℝ)) =
          ∑ a ∈ Box \ OddHead, hTwinKernel a / (a : ℝ) :=
      Finset.sum_sdiff_eq_sub hsub_box |>.symm
    rw [abs_sub_comm, hdiff_sdiff]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have htail_rpow :
        (∑ a ∈ Box \ OddHead, |hTwinKernel a / (a : ℝ)|) ≤
          (1 / Real.sqrt (A : ℝ)) * (∑ a ∈ Box, |hTwinKernel a| / Real.sqrt (a : ℝ)) := by
      calc ∑ a ∈ Box \ OddHead, |hTwinKernel a / (a : ℝ)|
          ≤ ∑ a ∈ Box \ OddHead, ((1 / Real.sqrt (A : ℝ)) * (|hTwinKernel a| / Real.sqrt (a : ℝ))) := by
            refine Finset.sum_le_sum fun a ha => ?_
            rcases Finset.mem_sdiff.mp ha with ⟨haBox, hnotHead⟩
            by_cases ha_ev : a % 2 = 0
            · simp [hTwinKernel_even ha_ev]
            · have ha_odd : a % 2 = 1 := by omega
              have ha_pos_nat : 1 ≤ a :=
                Nat.pos_of_ne_zero fun h0 => by subst h0; simp at ha_odd
              have ha_gtA : A < a := by
                by_contra hle
                exact hnotHead (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha_pos_nat, by omega⟩, ha_odd⟩)
              have ha_pos_r : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha_pos_nat
              have hsq_le : Real.sqrt (A : ℝ) ≤ Real.sqrt (a : ℝ) :=
                Real.sqrt_le_sqrt (Nat.cast_le.mpr ha_gtA.le)
              have ha_decomp : (a : ℝ) = Real.sqrt (a : ℝ) * Real.sqrt (a : ℝ) :=
                (Real.mul_self_sqrt ha_pos_r.le).symm
              rw [abs_div, abs_of_pos ha_pos_r]
              have hinv_le : 1 / Real.sqrt (a : ℝ) ≤ 1 / Real.sqrt (A : ℝ) :=
                one_div_le_one_div_of_le hsqrtA_pos hsq_le
              calc |hTwinKernel a| / (a : ℝ)
                  = (1 / Real.sqrt (a : ℝ)) * (|hTwinKernel a| / Real.sqrt (a : ℝ)) := by
                    conv_lhs => rw [ha_decomp]
                    ring
                _ ≤ (1 / Real.sqrt (A : ℝ)) * (|hTwinKernel a| / Real.sqrt (a : ℝ)) :=
                    mul_le_mul_of_nonneg_right hinv_le (by positivity)
        _ = (1 / Real.sqrt (A : ℝ)) * (∑ a ∈ Box \ OddHead, |hTwinKernel a| / Real.sqrt (a : ℝ)) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (1 / Real.sqrt (A : ℝ)) * (∑ a ∈ Box, |hTwinKernel a| / Real.sqrt (a : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ => by positivity)
              (by positivity)
    calc ∑ a ∈ Box \ OddHead, |hTwinKernel a / (a : ℝ)|
        ≤ (1 / Real.sqrt (A : ℝ)) * (∑ a ∈ Box, |hTwinKernel a| / Real.sqrt (a : ℝ)) := htail_rpow
      _ ≤ (1 / Real.sqrt (A : ℝ)) * Real.exp 20 :=
          mul_le_mul_of_nonneg_left (sum_divisors_prod_pow_abs_hTwinKernel_div_sqrt_le P E)
            (by positivity)
      _ = Real.exp 20 / Real.sqrt (A : ℝ) := by ring
  -- Step 2: Evaluate `∑_{a ∈ Box(P, E)} hTwinKernel a / a` in closed form and send `E → ∞`, `P → ∞`:
  have hbox_tendsto_P : ∀ P : ℕ, A < P →
      Tendsto
        (fun E : ℕ =>
          ∑ a ∈ (∏ p ∈ (Finset.Ico 3 P).filter Nat.Prime, p ^ E).divisors,
            hTwinKernel a / (a : ℝ))
        atTop (𝓝 (partialTwinPrimeConstantC2 P)) := by
    intro P _
    let S := (Finset.Ico 3 P).filter Nat.Prime
    have hS : ∀ p ∈ S, Nat.Prime p := fun _ hp => (Finset.mem_filter.mp hp).2
    have hclosed : ∀ E : ℕ,
        (∑ a ∈ (∏ p ∈ S, p ^ E).divisors, hTwinKernel a / (a : ℝ)) =
          ∏ p ∈ S, (1 - (1 / (((p : ℝ) - 1) ^ 2)) * (1 - (1 / (p : ℝ)) ^ E)) := by
      intro E
      rw [sum_divisors_prod_pow_multiplicative_p52 hS E
        (f := fun a => hTwinKernel a / (a : ℝ))
        (by simp [hTwinKernel_one])
        (fun a b hcop => by rw [hTwinKernel_mul_of_coprime hcop, Nat.cast_mul]; ring)]
      refine Finset.prod_congr rfl fun p hp => ?_
      rcases Finset.mem_filter.mp hp with ⟨hIco, hpp⟩
      have hp3 : 3 ≤ p := (Finset.mem_Ico.mp hIco).1
      have hp3_r : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
      have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
      have hpm1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      set r : ℝ := 1 / (p : ℝ)
      have h1mr_ne : 1 - r ≠ 0 := by dsimp [r]; field_simp [hp_pos.ne']; linarith
      have htel : (1 - r) * (∑ j ∈ Finset.range E, r ^ (j + 1)) = r * (1 - r ^ E) := by
        induction E with
        | zero => simp
        | succ m ihm => rw [Finset.sum_range_succ, mul_add, ihm, pow_succ]; ring
      have hgeom : (∑ j ∈ Finset.range E, r ^ (j + 1)) = (1 - r ^ E) / ((p : ℝ) - 1) := by
        have h1 : (∑ j ∈ Finset.range E, r ^ (j + 1)) = (r * (1 - r ^ E)) / (1 - r) :=
          eq_div_of_mul_eq h1mr_ne (by rw [mul_comm]; exact htel)
        rw [h1]; dsimp [r]; field_simp [hp_pos.ne', hpm1_pos.ne', h1mr_ne]
      rw [Finset.sum_range_succ']
      simp only [pow_zero, hTwinKernel_one, Nat.cast_one, div_one, add_comm _ (1 : ℝ)]
      have hsum_eq :
          (∑ j ∈ Finset.range E, hTwinKernel (p ^ (j + 1)) / ((p ^ (j + 1) : ℕ) : ℝ)) =
            (-1 / ((p : ℝ) - 1)) * (∑ j ∈ Finset.range E, r ^ (j + 1)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hTwinKernel_prime_pow hpp hp3, ite_false_p52 (Nat.succ_ne_zero j), Nat.cast_pow]
        dsimp [r]; rw [one_div_pow]; ring
      rw [hsum_eq, hgeom]
      dsimp [r]; field_simp [hpm1_pos.ne']; ring
    rw [funext hclosed]
    unfold partialTwinPrimeConstantC2
    refine tendsto_finsetProd S fun p hp => ?_
    rcases Finset.mem_filter.mp hp with ⟨hIco, _⟩
    have hp3 : 3 ≤ p := (Finset.mem_Ico.mp hIco).1
    have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (show 1 < p by omega)
    have hr_lt1 : |(1 / (p : ℝ))| < 1 := by
      rw [abs_of_pos (by positivity), div_lt_one (by linarith)]; exact hp_gt1
    have hpow0 : Tendsto (fun E : ℕ => (1 / (p : ℝ)) ^ E) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_abs_lt_one hr_lt1
    have hlim :
        Tendsto
          (fun E : ℕ => 1 - (1 / (((p : ℝ) - 1) ^ 2)) * (1 - (1 / (p : ℝ)) ^ E))
          atTop
          (𝓝 (1 - (1 / (((p : ℝ) - 1) ^ 2)) * (1 - 0))) :=
      tendsto_const_nhds.sub
        (tendsto_const_nhds.mul (tendsto_const_nhds.sub hpow0))
    rwa [sub_zero, mul_one] at hlim
  have hP_gap : ∀ P : ℕ, A < P →
      |(∑ a ∈ Finset.Icc 1 A, hTwinKernel a / (a : ℝ)) - partialTwinPrimeConstantC2 P| ≤
        Real.exp 20 / Real.sqrt (A : ℝ) := by
    intro P hAP
    have htend :
        Tendsto
          (fun E : ℕ =>
            |(∑ a ∈ Finset.Icc 1 A, hTwinKernel a / (a : ℝ)) -
              (∑ a ∈ (∏ p ∈ (Finset.Ico 3 P).filter Nat.Prime, p ^ E).divisors,
                hTwinKernel a / (a : ℝ))|)
          atTop
          (𝓝 |(∑ a ∈ Finset.Icc 1 A, hTwinKernel a / (a : ℝ)) -
            partialTwinPrimeConstantC2 P|) :=
      (tendsto_const_nhds.sub (hbox_tendsto_P P hAP)).abs
    refine le_of_tendsto htend ?_
    filter_upwards [eventually_ge_atTop A] with E hAE
    exact hbox_gap P E hAP hAE
  have htend_C2 :
      Tendsto
        (fun P : ℕ =>
          |(∑ a ∈ Finset.Icc 1 A, hTwinKernel a / (a : ℝ)) - partialTwinPrimeConstantC2 P|)
        atTop
        (𝓝 |(∑ a ∈ Finset.Icc 1 A, hTwinKernel a / (a : ℝ)) - twinPrimeConstantC2|) :=
    (tendsto_const_nhds.sub tendsto_partialTwinPrimeConstantC2).abs
  refine le_of_tendsto htend_C2 ?_
  filter_upwards [eventually_gt_atTop A] with P hAP
  exact hP_gap P hAP

/-- Explicit upper bound `∑_{A < a ≤ D} |hTwinKernel a| / a ≤ Real.exp 20 / √A` for all `1 ≤ A ≤ D`. -/
private lemma sum_Ioc_abs_hTwinKernel_div_le {A D : ℕ} (hA : 1 ≤ A) (_hAD : A ≤ D) :
    (∑ a ∈ Finset.Ioc A D, |hTwinKernel a| / (a : ℝ)) ≤
      Real.exp 20 / Real.sqrt (A : ℝ) := by
  have hA_pos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr hA
  have hsqrtA_pos : 0 < Real.sqrt (A : ℝ) := Real.sqrt_pos.mpr hA_pos
  let Box := (∏ p ∈ (Finset.Ico 3 (D + 1)).filter Nat.Prime, p ^ D).divisors
  let OddTail := (Finset.Ioc A D).filter (fun a => a % 2 = 1)
  have htail_eq :
      (∑ a ∈ Finset.Ioc A D, |hTwinKernel a| / (a : ℝ)) =
        ∑ a ∈ OddTail, |hTwinKernel a| / (a : ℝ) := by
    dsimp [OddTail]; rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hod : a % 2 = 1
    · rw [ite_true_p52 hod]
    · have hev : a % 2 = 0 := by omega
      rw [ite_false_p52 hod, hTwinKernel_even hev, abs_zero, zero_div]
  have hsub_box : OddTail ⊆ Box := by
    intro a ha
    rcases Finset.mem_filter.mp ha with ⟨haIoc, ha_odd⟩
    rcases Finset.mem_Ioc.mp haIoc with ⟨ha_gt, ha_le⟩
    exact odd_mem_divisors_prod_pow_p52 (A := D)
      (Finset.mem_Icc.mpr ⟨by omega, ha_le⟩) ha_odd (Nat.lt_succ_self D) le_rfl
  rw [htail_eq]
  calc ∑ a ∈ OddTail, |hTwinKernel a| / (a : ℝ)
      ≤ ∑ a ∈ OddTail, ((1 / Real.sqrt (A : ℝ)) * (|hTwinKernel a| / Real.sqrt (a : ℝ))) := by
        refine Finset.sum_le_sum fun a ha => ?_
        rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp ha).1 with ⟨ha_gt, _⟩
        have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
        have hsq_le : Real.sqrt (A : ℝ) ≤ Real.sqrt (a : ℝ) :=
          Real.sqrt_le_sqrt (Nat.cast_le.mpr ha_gt.le)
        have hinv : 1 / Real.sqrt (a : ℝ) ≤ 1 / Real.sqrt (A : ℝ) :=
          one_div_le_one_div_of_le hsqrtA_pos hsq_le
        have hdecomp : (a : ℝ) = Real.sqrt (a : ℝ) * Real.sqrt (a : ℝ) :=
          (Real.mul_self_sqrt ha_pos.le).symm
        calc |hTwinKernel a| / (a : ℝ)
            = (1 / Real.sqrt (a : ℝ)) * (|hTwinKernel a| / Real.sqrt (a : ℝ)) := by
              conv_lhs => rw [hdecomp]
              ring
          _ ≤ (1 / Real.sqrt (A : ℝ)) * (|hTwinKernel a| / Real.sqrt (a : ℝ)) :=
              mul_le_mul_of_nonneg_right hinv (by positivity)
    _ = (1 / Real.sqrt (A : ℝ)) * (∑ a ∈ OddTail, |hTwinKernel a| / Real.sqrt (a : ℝ)) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (1 / Real.sqrt (A : ℝ)) * (∑ a ∈ Box, |hTwinKernel a| / Real.sqrt (a : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hsub_box fun _ _ _ => by positivity)
          (by positivity)
    _ ≤ (1 / Real.sqrt (A : ℝ)) * Real.exp 20 :=
        mul_le_mul_of_nonneg_left
          (sum_divisors_prod_pow_abs_hTwinKernel_div_sqrt_le (D + 1) D) (by positivity)
    _ = Real.exp 20 / Real.sqrt (A : ℝ) := by ring

/-- **Unconditional First-Principles Evaluation of the Odd Möbius–Totient Hinge Sum
(`∑_{1 ≤ d ≤ R, d odd} (μ(d) / φ(d)) log(R / d) → 2 * twinPrimeConstantC2`,
Addressing Early Draft Feedback #28, Suggestion 2 / Murty–Vatwani Lemma 3.4)**:
Proved unconditionally from `tendsto_goldstonYildirimOddSum` and `hTwinKernel` convolution without
unbounded-coefficient Tauberian assumptions. -/
theorem tendsto_oddMoebiusTotientHingeSum :
    Tendsto oddMoebiusTotientHingeSum atTop (𝓝 (2 * twinPrimeConstantC2)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨A, hA1, hA_big⟩ : ∃ A : ℕ, 1 ≤ A ∧ (24 * Real.exp 20 / ε) ^ 2 < (A : ℝ) := by
    have hnat : Tendsto (fun A : ℕ => (A : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    rcases ((eventually_ge_atTop 1).and
      (hnat.eventually_gt_atTop ((24 * Real.exp 20 / ε) ^ 2))).exists with ⟨A, h1, h2⟩
    exact ⟨A, h1, h2⟩
  have hA_pos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr hA1
  have hsqrtA_gt : 24 * Real.exp 20 / ε < Real.sqrt (A : ℝ) := by
    exact (Real.lt_sqrt (by positivity)).mpr hA_big
  have hsqrtA_pos : 0 < Real.sqrt (A : ℝ) := Real.sqrt_pos.mpr hA_pos
  have hexp_div_lt : Real.exp 20 / Real.sqrt (A : ℝ) < ε / 24 := by
    rw [div_lt_iff₀ hsqrtA_pos]
    have h1 := (div_lt_iff₀ hε).mp hsqrtA_gt
    linarith
  set M_head : ℝ := 1 + ∑ a ∈ Finset.Icc 1 A, |hTwinKernel a| / (a : ℝ)
  have hM_head_pos : 0 < M_head := by
    dsimp [M_head]
    have hnn : 0 ≤ ∑ a ∈ Finset.Icc 1 A, |hTwinKernel a| / (a : ℝ) :=
      Finset.sum_nonneg fun _ _ => by positivity
    linarith
  rcases (Metric.tendsto_atTop.mp tendsto_goldstonYildirimOddSum)
    (ε / (3 * M_head)) (by positivity) with ⟨Y₀, hY₀⟩
  refine ⟨max ((A : ℝ) + 1) (max 1 Y₀ * (A : ℝ)), fun R hR => ?_⟩
  have hR_geA1 : (A : ℝ) + 1 ≤ R := (le_max_left _ _).trans hR
  have hR_ge1 : (1 : ℝ) ≤ R := by linarith
  have hA_le_fl : A ≤ ⌊R⌋₊ := Nat.le_floor (by linarith)
  rw [Real.dist_eq, oddMoebiusTotientHingeSum_eq_sum_hTwinKernel hR_ge1]
  have hsplit : Finset.Icc 1 ⌊R⌋₊ = Finset.Icc 1 A ∪ Finset.Ioc A ⌊R⌋₊ := by
    ext a; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
  have hdisj : Disjoint (Finset.Icc 1 A) (Finset.Ioc A ⌊R⌋₊) := by
    rw [Finset.disjoint_left]; intro a h1 h2
    have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
  rw [hsplit, Finset.sum_union hdisj]
  set S_A : ℝ := ∑ a ∈ Finset.Icc 1 A, hTwinKernel a / (a : ℝ)
  have hdecomp :
      ((∑ a ∈ Finset.Icc 1 A, (hTwinKernel a / (a : ℝ)) * goldstonYildirimOddSum (R / (a : ℝ))) +
        (∑ a ∈ Finset.Ioc A ⌊R⌋₊,
          (hTwinKernel a / (a : ℝ)) * goldstonYildirimOddSum (R / (a : ℝ)))) -
        2 * twinPrimeConstantC2 =
      (∑ a ∈ Finset.Icc 1 A,
        (hTwinKernel a / (a : ℝ)) * (goldstonYildirimOddSum (R / (a : ℝ)) - 2)) +
      (∑ a ∈ Finset.Ioc A ⌊R⌋₊,
        (hTwinKernel a / (a : ℝ)) * goldstonYildirimOddSum (R / (a : ℝ))) +
      2 * (S_A - twinPrimeConstantC2) := by
    dsimp [S_A]
    have h1 :
        (∑ a ∈ Finset.Icc 1 A,
          (hTwinKernel a / (a : ℝ)) * (goldstonYildirimOddSum (R / (a : ℝ)) - 2)) =
        (∑ a ∈ Finset.Icc 1 A,
          (hTwinKernel a / (a : ℝ)) * goldstonYildirimOddSum (R / (a : ℝ))) -
        2 * (∑ a ∈ Finset.Icc 1 A, hTwinKernel a / (a : ℝ)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      ring
    linarith
  rw [hdecomp]
  have h1_bound :
      |∑ a ∈ Finset.Icc 1 A,
        (hTwinKernel a / (a : ℝ)) * (goldstonYildirimOddSum (R / (a : ℝ)) - 2)| < ε / 3 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ?_
    calc ∑ a ∈ Finset.Icc 1 A,
          |(hTwinKernel a / (a : ℝ)) * (goldstonYildirimOddSum (R / (a : ℝ)) - 2)|
        ≤ ∑ a ∈ Finset.Icc 1 A, (|hTwinKernel a| / (a : ℝ)) * (ε / (3 * M_head)) := by
          refine Finset.sum_le_sum fun a ha => ?_
          rcases Finset.mem_Icc.mp ha with ⟨ha1, haA⟩
          have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha1
          have hRa_ge : Y₀ ≤ R / (a : ℝ) := by
            have hYA : max 1 Y₀ * (A : ℝ) ≤ R := (le_max_right _ _).trans hR
            calc Y₀ ≤ max 1 Y₀ := le_max_right 1 Y₀
              _ = (max 1 Y₀ * (A : ℝ)) / (A : ℝ) := by field_simp [hA_pos.ne']
              _ ≤ R / (A : ℝ) := div_le_div_of_nonneg_right hYA hA_pos.le
              _ ≤ R / (a : ℝ) :=
                  div_le_div_of_nonneg_left (by linarith) ha_pos (Nat.cast_le.mpr haA)
          have hclose := (hY₀ (R / (a : ℝ)) hRa_ge).le
          rw [Real.dist_eq] at hclose
          rw [abs_mul, abs_div, abs_of_pos ha_pos]
          exact mul_le_mul_of_nonneg_left hclose (by positivity)
      _ = (∑ a ∈ Finset.Icc 1 A, |hTwinKernel a| / (a : ℝ)) * (ε / (3 * M_head)) :=
          (Finset.sum_mul _ _ _).symm
      _ < M_head * (ε / (3 * M_head)) := by
          refine mul_lt_mul_of_pos_right ?_ (by positivity)
          dsimp [M_head]; linarith
      _ = ε / 3 := by field_simp [hM_head_pos.ne']
  have h2_bound :
      |∑ a ∈ Finset.Ioc A ⌊R⌋₊,
        (hTwinKernel a / (a : ℝ)) * goldstonYildirimOddSum (R / (a : ℝ))| ≤
        8 * (Real.exp 20 / Real.sqrt (A : ℝ)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ a ∈ Finset.Ioc A ⌊R⌋₊,
          |(hTwinKernel a / (a : ℝ)) * goldstonYildirimOddSum (R / (a : ℝ))|
        ≤ ∑ a ∈ Finset.Ioc A ⌊R⌋₊, (|hTwinKernel a| / (a : ℝ)) * 8 := by
          refine Finset.sum_le_sum fun a ha => ?_
          have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by have := (Finset.mem_Ioc.mp ha).1; omega)
          rw [abs_mul, abs_div, abs_of_pos ha_pos]
          exact mul_le_mul_of_nonneg_left
            (abs_goldstonYildirimOddSum_le_eight (R / (a : ℝ))) (by positivity)
      _ = (∑ a ∈ Finset.Ioc A ⌊R⌋₊, |hTwinKernel a| / (a : ℝ)) * 8 :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (Real.exp 20 / Real.sqrt (A : ℝ)) * 8 :=
          mul_le_mul_of_nonneg_right (sum_Ioc_abs_hTwinKernel_div_le hA1 hA_le_fl) (by norm_num)
      _ = 8 * (Real.exp 20 / Real.sqrt (A : ℝ)) := by ring
  have h3_bound : |2 * (S_A - twinPrimeConstantC2)| ≤ 2 * (Real.exp 20 / Real.sqrt (A : ℝ)) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left (abs_sum_Icc_hTwinKernel_div_sub_twinPrimeConstantC2_le hA1)
      (by norm_num)
  have hsum_tri :
      |(∑ a ∈ Finset.Icc 1 A,
          (hTwinKernel a / (a : ℝ)) * (goldstonYildirimOddSum (R / (a : ℝ)) - 2)) +
        (∑ a ∈ Finset.Ioc A ⌊R⌋₊,
          (hTwinKernel a / (a : ℝ)) * goldstonYildirimOddSum (R / (a : ℝ))) +
        2 * (S_A - twinPrimeConstantC2)| ≤
      |∑ a ∈ Finset.Icc 1 A,
          (hTwinKernel a / (a : ℝ)) * (goldstonYildirimOddSum (R / (a : ℝ)) - 2)| +
        |∑ a ∈ Finset.Ioc A ⌊R⌋₊,
          (hTwinKernel a / (a : ℝ)) * goldstonYildirimOddSum (R / (a : ℝ))| +
        |2 * (S_A - twinPrimeConstantC2)| := by
    refine (abs_add_le _ _).trans ?_
    exact add_le_add (abs_add_le _ _) (le_refl _)
  linarith


/-! ### Part 2: Decoupled Single-Sequence Endpoint Hypotheses (`PintzEndpointPrimeBV θ_ord` &
`PintzEndpointShiftedLiouvilleBV ϑ`), Standalone Eq. (1.2)-Free Prefix Bridge, and Exact
Goldston–Yıldırım / Liouville–Square Hinge Decomposition -/

/-- **Single-Sequence Endpoint Prime Bombieri–Vinogradov Hypothesis (`arXiv:1004.1067`, Eq. (1.2))**:
Evaluated strictly at the endpoint `N` with literal main term `(N : ℝ) / φ(q)` (satisfied
unconditionally at `θ_ord = 1 / 2` by the classical Bombieri–Vinogradov theorem). -/
def PintzEndpointPrimeBV (θ_ord : ℝ) : Prop :=
  ∀ (ε : ℝ), 0 < ε → ∀ (A : ℕ),
    ∃ (C : ℝ) (E₁ : ℕ → ℕ → ℝ),
      0 < C ∧
      (∀ N q : ℕ, 1 ≤ q → ∀ a ∈ Finset.Icc 1 q, Nat.Coprime a q →
        |pintzEndpointPrimeAPDiscrepancy N q a| ≤ E₁ N q) ∧
      ∀ᶠ N : ℕ in Filter.atTop,
        let Q := ⌊(N : ℝ) ^ (θ_ord - ε)⌋₊
        (∑ q ∈ Finset.Icc 1 Q, E₁ N q) ≤ C * (N : ℝ) / (Real.log (N : ℝ)) ^ A

/-- **Single-Sequence Endpoint Shifted-Prime Liouville Bombieri–Vinogradov Hypothesis
(`arXiv:1004.1067`, Eq. (1.4) at `h = +2`)**:
Evaluated strictly at the endpoint `N` on `∑_{p ≤ N, p ≡ a (mod q)} λ(p + 2) log p` alone, with
zero prefix maximization and zero coupling to Eq. (1.2). -/
def PintzEndpointShiftedLiouvilleBV (ϑ : ℝ) : Prop :=
  ∀ (ε : ℝ), 0 < ε → ∀ (A : ℕ),
    ∃ (C : ℝ) (E₄ : ℕ → ℕ → ℝ),
      0 < C ∧
      (∀ N q : ℕ, 1 ≤ q → ∀ a ∈ Finset.Icc 1 q, Nat.Coprime a q →
        |pintzShiftedPrimeLiouvilleAddLogAPSum N q a| ≤ E₄ N q) ∧
      ∀ᶠ N : ℕ in Filter.atTop,
        let Q := ⌊(N : ℝ) ^ (ϑ - ε)⌋₊
        (∑ q ∈ Finset.Icc 1 Q, E₄ N q) ≤ C * (N : ℝ) / (Real.log (N : ℝ)) ^ A

/-- **Single-Sequence Prefix-Max Shifted-Prime Liouville Bombieri–Vinogradov Property**:
Uniform over all prefix cutoffs `y ∈ [1, x]` and reduced residue classes `a ∈ [1, q]` (`(a, q) = 1`). -/
def PintzPrefixShiftedLiouvilleBV (ϑ : ℝ) : Prop :=
  ∀ (ε : ℝ), 0 < ε → ∀ (A : ℕ),
    ∃ (C : ℝ) (M₄ : ℕ → ℕ → ℝ),
      0 < C ∧
      (∀ x q : ℕ, 1 ≤ q → ∀ y ∈ Finset.Icc 1 x, ∀ a ∈ Finset.Icc 1 q, Nat.Coprime a q →
        |pintzShiftedPrimeLiouvilleAddLogAPSum y q a| ≤ M₄ x q) ∧
      ∀ᶠ x : ℕ in Filter.atTop,
        let Q := ⌊(x : ℝ) ^ (ϑ - ε)⌋₊
        (∑ q ∈ Finset.Icc 1 Q, M₄ x q) ≤ C * (x : ℝ) / (Real.log (x : ℝ)) ^ A

theorem PintzEndpointPrimeBV.anti {θ₁ θ₂ : ℝ}
    (hle : θ₁ ≤ θ₂) (h : PintzEndpointPrimeBV θ₂) :
    PintzEndpointPrimeBV θ₁ := by
  intro ε hε A
  rcases h ε hε A with ⟨C, E₁, hC, hpt, hev⟩
  refine ⟨C, E₁, hC, hpt, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 1, hev] with N hN1 hN
  have hQ_le : ⌊(N : ℝ) ^ (θ₁ - ε)⌋₊ ≤ ⌊(N : ℝ) ^ (θ₂ - ε)⌋₊ :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hN1) (by linarith))
  have hnn : ∀ q ∈ Finset.Icc 1 ⌊(N : ℝ) ^ (θ₂ - ε)⌋₊, 0 ≤ E₁ N q := fun q hq =>
    (abs_nonneg _).trans
      (hpt N q (Finset.mem_Icc.mp hq).1 1
        (Finset.mem_Icc.mpr ⟨le_rfl, (Finset.mem_Icc.mp hq).1⟩) (Nat.coprime_one_left q))
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hQ_le)
    fun q hq _ => hnn q hq).trans hN

theorem PintzEndpointShiftedLiouvilleBV.anti {ϑ₁ ϑ₂ : ℝ}
    (hle : ϑ₁ ≤ ϑ₂) (h : PintzEndpointShiftedLiouvilleBV ϑ₂) :
    PintzEndpointShiftedLiouvilleBV ϑ₁ := by
  intro ε hε A
  rcases h ε hε A with ⟨C, E₄, hC, hpt, hev⟩
  refine ⟨C, E₄, hC, hpt, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 1, hev] with N hN1 hN
  have hQ_le : ⌊(N : ℝ) ^ (ϑ₁ - ε)⌋₊ ≤ ⌊(N : ℝ) ^ (ϑ₂ - ε)⌋₊ :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hN1) (by linarith))
  have hnn : ∀ q ∈ Finset.Icc 1 ⌊(N : ℝ) ^ (ϑ₂ - ε)⌋₊, 0 ≤ E₄ N q := fun q hq =>
    (abs_nonneg _).trans
      (hpt N q (Finset.mem_Icc.mp hq).1 1
        (Finset.mem_Icc.mpr ⟨le_rfl, (Finset.mem_Icc.mp hq).1⟩) (Nat.coprime_one_left q))
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hQ_le)
    fun q hq _ => hnn q hq).trans hN

/-- Exact logical decomposition of `PintzVerbatimTwoSequenceBV ϑ` into `PintzEndpointPrimeBV ϑ`
and `PintzEndpointShiftedLiouvilleBV ϑ`. -/
theorem pintzVerbatimTwoSequenceBV_iff_endpointPrime_and_shiftedLiouville (ϑ : ℝ) :
    PintzVerbatimTwoSequenceBV ϑ ↔
      PintzEndpointPrimeBV ϑ ∧ PintzEndpointShiftedLiouvilleBV ϑ := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro ε hε A
      rcases h ε hε A with ⟨C, E₁, _, hC, hpt, hev⟩
      exact ⟨C, E₁, hC, fun N q hq a ha hc => (hpt N q hq a ha hc).1, hev.mono fun _ hN => hN.1⟩
    · intro ε hε A
      rcases h ε hε A with ⟨C, _, E₄, hC, hpt, hev⟩
      exact ⟨C, E₄, hC, fun N q hq a ha hc => (hpt N q hq a ha hc).2, hev.mono fun _ hN => hN.2⟩
  · rintro ⟨h1, h4⟩ ε hε A
    rcases h1 ε hε A with ⟨C₁, E₁, hC₁, hpt₁, hev₁⟩
    rcases h4 ε hε A with ⟨C₄, E₄, hC₄, hpt₄, hev₄⟩
    refine ⟨max C₁ C₄, E₁, E₄, lt_of_lt_of_le hC₁ (le_max_left _ _),
      fun N q hq a ha hc => ⟨hpt₁ N q hq a ha hc, hpt₄ N q hq a ha hc⟩, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop 2, hev₁, hev₄] with N hN2 hE₁ hE₄
    have hlog_pos : 0 < (Real.log (N : ℝ)) ^ A :=
      pow_pos (Real.log_pos (by exact_mod_cast (show 1 < N by omega))) A
    have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    refine ⟨hE₁.trans ?_, hE₄.trans ?_⟩
    · exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left C₁ C₄) hN_nn) hlog_pos.le
    · exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right C₁ C₄) hN_nn) hlog_pos.le

private lemma card_Ioc_filter_mod_eq_le_p52 (u v q a : ℕ) (hq : 1 ≤ q) :
    ((Finset.Ioc u v).filter (fun n => n % q = a % q)).card ≤ (v - u) / q + 1 := by
  have h1 := Finset.card_le_card_of_injOn (fun n => (n - u) / q)
    (s := (Finset.Ioc u v).filter (fun n => n % q = a % q))
    (t := Finset.range ((v - u) / q + 1))
    (fun n hn => by
      have hnv : n ≤ v := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).2
      exact Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.sub_le_sub_right hnv u))))
    (fun n₁ hn₁ n₂ hn₂ hdiv => by
      dsimp only at hdiv
      have hu1 : u < n₁ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn₁).1).1
      have hu2 : u < n₂ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn₂).1).1
      have hm1 : n₁ % q = a % q := (Finset.mem_filter.mp hn₁).2
      have hm2 : n₂ % q = a % q := (Finset.mem_filter.mp hn₂).2
      have hd1 := Nat.div_add_mod (n₁ - u) q
      have hd2 := Nat.div_add_mod (n₂ - u) q
      set r₁ := (n₁ - u) % q
      set r₂ := (n₂ - u) % q
      have hr₁_lt : r₁ < q := Nat.mod_lt _ hq
      have hr₂_lt : r₂ < q := Nat.mod_lt _ hq
      have hn₁_eq : n₁ = q * ((n₁ - u) / q) + r₁ + u := by omega
      have hn₂_eq : n₂ = q * ((n₁ - u) / q) + r₂ + u := by rw [← hdiv] at hd2; omega
      rcases le_total r₁ r₂ with hle | hge
      · have hn_le : n₁ ≤ n₂ := by omega
        have hdiff_r : n₂ - n₁ = r₂ - r₁ := by omega
        have hmod_eq : n₁ % q = n₂ % q := hm1.trans hm2.symm
        have hg1 := Nat.div_add_mod n₁ q
        have hg2 := Nat.div_add_mod n₂ q
        have hq_le : n₁ / q ≤ n₂ / q := Nat.div_le_div_right hn_le
        have hmul_le : q * (n₁ / q) ≤ q * (n₂ / q) := Nat.mul_le_mul_left q hq_le
        have hdiff_q : n₂ - n₁ = q * (n₂ / q - n₁ / q) := by
          have hmul : q * (n₂ / q - n₁ / q) = q * (n₂ / q) - q * (n₁ / q) :=
            Nat.mul_sub_left_distrib q (n₂ / q) (n₁ / q)
          omega
        have hzero : n₂ / q - n₁ / q = 0 := by
          by_contra hpos
          have hge_q : q ≤ q * (n₂ / q - n₁ / q) := by
            simpa using Nat.mul_le_mul_left q (show 1 ≤ n₂ / q - n₁ / q by omega)
          omega
        have hzero_mul : q * (n₂ / q - n₁ / q) = 0 := by rw [hzero, mul_zero]
        omega
      · have hn_le : n₂ ≤ n₁ := by omega
        have hdiff_r : n₁ - n₂ = r₁ - r₂ := by omega
        have hmod_eq : n₁ % q = n₂ % q := hm1.trans hm2.symm
        have hg1 := Nat.div_add_mod n₁ q
        have hg2 := Nat.div_add_mod n₂ q
        have hq_le : n₂ / q ≤ n₁ / q := Nat.div_le_div_right hn_le
        have hmul_le : q * (n₂ / q) ≤ q * (n₁ / q) := Nat.mul_le_mul_left q hq_le
        have hdiff_q : n₁ - n₂ = q * (n₁ / q - n₂ / q) := by
          have hmul : q * (n₁ / q - n₂ / q) = q * (n₁ / q) - q * (n₂ / q) :=
            Nat.mul_sub_left_distrib q (n₁ / q) (n₂ / q)
          omega
        have hzero : n₁ / q - n₂ / q = 0 := by
          by_contra hpos
          have hge_q : q ≤ q * (n₁ / q - n₂ / q) := by
            simpa using Nat.mul_le_mul_left q (show 1 ≤ n₁ / q - n₂ / q by omega)
          omega
        have hzero_mul : q * (n₁ / q - n₂ / q) = 0 := by rw [hzero, mul_zero]
        omega)
  simpa using h1

private lemma log_pow_le_const_mul_rpow_p52 {δ : ℝ} (hδ : 0 < δ) (k : ℕ) {x : ℝ} (hx1 : 1 ≤ x) :
    (Real.log x) ^ k ≤ (max 1 ((k : ℝ) / δ)) ^ k * x ^ δ := by
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
  · simpa using Real.one_le_rpow hx1 hδ.le
  · have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
    have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx1
    have hk_pos_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
    set c : ℝ := δ / (k : ℝ)
    have hc_pos : 0 < c := div_pos hδ hk_pos_r
    have hexp : c * Real.log x ≤ Real.exp (c * Real.log x) :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp (c * Real.log x))
    have hrw : Real.exp (c * Real.log x) = x ^ c := by
      rw [Real.rpow_def_of_pos hx_pos, mul_comm]
    rw [hrw] at hexp
    have hpow : (c * Real.log x) ^ k ≤ (x ^ c) ^ k :=
      pow_le_pow_left₀ (mul_nonneg hc_pos.le hlog_nn) hexp k
    have hrpow_mul : (x ^ c) ^ k = x ^ δ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]
      congr 1; dsimp [c]; exact div_mul_cancel₀ δ hk_pos_r.ne'
    rw [mul_pow, hrpow_mul] at hpow
    have hcinv : ((k : ℝ) / δ) ^ k * c ^ k = 1 := by
      rw [← mul_pow]
      have h1 : ((k : ℝ) / δ) * c = 1 := by dsimp [c]; field_simp [hk_pos_r.ne', hδ.ne']
      rw [h1, one_pow]
    have h1 : (Real.log x) ^ k ≤ ((k : ℝ) / δ) ^ k * x ^ δ := by
      have hm := mul_le_mul_of_nonneg_left hpow (pow_nonneg (div_nonneg hk_pos_r.le hδ.le) k)
      calc (Real.log x) ^ k = (((k : ℝ) / δ) ^ k * c ^ k) * (Real.log x) ^ k := by
              rw [hcinv, one_mul]
        _ = ((k : ℝ) / δ) ^ k * (c ^ k * (Real.log x) ^ k) := by ring
        _ ≤ ((k : ℝ) / δ) ^ k * x ^ δ := hm
    exact h1.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (div_nonneg hk_pos_r.le hδ.le) (le_max_right 1 _) k)
      (Real.rpow_nonneg hx_pos.le _))

private lemma sum_Icc_inv_le_one_add_log_p52 {Q : ℕ} (hQ : 1 ≤ Q) :
    (∑ q ∈ Finset.Icc 1 Q, (1 : ℝ) / (q : ℝ)) ≤ 1 + Real.log (Q : ℝ) := by
  induction Q, hQ using Nat.le_induction with
  | base =>
    have h1 : Finset.Icc 1 1 = {1} := rfl
    rw [h1, Finset.sum_singleton]; simp
  | succ m hm ih =>
    have hsp : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext q; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsp, Finset.sum_insert (by simp)]
    have hgap := (log_succ_sub_log_bounds hm).1
    linarith

private lemma le_fold_max_zero_p52 {α : Type*} (s : Finset α) (g : α → ℝ) :
    ∀ z ∈ s, g z ≤ s.fold max 0 g := by
  induction s using Finset.induction_on with
  | empty => intro _ hz; exact False.elim (Finset.notMem_empty _ hz)
  | @insert a t ha ih =>
    intro z hz
    rw [Finset.fold_insert ha]
    rcases Finset.mem_insert.mp hz with rfl | hzt
    · exact le_max_left _ _
    · exact (ih z hzt).trans (le_max_right _ _)

private lemma fold_max_zero_nonneg_p52 {α : Type*} (s : Finset α) (g : α → ℝ)
    (hg : ∀ z ∈ s, 0 ≤ g z) : 0 ≤ s.fold max 0 g := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.fold_insert ha]
    exact le_max_of_le_left (hg a (Finset.mem_insert_self a t))

private lemma exists_grid_bracket_Ico_p52 {x K y : ℕ} (hK : 1 ≤ K)
    (hy_gt : x / K < y) (hy_le : y ≤ x) :
    ∃ k ∈ Finset.Ico 1 K, (k * x) / K ≤ y ∧ y ≤ ((k + 1) * x) / K := by
  have hclaim : ∀ m : ℕ, 1 ≤ m → m ≤ K → y ≤ (m * x) / K →
      ∃ k ∈ Finset.Ico 1 K, (k * x) / K ≤ y ∧ y ≤ ((k + 1) * x) / K := by
    intro m
    induction m with
    | zero => intro hm; omega
    | succ m ih =>
      intro hm1 hmK hym
      rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos
      · simp only [Nat.zero_add, one_mul] at hym; omega
      · by_cases hle : y ≤ (m * x) / K
        · rcases ih hm_pos (by omega) hle with ⟨k, hk, h1, h2⟩
          exact ⟨k, hk, h1, h2⟩
        · exact ⟨m, Finset.mem_Ico.mpr ⟨hm_pos, by omega⟩, by omega, hym⟩
  have htop : (K * x) / K = x := Nat.mul_div_right x (by omega : 0 < K)
  exact hclaim K hK le_rfl (by rwa [htop])

private lemma abs_liouvilleSign_real_eq_one_p52 (n : ℕ) :
    |(liouvilleSign n : ℝ)| = 1 := by
  have hsq : ((liouvilleSign n : ℤ) : ℝ) ^ 2 = 1 := by
    have hz := liouvilleSign_sq n
    exact_mod_cast (show liouvilleSign n ^ 2 = 1 by rw [sq]; exact hz)
  have h1 : |(liouvilleSign n : ℝ)| ^ 2 = 1 ^ 2 := by rw [sq_abs, one_pow]; exact hsq
  exact (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp h1

/-- **Standalone Eq. (1.2)-Free Endpoint-to-Prefix Bridge for Shifted-Prime Liouville Sums**:
For every `0 < ϑ ≤ 1`, `PintzEndpointShiftedLiouvilleBV ϑ` **alone** (without assuming Eq. (1.2)
at level `ϑ`) implies `PintzPrefixShiftedLiouvilleBV ϑ`, bounding intermediate progression
slices `(y_k, y]` directly via `card_Ioc_filter_mod_eq_le_p52` (`≤ (y - y_k) / q + 1`) and
absorbing the `+ 1` remainder across `q ≤ x^{ϑ - ε₀} ≤ x^{1 - ε₀}` with polynomial saving `x^{-ε₀}`. -/
theorem pintzEndpointShiftedLiouvilleBV_implies_prefixBV {ϑ : ℝ}
    (hϑ_pos : 0 < ϑ) (hϑ_le1 : ϑ ≤ 1)
    (hend : PintzEndpointShiftedLiouvilleBV ϑ) :
    PintzPrefixShiftedLiouvilleBV ϑ := by
  intro ε hε A
  set ε₀ : ℝ := min ε (ϑ / 2)
  have hε₀_pos : 0 < ε₀ := lt_min hε (half_pos hϑ_pos)
  have hε₀_le_ε : ε₀ ≤ ε := min_le_left _ _
  have hε₀_le_half_ϑ : ε₀ ≤ ϑ / 2 := min_le_right _ _
  have hε₀_le_half : ε₀ ≤ 1 / 2 := hε₀_le_half_ϑ.trans (by linarith only [hϑ_le1])
  set B : ℕ := A + 6
  set A' : ℕ := B + A + 6
  rcases hend (ε₀ / 2) (half_pos hε₀_pos) A' with ⟨C', E₄, hC'_pos, hpt_E, hev_E⟩
  rcases Filter.eventually_atTop.mp hev_E with ⟨Y₀, hY₀⟩
  let dom (x q : ℕ) : Finset (ℕ × ℕ) :=
    (Finset.Icc 1 x) ×ˢ ((Finset.Icc 1 q).filter (fun a => Nat.Coprime a q))
  let M₄ : ℕ → ℕ → ℝ := fun x q =>
    (dom x q).fold max 0 (fun ya => |pintzShiftedPrimeLiouvilleAddLogAPSum ya.1 q ya.2|)
  refine ⟨1, M₄, zero_lt_one, ?_, ?_⟩
  · intro x q _ y hy a ha hcop
    exact le_fold_max_zero_p52 (dom x q)
      (fun ya => |pintzShiftedPrimeLiouvilleAddLogAPSum ya.1 q ya.2|) (y, a)
      (Finset.mem_product.mpr ⟨hy, Finset.mem_filter.mpr ⟨ha, hcop⟩⟩)
  · have hlog_inf : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hr_ε8 : Tendsto (fun x : ℕ => (x : ℝ) ^ (ε₀ / 8)) atTop atTop :=
      (tendsto_rpow_atTop (by positivity : 0 < ε₀ / 8)).comp tendsto_natCast_atTop_atTop
    have hr_1m : Tendsto (fun x : ℕ => (x : ℝ) ^ (1 - ε₀ / 4)) atTop atTop :=
      (tendsto_rpow_atTop (by linarith only [hε₀_le_half] : 0 < 1 - ε₀ / 4)).comp
        tendsto_natCast_atTop_atTop
    set C_logB8 : ℝ := (max 1 ((B : ℝ) / (ε₀ / 8))) ^ B
    set C_logA1 : ℝ := (max 1 (((A + 1 : ℕ) : ℝ) / (ε₀ / 2))) ^ (A + 1)
    set C_end : ℝ := 8 * (2 : ℝ) ^ (A' + 1) * C'
    filter_upwards [Filter.eventually_ge_atTop 16,
      hlog_inf.eventually_ge_atTop (max 8 (8 * C_end)),
      hr_ε8.eventually_ge_atTop (max (4 * C_logB8 + 4) (8 * C_logA1 + 4)),
      hr_1m.eventually_ge_atTop ((Y₀ : ℝ) + 4)]
      with x hx16 hlog_big hr8_big hr1m_big
    have hx_pos : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr (by omega)
    have hx1_r : (1 : ℝ) ≤ (x : ℝ) := Nat.one_le_cast.mpr (by omega)
    have hlog_ge8 : (8 : ℝ) ≤ Real.log (x : ℝ) := (le_max_left 8 _).trans hlog_big
    have hlog_pos : 0 < Real.log (x : ℝ) := lt_of_lt_of_le (by norm_num) hlog_ge8
    have hlog_ge_Cend : 8 * C_end ≤ Real.log (x : ℝ) := (le_max_right 8 _).trans hlog_big
    set Q_orig := ⌊(x : ℝ) ^ (ϑ - ε)⌋₊
    set Q := ⌊(x : ℝ) ^ (ϑ - ε₀)⌋₊
    have hQ_sub : Finset.Icc 1 Q_orig ⊆ Finset.Icc 1 Q :=
      Finset.Icc_subset_Icc_right
        (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hx1_r (by linarith only [hε₀_le_ε])))
    have hQ_pos : 1 ≤ Q :=
      Nat.floor_pos.mpr (Real.one_le_rpow hx1_r (by linarith only [hε₀_le_half_ϑ, hϑ_pos]))
    have hQ_le_x1m : (Q : ℝ) ≤ (x : ℝ) ^ (1 - ε₀) :=
      (Nat.floor_le (by positivity)).trans
        (Real.rpow_le_rpow_of_exponent_le hx1_r (by linarith only [hϑ_le1]))
    have hQ_le_x : (Q : ℝ) ≤ (x : ℝ) :=
      hQ_le_x1m.trans ((Real.rpow_le_rpow_of_exponent_le hx1_r
        (by linarith only [hε₀_pos] : 1 - ε₀ ≤ 1)).trans_eq (Real.rpow_one (x : ℝ)))
    have hM4_nn : ∀ q : ℕ, 0 ≤ M₄ x q := fun q =>
      fold_max_zero_nonneg_p52 (dom x q) _ fun _ _ => abs_nonneg _
    set K : ℕ := ⌊(Real.log (x : ℝ)) ^ B⌋₊ + 1
    have hK_pos : 1 ≤ K := Nat.succ_le_succ (Nat.zero_le _)
    have hK_pos_r : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
    have hK_gt_logB : (Real.log (x : ℝ)) ^ B < (K : ℝ) := by
      dsimp [K]; exact_mod_cast Nat.lt_floor_add_one ((Real.log (x : ℝ)) ^ B)
    have hlogB_ge1 : (1 : ℝ) ≤ (Real.log (x : ℝ)) ^ B :=
      one_le_pow₀ (by linarith only [hlog_ge8])
    have hK_le_2logB : (K : ℝ) ≤ 2 * (Real.log (x : ℝ)) ^ B := by
      have hf : (⌊(Real.log (x : ℝ)) ^ B⌋₊ : ℝ) ≤ (Real.log (x : ℝ)) ^ B :=
        Nat.floor_le (by positivity)
      dsimp [K]; push_cast; linarith only [hf, hlogB_ge1]
    have hK_le_xε4 : (K : ℝ) ≤ (1 / 2 : ℝ) * (x : ℝ) ^ (ε₀ / 4) := by
      have h1 := log_pow_le_const_mul_rpow_p52 (by positivity : 0 < ε₀ / 8) B hx1_r
      have h2 : 4 * C_logB8 + 4 ≤ (x : ℝ) ^ (ε₀ / 8) := (le_max_left _ _).trans hr8_big
      have hmul : 2 * (Real.log (x : ℝ)) ^ B ≤ 2 * C_logB8 * (x : ℝ) ^ (ε₀ / 8) := by
        dsimp [C_logB8]; linarith only [h1]
      have hsp : (x : ℝ) ^ (ε₀ / 4) = (x : ℝ) ^ (ε₀ / 8) * (x : ℝ) ^ (ε₀ / 8) := by
        rw [← Real.rpow_add hx_pos]; congr 1; ring
      refine hK_le_2logB.trans (hmul.trans ?_)
      rw [hsp]
      have h3 : 2 * C_logB8 ≤ (1 / 2 : ℝ) * (x : ℝ) ^ (ε₀ / 8) := by
        have : 0 ≤ C_logB8 := by dsimp [C_logB8]; positivity
        linarith only [h2, this]
      calc 2 * C_logB8 * (x : ℝ) ^ (ε₀ / 8)
          ≤ ((1 / 2 : ℝ) * (x : ℝ) ^ (ε₀ / 8)) * (x : ℝ) ^ (ε₀ / 8) :=
            mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hx_pos.le _)
        _ = (1 / 2 : ℝ) * ((x : ℝ) ^ (ε₀ / 8) * (x : ℝ) ^ (ε₀ / 8)) := by ring
    let y_pt : ℕ → ℕ := fun m => (m * x) / K
    have hy1_lo_r : (x : ℝ) ^ (1 - ε₀ / 4) ≤ (y_pt 1 : ℝ) := by
      have hxK_ge : 2 * (x : ℝ) ^ (1 - ε₀ / 4) ≤ (x : ℝ) / (K : ℝ) := by
        rw [le_div_iff₀ hK_pos_r]
        calc 2 * (x : ℝ) ^ (1 - ε₀ / 4) * (K : ℝ)
            ≤ 2 * (x : ℝ) ^ (1 - ε₀ / 4) * ((1 / 2 : ℝ) * (x : ℝ) ^ (ε₀ / 4)) :=
              mul_le_mul_of_nonneg_left hK_le_xε4 (by positivity)
          _ = (x : ℝ) ^ (1 - ε₀ / 4) * (x : ℝ) ^ (ε₀ / 4) := by ring
          _ = (x : ℝ) := by rw [← Real.rpow_add hx_pos]; norm_num
      have hdiv_mod := Nat.div_add_mod x K
      have hmod_lt : x % K < K := Nat.mod_lt x (by omega)
      have hcast : (K : ℝ) * ((x / K : ℕ) : ℝ) + ((x % K : ℕ) : ℝ) = (x : ℝ) := by
        exact_mod_cast hdiv_mod
      have hmod_r : ((x % K : ℕ) : ℝ) < (K : ℝ) := by exact_mod_cast hmod_lt
      have hy1_gt : (x : ℝ) / (K : ℝ) - 1 < (y_pt 1 : ℝ) := by
        dsimp [y_pt]; rw [one_mul, sub_lt_iff_lt_add, div_lt_iff₀ hK_pos_r]
        linarith only [hcast, hmod_r]
      have hge2 : (2 : ℝ) ≤ (x : ℝ) ^ (1 - ε₀ / 4) := by
        have : (0 : ℝ) ≤ (Y₀ : ℝ) := Nat.cast_nonneg Y₀
        linarith only [hr1m_big, this]
      linarith only [hxK_ge, hy1_gt, hge2]
    have hgrid_props : ∀ m ∈ Finset.Icc 1 K,
        Y₀ ≤ y_pt m ∧ y_pt m ≤ x ∧
        (1 / 2 : ℝ) * Real.log (x : ℝ) ≤ Real.log (y_pt m : ℝ) ∧
        Q ≤ ⌊(y_pt m : ℝ) ^ (ϑ - ε₀ / 2)⌋₊ := by
      intro m hm
      rcases Finset.mem_Icc.mp hm with ⟨hm1, hmK⟩
      have hy1_le_ym : y_pt 1 ≤ y_pt m := by
        dsimp [y_pt]; rw [one_mul]
        exact Nat.div_le_div_right (Nat.le_mul_of_pos_left x hm1)
      have hym_le_x : y_pt m ≤ x := by
        dsimp [y_pt]
        calc (m * x) / K ≤ (K * x) / K := Nat.div_le_div_right (Nat.mul_le_mul_right x hmK)
          _ = x := Nat.mul_div_right x (by omega)
      have hym_lo_r : (x : ℝ) ^ (1 - ε₀ / 4) ≤ (y_pt m : ℝ) :=
        hy1_lo_r.trans (Nat.cast_le.mpr hy1_le_ym)
      have hY0_le : Y₀ ≤ y_pt m := by
        have h0 : (Y₀ : ℝ) ≤ (x : ℝ) ^ (1 - ε₀ / 4) := by linarith only [hr1m_big]
        exact_mod_cast h0.trans hym_lo_r
      have hlog_ym : (1 / 2 : ℝ) * Real.log (x : ℝ) ≤ Real.log (y_pt m : ℝ) := by
        have h1 := Real.log_le_log (Real.rpow_pos_of_pos hx_pos _) hym_lo_r
        rw [Real.log_rpow hx_pos] at h1
        have h2 : (1 / 2 : ℝ) ≤ 1 - ε₀ / 4 := by linarith only [hε₀_le_half]
        calc (1 / 2 : ℝ) * Real.log (x : ℝ) ≤ (1 - ε₀ / 4) * Real.log (x : ℝ) :=
              mul_le_mul_of_nonneg_right h2 hlog_pos.le
          _ ≤ Real.log (y_pt m : ℝ) := h1
      have hQ_ym : Q ≤ ⌊(y_pt m : ℝ) ^ (ϑ - ε₀ / 2)⌋₊ := by
        dsimp [Q]
        refine Nat.floor_mono ?_
        have hexp_pos : 0 < ϑ - ε₀ / 2 := by linarith only [hε₀_le_half_ϑ, hϑ_pos]
        have hmul_exp : ϑ - ε₀ ≤ (1 - ε₀ / 4) * (ϑ - ε₀ / 2) := by
          have hid : (1 - ε₀ / 4) * (ϑ - ε₀ / 2) - (ϑ - ε₀) =
              (ε₀ / 8) * (4 - 2 * ϑ + ε₀) := by ring
          have hnn : 0 ≤ (ε₀ / 8) * (4 - 2 * ϑ + ε₀) :=
            mul_nonneg (by linarith only [hε₀_pos]) (by linarith only [hϑ_le1, hε₀_pos])
          linarith only [hid, hnn]
        calc (x : ℝ) ^ (ϑ - ε₀)
            ≤ (x : ℝ) ^ ((1 - ε₀ / 4) * (ϑ - ε₀ / 2)) :=
              Real.rpow_le_rpow_of_exponent_le hx1_r hmul_exp
          _ = ((x : ℝ) ^ (1 - ε₀ / 4)) ^ (ϑ - ε₀ / 2) := Real.rpow_mul hx_pos.le _ _
          _ ≤ (y_pt m : ℝ) ^ (ϑ - ε₀ / 2) :=
              Real.rpow_le_rpow (Real.rpow_nonneg hx_pos.le _) hym_lo_r hexp_pos.le
      exact ⟨hY0_le, hym_le_x, hlog_ym, hQ_ym⟩
    have hE4_nn : ∀ Y q : ℕ, 1 ≤ q → 0 ≤ E₄ Y q := fun Y q hq =>
      (abs_nonneg _).trans
        (hpt_E Y q hq 1 (Finset.mem_Icc.mpr ⟨le_rfl, hq⟩) (Nat.coprime_one_left q))
    set Δ : ℝ := (x : ℝ) / (K : ℝ) + 1
    have hstep_le_Δ : ∀ k : ℕ, ((y_pt (k + 1) : ℝ) - (y_pt k : ℝ)) ≤ Δ := by
      intro k
      have hhi : (y_pt (k + 1) : ℝ) ≤ (((k + 1 : ℕ) : ℝ) * (x : ℝ)) / (K : ℝ) := by
        dsimp [y_pt]; exact (Nat.cast_div_le).trans_eq (by push_cast; rfl)
      have hdiv_mod := Nat.div_add_mod (k * x) K
      have hmod_lt : (k * x) % K < K := Nat.mod_lt _ (by omega)
      have hcast : (K : ℝ) * ((y_pt k : ℝ)) + (((k * x) % K : ℕ) : ℝ) =
          (k : ℝ) * (x : ℝ) := by dsimp [y_pt]; exact_mod_cast hdiv_mod
      have hmod_r : (((k * x) % K : ℕ) : ℝ) < (K : ℝ) := by exact_mod_cast hmod_lt
      have hlo : ((k : ℝ) * (x : ℝ)) / (K : ℝ) - 1 < (y_pt k : ℝ) := by
        rw [sub_lt_iff_lt_add, div_lt_iff₀ hK_pos_r]; linarith only [hcast, hmod_r]
      have hpush : (((k + 1 : ℕ) : ℝ) * (x : ℝ)) / (K : ℝ) =
          ((k : ℝ) * (x : ℝ)) / (K : ℝ) + (x : ℝ) / (K : ℝ) := by push_cast; ring
      dsimp [Δ]; linarith only [hhi, hlo, hpush]
    -- Elementary slice bound on `(u, v]` (`0 ≤ u ≤ v ≤ x`) without Eq. (1.2):
    have hslice_bound : ∀ {u v q a : ℕ}, u ≤ v → v ≤ x → 1 ≤ q →
        |∑ p ∈ (Finset.Ioc u v).filter (fun p => Nat.Prime p ∧ p % q = a % q),
          (liouvilleSign (p + 2) : ℝ) * Real.log (p : ℝ)| ≤
        ((((v - u : ℕ) : ℝ) / (q : ℝ)) + 1) * Real.log (x : ℝ) := by
      intro u v q a _ hvx hq1
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hsub_ap :
          (Finset.Ioc u v).filter (fun p => Nat.Prime p ∧ p % q = a % q) ⊆
            (Finset.Ioc u v).filter (fun n => n % q = a % q) := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hIoc, _, hmod⟩
        exact Finset.mem_filter.mpr ⟨hIoc, hmod⟩
      calc ∑ p ∈ (Finset.Ioc u v).filter (fun p => Nat.Prime p ∧ p % q = a % q),
            |(liouvilleSign (p + 2) : ℝ) * Real.log (p : ℝ)|
          ≤ ∑ _p ∈ (Finset.Ioc u v).filter (fun p => Nat.Prime p ∧ p % q = a % q),
              Real.log (x : ℝ) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hp_pr : Nat.Prime p := (Finset.mem_filter.mp hp).2.1
            have hpx : p ≤ x := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2.trans hvx
            rw [abs_mul, abs_liouvilleSign_real_eq_one_p52, one_mul,
              abs_of_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hp_pr.pos))]
            exact Real.log_le_log (Nat.cast_pos.mpr hp_pr.pos) (Nat.cast_le.mpr hpx)
        _ ≤ (((Finset.Ioc u v).filter (fun n => n % q = a % q)).card : ℝ) * Real.log (x : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right
              (Nat.cast_le.mpr (Finset.card_le_card hsub_ap)) hlog_pos.le
        _ ≤ (((((v - u) / q + 1 : ℕ) : ℝ))) * Real.log (x : ℝ) :=
            mul_le_mul_of_nonneg_right
              (Nat.cast_le.mpr (card_Ioc_filter_mod_eq_le_p52 u v q a hq1)) hlog_pos.le
        _ ≤ ((((v - u : ℕ) : ℝ) / (q : ℝ)) + 1) * Real.log (x : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ hlog_pos.le
            rw [Nat.cast_add, Nat.cast_one]
            exact add_le_add (Nat.cast_div_le (α := ℝ)) le_rfl
    have hpt_bound : ∀ q ∈ Finset.Icc 1 Q,
        M₄ x q ≤ (Δ / (q : ℝ) + 1) * Real.log (x : ℝ) +
          ∑ m ∈ Finset.Icc 1 K, E₄ (y_pt m) q := by
      intro q hq
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
      have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
      have hsumE4_nn : 0 ≤ ∑ m ∈ Finset.Icc 1 K, E₄ (y_pt m) q :=
        Finset.sum_nonneg fun m _ => hE4_nn (y_pt m) q hq1
      have hpair : ∀ ya ∈ dom x q,
          |pintzShiftedPrimeLiouvilleAddLogAPSum ya.1 q ya.2| ≤
            (Δ / (q : ℝ) + 1) * Real.log (x : ℝ) + ∑ m ∈ Finset.Icc 1 K, E₄ (y_pt m) q := by
        rintro ⟨y, a⟩ hya
        rcases Finset.mem_product.mp hya with ⟨hy_icc, ha_filt⟩
        rcases Finset.mem_Icc.mp hy_icc with ⟨_, hyx⟩
        rcases Finset.mem_filter.mp ha_filt with ⟨ha_icc, hcop⟩
        by_cases hy_small : y ≤ x / K
        · have h0_eq : Finset.Icc 1 y = Finset.Ioc 0 y := by
            ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
          have hsl := hslice_bound (u := 0) (v := y) (q := q) (a := a)
            (Nat.zero_le y) hyx hq1
          unfold pintzShiftedPrimeLiouvilleAddLogAPSum
          rw [h0_eq]
          have hy_le_Δ : ((y - 0 : ℕ) : ℝ) ≤ Δ := by
            rw [Nat.sub_zero]
            have h1 : (y : ℝ) ≤ ((x / K : ℕ) : ℝ) := Nat.cast_le.mpr hy_small
            have h2 : ((x / K : ℕ) : ℝ) ≤ (x : ℝ) / (K : ℝ) := Nat.cast_div_le
            dsimp [Δ]; linarith
          calc |∑ p ∈ (Finset.Ioc 0 y).filter (fun p => Nat.Prime p ∧ p % q = a % q),
                  (liouvilleSign (p + 2) : ℝ) * Real.log (p : ℝ)|
              ≤ ((((y - 0 : ℕ) : ℝ) / (q : ℝ)) + 1) * Real.log (x : ℝ) := hsl
            _ ≤ (Δ / (q : ℝ) + 1) * Real.log (x : ℝ) :=
                mul_le_mul_of_nonneg_right
                  (add_le_add (div_le_div_of_nonneg_right hy_le_Δ hq_pos.le) le_rfl)
                  hlog_pos.le
            _ ≤ (Δ / (q : ℝ) + 1) * Real.log (x : ℝ) +
                  ∑ m ∈ Finset.Icc 1 K, E₄ (y_pt m) q :=
                le_add_of_nonneg_right hsumE4_nn
        · rcases exists_grid_bracket_Ico_p52 hK_pos (not_le.mp hy_small) hyx with
            ⟨k, hkIco, hyk_le, hy_le_yk1⟩
          rcases Finset.mem_Ico.mp hkIco with ⟨hk1, hk_lt_K⟩
          have hkIcc : k ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨hk1, hk_lt_K.le⟩
          have hsplit :
              (Finset.Icc 1 y).filter (fun p => Nat.Prime p ∧ p % q = a % q) =
                (Finset.Icc 1 (y_pt k)).filter (fun p => Nat.Prime p ∧ p % q = a % q) ∪
                  (Finset.Ioc (y_pt k) y).filter (fun p => Nat.Prime p ∧ p % q = a % q) := by
            ext p
            simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
            constructor
            · rintro ⟨⟨h1, hpy⟩, hp⟩
              by_cases hle : p ≤ y_pt k
              · exact Or.inl ⟨⟨h1, hle⟩, hp⟩
              · exact Or.inr ⟨⟨by omega, hpy⟩, hp⟩
            · rintro (⟨⟨h1, hle⟩, hp⟩ | ⟨⟨hgt, hpy⟩, hp⟩)
              · exact ⟨⟨h1, hle.trans hyk_le⟩, hp⟩
              · exact ⟨⟨by omega, hpy⟩, hp⟩
          have hdisj :
              Disjoint
                ((Finset.Icc 1 (y_pt k)).filter (fun p => Nat.Prime p ∧ p % q = a % q))
                ((Finset.Ioc (y_pt k) y).filter (fun p => Nat.Prime p ∧ p % q = a % q)) := by
            rw [Finset.disjoint_left]
            intro p h1 h2
            have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
            have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1
            omega
          have hsum_split :
              pintzShiftedPrimeLiouvilleAddLogAPSum y q a =
                pintzShiftedPrimeLiouvilleAddLogAPSum (y_pt k) q a +
                  ∑ p ∈ (Finset.Ioc (y_pt k) y).filter (fun p => Nat.Prime p ∧ p % q = a % q),
                    (liouvilleSign (p + 2) : ℝ) * Real.log (p : ℝ) := by
            unfold pintzShiftedPrimeLiouvilleAddLogAPSum
            rw [hsplit, Finset.sum_union hdisj]
          have hEnd_k : |pintzShiftedPrimeLiouvilleAddLogAPSum (y_pt k) q a| ≤
              ∑ m ∈ Finset.Icc 1 K, E₄ (y_pt m) q := by
            refine (hpt_E (y_pt k) q hq1 a ha_icc hcop).trans ?_
            exact Finset.single_le_sum (fun m _ => hE4_nn (y_pt m) q hq1) hkIcc
          have hsl := hslice_bound (a := a) hyk_le hyx hq1
          have hsub_le_Δ : ((y - y_pt k : ℕ) : ℝ) ≤ Δ := by
            rw [Nat.cast_sub hyk_le]
            exact (sub_le_sub_right (Nat.cast_le.mpr hy_le_yk1) _).trans (hstep_le_Δ k)
          rw [hsum_split]
          calc |pintzShiftedPrimeLiouvilleAddLogAPSum (y_pt k) q a +
                  ∑ p ∈ (Finset.Ioc (y_pt k) y).filter (fun p => Nat.Prime p ∧ p % q = a % q),
                    (liouvilleSign (p + 2) : ℝ) * Real.log (p : ℝ)|
              ≤ |pintzShiftedPrimeLiouvilleAddLogAPSum (y_pt k) q a| +
                  |∑ p ∈ (Finset.Ioc (y_pt k) y).filter (fun p => Nat.Prime p ∧ p % q = a % q),
                    (liouvilleSign (p + 2) : ℝ) * Real.log (p : ℝ)| := abs_add_le _ _
            _ ≤ (∑ m ∈ Finset.Icc 1 K, E₄ (y_pt m) q) +
                  ((((y - y_pt k : ℕ) : ℝ) / (q : ℝ)) + 1) * Real.log (x : ℝ) :=
                add_le_add hEnd_k hsl
            _ ≤ (∑ m ∈ Finset.Icc 1 K, E₄ (y_pt m) q) +
                  (Δ / (q : ℝ) + 1) * Real.log (x : ℝ) :=
                add_le_add le_rfl
                  (mul_le_mul_of_nonneg_right
                    (add_le_add (div_le_div_of_nonneg_right hsub_le_Δ hq_pos.le) le_rfl)
                    hlog_pos.le)
            _ = (Δ / (q : ℝ) + 1) * Real.log (x : ℝ) +
                  ∑ m ∈ Finset.Icc 1 K, E₄ (y_pt m) q := add_comm _ _
      have hfold : ∀ S : Finset (ℕ × ℕ), S ⊆ dom x q →
          S.fold max 0 (fun ya => |pintzShiftedPrimeLiouvilleAddLogAPSum ya.1 q ya.2|) ≤
            (Δ / (q : ℝ) + 1) * Real.log (x : ℝ) + ∑ m ∈ Finset.Icc 1 K, E₄ (y_pt m) q := by
        intro S
        induction S using Finset.induction_on with
        | empty => intro _; simp; positivity
        | @insert ya T hya ih =>
          intro hsubS
          rw [Finset.fold_insert hya]
          exact max_le (hpair ya (hsubS (Finset.mem_insert_self ya T)))
            (ih fun z hz => hsubS (Finset.mem_insert_of_mem hz))
      exact hfold (dom x q) (Finset.Subset.refl _)
    -- Sum `M₄ x q` over `q ∈ Finset.Icc 1 Q_orig ⊆ Finset.Icc 1 Q`:
    have hsum_harm :
        (∑ q ∈ Finset.Icc 1 Q, (Δ / (q : ℝ)) * Real.log (x : ℝ)) ≤
          (1 / 3 : ℝ) * ((x : ℝ) / (Real.log (x : ℝ)) ^ A) := by
      have hΔ_le : Δ ≤ 2 * (x : ℝ) / (Real.log (x : ℝ)) ^ B := by
        have h1 : (x : ℝ) / (K : ℝ) ≤ (x : ℝ) / (Real.log (x : ℝ)) ^ B :=
          div_le_div_of_nonneg_left hx_pos.le (pow_pos hlog_pos B) hK_gt_logB.le
        have h2 : (1 : ℝ) ≤ (x : ℝ) / (Real.log (x : ℝ)) ^ B := by
          rw [one_le_div (pow_pos hlog_pos B)]
          have hkb : (Real.log (x : ℝ)) ^ B < (K : ℝ) := hK_gt_logB
          have hkx : (K : ℝ) ≤ (x : ℝ) := by
            calc (K : ℝ) ≤ (1 / 2 : ℝ) * (x : ℝ) ^ (ε₀ / 4) := hK_le_xε4
              _ ≤ 1 * (x : ℝ) ^ (1 : ℝ) :=
                  mul_le_mul (by norm_num)
                    (Real.rpow_le_rpow_of_exponent_le hx1_r (by linarith only [hε₀_le_half]))
                    (Real.rpow_nonneg hx_pos.le _) zero_le_one
              _ = (x : ℝ) := by rw [one_mul, Real.rpow_one]
          linarith
        have htwo : 2 * (x : ℝ) / (Real.log (x : ℝ)) ^ B =
            (x : ℝ) / (Real.log (x : ℝ)) ^ B + (x : ℝ) / (Real.log (x : ℝ)) ^ B := by ring
        dsimp [Δ]; linarith
      have hharm : (∑ q ∈ Finset.Icc 1 Q, (1 : ℝ) / (q : ℝ)) ≤ 2 * Real.log (x : ℝ) := by
        have h1 := sum_Icc_inv_le_one_add_log_p52 hQ_pos
        have h2 : Real.log (Q : ℝ) ≤ Real.log (x : ℝ) :=
          Real.log_le_log (Nat.cast_pos.mpr hQ_pos) hQ_le_x
        linarith
      have hfactor :
          (∑ q ∈ Finset.Icc 1 Q, (Δ / (q : ℝ)) * Real.log (x : ℝ)) =
            Δ * Real.log (x : ℝ) * (∑ q ∈ Finset.Icc 1 Q, (1 : ℝ) / (q : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        ring
      rw [hfactor]
      have hpowB : (Real.log (x : ℝ)) ^ B =
          (Real.log (x : ℝ)) ^ A * (Real.log (x : ℝ)) ^ 2 * (Real.log (x : ℝ)) ^ 4 := by
        dsimp [B]
        rw [show A + 6 = A + 2 + 4 by omega, pow_add, pow_add]
      have hlog4_ge : (12 : ℝ) ≤ (Real.log (x : ℝ)) ^ 4 := by
        calc (12 : ℝ) ≤ (8 : ℝ) ^ 4 := by norm_num
          _ ≤ (Real.log (x : ℝ)) ^ 4 := pow_le_pow_left₀ (by norm_num) hlog_ge8 4
      calc Δ * Real.log (x : ℝ) * (∑ q ∈ Finset.Icc 1 Q, (1 : ℝ) / (q : ℝ))
          ≤ (2 * (x : ℝ) / (Real.log (x : ℝ)) ^ B) * Real.log (x : ℝ) * (2 * Real.log (x : ℝ)) := by
            have hm1 := mul_le_mul_of_nonneg_right hΔ_le hlog_pos.le
            exact mul_le_mul hm1 hharm
              (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
        _ = (4 / (Real.log (x : ℝ)) ^ 4) * ((x : ℝ) / (Real.log (x : ℝ)) ^ A) := by
            rw [hpowB]
            field_simp [hlog_pos.ne']
            ring
        _ ≤ (1 / 3 : ℝ) * ((x : ℝ) / (Real.log (x : ℝ)) ^ A) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [div_le_iff₀ (pow_pos hlog_pos 4)]
            linarith
    have hsum_one :
        (∑ _q ∈ Finset.Icc 1 Q, (1 : ℝ) * Real.log (x : ℝ)) ≤
          (1 / 3 : ℝ) * ((x : ℝ) / (Real.log (x : ℝ)) ^ A) := by
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel, one_mul]
      have hlogA1 := log_pow_le_const_mul_rpow_p52 (by positivity : 0 < ε₀ / 2) (A + 1) hx1_r
      have hr_big : 8 * C_logA1 ≤ (x : ℝ) ^ (ε₀ / 2) := by
        have h1 : 8 * C_logA1 + 4 ≤ (x : ℝ) ^ (ε₀ / 8) := (le_max_right _ _).trans hr8_big
        have h2 : (x : ℝ) ^ (ε₀ / 8) ≤ (x : ℝ) ^ (ε₀ / 2) :=
          Real.rpow_le_rpow_of_exponent_le hx1_r (by linarith only [hε₀_pos])
        linarith
      have hsp_x : (x : ℝ) = (x : ℝ) ^ (1 - ε₀) * (x : ℝ) ^ (ε₀ / 2) * (x : ℝ) ^ (ε₀ / 2) := by
        conv_lhs => rw [← Real.rpow_one (x : ℝ)]
        rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]
        congr 1; ring
      rw [← mul_div_assoc, le_div_iff₀ (pow_pos hlog_pos A)]
      have hpowA1 : (Real.log (x : ℝ)) ^ (A + 1) = Real.log (x : ℝ) * (Real.log (x : ℝ)) ^ A := by
        rw [pow_succ, mul_comm]
      calc (Q : ℝ) * Real.log (x : ℝ) * (Real.log (x : ℝ)) ^ A
          = (Q : ℝ) * (Real.log (x : ℝ)) ^ (A + 1) := by rw [hpowA1]; ring
        _ ≤ (x : ℝ) ^ (1 - ε₀) * (C_logA1 * (x : ℝ) ^ (ε₀ / 2)) :=
            mul_le_mul hQ_le_x1m hlogA1 (by positivity) (by positivity)
        _ ≤ (x : ℝ) ^ (1 - ε₀) * ((1 / 8 : ℝ) * (x : ℝ) ^ (ε₀ / 2) * (x : ℝ) ^ (ε₀ / 2)) := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hx_pos.le _)
            have : C_logA1 ≤ (1 / 8 : ℝ) * (x : ℝ) ^ (ε₀ / 2) := by linarith
            exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hx_pos.le _)
        _ = (1 / 8 : ℝ) * ((x : ℝ) ^ (1 - ε₀) * (x : ℝ) ^ (ε₀ / 2) * (x : ℝ) ^ (ε₀ / 2)) := by ring
        _ = (1 / 8 : ℝ) * (x : ℝ) := by rw [← hsp_x]
        _ ≤ (1 / 3 : ℝ) * (x : ℝ) := by linarith
    have hsum_end :
        (∑ q ∈ Finset.Icc 1 Q, ∑ m ∈ Finset.Icc 1 K, E₄ (y_pt m) q) ≤
          (1 / 3 : ℝ) * ((x : ℝ) / (Real.log (x : ℝ)) ^ A) := by
      rw [Finset.sum_comm]
      have hper_m : ∀ m ∈ Finset.Icc 1 K,
          (∑ q ∈ Finset.Icc 1 Q, E₄ (y_pt m) q) ≤
            (2 : ℝ) ^ A' * C' * (x : ℝ) / (Real.log (x : ℝ)) ^ A' := by
        intro m hm
        rcases hgrid_props m hm with ⟨hY0_m, hym_x, hlog_ym, hQ_ym⟩
        have hsub_ym : Finset.Icc 1 Q ⊆ Finset.Icc 1 ⌊(y_pt m : ℝ) ^ (ϑ - ε₀ / 2)⌋₊ :=
          Finset.Icc_subset_Icc_right hQ_ym
        have hhalf_pos : 0 < (1 / 2 : ℝ) * Real.log (x : ℝ) := by positivity
        have hpow_ym : ((1 / 2 : ℝ) * Real.log (x : ℝ)) ^ A' ≤ (Real.log (y_pt m : ℝ)) ^ A' :=
          pow_le_pow_left₀ hhalf_pos.le hlog_ym A'
        calc ∑ q ∈ Finset.Icc 1 Q, E₄ (y_pt m) q
            ≤ ∑ q ∈ Finset.Icc 1 ⌊(y_pt m : ℝ) ^ (ϑ - ε₀ / 2)⌋₊, E₄ (y_pt m) q :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_ym fun q hq _ =>
                hE4_nn (y_pt m) q (Finset.mem_Icc.mp hq).1
          _ ≤ C' * (y_pt m : ℝ) / (Real.log (y_pt m : ℝ)) ^ A' := hY₀ (y_pt m) hY0_m
          _ ≤ C' * (x : ℝ) / (((1 / 2 : ℝ) * Real.log (x : ℝ)) ^ A') := by
              have h1 : C' * (y_pt m : ℝ) ≤ C' * (x : ℝ) :=
                mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hym_x) hC'_pos.le
              exact div_le_div₀ (by positivity) h1 (pow_pos hhalf_pos A') hpow_ym
          _ = (2 : ℝ) ^ A' * C' * (x : ℝ) / (Real.log (x : ℝ)) ^ A' := by
              rw [mul_pow, div_mul_eq_div_div]
              have hhalf_inv : C' * (x : ℝ) / ((1 / 2 : ℝ) ^ A') = (2 : ℝ) ^ A' * C' * (x : ℝ) := by
                rw [div_eq_iff (pow_ne_zero A' (by norm_num))]
                calc C' * (x : ℝ) = C' * (x : ℝ) * 1 := (mul_one _).symm
                  _ = C' * (x : ℝ) * (((2 : ℝ) * (1 / 2 : ℝ)) ^ A') := by norm_num
                  _ = (2 : ℝ) ^ A' * C' * (x : ℝ) * (1 / 2 : ℝ) ^ A' := by rw [mul_pow]; ring
              rw [hhalf_inv]
      calc ∑ m ∈ Finset.Icc 1 K, ∑ q ∈ Finset.Icc 1 Q, E₄ (y_pt m) q
          ≤ ∑ _m ∈ Finset.Icc 1 K, ((2 : ℝ) ^ A' * C' * (x : ℝ) / (Real.log (x : ℝ)) ^ A') :=
            Finset.sum_le_sum hper_m
        _ = (K : ℝ) * ((2 : ℝ) ^ A' * C' * (x : ℝ) / (Real.log (x : ℝ)) ^ A') := by
            rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
        _ ≤ (2 * (Real.log (x : ℝ)) ^ B) *
              ((2 : ℝ) ^ A' * C' * (x : ℝ) / (Real.log (x : ℝ)) ^ A') :=
            mul_le_mul_of_nonneg_right hK_le_2logB (by positivity)
        _ = (C_end / (8 * (Real.log (x : ℝ)) ^ 6)) * ((x : ℝ) / (Real.log (x : ℝ)) ^ A) := by
            have hpowA' : (Real.log (x : ℝ)) ^ A' =
                (Real.log (x : ℝ)) ^ B * (Real.log (x : ℝ)) ^ A * (Real.log (x : ℝ)) ^ 6 := by
              dsimp [A']; rw [pow_add, pow_add]
            dsimp [C_end]; rw [hpowA', pow_succ]; field_simp [hlog_pos.ne']; ring
        _ ≤ (1 / 3 : ℝ) * ((x : ℝ) / (Real.log (x : ℝ)) ^ A) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [div_le_iff₀ (by positivity)]
            have hlog6 : Real.log (x : ℝ) ≤ (Real.log (x : ℝ)) ^ 6 := by
              calc Real.log (x : ℝ) = (Real.log (x : ℝ)) ^ 1 := (pow_one _).symm
                _ ≤ (Real.log (x : ℝ)) ^ 6 :=
                    pow_le_pow_right₀ (by linarith only [hlog_ge8]) (by omega)
            nlinarith [hlog_ge_Cend, hlog6]
    calc ∑ q ∈ Finset.Icc 1 Q_orig, M₄ x q
        ≤ ∑ q ∈ Finset.Icc 1 Q, M₄ x q :=
          Finset.sum_le_sum_of_subset_of_nonneg hQ_sub fun q _ _ => hM4_nn q
      _ ≤ ∑ q ∈ Finset.Icc 1 Q,
            ((Δ / (q : ℝ) + 1) * Real.log (x : ℝ) + ∑ m ∈ Finset.Icc 1 K, E₄ (y_pt m) q) :=
          Finset.sum_le_sum hpt_bound
      _ = (∑ q ∈ Finset.Icc 1 Q, (Δ / (q : ℝ)) * Real.log (x : ℝ)) +
            (∑ _q ∈ Finset.Icc 1 Q, (1 : ℝ) * Real.log (x : ℝ)) +
            (∑ q ∈ Finset.Icc 1 Q, ∑ m ∈ Finset.Icc 1 K, E₄ (y_pt m) q) := by
          simp_rw [add_mul]
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ ≤ (1 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ A := by
          have h3 : (1 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ A =
              3 * ((1 / 3 : ℝ) * ((x : ℝ) / (Real.log (x : ℝ)) ^ A)) := by ring
          linarith [hsum_harm, hsum_one, hsum_end, h3]

private lemma exists_sq_mul_squarefree_p52 :
    ∀ {d : ℕ}, 1 ≤ d → ∃ s r : ℕ, 1 ≤ s ∧ 1 ≤ r ∧ Squarefree r ∧ d = s ^ 2 * r := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd1
    by_cases hsq : Squarefree d
    · exact ⟨1, d, le_rfl, hd1, hsq, by simp⟩
    · unfold Squarefree at hsq
      push Not at hsq
      rcases hsq with ⟨p, hpp_dvd, hnot_unit⟩
      have hp_gt1 : 1 < p := by
        have hne1 : p ≠ 1 := fun h1 => hnot_unit (h1 ▸ isUnit_one)
        have hne0 : p ≠ 0 := fun h0 => by
          rw [h0, zero_mul, zero_dvd_iff] at hpp_dvd; omega
        omega
      have hpp_gt1 : 1 < p * p := by nlinarith
      let d' := d / (p * p)
      have hd'_eq : (p * p) * d' = d := Nat.mul_div_cancel' hpp_dvd
      have hd'_lt : d' < d := Nat.div_lt_self hd1 hpp_gt1
      have hd'_ge1 : 1 ≤ d' := Nat.div_pos (Nat.le_of_dvd hd1 hpp_dvd) (by omega)
      rcases ih d' hd'_lt hd'_ge1 with ⟨s', r, hs'1, hr1, hsqr, hd'_fac⟩
      refine ⟨p * s', r, Nat.mul_pos (by omega) hs'1, hr1, hsqr, ?_⟩
      calc d = (p * p) * d' := hd'_eq.symm
        _ = (p * p) * (s' ^ 2 * r) := by rw [hd'_fac]
        _ = (p * s') ^ 2 * r := by ring

/-- Exact square-divisor Möbius indicator `∑_{b ∣ d, b^2 ∣ d} μ(b) = 1_{Squarefree d}` for `d ≥ 1`. -/
theorem sum_sq_divisors_moebius_eq_sqfree {d : ℕ} (hd : 1 ≤ d) :
    (∑ b ∈ d.divisors.filter (fun b => b ^ 2 ∣ d), (ArithmeticFunction.moebius b : ℤ)) =
      if Squarefree d then 1 else 0 := by
  rcases exists_sq_mul_squarefree_p52 hd with ⟨s, r, hs1, hr1, hsqr, hd_eq⟩
  have hfilt : d.divisors.filter (fun b => b ^ 2 ∣ d) = s.divisors := by
    ext b
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨_, _⟩, hbsq⟩
      refine ⟨?_, by omega⟩
      rw [hd_eq] at hbsq
      have hb_pos : 0 < b := by
        by_contra hb0
        have h0 : b = 0 := by omega
        rw [h0] at hbsq; simp at hbsq; omega
      let g := Nat.gcd b s
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left s hb_pos
      let b' := b / g
      let s' := s / g
      have hb_eq : g * b' = b := Nat.mul_div_cancel' (Nat.gcd_dvd_left b s)
      have hs_eq : g * s' = s := Nat.mul_div_cancel' (Nat.gcd_dvd_right b s)
      have hcop : Nat.Coprime b' s' := Nat.coprime_div_gcd_div_gcd hg_pos
      have hdvd_mul : g ^ 2 * b' ^ 2 ∣ g ^ 2 * (s' ^ 2 * r) := by
        have h1 : (g * b') ^ 2 = g ^ 2 * b' ^ 2 := by ring
        have h2 : (g * s') ^ 2 * r = g ^ 2 * (s' ^ 2 * r) := by ring
        rw [← h1, ← h2, hb_eq, hs_eq]
        exact hbsq
      have hb'2_dvd : b' ^ 2 ∣ s' ^ 2 * r :=
        (Nat.mul_dvd_mul_iff_left (pow_pos hg_pos 2)).mp hdvd_mul
      have hb'2_r : b' * b' ∣ r := by
        rw [← sq]
        exact (hcop.pow 2 2).dvd_of_dvd_mul_left hb'2_dvd
      have hb'_eq1 : b' = 1 := Nat.isUnit_iff.mp (hsqr b' hb'2_r)
      rw [← hb_eq, hb'_eq1, mul_one]
      exact Nat.gcd_dvd_right b s
    · rintro ⟨hbs, _⟩
      have hb2_s2 : b ^ 2 ∣ s ^ 2 := pow_dvd_pow_of_dvd hbs 2
      have hb2_d : b ^ 2 ∣ d := by rw [hd_eq]; exact dvd_mul_of_dvd_left hb2_s2 r
      have hb_b2 : b ∣ b ^ 2 := by rw [sq]; exact dvd_mul_right b b
      exact ⟨⟨hb_b2.trans hb2_d, by omega⟩, hb2_d⟩
  rw [hfilt]
  have hsum_s : (∑ b ∈ s.divisors, (ArithmeticFunction.moebius b : ℤ)) = if s = 1 then 1 else 0 := by
    have hr := sum_divisors_moebius_real hs1
    exact_mod_cast hr
  rw [hsum_s]
  have hsq_iff : Squarefree d ↔ s = 1 := by
    constructor
    · intro hsqd
      have hs2_d : s * s ∣ d := by rw [hd_eq, sq]; exact dvd_mul_right _ _
      exact Nat.isUnit_iff.mp (hsqd s hs2_d)
    · intro hs_eq1
      rw [hd_eq, hs_eq1, one_pow, one_mul]
      exact hsqr
  by_cases hs_eq1 : s = 1
  · rw [ite_true_p52 hs_eq1, ite_true_p52 (hsq_iff.mpr hs_eq1)]
  · rw [ite_false_p52 hs_eq1, ite_false_p52 (fun h => hs_eq1 (hsq_iff.mp h))]

/-- **Exact Möbius–Liouville Square-Divisor Expansion (`μ(d) = λ(d) ∑_{b^2 ∣ d} μ(b)`)**:
Valid for every integer `d ≥ 1` (Addressing Early Draft Feedback #28, Risk 1 & Suggestion 1). -/
theorem moebius_eq_liouvilleSign_mul_sum_sq_divisors {d : ℕ} (hd : 1 ≤ d) :
    (ArithmeticFunction.moebius d : ℤ) =
      liouvilleSign d *
        ∑ b ∈ d.divisors.filter (fun b => b ^ 2 ∣ d), (ArithmeticFunction.moebius b : ℤ) := by
  rw [sum_sq_divisors_moebius_eq_sqfree hd, ← moebius_mul_liouvilleSign_eq_sqfree hd]
  calc (ArithmeticFunction.moebius d : ℤ)
      = (ArithmeticFunction.moebius d : ℤ) * (liouvilleSign d * liouvilleSign d) := by
        rw [liouvilleSign_sq, mul_one]
    _ = liouvilleSign d * ((ArithmeticFunction.moebius d : ℤ) * liouvilleSign d) := by ring

/-- **Exact Goldston–Yıldırım / Liouville–Square Hinge Identity for `Λ(m)`**:
For every integer `m ≥ 2` and real cutoff `R ≥ 1`,
`Λ(m) = ∑_{d ∣ m, d ≤ R} μ(d) log(R / d) - ∑_{k ∣ m, k < m / R} λ(k) λ(m) log(m / (k R)) ∑_{b^2 k ∣ m} μ(b)`,
using complete multiplicativity of `liouvilleSign` (`λ(m / k) = λ(k) λ(m)`) without inserting a
`μ^2(m)` sieve factor into `S_1`. -/
theorem vonMangoldt_eq_truncMoebiusHinge_sub_liouvilleSquareSum
    {m : ℕ} (hm : 2 ≤ m) {R : ℝ} (hR : 1 ≤ R) :
    ArithmeticFunction.vonMangoldt m =
      (∑ d ∈ m.divisors.filter (fun d : ℕ => (d : ℝ) ≤ R),
        (ArithmeticFunction.moebius d : ℝ) * Real.log (R / (d : ℝ))) -
      (∑ k ∈ m.divisors.filter (fun k : ℕ => (k : ℝ) < (m : ℝ) / R),
        (liouvilleSign k : ℝ) * (liouvilleSign m : ℝ) *
          Real.log ((m : ℝ) / ((k : ℝ) * R)) *
          (∑ b ∈ m.divisors.filter (fun b : ℕ => b ^ 2 * k ∣ m),
            (ArithmeticFunction.moebius b : ℝ))) := by
  have hm1 : 1 ≤ m := by omega
  have hm_ne1 : m ≠ 1 := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hR_pos : (0 : ℝ) < R := lt_of_lt_of_le zero_lt_one hR
  -- Step 1: `Λ(m) = ∑_{d ∣ m} μ(d) log(R / d)`:
  have hall :
      ArithmeticFunction.vonMangoldt m =
        ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℝ) * Real.log (R / (d : ℝ)) := by
    have hlog_sum := ArithmeticFunction.sum_moebius_mul_log_eq (n := m)
    have hzero_sum := sum_divisors_moebius_real hm1
    rw [ite_false_p52 hm_ne1] at hzero_sum
    have hrew :
        (∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℝ) * Real.log (R / (d : ℝ))) =
          Real.log R * (∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℝ)) -
            (∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.log d) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hm1
      have hd_pos_r : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
      rw [Real.log_div hR_pos.ne' hd_pos_r.ne', ArithmeticFunction.log_apply]
      ring
    rw [hrew, hzero_sum, mul_zero, zero_sub, hlog_sum, neg_neg]
  -- Step 2: Split `m.divisors` at `(d : ℝ) ≤ R` vs. `R < (d : ℝ)`:
  have hpart :
      m.divisors =
        m.divisors.filter (fun d : ℕ => (d : ℝ) ≤ R) ∪
          m.divisors.filter (fun d : ℕ => R < (d : ℝ)) := by
    ext d
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hd
      rcases le_or_gt (d : ℝ) R with hle | hgt
      · exact Or.inl ⟨hd, hle⟩
      · exact Or.inr ⟨hd, hgt⟩
    · rintro (⟨hd, _⟩ | ⟨hd, _⟩) <;> exact hd
  have hdisj :
      Disjoint (m.divisors.filter (fun d : ℕ => (d : ℝ) ≤ R))
        (m.divisors.filter (fun d : ℕ => R < (d : ℝ))) := by
    rw [Finset.disjoint_left]
    intro d h1 h2
    have hl := (Finset.mem_filter.mp h1).2
    have hg := (Finset.mem_filter.mp h2).2
    linarith
  rw [hall]
  conv_lhs => rw [hpart]
  rw [Finset.sum_union hdisj, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  -- Step 3: Re-index `d > R` by `k = m / d` (`d = m / k`, `(k : ℝ) < (m : ℝ) / R`):
  have hbij_div :
      (m.divisors.filter (fun k : ℕ => (k : ℝ) < (m : ℝ) / R)).image (fun k => m / k) =
        m.divisors.filter (fun d : ℕ => R < (d : ℝ)) := by
    ext d
    simp only [Finset.mem_image, Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨k, ⟨⟨hkm, _⟩, hk_lt⟩, rfl⟩
      have hk_pos : 0 < k := Nat.pos_of_dvd_of_pos hkm hm1
      have hk_pos_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
      have hmul_eq : ((m / k : ℕ) : ℝ) * (k : ℝ) = (m : ℝ) := by
        exact_mod_cast Nat.div_mul_cancel hkm
      have hd_gt : R < ((m / k : ℕ) : ℝ) := by
        have h1 : (k : ℝ) * R < (m : ℝ) := (lt_div_iff₀ hR_pos).mp hk_lt
        rw [← hmul_eq] at h1
        exact lt_of_mul_lt_mul_right (by linarith) hk_pos_r.le
      exact ⟨⟨Nat.div_dvd_of_dvd hkm, by omega⟩, hd_gt⟩
    · rintro ⟨⟨hdm, _⟩, hd_gt⟩
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdm hm1
      have hd_pos_r : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
      let k := m / d
      have hdk : d * k = m := Nat.mul_div_cancel' hdm
      have hk_dvd : k ∣ m := ⟨d, by rw [mul_comm]; exact hdk.symm⟩
      have hk_pos : 0 < k := Nat.pos_of_dvd_of_pos hk_dvd hm1
      have hmk_eq : m / k = d := by
        conv_lhs => rw [← hdk]
        exact Nat.mul_div_left d hk_pos
      have hk_lt : (k : ℝ) < (m : ℝ) / R := by
        rw [lt_div_iff₀ hR_pos]
        have hmul_r : (d : ℝ) * (k : ℝ) = (m : ℝ) := by exact_mod_cast hdk
        have hk_pos_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
        nlinarith
      exact ⟨k, ⟨⟨hk_dvd, by omega⟩, hk_lt⟩, hmk_eq⟩
  have hinj_div : Set.InjOn (fun k => m / k)
      (((m.divisors.filter (fun k : ℕ => (k : ℝ) < (m : ℝ) / R)) : Set ℕ)) := by
    intro k₁ hk₁ k₂ hk₂ heq
    dsimp only at heq
    rw [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at hk₁ hk₂
    have hk₁_pos : 0 < k₁ := Nat.pos_of_dvd_of_pos hk₁.1.1 hm1
    have hk₂_pos : 0 < k₂ := Nat.pos_of_dvd_of_pos hk₂.1.1 hm1
    have hd_pos : 0 < m / k₁ := Nat.div_pos (Nat.le_of_dvd hm1 hk₁.1.1) hk₁_pos
    have h1 : (m / k₁) * k₁ = m := Nat.div_mul_cancel hk₁.1.1
    have h2 : (m / k₁) * k₂ = m := by rw [heq]; exact Nat.div_mul_cancel hk₂.1.1
    exact Nat.eq_of_mul_eq_mul_left hd_pos (h1.trans h2.symm)
  rw [← hbij_div, Finset.sum_image hinj_div]
  refine Finset.sum_congr rfl fun k hk => ?_
  rcases Finset.mem_filter.mp hk with ⟨hk_div, _⟩
  have hkm : k ∣ m := (Nat.mem_divisors.mp hk_div).1
  have hk_pos : 0 < k := Nat.pos_of_dvd_of_pos hkm hm1
  have hk_pos_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  set d := m / k
  have hdk : d * k = m := Nat.div_mul_cancel hkm
  have hd1 : 1 ≤ d := Nat.div_pos (Nat.le_of_dvd hm1 hkm) hk_pos
  have hd_pos_r : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
  have hdk_r : (d : ℝ) = (m : ℝ) / (k : ℝ) := by
    rw [eq_div_iff hk_pos_r.ne']
    exact_mod_cast hdk
  have hlog_flip : Real.log (R / (d : ℝ)) = -Real.log ((m : ℝ) / ((k : ℝ) * R)) := by
    have h1 : R / (d : ℝ) = (((m : ℝ) / ((k : ℝ) * R)))⁻¹ := by
      rw [hdk_r]; field_simp [hm_pos.ne', hk_pos_r.ne', hR_pos.ne']
    rw [h1, Real.log_inv]
  have hmu_exp :
      (ArithmeticFunction.moebius d : ℝ) =
        (liouvilleSign k : ℝ) * (liouvilleSign m : ℝ) *
          ∑ b ∈ m.divisors.filter (fun b : ℕ => b ^ 2 * k ∣ m),
            (ArithmeticFunction.moebius b : ℝ) := by
    have hz := moebius_eq_liouvilleSign_mul_sum_sq_divisors hd1
    have hlam_d : liouvilleSign d = liouvilleSign k * liouvilleSign m := by
      rw [← hdk, liouvilleSign_mul (by omega) (by omega)]
      calc liouvilleSign d
          = liouvilleSign d * (liouvilleSign k * liouvilleSign k) := by
            rw [liouvilleSign_sq, mul_one]
        _ = liouvilleSign k * (liouvilleSign d * liouvilleSign k) := by ring
    have hfilt_b :
        d.divisors.filter (fun b : ℕ => b ^ 2 ∣ d) =
          m.divisors.filter (fun b : ℕ => b ^ 2 * k ∣ m) := by
      ext b
      simp only [Finset.mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨hbd, _⟩, hb2d⟩
        have hbm : b ∣ m := by rw [← hdk]; exact dvd_mul_of_dvd_left hbd k
        have hb2k : b ^ 2 * k ∣ m := by rw [← hdk]; exact Nat.mul_dvd_mul_right hb2d k
        exact ⟨⟨hbm, by omega⟩, hb2k⟩
      · rintro ⟨⟨_, _⟩, hb2k⟩
        have hb2d : b ^ 2 ∣ d := by
          rw [← hdk] at hb2k
          exact (Nat.mul_dvd_mul_iff_right hk_pos).mp hb2k
        have hbd : b ∣ d := (show b ∣ b ^ 2 by rw [sq]; exact dvd_mul_right b b).trans hb2d
        exact ⟨⟨hbd, by omega⟩, hb2d⟩
    rw [hlam_d, hfilt_b] at hz
    have hzr : (ArithmeticFunction.moebius d : ℝ) =
        ((liouvilleSign k * liouvilleSign m *
          ∑ b ∈ m.divisors.filter (fun b => b ^ 2 * k ∣ m),
            (ArithmeticFunction.moebius b : ℤ) : ℤ) : ℝ) := by exact_mod_cast hz
    rw [hzr]; push_cast; ring
  rw [hmu_exp, hlog_flip]
  ring


/-! ### Part 2B: Explicit Prime-Power Error Bounds, Small-Square Modulus Fiber Multiplicity,
Large-Square-Factor Tail Bound, and Monotone-Weight Partial Summation for `S_1` and `S_2` -/

/-- Full twin-prime Chebyshev correlation sum `ψ_2(N) = ∑_{n = 1}^N Λ(n) Λ(n + 2)`. -/
noncomputable def twinChebyshevPsi2 (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N,
    ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + 2)

/-- Odd-prime-first shifted von Mangoldt sum `∑_{3 ≤ p ≤ N, p prime} (log p) Λ(p + 2)`. -/
noncomputable def oddPrimeShiftedVonMangoldtSum (N : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc 3 N).filter Nat.Prime,
    Real.log (p : ℝ) * ArithmeticFunction.vonMangoldt (p + 2)

/-- Twin-prime logarithmic product sum `∑_{1 ≤ p ≤ N, p and p + 2 prime} (log p) log(p + 2)`. -/
noncomputable def twinPrimeLogProdSum (N : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ Nat.Prime (p + 2)),
    Real.log (p : ℝ) * Real.log ((p + 2 : ℕ) : ℝ)

/-- Twin-prime counting function `π_2(N) = #{1 ≤ p ≤ N : p prime ∧ p + 2 prime}`. -/
def twinPrimeCountUpTo (N : ℕ) : ℕ :=
  ((Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ Nat.Prime (p + 2))).card

/-- First Goldston–Yıldırım hinge sum `S_1(N, R)` over odd primes `3 ≤ p ≤ N` and divisors
`d ∣ p + 2` with `d ≤ R`. -/
noncomputable def hingeS1Sum (N : ℕ) (R : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc 3 N).filter Nat.Prime,
    Real.log (p : ℝ) *
      ∑ d ∈ (p + 2).divisors.filter (fun d : ℕ => (d : ℝ) ≤ R),
        (ArithmeticFunction.moebius d : ℝ) * Real.log (R / (d : ℝ))

/-- Second Liouville–square hinge sum `S_2(N, R)` over odd primes `3 ≤ p ≤ N`, complementary
quotients `k ∣ p + 2` with `k < (p + 2) / R`, and square factors `b^2 * k ∣ p + 2`. -/
noncomputable def hingeS2Sum (N : ℕ) (R : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc 3 N).filter Nat.Prime,
    Real.log (p : ℝ) *
      ∑ k ∈ (p + 2).divisors.filter (fun k : ℕ => (k : ℝ) < ((p + 2 : ℕ) : ℝ) / R),
        (liouvilleSign k : ℝ) * (liouvilleSign (p + 2) : ℝ) *
          Real.log (((p + 2 : ℕ) : ℝ) / ((k : ℝ) * R)) *
          (∑ b ∈ (p + 2).divisors.filter (fun b : ℕ => b ^ 2 * k ∣ p + 2),
            (ArithmeticFunction.moebius b : ℝ))

/-- Exact decomposition `oddPrimeShiftedVonMangoldtSum N = hingeS1Sum N R - hingeS2Sum N R`
for every `N : ℕ` and every cutoff `R ≥ 1`. -/
theorem oddPrimeShiftedVonMangoldtSum_eq_hingeS1_sub_hingeS2 (N : ℕ) {R : ℝ} (hR : 1 ≤ R) :
    oddPrimeShiftedVonMangoldtSum N = hingeS1Sum N R - hingeS2Sum N R := by
  unfold oddPrimeShiftedVonMangoldtSum hingeS1Sum hingeS2Sum
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp3 : 3 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
  rw [vonMangoldt_eq_truncMoebiusHinge_sub_liouvilleSquareSum (by omega : 2 ≤ p + 2) hR, mul_sub]

/-- **Explicit Prime-Power Error Bound Between `twinChebyshevPsi2 N` and
`oddPrimeShiftedVonMangoldtSum N` (Addressing Early Draft Feedback #28, Risk 1)**:
Separates `n = 2` (`Λ(2) Λ(4) = (log 2)^2`) and proper prime powers `p^e ≤ N` (`e ≥ 2`, bounded via
`properPrimePowersUpTo_card_le N`). -/
theorem oddPrimeShiftedVonMangoldtSum_le_and_twinChebyshevPsi2_sub_le {N : ℕ} (hN2 : 2 ≤ N) :
    oddPrimeShiftedVonMangoldtSum N ≤ twinChebyshevPsi2 N ∧
      twinChebyshevPsi2 N - oddPrimeShiftedVonMangoldtSum N ≤
        (Real.log 2) ^ 2 +
          (N.sqrt : ℝ) * (Nat.log 2 N : ℝ) * (Real.log ((N + 2 : ℕ) : ℝ)) ^ 2 := by
  let S_oddP := (Finset.Icc 1 N).filter (fun n => 3 ≤ n ∧ Nat.Prime n)
  let S_rem := (Finset.Icc 1 N).filter (fun n => ¬ (3 ≤ n ∧ Nat.Prime n))
  have hS_eq : S_oddP = (Finset.Icc 3 N).filter Nat.Prime := by
    ext n
    simp only [S_oddP, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨_, hN⟩, h3, hp⟩; exact ⟨⟨h3, hN⟩, hp⟩
    · rintro ⟨⟨h3, hN⟩, hp⟩; exact ⟨⟨by omega, hN⟩, h3, hp⟩
  have hmain_eq :
      (∑ n ∈ S_oddP,
        ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + 2)) =
        oddPrimeShiftedVonMangoldtSum N := by
    rw [hS_eq]
    unfold oddPrimeShiftedVonMangoldtSum
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2]
  have hsplit :
      twinChebyshevPsi2 N =
        oddPrimeShiftedVonMangoldtSum N +
          ∑ n ∈ S_rem,
            ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + 2) := by
    unfold twinChebyshevPsi2
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) (fun n => 3 ≤ n ∧ Nat.Prime n)]
    change (∑ n ∈ S_oddP, _) + (∑ n ∈ S_rem, _) = _
    rw [hmain_eq]
  have hrem_nn :
      0 ≤ ∑ n ∈ S_rem,
        ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + 2) :=
    Finset.sum_nonneg fun n _ =>
      mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg
  refine ⟨by linarith only [hsplit, hrem_nn], ?_⟩
  have hdiff :
      twinChebyshevPsi2 N - oddPrimeShiftedVonMangoldtSum N =
        ∑ n ∈ S_rem,
          ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + 2) := by
    linarith only [hsplit]
  rw [hdiff]
  -- Split `S_rem` into `{2}` and `S_rem.filter (· ≠ 2)`:
  have h2_mem : 2 ∈ S_rem := by
    simp only [S_rem, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, hN2⟩, by omega⟩
  rw [← Finset.add_sum_erase S_rem _ h2_mem]
  have hterm2 :
      ArithmeticFunction.vonMangoldt 2 * ArithmeticFunction.vonMangoldt (2 + 2) =
        (Real.log 2) ^ 2 := by
    have h4 : (2 + 2 : ℕ) = 2 ^ 2 := by norm_num
    rw [ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two, h4,
      ArithmeticFunction.vonMangoldt_apply_pow (by norm_num : 2 ≠ 0),
      ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two, sq]
    push_cast; rfl
  rw [hterm2]
  refine add_le_add le_rfl ?_
  -- Every nonzero term in `S_rem.erase 2` lies in `properPrimePowersUpTo N`:
  have hM1 : 1 ≤ N + 2 := by omega
  have hlog_nn : 0 ≤ Real.log ((N + 2 : ℕ) : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hM1)
  let f_ψ : ℕ → ℝ := fun n =>
    ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + 2)
  calc ∑ n ∈ S_rem.erase 2, f_ψ n
      = ∑ n ∈ (S_rem.erase 2).filter (fun n => f_ψ n ≠ 0), f_ψ n :=
        (Finset.sum_filter_ne_zero _).symm
    _ ≤ ∑ n ∈ properPrimePowersUpTo N, f_ψ n := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ =>
          mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg)
        intro n hn
        rcases Finset.mem_filter.mp hn with ⟨hn_er, hne0⟩
        have hne2 : n ≠ 2 := (Finset.mem_erase.mp hn_er).1
        rcases Finset.mem_filter.mp (Finset.mem_erase.mp hn_er).2 with ⟨hn_icc, hnot_oddP⟩
        have hΛn_ne0 : ArithmeticFunction.vonMangoldt n ≠ 0 := fun h0 => by
          dsimp [f_ψ] at hne0; rw [h0, zero_mul] at hne0; exact hne0 rfl
        have hpp : IsPrimePow n := by
          by_contra hnot_pp
          exact hΛn_ne0 (ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnot_pp)
        have hnot_pr : ¬ Nat.Prime n := fun hpr => by
          have h2le := hpr.two_le
          exact hnot_oddP ⟨by omega, hpr⟩
        unfold properPrimePowersUpTo
        exact Finset.mem_filter.mpr ⟨hn_icc, hpp, hnot_pr⟩
    _ ≤ ∑ _n ∈ properPrimePowersUpTo N, (Real.log ((N + 2 : ℕ) : ℝ)) ^ 2 := by
        refine Finset.sum_le_sum fun n hn => ?_
        unfold properPrimePowersUpTo at hn
        have hnN : n ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
        rw [sq]
        exact mul_le_mul
          (vonMangoldt_le_log_of_le (by omega : n ≤ N + 2) hM1)
          (vonMangoldt_le_log_of_le (by omega : n + 2 ≤ N + 2) hM1)
          ArithmeticFunction.vonMangoldt_nonneg hlog_nn
    _ = ((properPrimePowersUpTo N).card : ℝ) * (Real.log ((N + 2 : ℕ) : ℝ)) ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (N.sqrt : ℝ) * (Nat.log 2 N : ℝ) * (Real.log ((N + 2 : ℕ) : ℝ)) ^ 2 := by
        have hcard : ((properPrimePowersUpTo N).card : ℝ) ≤ (N.sqrt : ℝ) * (Nat.log 2 N : ℝ) := by
          exact_mod_cast properPrimePowersUpTo_card_le N
        exact mul_le_mul_of_nonneg_right hcard (sq_nonneg _)

/-- **Explicit Shifted Prime-Power Error Bound Between `oddPrimeShiftedVonMangoldtSum N` and
`twinPrimeLogProdSum N`**:
Bounds `(log p) Λ(p + 2)` on proper prime powers `p + 2 = q^e` (`e ≥ 2`) via
`properPrimePowersUpTo_card_le (N + 2)`. -/
theorem twinPrimeLogProdSum_le_and_oddPrimeShifted_sub_le {N : ℕ} (hN2 : 2 ≤ N) :
    twinPrimeLogProdSum N ≤ oddPrimeShiftedVonMangoldtSum N ∧
      oddPrimeShiftedVonMangoldtSum N - twinPrimeLogProdSum N ≤
        ((N + 2).sqrt : ℝ) * (Nat.log 2 (N + 2) : ℝ) * (Real.log ((N + 2 : ℕ) : ℝ)) ^ 2 := by
  let P_odd := (Finset.Icc 3 N).filter Nat.Prime
  have htwin_filt :
      P_odd.filter (fun p => Nat.Prime (p + 2)) =
        (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ Nat.Prime (p + 2)) := by
    ext p
    simp only [P_odd, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨h3, hpN⟩, hp⟩, hp2⟩
      exact ⟨⟨by omega, hpN⟩, hp, hp2⟩
    · rintro ⟨⟨_, hpN⟩, hp, hp2⟩
      have hne2 : p ≠ 2 := by
        rintro rfl
        exact absurd hp2 (by decide)
      have h2le := hp.two_le
      exact ⟨⟨⟨by omega, hpN⟩, hp⟩, hp2⟩
  have htwin_eq :
      (∑ p ∈ P_odd.filter (fun p => Nat.Prime (p + 2)),
        Real.log (p : ℝ) * ArithmeticFunction.vonMangoldt (p + 2)) =
        twinPrimeLogProdSum N := by
    rw [htwin_filt]
    unfold twinPrimeLogProdSum
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2.2]
  have hsplit :
      oddPrimeShiftedVonMangoldtSum N =
        twinPrimeLogProdSum N +
          ∑ p ∈ P_odd.filter (fun p => ¬ Nat.Prime (p + 2)),
            Real.log (p : ℝ) * ArithmeticFunction.vonMangoldt (p + 2) := by
    unfold oddPrimeShiftedVonMangoldtSum
    rw [← Finset.sum_filter_add_sum_filter_not P_odd (fun p => Nat.Prime (p + 2)), htwin_eq]
  have hrem_nn :
      0 ≤ ∑ p ∈ P_odd.filter (fun p => ¬ Nat.Prime (p + 2)),
        Real.log (p : ℝ) * ArithmeticFunction.vonMangoldt (p + 2) :=
    Finset.sum_nonneg fun p hp =>
      mul_nonneg
        (Real.log_nonneg (Nat.one_le_cast.mpr
          (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.pos))
        ArithmeticFunction.vonMangoldt_nonneg
  refine ⟨by linarith only [hsplit, hrem_nn], ?_⟩
  have hdiff :
      oddPrimeShiftedVonMangoldtSum N - twinPrimeLogProdSum N =
        ∑ p ∈ P_odd.filter (fun p => ¬ Nat.Prime (p + 2)),
          Real.log (p : ℝ) * ArithmeticFunction.vonMangoldt (p + 2) := by
    linarith only [hsplit]
  rw [hdiff]
  let T := P_odd.filter (fun p => p + 2 ∈ properPrimePowersUpTo (N + 2))
  have hM1 : 1 ≤ N + 2 := by omega
  have hlog_nn : 0 ≤ Real.log ((N + 2 : ℕ) : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hM1)
  have hcard_T : T.card ≤ (N + 2).sqrt * Nat.log 2 (N + 2) := by
    have hsub : T.image (· + 2) ⊆ properPrimePowersUpTo (N + 2) := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨p, hp, rfl⟩
      exact (Finset.mem_filter.mp hp).2
    calc T.card = (T.image (· + 2)).card :=
          (Finset.card_image_of_injective T (add_left_injective 2)).symm
      _ ≤ (properPrimePowersUpTo (N + 2)).card := Finset.card_le_card hsub
      _ ≤ (N + 2).sqrt * Nat.log 2 (N + 2) := properPrimePowersUpTo_card_le (N + 2)
  let f_p : ℕ → ℝ := fun p => Real.log (p : ℝ) * ArithmeticFunction.vonMangoldt (p + 2)
  calc ∑ p ∈ P_odd.filter (fun p => ¬ Nat.Prime (p + 2)), f_p p
      = ∑ p ∈ (P_odd.filter (fun p => ¬ Nat.Prime (p + 2))).filter (fun p => f_p p ≠ 0), f_p p :=
        (Finset.sum_filter_ne_zero _).symm
    _ ≤ ∑ p ∈ T, f_p p := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p hp _ =>
          mul_nonneg
            (Real.log_nonneg (Nat.one_le_cast.mpr
              (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.pos))
            ArithmeticFunction.vonMangoldt_nonneg)
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hp_f, hne0⟩
        rcases Finset.mem_filter.mp hp_f with ⟨hpP, hnot_pr2⟩
        have hpN : p ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp hpP).1).2
        have hΛ_ne0 : ArithmeticFunction.vonMangoldt (p + 2) ≠ 0 := fun h0 => by
          dsimp [f_p] at hne0; rw [h0, mul_zero] at hne0; exact hne0 rfl
        have hpp2 : IsPrimePow (p + 2) := by
          by_contra hnot_pp
          exact hΛ_ne0 (ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnot_pp)
        refine Finset.mem_filter.mpr ⟨hpP, ?_⟩
        unfold properPrimePowersUpTo
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hpp2, hnot_pr2⟩
    _ ≤ ∑ _p ∈ T, (Real.log ((N + 2 : ℕ) : ℝ)) ^ 2 := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hpP := (Finset.mem_filter.mp hp).1
        have hp_pr := (Finset.mem_filter.mp hpP).2
        have hpN : p ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp hpP).1).2
        rw [sq]
        exact mul_le_mul
          (Real.log_le_log (Nat.cast_pos.mpr hp_pr.pos) (Nat.cast_le.mpr (by omega : p ≤ N + 2)))
          (vonMangoldt_le_log_of_le (by omega : p + 2 ≤ N + 2) hM1)
          ArithmeticFunction.vonMangoldt_nonneg hlog_nn
    _ = (T.card : ℝ) * (Real.log ((N + 2 : ℕ) : ℝ)) ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((N + 2).sqrt : ℝ) * (Nat.log 2 (N + 2) : ℝ) * (Real.log ((N + 2 : ℕ) : ℝ)) ^ 2 := by
        have hc : (T.card : ℝ) ≤ ((N + 2).sqrt : ℝ) * (Nat.log 2 (N + 2) : ℝ) := by
          exact_mod_cast hcard_T
        exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)

private lemma tendsto_sqrt_mul_natLog_mul_log_sq_div_p52 :
    Tendsto
      (fun N : ℕ =>
        (((N + 2).sqrt : ℝ) * (Nat.log 2 (N + 2) : ℝ) * (Real.log ((N + 2 : ℕ) : ℝ)) ^ 2) /
          (N : ℝ))
      atTop (𝓝 0) := by
  set C₃ : ℝ := (max 1 ((3 : ℝ) / (1 / 4 : ℝ))) ^ 3
  have hr4 : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 4 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases ((Filter.eventually_ge_atTop 16).and
    (hr4.eventually_gt_atTop (16 * C₃ / ε))).exists with ⟨N₀, hN₀16, hr_big⟩
  refine ⟨N₀, fun N hN => ?_⟩
  have hN16 : 16 ≤ N := le_trans hN₀16 hN
  have hN16_r : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN16
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN1_r : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hNp2_le_2N : ((N + 2 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by push_cast; linarith
  have hNp2_le_N54 : ((N + 2 : ℕ) : ℝ) ≤ (N : ℝ) ^ (5 / 4 : ℝ) := by
    have hN4_ge2 : (2 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
      calc (2 : ℝ) = ((16 : ℝ)) ^ (1 / 4 : ℝ) := by
            have : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
            rw [this, ← Real.rpow_natCast 2 4, ← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ (N : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by norm_num) hN16_r (by norm_num)
    have hsp : (N : ℝ) ^ (5 / 4 : ℝ) = (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) := by
      have h1 : (5 / 4 : ℝ) = (1 / 4 : ℝ) + 1 := by norm_num
      rw [h1, Real.rpow_add hN_pos, Real.rpow_one]
    rw [hsp]; push_cast; nlinarith
  have hsqrt_le : (((N + 2).sqrt : ℕ) : ℝ) ≤ 2 * (N : ℝ) ^ (1 / 2 : ℝ) := by
    have hsq : ((N + 2).sqrt : ℝ) ^ 2 ≤ 2 * (N : ℝ) := by
      have h1 : (N + 2).sqrt * (N + 2).sqrt ≤ N + 2 := Nat.sqrt_le (N + 2)
      have h2 : (((N + 2).sqrt : ℝ)) ^ 2 ≤ ((N + 2 : ℕ) : ℝ) := by rw [sq]; exact_mod_cast h1
      exact h2.trans hNp2_le_2N
    have htarget : (2 * (N : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = 4 * (N : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hN_pos.le]
      norm_num
    have hlt_sq : (((N + 2).sqrt : ℝ)) ^ 2 ≤ (2 * (N : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by
      linarith
    exact (sq_le_sq₀ (Nat.cast_nonneg _) (by positivity)).mp hlt_sq
  have hnatLog_le : (Nat.log 2 (N + 2) : ℝ) ≤ 2 * Real.log ((N + 2 : ℕ) : ℝ) := by
    have hpow : (2 : ℝ) ^ (Nat.log 2 (N + 2)) ≤ ((N + 2 : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (show N + 2 ≠ 0 by omega)
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hlog
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 (N + 2))]
  have hlog3 := log_pow_le_const_mul_rpow_p52 (by norm_num : (0 : ℝ) < 1 / 4) 3 hN1_r
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  have hrN_mono : (N₀ : ℝ) ^ (1 / 4 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hN) (by norm_num)
  have hlog_Np2_tight : Real.log ((N + 2 : ℕ) : ℝ) ≤ (5 / 4 : ℝ) * Real.log (N : ℝ) := by
    have h1 := Real.log_le_log (by positivity) hNp2_le_N54
    rw [Real.log_rpow hN_pos] at h1
    exact h1
  have hnum_tight :
      (((N + 2).sqrt : ℝ) * (Nat.log 2 (N + 2) : ℝ) * (Real.log ((N + 2 : ℕ) : ℝ)) ^ 2) ≤
        16 * C₃ * (N : ℝ) ^ (3 / 4 : ℝ) := by
    have hlog_nn : 0 ≤ Real.log ((N + 2 : ℕ) : ℝ) := Real.log_nonneg (by push_cast; linarith)
    have hprod_log :
        (Nat.log 2 (N + 2) : ℝ) * (Real.log ((N + 2 : ℕ) : ℝ)) ^ 2 ≤
          4 * (Real.log (N : ℝ)) ^ 3 := by
      calc (Nat.log 2 (N + 2) : ℝ) * (Real.log ((N + 2 : ℕ) : ℝ)) ^ 2
          ≤ (2 * Real.log ((N + 2 : ℕ) : ℝ)) * (Real.log ((N + 2 : ℕ) : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_right hnatLog_le (sq_nonneg _)
        _ = 2 * (Real.log ((N + 2 : ℕ) : ℝ)) ^ 3 := by ring
        _ ≤ 2 * ((5 / 4 : ℝ) * Real.log (N : ℝ)) ^ 3 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog_nn hlog_Np2_tight 3) (by norm_num)
        _ = (125 / 32 : ℝ) * (Real.log (N : ℝ)) ^ 3 := by ring
        _ ≤ 4 * (Real.log (N : ℝ)) ^ 3 :=
            mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg (Real.log_nonneg hN1_r) 3)
    have hr34 : (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) = (N : ℝ) ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_add hN_pos]; congr 1; norm_num
    calc (((N + 2).sqrt : ℝ) * (Nat.log 2 (N + 2) : ℝ) * (Real.log ((N + 2 : ℕ) : ℝ)) ^ 2)
        = (((N + 2).sqrt : ℝ)) * ((Nat.log 2 (N + 2) : ℝ) * (Real.log ((N + 2 : ℕ) : ℝ)) ^ 2) := by
          ring
      _ ≤ (2 * (N : ℝ) ^ (1 / 2 : ℝ)) * (4 * (Real.log (N : ℝ)) ^ 3) :=
          mul_le_mul hsqrt_le hprod_log (by positivity) (by positivity)
      _ ≤ (2 * (N : ℝ) ^ (1 / 2 : ℝ)) * (4 * (C₃ * (N : ℝ) ^ (1 / 4 : ℝ))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          dsimp [C₃] at hlog3 ⊢; linarith only [hlog3]
      _ = 8 * C₃ * (N : ℝ) ^ (3 / 4 : ℝ) := by rw [← hr34]; ring
      _ ≤ 16 * C₃ * (N : ℝ) ^ (3 / 4 : ℝ) := by
          have : 0 ≤ C₃ * (N : ℝ) ^ (3 / 4 : ℝ) := by dsimp [C₃]; positivity
          linarith
  have hr_split : (N : ℝ) = (N : ℝ) ^ (3 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) := by
    conv_lhs => rw [← Real.rpow_one (N : ℝ)]
    rw [← Real.rpow_add hN_pos]; congr 1; norm_num
  rw [div_lt_iff₀ hN_pos]
  calc (((N + 2).sqrt : ℝ) * (Nat.log 2 (N + 2) : ℝ) * (Real.log ((N + 2 : ℕ) : ℝ)) ^ 2)
      ≤ 16 * C₃ * (N : ℝ) ^ (3 / 4 : ℝ) := hnum_tight
    _ < (ε * (N : ℝ) ^ (1 / 4 : ℝ)) * (N : ℝ) ^ (3 / 4 : ℝ) := by
        refine mul_lt_mul_of_pos_right ?_ (Real.rpow_pos_of_pos hN_pos _)
        have hgt : 16 * C₃ / ε < (N : ℝ) ^ (1 / 4 : ℝ) := lt_of_lt_of_le hr_big hrN_mono
        have := (div_lt_iff₀ hε).mp hgt
        linarith
    _ = ε * ((N : ℝ) ^ (3 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)) := by ring
    _ = ε * (N : ℝ) := by rw [← hr_split]

/-- Elementary asymptotic equivalence between `twinPrimeLogProdSum N / N → L` and
`(twinPrimeCountUpTo N) * (log N)^2 / N → L`. -/
theorem tendsto_twinPrimeCountUpTo_of_tendsto_twinPrimeLogProdSum
    {L : ℝ} (hL_nn : 0 ≤ L)
    (htend : Tendsto (fun N : ℕ => twinPrimeLogProdSum N / (N : ℝ)) atTop (𝓝 L)) :
    Tendsto
      (fun N : ℕ => (twinPrimeCountUpTo N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (N : ℝ))
      atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set η : ℝ := min (1 / 4 : ℝ) (ε / (16 * (L + 1)))
  have hL1_pos : 0 < L + 1 := by linarith
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_le_quarter : η ≤ 1 / 4 := min_le_left _ _
  have hη_L1 : η * (L + 1) ≤ ε / 16 := by
    have h1 : η ≤ ε / (16 * (L + 1)) := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_right h1 hL1_pos.le
    have hne : (16 * (L + 1) : ℝ) ≠ 0 := by positivity
    calc η * (L + 1) ≤ (ε / (16 * (L + 1))) * (L + 1) := h2
      _ = ε / 16 := by field_simp [hL1_pos.ne']
  set C₂ : ℝ := (max 1 ((2 : ℝ) / (η / 2))) ^ 2
  have hr_η2 : Tendsto (fun N : ℕ => (N : ℝ) ^ (η / 2)) atTop atTop :=
    (tendsto_rpow_atTop (half_pos hη_pos)).comp tendsto_natCast_atTop_atTop
  have hev_close := (Metric.tendsto_atTop.mp htend) (min (ε / 4) 1) (lt_min (by positivity) zero_lt_one)
  rcases hev_close with ⟨N₁, hN₁⟩
  rcases ((Filter.eventually_ge_atTop (max 16 N₁)).and
    (hr_η2.eventually_gt_atTop (max 2 (4 * C₂ / ε)))).exists with ⟨N₀, hN₀_ge, hr_big⟩
  refine ⟨N₀, fun N hN => ?_⟩
  have hN_ge_max : max 16 N₁ ≤ N := le_trans hN₀_ge hN
  have hN16 : 16 ≤ N := le_trans (le_max_left 16 N₁) hN_ge_max
  have hN_N1 : N₁ ≤ N := le_trans (le_max_right 16 N₁) hN_ge_max
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN1_r : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hr_mono : (N₀ : ℝ) ^ (η / 2) ≤ (N : ℝ) ^ (η / 2) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hN) (half_pos hη_pos).le
  have hrN_gt : max 2 (4 * C₂ / ε) < (N : ℝ) ^ (η / 2) := lt_of_lt_of_le hr_big hr_mono
  have hrN_η_ge2 : (2 : ℝ) ≤ (N : ℝ) ^ η := by
    have h1 : (2 : ℝ) ≤ (N : ℝ) ^ (η / 2) := (le_max_left _ _).trans hrN_gt.le
    have h2 : (N : ℝ) ^ (η / 2) ≤ (N : ℝ) ^ η :=
      Real.rpow_le_rpow_of_exponent_le hN1_r (by linarith only [hη_pos])
    exact h1.trans h2
  have hclose := hN₁ N hN_N1
  rw [Real.dist_eq] at hclose
  have hclose_ε4 : |twinPrimeLogProdSum N / (N : ℝ) - L| < ε / 4 :=
    lt_of_lt_of_le hclose (min_le_left _ _)
  have hclose_1 : |twinPrimeLogProdSum N / (N : ℝ) - L| < 1 :=
    lt_of_lt_of_le hclose (min_le_right _ _)
  have hQ_le_L1 : twinPrimeLogProdSum N / (N : ℝ) ≤ L + 1 := by
    linarith [(abs_lt.mp hclose_1).2]
  have hQ_nn : 0 ≤ twinPrimeLogProdSum N / (N : ℝ) := by
    refine div_nonneg ?_ hN_pos.le
    unfold twinPrimeLogProdSum
    exact Finset.sum_nonneg fun p hp =>
      mul_nonneg
        (Real.log_nonneg (Nat.one_le_cast.mpr (Finset.mem_filter.mp hp).2.1.pos))
        (Real.log_nonneg (by push_cast; linarith))
  -- Lower bound on `(twinPrimeCountUpTo N) * (log N)^2 / N`:
  have hlog_Np2_le : Real.log ((N + 2 : ℕ) : ℝ) ≤ (1 + η) * Real.log (N : ℝ) := by
    have hN16_r : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN16
    have hle_pow : ((N + 2 : ℕ) : ℝ) ≤ (N : ℝ) ^ (1 + η) := by
      have hsp : (N : ℝ) ^ (1 + η) = (N : ℝ) * (N : ℝ) ^ η := by
        rw [Real.rpow_add hN_pos, Real.rpow_one]
      rw [hsp]; push_cast; nlinarith [hrN_η_ge2, hN16_r]
    have h1 := Real.log_le_log (by positivity) hle_pow
    rwa [Real.log_rpow hN_pos] at h1
  have hsum_le_cnt :
      twinPrimeLogProdSum N ≤
        (1 + η) * (twinPrimeCountUpTo N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
    unfold twinPrimeLogProdSum twinPrimeCountUpTo
    calc ∑ p ∈ (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ Nat.Prime (p + 2)),
          Real.log (p : ℝ) * Real.log ((p + 2 : ℕ) : ℝ)
        ≤ ∑ _p ∈ (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ Nat.Prime (p + 2)),
            Real.log (N : ℝ) * ((1 + η) * Real.log (N : ℝ)) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp_pr := (Finset.mem_filter.mp hp).2.1
          have hpN : p ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
          exact mul_le_mul
            (Real.log_le_log (Nat.cast_pos.mpr hp_pr.pos) (Nat.cast_le.mpr hpN))
            ((Real.log_le_log (by positivity) (Nat.cast_le.mpr (by omega : p + 2 ≤ N + 2))).trans
              hlog_Np2_le)
            (Real.log_nonneg (by push_cast; linarith))
            hlog_pos.le
      _ = ((((Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ Nat.Prime (p + 2))).card : ℕ) : ℝ) *
            (Real.log (N : ℝ) * ((1 + η) * Real.log (N : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (1 + η) * ((((Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ Nat.Prime (p + 2))).card : ℕ) : ℝ) *
            (Real.log (N : ℝ)) ^ 2 := by ring
  have hlo_cnt :
      L - ε < (twinPrimeCountUpTo N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (N : ℝ) := by
    have h1 : (twinPrimeLogProdSum N / (N : ℝ)) / (1 + η) ≤
        (twinPrimeCountUpTo N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (N : ℝ) := by
      rw [div_le_iff₀ (by linarith only [hη_pos] : 0 < 1 + η)]
      have hd := div_le_div_of_nonneg_right hsum_le_cnt hN_pos.le
      linarith [show ((1 + η) * (twinPrimeCountUpTo N : ℝ) * (Real.log (N : ℝ)) ^ 2) / (N : ℝ) =
        ((twinPrimeCountUpTo N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (N : ℝ)) * (1 + η) by ring]
    have hgt : L - ε < (twinPrimeLogProdSum N / (N : ℝ)) / (1 + η) := by
      rw [lt_div_iff₀ (by linarith only [hη_pos] : 0 < 1 + η)]
      have hq_lo : L - ε / 4 < twinPrimeLogProdSum N / (N : ℝ) := by
        linarith [(abs_lt.mp hclose_ε4).1]
      have hmul_expand : (L - ε) * (1 + η) = L + η * L - ε - η * ε := by ring
      have hηL : η * L ≤ ε / 16 := by nlinarith [hη_L1, hη_pos]
      have hηε : 0 < η * ε := mul_pos hη_pos hε
      linarith
    exact lt_of_lt_of_le hgt h1
  -- Upper bound on `(twinPrimeCountUpTo N) * (log N)^2 / N` by splitting at `Y = ⌊N^{1 - η}⌋₊`:
  set Y : ℕ := ⌊(N : ℝ) ^ (1 - η)⌋₊
  let T_all := (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ Nat.Prime (p + 2))
  let T_lo := T_all.filter (fun p => p ≤ Y)
  let T_hi := T_all.filter (fun p => ¬ p ≤ Y)
  have hcard_split : (twinPrimeCountUpTo N : ℝ) = (T_lo.card : ℝ) + (T_hi.card : ℝ) := by
    unfold twinPrimeCountUpTo
    change (T_all.card : ℝ) = _
    exact_mod_cast (Finset.card_filter_add_card_filter_not (s := T_all) (fun p => p ≤ Y)).symm
  have hlo_part : (T_lo.card : ℝ) * (Real.log (N : ℝ)) ^ 2 / (N : ℝ) < ε / 4 := by
    have hTlo_sub : T_lo ⊆ Finset.Icc 1 Y := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpT, hpY⟩
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hpT).1).1, hpY⟩
    have hcard_Y : (T_lo.card : ℝ) ≤ (N : ℝ) ^ (1 - η) := by
      calc (T_lo.card : ℝ) ≤ ((Finset.Icc 1 Y).card : ℝ) :=
            Nat.cast_le.mpr (Finset.card_le_card hTlo_sub)
        _ = (Y : ℝ) := by rw [Nat.card_Icc, Nat.add_sub_cancel]
        _ ≤ (N : ℝ) ^ (1 - η) := Nat.floor_le (by positivity)
    have hlog2 := log_pow_le_const_mul_rpow_p52 (half_pos hη_pos) 2 hN1_r
    have hr_sp : (N : ℝ) = (N : ℝ) ^ (1 - η) * (N : ℝ) ^ (η / 2) * (N : ℝ) ^ (η / 2) := by
      conv_lhs => rw [← Real.rpow_one (N : ℝ)]
      rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]; congr 1; ring
    rw [div_lt_iff₀ hN_pos]
    calc (T_lo.card : ℝ) * (Real.log (N : ℝ)) ^ 2
        ≤ (N : ℝ) ^ (1 - η) * (C₂ * (N : ℝ) ^ (η / 2)) :=
          mul_le_mul hcard_Y hlog2 (sq_nonneg _) (by positivity)
      _ = C₂ * ((N : ℝ) ^ (1 - η) * (N : ℝ) ^ (η / 2)) := by ring
      _ < (ε / 4 * (N : ℝ) ^ (η / 2)) * ((N : ℝ) ^ (1 - η) * (N : ℝ) ^ (η / 2)) := by
          refine mul_lt_mul_of_pos_right ?_ (by positivity)
          have hgt : 4 * C₂ / ε < (N : ℝ) ^ (η / 2) := lt_of_le_of_lt (le_max_right _ _) hrN_gt
          have := (div_lt_iff₀ hε).mp hgt
          linarith
      _ = ε / 4 * ((N : ℝ) ^ (1 - η) * (N : ℝ) ^ (η / 2) * (N : ℝ) ^ (η / 2)) := by ring
      _ = ε / 4 * (N : ℝ) := by rw [← hr_sp]
  have hhi_part :
      (T_hi.card : ℝ) * (Real.log (N : ℝ)) ^ 2 / (N : ℝ) ≤
        (twinPrimeLogProdSum N / (N : ℝ)) / (1 - η) ^ 2 := by
    have h1m_pos : 0 < 1 - η := by linarith only [hη_le_quarter]
    have hsum_ge_hi :
        (T_hi.card : ℝ) * ((1 - η) * Real.log (N : ℝ)) ^ 2 ≤ twinPrimeLogProdSum N := by
      unfold twinPrimeLogProdSum
      change _ ≤ ∑ p ∈ T_all, Real.log (p : ℝ) * Real.log ((p + 2 : ℕ) : ℝ)
      calc (T_hi.card : ℝ) * ((1 - η) * Real.log (N : ℝ)) ^ 2
          = ∑ _p ∈ T_hi, ((1 - η) * Real.log (N : ℝ)) * ((1 - η) * Real.log (N : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul, sq]
        _ ≤ ∑ p ∈ T_hi, Real.log (p : ℝ) * Real.log ((p + 2 : ℕ) : ℝ) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hp_gt_Y : Y < p := not_le.mp (Finset.mem_filter.mp hp).2
            have hp_gt_r : (N : ℝ) ^ (1 - η) < (p : ℝ) := by
              have hfl := Nat.lt_floor_add_one ((N : ℝ) ^ (1 - η))
              have hle1 : (Y : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast (show Y + 1 ≤ p by omega)
              dsimp [Y] at hle1; linarith
            have hlog_p : (1 - η) * Real.log (N : ℝ) ≤ Real.log (p : ℝ) := by
              have h1 := Real.log_le_log (Real.rpow_pos_of_pos hN_pos _) hp_gt_r.le
              rwa [Real.log_rpow hN_pos] at h1
            have hlog_p2 : (1 - η) * Real.log (N : ℝ) ≤ Real.log ((p + 2 : ℕ) : ℝ) :=
              hlog_p.trans (Real.log_le_log (by linarith [Real.rpow_pos_of_pos hN_pos (1 - η)])
                (Nat.cast_le.mpr (by omega)))
            have h1m_log_nn : 0 ≤ (1 - η) * Real.log (N : ℝ) := mul_nonneg h1m_pos.le hlog_pos.le
            exact mul_le_mul hlog_p hlog_p2 h1m_log_nn (h1m_log_nn.trans hlog_p)
        _ ≤ ∑ p ∈ T_all, Real.log (p : ℝ) * Real.log ((p + 2 : ℕ) : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p hp _ =>
              mul_nonneg
                (Real.log_nonneg (Nat.one_le_cast.mpr (Finset.mem_filter.mp hp).2.1.pos))
                (Real.log_nonneg (by push_cast; linarith))
    rw [le_div_iff₀ (sq_pos_of_pos h1m_pos)]
    have hd := div_le_div_of_nonneg_right hsum_ge_hi hN_pos.le
    linarith [show ((T_hi.card : ℝ) * ((1 - η) * Real.log (N : ℝ)) ^ 2) / (N : ℝ) =
      ((T_hi.card : ℝ) * (Real.log (N : ℝ)) ^ 2 / (N : ℝ)) * (1 - η) ^ 2 by ring]
  have hhi_cnt :
      (twinPrimeCountUpTo N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (N : ℝ) < L + ε := by
    have hadd :
        (twinPrimeCountUpTo N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (N : ℝ) =
          (T_lo.card : ℝ) * (Real.log (N : ℝ)) ^ 2 / (N : ℝ) +
            (T_hi.card : ℝ) * (Real.log (N : ℝ)) ^ 2 / (N : ℝ) := by
      rw [hcard_split]; ring
    have h1m_sq_ge : (9 / 16 : ℝ) ≤ (1 - η) ^ 2 := by nlinarith [hη_le_quarter]
    have h1m_sq_pos : 0 < (1 - η) ^ 2 := by linarith
    have hhi_lt : (twinPrimeLogProdSum N / (N : ℝ)) / (1 - η) ^ 2 < L + 3 * ε / 4 := by
      rw [div_lt_iff₀ h1m_sq_pos]
      have hq_hi : twinPrimeLogProdSum N / (N : ℝ) < L + ε / 4 := by
        linarith [(abs_lt.mp hclose_ε4).2]
      -- Show `L + ε / 4 ≤ (L + 3 * ε / 4) * (1 - η)^2`:
      -- `(L + 3 * ε / 4) * (1 - η)^2 - (L + ε / 4) = (ε / 2) * (1 - η)^2 - (2 * η - η^2) * (L + ε / 4)`?
      -- Wait: if `ε / 4` can be large when `ε` is large, bound via `twinPrimeLogProdSum N / N ≤ L + 1` AND `< L + ε / 4`!
      -- Even simpler: `Q / (1 - η)^2 - Q = Q * (2 * η - η^2) / (1 - η)^2 ≤ (L + 1) * (2 * η) / (9 / 16) ≤ 4 * η * (L + 1) ≤ ε / 4`!
      have hdiff_Q :
          (twinPrimeLogProdSum N / (N : ℝ)) * (1 - (1 - η) ^ 2) ≤ (ε / 4) * (1 - η) ^ 2 := by
        have h1 : 1 - (1 - η) ^ 2 ≤ 2 * η := by nlinarith [hη_pos]
        calc (twinPrimeLogProdSum N / (N : ℝ)) * (1 - (1 - η) ^ 2)
            ≤ (L + 1) * (2 * η) :=
              mul_le_mul hQ_le_L1 h1 (by nlinarith [hη_pos, hη_le_quarter]) hL1_pos.le
          _ = 2 * (η * (L + 1)) := by ring
          _ ≤ 2 * (ε / 16) := mul_le_mul_of_nonneg_left hη_L1 (by norm_num)
          _ = ε / 8 := by ring
          _ ≤ (ε / 4) * (9 / 16 : ℝ) := by linarith
          _ ≤ (ε / 4) * (1 - η) ^ 2 := mul_le_mul_of_nonneg_left h1m_sq_ge (by positivity)
      have hq_hi2 : (twinPrimeLogProdSum N / (N : ℝ)) * (1 - η) ^ 2 +
          (twinPrimeLogProdSum N / (N : ℝ)) * (1 - (1 - η) ^ 2) =
          twinPrimeLogProdSum N / (N : ℝ) := by ring
      have hq_mul : (twinPrimeLogProdSum N / (N : ℝ)) * (1 - η) ^ 2 <
          (L + ε / 2) * (1 - η) ^ 2 := by
        --Wait: `hq_hi : Q < L + ε / 4` multiplied by `(1 - η)^2 > 0` gives `Q * (1 - η)^2 < (L + ε / 4) * (1 - η)^2`!
        have hm := mul_lt_mul_of_pos_right hq_hi h1m_sq_pos
        have hle2 : (L + ε / 4) * (1 - η) ^ 2 ≤ (L + ε / 2) * (1 - η) ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) h1m_sq_pos.le
        exact lt_of_lt_of_le hm hle2
      linarith
    linarith [hadd, hlo_part, hhi_part, hhi_lt]
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Odd residue `q - 2` is coprime to `q` for every odd integer `q ≥ 3`. -/
theorem coprime_sub_two_of_odd {q : ℕ} (hq3 : 3 ≤ q) (hodd : q % 2 = 1) :
    Nat.Coprime (q - 2) q := by
  unfold Nat.Coprime
  set g := Nat.gcd (q - 2) q
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right (q - 2) (by omega)
  have hd1 : g ∣ q - 2 := Nat.gcd_dvd_left (q - 2) q
  have hd2 : g ∣ q := Nat.gcd_dvd_right (q - 2) q
  have hd_two : g ∣ 2 := by
    have hsub : q - (q - 2) = 2 := by omega
    rw [← hsub]
    exact Nat.dvd_sub hd2 hd1
  have hg_le2 : g ≤ 2 := Nat.le_of_dvd (by norm_num) hd_two
  have hg_ne2 : g ≠ 2 := fun h2 => by
    rw [h2] at hd2
    rcases hd2 with ⟨m, rfl⟩
    omega
  omega

/-- **Exact Odd-Modulus Shifted-Prime Finset Identity (`q ≥ 3`, `q % 2 = 1`)**:
For every odd modulus `q ≥ 3` and cutoff `y : ℕ`, the odd primes `3 ≤ p ≤ y` with `q ∣ p + 2`
coincide **as an exact Finset** with all primes `1 ≤ p ≤ y` satisfying `p % q = (q - 2) % q`
(since `p = 2` has `2 % q = 2 ≠ q - 2` whenever `q` is odd). -/
theorem filter_Icc_three_prime_dvd_add_two_eq_ap {y q : ℕ} (hq3 : 3 ≤ q) (hodd : q % 2 = 1) :
    (Finset.Icc 3 y).filter (fun p => Nat.Prime p ∧ q ∣ p + 2) =
      (Finset.Icc 1 y).filter (fun p => Nat.Prime p ∧ p % q = (q - 2) % q) := by
  have hqm2_mod : (q - 2) % q = q - 2 := Nat.mod_eq_of_lt (by omega)
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hp3, hpy⟩, hp_pr, ⟨m, hm⟩⟩
    have hm1 : 1 ≤ m := by
      by_contra hm0
      have h0 : m = 0 := by omega
      rw [h0, mul_zero] at hm; omega
    have hp_eq : p = (q - 2) + q * (m - 1) := by
      have hmul : q * (m - 1) + q = q * m := by
        calc q * (m - 1) + q = q * (m - 1 + 1) := by ring
          _ = q * m := by congr 1; omega
      omega
    have hp_mod : p % q = (q - 2) % q := by
      conv_lhs => rw [hp_eq]
      exact Nat.add_mul_mod_self_left (q - 2) q (m - 1)
    exact ⟨⟨by omega, hpy⟩, hp_pr, hp_mod⟩
  · rintro ⟨⟨_, hpy⟩, hp_pr, hp_mod⟩
    rw [hqm2_mod] at hp_mod
    have hp_ge2 : 2 ≤ p := hp_pr.two_le
    have hp_ne2 : p ≠ 2 := by
      rintro rfl
      have h2mod : 2 % q = 2 := Nat.mod_eq_of_lt (by omega)
      rw [h2mod] at hp_mod
      omega
    have hdiv := Nat.div_add_mod p q
    have hp2_eq : p + 2 = q * (p / q + 1) := by
      rw [mul_add, mul_one]; omega
    exact ⟨⟨by omega, hpy⟩, hp_pr, ⟨p / q + 1, hp2_eq⟩⟩

/-- **Explicit Small-Square Modulus Fiber Multiplicity Bound (`q = b^2 * k`,
Addressing Early Draft Feedback #28, Risk 1 & Suggestion 1)**:
For any square-factor cutoff `B : ℕ`, quotient cutoff `K : ℕ`, and target modulus `q ≥ 1`, the
number of pairs `(b, k) ∈ [1, B] × [1, K]` with `b^2 * k = q` is at most `min B q.divisors.card`. -/
theorem sq_mul_modulus_fiber_card_le (B K q : ℕ) (hq : 1 ≤ q) :
    (((Finset.Icc 1 B) ×ˢ (Finset.Icc 1 K)).filter (fun bk => bk.1 ^ 2 * bk.2 = q)).card ≤
      min B q.divisors.card := by
  let F := ((Finset.Icc 1 B) ×ˢ (Finset.Icc 1 K)).filter (fun bk => bk.1 ^ 2 * bk.2 = q)
  have hinj : Set.InjOn (fun bk : ℕ × ℕ => bk.1) (F : Set (ℕ × ℕ)) := by
    rintro ⟨b₁, k₁⟩ h1 ⟨b₂, k₂⟩ h2 hb_eq
    dsimp only at hb_eq
    subst hb_eq
    have hb1 : 1 ≤ b₁ := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).1).1
    have heq1 : b₁ ^ 2 * k₁ = q := (Finset.mem_filter.mp h1).2
    have heq2 : b₁ ^ 2 * k₂ = q := (Finset.mem_filter.mp h2).2
    have hk_eq : k₁ = k₂ :=
      Nat.eq_of_mul_eq_mul_left (pow_pos (by omega : 0 < b₁) 2) (heq1.trans heq2.symm)
    subst hk_eq; rfl
  refine le_min ?_ ?_
  · have h1 := Finset.card_le_card_of_injOn (fun bk : ℕ × ℕ => bk.1)
      (s := F) (t := Finset.Icc 1 B)
      (fun bk hbk => (Finset.mem_product.mp (Finset.mem_filter.mp hbk).1).1) hinj
    simpa only [Nat.card_Icc, Nat.add_sub_cancel] using h1
  · exact Finset.card_le_card_of_injOn (fun bk : ℕ × ℕ => bk.1)
      (s := F) (t := q.divisors)
      (fun bk hbk => by
        have heq : bk.1 ^ 2 * bk.2 = q := (Finset.mem_filter.mp hbk).2
        exact Nat.mem_divisors.mpr ⟨⟨bk.1 * bk.2, by rw [← heq]; ring⟩, by omega⟩)
      hinj

private lemma sum_Ioc_inv_sq_le_inv_p52 {B M : ℕ} (hB : 1 ≤ B) :
    (∑ b ∈ Finset.Ioc B M, (1 : ℝ) / (b : ℝ) ^ 2) ≤ 1 / (B : ℝ) := by
  by_cases hle : B ≤ M
  · have htel : ∀ m : ℕ, B ≤ m →
        (∑ b ∈ Finset.Ioc B m, (1 : ℝ) / (b : ℝ) ^ 2) ≤ 1 / (B : ℝ) - 1 / (m : ℝ) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        have hsp : Finset.Ioc B (k + 1) = insert (k + 1) (Finset.Ioc B k) := by
          ext b; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
        rw [hsp, Finset.sum_insert (by simp)]
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by omega) hk)
        have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) := by
          rw [div_sub_div _ _ hk_pos.ne' hk1_pos.ne', div_le_div_iff₀ (sq_pos_of_pos hk1_pos)
            (mul_pos hk_pos hk1_pos)]
          push_cast; nlinarith
        linarith
    have hM_nn : 0 ≤ (1 : ℝ) / (M : ℝ) := by positivity
    linarith [htel M hle]
  · have hemp : Finset.Ioc B M = ∅ := by
      ext b; simp only [Finset.mem_Ioc, Finset.notMem_empty, iff_false]; omega
    rw [hemp, Finset.sum_empty]
    positivity

private lemma card_filter_dvd_add_two_le_div_p52 (S : Finset ℕ) {N q : ℕ}
    (hS : ∀ p ∈ S, p ≤ N) (hq : 1 ≤ q) :
    (S.filter (fun p => q ∣ p + 2)).card ≤ (N + 2) / q := by
  have h1 := Finset.card_le_card_of_injOn (fun p => (p + 2) / q)
    (s := S.filter (fun p => q ∣ p + 2))
    (t := Finset.Icc 1 ((N + 2) / q))
    (fun p hp => by
      rcases Finset.mem_filter.mp hp with ⟨hpS, hqdvd⟩
      have hpN : p ≤ N := hS p hpS
      exact Finset.mem_Icc.mpr
        ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hqdvd) hq,
          Nat.div_le_div_right (by omega : p + 2 ≤ N + 2)⟩)
    (fun p₁ hp₁ p₂ hp₂ heq => by
      dsimp only at heq
      have hd1 : q * ((p₁ + 2) / q) = p₁ + 2 := Nat.mul_div_cancel' (Finset.mem_filter.mp hp₁).2
      have hd2 : q * ((p₂ + 2) / q) = p₂ + 2 := Nat.mul_div_cancel' (Finset.mem_filter.mp hp₂).2
      rw [heq] at hd1
      omega)
  simpa only [Nat.card_Icc, Nat.add_sub_cancel] using h1

private lemma abs_sum_Ioc_mul_monotone_le_p52 (p₀ N : ℕ) (g w : ℕ → ℝ) (M : ℝ)
    (hM_nn : 0 ≤ M)
    (hG : ∀ y ∈ Finset.Ioc p₀ N, |∑ p ∈ Finset.Ioc p₀ y, g p| ≤ M)
    (hw_nn : p₀ < N → 0 ≤ w (p₀ + 1))
    (hw_mono : ∀ y ∈ Finset.Ico (p₀ + 1) N, w y ≤ w (y + 1)) :
    |∑ p ∈ Finset.Ioc p₀ N, g p * w p| ≤ if p₀ < N then 2 * M * w N else 0 := by
  by_cases hlt : p₀ < N
  · rw [ite_true_p52 hlt]
    have hp1_le : p₀ + 1 ≤ N := hlt
    have habel : ∀ m : ℕ, p₀ + 1 ≤ m →
        (∑ p ∈ Finset.Ioc p₀ m, g p * w p) =
          (∑ p ∈ Finset.Ioc p₀ m, g p) * w m -
            ∑ y ∈ Finset.Ico (p₀ + 1) m,
              (∑ p ∈ Finset.Ioc p₀ y, g p) * (w (y + 1) - w y) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base =>
        have h1 : Finset.Ioc p₀ (p₀ + 1) = {p₀ + 1} := by
          ext p; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
        rw [h1]; simp
      | succ k hk ih =>
        have hsp1 : Finset.Ioc p₀ (k + 1) = insert (k + 1) (Finset.Ioc p₀ k) := by
          ext p; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
        have hsp2 : Finset.Ico (p₀ + 1) (k + 1) = insert k (Finset.Ico (p₀ + 1) k) := by
          ext y; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        have hnot1 : k + 1 ∉ Finset.Ioc p₀ k := by simp
        have hnot2 : k ∉ Finset.Ico (p₀ + 1) k := by simp
        rw [hsp1, Finset.sum_insert hnot1, ih, Finset.sum_insert hnot1,
          hsp2, Finset.sum_insert hnot2]
        ring
    have htel_w : ∀ m : ℕ, p₀ + 1 ≤ m → m ≤ N →
        (∑ y ∈ Finset.Ico (p₀ + 1) m, (w (y + 1) - w y)) = w m - w (p₀ + 1) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => intro _; simp
      | succ k hk ih =>
        intro hk1N
        have hsp2 : Finset.Ico (p₀ + 1) (k + 1) = insert k (Finset.Ico (p₀ + 1) k) := by
          ext y; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hsp2, Finset.sum_insert (by simp), ih (by omega)]
        ring
    have hw_diff_nn : ∀ y ∈ Finset.Ico (p₀ + 1) N, 0 ≤ w (y + 1) - w y := fun y hy =>
      sub_nonneg.mpr (hw_mono y hy)
    have hwN_nn : 0 ≤ w N := by
      have h1 := htel_w N hp1_le le_rfl
      have h2 : 0 ≤ ∑ y ∈ Finset.Ico (p₀ + 1) N, (w (y + 1) - w y) :=
        Finset.sum_nonneg hw_diff_nn
      have h3 := hw_nn hlt
      linarith
    rw [habel N hp1_le]
    calc |(∑ p ∈ Finset.Ioc p₀ N, g p) * w N -
            ∑ y ∈ Finset.Ico (p₀ + 1) N,
              (∑ p ∈ Finset.Ioc p₀ y, g p) * (w (y + 1) - w y)|
        ≤ |(∑ p ∈ Finset.Ioc p₀ N, g p) * w N| +
            |∑ y ∈ Finset.Ico (p₀ + 1) N,
              (∑ p ∈ Finset.Ioc p₀ y, g p) * (w (y + 1) - w y)| := abs_sub _ _
      _ ≤ (|(∑ p ∈ Finset.Ioc p₀ N, g p)| * |w N|) +
            ∑ y ∈ Finset.Ico (p₀ + 1) N,
              |(∑ p ∈ Finset.Ioc p₀ y, g p)| * |w (y + 1) - w y| := by
          rw [abs_mul]
          refine add_le_add le_rfl ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
          exact Finset.sum_le_sum fun y _ => by rw [abs_mul]
      _ ≤ M * w N + ∑ y ∈ Finset.Ico (p₀ + 1) N, M * (w (y + 1) - w y) := by
          rw [abs_of_nonneg hwN_nn]
          refine add_le_add
            (mul_le_mul_of_nonneg_right (hG N (Finset.mem_Ioc.mpr ⟨hlt, le_rfl⟩)) hwN_nn)
            (Finset.sum_le_sum fun y hy => ?_)
          rw [abs_of_nonneg (hw_diff_nn y hy)]
          have hy_Ioc : y ∈ Finset.Ioc p₀ N :=
            Finset.mem_Ioc.mpr ⟨by have := (Finset.mem_Ico.mp hy).1; omega,
              (Finset.mem_Ico.mp hy).2.le⟩
          exact mul_le_mul_of_nonneg_right (hG y hy_Ioc) (hw_diff_nn y hy)
      _ = M * w N + M * (w N - w (p₀ + 1)) := by
          rw [← Finset.mul_sum, htel_w N hp1_le le_rfl]
      _ ≤ 2 * M * w N := by
          have := mul_nonneg hM_nn (hw_nn hlt)
          linarith
  · rw [ite_false_p52 hlt]
    have hemp : Finset.Ioc p₀ N = ∅ := Finset.Ioc_eq_empty hlt
    rw [hemp, Finset.sum_empty, abs_zero]

/-- **Exact Swapped Triple-Sum Representation of `hingeS2Sum N R`**:
Swaps `p ∈ (Finset.Icc 3 N).filter Nat.Prime` to the innermost variable over odd `b ∈ [1, N + 2]`
and odd `k ∈ [1, ⌊(N + 2) / R⌋₊]` with exact cutoff `p ∈ Finset.Ioc (max 2 ⌊k * R - 2⌋₊) N`. -/
theorem hingeS2Sum_eq_swapped_odd_tripleSum {N : ℕ} (_hN3 : 3 ≤ N) {R : ℝ} (hR : 1 ≤ R) :
    hingeS2Sum N R =
      ∑ b ∈ (Finset.Icc 1 (N + 2)).filter (fun b => b % 2 = 1),
        (ArithmeticFunction.moebius b : ℝ) *
          ∑ k ∈ (Finset.Icc 1 ⌊((N + 2 : ℕ) : ℝ) / R⌋₊).filter (fun k => k % 2 = 1),
            (liouvilleSign k : ℝ) *
              ∑ p ∈ (Finset.Ioc (max 2 ⌊(k : ℝ) * R - 2⌋₊) N).filter
                  (fun p => Nat.Prime p ∧ b ^ 2 * k ∣ p + 2),
                ((liouvilleSign (p + 2) : ℝ) * Real.log (p : ℝ)) *
                  Real.log (((p + 2 : ℕ) : ℝ) / ((k : ℝ) * R)) := by
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  let P_odd := (Finset.Icc 3 N).filter Nat.Prime
  let B_odd := (Finset.Icc 1 (N + 2)).filter (fun b => b % 2 = 1)
  let K_odd := (Finset.Icc 1 ⌊((N + 2 : ℕ) : ℝ) / R⌋₊).filter (fun k => k % 2 = 1)
  have hp_equiv : ∀ (p b k : ℕ), p ∈ P_odd →
      ((k ∈ (p + 2).divisors.filter (fun k : ℕ => (k : ℝ) < ((p + 2 : ℕ) : ℝ) / R) ∧
        b ∈ (p + 2).divisors.filter (fun b : ℕ => b ^ 2 * k ∣ p + 2)) ↔
       (b ∈ B_odd ∧ k ∈ K_odd ∧
        p ∈ (Finset.Ioc (max 2 ⌊(k : ℝ) * R - 2⌋₊) N).filter
          (fun p => Nat.Prime p ∧ b ^ 2 * k ∣ p + 2))) := by
    intro p b k hp
    rcases Finset.mem_filter.mp hp with ⟨hp_icc, hp_pr⟩
    rcases Finset.mem_Icc.mp hp_icc with ⟨hp3, hpN⟩
    have hp2_odd : (p + 2) % 2 = 1 := by
      have hp_odd : p % 2 = 1 :=
        hp_pr.eq_two_or_odd.resolve_left (by omega)
      omega
    constructor
    · rintro ⟨hk_f, hb_f⟩
      rcases Finset.mem_filter.mp hk_f with ⟨hk_div, hk_lt⟩
      rcases Finset.mem_filter.mp hb_f with ⟨hb_div, hb2k_dvd⟩
      have hkm : k ∣ p + 2 := (Nat.mem_divisors.mp hk_div).1
      have hbm : b ∣ p + 2 := (Nat.mem_divisors.mp hb_div).1
      have hb_pos : 1 ≤ b := Nat.pos_of_dvd_of_pos hbm (by omega)
      have hk_pos : 1 ≤ k := Nat.pos_of_dvd_of_pos hkm (by omega)
      have hb_le : b ≤ N + 2 := (Nat.le_of_dvd (by omega) hbm).trans (by omega)
      have hk_odd : k % 2 = 1 := by
        rcases hkm with ⟨c, hc⟩
        have hmod : (k * c) % 2 = 1 := hc ▸ hp2_odd
        rw [Nat.mul_mod] at hmod
        by_contra hk0
        have h0 : k % 2 = 0 := by omega
        rw [h0, zero_mul] at hmod; norm_num at hmod
      have hb_odd : b % 2 = 1 := by
        rcases hbm with ⟨c, hc⟩
        have hmod : (b * c) % 2 = 1 := hc ▸ hp2_odd
        rw [Nat.mul_mod] at hmod
        by_contra hb0
        have h0 : b % 2 = 0 := by omega
        rw [h0, zero_mul] at hmod; norm_num at hmod
      have hk_le_K : k ≤ ⌊((N + 2 : ℕ) : ℝ) / R⌋₊ := by
        refine Nat.le_floor ?_
        exact hk_lt.le.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) hR_pos.le)
      have hkR_lt : (k : ℝ) * R - 2 < (p : ℝ) := by
        have h1 : (k : ℝ) * R < ((p + 2 : ℕ) : ℝ) := (lt_div_iff₀ hR_pos).mp hk_lt
        push_cast at h1; linarith
      have hfl_lt_p : ⌊(k : ℝ) * R - 2⌋₊ < p := by
        by_cases hnn : 0 ≤ (k : ℝ) * R - 2
        · exact Nat.cast_lt.mp ((Nat.floor_le hnn).trans_lt hkR_lt)
        · rw [Nat.floor_of_nonpos (le_of_not_ge hnn)]; omega
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hb_pos, hb_le⟩, hb_odd⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk_pos, hk_le_K⟩, hk_odd⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨max_lt (by omega) hfl_lt_p, hpN⟩,
          hp_pr, hb2k_dvd⟩⟩
    · rintro ⟨_, hk_K, hp_f⟩
      rcases Finset.mem_filter.mp hp_f with ⟨hp_Ioc, _, hb2k_dvd⟩
      have hmax_lt : max 2 ⌊(k : ℝ) * R - 2⌋₊ < p := (Finset.mem_Ioc.mp hp_Ioc).1
      have hfl_lt : ⌊(k : ℝ) * R - 2⌋₊ < p := lt_of_le_of_lt (le_max_right _ _) hmax_lt
      have hk_pos : 1 ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk_K).1).1
      have hkm : k ∣ p + 2 := (dvd_mul_left k (b ^ 2)).trans hb2k_dvd
      have hbm : b ∣ p + 2 :=
        ((show b ∣ b ^ 2 by rw [sq]; exact dvd_mul_right b b).trans
          (dvd_mul_right (b ^ 2) k)).trans hb2k_dvd
      have hk_lt : (k : ℝ) < ((p + 2 : ℕ) : ℝ) / R := by
        rw [lt_div_iff₀ hR_pos]
        have h1 : (k : ℝ) * R - 2 < (⌊(k : ℝ) * R - 2⌋₊ : ℝ) + 1 :=
          Nat.lt_floor_add_one ((k : ℝ) * R - 2)
        have h2 : (⌊(k : ℝ) * R - 2⌋₊ : ℝ) + 1 ≤ (p : ℝ) := by
          exact_mod_cast (show ⌊(k : ℝ) * R - 2⌋₊ + 1 ≤ p by omega)
        push_cast; linarith
      exact ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hkm, by omega⟩, hk_lt⟩,
        Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hbm, by omega⟩, hb2k_dvd⟩⟩
  -- Rewrite LHS & RHS to the common sum over `(p, b, k) ∈ P_odd ×ˢ B_odd ×ˢ K_odd`:
  unfold hingeS2Sum
  have hlhs :
      (∑ p ∈ P_odd,
        Real.log (p : ℝ) *
          ∑ k ∈ (p + 2).divisors.filter (fun k : ℕ => (k : ℝ) < ((p + 2 : ℕ) : ℝ) / R),
            (liouvilleSign k : ℝ) * (liouvilleSign (p + 2) : ℝ) *
              Real.log (((p + 2 : ℕ) : ℝ) / ((k : ℝ) * R)) *
              (∑ b ∈ (p + 2).divisors.filter (fun b : ℕ => b ^ 2 * k ∣ p + 2),
                (ArithmeticFunction.moebius b : ℝ))) =
      ∑ p ∈ P_odd, ∑ b ∈ B_odd, ∑ k ∈ K_odd,
        if p ∈ (Finset.Ioc (max 2 ⌊(k : ℝ) * R - 2⌋₊) N).filter
            (fun p => Nat.Prime p ∧ b ^ 2 * k ∣ p + 2) then
          (ArithmeticFunction.moebius b : ℝ) * (liouvilleSign k : ℝ) *
            (((liouvilleSign (p + 2) : ℝ) * Real.log (p : ℝ)) *
              Real.log (((p + 2 : ℕ) : ℝ) / ((k : ℝ) * R)))
        else 0 := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.mul_sum]
    calc ∑ k ∈ (p + 2).divisors.filter (fun k : ℕ => (k : ℝ) < ((p + 2 : ℕ) : ℝ) / R),
          Real.log (p : ℝ) * ((liouvilleSign k : ℝ) * (liouvilleSign (p + 2) : ℝ) *
            Real.log (((p + 2 : ℕ) : ℝ) / ((k : ℝ) * R)) *
            (∑ b ∈ (p + 2).divisors.filter (fun b : ℕ => b ^ 2 * k ∣ p + 2),
              (ArithmeticFunction.moebius b : ℝ)))
        = ∑ k ∈ K_odd, ∑ b ∈ B_odd,
            if p ∈ (Finset.Ioc (max 2 ⌊(k : ℝ) * R - 2⌋₊) N).filter
                (fun p => Nat.Prime p ∧ b ^ 2 * k ∣ p + 2) then
              (ArithmeticFunction.moebius b : ℝ) * (liouvilleSign k : ℝ) *
                (((liouvilleSign (p + 2) : ℝ) * Real.log (p : ℝ)) *
                  Real.log (((p + 2 : ℕ) : ℝ) / ((k : ℝ) * R)))
            else 0 := by
          have hsubK : (p + 2).divisors.filter (fun k : ℕ => (k : ℝ) < ((p + 2 : ℕ) : ℝ) / R) ⊆ K_odd := by
            intro k hk
            have h1 : 1 ∈ (p + 2).divisors.filter (fun b : ℕ => b ^ 2 * k ∣ p + 2) := by
              have hkm : k ∣ p + 2 := (Nat.mem_divisors.mp (Finset.mem_filter.mp hk).1).1
              have hp3 : 3 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
              exact Finset.mem_filter.mpr
                ⟨Nat.mem_divisors.mpr ⟨one_dvd _, by omega⟩, by simpa using hkm⟩
            exact ((hp_equiv p 1 k hp).mp ⟨hk, h1⟩).2.1
          have hstep1 :
              (∑ k ∈ (p + 2).divisors.filter (fun k : ℕ => (k : ℝ) < ((p + 2 : ℕ) : ℝ) / R),
                Real.log (p : ℝ) * ((liouvilleSign k : ℝ) * (liouvilleSign (p + 2) : ℝ) *
                  Real.log (((p + 2 : ℕ) : ℝ) / ((k : ℝ) * R)) *
                  (∑ b ∈ (p + 2).divisors.filter (fun b : ℕ => b ^ 2 * k ∣ p + 2),
                    (ArithmeticFunction.moebius b : ℝ)))) =
              ∑ k ∈ (p + 2).divisors.filter (fun k : ℕ => (k : ℝ) < ((p + 2 : ℕ) : ℝ) / R),
                ∑ b ∈ B_odd,
                  if p ∈ (Finset.Ioc (max 2 ⌊(k : ℝ) * R - 2⌋₊) N).filter
                      (fun p => Nat.Prime p ∧ b ^ 2 * k ∣ p + 2) then
                    (ArithmeticFunction.moebius b : ℝ) * (liouvilleSign k : ℝ) *
                      (((liouvilleSign (p + 2) : ℝ) * Real.log (p : ℝ)) *
                        Real.log (((p + 2 : ℕ) : ℝ) / ((k : ℝ) * R)))
                  else 0 := by
            refine Finset.sum_congr rfl fun k hk_in => ?_
            simp_rw [Finset.mul_sum]
            have hsubB : (p + 2).divisors.filter (fun b : ℕ => b ^ 2 * k ∣ p + 2) ⊆ B_odd :=
              fun b hb => ((hp_equiv p b k hp).mp ⟨hk_in, hb⟩).1
            have hcongrB :
                (∑ b ∈ (p + 2).divisors.filter (fun b : ℕ => b ^ 2 * k ∣ p + 2),
                  Real.log (p : ℝ) * ((liouvilleSign k : ℝ) * (liouvilleSign (p + 2) : ℝ) *
                    Real.log (((p + 2 : ℕ) : ℝ) / ((k : ℝ) * R)) *
                    (ArithmeticFunction.moebius b : ℝ))) =
                ∑ b ∈ (p + 2).divisors.filter (fun b : ℕ => b ^ 2 * k ∣ p + 2),
                  if p ∈ (Finset.Ioc (max 2 ⌊(k : ℝ) * R - 2⌋₊) N).filter
                      (fun p => Nat.Prime p ∧ b ^ 2 * k ∣ p + 2) then
                    (ArithmeticFunction.moebius b : ℝ) * (liouvilleSign k : ℝ) *
                      (((liouvilleSign (p + 2) : ℝ) * Real.log (p : ℝ)) *
                        Real.log (((p + 2 : ℕ) : ℝ) / ((k : ℝ) * R)))
                  else 0 := by
              refine Finset.sum_congr rfl fun b hb_in => ?_
              have hp_in := ((hp_equiv p b k hp).mp ⟨hk_in, hb_in⟩).2.2
              rw [ite_true_p52 hp_in]; ring
            rw [hcongrB]
            refine Finset.sum_subset hsubB fun b hbB hb_not => ?_
            have hp_out : p ∉ (Finset.Ioc (max 2 ⌊(k : ℝ) * R - 2⌋₊) N).filter
                (fun p => Nat.Prime p ∧ b ^ 2 * k ∣ p + 2) := fun h =>
              hb_not ((hp_equiv p b k hp).mpr ⟨hbB, hsubK hk_in, h⟩).2
            rw [ite_false_p52 hp_out]
          rw [hstep1]
          refine Finset.sum_subset hsubK fun k hkK hk_not => ?_
          refine Finset.sum_eq_zero fun b hbB => ?_
          have hp_out : p ∉ (Finset.Ioc (max 2 ⌊(k : ℝ) * R - 2⌋₊) N).filter
              (fun p => Nat.Prime p ∧ b ^ 2 * k ∣ p + 2) := fun h =>
            hk_not ((hp_equiv p b k hp).mpr ⟨hbB, hkK, h⟩).1
          rw [ite_false_p52 hp_out]
      _ = ∑ b ∈ B_odd, ∑ k ∈ K_odd,
            if p ∈ (Finset.Ioc (max 2 ⌊(k : ℝ) * R - 2⌋₊) N).filter
                (fun p => Nat.Prime p ∧ b ^ 2 * k ∣ p + 2) then
              (ArithmeticFunction.moebius b : ℝ) * (liouvilleSign k : ℝ) *
                (((liouvilleSign (p + 2) : ℝ) * Real.log (p : ℝ)) *
                  Real.log (((p + 2 : ℕ) : ℝ) / ((k : ℝ) * R)))
            else 0 := Finset.sum_comm
  change _ = ∑ b ∈ B_odd, (ArithmeticFunction.moebius b : ℝ) *
    ∑ k ∈ K_odd, (liouvilleSign k : ℝ) * _
  rw [hlhs, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp_rw [Finset.mul_sum]
  have hsubP :
      (Finset.Ioc (max 2 ⌊(k : ℝ) * R - 2⌋₊) N).filter
        (fun p => Nat.Prime p ∧ b ^ 2 * k ∣ p + 2) ⊆ P_odd := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp_Ioc, hp_pr, _⟩
    rcases Finset.mem_Ioc.mp hp_Ioc with ⟨hgt, hpN⟩
    have h2lt : 2 < p := lt_of_le_of_lt (le_max_left 2 _) hgt
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hpN⟩, hp_pr⟩
  rw [← Finset.sum_filter]
  have hfilt_eq :
      P_odd.filter (fun p => p ∈ (Finset.Ioc (max 2 ⌊(k : ℝ) * R - 2⌋₊) N).filter
        (fun p => Nat.Prime p ∧ b ^ 2 * k ∣ p + 2)) =
      (Finset.Ioc (max 2 ⌊(k : ℝ) * R - 2⌋₊) N).filter
        (fun p => Nat.Prime p ∧ b ^ 2 * k ∣ p + 2) := by
    ext p
    simp only [Finset.mem_filter]
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨hsubP (Finset.mem_filter.mpr h), h⟩
  rw [hfilt_eq]
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

/-- **Explicit `hingeS2Sum` Error Bound Decomposing Small Squares (`1 ≤ b ≤ B`) vs. Large Squares
(`b > B`) (Addressing Early Draft Feedback #28, Risk 1 & Suggestion 1)**:
For every `N ≥ 3`, `R ≥ 1`, square-factor cutoff `1 ≤ B ≤ N + 2`, modulus ceiling `Q ≥ 1` with
`B ^ 2 * ⌊(N + 2) / R⌋₊ ≤ Q`, and prefix majorant `M₄ : ℕ → ℝ` (`0 ≤ M₄ q`) bounding
`|pintzShiftedPrimeLiouvilleAddLogAPSum y q a| ≤ M₄ q` across all `y ∈ [1, N]` and coprime
`a ∈ [1, q]`, we have
`|hingeS2Sum N R| ≤ (4 * B * (∑_{1 ≤ q ≤ Q} M₄ q) + 4) * log(N + 2) +
  2 * (N + 2) * (log(N + 2))^3 / B`. -/
theorem abs_hingeS2Sum_le_smallSquares_add_largeSquareTail
    {N B Q : ℕ} (hN3 : 3 ≤ N) (hB1 : 1 ≤ B) (hBN : B ≤ N + 2)
    {R : ℝ} (hR : 1 ≤ R)
    (hQ_ge : B ^ 2 * ⌊((N + 2 : ℕ) : ℝ) / R⌋₊ ≤ Q) (hQ1 : 1 ≤ Q)
    (M₄ : ℕ → ℝ) (hM4_nn : ∀ q ∈ Finset.Icc 1 Q, 0 ≤ M₄ q)
    (hM4_bound : ∀ q ∈ Finset.Icc 1 Q, ∀ y ∈ Finset.Icc 1 N,
      ∀ a ∈ Finset.Icc 1 q, Nat.Coprime a q →
        |pintzShiftedPrimeLiouvilleAddLogAPSum y q a| ≤ M₄ q) :
    |hingeS2Sum N R| ≤
      (4 * (B : ℝ) * (∑ q ∈ Finset.Icc 1 Q, M₄ q) + 4) * Real.log ((N + 2 : ℕ) : ℝ) +
        2 * ((N + 2 : ℕ) : ℝ) * (Real.log ((N + 2 : ℕ) : ℝ)) ^ 3 / (B : ℝ) := by
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hlogNp2_pos : 0 < Real.log ((N + 2 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < N + 2 by omega))
  have hlogNp2_ge1 : (1 : ℝ) ≤ Real.log ((N + 2 : ℕ) : ℝ) := by
    have h5 : (Real.exp 1) ≤ ((N + 2 : ℕ) : ℝ) := by
      have : (5 : ℝ) ≤ ((N + 2 : ℕ) : ℝ) := by exact_mod_cast (show 5 ≤ N + 2 by omega)
      linarith [Real.exp_one_lt_d9]
    simpa using Real.log_le_log (Real.exp_pos 1) h5
  set K_max := ⌊((N + 2 : ℕ) : ℝ) / R⌋₊
  let K_odd := (Finset.Icc 1 K_max).filter (fun k => k % 2 = 1)
  let innerSum (b k : ℕ) : ℝ :=
    ∑ p ∈ (Finset.Ioc (max 2 ⌊(k : ℝ) * R - 2⌋₊) N).filter
        (fun p => Nat.Prime p ∧ b ^ 2 * k ∣ p + 2),
      ((liouvilleSign (p + 2) : ℝ) * Real.log (p : ℝ)) *
        Real.log (((p + 2 : ℕ) : ℝ) / ((k : ℝ) * R))
  have hpartB :
      (Finset.Icc 1 (N + 2)).filter (fun b => b % 2 = 1) =
        (Finset.Icc 1 B).filter (fun b => b % 2 = 1) ∪
          (Finset.Ioc B (N + 2)).filter (fun b => b % 2 = 1) := by
    ext b
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, ho⟩
      by_cases hle : b ≤ B
      · exact Or.inl ⟨⟨h1, hle⟩, ho⟩
      · exact Or.inr ⟨⟨by omega, h2⟩, ho⟩
    · rintro (⟨⟨h1, hle⟩, ho⟩ | ⟨⟨hgt, h2⟩, ho⟩)
      · exact ⟨⟨h1, hle.trans hBN⟩, ho⟩
      · exact ⟨⟨by omega, h2⟩, ho⟩
  have hdisjB :
      Disjoint ((Finset.Icc 1 B).filter (fun b => b % 2 = 1))
        ((Finset.Ioc B (N + 2)).filter (fun b => b % 2 = 1)) := by
    rw [Finset.disjoint_left]
    intro b h1 h2
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
    have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1
    omega
  rw [hingeS2Sum_eq_swapped_odd_tripleSum hN3 hR]
  change |∑ b ∈ (Finset.Icc 1 (N + 2)).filter (fun b => b % 2 = 1),
    (ArithmeticFunction.moebius b : ℝ) * ∑ k ∈ K_odd, (liouvilleSign k : ℝ) * innerSum b k| ≤ _
  rw [hpartB, Finset.sum_union hdisjB]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · -- Part A: Small squares `1 ≤ b ≤ B` via monotone-weight Abel summation + fiber injectivity:
    have hmoeb_abs : ∀ d : ℕ, |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := abs_moebius_real_le_one
    have hinner_small : ∀ b ∈ (Finset.Icc 1 B).filter (fun b => b % 2 = 1),
        ∀ k ∈ K_odd,
          |innerSum b k| ≤
            (4 * M₄ (b ^ 2 * k) + (if b = 1 ∧ k = 1 then 4 else 0)) *
              Real.log ((N + 2 : ℕ) : ℝ) := by
      intro b hb k hk
      rcases Finset.mem_filter.mp hb with ⟨hb_icc, hb_odd⟩
      rcases Finset.mem_Icc.mp hb_icc with ⟨hb1, hbB⟩
      rcases Finset.mem_filter.mp hk with ⟨hk_icc, hk_odd⟩
      rcases Finset.mem_Icc.mp hk_icc with ⟨hk1, hkK⟩
      set q := b ^ 2 * k
      have hq1 : 1 ≤ q := Nat.mul_pos (pow_pos (by omega) 2) (by omega)
      have hqQ : q ≤ Q := (Nat.mul_le_mul (Nat.pow_le_pow_left hbB 2) hkK).trans hQ_ge
      have hq_mem : q ∈ Finset.Icc 1 Q := Finset.mem_Icc.mpr ⟨hq1, hqQ⟩
      have hq_odd : q % 2 = 1 := by
        have hb2_odd : (b ^ 2) % 2 = 1 := by
          rw [sq, Nat.mul_mod, hb_odd]
        rw [Nat.mul_mod, hb2_odd, hk_odd]
      set p₀ := max 2 ⌊(k : ℝ) * R - 2⌋₊
      have hp₀_ge2 : 2 ≤ p₀ := le_max_left 2 _
      -- Express `innerSum b k` as `∑ p ∈ Ioc p₀ N, g p * w p`:
      let g : ℕ → ℝ := fun p =>
        if Nat.Prime p ∧ q ∣ p + 2 then (liouvilleSign (p + 2) : ℝ) * Real.log (p : ℝ) else 0
      let w : ℕ → ℝ := fun p => Real.log (((p + 2 : ℕ) : ℝ) / ((k : ℝ) * R))
      have hinner_eq : innerSum b k = ∑ p ∈ Finset.Ioc p₀ N, g p * w p := by
        dsimp [innerSum, p₀, q, g, w]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun p _ => ?_
        split_ifs <;> ring
      -- Bound `|∑ p ∈ Ioc p₀ y, g p|` for `y ∈ Ioc p₀ N`:
      have hA_odd : ∀ y ∈ Finset.Icc 1 N,
          |∑ p ∈ (Finset.Icc 3 y).filter (fun p => Nat.Prime p ∧ q ∣ p + 2),
            (liouvilleSign (p + 2) : ℝ) * Real.log (p : ℝ)| ≤
          M₄ q + (if b = 1 ∧ k = 1 then 1 else 0) := by
        intro y hy
        by_cases hq_eq1 : q = 1
        · have hbk1 : b = 1 ∧ k = 1 := by
            have hmul_eq : b ^ 2 * k = 1 := hq_eq1
            have hb2_1 : b ^ 2 = 1 := Nat.eq_one_of_mul_eq_one_right hmul_eq
            have hb_eq1 : b = 1 := by nlinarith
            have hk_eq1 : k = 1 := by rw [hb_eq1, one_pow, one_mul] at hmul_eq; exact hmul_eq
            exact ⟨hb_eq1, hk_eq1⟩
          rw [ite_true_p52 hbk1, hq_eq1]
          have h1_mem : (1 : ℕ) ∈ Finset.Icc 1 Q := Finset.mem_Icc.mpr ⟨le_rfl, hQ1⟩
          have hend1 := hM4_bound 1 h1_mem y hy 1 (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩)
            (Nat.coprime_one_left 1)
          have hfilt1 :
              (Finset.Icc 1 y).filter (fun p => Nat.Prime p ∧ p % 1 = 1 % 1) =
                (if 2 ≤ y then {2} else ∅) ∪
                  (Finset.Icc 3 y).filter (fun p => Nat.Prime p ∧ 1 ∣ p + 2) := by
            ext p
            simp only [Nat.mod_one, and_true, one_dvd, Finset.mem_union, Finset.mem_filter,
              Finset.mem_Icc]
            constructor
            · rintro ⟨⟨_, hpy⟩, hp_pr⟩
              have hp2 := hp_pr.two_le
              rcases eq_or_lt_of_le hp2 with rfl | hgt
              · left; rw [ite_true_p52 hpy]; exact Finset.mem_singleton_self 2
              · exact Or.inr ⟨⟨by omega, hpy⟩, hp_pr⟩
            · rintro (h2 | ⟨⟨hp3, hpy⟩, hp_pr⟩)
              · by_cases h2y : 2 ≤ y
                · rw [ite_true_p52 h2y, Finset.mem_singleton] at h2
                  subst h2; exact ⟨⟨by omega, h2y⟩, Nat.prime_two⟩
                · rw [ite_false_p52 h2y] at h2; exact False.elim (Finset.notMem_empty _ h2)
              · exact ⟨⟨by omega, hpy⟩, hp_pr⟩
          have hdisj1 :
              Disjoint (if 2 ≤ y then ({2} : Finset ℕ) else ∅)
                ((Finset.Icc 3 y).filter (fun p => Nat.Prime p ∧ 1 ∣ p + 2)) := by
            rw [Finset.disjoint_left]
            intro p hp1 hp2
            by_cases h2y : 2 ≤ y
            · rw [ite_true_p52 h2y, Finset.mem_singleton] at hp1
              subst hp1
              have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp2).1).1; omega
            · rw [ite_false_p52 h2y] at hp1; exact Finset.notMem_empty _ hp1
          unfold pintzShiftedPrimeLiouvilleAddLogAPSum at hend1
          rw [hfilt1, Finset.sum_union hdisj1] at hend1
          have h2_le1 :
              |∑ p ∈ (if 2 ≤ y then ({2} : Finset ℕ) else ∅),
                (liouvilleSign (p + 2) : ℝ) * Real.log (p : ℝ)| ≤ 1 := by
            by_cases h2y : 2 ≤ y
            · rw [ite_true_p52 h2y, Finset.sum_singleton, Nat.cast_ofNat, abs_mul,
                abs_liouvilleSign_real_eq_one_p52, one_mul,
                abs_of_nonneg (Real.log_nonneg (by norm_num))]
              linarith [Real.log_two_lt_d9]
            · rw [ite_false_p52 h2y, Finset.sum_empty, abs_zero]; norm_num
          have htri := abs_sub
            (∑ p ∈ (if 2 ≤ y then ({2} : Finset ℕ) else ∅),
              (liouvilleSign (p + 2) : ℝ) * Real.log (p : ℝ) +
              ∑ p ∈ (Finset.Icc 3 y).filter (fun p => Nat.Prime p ∧ 1 ∣ p + 2),
                (liouvilleSign (p + 2) : ℝ) * Real.log (p : ℝ))
            (∑ p ∈ (if 2 ≤ y then ({2} : Finset ℕ) else ∅),
              (liouvilleSign (p + 2) : ℝ) * Real.log (p : ℝ))
          rw [add_sub_cancel_left] at htri
          linarith
        · have hnot_bk1 : ¬ (b = 1 ∧ k = 1) := by
            rintro ⟨rfl, rfl⟩; exact hq_eq1 (by dsimp [q])
          rw [ite_false_p52 hnot_bk1, add_zero]
          have hq3 : 3 ≤ q := by omega
          rw [filter_Icc_three_prime_dvd_add_two_eq_ap hq3 hq_odd]
          exact hM4_bound q hq_mem y hy (q - 2)
            (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
            (coprime_sub_two_of_odd hq3 hq_odd)
      set M_q : ℝ := 2 * M₄ q + (if b = 1 ∧ k = 1 then 2 else 0)
      have hMq_nn : 0 ≤ M_q := by
        dsimp [M_q]
        have := hM4_nn q hq_mem
        split_ifs <;> linarith
      have hG_bound : ∀ y ∈ Finset.Ioc p₀ N, |∑ p ∈ Finset.Ioc p₀ y, g p| ≤ M_q := by
        intro y hy
        rcases Finset.mem_Ioc.mp hy with ⟨hp₀_lt_y, hyN⟩
        have hp₀_icc : p₀ ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hy_icc : y ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, hyN⟩
        have hdiff_eq :
            (∑ p ∈ Finset.Ioc p₀ y, g p) =
              (∑ p ∈ (Finset.Icc 3 y).filter (fun p => Nat.Prime p ∧ q ∣ p + 2),
                (liouvilleSign (p + 2) : ℝ) * Real.log (p : ℝ)) -
              (∑ p ∈ (Finset.Icc 3 p₀).filter (fun p => Nat.Prime p ∧ q ∣ p + 2),
                (liouvilleSign (p + 2) : ℝ) * Real.log (p : ℝ)) := by
          have hu : Finset.Icc 3 y = Finset.Icc 3 p₀ ∪ Finset.Ioc p₀ y := by
            ext p; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
          have hdj : Disjoint (Finset.Icc 3 p₀) (Finset.Ioc p₀ y) := by
            rw [Finset.disjoint_left]
            intro p h1 h2
            have := (Finset.mem_Icc.mp h1).2
            have := (Finset.mem_Ioc.mp h2).1
            omega
          rw [hu, Finset.filter_union, Finset.sum_union (hdj.mono (Finset.filter_subset _ _)
            (Finset.filter_subset _ _)), add_sub_cancel_left]
          dsimp [g]; rw [Finset.sum_filter]
        rw [hdiff_eq]
        have h1 := hA_odd y hy_icc
        have h2 := hA_odd p₀ hp₀_icc
        calc |(∑ p ∈ (Finset.Icc 3 y).filter (fun p => Nat.Prime p ∧ q ∣ p + 2),
                (liouvilleSign (p + 2) : ℝ) * Real.log (p : ℝ)) -
              (∑ p ∈ (Finset.Icc 3 p₀).filter (fun p => Nat.Prime p ∧ q ∣ p + 2),
                (liouvilleSign (p + 2) : ℝ) * Real.log (p : ℝ))|
            ≤ _ + _ := abs_sub _ _
          _ ≤ (M₄ q + (if b = 1 ∧ k = 1 then 1 else 0)) +
                (M₄ q + (if b = 1 ∧ k = 1 then 1 else 0)) := add_le_add h1 h2
          _ = M_q := by dsimp [M_q]; split_ifs <;> ring
      have hkR_pos : 0 < (k : ℝ) * R := mul_pos (Nat.cast_pos.mpr hk1) hR_pos
      have hkR_ge1 : (1 : ℝ) ≤ (k : ℝ) * R :=
        one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr hk1) hR
      have hw_nn : p₀ < N → 0 ≤ w (p₀ + 1) := by
        intro _
        dsimp [w]
        refine Real.log_nonneg ?_
        rw [one_le_div hkR_pos]
        have hfl := Nat.lt_floor_add_one ((k : ℝ) * R - 2)
        have hge : (⌊(k : ℝ) * R - 2⌋₊ : ℝ) ≤ (p₀ : ℝ) :=
          Nat.cast_le.mpr (le_max_right 2 _)
        push_cast; linarith
      have hw_mono : ∀ y ∈ Finset.Ico (p₀ + 1) N, w y ≤ w (y + 1) := by
        intro y _
        dsimp [w]
        exact Real.log_le_log (by positivity)
          (div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) hkR_pos.le)
      rw [hinner_eq]
      refine (abs_sum_Ioc_mul_monotone_le_p52 p₀ N g w M_q hMq_nn hG_bound hw_nn hw_mono).trans ?_
      by_cases hlt : p₀ < N
      · rw [ite_true_p52 hlt]
        have hwN_le : w N ≤ Real.log ((N + 2 : ℕ) : ℝ) := by
          dsimp [w]
          have hpos_div : 0 < ((N + 2 : ℕ) : ℝ) / ((k : ℝ) * R) := by positivity
          exact Real.log_le_log hpos_div (div_le_self (by positivity) hkR_ge1)
        have h2M_eq : 2 * M_q = 4 * M₄ q + (if b = 1 ∧ k = 1 then 4 else 0) := by
          dsimp [M_q]; split_ifs <;> ring
        rw [← h2M_eq]
        exact mul_le_mul_of_nonneg_left hwN_le (mul_nonneg (by norm_num) hMq_nn)
      · rw [ite_false_p52 hlt]
        have : 0 ≤ 4 * M₄ q + (if b = 1 ∧ k = 1 then 4 else 0) := by
          have := hM4_nn q hq_mem
          split_ifs <;> linarith
        exact mul_nonneg this hlogNp2_pos.le
    -- Sum `|innerSum b k|` over `b ∈ (Icc 1 B).filter odd` and `k ∈ K_odd`:
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ b ∈ (Finset.Icc 1 B).filter (fun b => b % 2 = 1),
          |(ArithmeticFunction.moebius b : ℝ) * ∑ k ∈ K_odd, (liouvilleSign k : ℝ) * innerSum b k|
        ≤ ∑ b ∈ (Finset.Icc 1 B).filter (fun b => b % 2 = 1),
            ∑ k ∈ K_odd,
              (4 * M₄ (b ^ 2 * k) + (if b = 1 ∧ k = 1 then 4 else 0)) *
                Real.log ((N + 2 : ℕ) : ℝ) := by
          refine Finset.sum_le_sum fun b hb => ?_
          rw [abs_mul]
          calc |(ArithmeticFunction.moebius b : ℝ)| *
                |∑ k ∈ K_odd, (liouvilleSign k : ℝ) * innerSum b k|
              ≤ 1 * |∑ k ∈ K_odd, (liouvilleSign k : ℝ) * innerSum b k| :=
                mul_le_mul_of_nonneg_right (hmoeb_abs b) (abs_nonneg _)
            _ ≤ ∑ k ∈ K_odd, |(liouvilleSign k : ℝ) * innerSum b k| := by
                rw [one_mul]; exact Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ k ∈ K_odd,
                  (4 * M₄ (b ^ 2 * k) + (if b = 1 ∧ k = 1 then 4 else 0)) *
                    Real.log ((N + 2 : ℕ) : ℝ) := by
                refine Finset.sum_le_sum fun k hk => ?_
                rw [abs_mul, abs_liouvilleSign_real_eq_one_p52, one_mul]
                exact hinner_small b hb k hk
      _ = (4 * (∑ b ∈ (Finset.Icc 1 B).filter (fun b => b % 2 = 1),
              ∑ k ∈ K_odd, M₄ (b ^ 2 * k)) +
            (∑ b ∈ (Finset.Icc 1 B).filter (fun b => b % 2 = 1),
              ∑ k ∈ K_odd, if b = 1 ∧ k = 1 then (4 : ℝ) else 0)) *
            Real.log ((N + 2 : ℕ) : ℝ) := by
          simp_rw [← Finset.sum_mul]
          congr 1
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ (4 * (B : ℝ) * (∑ q ∈ Finset.Icc 1 Q, M₄ q) + 4) * Real.log ((N + 2 : ℕ) : ℝ) := by
          refine mul_le_mul_of_nonneg_right (add_le_add ?_ ?_) hlogNp2_pos.le
          · -- For each fixed `b`, `k ↦ b^2 * k` injects `K_odd` into `Finset.Icc 1 Q`:
            have hper_b : ∀ b ∈ (Finset.Icc 1 B).filter (fun b => b % 2 = 1),
                (∑ k ∈ K_odd, M₄ (b ^ 2 * k)) ≤ ∑ q ∈ Finset.Icc 1 Q, M₄ q := by
              intro b hb
              rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1 with ⟨hb1, hbB⟩
              have hinj_k : Set.InjOn (fun k : ℕ => b ^ 2 * k) (K_odd : Set ℕ) := by
                intro k₁ _ k₂ _ heq
                exact Nat.eq_of_mul_eq_mul_left (pow_pos (by omega : 0 < b) 2) heq
              have hsub_q : K_odd.image (fun k => b ^ 2 * k) ⊆ Finset.Icc 1 Q := by
                intro q hq
                rcases Finset.mem_image.mp hq with ⟨k, hk, rfl⟩
                rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1 with ⟨hk1, hkK⟩
                exact Finset.mem_Icc.mpr
                  ⟨Nat.mul_pos (pow_pos (by omega) 2) (by omega),
                    (Nat.mul_le_mul (Nat.pow_le_pow_left hbB 2) hkK).trans hQ_ge⟩
              rw [← Finset.sum_image hinj_k]
              exact Finset.sum_le_sum_of_subset_of_nonneg hsub_q fun q hq _ => hM4_nn q hq
            have hcardB : (((Finset.Icc 1 B).filter (fun b => b % 2 = 1)).card : ℝ) ≤ (B : ℝ) := by
              exact_mod_cast ((Finset.card_filter_le _ _).trans
                (by rw [Nat.card_Icc, Nat.add_sub_cancel]))
            calc 4 * (∑ b ∈ (Finset.Icc 1 B).filter (fun b => b % 2 = 1),
                    ∑ k ∈ K_odd, M₄ (b ^ 2 * k))
                ≤ 4 * (∑ _b ∈ (Finset.Icc 1 B).filter (fun b => b % 2 = 1),
                    ∑ q ∈ Finset.Icc 1 Q, M₄ q) :=
                  mul_le_mul_of_nonneg_left (Finset.sum_le_sum hper_b) (by norm_num)
              _ = 4 * (((Finset.Icc 1 B).filter (fun b => b % 2 = 1)).card : ℝ) *
                    (∑ q ∈ Finset.Icc 1 Q, M₄ q) := by
                  rw [Finset.sum_const, nsmul_eq_mul]; ring
              _ ≤ 4 * (B : ℝ) * (∑ q ∈ Finset.Icc 1 Q, M₄ q) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hcardB (by norm_num))
                    (Finset.sum_nonneg fun q hq => hM4_nn q hq)
          · -- The `(b = 1 ∧ k = 1)` delta sum is at most `4`:
            have hinner_1 : ∀ b : ℕ,
                (∑ k ∈ K_odd, if b = 1 ∧ k = 1 then (4 : ℝ) else 0) ≤
                  if b = 1 then 4 else 0 := by
              intro b
              by_cases hb_eq1 : b = 1
              · rw [ite_true_p52 hb_eq1]
                by_cases h1K : 1 ∈ K_odd
                · rw [← Finset.add_sum_erase K_odd _ h1K]
                  have hz : (∑ k ∈ K_odd.erase 1, if b = 1 ∧ k = 1 then (4 : ℝ) else 0) = 0 :=
                    Finset.sum_eq_zero fun k hk =>
                      ite_false_p52 fun (h : b = 1 ∧ k = 1) => (Finset.mem_erase.mp hk).1 h.2
                  rw [hz, add_zero, ite_true_p52 ⟨hb_eq1, rfl⟩]
                · rw [Finset.sum_eq_zero fun k hk =>
                    ite_false_p52 fun (h : b = 1 ∧ k = 1) => h1K (h.2 ▸ hk)]
                  norm_num
              · rw [ite_false_p52 hb_eq1,
                  Finset.sum_eq_zero fun k _ => ite_false_p52 fun (h : b = 1 ∧ k = 1) => hb_eq1 h.1]
            let B_sub := (Finset.Icc 1 B).filter (fun b => b % 2 = 1)
            calc (∑ b ∈ B_sub, ∑ k ∈ K_odd, if b = 1 ∧ k = 1 then (4 : ℝ) else 0)
                ≤ ∑ b ∈ B_sub, if b = 1 then (4 : ℝ) else 0 :=
                  Finset.sum_le_sum fun b _ => hinner_1 b
              _ ≤ 4 := by
                  by_cases h1B : 1 ∈ B_sub
                  · rw [← Finset.add_sum_erase B_sub _ h1B]
                    have hz : (∑ b ∈ B_sub.erase 1, if b = 1 then (4 : ℝ) else 0) = 0 :=
                      Finset.sum_eq_zero fun b hb => ite_false_p52 (Finset.mem_erase.mp hb).1
                    rw [hz, add_zero, ite_true_p52 rfl]
                  · rw [Finset.sum_eq_zero fun b hb =>
                      ite_false_p52 fun (h : b = 1) => h1B (h ▸ hb)]
                    norm_num
  · -- Part B: Large square factors `B < b ≤ N + 2` via homogeneous divisibility `(N + 2) / (b^2 * k)`:
    have hmoeb_abs : ∀ d : ℕ, |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := abs_moebius_real_le_one
    have hinner_triv : ∀ b ∈ (Finset.Ioc B (N + 2)).filter (fun b => b % 2 = 1),
        ∀ k ∈ K_odd,
          |innerSum b k| ≤
            (((N + 2 : ℕ) : ℝ) / ((b : ℝ) ^ 2 * (k : ℝ))) *
              (Real.log ((N + 2 : ℕ) : ℝ)) ^ 2 := by
      intro b hb k hk
      have hb1 : 1 ≤ b := by
        have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hb).1).1; omega
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
      have hbk_pos : 1 ≤ b ^ 2 * k := Nat.mul_pos (pow_pos (by omega) 2) (by omega)
      let S_p := (Finset.Ioc (max 2 ⌊(k : ℝ) * R - 2⌋₊) N).filter Nat.Prime
      have hterm_le : ∀ p ∈ S_p.filter (fun p => b ^ 2 * k ∣ p + 2),
          |((liouvilleSign (p + 2) : ℝ) * Real.log (p : ℝ)) *
            Real.log (((p + 2 : ℕ) : ℝ) / ((k : ℝ) * R))| ≤
          (Real.log ((N + 2 : ℕ) : ℝ)) ^ 2 := by
        intro p hp
        rcases Finset.mem_filter.mp (Finset.mem_filter.mp hp).1 with ⟨hp_Ioc, hp_pr⟩
        rcases Finset.mem_Ioc.mp hp_Ioc with ⟨hgt, hpN⟩
        have hfl_lt : ⌊(k : ℝ) * R - 2⌋₊ < p := lt_of_le_of_lt (le_max_right 2 _) hgt
        have hkR_lt : (k : ℝ) * R < ((p + 2 : ℕ) : ℝ) := by
          have h1 := Nat.lt_floor_add_one ((k : ℝ) * R - 2)
          have h2 : (⌊(k : ℝ) * R - 2⌋₊ : ℝ) + 1 ≤ (p : ℝ) := by
            exact_mod_cast (show ⌊(k : ℝ) * R - 2⌋₊ + 1 ≤ p by omega)
          push_cast; linarith
        have hkR_ge1 : (1 : ℝ) ≤ (k : ℝ) * R :=
          one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr hk1) hR
        have hdiv_ge1 : (1 : ℝ) ≤ ((p + 2 : ℕ) : ℝ) / ((k : ℝ) * R) :=
          (one_le_div (by positivity)).mpr hkR_lt.le
        have hdiv_le : ((p + 2 : ℕ) : ℝ) / ((k : ℝ) * R) ≤ ((N + 2 : ℕ) : ℝ) :=
          (div_le_self (by positivity) hkR_ge1).trans (Nat.cast_le.mpr (by omega))
        rw [abs_mul, abs_mul, abs_liouvilleSign_real_eq_one_p52, one_mul,
          abs_of_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hp_pr.pos)),
          abs_of_nonneg (Real.log_nonneg hdiv_ge1), sq]
        exact mul_le_mul
          (Real.log_le_log (Nat.cast_pos.mpr hp_pr.pos) (Nat.cast_le.mpr (by omega)))
          (Real.log_le_log (by positivity) hdiv_le)
          (Real.log_nonneg hdiv_ge1) hlogNp2_pos.le
      have hfilt_assoc :
          (Finset.Ioc (max 2 ⌊(k : ℝ) * R - 2⌋₊) N).filter
            (fun p => Nat.Prime p ∧ b ^ 2 * k ∣ p + 2) =
            S_p.filter (fun p => b ^ 2 * k ∣ p + 2) := by
        ext p; simp only [S_p, Finset.mem_filter]; tauto
      dsimp [innerSum]
      rw [hfilt_assoc]
      calc |∑ p ∈ S_p.filter (fun p => b ^ 2 * k ∣ p + 2),
              ((liouvilleSign (p + 2) : ℝ) * Real.log (p : ℝ)) *
                Real.log (((p + 2 : ℕ) : ℝ) / ((k : ℝ) * R))|
          ≤ ∑ p ∈ S_p.filter (fun p => b ^ 2 * k ∣ p + 2),
              |((liouvilleSign (p + 2) : ℝ) * Real.log (p : ℝ)) *
                Real.log (((p + 2 : ℕ) : ℝ) / ((k : ℝ) * R))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p ∈ S_p.filter (fun p => b ^ 2 * k ∣ p + 2),
              (Real.log ((N + 2 : ℕ) : ℝ)) ^ 2 := Finset.sum_le_sum hterm_le
        _ = (((S_p.filter (fun p => b ^ 2 * k ∣ p + 2)).card : ℕ) : ℝ) *
              (Real.log ((N + 2 : ℕ) : ℝ)) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((((N + 2) / (b ^ 2 * k) : ℕ) : ℝ)) * (Real.log ((N + 2 : ℕ) : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_right
              (Nat.cast_le.mpr (card_filter_dvd_add_two_le_div_p52 S_p
                (fun p hp => (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2) hbk_pos))
              (sq_nonneg _)
        _ ≤ (((N + 2 : ℕ) : ℝ) / ((b : ℝ) ^ 2 * (k : ℝ))) * (Real.log ((N + 2 : ℕ) : ℝ)) ^ 2 := by
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            exact Nat.cast_div_le.trans_eq (by push_cast; rfl)
    have hsum_k : (∑ k ∈ K_odd, (1 : ℝ) / (k : ℝ)) ≤ 2 * Real.log ((N + 2 : ℕ) : ℝ) := by
      by_cases hK_pos : 1 ≤ K_max
      · have hK_le : (K_max : ℝ) ≤ ((N + 2 : ℕ) : ℝ) :=
          (Nat.floor_le (by positivity)).trans (div_le_self (by positivity) hR)
        calc (∑ k ∈ K_odd, (1 : ℝ) / (k : ℝ))
            ≤ ∑ k ∈ Finset.Icc 1 K_max, (1 : ℝ) / (k : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun _ _ _ => by positivity
          _ ≤ 1 + Real.log (K_max : ℝ) := sum_Icc_inv_le_one_add_log_p52 hK_pos
          _ ≤ 1 + Real.log ((N + 2 : ℕ) : ℝ) :=
              add_le_add le_rfl (Real.log_le_log (Nat.cast_pos.mpr hK_pos) hK_le)
          _ ≤ 2 * Real.log ((N + 2 : ℕ) : ℝ) := by linarith only [hlogNp2_ge1]
      · have hK0 : K_max = 0 := by omega
        have hemp : K_odd = ∅ := by
          ext k
          simp only [K_odd, Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
          omega
        rw [hemp, Finset.sum_empty]; positivity
    have hsum_b :
        (∑ b ∈ (Finset.Ioc B (N + 2)).filter (fun b => b % 2 = 1), (1 : ℝ) / (b : ℝ) ^ 2) ≤
          1 / (B : ℝ) :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ => by positivity).trans (sum_Ioc_inv_sq_le_inv_p52 hB1)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ b ∈ (Finset.Ioc B (N + 2)).filter (fun b => b % 2 = 1),
          |(ArithmeticFunction.moebius b : ℝ) * ∑ k ∈ K_odd, (liouvilleSign k : ℝ) * innerSum b k|
        ≤ ∑ b ∈ (Finset.Ioc B (N + 2)).filter (fun b => b % 2 = 1),
            ∑ k ∈ K_odd,
              (((N + 2 : ℕ) : ℝ) / ((b : ℝ) ^ 2 * (k : ℝ))) *
                (Real.log ((N + 2 : ℕ) : ℝ)) ^ 2 := by
          refine Finset.sum_le_sum fun b hb => ?_
          rw [abs_mul]
          calc |(ArithmeticFunction.moebius b : ℝ)| *
                |∑ k ∈ K_odd, (liouvilleSign k : ℝ) * innerSum b k|
              ≤ 1 * |∑ k ∈ K_odd, (liouvilleSign k : ℝ) * innerSum b k| :=
                mul_le_mul_of_nonneg_right (hmoeb_abs b) (abs_nonneg _)
            _ ≤ ∑ k ∈ K_odd, |(liouvilleSign k : ℝ) * innerSum b k| := by
                rw [one_mul]; exact Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ k ∈ K_odd,
                  (((N + 2 : ℕ) : ℝ) / ((b : ℝ) ^ 2 * (k : ℝ))) *
                    (Real.log ((N + 2 : ℕ) : ℝ)) ^ 2 := by
                refine Finset.sum_le_sum fun k hk => ?_
                rw [abs_mul, abs_liouvilleSign_real_eq_one_p52, one_mul]
                exact hinner_triv b hb k hk
      _ = ((N + 2 : ℕ) : ℝ) * (Real.log ((N + 2 : ℕ) : ℝ)) ^ 2 *
            (∑ b ∈ (Finset.Ioc B (N + 2)).filter (fun b => b % 2 = 1), (1 : ℝ) / (b : ℝ) ^ 2) *
            (∑ k ∈ K_odd, (1 : ℝ) / (k : ℝ)) := by
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          refine Finset.sum_congr rfl fun k _ => ?_
          ring
      _ ≤ ((N + 2 : ℕ) : ℝ) * (Real.log ((N + 2 : ℕ) : ℝ)) ^ 2 *
            (1 / (B : ℝ)) * (2 * Real.log ((N + 2 : ℕ) : ℝ)) := by
          have hm1 := mul_le_mul_of_nonneg_left hsum_b
            (by positivity : 0 ≤ ((N + 2 : ℕ) : ℝ) * (Real.log ((N + 2 : ℕ) : ℝ)) ^ 2)
          exact mul_le_mul hm1 hsum_k
            (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = 2 * ((N + 2 : ℕ) : ℝ) * (Real.log ((N + 2 : ℕ) : ℝ)) ^ 3 / (B : ℝ) := by ring

/-- **Explicit `hingeS1Sum` Main-Term & Discrepancy Bound**:
For every `N ≥ 3`, `R ≥ 1`, and per-modulus endpoint prime error bound `E₁ : ℕ → ℝ` (`0 ≤ E₁ d`)
satisfying `|pintzEndpointPrimeAPDiscrepancy N d a| ≤ E₁ d` on coprime classes `a ∈ [1, d]`,
`|hingeS1Sum N R - (N : ℝ) * oddMoebiusTotientHingeSum R| ≤
  ((∑_{1 ≤ d ≤ ⌊R⌋₊} E₁ d) + 1) * log R`. -/
theorem abs_hingeS1Sum_sub_mul_oddMoebiusTotientHingeSum_le
    {N : ℕ} (hN3 : 3 ≤ N) {R : ℝ} (hR : 1 ≤ R)
    (E₁ : ℕ → ℝ) (hE1_nn : ∀ d ∈ Finset.Icc 1 ⌊R⌋₊, 0 ≤ E₁ d)
    (hE1_bound : ∀ d ∈ Finset.Icc 1 ⌊R⌋₊,
      ∀ a ∈ Finset.Icc 1 d, Nat.Coprime a d →
        |pintzEndpointPrimeAPDiscrepancy N d a| ≤ E₁ d) :
    |hingeS1Sum N R - (N : ℝ) * oddMoebiusTotientHingeSum R| ≤
      ((∑ d ∈ Finset.Icc 1 ⌊R⌋₊, E₁ d) + 1) * Real.log R := by
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hlogR_nn : 0 ≤ Real.log R := Real.log_nonneg hR
  set D_R := ⌊R⌋₊
  have hDR1 : 1 ≤ D_R := Nat.floor_pos.mpr hR
  let D_odd := (Finset.Icc 1 D_R).filter (fun d => d % 2 = 1)
  let P_odd := (Finset.Icc 3 N).filter Nat.Prime
  -- Swap `hingeS1Sum N R` to `d ∈ D_odd`:
  have hS1_swap :
      hingeS1Sum N R =
        ∑ d ∈ D_odd,
          (ArithmeticFunction.moebius d : ℝ) * Real.log (R / (d : ℝ)) *
            (∑ p ∈ (Finset.Icc 3 N).filter (fun p => Nat.Prime p ∧ d ∣ p + 2),
              Real.log (p : ℝ)) := by
    unfold hingeS1Sum
    have hlhs :
        (∑ p ∈ P_odd,
          Real.log (p : ℝ) *
            ∑ d ∈ (p + 2).divisors.filter (fun d : ℕ => (d : ℝ) ≤ R),
              (ArithmeticFunction.moebius d : ℝ) * Real.log (R / (d : ℝ))) =
        ∑ p ∈ P_odd, ∑ d ∈ D_odd,
          if d ∣ p + 2 then
            (ArithmeticFunction.moebius d : ℝ) * Real.log (R / (d : ℝ)) * Real.log (p : ℝ)
          else 0 := by
      refine Finset.sum_congr rfl fun p hp => ?_
      rcases Finset.mem_filter.mp hp with ⟨hp_icc, hp_pr⟩
      have hp3 : 3 ≤ p := (Finset.mem_Icc.mp hp_icc).1
      have hp2_odd : (p + 2) % 2 = 1 := by
        have hp_odd : p % 2 = 1 := hp_pr.eq_two_or_odd.resolve_left (by omega)
        omega
      rw [Finset.mul_sum]
      have hsubD : (p + 2).divisors.filter (fun d : ℕ => (d : ℝ) ≤ R) ⊆ D_odd := by
        intro d hd
        rcases Finset.mem_filter.mp hd with ⟨hd_div, hd_le⟩
        have hdm : d ∣ p + 2 := (Nat.mem_divisors.mp hd_div).1
        have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdm (by omega)
        have hd_odd : d % 2 = 1 := by
          rcases hdm with ⟨c, hc⟩
          have hmod : (d * c) % 2 = 1 := hc ▸ hp2_odd
          rw [Nat.mul_mod] at hmod
          by_contra hd0
          have h0 : d % 2 = 0 := by omega
          rw [h0, zero_mul] at hmod; norm_num at hmod
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, Nat.le_floor hd_le⟩, hd_odd⟩
      have hcongr_in :
          (∑ d ∈ (p + 2).divisors.filter (fun d : ℕ => (d : ℝ) ≤ R),
            Real.log (p : ℝ) * ((ArithmeticFunction.moebius d : ℝ) * Real.log (R / (d : ℝ)))) =
          ∑ d ∈ (p + 2).divisors.filter (fun d : ℕ => (d : ℝ) ≤ R),
            if d ∣ p + 2 then
              (ArithmeticFunction.moebius d : ℝ) * Real.log (R / (d : ℝ)) * Real.log (p : ℝ)
            else 0 := by
        refine Finset.sum_congr rfl fun d hd => ?_
        have hdm : d ∣ p + 2 := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
        rw [ite_true_p52 hdm]; ring
      rw [hcongr_in]
      refine Finset.sum_subset hsubD fun d hd hd_not => ?_
      have hnot_dvd : ¬ d ∣ p + 2 := fun hdm =>
        hd_not (by
          have hd_DR : d ≤ D_R := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2
          exact Finset.mem_filter.mpr
            ⟨Nat.mem_divisors.mpr ⟨hdm, by omega⟩,
              (Nat.cast_le.mpr hd_DR).trans (Nat.floor_le hR_pos.le)⟩)
      rw [ite_false_p52 hnot_dvd]
    rw [hlhs, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp_rw [← Finset.sum_filter, ← Finset.mul_sum]
    congr 1
    have hfilt :
        P_odd.filter (fun p => d ∣ p + 2) =
          (Finset.Icc 3 N).filter (fun p => Nat.Prime p ∧ d ∣ p + 2) := by
      ext p; simp only [P_odd, Finset.mem_filter]; tauto
    rw [hfilt]
  have hmain_eq :
      (N : ℝ) * oddMoebiusTotientHingeSum R =
        ∑ d ∈ D_odd,
          (ArithmeticFunction.moebius d : ℝ) * Real.log (R / (d : ℝ)) *
            ((N : ℝ) / (Nat.totient d : ℝ)) := by
    unfold oddMoebiusTotientHingeSum
    rw [ite_false_p52 (not_lt.mpr hR), Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    ring
  rw [hS1_swap, hmain_eq, ← Finset.sum_sub_distrib]
  have hmoeb_abs : ∀ d : ℕ, |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := abs_moebius_real_le_one
  have hper_d : ∀ d ∈ D_odd,
      |(ArithmeticFunction.moebius d : ℝ) * Real.log (R / (d : ℝ)) *
          (∑ p ∈ (Finset.Icc 3 N).filter (fun p => Nat.Prime p ∧ d ∣ p + 2), Real.log (p : ℝ)) -
        (ArithmeticFunction.moebius d : ℝ) * Real.log (R / (d : ℝ)) *
          ((N : ℝ) / (Nat.totient d : ℝ))| ≤
      (E₁ d + (if d = 1 then 1 else 0)) * Real.log R := by
    intro d hd
    rcases Finset.mem_filter.mp hd with ⟨hd_icc, hd_odd⟩
    rcases Finset.mem_Icc.mp hd_icc with ⟨hd1, hd_DR⟩
    have hd_le_R : (d : ℝ) ≤ R := (Nat.cast_le.mpr hd_DR).trans (Nat.floor_le hR_pos.le)
    have hd_ge1_r : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd1
    have hlog_div_nn : 0 ≤ Real.log (R / (d : ℝ)) :=
      Real.log_nonneg ((one_le_div (by positivity)).mpr hd_le_R)
    have hlog_div_le : Real.log (R / (d : ℝ)) ≤ Real.log R :=
      Real.log_le_log (by positivity) (div_le_self hR_pos.le hd_ge1_r)
    have hcoef_le : |(ArithmeticFunction.moebius d : ℝ) * Real.log (R / (d : ℝ))| ≤ Real.log R := by
      rw [abs_mul, abs_of_nonneg hlog_div_nn]
      calc |(ArithmeticFunction.moebius d : ℝ)| * Real.log (R / (d : ℝ))
          ≤ 1 * Real.log R := mul_le_mul (hmoeb_abs d) hlog_div_le hlog_div_nn zero_le_one
        _ = Real.log R := one_mul _
    have herr_d :
        |(∑ p ∈ (Finset.Icc 3 N).filter (fun p => Nat.Prime p ∧ d ∣ p + 2), Real.log (p : ℝ)) -
          (N : ℝ) / (Nat.totient d : ℝ)| ≤
        E₁ d + (if d = 1 then 1 else 0) := by
      by_cases hd_eq1 : d = 1
      · rw [ite_true_p52 hd_eq1, hd_eq1]
        have h1_mem : (1 : ℕ) ∈ Finset.Icc 1 D_R := Finset.mem_Icc.mpr ⟨le_rfl, hDR1⟩
        have hend1 := hE1_bound 1 h1_mem 1 (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩)
          (Nat.coprime_one_left 1)
        unfold pintzEndpointPrimeAPDiscrepancy chebyshevThetaAP at hend1
        have hfilt1 :
            (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ p % 1 = 1 % 1) =
              insert 2 ((Finset.Icc 3 N).filter (fun p => Nat.Prime p ∧ 1 ∣ p + 2)) := by
          ext p
          simp only [Nat.mod_one, and_true, one_dvd, Finset.mem_insert, Finset.mem_filter,
            Finset.mem_Icc]
          constructor
          · rintro ⟨⟨_, hpN⟩, hp_pr⟩
            have hp2 := hp_pr.two_le
            rcases eq_or_lt_of_le hp2 with rfl | hgt
            · exact Or.inl rfl
            · exact Or.inr ⟨⟨by omega, hpN⟩, hp_pr⟩
          · rintro (rfl | ⟨⟨hp3, hpN⟩, hp_pr⟩)
            · exact ⟨⟨by omega, by omega⟩, Nat.prime_two⟩
            · exact ⟨⟨by omega, hpN⟩, hp_pr⟩
        have hnot2 : 2 ∉ (Finset.Icc 3 N).filter (fun p => Nat.Prime p ∧ 1 ∣ p + 2) := by
          simp
        rw [hfilt1, Finset.sum_insert hnot2] at hend1
        have hlog2 : |Real.log ((2 : ℕ) : ℝ)| ≤ 1 := by
          rw [Nat.cast_ofNat, abs_of_nonneg (Real.log_nonneg (by norm_num))]
          linarith [Real.log_two_lt_d9]
        calc |(∑ p ∈ (Finset.Icc 3 N).filter (fun p => Nat.Prime p ∧ 1 ∣ p + 2), Real.log (p : ℝ)) -
              (N : ℝ) / (Nat.totient 1 : ℝ)|
            = |((Real.log ((2 : ℕ) : ℝ) +
                ∑ p ∈ (Finset.Icc 3 N).filter (fun p => Nat.Prime p ∧ 1 ∣ p + 2), Real.log (p : ℝ)) -
                (N : ℝ) / (Nat.totient 1 : ℝ)) - Real.log ((2 : ℕ) : ℝ)| := by
              congr 1; ring
          _ ≤ |((Real.log ((2 : ℕ) : ℝ) +
                ∑ p ∈ (Finset.Icc 3 N).filter (fun p => Nat.Prime p ∧ 1 ∣ p + 2), Real.log (p : ℝ)) -
                (N : ℝ) / (Nat.totient 1 : ℝ))| + |Real.log ((2 : ℕ) : ℝ)| := abs_sub _ _
          _ ≤ E₁ 1 + 1 := add_le_add hend1 hlog2
      · rw [ite_false_p52 hd_eq1, add_zero]
        have hd3 : 3 ≤ d := by omega
        rw [filter_Icc_three_prime_dvd_add_two_eq_ap hd3 hd_odd]
        exact hE1_bound d hd_icc (d - 2)
          (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          (coprime_sub_two_of_odd hd3 hd_odd)
    rw [← mul_sub, abs_mul, mul_comm]
    exact mul_le_mul herr_d hcoef_le (abs_nonneg _)
      (by have := hE1_nn d hd_icc; split_ifs <;> linarith)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hper_d).trans ?_)
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ hlogR_nn
  rw [Finset.sum_add_distrib]
  refine add_le_add
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun d hd _ => hE1_nn d hd)
    ?_
  by_cases h1D : 1 ∈ D_odd
  · rw [← Finset.add_sum_erase D_odd _ h1D]
    have hz : (∑ d ∈ D_odd.erase 1, if d = 1 then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun d hd => ite_false_p52 (Finset.mem_erase.mp hd).1
    rw [hz, add_zero, ite_true_p52 rfl]
  · rw [Finset.sum_eq_zero fun d hd => ite_false_p52 fun (h : d = 1) => h1D (h ▸ hd)]
    norm_num


/-! ### Part 3: Complementary Single-Sequence Master Theorem (`θ_ord + ϑ > 1`) and Zero-Auxiliary
`ϑ > 1 / 2` Full Hardy–Littlewood Twin-Prime Asymptotic -/

/-- **Complementary Single-Sequence Master Theorem (`θ_ord + ϑ > 1`,
Addressing Early Draft Feedback #28, Risks 1–2 & Suggestions 1–2)**:
For any `0 < θ_ord ≤ 1` and `0 < ϑ ≤ 1` with `1 < θ_ord + ϑ`, `PintzEndpointPrimeBV θ_ord`
(Pintz Eq. (1.2) alone at level `θ_ord`) and `PintzEndpointShiftedLiouvilleBV ϑ` (Pintz Eq. (1.4)
alone at level `ϑ`) together imply — with **zero** auxiliary assumptions — the **full
Hardy–Littlewood twin-prime asymptotic**:
1. `ψ_2(N) / N = (∑_{n = 1}^N Λ(n) Λ(n + 2)) / N → 2 * twinPrimeConstantC2`,
2. `π_2(N) * (log N)^2 / N → 2 * twinPrimeConstantC2`,
3. `TwinPrimeConjecture` (`∀ bound : ℕ, ∃ p : ℕ, bound ≤ p ∧ Nat.Prime p ∧ Nat.Prime (p + 2)`). -/
theorem tendsto_twinChebyshevPsi2_and_twinPrimeCount_of_complementaryEndpointBV
    {θ_ord ϑ : ℝ}
    (hθ_pos : 0 < θ_ord) (hθ_le1 : θ_ord ≤ 1)
    (hϑ_pos : 0 < ϑ) (hϑ_le1 : ϑ ≤ 1)
    (hsum_gt1 : 1 < θ_ord + ϑ)
    (hprimeBV : PintzEndpointPrimeBV θ_ord)
    (hliouvBV : PintzEndpointShiftedLiouvilleBV ϑ) :
    Tendsto (fun N : ℕ => twinChebyshevPsi2 N / (N : ℝ))
      atTop (𝓝 (2 * twinPrimeConstantC2)) ∧
    Tendsto (fun N : ℕ => (twinPrimeCountUpTo N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (N : ℝ))
      atTop (𝓝 (2 * twinPrimeConstantC2)) ∧
    TwinPrimeConjecture := by
  set η : ℝ := min ((θ_ord + ϑ - 1) / 4) (min (θ_ord / 2) (ϑ / 2))
  have hη_pos : 0 < η :=
    lt_min (by linarith only [hsum_gt1]) (lt_min (half_pos hθ_pos) (half_pos hϑ_pos))
  have hη_sum : 4 * η ≤ θ_ord + ϑ - 1 := by
    have := min_le_left ((θ_ord + ϑ - 1) / 4) (min (θ_ord / 2) (ϑ / 2))
    linarith
  have hη_θ : 2 * η ≤ θ_ord := by
    have := (min_le_right ((θ_ord + ϑ - 1) / 4) (min (θ_ord / 2) (ϑ / 2))).trans (min_le_left _ _)
    linarith
  have hη_ϑ : 2 * η ≤ ϑ := by
    have := (min_le_right ((θ_ord + ϑ - 1) / 4) (min (θ_ord / 2) (ϑ / 2))).trans (min_le_right _ _)
    linarith
  set α : ℝ := θ_ord - η
  have hα_pos : 0 < α := by dsimp [α]; linarith only [hη_θ, hη_pos]
  have hα_le1 : α ≤ 1 := by dsimp [α]; linarith only [hθ_le1, hη_pos]
  have hexp_gap : 1 - α + η ≤ ϑ - η := by dsimp [α]; linarith only [hη_sum, hη_pos]
  -- Extract `PintzEndpointPrimeBV` at `(ε = η, A = 2)` and `PintzPrefixShiftedLiouvilleBV` at `(ε = η, A = 7)`:
  rcases hprimeBV η hη_pos 2 with ⟨C₁, E₁, hC₁_pos, hpt_E1, hev_E1⟩
  have hpref4 : PintzPrefixShiftedLiouvilleBV ϑ :=
    pintzEndpointShiftedLiouvilleBV_implies_prefixBV hϑ_pos hϑ_le1 hliouvBV
  rcases hpref4 η hη_pos 7 with ⟨C₄, M₄, hC₄_pos, hpt_M4, hev_M4⟩
  have hE1_nn : ∀ N q : ℕ, 1 ≤ q → 0 ≤ E₁ N q := fun N q hq =>
    (abs_nonneg _).trans
      (hpt_E1 N q hq 1 (Finset.mem_Icc.mpr ⟨le_rfl, hq⟩) (Nat.coprime_one_left q))
  have hM4_nn : ∀ N q : ℕ, 1 ≤ N → 1 ≤ q → 0 ≤ M₄ N q := fun N q hN1 hq =>
    (abs_nonneg _).trans
      (hpt_M4 N q hq 1 (Finset.mem_Icc.mpr ⟨le_rfl, hN1⟩) 1
        (Finset.mem_Icc.mpr ⟨le_rfl, hq⟩) (Nat.coprime_one_left q))
  -- Step 1: `hingeS1Sum N ((N : ℝ) ^ α) / (N : ℝ) → 2 * twinPrimeConstantC2`:
  have htend_R : Tendsto (fun N : ℕ => (N : ℝ) ^ α) atTop atTop :=
    (tendsto_rpow_atTop hα_pos).comp tendsto_natCast_atTop_atTop
  have htend_hinge_main :
      Tendsto (fun N : ℕ => oddMoebiusTotientHingeSum ((N : ℝ) ^ α))
        atTop (𝓝 (2 * twinPrimeConstantC2)) :=
    tendsto_oddMoebiusTotientHingeSum.comp htend_R
  have htend_S1_err :
      Tendsto
        (fun N : ℕ =>
          hingeS1Sum N ((N : ℝ) ^ α) / (N : ℝ) - oddMoebiusTotientHingeSum ((N : ℝ) ^ α))
        atTop (𝓝 0) := by
    have hlog_inf : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    set C_log1 : ℝ := max 1 ((1 : ℝ) / (1 / 2 : ℝ))
    have hr_half : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 2 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
    rw [Metric.tendsto_atTop]
    intro ε hε
    rcases (Filter.eventually_atTop.mp (Filter.eventually_ge_atTop 16 |>.and hev_E1 |>.and
      (hlog_inf.eventually_gt_atTop (2 * C₁ / ε)) |>.and
      (hr_half.eventually_gt_atTop (2 * C_log1 / ε)))) with ⟨N₀, hN₀⟩
    refine ⟨N₀, fun N hN => ?_⟩
    rcases hN₀ N hN with ⟨⟨⟨hN16, hE1_sum⟩, hlog_gt⟩, hr_gt⟩
    have hN3 : 3 ≤ N := by omega
    have hN1_r : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr (by omega)
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
    have hR1 : (1 : ℝ) ≤ (N : ℝ) ^ α := Real.one_le_rpow hN1_r hα_pos.le
    have hS1_b := abs_hingeS1Sum_sub_mul_oddMoebiusTotientHingeSum_le hN3 hR1
      (E₁ N)
      (fun d hd => hE1_nn N d (Finset.mem_Icc.mp hd).1)
      (fun d hd a ha hc => hpt_E1 N d (Finset.mem_Icc.mp hd).1 a ha hc)
    have hlogR_le : Real.log ((N : ℝ) ^ α) ≤ Real.log (N : ℝ) := by
      rw [Real.log_rpow hN_pos]
      exact mul_le_of_le_one_left hlog_pos.le hα_le1
    have hdiff_div :
        |hingeS1Sum N ((N : ℝ) ^ α) / (N : ℝ) - oddMoebiusTotientHingeSum ((N : ℝ) ^ α)| ≤
          (((∑ d ∈ Finset.Icc 1 ⌊(N : ℝ) ^ α⌋₊, E₁ N d) + 1) * Real.log (N : ℝ)) / (N : ℝ) := by
      have h1 : hingeS1Sum N ((N : ℝ) ^ α) / (N : ℝ) - oddMoebiusTotientHingeSum ((N : ℝ) ^ α) =
          (hingeS1Sum N ((N : ℝ) ^ α) - (N : ℝ) * oddMoebiusTotientHingeSum ((N : ℝ) ^ α)) /
            (N : ℝ) := by field_simp [hN_pos.ne']
      rw [h1, abs_div, abs_of_pos hN_pos]
      refine div_le_div_of_nonneg_right (hS1_b.trans ?_) hN_pos.le
      exact mul_le_mul_of_nonneg_left hlogR_le
        (add_nonneg (Finset.sum_nonneg fun d hd => hE1_nn N d (Finset.mem_Icc.mp hd).1) zero_le_one)
    rw [Real.dist_eq, sub_zero]
    refine lt_of_le_of_lt hdiff_div ?_
    have hpart1 : ((∑ d ∈ Finset.Icc 1 ⌊(N : ℝ) ^ α⌋₊, E₁ N d) * Real.log (N : ℝ)) / (N : ℝ) <
        ε / 2 := by
      have hle : ((∑ d ∈ Finset.Icc 1 ⌊(N : ℝ) ^ α⌋₊, E₁ N d) * Real.log (N : ℝ)) / (N : ℝ) ≤
          C₁ / Real.log (N : ℝ) := by
        have hm := mul_le_mul_of_nonneg_right hE1_sum hlog_pos.le
        have hd := div_le_div_of_nonneg_right hm hN_pos.le
        calc ((∑ d ∈ Finset.Icc 1 ⌊(N : ℝ) ^ α⌋₊, E₁ N d) * Real.log (N : ℝ)) / (N : ℝ)
            ≤ ((C₁ * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) * Real.log (N : ℝ)) / (N : ℝ) := hd
          _ = C₁ / Real.log (N : ℝ) := by field_simp [hN_pos.ne', hlog_pos.ne']
      refine lt_of_le_of_lt hle ?_
      rw [div_lt_iff₀ hlog_pos]
      have := (div_lt_iff₀ hε).mp hlog_gt
      linarith
    have hpart2 : Real.log (N : ℝ) / (N : ℝ) < ε / 2 := by
      have hlog1 := log_pow_le_const_mul_rpow_p52 (by norm_num : (0 : ℝ) < 1 / 2) 1 hN1_r
      simp only [pow_one, Nat.cast_one] at hlog1
      have hsp : (N : ℝ) = (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) := by
        conv_lhs => rw [← Real.rpow_one (N : ℝ)]
        rw [← Real.rpow_add hN_pos]; congr 1; norm_num
      rw [div_lt_iff₀ hN_pos]
      calc Real.log (N : ℝ) ≤ C_log1 * (N : ℝ) ^ (1 / 2 : ℝ) := hlog1
        _ < (ε / 2 * (N : ℝ) ^ (1 / 2 : ℝ)) * (N : ℝ) ^ (1 / 2 : ℝ) := by
            refine mul_lt_mul_of_pos_right ?_ (Real.rpow_pos_of_pos hN_pos _)
            have := (div_lt_iff₀ hε).mp hr_gt
            linarith
        _ = ε / 2 * ((N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ)) := by ring
        _ = ε / 2 * (N : ℝ) := by rw [← hsp]
    linarith [show (((∑ d ∈ Finset.Icc 1 ⌊(N : ℝ) ^ α⌋₊, E₁ N d) + 1) * Real.log (N : ℝ)) / (N : ℝ) =
      ((∑ d ∈ Finset.Icc 1 ⌊(N : ℝ) ^ α⌋₊, E₁ N d) * Real.log (N : ℝ)) / (N : ℝ) +
        Real.log (N : ℝ) / (N : ℝ) by ring]
  have htend_S1 :
      Tendsto (fun N : ℕ => hingeS1Sum N ((N : ℝ) ^ α) / (N : ℝ))
        atTop (𝓝 (2 * twinPrimeConstantC2)) := by
    have h := htend_S1_err.add htend_hinge_main
    simpa only [zero_add, sub_add_cancel] using h
  -- Step 2: `hingeS2Sum N ((N : ℝ) ^ α) / (N : ℝ) → 0`:
  have htend_S2 :
      Tendsto (fun N : ℕ => hingeS2Sum N ((N : ℝ) ^ α) / (N : ℝ))
        atTop (𝓝 0) := by
    have hlog_inf : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    set C_log8 : ℝ := (max 1 ((8 : ℝ) / (η / 2))) ^ 8
    set C_log4 : ℝ := (max 1 ((4 : ℝ) / (1 / 2 : ℝ))) ^ 4
    set C_log1 : ℝ := max 1 ((1 : ℝ) / (1 / 2 : ℝ))
    have hr_η2 : Tendsto (fun N : ℕ => (N : ℝ) ^ (η / 2)) atTop atTop :=
      (tendsto_rpow_atTop (half_pos hη_pos)).comp tendsto_natCast_atTop_atTop
    have hr_half : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 2 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
    rw [Metric.tendsto_atTop]
    intro ε hε
    rcases (Filter.eventually_atTop.mp (Filter.eventually_ge_atTop 16 |>.and hev_M4 |>.and
      (hlog_inf.eventually_gt_atTop (max 4 (max (96 * C₄ / ε) (96 / ε)))) |>.and
      (hr_η2.eventually_gt_atTop (8 * C_log8 + 4)) |>.and
      (hr_half.eventually_gt_atTop (max (2 * C_log4 + 4) (24 * C_log1 / ε))))) with ⟨N₀, hN₀⟩
    refine ⟨N₀, fun N hN => ?_⟩
    rcases hN₀ N hN with ⟨⟨⟨⟨hN16, hM4_sum⟩, hlog_gt⟩, hrη_gt⟩, hrhalf_gt⟩
    have hN3 : 3 ≤ N := by omega
    have hN1 : 1 ≤ N := by omega
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hN1_r : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN1
    have hlog_ge4 : (4 : ℝ) ≤ Real.log (N : ℝ) := (le_max_left 4 _).trans hlog_gt.le
    have hlog_pos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le (by norm_num) hlog_ge4
    have hlog_Np2_le : Real.log ((N + 2 : ℕ) : ℝ) ≤ 2 * Real.log (N : ℝ) := by
      have hle_sq : ((N + 2 : ℕ) : ℝ) ≤ (N : ℝ) ^ (2 : ℕ) := by
        exact_mod_cast (show N + 2 ≤ N ^ 2 by nlinarith)
      have h1 := Real.log_le_log (by positivity) hle_sq
      rw [Real.log_pow] at h1
      simpa using h1
    set R := (N : ℝ) ^ α
    have hR1 : (1 : ℝ) ≤ R := Real.one_le_rpow hN1_r hα_pos.le
    set B : ℕ := ⌊(Real.log (N : ℝ)) ^ 4⌋₊ + 1
    have hB1 : 1 ≤ B := Nat.succ_le_succ (Nat.zero_le _)
    have hB_gt : (Real.log (N : ℝ)) ^ 4 < (B : ℝ) := by
      dsimp [B]; rw [Nat.cast_add, Nat.cast_one]
      exact Nat.lt_floor_add_one ((Real.log (N : ℝ)) ^ 4)
    have hB_le : (B : ℝ) ≤ 2 * (Real.log (N : ℝ)) ^ 4 := by
      have hf : (⌊(Real.log (N : ℝ)) ^ 4⌋₊ : ℝ) ≤ (Real.log (N : ℝ)) ^ 4 :=
        Nat.floor_le (by positivity)
      have h1 : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ 4 := one_le_pow₀ (by linarith)
      dsimp [B]; push_cast; linarith
    have hBN : B ≤ N + 2 := by
      have hlog4 := log_pow_le_const_mul_rpow_p52 (by norm_num : (0 : ℝ) < 1 / 2) 4 hN1_r
      have hr4 : 2 * C_log4 + 4 ≤ (N : ℝ) ^ (1 / 2 : ℝ) := (le_max_left _ _).trans hrhalf_gt.le
      have hsp : (N : ℝ) = (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) := by
        conv_lhs => rw [← Real.rpow_one (N : ℝ)]
        rw [← Real.rpow_add hN_pos]; congr 1; norm_num
      have hBr : (B : ℝ) ≤ (N : ℝ) := by
        calc (B : ℝ) ≤ 2 * (Real.log (N : ℝ)) ^ 4 := hB_le
          _ ≤ 2 * C_log4 * (N : ℝ) ^ (1 / 2 : ℝ) := by dsimp [C_log4] at *; linarith
          _ ≤ (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hN_pos.le _)
          _ = (N : ℝ) := hsp.symm
      exact (Nat.cast_le.mp hBr).trans (by omega)
    set Q := ⌊(N : ℝ) ^ (ϑ - η)⌋₊
    have hQ1 : 1 ≤ Q :=
      Nat.floor_pos.mpr (Real.one_le_rpow hN1_r (by linarith only [hη_ϑ, hη_pos]))
    have hQ_ge : B ^ 2 * ⌊((N + 2 : ℕ) : ℝ) / R⌋₊ ≤ Q := by
      refine Nat.le_floor ?_
      have hlog8 := log_pow_le_const_mul_rpow_p52 (half_pos hη_pos) 8 hN1_r
      have hB2_le : ((B ^ 2 : ℕ) : ℝ) ≤ (1 / 2 : ℝ) * (N : ℝ) ^ η := by
        have hsp_η : (N : ℝ) ^ η = (N : ℝ) ^ (η / 2) * (N : ℝ) ^ (η / 2) := by
          rw [← Real.rpow_add hN_pos]; congr 1; ring
        have h1 : ((B ^ 2 : ℕ) : ℝ) ≤ 4 * (Real.log (N : ℝ)) ^ 8 := by
          push_cast
          calc (B : ℝ) ^ 2 ≤ (2 * (Real.log (N : ℝ)) ^ 4) ^ 2 :=
                pow_le_pow_left₀ (by positivity) hB_le 2
            _ = 4 * (Real.log (N : ℝ)) ^ 8 := by ring
        calc ((B ^ 2 : ℕ) : ℝ) ≤ 4 * (C_log8 * (N : ℝ) ^ (η / 2)) :=
              h1.trans (mul_le_mul_of_nonneg_left hlog8 (by norm_num))
          _ = (4 * C_log8) * (N : ℝ) ^ (η / 2) := by ring
          _ ≤ ((1 / 2 : ℝ) * (N : ℝ) ^ (η / 2)) * (N : ℝ) ^ (η / 2) :=
              mul_le_mul_of_nonneg_right (by linarith only [hrη_gt])
                (Real.rpow_nonneg hN_pos.le _)
          _ = (1 / 2 : ℝ) * (N : ℝ) ^ η := by rw [hsp_η]; ring
      have hK_le : (⌊((N + 2 : ℕ) : ℝ) / R⌋₊ : ℝ) ≤ 2 * (N : ℝ) ^ (1 - α) := by
        have h1 : (⌊((N + 2 : ℕ) : ℝ) / R⌋₊ : ℝ) ≤ ((N + 2 : ℕ) : ℝ) / R :=
          Nat.floor_le (by positivity)
        have h2 : ((N + 2 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
          push_cast; linarith [show (16 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN16]
        have h3 : (N : ℝ) / R = (N : ℝ) ^ (1 - α) := by
          dsimp [R]
          rw [eq_comm, Real.rpow_sub hN_pos, Real.rpow_one]
        calc (⌊((N + 2 : ℕ) : ℝ) / R⌋₊ : ℝ) ≤ (2 * (N : ℝ)) / R :=
              h1.trans (div_le_div_of_nonneg_right h2 (by positivity))
          _ = 2 * ((N : ℝ) / R) := by ring
          _ = 2 * (N : ℝ) ^ (1 - α) := by rw [h3]
      rw [Nat.cast_mul]
      calc ((B ^ 2 : ℕ) : ℝ) * (⌊((N + 2 : ℕ) : ℝ) / R⌋₊ : ℝ)
          ≤ ((1 / 2 : ℝ) * (N : ℝ) ^ η) * (2 * (N : ℝ) ^ (1 - α)) :=
            mul_le_mul hB2_le hK_le (Nat.cast_nonneg _) (by positivity)
        _ = (N : ℝ) ^ (1 - α) * (N : ℝ) ^ η := by ring
        _ = (N : ℝ) ^ (1 - α + η) := (Real.rpow_add hN_pos _ _).symm
        _ ≤ (N : ℝ) ^ (ϑ - η) := Real.rpow_le_rpow_of_exponent_le hN1_r hexp_gap
    have hS2_b := abs_hingeS2Sum_le_smallSquares_add_largeSquareTail hN3 hB1 hBN hR1 hQ_ge hQ1
      (M₄ N)
      (fun q hq => hM4_nn N q hN1 (Finset.mem_Icc.mp hq).1)
      (fun q hq y hy a ha hc => hpt_M4 N q (Finset.mem_Icc.mp hq).1 y hy a ha hc)
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hN_pos]
    refine lt_of_le_of_lt (div_le_div_of_nonneg_right hS2_b hN_pos.le) ?_
    have hsplit_3 :
        (((4 * (B : ℝ) * (∑ q ∈ Finset.Icc 1 Q, M₄ N q) + 4) * Real.log ((N + 2 : ℕ) : ℝ) +
          2 * ((N + 2 : ℕ) : ℝ) * (Real.log ((N + 2 : ℕ) : ℝ)) ^ 3 / (B : ℝ)) / (N : ℝ)) =
        (4 * (B : ℝ) * (∑ q ∈ Finset.Icc 1 Q, M₄ N q) * Real.log ((N + 2 : ℕ) : ℝ)) / (N : ℝ) +
          (4 * Real.log ((N + 2 : ℕ) : ℝ)) / (N : ℝ) +
          (2 * ((N + 2 : ℕ) : ℝ) * (Real.log ((N + 2 : ℕ) : ℝ)) ^ 3 / (B : ℝ)) / (N : ℝ) := by
      ring
    rw [hsplit_3]
    -- Piece 1: small squares `≤ 16 * C₄ / (log N)^2 ≤ 16 * C₄ / log N < ε / 3`:
    have hp1 :
        (4 * (B : ℝ) * (∑ q ∈ Finset.Icc 1 Q, M₄ N q) * Real.log ((N + 2 : ℕ) : ℝ)) / (N : ℝ) <
          ε / 3 := by
      have hle :
          (4 * (B : ℝ) * (∑ q ∈ Finset.Icc 1 Q, M₄ N q) * Real.log ((N + 2 : ℕ) : ℝ)) / (N : ℝ) ≤
            16 * C₄ / Real.log (N : ℝ) := by
        have hsum_nn : 0 ≤ ∑ q ∈ Finset.Icc 1 Q, M₄ N q :=
          Finset.sum_nonneg fun q hq => hM4_nn N q hN1 (Finset.mem_Icc.mp hq).1
        have hnum :
            4 * (B : ℝ) * (∑ q ∈ Finset.Icc 1 Q, M₄ N q) * Real.log ((N + 2 : ℕ) : ℝ) ≤
              4 * (2 * (Real.log (N : ℝ)) ^ 4) *
                (C₄ * (N : ℝ) / (Real.log (N : ℝ)) ^ 7) * (2 * Real.log (N : ℝ)) := by
          have hm1 : 4 * (B : ℝ) ≤ 4 * (2 * (Real.log (N : ℝ)) ^ 4) := by linarith
          have hm2 := mul_le_mul hm1 hM4_sum hsum_nn (by positivity)
          exact mul_le_mul hm2 hlog_Np2_le
            (Real.log_nonneg (by push_cast; linarith)) (by positivity)
        have hd := div_le_div_of_nonneg_right hnum hN_pos.le
        refine hd.trans ?_
        have heq :
            (4 * (2 * (Real.log (N : ℝ)) ^ 4) *
              (C₄ * (N : ℝ) / (Real.log (N : ℝ)) ^ 7) * (2 * Real.log (N : ℝ))) / (N : ℝ) =
            16 * C₄ / (Real.log (N : ℝ)) ^ 2 := by
          field_simp [hN_pos.ne', hlog_pos.ne']; ring
        rw [heq]
        have hsq_ge : Real.log (N : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 := by nlinarith [hlog_ge4]
        exact div_le_div_of_nonneg_left (by positivity) hlog_pos hsq_ge
      refine lt_of_le_of_lt hle ?_
      rw [div_lt_iff₀ hlog_pos]
      have hgt : 96 * C₄ / ε < Real.log (N : ℝ) :=
        lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right 4 _)) hlog_gt
      have := (div_lt_iff₀ hε).mp hgt
      linarith
    -- Piece 2: `(4 * log(N + 2)) / N ≤ (8 * log N) / N < ε / 3`:
    have hp2 : (4 * Real.log ((N + 2 : ℕ) : ℝ)) / (N : ℝ) < ε / 3 := by
      have hlog1 := log_pow_le_const_mul_rpow_p52 (by norm_num : (0 : ℝ) < 1 / 2) 1 hN1_r
      simp only [pow_one, Nat.cast_one] at hlog1
      have hsp : (N : ℝ) = (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) := by
        conv_lhs => rw [← Real.rpow_one (N : ℝ)]
        rw [← Real.rpow_add hN_pos]; congr 1; norm_num
      rw [div_lt_iff₀ hN_pos]
      calc 4 * Real.log ((N + 2 : ℕ) : ℝ)
          ≤ 8 * Real.log (N : ℝ) := by linarith only [hlog_Np2_le]
        _ ≤ 8 * C_log1 * (N : ℝ) ^ (1 / 2 : ℝ) := by dsimp [C_log1]; linarith only [hlog1]
        _ < (ε / 3 * (N : ℝ) ^ (1 / 2 : ℝ)) * (N : ℝ) ^ (1 / 2 : ℝ) := by
            refine mul_lt_mul_of_pos_right ?_ (Real.rpow_pos_of_pos hN_pos _)
            have hgt : 24 * C_log1 / ε < (N : ℝ) ^ (1 / 2 : ℝ) :=
              lt_of_le_of_lt (le_max_right _ _) hrhalf_gt
            have := (div_lt_iff₀ hε).mp hgt
            linarith
        _ = ε / 3 * ((N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ)) := by ring
        _ = ε / 3 * (N : ℝ) := by rw [← hsp]
    -- Piece 3: large-square tail `(2 * (N + 2) * (log(N + 2))^3 / B) / N ≤ 32 / log N < ε / 3`:
    have hp3 :
        (2 * ((N + 2 : ℕ) : ℝ) * (Real.log ((N + 2 : ℕ) : ℝ)) ^ 3 / (B : ℝ)) / (N : ℝ) <
          ε / 3 := by
      have hNp2_le_2N : ((N + 2 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
        push_cast; linarith [show (16 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN16]
      have hlog3_le : (Real.log ((N + 2 : ℕ) : ℝ)) ^ 3 ≤ 8 * (Real.log (N : ℝ)) ^ 3 := by
        calc (Real.log ((N + 2 : ℕ) : ℝ)) ^ 3
            ≤ (2 * Real.log (N : ℝ)) ^ 3 :=
              pow_le_pow_left₀ (Real.log_nonneg (by push_cast; linarith)) hlog_Np2_le 3
          _ = 8 * (Real.log (N : ℝ)) ^ 3 := by ring
      have hle :
          (2 * ((N + 2 : ℕ) : ℝ) * (Real.log ((N + 2 : ℕ) : ℝ)) ^ 3 / (B : ℝ)) / (N : ℝ) ≤
            32 / Real.log (N : ℝ) := by
        have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB1
        have h1 : 2 * ((N + 2 : ℕ) : ℝ) * (Real.log ((N + 2 : ℕ) : ℝ)) ^ 3 ≤
            32 * (N : ℝ) * (Real.log (N : ℝ)) ^ 3 := by
          have hm := mul_le_mul hNp2_le_2N hlog3_le (by positivity) (by positivity)
          linarith
        have h2 : 2 * ((N + 2 : ℕ) : ℝ) * (Real.log ((N + 2 : ℕ) : ℝ)) ^ 3 / (B : ℝ) ≤
            32 * (N : ℝ) * (Real.log (N : ℝ)) ^ 3 / (Real.log (N : ℝ)) ^ 4 :=
          div_le_div₀ (by positivity) h1 (pow_pos hlog_pos 4) hB_gt.le
        have hd := div_le_div_of_nonneg_right h2 hN_pos.le
        refine hd.trans_eq ?_
        field_simp [hN_pos.ne', hlog_pos.ne']
      refine lt_of_le_of_lt hle ?_
      rw [div_lt_iff₀ hlog_pos]
      have hgt : 96 / ε < Real.log (N : ℝ) :=
        lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right 4 _)) hlog_gt
      have := (div_lt_iff₀ hε).mp hgt
      linarith
    linarith
  -- Step 3: Combine `S_1 - S_2` to get `oddPrimeShiftedVonMangoldtSum N / N → 2 * C_2`:
  have htend_oddP :
      Tendsto (fun N : ℕ => oddPrimeShiftedVonMangoldtSum N / (N : ℝ))
        atTop (𝓝 (2 * twinPrimeConstantC2)) := by
    have hsub := htend_S1.sub htend_S2
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with N hN2
    have hR1 : (1 : ℝ) ≤ (N : ℝ) ^ α :=
      Real.one_le_rpow (Nat.one_le_cast.mpr (by omega)) hα_pos.le
    rw [oddPrimeShiftedVonMangoldtSum_eq_hingeS1_sub_hingeS2 N hR1, sub_div]
  -- Step 4: Transfer to `twinChebyshevPsi2 N / N → 2 * C_2` and `twinPrimeLogProdSum N / N → 2 * C_2`:
  have htend_psi2 :
      Tendsto (fun N : ℕ => twinChebyshevPsi2 N / (N : ℝ))
        atTop (𝓝 (2 * twinPrimeConstantC2)) := by
    have herr0 :
        Tendsto (fun N : ℕ => (twinChebyshevPsi2 N - oddPrimeShiftedVonMangoldtSum N) / (N : ℝ))
          atTop (𝓝 0) := by
      have hconst0 : Tendsto (fun N : ℕ => (Real.log 2) ^ 2 / (N : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hup := hconst0.add tendsto_sqrt_mul_natLog_mul_log_sq_div_p52
      rw [add_zero] at hup
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
      · filter_upwards [Filter.eventually_ge_atTop 2] with N hN2
        exact div_nonneg
          (sub_nonneg.mpr (oddPrimeShiftedVonMangoldtSum_le_and_twinChebyshevPsi2_sub_le hN2).1)
          (Nat.cast_nonneg N)
      · filter_upwards [Filter.eventually_ge_atTop 2] with N hN2
        have hb := (oddPrimeShiftedVonMangoldtSum_le_and_twinChebyshevPsi2_sub_le hN2).2
        have hmono :
            (N.sqrt : ℝ) * (Nat.log 2 N : ℝ) * (Real.log ((N + 2 : ℕ) : ℝ)) ^ 2 ≤
              ((N + 2).sqrt : ℝ) * (Nat.log 2 (N + 2) : ℝ) * (Real.log ((N + 2 : ℕ) : ℝ)) ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          exact mul_le_mul
            (Nat.cast_le.mpr (Nat.sqrt_le_sqrt (by omega)))
            (Nat.cast_le.mpr (Nat.log_mono_right (by omega)))
            (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        rw [← add_div]
        exact div_le_div_of_nonneg_right (hb.trans (add_le_add le_rfl hmono)) (Nat.cast_nonneg N)
    have h := herr0.add htend_oddP
    rw [zero_add] at h
    refine h.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN1
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hN_ne]; ring
  have htend_logProd :
      Tendsto (fun N : ℕ => twinPrimeLogProdSum N / (N : ℝ))
        atTop (𝓝 (2 * twinPrimeConstantC2)) := by
    have herr0 :
        Tendsto (fun N : ℕ => (oddPrimeShiftedVonMangoldtSum N - twinPrimeLogProdSum N) / (N : ℝ))
          atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        tendsto_sqrt_mul_natLog_mul_log_sq_div_p52 ?_ ?_
      · filter_upwards [Filter.eventually_ge_atTop 2] with N hN2
        exact div_nonneg
          (sub_nonneg.mpr (twinPrimeLogProdSum_le_and_oddPrimeShifted_sub_le hN2).1)
          (Nat.cast_nonneg N)
      · filter_upwards [Filter.eventually_ge_atTop 2] with N hN2
        exact div_le_div_of_nonneg_right
          (twinPrimeLogProdSum_le_and_oddPrimeShifted_sub_le hN2).2 (Nat.cast_nonneg N)
    have h := htend_oddP.sub herr0
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN1
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hN_ne]; ring
  have h2C2_pos : 0 < 2 * twinPrimeConstantC2 :=
    mul_pos (by norm_num) twinPrimeConstantC2_pos
  have htend_pi2 := tendsto_twinPrimeCountUpTo_of_tendsto_twinPrimeLogProdSum h2C2_pos.le htend_logProd
  -- Step 5: Deduce `TwinPrimeConjecture` from `π_2(N) → ∞`:
  have htpc : TwinPrimeConjecture := by
    intro bound
    set C_log2 : ℝ := (max 1 ((2 : ℝ) / (1 / 2 : ℝ))) ^ 2
    have hr_half : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 2 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
    have hev_lo := htend_pi2.eventually
      (Ioi_mem_nhds (by linarith [twinPrimeConstantC2_pos] :
        twinPrimeConstantC2 < 2 * twinPrimeConstantC2))
    rcases (((Filter.eventually_ge_atTop (max 4 bound)).and hev_lo).and
      (hr_half.eventually_gt_atTop
        (((bound + 1 : ℕ) : ℝ) * C_log2 / twinPrimeConstantC2))).exists with
      ⟨N, ⟨⟨hN_max, hpi2_gt⟩, hr_gt⟩⟩
    have hN4 : 4 ≤ N := (le_max_left 4 bound).trans hN_max
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hN1_r : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr (by omega)
    have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
    have hlog2 := log_pow_le_const_mul_rpow_p52 (by norm_num : (0 : ℝ) < 1 / 2) 2 hN1_r
    rw [Nat.cast_ofNat] at hlog2
    have hsp : (N : ℝ) = (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) := by
      conv_lhs => rw [← Real.rpow_one (N : ℝ)]
      rw [← Real.rpow_add hN_pos]; congr 1; norm_num
    have hcnt_gt : ((bound : ℝ)) < (twinPrimeCountUpTo N : ℝ) := by
      have h1 : twinPrimeConstantC2 * (N : ℝ) <
          (twinPrimeCountUpTo N : ℝ) * (Real.log (N : ℝ)) ^ 2 :=
        (lt_div_iff₀ hN_pos).mp (by linarith only [hpi2_gt] :
          twinPrimeConstantC2 < (twinPrimeCountUpTo N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (N : ℝ))
      have h2 : ((bound + 1 : ℕ) : ℝ) * (Real.log (N : ℝ)) ^ 2 <
          twinPrimeConstantC2 * (N : ℝ) := by
        have hm := (div_lt_iff₀ twinPrimeConstantC2_pos).mp hr_gt
        calc ((bound + 1 : ℕ) : ℝ) * (Real.log (N : ℝ)) ^ 2
            ≤ ((bound + 1 : ℕ) : ℝ) * (C_log2 * (N : ℝ) ^ (1 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg _)
          _ = (((bound + 1 : ℕ) : ℝ) * C_log2) * (N : ℝ) ^ (1 / 2 : ℝ) := by ring
          _ < (twinPrimeConstantC2 * (N : ℝ) ^ (1 / 2 : ℝ)) * (N : ℝ) ^ (1 / 2 : ℝ) :=
              mul_lt_mul_of_pos_right (by linarith) (Real.rpow_pos_of_pos hN_pos _)
          _ = twinPrimeConstantC2 * ((N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ)) := by ring
          _ = twinPrimeConstantC2 * (N : ℝ) := by rw [← hsp]
      have h3 : ((bound + 1 : ℕ) : ℝ) * (Real.log (N : ℝ)) ^ 2 <
          (twinPrimeCountUpTo N : ℝ) * (Real.log (N : ℝ)) ^ 2 := lt_trans h2 h1
      have h4 := lt_of_mul_lt_mul_right h3 (sq_nonneg _)
      push_cast at h4; linarith
    have hcard_gt : bound < twinPrimeCountUpTo N := Nat.cast_lt.mp hcnt_gt
    by_contra hnone
    have hsub :
        (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ Nat.Prime (p + 2)) ⊆
          Finset.Iio bound := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨_, hp1, hp2⟩
      rw [Finset.mem_Iio]
      by_contra hge
      exact hnone ⟨p, not_lt.mp hge, hp1, hp2⟩
    have hcard_le : twinPrimeCountUpTo N ≤ bound := by
      unfold twinPrimeCountUpTo
      calc ((Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ Nat.Prime (p + 2))).card
          ≤ (Finset.Iio bound).card := Finset.card_le_card hsub
        _ = bound := Nat.card_Iio bound
    omega
  exact ⟨htend_psi2, htend_pi2, htpc⟩

/-- **Zero-Auxiliary-Hypothesis Full Twin-Prime Asymptotic for Every `ϑ > 1 / 2`
(Addressing Early Draft Feedback #28, Risks 1–2 & Suggestions 1–2)**:
For **every `ϑ > 1 / 2`**, `PintzVerbatimTwoSequenceBV ϑ` **alone** — with **zero** auxiliary
hypotheses — implies the full Hardy–Littlewood twin-prime asymptotic (`2 * twinPrimeConstantC2`)
for both `ψ_2(N) / N` and `π_2(N) * (log N)^2 / N`, and hence `TwinPrimeConjecture`.

Within Pintz's two-sequence endpoint model `(1_ℙ log, λ(p + 2) log p)`, this supersedes the partial
exponent milestones `ϑ > 2 / 3` and `ϑ ≥ 0.605` both in exponent (`ϑ > 1 / 2`) and in conclusion
strength (upgrading positive lower density to the exact `2 C_2` asymptotic). -/
theorem tendsto_twinPrimeAsymptotic_and_conjecture_of_pintzVerbatimTwoSequenceBV_gt_half
    {ϑ : ℝ} (hϑ : (1 / 2 : ℝ) < ϑ)
    (hpintz2 : PintzVerbatimTwoSequenceBV ϑ) :
    Tendsto (fun N : ℕ => twinChebyshevPsi2 N / (N : ℝ))
      atTop (𝓝 (2 * twinPrimeConstantC2)) ∧
    Tendsto (fun N : ℕ => (twinPrimeCountUpTo N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (N : ℝ))
      atTop (𝓝 (2 * twinPrimeConstantC2)) ∧
    TwinPrimeConjecture := by
  set ϑ₀ : ℝ := min ϑ 1
  have hϑ₀_gt : (1 / 2 : ℝ) < ϑ₀ := lt_min hϑ (by norm_num)
  have hϑ₀_le1 : ϑ₀ ≤ 1 := min_le_right ϑ 1
  have hϑ₀_pos : 0 < ϑ₀ := lt_trans (by norm_num) hϑ₀_gt
  rcases (pintzVerbatimTwoSequenceBV_iff_endpointPrime_and_shiftedLiouville ϑ₀).mp
    (hpintz2.anti (min_le_left ϑ 1)) with ⟨h1, h4⟩
  exact tendsto_twinChebyshevPsi2_and_twinPrimeCount_of_complementaryEndpointBV
    hϑ₀_pos hϑ₀_le1 hϑ₀_pos hϑ₀_le1 (by linarith only [hϑ₀_gt]) h1 h4

/-- Verbatim all-residue-class Eq. (1.5) five-sequence corollary for every `ϑ > 1 / 2`, reducing
Pintz (`arXiv:1004.1067`, Theorems 1–2 at `h = 2`) from `ϑ > 0.7284` / `0.7231` all the way down to
`ϑ > 1 / 2` and upgrading its positive lower bound to the full `2 C_2` asymptotic. -/
theorem tendsto_twinPrimeAsymptotic_and_conjecture_of_pintzEq12To15VerbatimFiveSequenceBV_gt_half
    {ϑ : ℝ} (hϑ : (1 / 2 : ℝ) < ϑ)
    (hpintz5 : PintzEq12To15VerbatimFiveSequenceBV ϑ) :
    Tendsto (fun N : ℕ => twinChebyshevPsi2 N / (N : ℝ))
      atTop (𝓝 (2 * twinPrimeConstantC2)) ∧
    Tendsto (fun N : ℕ => (twinPrimeCountUpTo N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (N : ℝ))
      atTop (𝓝 (2 * twinPrimeConstantC2)) ∧
    TwinPrimeConjecture :=
  tendsto_twinPrimeAsymptotic_and_conjecture_of_pintzVerbatimTwoSequenceBV_gt_half
    hϑ hpintz5.toTwoSequence

/-- **Single-Sequence Shifted-Liouville Reduction at Classical Bombieri–Vinogradov Level `θ_ord = 1/2`**:
Assuming `PintzEndpointPrimeBV (1 / 2)` (classical Bombieri–Vinogradov for `1_ℙ log`) and
`PintzEndpointShiftedLiouvilleBV ϑ` for **any `ϑ > 1 / 2`** (a single sequence `λ(p + 2) log p` at
the endpoint `N` alone), the full `2 C_2` twin-prime asymptotic and `TwinPrimeConjecture` hold. -/
theorem tendsto_twinPrimeAsymptotic_and_conjecture_of_classicalPrimeBV_and_shiftedLiouvilleBV_gt_half
    {ϑ : ℝ} (hϑ : (1 / 2 : ℝ) < ϑ)
    (hprime_half : PintzEndpointPrimeBV (1 / 2 : ℝ))
    (hliouv : PintzEndpointShiftedLiouvilleBV ϑ) :
    Tendsto (fun N : ℕ => twinChebyshevPsi2 N / (N : ℝ))
      atTop (𝓝 (2 * twinPrimeConstantC2)) ∧
    Tendsto (fun N : ℕ => (twinPrimeCountUpTo N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (N : ℝ))
      atTop (𝓝 (2 * twinPrimeConstantC2)) ∧
    TwinPrimeConjecture := by
  set ϑ₀ : ℝ := min ϑ 1
  have hϑ₀_gt : (1 / 2 : ℝ) < ϑ₀ := lt_min hϑ (by norm_num)
  exact tendsto_twinChebyshevPsi2_and_twinPrimeCount_of_complementaryEndpointBV
    (by norm_num) (by norm_num)
    (lt_trans (by norm_num) hϑ₀_gt) (min_le_right ϑ 1)
    (by linarith only [hϑ₀_gt])
    hprime_half (hliouv.anti (min_le_left ϑ 1))


/-! ### Part 4: Sub-Half (`ϑ < 1 / 2`) Reflected Central-Window Parity Decomposition Beyond
Murty–Vatwani and Concrete Semiprime Specialization of `MotohashiPrimeBoundedConvolutionBV` -/

/-- Piecewise-linear sub-half cutoff supported on `(-∞, 1 / 2 - h)` (`0 < h < 1 / 4`), equal to `1`
on `(-∞, h]` and `0` on `[1 / 2 - h, ∞)`. -/
noncomputable def subHalfCutoff (h u : ℝ) : ℝ :=
  if u ≤ h then 1
  else if (1 / 2 : ℝ) - h ≤ u then 0
  else ((1 / 2 : ℝ) - h - u) / ((1 / 2 : ℝ) - 2 * h)

/-- Sub-half divisor profile `w_h(u) = (1 / 2 - u) * f_h(u)`, supported strictly on `u < 1 / 2 - h`
(divisors `d < m^{1/2 - h}`). -/
noncomputable def subHalfProfile (h u : ℝ) : ℝ :=
  ((1 / 2 : ℝ) - u) * subHalfCutoff h u

/-- Reflected central-window residual kernel `r_h(u) = (1 / 2 - u) - w_h(u) + w_h(1 - u)`,
supported strictly inside the central divisor band `u ∈ (h, 1 - h)` (`m^h < d < m^{1 - h}`). -/
noncomputable def subHalfCentralKernel (h u : ℝ) : ℝ :=
  ((1 / 2 : ℝ) - u) - subHalfProfile h u + subHalfProfile h (1 - u)

/-- Normalized Möbius log-ratio divisor sum `D(g, m) = ∑_{d ∣ m} μ(d) g(log d / log m)`. -/
noncomputable def moebiusLogRatioDivisorSum (g : ℝ → ℝ) (m : ℕ) : ℝ :=
  ∑ d ∈ m.divisors,
    (ArithmeticFunction.moebius d : ℝ) * g (Real.log (d : ℝ) / Real.log (m : ℝ))

/-- `subHalfProfile h u = 0` for all `u ≥ 1 / 2 - h` (`0 < h < 1 / 4`). -/
theorem subHalfProfile_eq_zero_of_ge {h u : ℝ} (hh_lt : h < 1 / 4)
    (hu : (1 / 2 : ℝ) - h ≤ u) :
    subHalfProfile h u = 0 := by
  unfold subHalfProfile subHalfCutoff
  have hnot_le : ¬ u ≤ h := by linarith
  rw [ite_false_p52 hnot_le, ite_true_p52 hu, mul_zero]

/-- **Strict Sub-Square-Root Divisor Support of `moebiusLogRatioDivisorSum (subHalfProfile h)`**:
For `0 < h < 1 / 4` and `m ≥ 2`, `moebiusLogRatioDivisorSum (subHalfProfile h) m` depends **only**
on divisors `d ∣ m` satisfying `(d : ℝ) < (m : ℝ) ^ (1 / 2 - h)` (sub-half level `< 1 / 2`). -/
theorem moebiusLogRatioDivisorSum_subHalfProfile_eq_subHalfDivisors
    {h : ℝ} (hh_lt : h < 1 / 4) {m : ℕ} (hm : 2 ≤ m) :
    moebiusLogRatioDivisorSum (subHalfProfile h) m =
      ∑ d ∈ m.divisors.filter (fun d : ℕ => (d : ℝ) < (m : ℝ) ^ ((1 / 2 : ℝ) - h)),
        (ArithmeticFunction.moebius d : ℝ) *
          subHalfProfile h (Real.log (d : ℝ) / Real.log (m : ℝ)) := by
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < m by omega))
  unfold moebiusLogRatioDivisorSum
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun d hd hnot => ?_
  have hge_rpow : (m : ℝ) ^ ((1 / 2 : ℝ) - h) ≤ (d : ℝ) := by
    by_contra hlt
    exact hnot (Finset.mem_filter.mpr ⟨hd, not_le.mp hlt⟩)
  have hu_ge : (1 / 2 : ℝ) - h ≤ Real.log (d : ℝ) / Real.log (m : ℝ) := by
    rw [le_div_iff₀ hlogm_pos]
    have h1 := Real.log_le_log (Real.rpow_pos_of_pos hm_pos _) hge_rpow
    rwa [Real.log_rpow hm_pos] at h1
  rw [subHalfProfile_eq_zero_of_ge hh_lt hu_ge, mul_zero]

/-- Exact reflection antisymmetry `r_h(1 - u) = -r_h(u)` for all `h, u : ℝ`. -/
theorem subHalfCentralKernel_one_sub (h u : ℝ) :
    subHalfCentralKernel h (1 - u) = -subHalfCentralKernel h u := by
  unfold subHalfCentralKernel
  have h1 : 1 - (1 - u) = u := by ring
  rw [h1]; ring

/-- `subHalfCentralKernel h u = 0` below the central window (`u ≤ h`, `h < 1 / 4`). -/
theorem subHalfCentralKernel_eq_zero_of_le {h u : ℝ} (hh_lt : h < 1 / 4) (hu : u ≤ h) :
    subHalfCentralKernel h u = 0 := by
  have h1mu : (1 / 2 : ℝ) - h ≤ 1 - u := by linarith
  unfold subHalfCentralKernel
  rw [subHalfProfile_eq_zero_of_ge hh_lt h1mu]
  unfold subHalfProfile subHalfCutoff
  rw [ite_true_p52 hu]; ring

/-- `subHalfCentralKernel h u = 0` above the central window (`1 - h ≤ u`, `h < 1 / 4`). -/
theorem subHalfCentralKernel_eq_zero_of_ge {h u : ℝ} (hh_lt : h < 1 / 4) (hu : 1 - h ≤ u) :
    subHalfCentralKernel h u = 0 := by
  have h1mu : 1 - u ≤ h := by linarith
  have h0 := subHalfCentralKernel_eq_zero_of_le hh_lt h1mu
  have hsym := subHalfCentralKernel_one_sub h u
  linarith

private lemma moebius_eq_liouvilleSign_of_squarefree_p52 {e : ℕ} (he1 : 1 ≤ e)
    (hsq : Squarefree e) :
    (ArithmeticFunction.moebius e : ℤ) = liouvilleSign e := by
  have h1 := moebius_mul_liouvilleSign_eq_sqfree he1
  rw [ite_true_p52 hsq] at h1
  calc (ArithmeticFunction.moebius e : ℤ)
      = (ArithmeticFunction.moebius e : ℤ) * (liouvilleSign e * liouvilleSign e) := by
        rw [liouvilleSign_sq, mul_one]
    _ = ((ArithmeticFunction.moebius e : ℤ) * liouvilleSign e) * liouvilleSign e := by ring
    _ = liouvilleSign e := by rw [h1, one_mul]

/-- Divisor-reflection parity law `D(u ↦ g(1 - u), m) = λ(m) D(g, m)` for every squarefree `m ≥ 2`. -/
theorem moebiusLogRatioDivisorSum_reflect_of_squarefree (g : ℝ → ℝ) {m : ℕ}
    (hm : 2 ≤ m) (hsq : Squarefree m) :
    moebiusLogRatioDivisorSum (fun u => g (1 - u)) m =
      (liouvilleSign m : ℝ) * moebiusLogRatioDivisorSum g m := by
  have hm1 : 1 ≤ m := by omega
  have hlogm_ne : Real.log (m : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (show 1 < m by omega))).ne'
  have hbij : m.divisors.image (fun k => m / k) = m.divisors := by
    ext d
    simp only [Finset.mem_image, Nat.mem_divisors]
    constructor
    · rintro ⟨k, ⟨hkm, _⟩, rfl⟩
      exact ⟨Nat.div_dvd_of_dvd hkm, by omega⟩
    · rintro ⟨hdm, _⟩
      let k := m / d
      have hdk : d * k = m := Nat.mul_div_cancel' hdm
      have hkm : k ∣ m := ⟨d, by rw [mul_comm]; exact hdk.symm⟩
      have hk_pos : 0 < k := Nat.pos_of_dvd_of_pos hkm hm1
      exact ⟨k, ⟨hkm, by omega⟩, by conv_lhs => rw [← hdk]; exact Nat.mul_div_left d hk_pos⟩
  have hinj : Set.InjOn (fun k => m / k) (m.divisors : Set ℕ) := by
    intro k₁ hk₁ k₂ hk₂ heq
    dsimp only at heq
    rw [Finset.mem_coe, Nat.mem_divisors] at hk₁ hk₂
    have hk₁_pos : 0 < k₁ := Nat.pos_of_dvd_of_pos hk₁.1 hm1
    have hd_pos : 0 < m / k₁ := Nat.div_pos (Nat.le_of_dvd hm1 hk₁.1) hk₁_pos
    have h1 : (m / k₁) * k₁ = m := Nat.div_mul_cancel hk₁.1
    have h2 : (m / k₁) * k₂ = m := by rw [heq]; exact Nat.div_mul_cancel hk₂.1
    exact Nat.eq_of_mul_eq_mul_left hd_pos (h1.trans h2.symm)
  unfold moebiusLogRatioDivisorSum
  conv_lhs => rw [← hbij]
  rw [Finset.sum_image hinj, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkm : k ∣ m := (Nat.mem_divisors.mp hk).1
  have hk1 : 1 ≤ k := Nat.pos_of_dvd_of_pos hkm hm1
  have hk_pos_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  set d := m / k
  have hdk : d * k = m := Nat.div_mul_cancel hkm
  have hd_dvd : d ∣ m := ⟨k, hdk.symm⟩
  have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_dvd hm1
  have hd_pos_r : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
  have hsq_k : Squarefree k := fun x hx => hsq x (hx.trans hkm)
  have hsq_d : Squarefree d := fun x hx => hsq x (hx.trans hd_dvd)
  have hmu_eq : (ArithmeticFunction.moebius d : ℝ) =
      (liouvilleSign m : ℝ) * (ArithmeticFunction.moebius k : ℝ) := by
    have hz : (ArithmeticFunction.moebius d : ℤ) =
        liouvilleSign m * (ArithmeticFunction.moebius k : ℤ) := by
      rw [moebius_eq_liouvilleSign_of_squarefree_p52 hd1 hsq_d,
        moebius_eq_liouvilleSign_of_squarefree_p52 hk1 hsq_k,
        ← hdk, liouvilleSign_mul (by omega) (by omega)]
      calc liouvilleSign d
          = liouvilleSign d * (liouvilleSign k * liouvilleSign k) := by
            rw [liouvilleSign_sq, mul_one]
        _ = (liouvilleSign d * liouvilleSign k) * liouvilleSign k := by ring
    exact_mod_cast hz
  have hlog_eq : 1 - Real.log (d : ℝ) / Real.log (m : ℝ) = Real.log (k : ℝ) / Real.log (m : ℝ) := by
    have hmul_r : (d : ℝ) * (k : ℝ) = (m : ℝ) := by exact_mod_cast hdk
    have hlog_add : Real.log (d : ℝ) + Real.log (k : ℝ) = Real.log (m : ℝ) := by
      rw [← Real.log_mul hd_pos_r.ne' hk_pos_r.ne', hmul_r]
    field_simp [hlogm_ne]
    linarith
  dsimp only
  rw [hmu_eq, hlog_eq]; ring

/-- **Identical Vanishing of the Central-Window Divisor Sum on All Even-`ω` Squarefree Integers**:
For every squarefree `m ≥ 2` with `liouvilleSign m = 1` (including 100% of distinct-prime
semiprimes `m = q₁ * q₂`), `moebiusLogRatioDivisorSum (subHalfCentralKernel h) m = 0`. -/
theorem moebiusLogRatioDivisorSum_subHalfCentralKernel_eq_zero_of_liouvilleSign_eq_one
    (h : ℝ) {m : ℕ} (hm : 2 ≤ m) (hsq : Squarefree m) (hlam : liouvilleSign m = 1) :
    moebiusLogRatioDivisorSum (subHalfCentralKernel h) m = 0 := by
  have hrefl := moebiusLogRatioDivisorSum_reflect_of_squarefree (subHalfCentralKernel h) hm hsq
  have hneg :
      moebiusLogRatioDivisorSum (fun u => subHalfCentralKernel h (1 - u)) m =
        -moebiusLogRatioDivisorSum (subHalfCentralKernel h) m := by
    unfold moebiusLogRatioDivisorSum
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    dsimp only
    rw [subHalfCentralKernel_one_sub]; ring
  rw [hneg, hlam, Int.cast_one, one_mul] at hrefl
  linarith

/-- **Identical Vanishing of the Central-Window Divisor Sum on All Primes** (`0 < h < 1 / 4`):
Since a prime `p` has only the boundary divisors `d ∈ {1, p}` (`u ∈ {0, 1}`), the central residual
vanishes identically on every prime `p`. -/
theorem moebiusLogRatioDivisorSum_subHalfCentralKernel_prime_eq_zero
    {h : ℝ} (hh_pos : 0 < h) (hh_lt : h < 1 / 4) {p : ℕ} (hp : Nat.Prime p) :
    moebiusLogRatioDivisorSum (subHalfCentralKernel h) p = 0 := by
  have hlogp_ne : Real.log (p : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
  unfold moebiusLogRatioDivisorSum
  rw [hp.divisors, Finset.sum_insert (by simp [hp.ne_one.symm]), Finset.sum_singleton]
  have h0 : Real.log ((1 : ℕ) : ℝ) / Real.log (p : ℝ) = 0 := by simp
  have h1 : Real.log (p : ℝ) / Real.log (p : ℝ) = 1 := div_self hlogp_ne
  rw [h0, h1,
    subHalfCentralKernel_eq_zero_of_le hh_lt hh_pos.le,
    subHalfCentralKernel_eq_zero_of_ge hh_lt (by linarith : 1 - h ≤ 1)]
  ring

/-- **Exact Sub-Half (`ϑ = 1 / 2 - h < 1 / 2`) Reflected Central-Window Parity Decomposition for
`Λ(m) / log m` on Squarefree Integers (cf. Shmalo 2026, `doi:10.5281/zenodo.25222068`)**:
For any `h : ℝ` and every squarefree `m ≥ 2`,
`Λ(m) / log m = (1 - λ(m)) D(subHalfProfile h, m) + ((1 - λ(m)) / 2) D(subHalfCentralKernel h, m)`.
For `0 < h < 1 / 4`:
- `D(subHalfProfile h, m)` uses **only** divisors `d < m^{1/2 - h}` (sub-half level `< 1 / 2`),
- the central residual `((1 - λ(m)) / 2) D(subHalfCentralKernel h, m)` vanishes **identically** on
  all primes `p` and on all even-`ω` squarefree composites (`λ(m) = +1`, including all distinct-prime
  semiprimes `q₁ * q₂`), isolating the `< 1 / 2` parity defect exclusively to odd-`ω ≥ 3`
  composites possessing divisors in `(m^h, m^{1 - h})`. -/
theorem vonMangoldt_div_log_eq_subHalfReflected_add_centralResidual
    (h : ℝ) {m : ℕ} (hm : 2 ≤ m) (hsq : Squarefree m) :
    ArithmeticFunction.vonMangoldt m / Real.log (m : ℝ) =
      (1 - (liouvilleSign m : ℝ)) * moebiusLogRatioDivisorSum (subHalfProfile h) m +
        ((1 - (liouvilleSign m : ℝ)) / 2) *
          moebiusLogRatioDivisorSum (subHalfCentralKernel h) m := by
  have hm1 : 1 ≤ m := by omega
  have hm_ne1 : m ≠ 1 := by omega
  -- Step 1: `Λ(m) / log m = moebiusLogRatioDivisorSum (fun u => 1 / 2 - u) m`:
  have hlin :
      ArithmeticFunction.vonMangoldt m / Real.log (m : ℝ) =
        moebiusLogRatioDivisorSum (fun u => (1 / 2 : ℝ) - u) m := by
    have hlog_sum := ArithmeticFunction.sum_moebius_mul_log_eq (n := m)
    have hzero_sum := sum_divisors_moebius_real hm1
    rw [ite_false_p52 hm_ne1] at hzero_sum
    unfold moebiusLogRatioDivisorSum
    have hexp :
        (∑ d ∈ m.divisors,
          (ArithmeticFunction.moebius d : ℝ) * ((1 / 2 : ℝ) - Real.log (d : ℝ) / Real.log (m : ℝ))) =
        (1 / 2 : ℝ) * (∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℝ)) -
          (∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.log d) /
            Real.log (m : ℝ) := by
      rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [ArithmeticFunction.log_apply]; ring
    rw [hexp, hzero_sum, mul_zero, zero_sub, hlog_sum, neg_div, neg_neg]
  -- Step 2: Decompose `1 / 2 - u = w_h(u) - w_h(1 - u) + r_h(u)` and apply reflection:
  have hsplit :
      moebiusLogRatioDivisorSum (fun u => (1 / 2 : ℝ) - u) m =
        moebiusLogRatioDivisorSum (subHalfProfile h) m -
          moebiusLogRatioDivisorSum (fun u => subHalfProfile h (1 - u)) m +
          moebiusLogRatioDivisorSum (subHalfCentralKernel h) m := by
    unfold moebiusLogRatioDivisorSum subHalfCentralKernel
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    ring
  have hrefl_w := moebiusLogRatioDivisorSum_reflect_of_squarefree (subHalfProfile h) hm hsq
  have hres_id :
      moebiusLogRatioDivisorSum (subHalfCentralKernel h) m =
        ((1 - (liouvilleSign m : ℝ)) / 2) *
          moebiusLogRatioDivisorSum (subHalfCentralKernel h) m := by
    have hsq_lam : liouvilleSign m = 1 ∨ liouvilleSign m = -1 := by
      have hz := liouvilleSign_sq m
      have h1 : (liouvilleSign m - 1) * (liouvilleSign m + 1) = 0 := by linear_combination hz
      rcases mul_eq_zero.mp h1 with hpos | hneg
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    rcases hsq_lam with h1 | hm1'
    · rw [moebiusLogRatioDivisorSum_subHalfCentralKernel_eq_zero_of_liouvilleSign_eq_one h hm hsq h1,
        mul_zero]
    · rw [hm1']; push_cast; ring
  rw [hlin, hsplit, hrefl_w]
  conv_lhs =>
    arg 2
    rw [hres_id]
  ring

/-- `liouvilleSign p = -1` for every prime `p`, and `liouvilleSign (q₁ * q₂) = 1` for every
semiprime `q₁ * q₂` (so `1 - (liouvilleSign (q₁ * q₂) : ℝ) = 0` identically on all semiprimes). -/
theorem liouvilleSign_prime_and_semiprime :
    (∀ {p : ℕ}, Nat.Prime p → liouvilleSign p = -1) ∧
    (∀ {q₁ q₂ : ℕ}, Nat.Prime q₁ → Nat.Prime q₂ → liouvilleSign (q₁ * q₂) = 1) := by
  have hpr : ∀ {p : ℕ}, Nat.Prime p → liouvilleSign p = -1 := by
    intro p hp
    have hsq : Squarefree p := hp.squarefree
    have hmu := moebius_eq_liouvilleSign_of_squarefree_p52 hp.pos hsq
    have hsum := sum_divisors_moebius_real hp.pos
    rw [ite_false_p52 hp.ne_one, hp.divisors, Finset.sum_insert (by simp [hp.ne_one.symm]),
      Finset.sum_singleton] at hsum
    have hmu1 : (ArithmeticFunction.moebius 1 : ℤ) = 1 := ArithmeticFunction.moebius_apply_one
    have hsum_z : (ArithmeticFunction.moebius 1 : ℤ) + (ArithmeticFunction.moebius p : ℤ) = 0 := by
      exact_mod_cast hsum
    omega
  refine ⟨hpr, fun {q₁ q₂} hq₁ hq₂ => ?_⟩
  rw [liouvilleSign_mul hq₁.ne_zero hq₂.ne_zero, hpr hq₁, hpr hq₂]
  norm_num

/-! #### Concrete Semiprime Restriction of `MotohashiPrimeBoundedConvolutionBV`
(Addressing Early Draft Feedback #28, Risk 3 & Suggestion 3) -/

/-- **Canonical Rough Ordered-Semiprime Indicator (`orderedSemiprimeIndicator Q_min m ∈ {0, 1}`)**:
Counts ordered prime factorizations `m = q₂ * q₃` with `Q_min ≤ q₂ ≤ q₃`, depending **only** on the
roughness floor `Q_min` and integer `m` (independent of external scale `N` or box index `b`). -/
def orderedSemiprimeIndicator (Q_min m : ℕ) : ℝ :=
  let P := (Finset.Icc 2 m).filter Nat.Prime
  ((((P ×ˢ P).filter
    (fun pq => Q_min ≤ pq.1 ∧ pq.1 ≤ pq.2 ∧ pq.1 * pq.2 = m)).card : ℕ) : ℝ)

/-- `orderedSemiprimeIndicator Q_min m ∈ [0, 1]` for all `Q_min, m : ℕ`. -/
theorem orderedSemiprimeIndicator_bounds (Q_min m : ℕ) :
    0 ≤ orderedSemiprimeIndicator Q_min m ∧ orderedSemiprimeIndicator Q_min m ≤ 1 := by
  unfold orderedSemiprimeIndicator
  dsimp only
  refine ⟨Nat.cast_nonneg _, ?_⟩
  suffices hcard :
      ((((Finset.Icc 2 m).filter Nat.Prime ×ˢ
          (Finset.Icc 2 m).filter Nat.Prime).filter
        (fun pq => Q_min ≤ pq.1 ∧ pq.1 ≤ pq.2 ∧ pq.1 * pq.2 = m)).card) ≤ 1 by
    exact_mod_cast hcard
  rw [Finset.card_le_one]
  rintro ⟨q₂, q₃⟩ hq ⟨p₂, p₃⟩ hp
  rcases Finset.mem_filter.mp hq with ⟨hq_prod, _, hq_le, hq_mul⟩
  rcases Finset.mem_product.mp hq_prod with ⟨hq₂, hq₃⟩
  rcases Finset.mem_filter.mp hp with ⟨hp_prod, _, hp_le, hp_mul⟩
  rcases Finset.mem_product.mp hp_prod with ⟨hp₂, hp₃⟩
  rcases ordered_semiprime_unique
    (Finset.mem_filter.mp hq₂).2 (Finset.mem_filter.mp hq₃).2 hq_le
    (Finset.mem_filter.mp hp₂).2 (Finset.mem_filter.mp hp₃).2 hp_le
    (hq_mul.trans hp_mul.symm) with ⟨rfl, rfl⟩
  rfl

/-- Exact agreement `triprimeUpperSemiprimeCoeff N b m = orderedSemiprimeIndicator (triQ₂ N b) m`
for every `m ≤ N + 2`. -/
theorem triprimeUpperSemiprimeCoeff_eq_orderedSemiprimeIndicator
    {N b m : ℕ} (hm : m ≤ N + 2) :
    triprimeUpperSemiprimeCoeff N b m = orderedSemiprimeIndicator (triQ₂ N b) m := by
  unfold triprimeUpperSemiprimeCoeff orderedSemiprimeIndicator
  dsimp only
  congr 2
  ext ⟨q₂, q₃⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨⟨hq₂_2, _⟩, hq₂_pr⟩, ⟨⟨hq₃_2, _⟩, hq₃_pr⟩⟩, hQ, hle, hmul⟩
    have hq₂_m : q₂ ≤ m := by rw [← hmul]; exact Nat.le_mul_of_pos_right q₂ hq₃_pr.pos
    have hq₃_m : q₃ ≤ m := by rw [← hmul]; exact Nat.le_mul_of_pos_left q₃ hq₂_pr.pos
    exact ⟨⟨⟨⟨hq₂_2, hq₂_m⟩, hq₂_pr⟩, ⟨⟨hq₃_2, hq₃_m⟩, hq₃_pr⟩⟩, hQ, hle, hmul⟩
  · rintro ⟨⟨⟨⟨hq₂_2, hq₂_m⟩, hq₂_pr⟩, ⟨⟨hq₃_2, hq₃_m⟩, hq₃_pr⟩⟩, hQ, hle, hmul⟩
    exact ⟨⟨⟨⟨hq₂_2, hq₂_m.trans hm⟩, hq₂_pr⟩, ⟨⟨hq₃_2, hq₃_m.trans hm⟩, hq₃_pr⟩⟩, hQ, hle, hmul⟩

private lemma primeBoundedConvDiscrepancy_congr_p52
    {Q_lo Q_hi L_lo L_hi d : ℕ} {β₁ β₂ : ℕ → ℝ}
    (hβ : ∀ m ∈ Finset.Ioc L_lo L_hi, β₁ m = β₂ m) :
    primeBoundedConvDiscrepancy Q_lo Q_hi L_lo L_hi β₁ d =
      primeBoundedConvDiscrepancy Q_lo Q_hi L_lo L_hi β₂ d := by
  unfold primeBoundedConvDiscrepancy primeBoundedConvMainTerm
  congr 1
  · refine Finset.sum_congr rfl fun m hm => ?_
    rw [hβ m hm]
  · congr 2
    refine Finset.sum_congr rfl fun m hm => ?_
    exact hβ m (Finset.mem_filter.mp hm).1

/-- **Concrete Prime-by-Ordered-Semiprime Bilinear Convolution Bombieri–Vinogradov Hypothesis
(`MotohashiPrimeSemiprimeConvolutionBV`, Addressing Early Draft Feedback #28, Risk 3 &
Suggestion 3)**:
Restricts `MotohashiPrimeBoundedConvolutionBV` strictly to the fixed ordered-semiprime indicator
`orderedSemiprimeIndicator Q_hi` (completely removing quantification/uniformity over arbitrary
`[0, 1]`-valued sequences `β : ℕ → ℝ`). -/
def MotohashiPrimeSemiprimeConvolutionBV (A : ℕ) (C_conv : ℝ) : Prop :=
  ∀ (Q_lo Q_hi L_lo L_hi D_max : ℕ),
    let X : ℕ := Q_hi * L_hi
    2 ≤ X →
    (X : ℝ) ^ (1 / 5 : ℝ) ≤ (Q_lo : ℝ) →
    (X : ℝ) ^ (1 / 4 : ℝ) ≤ (Q_hi : ℝ) →
    (Q_hi : ℝ) ≤ (X : ℝ) ^ (3 / 4 : ℝ) →
    (X : ℝ) ^ (1 / 4 : ℝ) ≤ (L_hi : ℝ) →
    (L_hi : ℝ) ≤ (X : ℝ) ^ (3 / 4 : ℝ) →
    (D_max : ℝ) ≤ (X : ℝ) ^ (49 / 100 : ℝ) →
    (∑ d ∈ (Finset.Icc 1 D_max).filter (fun d => d % 2 = 1),
      |primeBoundedConvDiscrepancy Q_lo Q_hi L_lo L_hi (orderedSemiprimeIndicator Q_hi) d|) ≤
      C_conv * (((X : ℝ)) / (1 + Real.log ((X : ℝ))) ^ A)

/-- The general `[0, 1]`-bounded hypothesis `MotohashiPrimeBoundedConvolutionBV A C_conv` implies
its concrete ordered-semiprime specialization `MotohashiPrimeSemiprimeConvolutionBV A C_conv`. -/
theorem MotohashiPrimeBoundedConvolutionBV.toSemiprime {A : ℕ} {C_conv : ℝ}
    (h : MotohashiPrimeBoundedConvolutionBV A C_conv) :
    MotohashiPrimeSemiprimeConvolutionBV A C_conv :=
  fun Q_lo Q_hi L_lo L_hi D_max hX2 hQlo hQ_lo hQ_hi hL_lo hL_hi hD =>
    h Q_lo Q_hi L_lo L_hi D_max (orderedSemiprimeIndicator Q_hi)
      hX2 hQlo hQ_lo hQ_hi hL_lo hL_hi
      (fun m _ => orderedSemiprimeIndicator_bounds Q_hi m) hD

/-- **Cauchy–Schwarz Switched-Triprime Top-Band Transfer Under Concrete Semiprime Convolution BV**:
Derives the `selbergTriprimeLambda` exponent-42 top-band discrepancy bound directly from
`MotohashiPrimeSemiprimeConvolutionBV 116 C_conv` (with zero quantification over general `β`). -/
theorem eventually_triprimeTopBandBoxes_selbergPolylog42_of_motohashiSemiprimeConvolutionBV
    {C_conv : ℝ} (hCconv : 0 ≤ C_conv)
    (hmoto : MotohashiPrimeSemiprimeConvolutionBV 116 C_conv) :
    ∀ᶠ N : ℕ in Filter.atTop,
      let z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
      let R_sw := ⌊(N : ℝ) ^ (2425 / 10000 : ℝ)⌋₊
      let D_sw := ⌊(N : ℝ) ^ (485 / 1000 : ℝ)⌋₊
      ∀ b ∈ triprimeTopBandBoxes z z N,
        (∑ d ∈ Finset.Icc 1 D_sw,
          |selbergTriprimeLambda R_sw d * triprimeShortPrimeDiscrepancy z N b d|) ≤
          maynardIIBoxPolylogBound (2 * Real.sqrt C_conv) 42 N b := by
  have hev_top := eventually_triprimeTopBandBoxes_localScale_maynardII_doubleFactorable
    (θ_switch := 54 / 100) (ε_loc := 1 / 1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hr27 : Tendsto (fun N : ℕ => (N : ℝ) ^ (27 / 100 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 27 / 100)).comp tendsto_natCast_atTop_atTop
  have hr7 : Tendsto (fun N : ℕ => (N : ℝ) ^ (7 / 100 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 7 / 100)).comp tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_ge_atTop 16, hev_top,
    hr27.eventually_ge_atTop 8, hr7.eventually_ge_atTop 8]
    with N hN16 htop hr27_8 hr7_8
  dsimp only
  set z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
  set R_sw := ⌊(N : ℝ) ^ (2425 / 10000 : ℝ)⌋₊
  set D_sw := ⌊(N : ℝ) ^ (485 / 1000 : ℝ)⌋₊
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hR1 : 1 ≤ R_sw :=
    Nat.le_floor (by
      exact_mod_cast Real.one_le_rpow (Nat.one_le_cast.mpr (by omega : 1 ≤ N))
        (by norm_num : (0 : ℝ) ≤ 2425 / 10000))
  have hD1 : 1 ≤ D_sw :=
    Nat.le_floor (by
      exact_mod_cast Real.one_le_rpow (Nat.one_le_cast.mpr (by omega : 1 ≤ N))
        (by norm_num : (0 : ℝ) ≤ 485 / 1000))
  intro b hb
  rcases htop b hb with ⟨hxb_lo, hxb_hi, hν_lo, hν_hi, _, _⟩
  set X_nat : ℕ := triQ₂ N b * triL₂ N b
  set x_b : ℝ := (X_nat : ℝ)
  have hxb_gt1 : (1 : ℝ) < x_b := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) ^ (99 / 100 : ℝ) :=
      Real.one_le_rpow (Nat.one_le_cast.mpr (by omega)) (by norm_num)
    exact lt_of_le_of_lt h1 hxb_lo
  have hxb_pos : (0 : ℝ) < x_b := by linarith only [hxb_gt1]
  have hX2 : 2 ≤ X_nat := by
    have h16 : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN16
    have hr99_ge : (2 : ℝ) ≤ (N : ℝ) ^ (99 / 100 : ℝ) := by
      calc (2 : ℝ) ≤ (16 : ℝ) ^ (1 / 4 : ℝ) := by
            have : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
            rw [this, ← Real.rpow_natCast 2 4, ← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ (N : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by norm_num) h16 (by norm_num)
        _ ≤ (N : ℝ) ^ (99 / 100 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have h2r : (2 : ℝ) < (X_nat : ℝ) := lt_of_le_of_lt hr99_ge hxb_lo
    exact_mod_cast h2r.le
  have hlogxb_pos : 0 < Real.log x_b := Real.log_pos hxb_gt1
  have hz_le_Q₂ : z ≤ triQ₂ N b := (Finset.mem_filter.mp hb).2.1
  have hz8 : 8 ≤ z := Nat.le_floor hr27_8
  have hQ₂_pos : (0 : ℝ) < (triQ₂ N b : ℝ) := Nat.cast_pos.mpr (by omega)
  have hQ₂_exp : (triQ₂ N b : ℝ) = x_b ^ (Real.log (triQ₂ N b : ℝ) / Real.log x_b) := by
    rw [Real.rpow_def_of_pos hxb_pos, mul_div_cancel₀ _ hlogxb_pos.ne', Real.exp_log hQ₂_pos]
  have hQ₂_lo : x_b ^ (1 / 4 : ℝ) ≤ (triQ₂ N b : ℝ) := by
    rw [hQ₂_exp]; exact Real.rpow_le_rpow_of_exponent_le hxb_gt1.le (by linarith only [hν_lo])
  have hQ₂_hi : (triQ₂ N b : ℝ) ≤ x_b ^ (3 / 4 : ℝ) := by
    rw [hQ₂_exp]; exact Real.rpow_le_rpow_of_exponent_le hxb_gt1.le (by linarith only [hν_hi])
  have hxb_mul : (triQ₂ N b : ℝ) * (triL₂ N b : ℝ) = x_b := by
    dsimp [x_b, X_nat]; push_cast; rfl
  have hL₂_lo : x_b ^ (1 / 4 : ℝ) ≤ (triL₂ N b : ℝ) := by
    have hsp : x_b = x_b ^ (3 / 4 : ℝ) * x_b ^ (1 / 4 : ℝ) := by
      conv_lhs => rw [← Real.rpow_one x_b]
      rw [← Real.rpow_add hxb_pos]; congr 1; norm_num
    have hmul_le : (triQ₂ N b : ℝ) * x_b ^ (1 / 4 : ℝ) ≤ (triQ₂ N b : ℝ) * (triL₂ N b : ℝ) := by
      calc (triQ₂ N b : ℝ) * x_b ^ (1 / 4 : ℝ)
          ≤ x_b ^ (3 / 4 : ℝ) * x_b ^ (1 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_right hQ₂_hi (Real.rpow_nonneg hxb_pos.le (1 / 4 : ℝ))
        _ = x_b := hsp.symm
        _ = (triQ₂ N b : ℝ) * (triL₂ N b : ℝ) := hxb_mul.symm
    exact le_of_mul_le_mul_left hmul_le hQ₂_pos
  have hL₂_hi : (triL₂ N b : ℝ) ≤ x_b ^ (3 / 4 : ℝ) := by
    have hsp : x_b = x_b ^ (1 / 4 : ℝ) * x_b ^ (3 / 4 : ℝ) := by
      conv_lhs => rw [← Real.rpow_one x_b]
      rw [← Real.rpow_add hxb_pos]; congr 1; norm_num
    have hmul_le : (triQ₂ N b : ℝ) * (triL₂ N b : ℝ) ≤ (triQ₂ N b : ℝ) * x_b ^ (3 / 4 : ℝ) := by
      calc (triQ₂ N b : ℝ) * (triL₂ N b : ℝ)
          = x_b := hxb_mul
        _ = x_b ^ (1 / 4 : ℝ) * x_b ^ (3 / 4 : ℝ) := hsp
        _ ≤ (triQ₂ N b : ℝ) * x_b ^ (3 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_right hQ₂_lo (Real.rpow_nonneg hxb_pos.le (3 / 4 : ℝ))
    exact le_of_mul_le_mul_left hmul_le hQ₂_pos
  have hQlo_lo : x_b ^ (1 / 5 : ℝ) ≤ (triprimeShortPrimeLo z N b : ℝ) := by
    have hzm1_le : ((z - 1 : ℕ) : ℝ) ≤ (triprimeShortPrimeLo z N b : ℝ) :=
      Nat.cast_le.mpr (le_max_left _ _)
    have hzm1_ge : (1 / 4 : ℝ) * (N : ℝ) ^ (27 / 100 : ℝ) ≤ ((z - 1 : ℕ) : ℝ) := by
      have hfl := Nat.lt_floor_add_one ((N : ℝ) ^ (27 / 100 : ℝ))
      have hz1 : 1 ≤ z := by omega
      have hcast : ((z - 1 : ℕ) : ℝ) = (z : ℝ) - 1 := by
        rw [Nat.cast_sub hz1, Nat.cast_one]
      rw [hcast]; dsimp [z] at hfl ⊢; linarith only [hfl, hr27_8]
    have hxb_2N : x_b ≤ 2 * (N : ℝ) := by
      have h16 : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN16
      linarith only [hxb_hi, h16]
    have hxb15_le : x_b ^ (1 / 5 : ℝ) ≤ 2 * (N : ℝ) ^ (1 / 5 : ℝ) := by
      calc x_b ^ (1 / 5 : ℝ)
          ≤ (2 * (N : ℝ)) ^ (1 / 5 : ℝ) := Real.rpow_le_rpow hxb_pos.le hxb_2N (by norm_num)
        _ = (2 : ℝ) ^ (1 / 5 : ℝ) * (N : ℝ) ^ (1 / 5 : ℝ) :=
            Real.mul_rpow (by norm_num) hN_pos.le
        _ ≤ 2 * (N : ℝ) ^ (1 / 5 : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hN_pos.le _)
            calc (2 : ℝ) ^ (1 / 5 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 2 := Real.rpow_one 2
    have hsp27 : (N : ℝ) ^ (27 / 100 : ℝ) = (N : ℝ) ^ (7 / 100 : ℝ) * (N : ℝ) ^ (1 / 5 : ℝ) := by
      rw [← Real.rpow_add hN_pos]; congr 1; norm_num
    have hgap : 2 * (N : ℝ) ^ (1 / 5 : ℝ) ≤ (1 / 4 : ℝ) * (N : ℝ) ^ (27 / 100 : ℝ) := by
      rw [hsp27]; nlinarith [hr7_8, Real.rpow_nonneg hN_pos.le (1 / 5 : ℝ)]
    exact ((hxb15_le.trans hgap).trans hzm1_ge).trans hzm1_le
  have hDmax_le : (D_sw : ℝ) ≤ x_b ^ (49 / 100 : ℝ) :=
    triprimeTopBandBoxes_localScale_subBV49 (by omega : 1 ≤ N)
      (le_refl (485 / 1000 : ℝ)) hb le_rfl
  have hD_le_xb : (D_sw : ℝ) ≤ x_b := by
    calc (D_sw : ℝ) ≤ x_b ^ (49 / 100 : ℝ) := hDmax_le
      _ ≤ x_b ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hxb_gt1.le (by norm_num)
      _ = x_b := Real.rpow_one x_b
  have hD_le_Xnat : D_sw ≤ X_nat := Nat.cast_le.mp hD_le_xb
  -- On every `b ∈ triprimeTopBandBoxes z z N`, `triL₂ N b ≤ N + 2`, so `triprimeUpperSemiprimeCoeff`
  -- agrees identically on `(triL₁ N b, triL₂ N b]` with `orderedSemiprimeIndicator (triQ₂ N b)`:
  have hL₂_le_Np2 : triL₂ N b ≤ N + 2 := by
    have hb_dec : b ∈ triprimeDecoupledBoxes z N :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1
    have hprod_le : triL₂ N b * triQ₂ N b ≤ N + 2 :=
      (Finset.mem_filter.mp hb_dec).2.2
    exact (Nat.le_mul_of_pos_right _ (by omega : 0 < triQ₂ N b)).trans hprod_le
  have hmoto_b :
      (∑ d ∈ (Finset.Icc 1 D_sw).filter (fun d => d % 2 = 1),
        |triprimeShortPrimeDiscrepancy z N b d|) ≤
        C_conv * (x_b / (1 + Real.log x_b) ^ 116) := by
    have happ := hmoto
      (triprimeShortPrimeLo z N b) (triQ₂ N b) (triL₁ N b) (triL₂ N b) D_sw
      hX2 hQlo_lo hQ₂_lo hQ₂_hi hL₂_lo hL₂_hi hDmax_le
    have hdisc_eq : ∀ d : ℕ,
        triprimeShortPrimeDiscrepancy z N b d =
          primeBoundedConvDiscrepancy
            (triprimeShortPrimeLo z N b) (triQ₂ N b) (triL₁ N b) (triL₂ N b)
            (orderedSemiprimeIndicator (triQ₂ N b)) d := fun d => by
      rw [triprimeShortPrimeDiscrepancy_eq_primeBoundedConvDiscrepancy]
      exact primeBoundedConvDiscrepancy_congr_p52 fun m hm =>
        triprimeUpperSemiprimeCoeff_eq_orderedSemiprimeIndicator
          ((Finset.mem_Ioc.mp hm).2.trans hL₂_le_Np2)
    simpa only [hdisc_eq] using happ
  let S_odd := (Finset.Icc 1 D_sw).filter (fun d => d % 2 = 1)
  have hodd_restrict :
      (∑ d ∈ Finset.Icc 1 D_sw,
        |selbergTriprimeLambda R_sw d * triprimeShortPrimeDiscrepancy z N b d|) ≤
      ∑ d ∈ S_odd,
        ((d.divisors.card : ℝ) ^ 2) * |triprimeShortPrimeDiscrepancy z N b d| := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 D_sw) (fun d => d % 2 = 1)]
    have heven :
        (∑ d ∈ (Finset.Icc 1 D_sw).filter (fun d => ¬ d % 2 = 1),
          |selbergTriprimeLambda R_sw d * triprimeShortPrimeDiscrepancy z N b d|) = 0 := by
      refine Finset.sum_eq_zero fun d hd => ?_
      have hnot_odd : ¬ d % 2 = 1 := (Finset.mem_filter.mp hd).2
      have hlam0 : selbergTriprimeLambda R_sw d = 0 := by
        by_contra hne
        exact hnot_odd (selbergTriprimeLambda_support_props hne).2.2.1
      simp [hlam0]
    rw [heven, add_zero]
    refine Finset.sum_le_sum fun d _ => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right
      (abs_selbergTriprimeLambda_le_divisors_card_sq hR1 d) (abs_nonneg _)
  have hcs_sq :
      (∑ d ∈ S_odd,
        ((d.divisors.card : ℝ) ^ 2) * |triprimeShortPrimeDiscrepancy z N b d|) ^ 2 ≤
      (∑ d ∈ S_odd,
        ((d.divisors.card : ℝ) ^ 4) * |triprimeShortPrimeDiscrepancy z N b d|) *
      (∑ d ∈ S_odd, |triprimeShortPrimeDiscrepancy z N b d|) := by
    have hrw :
        (∑ d ∈ S_odd,
          ((d.divisors.card : ℝ) ^ 2) * |triprimeShortPrimeDiscrepancy z N b d|) =
        ∑ d ∈ S_odd,
          (((d.divisors.card : ℝ) ^ 2) * Real.sqrt |triprimeShortPrimeDiscrepancy z N b d|) *
            Real.sqrt |triprimeShortPrimeDiscrepancy z N b d| := by
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [mul_assoc, Real.mul_self_sqrt (abs_nonneg _)]
    rw [hrw]
    refine (Finset.sum_mul_sq_le_sq_mul_sq S_odd _ _).trans ?_
    apply le_of_eq
    congr 1
    · refine Finset.sum_congr rfl fun d _ => ?_
      rw [mul_pow, Real.sq_sqrt (abs_nonneg _), ← pow_mul]
    · refine Finset.sum_congr rfl fun d _ => ?_
      exact Real.sq_sqrt (abs_nonneg _)
  have htriv_sum :
      (∑ d ∈ S_odd,
        ((d.divisors.card : ℝ) ^ 4) * |triprimeShortPrimeDiscrepancy z N b d|) ≤
      4 * x_b * (1 + Real.log x_b) ^ 32 := by
    have hpt :
        ∀ d ∈ S_odd,
          ((d.divisors.card : ℝ) ^ 4) * |triprimeShortPrimeDiscrepancy z N b d| ≤
          4 * x_b * (((d.divisors.card : ℝ) ^ 5) / (d : ℝ)) := by
      intro d hd
      rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1 with ⟨hd1, hdD⟩
      have h1 := abs_triprimeShortPrimeDiscrepancy_le_four_mul_divisors_card
        (z := z) (N := N) (b := b) hd1 (hdD.trans hD_le_Xnat)
      calc ((d.divisors.card : ℝ) ^ 4) * |triprimeShortPrimeDiscrepancy z N b d|
          ≤ ((d.divisors.card : ℝ) ^ 4) *
              (4 * (d.divisors.card : ℝ) * x_b / (d : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 (pow_nonneg (Nat.cast_nonneg _) 4)
        _ = 4 * x_b * (((d.divisors.card : ℝ) ^ 5) / (d : ℝ)) := by ring
    have hlogD_le : 1 + Real.log (D_sw : ℝ) ≤ 1 + Real.log x_b := by
      have hD_pos : (0 : ℝ) < (D_sw : ℝ) := Nat.cast_pos.mpr hD1
      linarith [Real.log_le_log hD_pos hD_le_xb]
    have hlogD_nn : 0 ≤ 1 + Real.log (D_sw : ℝ) := by
      have : (1 : ℝ) ≤ (D_sw : ℝ) := Nat.one_le_cast.mpr hD1
      linarith [Real.log_nonneg this]
    have h4xb_nn : 0 ≤ 4 * x_b := mul_nonneg (by norm_num) hxb_pos.le
    calc (∑ d ∈ S_odd,
            ((d.divisors.card : ℝ) ^ 4) * |triprimeShortPrimeDiscrepancy z N b d|)
        ≤ ∑ d ∈ S_odd, 4 * x_b * (((d.divisors.card : ℝ) ^ 5) / (d : ℝ)) :=
          Finset.sum_le_sum hpt
      _ ≤ ∑ d ∈ Finset.Icc 1 D_sw, 4 * x_b * (((d.divisors.card : ℝ) ^ 5) / (d : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun d _ _ => mul_nonneg h4xb_nn
              (div_nonneg (pow_nonneg (Nat.cast_nonneg _) 5) (Nat.cast_nonneg _))
      _ = 4 * x_b * ∑ d ∈ Finset.Icc 1 D_sw, ((d.divisors.card : ℝ) ^ 5) / (d : ℝ) := by
          rw [← Finset.mul_sum]
      _ ≤ 4 * x_b * (1 + Real.log (D_sw : ℝ)) ^ (2 ^ 5) :=
          mul_le_mul_of_nonneg_left (sum_Icc_divisors_card_pow_div_self_le 5 hD1) h4xb_nn
      _ ≤ 4 * x_b * (1 + Real.log x_b) ^ 32 :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hlogD_nn hlogD_le 32) h4xb_nn
  have h1L_pos : 0 < 1 + Real.log x_b := by linarith
  have hsq_bound :
      (∑ d ∈ S_odd,
        ((d.divisors.card : ℝ) ^ 2) * |triprimeShortPrimeDiscrepancy z N b d|) ^ 2 ≤
      (maynardIIBoxPolylogBound (2 * Real.sqrt C_conv) 42 N b) ^ 2 := by
    have hprod_le :
        (∑ d ∈ S_odd,
          ((d.divisors.card : ℝ) ^ 4) * |triprimeShortPrimeDiscrepancy z N b d|) *
        (∑ d ∈ S_odd, |triprimeShortPrimeDiscrepancy z N b d|) ≤
        (4 * x_b * (1 + Real.log x_b) ^ 32) *
          (C_conv * (x_b / (1 + Real.log x_b) ^ 116)) :=
      mul_le_mul htriv_sum hmoto_b
        (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (mul_nonneg (mul_nonneg (by norm_num) hxb_pos.le) (pow_nonneg h1L_pos.le 32))
    have htarget_eq :
        (4 * x_b * (1 + Real.log x_b) ^ 32) *
          (C_conv * (x_b / (1 + Real.log x_b) ^ 116)) =
        (maynardIIBoxPolylogBound (2 * Real.sqrt C_conv) 42 N b) ^ 2 := by
      unfold maynardIIBoxPolylogBound
      change (4 * x_b * (1 + Real.log x_b) ^ 32) *
          (C_conv * (x_b / (1 + Real.log x_b) ^ 116)) =
        (2 * Real.sqrt C_conv * (x_b / (1 + Real.log x_b) ^ 42)) ^ 2
      rw [mul_pow, mul_pow, Real.sq_sqrt hCconv]
      field_simp [h1L_pos.ne']
      ring
    exact hcs_sq.trans (hprod_le.trans_eq htarget_eq)
  have htarget_nn : 0 ≤ maynardIIBoxPolylogBound (2 * Real.sqrt C_conv) 42 N b := by
    unfold maynardIIBoxPolylogBound
    exact mul_nonneg (by positivity) (div_nonneg hxb_pos.le (pow_nonneg h1L_pos.le 42))
  exact hodd_restrict.trans
    ((sq_le_sq₀
      (Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (abs_nonneg _))
      htarget_nn).mp hsq_bound)

/-- **Upgraded `39 / 200` Sub-BV Master Theorem Replacing Arbitrary-`β`
`MotohashiPrimeBoundedConvolutionBV 116` with Concrete `MotohashiPrimeSemiprimeConvolutionBV 116`
(Addressing Early Draft Feedback #28, Risks 3–4 & Suggestion 3)**:
Requires the `< 1 / 2` bilinear prime-convolution hypothesis **only** on the fixed ordered-semiprime
indicator `orderedSemiprimeIndicator Q_hi` (together with `PascadiTheorem54ConcreteSlabPieceEquidistribution`
and the remaining common-subsequence `∃ᶠ N` hypotheses including `(1 + log N)^21` and `(1 + log N)^11`). -/
theorem twinPrimeConjecture_at_39_200_of_concreteSlabPieceEquidistribution_epsDef_collisionRem_pureGeomBaseDensity_semiprimeMotohashi116_and_quotientVariance
    {C_BV C_ms C_var C_conv ε_P : ℝ}
    (hCBV : 0 ≤ C_BV) (hCms : 0 ≤ C_ms) (hCvar : 0 ≤ C_var) (hCconv : 0 ≤ C_conv)
    (hεP_pos : 0 < ε_P) (hεP_def : ε_P ≤ iwaniecBaseDefectThresholdEpsDef)
    (M_BV : ℕ → ℕ → ℝ)
    (hM_nn : ∀ X d : ℕ, 0 ≤ M_BV X d)
    (hM_ap : ∀ X A d r : ℕ, 1 ≤ d → ∀ K ∈ Finset.Ioc A X,
      |∑ k ∈ apIoc A K d r, (liouvilleSign k : ℝ)| ≤ M_BV X d)
    (hbv49 : ∀ᶠ X : ℕ in Filter.atTop,
      (∑ d ∈ (Finset.Icc 1 X).filter (fun d : ℕ => (d : ℝ) ≤ (X : ℝ) ^ (49 / 100 : ℝ)),
        M_BV X d) ≤ C_BV * (X : ℝ) / (Real.log (X : ℝ)) ^ 4)
    (hpbv49 : Tendsto
      (fun N : ℕ =>
        (∑ d ∈ (Finset.Icc 1 ⌊(N : ℝ) ^ (49 / 100 : ℝ)⌋₊).filter (fun d => d % 2 = 1),
          |pascadiSingleModulusPrimeDiscrepancy ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N d|) /
        twinSieveScale twinPrimeConstantC2 N)
      atTop (𝓝 0))
    (hmoto_semi116 : MotohashiPrimeSemiprimeConvolutionBV 116 C_conv)
    (hconcrete_equidist :
      ∀ (m₀ K_geom : ℕ), 0 < m₀ → 1 ≤ K_geom →
      (1 / 7 : ℝ) ≤ pascadiTheorem54Exp ε_P m₀ →
      pascadiTheorem54Exp ε_P m₀ ≤ (1 / 7 : ℝ) * (1 + ε_P ^ 9) →
      (27 / 100 : ℝ) ≤ pascadiTheorem54Exp ε_P (m₀ + K_geom) →
      pascadiTheorem54Exp ε_P (m₀ + K_geom) ≤ (27 / 100 : ℝ) * (1 + ε_P ^ 9) →
      PascadiTheorem54ConcreteSlabPieceEquidistribution ε_P m₀ K_geom)
    (hregime :
      ∀ (m₀ K_geom : ℕ), 0 < m₀ → 1 ≤ K_geom →
      (1 / 7 : ℝ) ≤ pascadiTheorem54Exp ε_P m₀ →
      pascadiTheorem54Exp ε_P m₀ ≤ (1 / 7 : ℝ) * (1 + ε_P ^ 9) →
      (27 / 100 : ℝ) ≤ pascadiTheorem54Exp ε_P (m₀ + K_geom) →
      pascadiTheorem54Exp ε_P (m₀ + K_geom) ≤ (27 / 100 : ℝ) * (1 + ε_P ^ 9) →
      ∃ E_iwaniec_main : ℕ → ℝ,
        Tendsto (fun N : ℕ => |E_iwaniec_main N| / twinSieveScale twinPrimeConstantC2 N)
          atTop (𝓝 0) ∧
        ∃ᶠ N : ℕ in atTop,
          let z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
          let E₀ := R_scale (39 / 200) N
          let G := iwaniecGeomSlabEndpoint ε_P N
          let M_top := m₀ + K_geom
          let P := fun j => G (m₀ + j)
          let D_pre := iwaniecPreSieveLevel ε_P N
          let D₀ := pascadiBaseLevel ε_P N
          let D_col := pascadiGeomCollarLevel ε_P m₀ N
          let S_even := iwaniecPureGeomParityTotientSum 0 G M_top m₀ (D₀ / D_pre)
          let S_odd := iwaniecPureGeomParityTotientSum 1 G M_top m₀ (D₀ / D_pre)
          ((iwaniecPreSievedDiscreteBuchstabDensity ε_P m₀ K_geom -
              (39999 / 40000 : ℝ) * iwaniecFixedEpsAllowance ε_P) *
            twinSieveScale twinPrimeConstantC2 N - E_iwaniec_main N) ≤
            (oddEulerTotientProd (G 0) * (S_even - S_odd) * pascadiPrimeWindowCount z N -
              ∑ j ∈ Finset.range K_geom,
                ∑ p₁ ∈ (Finset.Ico (P j) (P (j + 1))).filter Nat.Prime,
                  ∑ c ∈ pascadiQuotientSupport (D_col j) p₁,
                    iwaniecSlabUniformCollarProductWeight G M_top (P j) (P (j + 1)) D_pre (D_col j)
                      (p₁ * c) * pascadiTotientMainTerm z N (p₁ * c)) ∧
          (|pascadiFlatSignedDiscrepancy D₀ z N
              (iwaniecBaseCollisionPiece G M_top m₀ D_pre D₀)| +
            ∑ j ∈ Finset.range K_geom,
              |pascadiFlatSignedDiscrepancy (D_col j) z N
                (iwaniecSlabUniformCollarCollisionPiece G M_top (P j) (P (j + 1)) D_pre (D_col j))|) ≤
            (1 / 4000 : ℝ) * twinSieveScale twinPrimeConstantC2 N ∧
          weightedLongInnerTwoPointSqSum39_200 z E₀ N ≤
            C_ms * (N : ℝ) / (1 + Real.log (N : ℝ)) ^ 21 ∧
          (∀ k ∈ Finset.range (bilinearR12NumDyadicBlocks z E₀ N),
            bilinearR12DyadicQuotientNormalizedPrimeVariance twinPrimeConstantC2 z E₀ z N k ≤
              C_var * (N : ℝ) ^ 2 /
                ((((2 ^ k * E₀ : ℕ) : ℝ)) * (1 + Real.log (N : ℝ)) ^ 11)) ∧
          -(1 / 1000 : ℝ) * twinSieveScale twinPrimeConstantC2 N ≤
            centeredRegimeIZeroSliceDiscrepancy twinPrimeConstantC2 z E₀ z N) :
    TwinPrimeConjecture := by
  have hεP_hi : ε_P ≤ 1 / 5000 := hεP_def.trans iwaniecBaseDefectThresholdEpsDef_spec.2.1
  rcases exists_pascadiTheorem54_geometric_collar_indices hεP_pos
    (hεP_hi.trans (by norm_num : (1 / 5000 : ℝ) ≤ 1 / 100)) with
    ⟨m₀, K_geom, hm₀_pos, hK, hm₀_lo, hm₀_hi, hK_lo, hK_hi⟩
  rcases hconcrete_equidist m₀ K_geom hm₀_pos hK hm₀_lo hm₀_hi hK_lo hK_hi with
    ⟨heq_base, heq_col⟩
  rcases hregime m₀ K_geom hm₀_pos hK hm₀_lo hm₀_hi hK_lo hK_hi with
    ⟨E_iwaniec_main, hoW_main, hfreq⟩
  have hC₂ : 0 < twinPrimeConstantC2 := twinPrimeConstantC2_pos
  let Dfn : ℕ → ℕ := fun N => ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
  have hr27 : Tendsto (fun N : ℕ => (N : ℝ) ^ (27 / 100 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 27 / 100)).comp tendsto_natCast_atTop_atTop
  have hr_gap_R : Tendsto (fun N : ℕ => (N : ℝ) ^ (275 / 10000 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 275 / 10000)).comp tendsto_natCast_atTop_atTop
  have hnet_pos := iwaniecPreSievedSubBV484NetBudget_gt_pos
    hK hεP_pos hεP_hi hm₀_lo hm₀_hi hK_lo hK_hi
  have hev_valid := eventually_iwaniecGeomSlab_and_preSieve_levels_valid
    hK hεP_pos hεP_hi hm₀_lo hm₀_hi hK_lo hK_hi
  have hev_decomp := eventually_iwaniecSlabUniform_flatDecomp_subBV49_and_tripleConvolutions
    hK hεP_pos hεP_hi hm₀_lo hm₀_hi hK_lo hK_hi
  have hev_defect := iwaniecBaseDefectThresholdEpsDef_spec.2.2
    hK hεP_pos hεP_def hm₀_lo hm₀_hi hK_lo hK_hi
  have hoW_large_base :
      Tendsto
        (fun N : ℕ =>
          ∑ S ∈ largeBaseSlabSets ε_P m₀,
            |pascadiFlatSignedDiscrepancy (pascadiBaseLevel ε_P N)
              ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N
              (iwaniecBaseSlabPiece (iwaniecGeomSlabEndpoint ε_P N) (m₀ + K_geom) m₀
                (iwaniecPreSieveLevel ε_P N) (pascadiBaseLevel ε_P N) S)| /
            twinSieveScale twinPrimeConstantC2 N)
        atTop (𝓝 0) := by
    have hpiece : ∀ S ∈ largeBaseSlabSets ε_P m₀,
        Tendsto
          (fun N : ℕ =>
            |pascadiFlatSignedDiscrepancy (pascadiBaseLevel ε_P N)
              ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N
              (iwaniecBaseSlabPiece (iwaniecGeomSlabEndpoint ε_P N) (m₀ + K_geom) m₀
                (iwaniecPreSieveLevel ε_P N) (pascadiBaseLevel ε_P N) S)| /
            twinSieveScale twinPrimeConstantC2 N)
          atTop (𝓝 0) := by
      intro S hS
      refine (heq_base S hS).congr' ?_
      filter_upwards [hev_valid, hev_decomp] with N
        ⟨_, hG_mono, hDpre_1, hG0_sq, _, _, hD0_1, hD0_div_1, hGm0_sq, _⟩ hdec
      rw [pascadiFlatSignedDiscrepancy_eq_untruncated _ _ hdec.1
        (fun q hq => iwaniecBaseSlabPiece_eq_zero_of_gt S hG_mono (by omega)
          hD0_1 hDpre_1 hG0_sq hD0_div_1 hGm0_sq hq)]
    simpa using tendsto_finsetSum (largeBaseSlabSets ε_P m₀) hpiece
  have hoW_collars :
      Tendsto
        (fun N : ℕ =>
          ∑ j ∈ Finset.range K_geom,
            ∑ S ∈ (Finset.range (m₀ + j)).powerset,
              |pascadiFlatSignedDiscrepancy (pascadiGeomCollarLevel ε_P m₀ N j)
                ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N
                (iwaniecSlabUniformCollarSlabPiece (iwaniecGeomSlabEndpoint ε_P N)
                  (m₀ + K_geom) m₀ j (iwaniecPreSieveLevel ε_P N)
                  (pascadiGeomCollarLevel ε_P m₀ N j) S)| /
              twinSieveScale twinPrimeConstantC2 N)
        atTop (𝓝 0) := by
    have hinner : ∀ j ∈ Finset.range K_geom,
        Tendsto
          (fun N : ℕ =>
            ∑ S ∈ (Finset.range (m₀ + j)).powerset,
              |pascadiFlatSignedDiscrepancy (pascadiGeomCollarLevel ε_P m₀ N j)
                ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N
                (iwaniecSlabUniformCollarSlabPiece (iwaniecGeomSlabEndpoint ε_P N)
                  (m₀ + K_geom) m₀ j (iwaniecPreSieveLevel ε_P N)
                  (pascadiGeomCollarLevel ε_P m₀ N j) S)| /
              twinSieveScale twinPrimeConstantC2 N)
          atTop (𝓝 0) := fun j hj => by
      have hj_lt : j < K_geom := Finset.mem_range.mp hj
      have hpiece : ∀ S ∈ (Finset.range (m₀ + j)).powerset,
          Tendsto
            (fun N : ℕ =>
              |pascadiFlatSignedDiscrepancy (pascadiGeomCollarLevel ε_P m₀ N j)
                ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N
                (iwaniecSlabUniformCollarSlabPiece (iwaniecGeomSlabEndpoint ε_P N)
                  (m₀ + K_geom) m₀ j (iwaniecPreSieveLevel ε_P N)
                  (pascadiGeomCollarLevel ε_P m₀ N j) S)| /
              twinSieveScale twinPrimeConstantC2 N)
            atTop (𝓝 0) := by
        intro S hS
        refine (heq_col j hj S hS).congr' ?_
        filter_upwards [hev_valid, hev_decomp] with N
          ⟨_, hG_mono, hDpre_1, hG0_sq, _, _, _, _, _, hcol_lvl⟩ hdec
        rw [pascadiFlatSignedDiscrepancy_eq_untruncated _ _ (hdec.2.1 j hj).1
          (fun q hq => iwaniecSlabUniformCollarSlabPiece_eq_zero_of_gt S hG_mono (by omega)
            (hcol_lvl j hj).1 hDpre_1 hG0_sq hq)]
      simpa using tendsto_finsetSum (Finset.range (m₀ + j)).powerset hpiece
    simpa using tendsto_finsetSum (Finset.range K_geom) hinner
  have hev1 := hoW_main.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2000))
  have hev2_base := hoW_large_base.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4000))
  have hev2_col := hoW_collars.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4000))
  have hev3 := hpbv49.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2000))
  refine twinPrimeConjecture_of_macroScale_quarterRough_liouville
    (β := 27 / 100) (c₀ := 2 / 1000) (C₂ := twinPrimeConstantC2)
    (by norm_num) (by norm_num) hC₂ ?_
  have hev_all : ∀ᶠ N : ℕ in atTop,
      (let z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
       let E₀ := R_scale (39 / 200) N
       let G := iwaniecGeomSlabEndpoint ε_P N
       let M_top := m₀ + K_geom
       let P := fun j => G (m₀ + j)
       let D_pre := iwaniecPreSieveLevel ε_P N
       let D₀ := pascadiBaseLevel ε_P N
       let D_col := pascadiGeomCollarLevel ε_P m₀ N
       let S_even := iwaniecPureGeomParityTotientSum 0 G M_top m₀ (D₀ / D_pre)
       let S_odd := iwaniecPureGeomParityTotientSum 1 G M_top m₀ (D₀ / D_pre)
       ((iwaniecPreSievedDiscreteBuchstabDensity ε_P m₀ K_geom -
           (39999 / 40000 : ℝ) * iwaniecFixedEpsAllowance ε_P) *
         twinSieveScale twinPrimeConstantC2 N - E_iwaniec_main N) ≤
         (oddEulerTotientProd (G 0) * (S_even - S_odd) * pascadiPrimeWindowCount z N -
           ∑ j ∈ Finset.range K_geom,
             ∑ p₁ ∈ (Finset.Ico (P j) (P (j + 1))).filter Nat.Prime,
               ∑ c ∈ pascadiQuotientSupport (D_col j) p₁,
                 iwaniecSlabUniformCollarProductWeight G M_top (P j) (P (j + 1)) D_pre (D_col j)
                   (p₁ * c) * pascadiTotientMainTerm z N (p₁ * c)) ∧
       (|pascadiFlatSignedDiscrepancy D₀ z N
           (iwaniecBaseCollisionPiece G M_top m₀ D_pre D₀)| +
         ∑ j ∈ Finset.range K_geom,
           |pascadiFlatSignedDiscrepancy (D_col j) z N
             (iwaniecSlabUniformCollarCollisionPiece G M_top (P j) (P (j + 1)) D_pre (D_col j))|) ≤
         (1 / 4000 : ℝ) * twinSieveScale twinPrimeConstantC2 N ∧
       weightedLongInnerTwoPointSqSum39_200 z E₀ N ≤
         C_ms * (N : ℝ) / (1 + Real.log (N : ℝ)) ^ 21 ∧
       (∀ k ∈ Finset.range (bilinearR12NumDyadicBlocks z E₀ N),
         bilinearR12DyadicQuotientNormalizedPrimeVariance twinPrimeConstantC2 z E₀ z N k ≤
           C_var * (N : ℝ) ^ 2 /
             ((((2 ^ k * E₀ : ℕ) : ℝ)) * (1 + Real.log (N : ℝ)) ^ 11)) ∧
       -(1 / 1000 : ℝ) * twinSieveScale twinPrimeConstantC2 N ≤
         centeredRegimeIZeroSliceDiscrepancy twinPrimeConstantC2 z E₀ z N) →
      (2 / 1000 : ℝ) * twinSieveScale twinPrimeConstantC2 N ≤
        ((siftedTwinCandidates ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N).card : ℝ) -
          2 * ((siftedTriprimeShifts ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N).card : ℝ) -
          ((∑ p ∈ siftedTwinCandidates ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N,
            liouvilleSign (p + 2) : ℤ) : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 16,
      hev_valid,
      hev_decomp,
      hev_defect,
      (hr27.eventually_ge_atTop (3 : ℕ)).mono fun _ h => Nat.le_floor h,
      hr_gap_R.eventually_ge_atTop 4,
      eventually_selbergTriprimeMainTerm_le_at_twinPrimeConstantC2,
      eventually_triprimeShortPrimeUncovered_card_lt
        (C₂ := twinPrimeConstantC2) (ε₀ := (1 / 4000 : ℝ)) hC₂ (by norm_num),
      eventually_triprimeSubTopBoxes_triples_card_lt
        (C₂ := twinPrimeConstantC2) (ε₀ := (1 / 4000 : ℝ)) hC₂ (by norm_num) Dfn Dfn,
      eventually_triprimeTopBandBoxes_selbergPolylog42_of_motohashiSemiprimeConvolutionBV
        hCconv hmoto_semi116,
      eventually_sum_triprimeTopBandBoxes_maynardIIPolylog_lt_twinSieveScale
        (C₂ := twinPrimeConstantC2) (C_M2 := 2 * Real.sqrt C_conv) (ε₀ := (1 / 2000 : ℝ))
        1 (by norm_num : 41 ≤ 42) hC₂ (by positivity) (by norm_num),
      eventually_dyadicPrimeVariance_two_way_transfer_at_39_200 hC₂,
      eventually_abs_centeredBilinearR12Discrepancy_lt_of_dyadicPrimeVariance
        (C₂ := twinPrimeConstantC2) (C_var := 2 * C_var + 1) (ε₀ := (1 / 4000 : ℝ))
        hC₂ (by positivity) (by norm_num),
      eventually_sum_siftedTwinCandidates_liouville_le_neg_82_div_1000_of_centeredBilinearR12_le
        hC₂ hCBV hCms M_BV hM_nn hM_ap hbv49,
      hev1, hev2_base, hev2_col, hev3]
      with N hN16
        ⟨_, hG_mono, hDpre_1, hG0_sq, hGm0_3, hz_le_PK, hD0_1, hD0_div_1, hGm0_sq, _⟩
        ⟨_, hcol_valid, hbase_flat, hcol_flat, hsmall_bv, _⟩
        hdef_lt hz3 hr_gap_4 hsw_main htri_unc htri_sub hbv_pr hbv_boxes
        hvar_xfer hdyad_imp hliouv_imp ho1 ho2_b ho2_c ho3
    rintro ⟨hiw_pure, hcol_rem, hw2sq, hqvarN, hregI0_lo⟩
    dsimp only at ho1 ho2_b ho2_c ho3 hsw_main hbv_pr hvar_xfer hdyad_imp hliouv_imp hdef_lt
    dsimp only at hiw_pure hcol_rem hw2sq hqvarN hregI0_lo hbase_flat hcol_flat hsmall_bv ⊢
    set z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
    set G := iwaniecGeomSlabEndpoint ε_P N
    set D_pre := iwaniecPreSieveLevel ε_P N
    set D₀ := pascadiBaseLevel ε_P N
    set D_col := pascadiGeomCollarLevel ε_P m₀ N
    set R_sw := ⌊(N : ℝ) ^ (2425 / 10000 : ℝ)⌋₊
    set D_sw := ⌊(N : ℝ) ^ (485 / 1000 : ℝ)⌋₊
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hN1_r : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr (by omega)
    have hW_pos : 0 < twinSieveScale twinPrimeConstantC2 N := by
      unfold twinSieveScale
      have : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
      positivity
    have hiw_main :
        ((iwaniecPreSievedDiscreteBuchstabDensity ε_P m₀ K_geom -
            iwaniecFixedEpsAllowance ε_P) *
          twinSieveScale twinPrimeConstantC2 N - E_iwaniec_main N) ≤
        ((∑ d ∈ pascadiBaseSupport D₀,
            iwaniecBaseLowerWeight G (m₀ + K_geom) (G (m₀ + 0)) D_pre D₀ d *
              pascadiTotientMainTerm z N d) -
          ∑ j ∈ Finset.range K_geom,
            ∑ p₁ ∈ (Finset.Ico (G (m₀ + j)) (G (m₀ + (j + 1)))).filter Nat.Prime,
              ∑ c ∈ pascadiQuotientSupport (D_col j) p₁,
                iwaniecSlabUniformCollarProductWeight G (m₀ + K_geom)
                  (G (m₀ + j)) (G (m₀ + (j + 1))) D_pre (D_col j) (p₁ * c) *
                  pascadiTotientMainTerm z N (p₁ * c)) := by
      have hfac :
          (∑ d ∈ pascadiBaseSupport D₀,
            iwaniecBaseLowerWeight G (m₀ + K_geom) (G (m₀ + 0)) D_pre D₀ d *
              pascadiTotientMainTerm z N d) =
          (∑ d ∈ pascadiBaseSupport D₀,
            iwaniecBaseLowerWeight G (m₀ + K_geom) (G m₀) D_pre D₀ d / (d.totient : ℝ)) *
            pascadiPrimeWindowCount z N := by
        rw [Nat.add_zero, Finset.sum_mul]
        refine Finset.sum_congr rfl fun d _ => ?_
        unfold pascadiTotientMainTerm; ring
      have hdec_def := (sum_iwaniecBaseLowerWeight_div_totient_eq_eulerProd_sub_defect
        (η := (1 : ℝ)) hG_mono (Nat.le_add_right m₀ K_geom) hD0_1 hDpre_1 hG0_sq
        hD0_div_1 hGm0_sq zero_lt_one).1
      rw [hfac, hdec_def, sub_mul]
      linarith only [hiw_pure, hdef_lt]
    have hsieve := siftedTwinCandidates_ge_of_pascadiGeom_iwaniecSlabUniformWeights
      (D := z) (N := N) G hG_mono (by omega : 2 ≤ z) hD0_1 hDpre_1 hG0_sq hD0_div_1
      hGm0_sq hGm0_3 hz_le_PK D_col (fun j hj => (hcol_valid j hj).2)
    dsimp only at hsieve
    have hbase_abs :
        |pascadiBaseSignedDiscrepancy D₀ z N
          (iwaniecBaseLowerWeight G (m₀ + K_geom) (G (m₀ + 0)) D_pre D₀)| ≤
        |pascadiFlatSignedDiscrepancy D₀ z N
          (iwaniecBaseCollisionPiece G (m₀ + K_geom) m₀ D_pre D₀)| +
        (∑ q ∈ (Finset.Icc 1 ⌊(N : ℝ) ^ (49 / 100 : ℝ)⌋₊).filter (fun q => q % 2 = 1),
          |pascadiSingleModulusPrimeDiscrepancy z N q|) +
        ∑ S ∈ largeBaseSlabSets ε_P m₀,
          |pascadiFlatSignedDiscrepancy D₀ z N
            (iwaniecBaseSlabPiece G (m₀ + K_geom) m₀ D_pre D₀ S)| := by
      rw [hbase_flat]
      have h1 := abs_add_le
        (pascadiFlatSignedDiscrepancy D₀ z N
          (iwaniecBaseCollisionPiece G (m₀ + K_geom) m₀ D_pre D₀) +
          ∑ S ∈ smallBaseSlabSets ε_P m₀,
            pascadiFlatSignedDiscrepancy D₀ z N
              (iwaniecBaseSlabPiece G (m₀ + K_geom) m₀ D_pre D₀ S))
        (∑ S ∈ largeBaseSlabSets ε_P m₀,
          pascadiFlatSignedDiscrepancy D₀ z N
            (iwaniecBaseSlabPiece G (m₀ + K_geom) m₀ D_pre D₀ S))
      have h2 := abs_add_le
        (pascadiFlatSignedDiscrepancy D₀ z N
          (iwaniecBaseCollisionPiece G (m₀ + K_geom) m₀ D_pre D₀))
        (∑ S ∈ smallBaseSlabSets ε_P m₀,
          pascadiFlatSignedDiscrepancy D₀ z N
            (iwaniecBaseSlabPiece G (m₀ + K_geom) m₀ D_pre D₀ S))
      have h3 := Finset.abs_sum_le_sum_abs
        (fun S => pascadiFlatSignedDiscrepancy D₀ z N
          (iwaniecBaseSlabPiece G (m₀ + K_geom) m₀ D_pre D₀ S))
        (largeBaseSlabSets ε_P m₀)
      linarith only [h1, h2, h3, hsmall_bv]
    have hcol_abs :
        (∑ j ∈ Finset.range K_geom,
          |pascadiProductSignedIntervalDiscrepancy (D_col j) (G (m₀ + j)) (G (m₀ + (j + 1))) z N
            (iwaniecSlabUniformCollarProductWeight G (m₀ + K_geom)
              (G (m₀ + j)) (G (m₀ + (j + 1))) D_pre (D_col j))|) ≤
        (∑ j ∈ Finset.range K_geom,
          |pascadiFlatSignedDiscrepancy (D_col j) z N
            (iwaniecSlabUniformCollarCollisionPiece G (m₀ + K_geom)
              (G (m₀ + j)) (G (m₀ + (j + 1))) D_pre (D_col j))|) +
        (∑ j ∈ Finset.range K_geom,
          ∑ S ∈ (Finset.range (m₀ + j)).powerset,
            |pascadiFlatSignedDiscrepancy (D_col j) z N
              (iwaniecSlabUniformCollarSlabPiece G (m₀ + K_geom) m₀ j D_pre (D_col j) S)|) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j hj => ?_
      rw [hcol_flat j hj]
      have h1 := abs_add_le
        (pascadiFlatSignedDiscrepancy (D_col j) z N
          (iwaniecSlabUniformCollarCollisionPiece G (m₀ + K_geom)
            (G (m₀ + j)) (G (m₀ + (j + 1))) D_pre (D_col j)))
        (∑ S ∈ (Finset.range (m₀ + j)).powerset,
          pascadiFlatSignedDiscrepancy (D_col j) z N
            (iwaniecSlabUniformCollarSlabPiece G (m₀ + K_geom) m₀ j D_pre (D_col j) S))
      have h2 := Finset.abs_sum_le_sum_abs
        (fun S => pascadiFlatSignedDiscrepancy (D_col j) z N
          (iwaniecSlabUniformCollarSlabPiece G (m₀ + K_geom) m₀ j D_pre (D_col j) S))
        ((Finset.range (m₀ + j)).powerset)
      linarith only [h1, h2]
    have hb_large_base :
        (∑ S ∈ largeBaseSlabSets ε_P m₀,
          |pascadiFlatSignedDiscrepancy D₀ z N
            (iwaniecBaseSlabPiece G (m₀ + K_geom) m₀ D_pre D₀ S)|) ≤
        (1 / 4000 : ℝ) * twinSieveScale twinPrimeConstantC2 N := by
      rw [← Finset.sum_div] at ho2_b
      exact ((div_lt_iff₀ hW_pos).mp ho2_b).le
    have hb_collars :
        (∑ j ∈ Finset.range K_geom,
          ∑ S ∈ (Finset.range (m₀ + j)).powerset,
            |pascadiFlatSignedDiscrepancy (D_col j) z N
              (iwaniecSlabUniformCollarSlabPiece G (m₀ + K_geom) m₀ j D_pre (D_col j) S)|) ≤
        (1 / 4000 : ℝ) * twinSieveScale twinPrimeConstantC2 N := by
      simp_rw [← Finset.sum_div] at ho2_c
      exact ((div_lt_iff₀ hW_pos).mp ho2_c).le
    have hb_sub :
        (∑ q ∈ (Finset.Icc 1 ⌊(N : ℝ) ^ (49 / 100 : ℝ)⌋₊).filter (fun q => q % 2 = 1),
          |pascadiSingleModulusPrimeDiscrepancy z N q|) ≤
          (1 / 2000 : ℝ) * twinSieveScale twinPrimeConstantC2 N :=
      ((div_lt_iff₀ hW_pos).mp ho3).le
    have hR1 : 1 ≤ R_sw :=
      Nat.le_floor (by simpa using Real.one_le_rpow hN1_r (by norm_num : (0 : ℝ) ≤ 2425 / 10000))
    have hDs1 : 1 ≤ D_sw :=
      Nat.le_floor (by simpa using Real.one_le_rpow hN1_r (by norm_num : (0 : ℝ) ≤ 485 / 1000))
    have hRD : R_sw ^ 2 ≤ D_sw := by
      refine Nat.le_floor ?_
      have hflR : (R_sw : ℝ) ≤ (N : ℝ) ^ (2425 / 10000 : ℝ) := Nat.floor_le (by positivity)
      calc ((R_sw ^ 2 : ℕ) : ℝ) = (R_sw : ℝ) ^ 2 := by push_cast; ring
        _ ≤ ((N : ℝ) ^ (2425 / 10000 : ℝ)) ^ (2 : ℕ) :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hflR 2
        _ = (N : ℝ) ^ (485 / 1000 : ℝ) := by
            rw [← Real.rpow_natCast ((N : ℝ) ^ (2425 / 10000 : ℝ)) 2,
              ← Real.rpow_mul hN_pos.le]; congr 1; norm_num
    have hRz : R_sw < z := by
      have hflR : (R_sw : ℝ) ≤ (N : ℝ) ^ (2425 / 10000 : ℝ) := Nat.floor_le (by positivity)
      have hflz := Nat.lt_floor_add_one ((N : ℝ) ^ (27 / 100 : ℝ))
      have hsp : (N : ℝ) ^ (27 / 100 : ℝ) =
          (N : ℝ) ^ (275 / 10000 : ℝ) * (N : ℝ) ^ (2425 / 10000 : ℝ) := by
        rw [← Real.rpow_add hN_pos]; congr 1; norm_num
      have hr_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ (2425 / 10000 : ℝ) :=
        Real.one_le_rpow hN1_r (by norm_num)
      have hgap : (R_sw : ℝ) + 2 ≤ (N : ℝ) ^ (27 / 100 : ℝ) := by
        rw [hsp]
        have hmul4 : 4 * (N : ℝ) ^ (2425 / 10000 : ℝ) ≤
            (N : ℝ) ^ (275 / 10000 : ℝ) * (N : ℝ) ^ (2425 / 10000 : ℝ) :=
          mul_le_mul_of_nonneg_right hr_gap_4 (Real.rpow_nonneg hN_pos.le _)
        linarith only [hflR, hr_ge1, hmul4]
      have hlt_r : (R_sw : ℝ) < (z : ℝ) := by dsimp [z] at hflz ⊢; linarith only [hgap, hflz]
      exact_mod_cast hlt_r
    have hT_dec := siftedTriprimeShifts_card_le_topBandMain_add_discrepancy
      (z := z) (D := z) (N := N) (by omega : 1 ≤ z) hDs1
      (selbergTriprimeLambda R_sw)
      (sum_Icc_selbergTriprimeLambda_nonneg hRD)
      (fun p hp hzp =>
        sum_Icc_selbergTriprimeLambda_ge_one_of_prime_gt hR1 hRD p hp (lt_trans hRz hzp))
    have hsw_rem :
        |(∑ d ∈ Finset.Icc 1 D_sw,
            selbergTriprimeLambda R_sw d *
              ∑ b ∈ triprimeTopBandBoxes z z N, triprimeShortPrimeDiscrepancy z N b d)| ≤
          (1 / 2000 : ℝ) * twinSieveScale twinPrimeConstantC2 N := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hbox_le : ∀ b ∈ triprimeTopBandBoxes z z N,
          |∑ d ∈ Finset.Icc 1 D_sw,
            selbergTriprimeLambda R_sw d * triprimeShortPrimeDiscrepancy z N b d| ≤
          maynardIIBoxPolylogBound (2 * Real.sqrt C_conv) 42 N b :=
        fun b hb => (Finset.abs_sum_le_sum_abs _ _).trans (hbv_pr b hb)
      refine (Finset.sum_le_sum hbox_le).trans ?_
      push_cast at hbv_boxes
      linarith only [hbv_boxes]
    have hT_hi :
        ((siftedTriprimeShifts z z N).card : ℝ) ≤
          (2 / (484 / 1000 : ℝ)) *
            (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) *
            twinSieveScale twinPrimeConstantC2 N +
          (1 / 1000 : ℝ) * twinSieveScale twinPrimeConstantC2 N := by
      have hrem1 := (le_abs_self _).trans hsw_rem
      dsimp [Dfn, z] at htri_sub ⊢
      linarith only [hT_dec, htri_unc, htri_sub, hsw_main, hrem1]
    have hvarN : ∀ k ∈ Finset.range (bilinearR12NumDyadicBlocks z (R_scale (39 / 200) N) N),
        bilinearR12DyadicPrimeVariance twinPrimeConstantC2 z (R_scale (39 / 200) N) z N k ≤
          (2 * C_var + 1) * (N : ℝ) ^ 2 /
            ((((2 ^ k * R_scale (39 / 200) N : ℕ) : ℝ)) * (1 + Real.log (N : ℝ)) ^ 11) :=
      fun k hk => (hvar_xfer k hk).1 C_var (hqvarN k hk)
    have hbilin_hi :
        centeredBilinearR12Discrepancy twinPrimeConstantC2 z (R_scale (39 / 200) N) z N ≤
          (1 / 4000 : ℝ) * twinSieveScale twinPrimeConstantC2 N :=
      (le_abs_self _).trans (hdyad_imp hvarN).le
    have hliouv := hliouv_imp ⟨hw2sq, hbilin_hi, hregI0_lo⟩
    have hb1 : E_iwaniec_main N ≤ (1 / 2000 : ℝ) * twinSieveScale twinPrimeConstantC2 N :=
      (le_abs_self _).trans ((div_lt_iff₀ hW_pos).mp ho1).le
    have hnet_w :
        (11 / 1000 : ℝ) * twinSieveScale twinPrimeConstantC2 N <
          (iwaniecPreSievedDiscreteBuchstabDensity ε_P m₀ K_geom -
              iwaniecFixedEpsAllowance ε_P) * twinSieveScale twinPrimeConstantC2 N -
            4 * ((1 / 1000 : ℝ) * twinSieveScale twinPrimeConstantC2 N) +
            (82 / 1000 : ℝ) * twinSieveScale twinPrimeConstantC2 N -
            2 * ((2 / (484 / 1000 : ℝ)) *
              (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) *
              twinSieveScale twinPrimeConstantC2 N) := by
      have hm := mul_lt_mul_of_pos_right hnet_pos hW_pos
      linarith [hm]
    linarith only [hsieve, hbase_abs, hcol_abs, hb_large_base, hb_collars, hb_sub,
      hcol_rem, hiw_main, hT_hi, hliouv, hb1, hnet_w, hW_pos]
  exact (hfreq.and_eventually hev_all).mono fun N ⟨hcond, himp⟩ => himp hcond

/-- Immediate Section 5.2 prime triple-convolution corollary at `39 / 200` under the concrete
ordered-semiprime convolution hypothesis `MotohashiPrimeSemiprimeConvolutionBV 116 C_conv`. -/
theorem twinPrimeConjecture_at_39_200_of_untruncatedSection52PrimeTripleEquidistribution_epsDef_collisionRem_pureGeomBaseDensity_semiprimeMotohashi116_and_quotientVariance
    {C_BV C_ms C_var C_conv ε_P : ℝ}
    (hCBV : 0 ≤ C_BV) (hCms : 0 ≤ C_ms) (hCvar : 0 ≤ C_var) (hCconv : 0 ≤ C_conv)
    (hεP_pos : 0 < ε_P) (hεP_def : ε_P ≤ iwaniecBaseDefectThresholdEpsDef)
    (M_BV : ℕ → ℕ → ℝ)
    (hM_nn : ∀ X d : ℕ, 0 ≤ M_BV X d)
    (hM_ap : ∀ X A d r : ℕ, 1 ≤ d → ∀ K ∈ Finset.Ioc A X,
      |∑ k ∈ apIoc A K d r, (liouvilleSign k : ℝ)| ≤ M_BV X d)
    (hbv49 : ∀ᶠ X : ℕ in Filter.atTop,
      (∑ d ∈ (Finset.Icc 1 X).filter (fun d : ℕ => (d : ℝ) ≤ (X : ℝ) ^ (49 / 100 : ℝ)),
        M_BV X d) ≤ C_BV * (X : ℝ) / (Real.log (X : ℝ)) ^ 4)
    (hpbv49 : Tendsto
      (fun N : ℕ =>
        (∑ d ∈ (Finset.Icc 1 ⌊(N : ℝ) ^ (49 / 100 : ℝ)⌋₊).filter (fun d => d % 2 = 1),
          |pascadiSingleModulusPrimeDiscrepancy ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N d|) /
        twinSieveScale twinPrimeConstantC2 N)
      atTop (𝓝 0))
    (hmoto_semi116 : MotohashiPrimeSemiprimeConvolutionBV 116 C_conv)
    (hpasc_sec52 : PascadiSection52UntruncatedPrimeTripleEquidistribution (ε_P / 960))
    (hregime :
      ∀ (m₀ K_geom : ℕ), 0 < m₀ → 1 ≤ K_geom →
      (1 / 7 : ℝ) ≤ pascadiTheorem54Exp ε_P m₀ →
      pascadiTheorem54Exp ε_P m₀ ≤ (1 / 7 : ℝ) * (1 + ε_P ^ 9) →
      (27 / 100 : ℝ) ≤ pascadiTheorem54Exp ε_P (m₀ + K_geom) →
      pascadiTheorem54Exp ε_P (m₀ + K_geom) ≤ (27 / 100 : ℝ) * (1 + ε_P ^ 9) →
      ∃ E_iwaniec_main : ℕ → ℝ,
        Tendsto (fun N : ℕ => |E_iwaniec_main N| / twinSieveScale twinPrimeConstantC2 N)
          atTop (𝓝 0) ∧
        ∃ᶠ N : ℕ in atTop,
          let z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
          let E₀ := R_scale (39 / 200) N
          let G := iwaniecGeomSlabEndpoint ε_P N
          let M_top := m₀ + K_geom
          let P := fun j => G (m₀ + j)
          let D_pre := iwaniecPreSieveLevel ε_P N
          let D₀ := pascadiBaseLevel ε_P N
          let D_col := pascadiGeomCollarLevel ε_P m₀ N
          let S_even := iwaniecPureGeomParityTotientSum 0 G M_top m₀ (D₀ / D_pre)
          let S_odd := iwaniecPureGeomParityTotientSum 1 G M_top m₀ (D₀ / D_pre)
          ((iwaniecPreSievedDiscreteBuchstabDensity ε_P m₀ K_geom -
              (39999 / 40000 : ℝ) * iwaniecFixedEpsAllowance ε_P) *
            twinSieveScale twinPrimeConstantC2 N - E_iwaniec_main N) ≤
            (oddEulerTotientProd (G 0) * (S_even - S_odd) * pascadiPrimeWindowCount z N -
              ∑ j ∈ Finset.range K_geom,
                ∑ p₁ ∈ (Finset.Ico (P j) (P (j + 1))).filter Nat.Prime,
                  ∑ c ∈ pascadiQuotientSupport (D_col j) p₁,
                    iwaniecSlabUniformCollarProductWeight G M_top (P j) (P (j + 1)) D_pre (D_col j)
                      (p₁ * c) * pascadiTotientMainTerm z N (p₁ * c)) ∧
          (|pascadiFlatSignedDiscrepancy D₀ z N
              (iwaniecBaseCollisionPiece G M_top m₀ D_pre D₀)| +
            ∑ j ∈ Finset.range K_geom,
              |pascadiFlatSignedDiscrepancy (D_col j) z N
                (iwaniecSlabUniformCollarCollisionPiece G M_top (P j) (P (j + 1)) D_pre (D_col j))|) ≤
            (1 / 4000 : ℝ) * twinSieveScale twinPrimeConstantC2 N ∧
          weightedLongInnerTwoPointSqSum39_200 z E₀ N ≤
            C_ms * (N : ℝ) / (1 + Real.log (N : ℝ)) ^ 21 ∧
          (∀ k ∈ Finset.range (bilinearR12NumDyadicBlocks z E₀ N),
            bilinearR12DyadicQuotientNormalizedPrimeVariance twinPrimeConstantC2 z E₀ z N k ≤
              C_var * (N : ℝ) ^ 2 /
                ((((2 ^ k * E₀ : ℕ) : ℝ)) * (1 + Real.log (N : ℝ)) ^ 11)) ∧
          -(1 / 1000 : ℝ) * twinSieveScale twinPrimeConstantC2 N ≤
            centeredRegimeIZeroSliceDiscrepancy twinPrimeConstantC2 z E₀ z N) :
    TwinPrimeConjecture :=
  twinPrimeConjecture_at_39_200_of_concreteSlabPieceEquidistribution_epsDef_collisionRem_pureGeomBaseDensity_semiprimeMotohashi116_and_quotientVariance
    hCBV hCms hCvar hCconv hεP_pos hεP_def M_BV hM_nn hM_ap hbv49 hpbv49 hmoto_semi116
    (fun _m₀ _K_geom _ hK hm₀_lo hm₀_hi hK_lo hK_hi =>
      pascadiSection52Untruncated_implies_concreteSlabPieceEquidistribution
        hK hεP_pos (hεP_def.trans iwaniecBaseDefectThresholdEpsDef_spec.2.1)
        hm₀_lo hm₀_hi hK_lo hK_hi hpasc_sec52)
    hregime

end TruthMines.TwinPrimeParityBarrier
