module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import TruthMines.TwinPrimeParityBarrier.GrowingMultiBandScaleBridge

/-!
# Concrete `N`-Dependent Simplex-Truncated Möbius Sieve & Probed Breakthrough Reductions

`GrowingMultiBandScaleBridge.lean` established the abstract `N`-dependent growing tilted-probe
prime-gap reductions `boundedPrimeGapAtMost_162_of_growing_tiltedProbe36`,
`boundedPrimeGapAtMost_158_of_growing_tiltedProbe35`, and
`boundedPrimeGapAtMost_156_of_growing_tiltedProbe34`. Realizing those reductions requires a
**concrete `N`-dependent divisor-sum profile family `(EF N, EU N, EV N)`** for which:
1. `TotalModulusWellFormed` (per-tuple `tupleLcm d = tupleProd d ≤ R_scale θ N`, as distinct from
   the support-wide LCM `DivisorExpr.combinedModulus = supp.lcm tupleLcm`) and
   `max (L_F N) (L_U N) < N` hold **unconditionally**;
2. the physical divisor probe `EV N` is an explicit squarefree truncated-Möbius linear + pair probe
   supported on per-tuple product `≤ N^{ρ_V}`; and
3. the degree-4 `ℓ¹` CRT remainder `tiltedCrtError (u N) (w N) (EF N) (EU N) (EV N)` is proved
   **unconditionally** to be `o(N / (log N)^k)` whenever `2 * (Y + ρ_V) < 1`.

This module constructs that concrete simplex-truncated Möbius family and discharges all algebraic,
well-formedness, and sub-scale `ℓ¹` CRT error conditions unconditionally:

1. **Simplex-Truncated Squarefree Möbius Divisor Family (`simplexDivisorSupport`,
   `simplexMobiusExpr`, `totalModulusWellFormed_simplexMobiusExpr`,
   `tupleLcm_eq_tupleProd_of_squarefree`)**:
   Truncates `d : Fin k → ℕ` to the hyperbolic divisor simplex `∏_{i=1}^k d_i ≤ R` restricted to
   squarefree products coprime to `W`, weights `d` by `μ(∏_i d_i) * P(log d_1 / log N, …, log d_k / log N)`,
   proves `tupleLcm d = ∏_i d_i ≤ R` on the entire support, and establishes
   `DivisorExpr.TotalModulusWellFormed W R (simplexMobiusExpr W R N P)` unconditionally.
2. **Concrete Polynomial Simplex Profiles & Physical Truncated-Möbius Linear+Pair Probe
   (`concretePolySimplexProfile`, `physicalProbeProfile`, `concreteEF`, `concreteEU`, `concreteEV`)**:
   Defines explicit symmetric polynomial profiles in `(∑ ξ_i, ∑ ξ_i^2)` on `Δ_k(Y)` and `Δ_k(X)`
   together with the physical truncated-Möbius probe `c_* + ∑_i L_i + ∑_{i < j} H_i H_j` (supported
   on 0-, 1-, and 2-active-coordinate divisor tuples of combined product `≤ N^{ρ_V}`, matching
   Glazer `bounds/158/probes.tex`), with proved uniform `L^∞` bounds.
3. **Exact Dirichlet Hyperbola Cardinality & Unconditional Sub-Scale `tiltedCrtError` Bound
   (`card_simplexDivisorSupport_le`, `l1Norm_simplexMobiusExpr_le`,
   `tiltedCrtError_simplex_le_rpow_mul_log`, `tiltedCrtError_simplex_eventually_lt_sieveScale`)**:
   Proves `#simplexDivisorSupport k W R ≤ R * (1 + log R)^k` for all `R ≥ 1` by elementary Dirichlet
   hyperbola induction, deduces `tiltedCrtError ≤ C * N^{2(Y + ρ_V)} (1 + log N)^{4 k}`, and proves
   `tiltedCrtError < ε * (N / (log N)^k)` for all sufficiently large `N` whenever `2(Y + ρ_V) < 1`.
4. **Concrete Profile Breakthrough Reductions for `H₁ ≤ 162`, `H₁ ≤ 158`, and `H₁ ≤ 156`
   (`boundedPrimeGapAtMost_of_concreteSimplexProfile`,
   `boundedPrimeGapAtMost_162_of_concreteSimplex36`,
   `boundedPrimeGapAtMost_158_of_concreteSimplex35`,
   `boundedPrimeGapAtMost_156_of_concreteSimplex34`)**:
   Instantiates `GrowingMultiBandScaleBridge` on `(concreteEF, concreteEU, concreteEV)`, discharging
   `TotalModulusWellFormed`, `1 ≤ L_V N`, `max (L_F N) (L_U N) < N`, `u^2 + w^2 = 1`, and sub-scale
   `tiltedCrtError` unconditionally inside Lean and isolating solely the explicit Selberg/harmonic
   main-term convergence (`I_ord < J_prime`) and prime-in-AP discrepancy (`o(N / (log N)^k)` at
   modulus `N^{X + Y}`) hypotheses.
-/

@[expose] public section

namespace TruthMines.TwinPrimeParityBarrier

open scoped BigOperators

/-! ### Part 1: Simplex-Truncated Squarefree Möbius Divisor Algebra -/

/-- Coordinate product `∏_{i : Fin k} d_i` of a divisor tuple `d : Fin k → ℕ`. -/
def tupleProd {k : ℕ} (d : Fin k → ℕ) : ℕ :=
  ∏ i : Fin k, d i

lemma tupleProd_pos {k : ℕ} {d : Fin k → ℕ} (hd : ∀ i : Fin k, 1 ≤ d i) :
    1 ≤ tupleProd d :=
  Finset.one_le_prod fun i _ => hd i

/-- `tupleLcm d` always divides the coordinate product `tupleProd d`. -/
lemma tupleLcm_dvd_tupleProd {k : ℕ} (d : Fin k → ℕ) :
    tupleLcm d ∣ tupleProd d :=
  tupleLcm_dvd d fun i => Finset.dvd_prod_of_mem _ (Finset.mem_univ i)

lemma tupleLcm_le_tupleProd {k : ℕ} {d : Fin k → ℕ} (hd : ∀ i : Fin k, 1 ≤ d i) :
    tupleLcm d ≤ tupleProd d :=
  Nat.le_of_dvd (tupleProd_pos hd) (tupleLcm_dvd_tupleProd d)

lemma coprime_of_squarefree_mul {a b : ℕ} (hsq : Squarefree (a * b)) :
    Nat.Coprime a b := by
  rw [Nat.Coprime]
  have hdvd1 : Nat.gcd a b ∣ a := Nat.gcd_dvd_left a b
  have hdvd2 : Nat.gcd a b ∣ b := Nat.gcd_dvd_right a b
  have hunit : IsUnit (Nat.gcd a b) := hsq _ (Nat.mul_dvd_mul hdvd1 hdvd2)
  exact Nat.isUnit_iff.mp hunit

/-- On squarefree coordinate products, `tupleLcm d` equals `tupleProd d` identically. -/
theorem tupleLcm_eq_tupleProd_of_squarefree {k : ℕ} (d : Fin k → ℕ)
    (hsq : Squarefree (tupleProd d)) :
    tupleLcm d = tupleProd d := by
  refine Nat.dvd_antisymm (tupleLcm_dvd_tupleProd d) ?_
  unfold tupleProd at *
  have haux : ∀ s : Finset (Fin k), Squarefree (∏ i ∈ s, d i) →
      (∏ i ∈ s, d i) ∣ tupleLcm d := by
    intro s
    refine Finset.cons_induction ?_ ?_ s
    · intro _; simp
    · intro a s has ih hsq_cons
      rw [Finset.prod_cons] at hsq_cons ⊢
      have hcop : Nat.Coprime (d a) (∏ i ∈ s, d i) := coprime_of_squarefree_mul hsq_cons
      have hsq_s : Squarefree (∏ i ∈ s, d i) :=
        hsq_cons.squarefree_of_dvd (dvd_mul_left _ _)
      exact hcop.mul_dvd_of_dvd_of_dvd (dvd_tupleLcm d a) (ih hsq_s)
  exact haux Finset.univ hsq

/-- Full hyperbolic divisor box `{d : Fin k → ℕ | (∀ i, 1 ≤ d_i ≤ R) ∧ ∏_i d_i ≤ R}`. -/
def hyperbolicDivisorBox (k R : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset (fun _ : Fin k => Finset.Icc 1 R)).filter
    (fun d => tupleProd d ≤ R)

/-- Simplex-truncated squarefree divisor support coprime to wheel `W`:
`{d : Fin k → ℕ | (∀ i, 1 ≤ d_i ≤ R) ∧ ∏_i d_i ≤ R ∧ Squarefree (∏_i d_i) ∧ Coprime W (∏_i d_i)}`. -/
def simplexDivisorSupport (k W R : ℕ) : Finset (Fin k → ℕ) :=
  (hyperbolicDivisorBox k R).filter
    (fun d => Squarefree (tupleProd d) ∧ Nat.Coprime W (tupleProd d))

lemma simplexDivisorSupport_subset_box (k W R : ℕ) :
    simplexDivisorSupport k W R ⊆ hyperbolicDivisorBox k R :=
  Finset.filter_subset _ _

/-- Normalized logarithmic simplex coordinate vector `(log d_1 / log N, …, log d_k / log N)`. -/
noncomputable def logCoordVec {k : ℕ} (N : ℕ) (d : Fin k → ℕ) : Fin k → ℝ :=
  fun i => Real.log (d i : ℝ) / Real.log (N : ℝ)

/-- Möbius-signed simplex profile coefficient `μ(∏_i d_i) * P(log d / log N)`. -/
noncomputable def simplexMobiusCoeff {k : ℕ} (N : ℕ) (P : (Fin k → ℝ) → ℝ)
    (d : Fin k → ℕ) : ℝ :=
  ((ArithmeticFunction.moebius (tupleProd d) : ℤ) : ℝ) * P (logCoordVec N d)

/-- Concrete `N`-dependent simplex-truncated Möbius divisor expression on `∏_i d_i ≤ R`. -/
noncomputable def simplexMobiusExpr {k : ℕ} (W R N : ℕ) (P : (Fin k → ℝ) → ℝ) :
    DivisorExpr k :=
  ⟨simplexDivisorSupport k W R, simplexMobiusCoeff N P⟩

lemma abs_moebius_cast_le_one (m : ℕ) :
    |((ArithmeticFunction.moebius m : ℤ) : ℝ)| ≤ 1 := by
  by_cases hsq : Squarefree m
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
    push_cast
    rw [abs_pow]
    norm_num
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
    norm_num

/-- **Unconditional `TotalModulusWellFormed` Proof for `simplexMobiusExpr`**:
Every `simplexMobiusExpr W R N P` has positive coordinates, coordinates coprime to `W`, and
combined CRT modulus `tupleLcm d = tupleProd d ≤ R`. -/
theorem totalModulusWellFormed_simplexMobiusExpr {k : ℕ} (W R N : ℕ)
    (P : (Fin k → ℝ) → ℝ) :
    DivisorExpr.TotalModulusWellFormed W R (simplexMobiusExpr W R N P) := by
  refine ⟨?_, ?_, ?_⟩
  · intro d hd i
    have hbox := (Finset.mem_filter.mp hd).1
    have hpi := (Finset.mem_filter.mp hbox).1
    exact (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hpi i)).1
  · intro d hd i
    have hcop_prod := (Finset.mem_filter.mp hd).2.2
    exact hcop_prod.coprime_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  · intro d hd
    have hbox := (Finset.mem_filter.mp hd).1
    have hpi := (Finset.mem_filter.mp hbox).1
    have hpos : ∀ i : Fin k, 1 ≤ d i := fun i =>
      (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hpi i)).1
    exact (tupleLcm_le_tupleProd hpos).trans (Finset.mem_filter.mp hbox).2

/-- Growing power-law modulus cutoff `R_scale θ N = max 1 ⌊N^θ⌋₊`. -/
noncomputable def R_scale (θ : ℝ) (N : ℕ) : ℕ :=
  max 1 ⌊(N : ℝ) ^ θ⌋₊

lemma one_le_R_scale (θ : ℝ) (N : ℕ) : 1 ≤ R_scale θ N := by
  unfold R_scale
  exact le_max_left 1 _

lemma R_scale_cast_le_rpow {θ : ℝ} (hθ : 0 ≤ θ) {N : ℕ} (hN : 1 ≤ N) :
    ((R_scale θ N : ℕ) : ℝ) ≤ (N : ℝ) ^ θ := by
  unfold R_scale
  rw [Nat.cast_max, Nat.cast_one]
  refine max_le ?_ (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg N) θ))
  exact Real.one_le_rpow (by exact_mod_cast hN) hθ

lemma R_scale_lt_self {θ : ℝ} (_hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {N : ℕ} (hN : 2 ≤ N) :
    R_scale θ N < N := by
  unfold R_scale
  refine max_lt (by omega) ?_
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hrpow_lt : (N : ℝ) ^ θ < (N : ℝ) := by
    calc
      (N : ℝ) ^ θ < (N : ℝ) ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hN1 hθ1
      _ = (N : ℝ) := Real.rpow_one (N : ℝ)
  have hfloor_le : ((⌊(N : ℝ) ^ θ⌋₊ : ℕ) : ℝ) ≤ (N : ℝ) ^ θ :=
    Nat.floor_le (Real.rpow_nonneg hN_nn θ)
  have hlt_r : ((⌊(N : ℝ) ^ θ⌋₊ : ℕ) : ℝ) < (N : ℝ) := hfloor_le.trans_lt hrpow_lt
  exact_mod_cast hlt_r

/-! ### Part 2: Concrete Polynomial Simplex Profiles & Physical Truncated-Möbius Probe -/

/-- First power sum `s₁(ξ) = ∑_{i=1}^k ξ_i`. -/
def powerSum1 {k : ℕ} (ξ : Fin k → ℝ) : ℝ :=
  ∑ i : Fin k, ξ i

/-- Second power sum `s₂(ξ) = ∑_{i=1}^k ξ_i^2` (concentrating weight toward coordinate axes). -/
def powerSum2 {k : ℕ} (ξ : Fin k → ℝ) : ℝ :=
  ∑ i : Fin k, (ξ i) ^ 2

/-- Concrete symmetric polynomial simplex profile supported on `Δ_k(θ) = {ξ ≥ 0 | ∑ ξ_i ≤ θ}`:
`(1 - (∑ ξ_i) / θ) * (c₀ + c₁ ∑ ξ_i + c₂ ∑ ξ_i^2)`. -/
noncomputable def concretePolySimplexProfile {k : ℕ} (θ c₀ c₁ c₂ : ℝ)
    (ξ : Fin k → ℝ) : ℝ :=
  if (∀ i : Fin k, 0 ≤ ξ i) ∧ powerSum1 ξ ≤ θ then
    (1 - powerSum1 ξ / θ) * (c₀ + c₁ * powerSum1 ξ + c₂ * powerSum2 ξ)
  else 0

lemma powerSum2_le_sq_powerSum1 {k : ℕ} {ξ : Fin k → ℝ} (hnn : ∀ i : Fin k, 0 ≤ ξ i) :
    powerSum2 ξ ≤ (powerSum1 ξ) ^ 2 := by
  unfold powerSum2 powerSum1
  have hs_nn : 0 ≤ ∑ j : Fin k, ξ j := Finset.sum_nonneg fun j _ => hnn j
  calc
    (∑ i : Fin k, (ξ i) ^ 2)
        ≤ ∑ i : Fin k, ξ i * (∑ j : Fin k, ξ j) := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [sq]
          exact mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (fun j _ => hnn j) hi) (hnn i)
    _ = (∑ i : Fin k, ξ i) ^ 2 := by
          rw [← Finset.sum_mul, sq]

lemma abs_concretePolySimplexProfile_le {k : ℕ} {θ : ℝ} (hθ : 0 < θ)
    (c₀ c₁ c₂ : ℝ) (ξ : Fin k → ℝ) :
    |concretePolySimplexProfile θ c₀ c₁ c₂ ξ| ≤
      |c₀| + |c₁| * θ + |c₂| * θ ^ 2 := by
  unfold concretePolySimplexProfile
  split_ifs with h
  · rcases h with ⟨hnn, hle⟩
    have hs1_nn : 0 ≤ powerSum1 ξ := Finset.sum_nonneg fun i _ => hnn i
    have hs2_nn : 0 ≤ powerSum2 ξ := Finset.sum_nonneg fun i _ => sq_nonneg (ξ i)
    have hdiv_nn : 0 ≤ powerSum1 ξ / θ := div_nonneg hs1_nn hθ.le
    have hdiv_le : powerSum1 ξ / θ ≤ 1 := (div_le_one hθ).mpr hle
    have hfac_abs : |1 - powerSum1 ξ / θ| ≤ 1 := by
      rw [abs_of_nonneg (by linarith)]
      linarith
    have hs2_le : powerSum2 ξ ≤ θ ^ 2 :=
      (powerSum2_le_sq_powerSum1 hnn).trans (pow_le_pow_left₀ hs1_nn hle 2)
    rw [abs_mul]
    calc
      |1 - powerSum1 ξ / θ| * |c₀ + c₁ * powerSum1 ξ + c₂ * powerSum2 ξ|
          ≤ 1 * |c₀ + c₁ * powerSum1 ξ + c₂ * powerSum2 ξ| :=
            mul_le_mul_of_nonneg_right hfac_abs (abs_nonneg _)
      _ = |c₀ + c₁ * powerSum1 ξ + c₂ * powerSum2 ξ| := one_mul _
      _ ≤ |c₀ + c₁ * powerSum1 ξ| + |c₂ * powerSum2 ξ| := abs_add_le _ _
      _ ≤ |c₀| + |c₁ * powerSum1 ξ| + |c₂ * powerSum2 ξ| := by
            linarith [abs_add_le c₀ (c₁ * powerSum1 ξ)]
      _ = |c₀| + |c₁| * powerSum1 ξ + |c₂| * powerSum2 ξ := by
            rw [abs_mul, abs_mul, abs_of_nonneg hs1_nn, abs_of_nonneg hs2_nn]
      _ ≤ |c₀| + |c₁| * θ + |c₂| * θ ^ 2 := by
            have h1 := mul_le_mul_of_nonneg_left hle (abs_nonneg c₁)
            have h2 := mul_le_mul_of_nonneg_left hs2_le (abs_nonneg c₂)
            linarith
  · rw [abs_zero]
    positivity

/-- Active nonzero coordinate set `{i : Fin k | 0 < ξ_i}` of a simplex vector `ξ`. -/
noncomputable def activeCoordCount {k : ℕ} (ξ : Fin k → ℝ) : ℕ :=
  ((Finset.univ : Finset (Fin k)).filter (fun i => 0 < ξ i)).card

/-- Concrete physical truncated-Möbius linear + pair probe profile
`c_* + ∑_i L_i + ∑_{i < j} H_i H_j` supported on `0`, `1`, or `2` active coordinates with total
log-modulus `∑ ξ_i ≤ ρ_V` (realizing Glazer `bounds/158/probes.tex` inside `simplexMobiusExpr`). -/
noncomputable def physicalProbeProfile {k : ℕ} (ρ_V c_star b_L b_H : ℝ)
    (ξ : Fin k → ℝ) : ℝ :=
  if (∀ i : Fin k, 0 ≤ ξ i) ∧ powerSum1 ξ ≤ ρ_V then
    match activeCoordCount ξ with
    | 0 => c_star
    | 1 => b_L * (1 - powerSum1 ξ / ρ_V)
    | 2 => b_H * (1 - powerSum1 ξ / ρ_V)
    | _ + 3 => 0
  else 0

lemma abs_physicalProbeProfile_le {k : ℕ} {ρ_V : ℝ} (hρ : 0 < ρ_V)
    (c_star b_L b_H : ℝ) (ξ : Fin k → ℝ) :
    |physicalProbeProfile ρ_V c_star b_L b_H ξ| ≤ |c_star| + |b_L| + |b_H| := by
  unfold physicalProbeProfile
  split_ifs with h
  · rcases h with ⟨hnn, hle⟩
    have hs1_nn : 0 ≤ powerSum1 ξ := Finset.sum_nonneg fun i _ => hnn i
    have hdiv_nn : 0 ≤ powerSum1 ξ / ρ_V := div_nonneg hs1_nn hρ.le
    have hdiv_le : powerSum1 ξ / ρ_V ≤ 1 := (div_le_one hρ).mpr hle
    have hfac_abs : |1 - powerSum1 ξ / ρ_V| ≤ 1 := by
      rw [abs_of_nonneg (by linarith)]; linarith
    rcases hcnt : activeCoordCount ξ with _ | _ | _ | n
    · dsimp; linarith [abs_nonneg b_L, abs_nonneg b_H]
    · dsimp
      rw [abs_mul]
      have hm := mul_le_mul_of_nonneg_left hfac_abs (abs_nonneg b_L)
      linarith [abs_nonneg c_star, abs_nonneg b_H]
    · dsimp
      rw [abs_mul]
      have hm := mul_le_mul_of_nonneg_left hfac_abs (abs_nonneg b_H)
      linarith [abs_nonneg c_star, abs_nonneg b_L]
    · dsimp; rw [abs_zero]; positivity
  · rw [abs_zero]; positivity

/-- Concrete `N`-dependent outer divisor expression `EF(N)` with per-tuple modulus
`tupleLcm d = tupleProd d ≤ R_scale Y N ≤ N^Y` (`DivisorExpr.TotalModulusWellFormed`, as distinct
from the support-wide LCM `DivisorExpr.combinedModulus = supp.lcm tupleLcm`). Note that degree-`1`
boundary vanishing `(1 - s₁ / Y)` suffices for sub-scale `tiltedCrtError`, while asymptotic
`O((log N)^{-k})` ordinary decay requires boundary-vanishing order `m ≥ k` or Selberg
orthogonalization (formalized in `SelbergOrthogonalSimplexProfile.lean`). -/
noncomputable def concreteEF (k W : ℕ) (Y c₀ c₁ c₂ : ℝ) (N : ℕ) : DivisorExpr k :=
  simplexMobiusExpr W (R_scale Y N) N (concretePolySimplexProfile Y c₀ c₁ c₂)

/-- Concrete `N`-dependent inner prime-side expression `EU(N)` with per-tuple modulus
`tupleLcm d = tupleProd d ≤ R_scale X N ≤ N^X` (`DivisorExpr.TotalModulusWellFormed`). -/
noncomputable def concreteEU (k W : ℕ) (X d₀ d₁ d₂ : ℝ) (N : ℕ) : DivisorExpr k :=
  simplexMobiusExpr W (R_scale X N) N (concretePolySimplexProfile X d₀ d₁ d₂)

/-- Concrete `N`-dependent physical truncated-Möbius probe `EV(N)` with per-tuple modulus
`tupleLcm d = tupleProd d ≤ R_scale ρ_V N ≤ N^{ρ_V}` (`DivisorExpr.TotalModulusWellFormed`). -/
noncomputable def concreteEV (k W : ℕ) (ρ_V c_star b_L b_H : ℝ) (N : ℕ) : DivisorExpr k :=
  simplexMobiusExpr W (R_scale ρ_V N) N (physicalProbeProfile ρ_V c_star b_L b_H)

/-! ### Part 3: Dirichlet Hyperbola Divisor Bound & Unconditional Sub-Scale `tiltedCrtError` -/

/-- Elementary harmonic upper bound `∑_{m=1}^R 1/m ≤ 1 + log R` for every `R ≥ 1`. -/
theorem harmonicSum_Icc_le_one_add_log :
    ∀ {R : ℕ}, 1 ≤ R →
      (∑ m ∈ Finset.Icc 1 R, (1 / (m : ℝ))) ≤ 1 + Real.log (R : ℝ) := by
  intro R hR
  induction R, hR using Nat.le_induction with
  | base =>
      simp [Real.log_one]
  | succ n hn ih =>
      have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotMem : n + 1 ∉ Finset.Icc 1 n := by
        simp only [Finset.mem_Icc]; omega
      rw [hIcc, Finset.sum_insert hnotMem]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      -- Prove 1 / (n + 1) ≤ log (n + 1) - log n via Real.add_one_le_exp (-1 / (n + 1)):
      have hstep : 1 / ((n + 1 : ℕ) : ℝ) ≤
          Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := by
        let t : ℝ := 1 / ((n + 1 : ℕ) : ℝ)
        have hexp_neg := Real.add_one_le_exp (-t)
        have h1mt : -t + 1 = (n : ℝ) / ((n + 1 : ℕ) : ℝ) := by
          dsimp [t]
          push_cast
          field_simp [ne_of_gt hn1_pos]
          ring
        rw [h1mt, Real.exp_neg] at hexp_neg
        have hrat_pos : 0 < (n : ℝ) / ((n + 1 : ℕ) : ℝ) := div_pos hn_pos hn1_pos
        have hexp_le : Real.exp t ≤ ((n + 1 : ℕ) : ℝ) / (n : ℝ) := by
          have hinv := inv_anti₀ hrat_pos hexp_neg
          simpa [inv_div] using hinv
        have hlog := Real.log_le_log (Real.exp_pos t) hexp_le
        rw [Real.log_exp, Real.log_div (ne_of_gt hn1_pos) (ne_of_gt hn_pos)] at hlog
        exact hlog
      linarith

/-- **Dirichlet Hyperbola Divisor-Simplex Cardinality Bound**:
For every dimension `k` and cutoff `R ≥ 1`, `#(hyperbolicDivisorBox k R) ≤ R * (1 + log R)^k`. -/
theorem card_hyperbolicDivisorBox_le :
    ∀ (k : ℕ) {R : ℕ}, 1 ≤ R →
      ((hyperbolicDivisorBox k R).card : ℝ) ≤
        (R : ℝ) * (1 + Real.log (R : ℝ)) ^ k := by
  intro k
  induction k with
  | zero =>
      intro R hR
      have hsub : hyperbolicDivisorBox 0 R ⊆
          Fintype.piFinset (fun _ : Fin 0 => Finset.Icc 1 R) :=
        Finset.filter_subset _ _
      have hcard_pi : (Fintype.piFinset (fun _ : Fin 0 => Finset.Icc 1 R)).card = 1 := by
        rw [Fintype.card_piFinset]
        simp
      have hle1 : (hyperbolicDivisorBox 0 R).card ≤ 1 :=
        (Finset.card_le_card hsub).trans (le_of_eq hcard_pi)
      have hle1_r : ((hyperbolicDivisorBox 0 R).card : ℝ) ≤ 1 := by exact_mod_cast hle1
      have hR_r : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
      simpa using hle1_r.trans hR_r
  | succ k ih =>
      intro R hR
      let f : (Fin (k + 1) → ℕ) → Σ _ : ℕ, (Fin k → ℕ) :=
        fun d => ⟨d 0, Fin.tail d⟩
      let T : Finset (Σ _ : ℕ, (Fin k → ℕ)) :=
        (Finset.Icc 1 R).sigma (fun m => hyperbolicDivisorBox k (R / m))
      have hmaps : ∀ d ∈ hyperbolicDivisorBox (k + 1) R, f d ∈ T := by
        intro d hd
        have hpi := (Finset.mem_filter.mp hd).1
        have hprod := (Finset.mem_filter.mp hd).2
        have hd0_mem : d 0 ∈ Finset.Icc 1 R := Fintype.mem_piFinset.mp hpi 0
        have hd0_pos : 0 < d 0 := by
          have := (Finset.mem_Icc.mp hd0_mem).1; omega
        have htail_pos : ∀ j : Fin k, 1 ≤ Fin.tail d j := fun j =>
          (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hpi j.succ)).1
        have hprod_split : tupleProd d = d 0 * tupleProd (Fin.tail d) := by
          unfold tupleProd
          exact Fin.prod_univ_succ d
        have htail_prod : tupleProd (Fin.tail d) ≤ R / d 0 := by
          rw [Nat.le_div_iff_mul_le hd0_pos, mul_comm, ← hprod_split]
          exact hprod
        refine Finset.mem_sigma.mpr ⟨hd0_mem, ?_⟩
        refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j => ?_, htail_prod⟩
        refine Finset.mem_Icc.mpr ⟨htail_pos j, ?_⟩
        have hdvd_j : Fin.tail d j ∣ tupleProd (Fin.tail d) :=
          Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
        exact (Nat.le_of_dvd (tupleProd_pos htail_pos) hdvd_j).trans htail_prod
      have hinj : Set.InjOn f (hyperbolicDivisorBox (k + 1) R : Set (Fin (k + 1) → ℕ)) := by
        intro d₁ _ d₂ _ hfeq
        have h0 : d₁ 0 = d₂ 0 := congrArg Sigma.fst hfeq
        have htl : Fin.tail d₁ = Fin.tail d₂ := eq_of_heq (Sigma.mk.inj hfeq).2
        funext i
        refine Fin.cases h0 (fun j => ?_) i
        exact congrFun htl j
      have hcard_le : (hyperbolicDivisorBox (k + 1) R).card ≤ T.card :=
        Finset.card_le_card_of_injOn f hmaps hinj
      have hT_card : T.card =
          ∑ m ∈ Finset.Icc 1 R, (hyperbolicDivisorBox k (R / m)).card :=
        Finset.card_sigma _ _
      have hR_pos_r : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
      have hlog_nn : 0 ≤ 1 + Real.log (R : ℝ) := by
        have : 0 ≤ Real.log (R : ℝ) := Real.log_nonneg (by exact_mod_cast hR)
        linarith
      calc
        ((hyperbolicDivisorBox (k + 1) R).card : ℝ)
            ≤ (T.card : ℝ) := by exact_mod_cast hcard_le
        _ = ∑ m ∈ Finset.Icc 1 R, ((hyperbolicDivisorBox k (R / m)).card : ℝ) := by
              rw [hT_card]; push_cast; rfl
        _ ≤ ∑ m ∈ Finset.Icc 1 R,
              ((R : ℝ) * (1 + Real.log (R : ℝ)) ^ k) * (1 / (m : ℝ)) := by
              refine Finset.sum_le_sum fun m hm => ?_
              rcases Finset.mem_Icc.mp hm with ⟨hm1, hmR⟩
              have hm_pos : 0 < m := by omega
              have hdiv_ge1 : 1 ≤ R / m := Nat.div_pos hmR hm_pos
              have hdiv_leR : R / m ≤ R := Nat.div_le_self R m
              have hm_pos_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
              have hdiv_pos_r : (0 : ℝ) < ((R / m : ℕ) : ℝ) := by
                exact_mod_cast (show 0 < R / m by omega)
              have hdiv_cast_le : ((R / m : ℕ) : ℝ) ≤ (R : ℝ) / (m : ℝ) := by
                rw [le_div_iff₀ hm_pos_r]
                have hmul : R / m * m ≤ R := Nat.div_mul_le_self R m
                exact_mod_cast hmul
              have hlog_le : 1 + Real.log ((R / m : ℕ) : ℝ) ≤ 1 + Real.log (R : ℝ) := by
                have hcast_le : ((R / m : ℕ) : ℝ) ≤ (R : ℝ) := by exact_mod_cast hdiv_leR
                have := Real.log_le_log hdiv_pos_r hcast_le
                linarith
              have hlog_div_nn : 0 ≤ 1 + Real.log ((R / m : ℕ) : ℝ) := by
                have : 0 ≤ Real.log ((R / m : ℕ) : ℝ) :=
                  Real.log_nonneg (by exact_mod_cast hdiv_ge1)
                linarith
              calc
                ((hyperbolicDivisorBox k (R / m)).card : ℝ)
                    ≤ ((R / m : ℕ) : ℝ) * (1 + Real.log ((R / m : ℕ) : ℝ)) ^ k :=
                      ih hdiv_ge1
                _ ≤ ((R : ℝ) / (m : ℝ)) * (1 + Real.log (R : ℝ)) ^ k :=
                      mul_le_mul hdiv_cast_le
                        (pow_le_pow_left₀ hlog_div_nn hlog_le k)
                        (pow_nonneg hlog_div_nn k)
                        (div_nonneg hR_pos_r.le hm_pos_r.le)
                _ = ((R : ℝ) * (1 + Real.log (R : ℝ)) ^ k) * (1 / (m : ℝ)) := by ring
        _ = ((R : ℝ) * (1 + Real.log (R : ℝ)) ^ k) *
              (∑ m ∈ Finset.Icc 1 R, (1 / (m : ℝ))) := by
              rw [← Finset.mul_sum]
        _ ≤ ((R : ℝ) * (1 + Real.log (R : ℝ)) ^ k) * (1 + Real.log (R : ℝ)) :=
              mul_le_mul_of_nonneg_left (harmonicSum_Icc_le_one_add_log hR)
                (mul_nonneg hR_pos_r.le (pow_nonneg hlog_nn k))
        _ = (R : ℝ) * (1 + Real.log (R : ℝ)) ^ (k + 1) := by
              rw [pow_succ]; ring

theorem card_simplexDivisorSupport_le (k W : ℕ) {R : ℕ} (hR : 1 ≤ R) :
    ((simplexDivisorSupport k W R).card : ℝ) ≤
      (R : ℝ) * (1 + Real.log (R : ℝ)) ^ k := by
  have hle : (simplexDivisorSupport k W R).card ≤ (hyperbolicDivisorBox k R).card :=
    Finset.card_le_card (simplexDivisorSupport_subset_box k W R)
  exact (show ((simplexDivisorSupport k W R).card : ℝ) ≤ _ by exact_mod_cast hle).trans
    (card_hyperbolicDivisorBox_le k hR)

/-- **Explicit `ℓ¹`-Norm Bound for `simplexMobiusExpr`**:
For any profile `P` uniformly bounded by `M_P ≥ 0` and any `R ≥ 1`,
`(simplexMobiusExpr W R N P).l1Norm ≤ M_P * R * (1 + log R)^k`. -/
theorem l1Norm_simplexMobiusExpr_le {k : ℕ} (W : ℕ) {R : ℕ} (hR : 1 ≤ R) (N : ℕ)
    {P : (Fin k → ℝ) → ℝ} {M_P : ℝ} (hMP : 0 ≤ M_P)
    (hP : ∀ ξ : Fin k → ℝ, |P ξ| ≤ M_P) :
    (simplexMobiusExpr W R N P).l1Norm ≤
      M_P * (R : ℝ) * (1 + Real.log (R : ℝ)) ^ k := by
  unfold DivisorExpr.l1Norm simplexMobiusExpr simplexMobiusCoeff
  calc
    (∑ d ∈ simplexDivisorSupport k W R,
        |((ArithmeticFunction.moebius (tupleProd d) : ℤ) : ℝ) * P (logCoordVec N d)|)
        ≤ ∑ _d ∈ simplexDivisorSupport k W R, M_P := by
          refine Finset.sum_le_sum fun d _ => ?_
          rw [abs_mul]
          calc
            |((ArithmeticFunction.moebius (tupleProd d) : ℤ) : ℝ)| * |P (logCoordVec N d)|
                ≤ 1 * M_P :=
                  mul_le_mul (abs_moebius_cast_le_one _) (hP _) (abs_nonneg _) zero_le_one
            _ = M_P := one_mul M_P
    _ = ((simplexDivisorSupport k W R).card : ℝ) * M_P := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((R : ℝ) * (1 + Real.log (R : ℝ)) ^ k) * M_P :=
          mul_le_mul_of_nonneg_right (card_simplexDivisorSupport_le k W hR) hMP
    _ = M_P * (R : ℝ) * (1 + Real.log (R : ℝ)) ^ k := by ring

/-- **Explicit Power-Logarithmic Bound on `tiltedCrtError` for Simplex-Truncated Families**:
For any `(u, w)` on `u^2 + w^2 = 1`, exponents `0 ≤ X ≤ Y < 1` and `0 ≤ ρ_V < 1`, bounded profiles
`(|P_F| ≤ M_F, |P_U| ≤ M_U, |P_V| ≤ M_V)`, and `N ≥ 2`, `tiltedCrtError` is bounded explicitly by
`C * N^{2(Y + ρ_V)} * (1 + log N)^{4 k}` where
`C = (M_F + M_V * (M_F + M_U))^2 + (M_V * M_F + M_V * (M_F + M_U))^2`. -/
theorem tiltedCrtError_simplex_le_rpow_mul_log
    {k W : ℕ} {u w X Y ρ_V M_F M_U M_V : ℝ}
    (huw : u ^ 2 + w ^ 2 = 1)
    (hX0 : 0 ≤ X) (hXY : X ≤ Y) (hY1 : Y < 1)
    (hρ0 : 0 ≤ ρ_V) (hρ1 : ρ_V < 1)
    (hMF : 0 ≤ M_F) (hMU : 0 ≤ M_U) (hMV : 0 ≤ M_V)
    {P_F P_U P_V : (Fin k → ℝ) → ℝ}
    (hbF : ∀ ξ, |P_F ξ| ≤ M_F) (hbU : ∀ ξ, |P_U ξ| ≤ M_U) (hbV : ∀ ξ, |P_V ξ| ≤ M_V)
    {N : ℕ} (hN : 2 ≤ N) :
    let EF := simplexMobiusExpr W (R_scale Y N) N P_F
    let EU := simplexMobiusExpr W (R_scale X N) N P_U
    let EV := simplexMobiusExpr W (R_scale ρ_V N) N P_V
    tiltedCrtError u w EF EU EV ≤
      ((M_F + M_V * (M_F + M_U)) ^ 2 + (M_V * M_F + M_V * (M_F + M_U)) ^ 2) *
        (N : ℝ) ^ (2 * (Y + ρ_V)) * (1 + Real.log (N : ℝ)) ^ (4 * k) := by
  have hN1 : 1 ≤ N := by omega
  have hN1_r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hY0 : 0 ≤ Y := hX0.trans hXY
  have hu_le1 : |u| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg w]
  have hw_le1 : |w| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg u]
  let Llog : ℝ := (1 + Real.log (N : ℝ)) ^ k
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1_r
  have hLlog_ge1 : 1 ≤ Llog := one_le_pow₀ (by linarith)
  have hLlog_nn : 0 ≤ Llog := by linarith
  -- Helper bound on l1Norm of simplexMobiusExpr at R_scale θ N for 0 ≤ θ < 1:
  have hl1_scale : ∀ {θ M : ℝ} {P : (Fin k → ℝ) → ℝ},
      0 ≤ θ → θ < 1 → 0 ≤ M → (∀ ξ, |P ξ| ≤ M) →
      (simplexMobiusExpr W (R_scale θ N) N P).l1Norm ≤
        M * (N : ℝ) ^ θ * Llog := by
    intro θ M P hθ0 hθ1 hM hb
    have hR1 := one_le_R_scale θ N
    have hR_lt : R_scale θ N < N := R_scale_lt_self hθ0 hθ1 hN
    have hR_pos_r : (0 : ℝ) < ((R_scale θ N : ℕ) : ℝ) := by positivity
    have hlog_le : 1 + Real.log ((R_scale θ N : ℕ) : ℝ) ≤ 1 + Real.log (N : ℝ) := by
      have hcast_le : ((R_scale θ N : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hR_lt.le
      have := Real.log_le_log hR_pos_r hcast_le
      linarith
    have hlogR_nn : 0 ≤ 1 + Real.log ((R_scale θ N : ℕ) : ℝ) := by
      have : 0 ≤ Real.log ((R_scale θ N : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast hR1)
      linarith
    calc
      (simplexMobiusExpr W (R_scale θ N) N P).l1Norm
          ≤ M * ((R_scale θ N : ℕ) : ℝ) * (1 + Real.log ((R_scale θ N : ℕ) : ℝ)) ^ k :=
            l1Norm_simplexMobiusExpr_le W hR1 N hM hb
      _ ≤ M * (N : ℝ) ^ θ * Llog := by
            have h1 := mul_le_mul_of_nonneg_left (R_scale_cast_le_rpow hθ0 hN1) hM
            exact mul_le_mul h1 (pow_le_pow_left₀ hlogR_nn hlog_le k)
              (pow_nonneg hlogR_nn k) (mul_nonneg hM (Real.rpow_nonneg hN_pos.le θ))
  have hlF := hl1_scale hY0 hY1 hMF hbF
  have hlU0 := hl1_scale hX0 (hXY.trans_lt hY1) hMU hbU
  have hlV := hl1_scale hρ0 hρ1 hMV hbV
  have hNX_le_NY : (N : ℝ) ^ X ≤ (N : ℝ) ^ Y :=
    Real.rpow_le_rpow_of_exponent_le hN1_r hXY
  have hlU : (simplexMobiusExpr W (R_scale X N) N P_U).l1Norm ≤
      M_U * (N : ℝ) ^ Y * Llog :=
    hlU0.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hNX_le_NY hMU) hLlog_nn)
  let S : ℝ := (N : ℝ) ^ (Y + ρ_V) * Llog ^ 2
  have hNY_le : (N : ℝ) ^ Y * Llog ≤ S := by
    dsimp [S]
    have h1 : (1 : ℝ) ≤ (N : ℝ) ^ ρ_V := Real.one_le_rpow hN1_r hρ0
    have h2 : (N : ℝ) ^ Y * 1 ≤ (N : ℝ) ^ Y * (N : ℝ) ^ ρ_V :=
      mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hN_pos.le Y)
    rw [mul_one, ← Real.rpow_add hN_pos] at h2
    have h3 : Llog ≤ Llog ^ 2 := by rw [sq]; exact le_mul_of_one_le_right hLlog_nn hLlog_ge1
    exact mul_le_mul h2 h3 hLlog_nn (Real.rpow_nonneg hN_pos.le _)
  have hprod_eq : ((N : ℝ) ^ ρ_V * Llog) * ((N : ℝ) ^ Y * Llog) = S := by
    dsimp [S]
    rw [show ((N : ℝ) ^ ρ_V * Llog) * ((N : ℝ) ^ Y * Llog) =
        ((N : ℝ) ^ Y * (N : ℝ) ^ ρ_V) * Llog ^ 2 by ring,
      ← Real.rpow_add hN_pos]
  let EF := simplexMobiusExpr W (R_scale Y N) N P_F
  let EU := simplexMobiusExpr W (R_scale X N) N P_U
  let EV := simplexMobiusExpr W (R_scale ρ_V N) N P_V
  have hterm1 : EF.l1Norm + |u| * EV.l1Norm * (EF.l1Norm + EU.l1Norm) ≤
      (M_F + M_V * (M_F + M_U)) * S := by
    have hFU : EF.l1Norm + EU.l1Norm ≤ (M_F + M_U) * ((N : ℝ) ^ Y * Llog) := by linarith
    have hVFU : EV.l1Norm * (EF.l1Norm + EU.l1Norm) ≤
        (M_V * (M_F + M_U)) * S := by
      calc
        EV.l1Norm * (EF.l1Norm + EU.l1Norm)
            ≤ (M_V * (N : ℝ) ^ ρ_V * Llog) * ((M_F + M_U) * ((N : ℝ) ^ Y * Llog)) :=
              mul_le_mul hlV hFU (add_nonneg EF.l1Norm_nonneg EU.l1Norm_nonneg) (by positivity)
        _ = (M_V * (M_F + M_U)) * (((N : ℝ) ^ ρ_V * Llog) * ((N : ℝ) ^ Y * Llog)) := by ring
        _ = (M_V * (M_F + M_U)) * S := by rw [hprod_eq]
    have huVFU : |u| * EV.l1Norm * (EF.l1Norm + EU.l1Norm) ≤ (M_V * (M_F + M_U)) * S := by
      rw [mul_assoc]
      calc
        |u| * (EV.l1Norm * (EF.l1Norm + EU.l1Norm))
            ≤ 1 * ((M_V * (M_F + M_U)) * S) :=
              mul_le_mul hu_le1 hVFU
                (mul_nonneg EV.l1Norm_nonneg (add_nonneg EF.l1Norm_nonneg EU.l1Norm_nonneg))
                zero_le_one
        _ = (M_V * (M_F + M_U)) * S := one_mul _
    have hF_S : EF.l1Norm ≤ M_F * S := by
      calc
        EF.l1Norm ≤ M_F * ((N : ℝ) ^ Y * Llog) := by linarith
        _ ≤ M_F * S := mul_le_mul_of_nonneg_left hNY_le hMF
    linarith
  have hterm2 : EV.l1Norm * EF.l1Norm + |w| * EV.l1Norm * (EF.l1Norm + EU.l1Norm) ≤
      (M_V * M_F + M_V * (M_F + M_U)) * S := by
    have hFU : EF.l1Norm + EU.l1Norm ≤ (M_F + M_U) * ((N : ℝ) ^ Y * Llog) := by linarith
    have hVF : EV.l1Norm * EF.l1Norm ≤ (M_V * M_F) * S := by
      calc
        EV.l1Norm * EF.l1Norm
            ≤ (M_V * (N : ℝ) ^ ρ_V * Llog) * (M_F * (N : ℝ) ^ Y * Llog) :=
              mul_le_mul hlV hlF EF.l1Norm_nonneg (by positivity)
        _ = (M_V * M_F) * (((N : ℝ) ^ ρ_V * Llog) * ((N : ℝ) ^ Y * Llog)) := by ring
        _ = (M_V * M_F) * S := by rw [hprod_eq]
    have hVFU : EV.l1Norm * (EF.l1Norm + EU.l1Norm) ≤ (M_V * (M_F + M_U)) * S := by
      calc
        EV.l1Norm * (EF.l1Norm + EU.l1Norm)
            ≤ (M_V * (N : ℝ) ^ ρ_V * Llog) * ((M_F + M_U) * ((N : ℝ) ^ Y * Llog)) :=
              mul_le_mul hlV hFU (add_nonneg EF.l1Norm_nonneg EU.l1Norm_nonneg) (by positivity)
        _ = (M_V * (M_F + M_U)) * (((N : ℝ) ^ ρ_V * Llog) * ((N : ℝ) ^ Y * Llog)) := by ring
        _ = (M_V * (M_F + M_U)) * S := by rw [hprod_eq]
    have hwVFU : |w| * EV.l1Norm * (EF.l1Norm + EU.l1Norm) ≤ (M_V * (M_F + M_U)) * S := by
      rw [mul_assoc]
      calc
        |w| * (EV.l1Norm * (EF.l1Norm + EU.l1Norm))
            ≤ 1 * ((M_V * (M_F + M_U)) * S) :=
              mul_le_mul hw_le1 hVFU
                (mul_nonneg EV.l1Norm_nonneg (add_nonneg EF.l1Norm_nonneg EU.l1Norm_nonneg))
                zero_le_one
        _ = (M_V * (M_F + M_U)) * S := one_mul _
    linarith
  dsimp only
  unfold tiltedCrtError
  have hEF0 : 0 ≤ EF.l1Norm := EF.l1Norm_nonneg
  have hEU0 : 0 ≤ EU.l1Norm := EU.l1Norm_nonneg
  have hEV0 : 0 ≤ EV.l1Norm := EV.l1Norm_nonneg
  have hsq1 : (EF.l1Norm + |u| * EV.l1Norm * (EF.l1Norm + EU.l1Norm)) ^ 2 ≤
      ((M_F + M_V * (M_F + M_U)) * S) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hterm1 2
  have hsq2 : (EV.l1Norm * EF.l1Norm + |w| * EV.l1Norm * (EF.l1Norm + EU.l1Norm)) ^ 2 ≤
      ((M_V * M_F + M_V * (M_F + M_U)) * S) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hterm2 2
  have hS2 : S ^ 2 = (N : ℝ) ^ (2 * (Y + ρ_V)) * (1 + Real.log (N : ℝ)) ^ (4 * k) := by
    dsimp [S, Llog]
    have hrp : ((N : ℝ) ^ (Y + ρ_V)) ^ 2 = (N : ℝ) ^ (2 * (Y + ρ_V)) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hN_pos.le]
      congr 1; push_cast; ring
    have hlp : (((1 + Real.log (N : ℝ)) ^ k) ^ 2) ^ 2 =
        (1 + Real.log (N : ℝ)) ^ (4 * k) := by
      rw [← pow_mul, ← pow_mul]
      congr 1; ring
    rw [mul_pow, hrp, hlp]
  calc
    (EF.l1Norm + |u| * EV.l1Norm * (EF.l1Norm + EU.l1Norm)) ^ 2 +
        (EV.l1Norm * EF.l1Norm + |w| * EV.l1Norm * (EF.l1Norm + EU.l1Norm)) ^ 2
        ≤ ((M_F + M_V * (M_F + M_U)) * S) ^ 2 +
            ((M_V * M_F + M_V * (M_F + M_U)) * S) ^ 2 := add_le_add hsq1 hsq2
    _ = ((M_F + M_V * (M_F + M_U)) ^ 2 + (M_V * M_F + M_V * (M_F + M_U)) ^ 2) * S ^ 2 := by ring
    _ = ((M_F + M_V * (M_F + M_U)) ^ 2 + (M_V * M_F + M_V * (M_F + M_U)) ^ 2) *
          (N : ℝ) ^ (2 * (Y + ρ_V)) * (1 + Real.log (N : ℝ)) ^ (4 * k) := by
          rw [hS2]; ring

/-- **Unconditional Sub-Scale CRT Remainder Theorem (`tiltedCrtError = o(N / (log N)^k)`)**:
Whenever `0 ≤ X ≤ Y`, `0 ≤ ρ_V`, and `2 * (Y + ρ_V) < 1`, for every `ε > 0`, eventually for all
sufficiently large `N`, `tiltedCrtError (u N) (w N) (EF N) (EU N) (EV N)` is strictly below
`ε * (N / (log N)^k)`. -/
theorem tiltedCrtError_simplex_eventually_lt_sieveScale
    {k W : ℕ} {X Y ρ_V M_F M_U M_V : ℝ}
    (u w : ℕ → ℝ) (huw : ∀ N, (u N) ^ 2 + (w N) ^ 2 = 1)
    (hX0 : 0 ≤ X) (hXY : X ≤ Y) (hρ0 : 0 ≤ ρ_V)
    (hsub : 2 * (Y + ρ_V) < 1)
    (hMF : 0 ≤ M_F) (hMU : 0 ≤ M_U) (hMV : 0 ≤ M_V)
    {P_F P_U P_V : (Fin k → ℝ) → ℝ}
    (hbF : ∀ ξ, |P_F ξ| ≤ M_F) (hbU : ∀ ξ, |P_U ξ| ≤ M_U) (hbV : ∀ ξ, |P_V ξ| ≤ M_V)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in Filter.atTop,
      tiltedCrtError (u N) (w N)
        (simplexMobiusExpr W (R_scale Y N) N P_F)
        (simplexMobiusExpr W (R_scale X N) N P_U)
        (simplexMobiusExpr W (R_scale ρ_V N) N P_V) <
      ε * ((N : ℝ) / (Real.log (N : ℝ)) ^ k) := by
  have hY0 : 0 ≤ Y := hX0.trans hXY
  have hY1 : Y < 1 := by linarith
  have hρ1 : ρ_V < 1 := by linarith
  let C_err : ℝ := (M_F + M_V * (M_F + M_U)) ^ 2 + (M_V * M_F + M_V * (M_F + M_U)) ^ 2
  have hCerr_nn : 0 ≤ C_err := by positivity
  let η : ℝ := (1 - 2 * (Y + ρ_V)) / 2
  have hη_pos : 0 < η := by dsimp [η]; linarith
  let δ : ℝ := min 1 (η / ((5 * k + 1 : ℕ) : ℝ))
  have h5k1_pos : (0 : ℝ) < ((5 * k + 1 : ℕ) : ℝ) := by positivity
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hη_pos h5k1_pos)
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have h5k_δ : ((5 * k : ℕ) : ℝ) * δ ≤ η := by
    have hle : δ ≤ η / ((5 * k + 1 : ℕ) : ℝ) := min_le_right _ _
    calc
      ((5 * k : ℕ) : ℝ) * δ
          ≤ ((5 * k : ℕ) : ℝ) * (η / ((5 * k + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)
      _ ≤ ((5 * k + 1 : ℕ) : ℝ) * (η / ((5 * k + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right
              (by exact_mod_cast (show 5 * k ≤ 5 * k + 1 by omega)) (by positivity)
      _ = η := mul_div_cancel₀ η (ne_of_gt h5k1_pos)
  let K : ℝ := (C_err + 1) * (2 / δ) ^ (5 * k)
  have hK_pos : 0 < K := by positivity
  let X₀ : ℝ := max (Real.exp 1) ((K / ε) ^ (1 / η))
  let N₀ : ℕ := max 3 (⌊X₀⌋₊ + 1)
  rw [Filter.eventually_atTop]
  refine ⟨N₀, fun N hN_ge => ?_⟩
  have hN2 : 2 ≤ N := by omega
  have hN_gt_X0 : X₀ < (N : ℝ) := by
    have h1 : ⌊X₀⌋₊ + 1 ≤ N := (le_max_right 3 _).trans hN_ge
    have h2 : X₀ < ((⌊X₀⌋₊ + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one X₀
    exact h2.trans_le (by exact_mod_cast h1)
  have hN_gt_e : Real.exp 1 < (N : ℝ) := (le_max_left _ _).trans_lt hN_gt_X0
  have hN1_r : (1 : ℝ) < (N : ℝ) :=
    (show (1 : ℝ) < Real.exp 1 by exact Real.one_lt_exp_iff.mpr zero_lt_one).trans hN_gt_e
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN1_r
  -- Elementary bound 1 + log N ≤ (2 / δ) * N^δ via Real.add_one_le_exp:
  have h1log_le : 1 + Real.log (N : ℝ) ≤ (2 / δ) * (N : ℝ) ^ δ := by
    have hexp := Real.add_one_le_exp (δ * Real.log (N : ℝ))
    have hrpow_eq : Real.exp (δ * Real.log (N : ℝ)) = (N : ℝ) ^ δ := by
      rw [Real.rpow_def_of_pos hN_pos, mul_comm]
    rw [hrpow_eq] at hexp
    have hlog_le : Real.log (N : ℝ) ≤ (1 / δ) * (N : ℝ) ^ δ := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hδ_pos]
      linarith
    have h1_le : (1 : ℝ) ≤ (1 / δ) * (N : ℝ) ^ δ := by
      have h1a : (1 : ℝ) ≤ 1 / δ := (one_le_div hδ_pos).mpr hδ_le1
      have h1b : (1 : ℝ) ≤ (N : ℝ) ^ δ := Real.one_le_rpow hN1_r.le hδ_pos.le
      calc
        (1 : ℝ) = 1 * 1 := by ring
        _ ≤ (1 / δ) * (N : ℝ) ^ δ := mul_le_mul h1a h1b zero_le_one (by positivity)
    have hsum2 : (1 / δ) * (N : ℝ) ^ δ + (1 / δ) * (N : ℝ) ^ δ =
        (2 / δ) * (N : ℝ) ^ δ := by ring
    linarith
  have hlog_pow_le : (1 + Real.log (N : ℝ)) ^ (4 * k) * (Real.log (N : ℝ)) ^ k ≤
      (2 / δ) ^ (5 * k) * (N : ℝ) ^ (((5 * k : ℕ) : ℝ) * δ) := by
    have hlk : (Real.log (N : ℝ)) ^ k ≤ (1 + Real.log (N : ℝ)) ^ k :=
      pow_le_pow_left₀ hlog_pos.le (by linarith) k
    calc
      (1 + Real.log (N : ℝ)) ^ (4 * k) * (Real.log (N : ℝ)) ^ k
          ≤ (1 + Real.log (N : ℝ)) ^ (4 * k) * (1 + Real.log (N : ℝ)) ^ k :=
            mul_le_mul_of_nonneg_left hlk (by positivity)
      _ = (1 + Real.log (N : ℝ)) ^ (5 * k) := by
            rw [← pow_add]; congr 1; ring
      _ ≤ ((2 / δ) * (N : ℝ) ^ δ) ^ (5 * k) :=
            pow_le_pow_left₀ (by positivity) h1log_le (5 * k)
      _ = (2 / δ) ^ (5 * k) * ((N : ℝ) ^ δ) ^ (5 * k) := mul_pow _ _ _
      _ = (2 / δ) ^ (5 * k) * (N : ℝ) ^ (((5 * k : ℕ) : ℝ) * δ) := by
            rw [← Real.rpow_natCast ((N : ℝ) ^ δ) (5 * k),
              ← Real.rpow_mul hN_pos.le, mul_comm δ]
  have hbase := tiltedCrtError_simplex_le_rpow_mul_log (W := W) (huw N)
    hX0 hXY hY1 hρ0 hρ1 hMF hMU hMV hbF hbU hbV hN2
  -- Show C_err * N^{2(Y + ρ_V)} * (1 + log N)^{4k} * (log N)^k < ε * N:
  have hlogk_pos : 0 < (Real.log (N : ℝ)) ^ k := pow_pos hlog_pos k
  rw [mul_div_assoc', lt_div_iff₀ hlogk_pos]
  have hexp_le : 2 * (Y + ρ_V) + ((5 * k : ℕ) : ℝ) * δ ≤ 1 - η := by
    have hη_def : η = (1 - 2 * (Y + ρ_V)) / 2 := rfl
    linarith [h5k_δ, hη_def]
  have hrpow_le : (N : ℝ) ^ (2 * (Y + ρ_V)) * (N : ℝ) ^ (((5 * k : ℕ) : ℝ) * δ) ≤
      (N : ℝ) ^ (1 - η) := by
    rw [← Real.rpow_add hN_pos]
    exact Real.rpow_le_rpow_of_exponent_le hN1_r.le hexp_le
  have hstep1 :
      tiltedCrtError (u N) (w N)
        (simplexMobiusExpr W (R_scale Y N) N P_F)
        (simplexMobiusExpr W (R_scale X N) N P_U)
        (simplexMobiusExpr W (R_scale ρ_V N) N P_V) * (Real.log (N : ℝ)) ^ k ≤
      C_err * (2 / δ) ^ (5 * k) * (N : ℝ) ^ (1 - η) := by
    calc
      tiltedCrtError (u N) (w N)
          (simplexMobiusExpr W (R_scale Y N) N P_F)
          (simplexMobiusExpr W (R_scale X N) N P_U)
          (simplexMobiusExpr W (R_scale ρ_V N) N P_V) * (Real.log (N : ℝ)) ^ k
          ≤ (C_err * (N : ℝ) ^ (2 * (Y + ρ_V)) * (1 + Real.log (N : ℝ)) ^ (4 * k)) *
              (Real.log (N : ℝ)) ^ k :=
            mul_le_mul_of_nonneg_right hbase hlogk_pos.le
      _ = C_err * (N : ℝ) ^ (2 * (Y + ρ_V)) *
            ((1 + Real.log (N : ℝ)) ^ (4 * k) * (Real.log (N : ℝ)) ^ k) := by ring
      _ ≤ C_err * (N : ℝ) ^ (2 * (Y + ρ_V)) *
            ((2 / δ) ^ (5 * k) * (N : ℝ) ^ (((5 * k : ℕ) : ℝ) * δ)) :=
            mul_le_mul_of_nonneg_left hlog_pow_le
              (mul_nonneg hCerr_nn (Real.rpow_nonneg hN_pos.le _))
      _ = (C_err * (2 / δ) ^ (5 * k)) *
            ((N : ℝ) ^ (2 * (Y + ρ_V)) * (N : ℝ) ^ (((5 * k : ℕ) : ℝ) * δ)) := by ring
      _ ≤ (C_err * (2 / δ) ^ (5 * k)) * (N : ℝ) ^ (1 - η) :=
            mul_le_mul_of_nonneg_left hrpow_le (by positivity)
      _ = C_err * (2 / δ) ^ (5 * k) * (N : ℝ) ^ (1 - η) := by ring
  have hstep2 : C_err * (2 / δ) ^ (5 * k) * (N : ℝ) ^ (1 - η) <
      K * (N : ℝ) ^ (1 - η) := by
    dsimp [K]
    have hpow_pos : 0 < (2 / δ) ^ (5 * k) * (N : ℝ) ^ (1 - η) :=
      mul_pos (by positivity) (Real.rpow_pos_of_pos hN_pos _)
    nlinarith
  have hN_gt_K : (K / ε) ^ (1 / η) < (N : ℝ) := (le_max_right _ _).trans_lt hN_gt_X0
  have hKdiv_lt : K / ε < (N : ℝ) ^ η := by
    have hKdiv_pos : 0 < K / ε := div_pos hK_pos hε
    have hrp := Real.rpow_lt_rpow (Real.rpow_nonneg hKdiv_pos.le _) hN_gt_K hη_pos
    rw [← Real.rpow_mul hKdiv_pos.le, one_div_mul_cancel (ne_of_gt hη_pos),
      Real.rpow_one] at hrp
    exact hrp
  have hstep3 : K * (N : ℝ) ^ (1 - η) < ε * (N : ℝ) := by
    have hK_lt : K < ε * (N : ℝ) ^ η := by
      have := (div_lt_iff₀ hε).mp hKdiv_lt
      linarith
    have hr1 : 0 < (N : ℝ) ^ (1 - η) := Real.rpow_pos_of_pos hN_pos _
    calc
      K * (N : ℝ) ^ (1 - η) < (ε * (N : ℝ) ^ η) * (N : ℝ) ^ (1 - η) :=
        mul_lt_mul_of_pos_right hK_lt hr1
      _ = ε * ((N : ℝ) ^ η * (N : ℝ) ^ (1 - η)) := by ring
      _ = ε * (N : ℝ) := by
        rw [← Real.rpow_add hN_pos, show η + (1 - η) = 1 by ring, Real.rpow_one]
  exact (hstep1.trans_lt hstep2).trans hstep3

/-! ### Part 4: Concrete Profile Breakthrough Reductions (`H₁ ≤ 162, 158, 156`) -/

/-- **End-to-End Concrete Simplex-Truncated Probed Sieve Theorem (`H₁ ≤ g`)**:
Instantiates `boundedPrimeGapAtMost_of_growing_tiltedProbe_sieve` on the concrete `N`-dependent
profile triple `(concreteEF, concreteEU, concreteEV)` with exponents `0 < X ≤ Y`, `0 < ρ_V`, and
`2 * (Y + ρ_V) < 1`. All structural side-conditions — `TotalModulusWellFormed`, `1 ≤ L_V N`,
`max (L_F N) (L_U N) < N`, `u^2 + w^2 = 1`, and `tiltedCrtError = o(N / (log N)^k)` — are proved
**unconditionally** inside the theorem, isolating solely:
1. Selberg/harmonic ordinary main-term upper convergence `≤ (I_ord + δ) / (log N)^k`;
2. Selberg/harmonic prime-erased main-term lower convergence `≥ (J_prime - δ) * (N / (log N)^k)`;
3. Prime-in-AP discrepancy `≤ δ * (N / (log N)^k)` at combined prime modulus `N^{X + Y}`,
for `δ = (J_prime - I_ord) / 4 > 0`. -/
theorem boundedPrimeGapAtMost_of_concreteSimplexProfile
    {k : ℕ} (h : Fin k → ℕ) (hinj : Function.Injective h) (g : ℕ) (hdiam : ∀ i : Fin k, h i ≤ g)
    {W : ℕ} (hW : 1 ≤ W) (b₀ : ℕ) (hadm : ∀ i : Fin k, Nat.Coprime W (b₀ + h i))
    {u w : ℝ} (huw : u ^ 2 + w ^ 2 = 1)
    {X Y ρ_V : ℝ} (hX : 0 < X) (hXY : X ≤ Y) (hρ : 0 < ρ_V) (hsub : 2 * (Y + ρ_V) < 1)
    (c₀ c₁ c₂ d₀ d₁ d₂ c_star b_L b_H : ℝ)
    {I_ord J_prime : ℝ} (hexcess : I_ord < J_prime)
    (hord_conv : ∀ᶠ N : ℕ in Filter.atTop,
      tiltedOrdinaryForm u w W b₀ h
        (concreteEF k W Y c₀ c₁ c₂ N)
        (concreteEU k W X d₀ d₁ d₂ N)
        (concreteEV k W ρ_V c_star b_L b_H N) ≤
      (I_ord + (J_prime - I_ord) / 4) / (Real.log (N : ℝ)) ^ k)
    (hprime_conv : ∀ᶠ N : ℕ in Filter.atTop,
      (J_prime - (J_prime - I_ord) / 4) * ((N : ℝ) / (Real.log (N : ℝ)) ^ k) ≤
      ∑ i₀ : Fin k,
        (wheelPrimeCount W b₀ N h i₀ : ℝ) *
          primeErasedScoreForm W b₀ h i₀
            (concreteEF k W Y c₀ c₁ c₂ N)
            (concreteEU k W X d₀ d₁ d₂ N))
    (hdisc : ∃ᶠ N : ℕ in Filter.atTop,
      (∑ i₀ : Fin k,
        primeDiscrepancyError W b₀ N h i₀
          (concreteEF k W Y c₀ c₁ c₂ N)
          (concreteEU k W X d₀ d₁ d₂ N)) ≤
      ((J_prime - I_ord) / 4) * ((N : ℝ) / (Real.log (N : ℝ)) ^ k)) :
    BoundedPrimeGapAtMost 1 g := by
  let δ : ℝ := (J_prime - I_ord) / 4
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  have hY0 : 0 < Y := hX.trans_le hXY
  have hY1 : Y < 1 := by linarith
  have hX1 : X < 1 := hXY.trans_lt hY1
  have hcrt_ev : ∀ᶠ N : ℕ in Filter.atTop,
      tiltedCrtError u w
        (concreteEF k W Y c₀ c₁ c₂ N)
        (concreteEU k W X d₀ d₁ d₂ N)
        (concreteEV k W ρ_V c_star b_L b_H N) <
      δ * ((N : ℝ) / (Real.log (N : ℝ)) ^ k) :=
    tiltedCrtError_simplex_eventually_lt_sieveScale
      (fun _ => u) (fun _ => w) (fun _ => huw)
      hX.le hXY hρ.le hsub (by positivity) (by positivity) (by positivity)
      (abs_concretePolySimplexProfile_le hY0 c₀ c₁ c₂)
      (abs_concretePolySimplexProfile_le hX d₀ d₁ d₂)
      (abs_physicalProbeProfile_le hρ c_star b_L b_H)
      hδ_pos
  have hN3_ev : ∀ᶠ N : ℕ in Filter.atTop, 3 ≤ N :=
    Filter.eventually_atTop.mpr ⟨3, fun _ h => h⟩
  have hall_ev := ((hcrt_ev.and hord_conv).and hprime_conv).and hN3_ev
  refine boundedPrimeGapAtMost_of_growing_tiltedProbe_sieve h hinj g hdiam hW b₀ hadm
    (R_scale Y) (R_scale X) (R_scale ρ_V) (fun _ => u) (fun _ => w)
    (concreteEF k W Y c₀ c₁ c₂)
    (concreteEU k W X d₀ d₁ d₂)
    (concreteEV k W ρ_V c_star b_L b_H) ?_
  refine (hdisc.and_eventually hall_ev).mono fun N ⟨hd_le, ⟨⟨⟨hcrt_lt, hord_le⟩, hpr_ge⟩, hN3⟩⟩ => ?_
  have hN2 : 2 ≤ N := by omega
  refine ⟨one_le_R_scale ρ_V N, huw,
    max_lt (R_scale_lt_self hY0.le hY1 hN2) (R_scale_lt_self hX.le hX1 hN2),
    totalModulusWellFormed_simplexMobiusExpr W (R_scale Y N) N _,
    totalModulusWellFormed_simplexMobiusExpr W (R_scale X N) N _,
    totalModulusWellFormed_simplexMobiusExpr W (R_scale ρ_V N) N _, ?_⟩
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hN_ord :
      (N : ℝ) * tiltedOrdinaryForm u w W b₀ h
        (concreteEF k W Y c₀ c₁ c₂ N)
        (concreteEU k W X d₀ d₁ d₂ N)
        (concreteEV k W ρ_V c_star b_L b_H N) ≤
      (I_ord + δ) * ((N : ℝ) / (Real.log (N : ℝ)) ^ k) := by
    calc
      (N : ℝ) * tiltedOrdinaryForm u w W b₀ h
          (concreteEF k W Y c₀ c₁ c₂ N)
          (concreteEU k W X d₀ d₁ d₂ N)
          (concreteEV k W ρ_V c_star b_L b_H N)
          ≤ (N : ℝ) * ((I_ord + δ) / (Real.log (N : ℝ)) ^ k) :=
            mul_le_mul_of_nonneg_left hord_le hN_nn
      _ = (I_ord + δ) * ((N : ℝ) / (Real.log (N : ℝ)) ^ k) := by ring
  have hgap : (I_ord + δ) * ((N : ℝ) / (Real.log (N : ℝ)) ^ k) +
      δ * ((N : ℝ) / (Real.log (N : ℝ)) ^ k) +
      (J_prime - I_ord) / 4 * ((N : ℝ) / (Real.log (N : ℝ)) ^ k) =
      (J_prime - (J_prime - I_ord) / 4) * ((N : ℝ) / (Real.log (N : ℝ)) ^ k) := by
    dsimp [δ]; ring
  linarith

/-- Concrete simplex-truncated probed sieve reduction for `H₁ ≤ 162` (`k = 36`, wheel `(210, 11)`),
with `TotalModulusWellFormed` and sub-scale `tiltedCrtError` discharged unconditionally. -/
theorem boundedPrimeGapAtMost_162_of_concreteSimplex36
    {u w : ℝ} (huw : u ^ 2 + w ^ 2 = 1)
    {X Y ρ_V : ℝ} (hX : 0 < X) (hXY : X ≤ Y) (hρ : 0 < ρ_V) (hsub : 2 * (Y + ρ_V) < 1)
    (c₀ c₁ c₂ d₀ d₁ d₂ c_star b_L b_H : ℝ)
    {I_ord J_prime : ℝ} (hexcess : I_ord < J_prime)
    (hord_conv : ∀ᶠ N : ℕ in Filter.atTop,
      tiltedOrdinaryForm u w 210 11 narrowTuple36Vec
        (concreteEF 36 210 Y c₀ c₁ c₂ N)
        (concreteEU 36 210 X d₀ d₁ d₂ N)
        (concreteEV 36 210 ρ_V c_star b_L b_H N) ≤
      (I_ord + (J_prime - I_ord) / 4) / (Real.log (N : ℝ)) ^ 36)
    (hprime_conv : ∀ᶠ N : ℕ in Filter.atTop,
      (J_prime - (J_prime - I_ord) / 4) * ((N : ℝ) / (Real.log (N : ℝ)) ^ 36) ≤
      ∑ i₀ : Fin 36,
        (wheelPrimeCount 210 11 N narrowTuple36Vec i₀ : ℝ) *
          primeErasedScoreForm 210 11 narrowTuple36Vec i₀
            (concreteEF 36 210 Y c₀ c₁ c₂ N)
            (concreteEU 36 210 X d₀ d₁ d₂ N))
    (hdisc : ∃ᶠ N : ℕ in Filter.atTop,
      (∑ i₀ : Fin 36,
        primeDiscrepancyError 210 11 N narrowTuple36Vec i₀
          (concreteEF 36 210 Y c₀ c₁ c₂ N)
          (concreteEU 36 210 X d₀ d₁ d₂ N)) ≤
      ((J_prime - I_ord) / 4) * ((N : ℝ) / (Real.log (N : ℝ)) ^ 36)) :
    BoundedPrimeGapAtMost 1 162 :=
  boundedPrimeGapAtMost_of_concreteSimplexProfile
    narrowTuple36Vec injective_narrowTuple36Vec 162 narrowTuple36Vec_le_162
    (by norm_num) 11 admissible210_narrowTuple36Vec huw hX hXY hρ hsub
    c₀ c₁ c₂ d₀ d₁ d₂ c_star b_L b_H hexcess hord_conv hprime_conv hdisc

/-- Concrete simplex-truncated probed sieve reduction for `H₁ ≤ 158` (`k = 35`, wheel `(210, 11)`),
with `TotalModulusWellFormed` and sub-scale `tiltedCrtError` discharged unconditionally. -/
theorem boundedPrimeGapAtMost_158_of_concreteSimplex35
    {u w : ℝ} (huw : u ^ 2 + w ^ 2 = 1)
    {X Y ρ_V : ℝ} (hX : 0 < X) (hXY : X ≤ Y) (hρ : 0 < ρ_V) (hsub : 2 * (Y + ρ_V) < 1)
    (c₀ c₁ c₂ d₀ d₁ d₂ c_star b_L b_H : ℝ)
    {I_ord J_prime : ℝ} (hexcess : I_ord < J_prime)
    (hord_conv : ∀ᶠ N : ℕ in Filter.atTop,
      tiltedOrdinaryForm u w 210 11 narrowTuple35Vec
        (concreteEF 35 210 Y c₀ c₁ c₂ N)
        (concreteEU 35 210 X d₀ d₁ d₂ N)
        (concreteEV 35 210 ρ_V c_star b_L b_H N) ≤
      (I_ord + (J_prime - I_ord) / 4) / (Real.log (N : ℝ)) ^ 35)
    (hprime_conv : ∀ᶠ N : ℕ in Filter.atTop,
      (J_prime - (J_prime - I_ord) / 4) * ((N : ℝ) / (Real.log (N : ℝ)) ^ 35) ≤
      ∑ i₀ : Fin 35,
        (wheelPrimeCount 210 11 N narrowTuple35Vec i₀ : ℝ) *
          primeErasedScoreForm 210 11 narrowTuple35Vec i₀
            (concreteEF 35 210 Y c₀ c₁ c₂ N)
            (concreteEU 35 210 X d₀ d₁ d₂ N))
    (hdisc : ∃ᶠ N : ℕ in Filter.atTop,
      (∑ i₀ : Fin 35,
        primeDiscrepancyError 210 11 N narrowTuple35Vec i₀
          (concreteEF 35 210 Y c₀ c₁ c₂ N)
          (concreteEU 35 210 X d₀ d₁ d₂ N)) ≤
      ((J_prime - I_ord) / 4) * ((N : ℝ) / (Real.log (N : ℝ)) ^ 35)) :
    BoundedPrimeGapAtMost 1 158 :=
  boundedPrimeGapAtMost_of_concreteSimplexProfile
    narrowTuple35Vec injective_narrowTuple35Vec 158 narrowTuple35Vec_le_158
    (by norm_num) 11 admissible210_narrowTuple35Vec huw hX hXY hρ hsub
    c₀ c₁ c₂ d₀ d₁ d₂ c_star b_L b_H hexcess hord_conv hprime_conv hdisc

/-- Concrete simplex-truncated probed sieve reduction for `H₁ ≤ 156` (`k = 34`, wheel `(210, 167)`),
with `TotalModulusWellFormed` and sub-scale `tiltedCrtError` discharged unconditionally. -/
theorem boundedPrimeGapAtMost_156_of_concreteSimplex34
    {u w : ℝ} (huw : u ^ 2 + w ^ 2 = 1)
    {X Y ρ_V : ℝ} (hX : 0 < X) (hXY : X ≤ Y) (hρ : 0 < ρ_V) (hsub : 2 * (Y + ρ_V) < 1)
    (c₀ c₁ c₂ d₀ d₁ d₂ c_star b_L b_H : ℝ)
    {I_ord J_prime : ℝ} (hexcess : I_ord < J_prime)
    (hord_conv : ∀ᶠ N : ℕ in Filter.atTop,
      tiltedOrdinaryForm u w 210 167 narrowTuple34Vec
        (concreteEF 34 210 Y c₀ c₁ c₂ N)
        (concreteEU 34 210 X d₀ d₁ d₂ N)
        (concreteEV 34 210 ρ_V c_star b_L b_H N) ≤
      (I_ord + (J_prime - I_ord) / 4) / (Real.log (N : ℝ)) ^ 34)
    (hprime_conv : ∀ᶠ N : ℕ in Filter.atTop,
      (J_prime - (J_prime - I_ord) / 4) * ((N : ℝ) / (Real.log (N : ℝ)) ^ 34) ≤
      ∑ i₀ : Fin 34,
        (wheelPrimeCount 210 167 N narrowTuple34Vec i₀ : ℝ) *
          primeErasedScoreForm 210 167 narrowTuple34Vec i₀
            (concreteEF 34 210 Y c₀ c₁ c₂ N)
            (concreteEU 34 210 X d₀ d₁ d₂ N))
    (hdisc : ∃ᶠ N : ℕ in Filter.atTop,
      (∑ i₀ : Fin 34,
        primeDiscrepancyError 210 167 N narrowTuple34Vec i₀
          (concreteEF 34 210 Y c₀ c₁ c₂ N)
          (concreteEU 34 210 X d₀ d₁ d₂ N)) ≤
      ((J_prime - I_ord) / 4) * ((N : ℝ) / (Real.log (N : ℝ)) ^ 34)) :
    BoundedPrimeGapAtMost 1 156 :=
  boundedPrimeGapAtMost_of_concreteSimplexProfile
    narrowTuple34Vec injective_narrowTuple34Vec 156 narrowTuple34Vec_le_156
    (by norm_num) 167 (by decide) huw hX hXY hρ hsub
    c₀ c₁ c₂ d₀ d₁ d₂ c_star b_L b_H hexcess hord_conv hprime_conv hdisc

end TruthMines.TwinPrimeParityBarrier
