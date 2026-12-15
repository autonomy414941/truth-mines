module

public import TruthMines.TwinPrimeParityBarrier.PascadiSignedIntervalBridgeAndUnified39_200Regime
public import TruthMines.Core.NumberTheory.Arith.Prime.Tauberian
public import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Pascadi Product-Weight Theorem 5.4 Sieve Bridge, Exact 4-Term Hardy–Littlewood Parity Identity, Unconditional PNT Discharge of `hrough_oneVar`, and Unified `θ_E = 39/200` (`R₃ = 0`) Master Reductions

This module resolves all four structural and specification questions raised on the
`CenteredCollarDiscrepancyAndDirichletTwistDischarge` and
`PascadiSignedIntervalBridgeAndUnified39_200Regime` layers:

1. **Part 1 — Faithful Pascadi (`arXiv:2505.00653`, Definition 5.1 & Theorem 5.4, pp. 27–28)
   Product-Weight Sieve Bridge (`InPascadiDWellNat`, `siftedTwinCandidates_ge_of_pascadiProductWeights`,
   `pascadiProductIntervalDiscrepancy_eq_commonCollar_add_differences`)**:
   - Formalizes Pascadi's exact well-factorable squarefree support `InPascadiDWellNat D d`
     (`p₁ ⋯ p_{j-1} p_j^2 ≤ D` for every prime factor `p_j ∣ d`, where `p₁ > ⋯ > p_r`) and proves
     the exact collar factorization `InPascadiDWellNat D (p₁ * c) ↔ p₁^2 ≤ D ∧ InPascadiDWellNat (D / p₁) c`
     when `p₁` exceeds all prime factors of `c` (`inPascadiDWellNat_mul_prime_iff`).
   - Formalizes `p₁`-dependent product weights `lamProd j p₁ c` (`λ_{j, p₁ * c}`) with the
     absolute-value sign outside both `p₁ ∈ [P₁, P₂)` and `c` (`pascadiProductIntervalDiscrepancy`),
     exact `π_win(D, N) / φ(p₁ * c)` main-term evaluation (`pascadiTotientMainTerm`), and the
     interval-common vs. per-`p₁` quotient-support boundary decomposition
     (`pascadiProductIntervalDiscrepancy_eq_commonCollar_add_differences`).

2. **Part 2 — Exact 4-Term Hardy–Littlewood Parity-Slice Identity for
   `centeredCrossingCollarPrimeDiscrepancy` (`centeredCrossingCollarPrimeDiscrepancy_eq_hlParitySlices`)**:
   - Proves for `2 ≤ z`, `1 ≤ E₀`, `z ≤ D` that
     `centeredCrossingCollarPrimeDiscrepancy C₂ z E₀ D N =
       (roughOneVarOmegaSlice 1 - |T|) + (|S_{Ω=2}| - roughOneVarOmegaSlice 2) -
       (|S_{Ω=3}| - roughOneVarOmegaSlice 3) -
       (regimeIShiftedPrimeSum - regimeIOneVarLiouvilleModel)`,
     demonstrating that when `|T| = 0`, `centeredCrossingCollarPrimeDiscrepancy` carries the full
     `+roughOneVarOmegaSlice 1 ≈ +1.000 * W` twin-prime main term rather than vanishing, so bounding
     it by `(86 / 1000) * W` genuinely encodes Selberg's parity barrier.

3. **Part 3 — Unconditional First-Principles PNT + Mertens Discharge of `hrough_oneVar`
   (`tendsto_primeCounting_mul_log_div`, `tendsto_sum_prime_inv_rpow`,
   `eventually_roughOneVarLiouvilleModel_le_neg_85_div_1000`,
   `twinPrimeConjecture_of_centeredCollarDiscrepancy_and_twoPointMeanSquare_noRoughHyp`)**:
   - Derives the classical Prime Number Theorem `(log n / n) * π(n) → 1` unconditionally from
     `Mathlib.NumberTheory.LSeries.Nonvanishing` (`riemannZeta_ne_zero_of_one_le_re`) and
     `TruthMines.Core.NumberTheory.Arith.Prime.Tauberian`, deduces `∑_{N^a < p ≤ N^b} 1/p → log(b/a)`,
     and proves `roughOneVarLiouvilleModel C₂ ⌊N^{27/100}⌋₊ ⌊N^{27/100}⌋₊ N ≤ -(85 / 1000) * W`
     unconditionally for all `C₂ > 0` via 10,000-mesh / 200-mesh dyadic log-Riemann sums, completely
     eliminating `hrough_oneVar` from the centered-collar master reductions.

4. **Part 4 — Unified End-to-End `θ_E = 39/200` (`R₃ = 0`) Master Theorems With Explicit `18 * ε_P`
   Pascadi Retreat Allocation on a Single `∃ᶠ N` Subsequence**:
   - Combines `R₃ = 0` (`E₀ = R_scale (39 / 200) N`), sub-BV Type-I level `X^{49/100}`, explicit
     `18 * ε_P * W` (`0 ≤ ε_P ≤ 1 / 5000`) Pascadi retreated-level budgeting, and zero `hrough_oneVar`
     hypothesis on a single `∃ᶠ N : ℕ in Filter.atTop` subsequence across four master theorems:
     `twinPrimeConjecture_of_unified39_200_R3Zero_with_epsPRetreat_core`,
     `twinPrimeConjecture_at_39_200_R3Zero_with_epsPRetreat_and_bilinearR1R2`,
     `twinPrimeConjecture_at_39_200_R3Zero_with_epsPRetreat_and_centeredCollar`, and
     `twinPrimeConjecture_at_39_200_R3Zero_of_dirichletTwist_randomWalk_and_centeredCollar`.

5. **Part 5 — Concrete Pascadi Variable-Level Partition & Non-Vacuity Witness, Two-Way Centered
   vs. Un-Centered & Reverse-Engineered Parity Transfer, Twin-Prime-Free Composite `(M, r)`
   Decomposition of `centeredCrossingCollarPrimeDiscrepancy` at `R₃ = 0`, and Fully Wired
   End-to-End `∀ᶠ N` Quantitative & `∃ᶠ N` `TwinPrimeConjecture` Master Theorems**:
   - Defines Pascadi's concrete discrete collar partition `pascadiCollarPartition K_col N` across
     `[1/7, 27/100]` and concave variable distribution levels `pascadiBaseLevel ε_P N` and
     `pascadiCollarLevel K_col ε_P N`, proving `p₁ ^ 2 ≤ D_col j ≤ N^{ϑ(log p₁ / log N) - ε_P/2}`
     (`eventually_pascadiCollarPartition_and_levels_valid`) and constructing an explicit nontrivial
     1-step Brun product-weight witness (`pascadiOneStepLowerWeight`, `pascadiOneStepCollarUpperWeight`,
     `eventually_pascadiProductWeights_concrete_witness_nonvacuous`) satisfying every hypothesis of
     `siftedTwinCandidates_ge_of_pascadiProductWeights`.
   - Formalizes both directions between centered `Δ_collar` and un-centered `M₁ + ∑ R_k`
     (`crossingCollarPrimeSum_le_of_centeredDiscrepancy` vs.
     `centeredCrossingCollarPrimeDiscrepancy_le_of_crossingCollarPrimeSum` with explicit model
     lower-bound parameter `c_lo`), plus the exact reverse-engineered centered-collar twin-prime
     identity (`two_mul_twinPrimes_eq_sieveSurplus_sub_roughModel_sub_centeredCollar_sub_regIDiscrepancy`)
     and quantitative twin-deficit parity obstruction
     (`centeredCollar_lower_bound_of_twinPrimes_upper_bound`).
   - Proves the exact `R₃ = 0` (`N + 2 ≤ E₀ * z ^ 3`) composite-only decomposition
     `centeredCrossingCollarPrimeDiscrepancy = centeredBilinearR12Discrepancy -
      centeredRegimeIZeroSliceDiscrepancy + (crossingCollarR2DiagSum - bilinearR2DiagOneVarModel)`
     (`centeredCrossingCollarPrimeDiscrepancy_eq_centeredBilinearR12_at_R3Zero`), certifies strict
     compositeness `¬ Nat.Prime (M * r)` and `¬ Nat.Prime n` on every term
     (`not_prime_of_mem_regimeIZeroSlice`, `not_prime_mul_of_mem_bilinearR12Support`) so zero twin
     primes appear on the right-hand side, discharges `bilinearR2DiagOneVarModel = o(W)`
     unconditionally (`eventually_abs_bilinearR2DiagOneVarModel_39_200_lt_twinSieveScale`), and
     wires both `siftedTwinCandidates_ge_of_pascadiProductWeights` and `centeredBilinearR12Discrepancy`
     into the culminating `∀ᶠ N` quantitative window lower bound
     `eventually_twinPrimesInWindow_ge_at_39_200_R3Zero_of_pascadiProductWeights_and_centeredBilinearR12`
     and `∃ᶠ N` master theorem
     `twinPrimeConjecture_at_39_200_R3Zero_of_pascadiProductWeights_and_centeredBilinearR12`.
-/

@[expose] public noncomputable section

namespace TruthMines.TwinPrimeParityBarrier

open Filter Topology ArithmeticFunction
open scoped BigOperators Classical LSeries.notation

/-! ### Part 1: Pascadi (`arXiv:2505.00653`, Definition 5.1 & Theorem 5.4, p. 28) Exact `D_well`
Support, `p₁`-Dependent Product-Weight Signed Interval Discrepancy, `π_win(D, N) / φ(p₁ * c)`
Main Term, and Interval-Common Weight Substitution Boundary -/

/-- **Squarefree Iwaniec-Weight Subset `𝒟_well(D) ∩ {squarefree}` of Pascadi Definition 5.1
(`arXiv:2505.00653`, p. 27)**:
A positive squarefree integer `d = p₁ p₂ ⋯ p_r` (`p₁ > p₂ > ⋯ > p_r` primes) satisfies the
well-factorable inequalities iff for every `1 ≤ j ≤ r`, `p₁ ⋯ p_{j-1} p_j^2 ≤ D`. Note that Pascadi
Definition 5.1 itself allows repeated prime factors (e.g. `9 ∈ 𝒟_well(27)`); that general set
`InPascadiDWellGeneral` and the zero-difference restriction for squarefree linear-sieve weights are
formalized in `BilinearR12CauchySchwarzAndSubBVSwitching.lean`. -/
def InPascadiDWellNat (D d : ℕ) : Prop :=
  1 ≤ d ∧ Squarefree d ∧
    ∀ p ∈ d.primeFactors, (∏ q ∈ d.primeFactors.filter (fun q => p < q), q) * p ^ 2 ≤ D

theorem inPascadiDWellNat_one {D : ℕ} (_hD : 1 ≤ D) : InPascadiDWellNat D 1 := by
  refine ⟨le_rfl, squarefree_one, ?_⟩
  intro p hp
  simp at hp

theorem InPascadiDWellNat.mono {D₁ D₂ d : ℕ} (hD : D₁ ≤ D₂) (hw : InPascadiDWellNat D₁ d) :
    InPascadiDWellNat D₂ d :=
  ⟨hw.1, hw.2.1, fun p hp => (hw.2.2 p hp).trans hD⟩

private lemma prod_primeFactors_gt_mul_self_eq_of_minFac
    {d : ℕ} (hd2 : 2 ≤ d) (hsq : Squarefree d) :
    (∏ q ∈ d.primeFactors.filter (fun q => d.minFac < q), q) * d.minFac = d := by
  have hd0 : d ≠ 0 := by omega
  have hmin_pr : Nat.Prime d.minFac := Nat.minFac_prime (by omega)
  have hmin_mem : d.minFac ∈ d.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hmin_pr, Nat.minFac_dvd d, hd0⟩
  have hpart :
      insert d.minFac (d.primeFactors.filter (fun q => d.minFac < q)) = d.primeFactors := by
    ext q
    simp only [Finset.mem_insert, Finset.mem_filter]
    constructor
    · rintro (rfl | ⟨hq, _⟩)
      · exact hmin_mem
      · exact hq
    · intro hq
      rcases Nat.mem_primeFactors.mp hq with ⟨hq_pr, hq_dvd, _⟩
      have hle : d.minFac ≤ q := Nat.minFac_le_of_dvd hq_pr.two_le hq_dvd
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨hq, hlt⟩
  have hnot_in : d.minFac ∉ d.primeFactors.filter (fun q => d.minFac < q) := by
    simp
  have hprod := Nat.prod_primeFactors_of_squarefree hsq
  rw [← hpart, Finset.prod_insert hnot_in, mul_comm] at hprod
  exact hprod

/-- Every `d ∈ D_well(D)` (`1 ≤ D`) satisfies `d ≤ D`. -/
theorem InPascadiDWellNat.le {D d : ℕ} (hD : 1 ≤ D) (hw : InPascadiDWellNat D d) : d ≤ D := by
  rcases hw with ⟨hd1, hsq, hcond⟩
  rcases eq_or_lt_of_le hd1 with h1 | hd2
  · omega
  · have hd0 : d ≠ 0 := by omega
    have hmin_pr : Nat.Prime d.minFac := Nat.minFac_prime (by omega)
    have hmin_mem : d.minFac ∈ d.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hmin_pr, Nat.minFac_dvd d, hd0⟩
    have hstep := hcond d.minFac hmin_mem
    have hprod := prod_primeFactors_gt_mul_self_eq_of_minFac hd2 hsq
    have hmin_pos : 1 ≤ d.minFac := hmin_pr.pos
    calc
      d = d * 1 := (mul_one d).symm
      _ ≤ d * d.minFac := Nat.mul_le_mul_left d hmin_pos
      _ = ((∏ q ∈ d.primeFactors.filter (fun q => d.minFac < q), q) * d.minFac) * d.minFac := by
            rw [hprod]
      _ = (∏ q ∈ d.primeFactors.filter (fun q => d.minFac < q), q) * d.minFac ^ 2 := by ring
      _ ≤ D := hstep

/-- **Exact Recursive Buchstab Characterization of `InPascadiDWellNat` (`p₁ * c ∈ D_well(D)`)**:
For any prime `p₁` and `< p₁`-smooth positive integer `c`, `p₁ * c` lies in `D_well(D)` if and only
if `p₁ ^ 2 ≤ D` and `c ∈ D_well(D / p₁)`. -/
theorem inPascadiDWellNat_mul_prime_iff
    {D p₁ c : ℕ} (hp₁ : Nat.Prime p₁) (hc1 : 1 ≤ c)
    (hsm : ∀ q : ℕ, Nat.Prime q → q ∣ c → q < p₁) :
    InPascadiDWellNat D (p₁ * c) ↔ p₁ ^ 2 ≤ D ∧ InPascadiDWellNat (D / p₁) c := by
  have hcop : Nat.Coprime p₁ c :=
    hp₁.coprime_iff_not_dvd.mpr fun hdvd => Nat.lt_irrefl p₁ (hsm p₁ hp₁ hdvd)
  have hpf_mul : (p₁ * c).primeFactors = insert p₁ c.primeFactors := by
    rw [Nat.Coprime.primeFactors_mul hcop, hp₁.primeFactors, Finset.singleton_union]
  have hp₁_not_c : p₁ ∉ c.primeFactors := by
    intro hmem
    rcases Nat.mem_primeFactors.mp hmem with ⟨_, hdvd, _⟩
    exact Nat.lt_irrefl p₁ (hsm p₁ hp₁ hdvd)
  have hfilt_p₁ :
      ((p₁ * c).primeFactors).filter (fun q => p₁ < q) = ∅ := by
    rw [hpf_mul]
    ext q
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.notMem_empty, iff_false, not_and]
    rintro (rfl | hqc)
    · omega
    · rcases Nat.mem_primeFactors.mp hqc with ⟨hq_pr, hq_dvd, _⟩
      have := hsm q hq_pr hq_dvd
      omega
  have hfilt_lt : ∀ p ∈ c.primeFactors,
      ((p₁ * c).primeFactors).filter (fun q => p < q) =
        insert p₁ (c.primeFactors.filter (fun q => p < q)) := by
    intro p hp
    rcases Nat.mem_primeFactors.mp hp with ⟨hp_pr, hp_dvd, _⟩
    have hplt : p < p₁ := hsm p hp_pr hp_dvd
    rw [hpf_mul]
    ext q
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hqc, hpq⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hqc, hpq⟩
    · rintro (rfl | ⟨hqc, hpq⟩)
      · exact ⟨Or.inl rfl, hplt⟩
      · exact ⟨Or.inr hqc, hpq⟩
  constructor
  · rintro ⟨_, hsq_mul, hcond⟩
    have hsq_c : Squarefree c := ((Nat.squarefree_mul hcop).mp hsq_mul).2
    have hp₁_mem : p₁ ∈ (p₁ * c).primeFactors := by
      rw [hpf_mul]; exact Finset.mem_insert_self _ _
    have hp₁_sq : p₁ ^ 2 ≤ D := by
      have h := hcond p₁ hp₁_mem
      rwa [hfilt_p₁, Finset.prod_empty, one_mul] at h
    refine ⟨hp₁_sq, hc1, hsq_c, fun p hp => ?_⟩
    have hp_mem : p ∈ (p₁ * c).primeFactors := by
      rw [hpf_mul]; exact Finset.mem_insert_of_mem hp
    have hstep := hcond p hp_mem
    have hp₁_not_filt : p₁ ∉ c.primeFactors.filter (fun q => p < q) :=
      fun hm => hp₁_not_c (Finset.mem_filter.mp hm).1
    rw [hfilt_lt p hp, Finset.prod_insert hp₁_not_filt, mul_assoc] at hstep
    exact (Nat.le_div_iff_mul_le hp₁.pos).mpr (by rwa [mul_comm])
  · rintro ⟨hp₁_sq, _, hsq_c, hcond_c⟩
    refine ⟨Nat.mul_pos hp₁.pos hc1,
      (Nat.squarefree_mul hcop).mpr ⟨hp₁.squarefree, hsq_c⟩, ?_⟩
    intro p hp
    rw [hpf_mul, Finset.mem_insert] at hp
    rcases hp with rfl | hp_c
    · rw [hfilt_p₁, Finset.prod_empty, one_mul]; exact hp₁_sq
    · have hp₁_not_filt : p₁ ∉ c.primeFactors.filter (fun q => p < q) :=
        fun hm => hp₁_not_c (Finset.mem_filter.mp hm).1
      rw [hfilt_lt p hp_c, Finset.prod_insert hp₁_not_filt, mul_assoc]
      have hdiv := (Nat.le_div_iff_mul_le hp₁.pos).mp (hcond_c p hp_c)
      rwa [mul_comm] at hdiv

/-- **Pascadi Theorem 5.4 (`arXiv:2505.00653`, p. 28) Exact `< p₁`-Smooth Quotient Support**:
For distribution level `D_j` and collar prime `p₁`, consists of all odd squarefree `< p₁`-smooth
quotients `c ≤ D_j / p₁` (`c ∣ P(p₁)`) such that `d = p₁ * c ∈ D_well(D_j)` and `(d, -2) = 1`. -/
def pascadiQuotientSupport (D_j p₁ : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (D_j / p₁)).filter fun c =>
    c % 2 = 1 ∧ Squarefree c ∧
      (∀ q : ℕ, Nat.Prime q → q ∣ c → q < p₁) ∧
      InPascadiDWellNat D_j (p₁ * c)

/-- Arithmetic and totient-factorization properties of every `c ∈ pascadiQuotientSupport D_j p₁`
for an odd prime `p₁`. -/
theorem mem_pascadiQuotientSupport_props
    {D_j p₁ c : ℕ} (hp₁ : Nat.Prime p₁) (hp₁_odd : p₁ % 2 = 1)
    (hc : c ∈ pascadiQuotientSupport D_j p₁) :
    1 ≤ c ∧ p₁ * c ≤ D_j ∧ (p₁ * c) % 2 = 1 ∧ Nat.Coprime (p₁ * c) 2 ∧
      Nat.Coprime p₁ c ∧ Squarefree (p₁ * c) ∧ InPascadiDWellNat D_j (p₁ * c) ∧
      (p₁ * c).totient = (p₁ - 1) * c.totient := by
  unfold pascadiQuotientSupport at hc
  rcases Finset.mem_filter.mp hc with ⟨hc_icc, hc_odd, hc_sq, hc_sm, hwell⟩
  rcases Finset.mem_Icc.mp hc_icc with ⟨hc1, hc_hi⟩
  have hprod_le : p₁ * c ≤ D_j := by
    have := (Nat.le_div_iff_mul_le hp₁.pos).mp hc_hi
    rwa [mul_comm] at this
  have hprod_odd : (p₁ * c) % 2 = 1 := by rw [Nat.mul_mod, hp₁_odd, hc_odd]
  have hcop2 : Nat.Coprime (p₁ * c) 2 :=
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr fun ⟨k, hk⟩ => by omega).symm
  have hcop : Nat.Coprime p₁ c :=
    hp₁.coprime_iff_not_dvd.mpr fun hdvd => Nat.lt_irrefl p₁ (hc_sm p₁ hp₁ hdvd)
  have hsq_mul : Squarefree (p₁ * c) := (Nat.squarefree_mul hcop).mpr ⟨hp₁.squarefree, hc_sq⟩
  have htot : (p₁ * c).totient = (p₁ - 1) * c.totient := by
    rw [Nat.totient_mul hcop, Nat.totient_prime hp₁]
  exact ⟨hc1, hprod_le, hprod_odd, hcop2, hcop, hsq_mul, hwell, htot⟩

/-- Prime window count `π_win(D, N) = #((D, N] ∩ ℙ)`. -/
def pascadiPrimeWindowCount (D N : ℕ) : ℝ :=
  (((Finset.Ioc D N).filter Nat.Prime).card : ℝ)

/-- **Pascadi Theorem 5.4 Exact `π_win(D, N) / φ(d)` Main Term**. -/
def pascadiTotientMainTerm (D N d : ℕ) : ℝ :=
  pascadiPrimeWindowCount D N / (d.totient : ℝ)

theorem pascadiTotientMainTerm_mul_prime_eq
    {D_j p₁ c : ℕ} (D N : ℕ) (hp₁ : Nat.Prime p₁) (hp₁_odd : p₁ % 2 = 1)
    (hc : c ∈ pascadiQuotientSupport D_j p₁) :
    pascadiTotientMainTerm D N (p₁ * c) =
      pascadiPrimeWindowCount D N / (((p₁ - 1 : ℕ) : ℝ) * (c.totient : ℝ)) := by
  have htot := (mem_pascadiQuotientSupport_props hp₁ hp₁_odd hc).2.2.2.2.2.2.2
  unfold pascadiTotientMainTerm
  rw [htot, Nat.cast_mul]

/-- Base well-factorable odd modulus support `d ∈ [1, D₀] ∩ D_well(D₀)` (`(d, -2) = 1`). -/
def pascadiBaseSupport (D₀ : ℕ) : Finset ℕ :=
  (Finset.Icc 1 D₀).filter fun d => d % 2 = 1 ∧ InPascadiDWellNat D₀ d

/-- **Pascadi Theorem 5.4 Base Signed Linear-Sieve Discrepancy** (`d ∈ D_well(D₀)`, `(d, -2) = 1`). -/
def pascadiBaseSignedDiscrepancy (D₀ D N : ℕ) (lamMinus : ℕ → ℝ) : ℝ :=
  ∑ d ∈ pascadiBaseSupport D₀,
    lamMinus d *
      ((((Finset.Ioc D N).filter (fun p => Nat.Prime p ∧ d ∣ (p + 2))).card : ℝ) -
        pascadiTotientMainTerm D N d)

/-- **Pascadi Theorem 5.4 (`arXiv:2505.00653`, p. 28) Exact Product-Weight Signed Interval
Discrepancy**:
Evaluates the product linear-sieve weight `lamProd (p₁ * c)` across `p₁ ∈ [P_lo, P_hi) ∩ ℙ` and
`c ∈ pascadiQuotientSupport D_j p₁` against `π_win(D, N; p₁ * c, -2) - π_win(D, N) / φ(p₁ * c)`,
preserving `p₁`-dependence of both `lamProd (p₁ * c)` and the `< p₁`-smooth support `c ∣ P(p₁)` with
the absolute value taken outside both sums. -/
def pascadiProductSignedIntervalDiscrepancy
    (D_j P_lo P_hi D N : ℕ) (lamProd : ℕ → ℝ) : ℝ :=
  ∑ p₁ ∈ (Finset.Ico P_lo P_hi).filter Nat.Prime,
    ∑ c ∈ pascadiQuotientSupport D_j p₁,
      lamProd (p₁ * c) *
        ((((Finset.Ioc D N).filter (fun p => Nat.Prime p ∧ p₁ * c ∣ (p + 2))).card : ℝ) -
          pascadiTotientMainTerm D N (p₁ * c))

/-- **Pascadi Theorem 5.4 Product-Weight Signed Interval Sieve Lower Bound on
`siftedTwinCandidates`**:
Enforces odd well-factorable (`IsOddSplitWellFactorable`) `D_well`-supported linear-sieve weights
`lamMinus` (at level `D₀`) and `lamProd j` (evaluated directly at the product `p₁ * c` on
`pascadiQuotientSupport (D_col j) p₁` at level `D_col j`) and Pascadi's exact Euler-totient main
term `pascadiTotientMainTerm D N`. -/
theorem siftedTwinCandidates_ge_of_pascadiProductWeights
    {J_base J_col K_col z D N D₀ : ℕ} (P : ℕ → ℕ)
    (hP0 : 3 ≤ P 0) (hPK : P K_col = z) (hmono : ∀ j < K_col, P j ≤ P (j + 1))
    (lamMinus : ℕ → ℝ) (D_col : ℕ → ℕ) (lamProd : ℕ → ℕ → ℝ)
    (_hwf_base : IsOddSplitWellFactorable J_base (D₀ : ℝ) lamMinus)
    (_hsupp_base : ∀ d : ℕ, ¬ InPascadiDWellNat D₀ d → lamMinus d = 0)
    (_hwf_col : ∀ j ∈ Finset.range K_col,
      IsOddSplitWellFactorable J_col (D_col j : ℝ) (lamProd j))
    (_hsupp_col : ∀ j ∈ Finset.range K_col,
      ∀ d : ℕ, ¬ InPascadiDWellNat (D_col j) d → lamProd j d = 0)
    (hlow : ∀ p ∈ (Finset.Ioc D N).filter Nat.Prime,
      (∑ d ∈ pascadiBaseSupport D₀, if d ∣ (p + 2) then lamMinus d else 0) ≤
        if IsRough (P 0) (p + 2) then (1 : ℝ) else 0)
    (hhigh_nn : ∀ j ∈ Finset.range K_col,
      ∀ p₁ ∈ (Finset.Ico (P j) (P (j + 1))).filter Nat.Prime,
      ∀ p ∈ (Finset.Ioc D N).filter Nat.Prime,
        (0 : ℝ) ≤ ∑ c ∈ pascadiQuotientSupport (D_col j) p₁,
          if p₁ * c ∣ (p + 2) then lamProd j (p₁ * c) else 0)
    (hhigh_one : ∀ j ∈ Finset.range K_col,
      ∀ p₁ ∈ (Finset.Ico (P j) (P (j + 1))).filter Nat.Prime,
      ∀ p ∈ siftedTwinPrimeCollarSlice p₁ D N,
        (1 : ℝ) ≤ ∑ c ∈ pascadiQuotientSupport (D_col j) p₁,
          if p₁ * c ∣ (p + 2) then lamProd j (p₁ * c) else 0) :
    ((∑ d ∈ pascadiBaseSupport D₀, lamMinus d * pascadiTotientMainTerm D N d) -
      ∑ j ∈ Finset.range K_col,
        ∑ p₁ ∈ (Finset.Ico (P j) (P (j + 1))).filter Nat.Prime,
          ∑ c ∈ pascadiQuotientSupport (D_col j) p₁,
            lamProd j (p₁ * c) * pascadiTotientMainTerm D N (p₁ * c)) -
    (|pascadiBaseSignedDiscrepancy D₀ D N lamMinus| +
      ∑ j ∈ Finset.range K_col,
        |pascadiProductSignedIntervalDiscrepancy (D_col j) (P j) (P (j + 1)) D N (lamProd j)|) ≤
      ((siftedTwinCandidates z D N).card : ℝ) := by
  let P_win := (Finset.Ioc D N).filter Nat.Prime
  have hP0_2 : 2 ≤ P 0 := by omega
  have hbuch :
      ((siftedTwinCandidates z D N).card : ℝ) +
        ∑ j ∈ Finset.range K_col,
          ((siftedTwinPrimeIntervalSlice (P j) (P (j + 1)) D N).card : ℝ) =
      ((siftedTwinCandidates (P 0) D N).card : ℝ) := by
    exact_mod_cast siftedTwinCandidates_card_eq_base_sub_intervals P hP0_2 hPK hmono D N
  have hbase_filt : ∀ d : ℕ,
      P_win.filter (fun p => d ∣ (p + 2)) =
        (Finset.Ioc D N).filter (fun p => Nat.Prime p ∧ d ∣ (p + 2)) := by
    intro d; ext p; simp only [P_win, Finset.mem_filter]; tauto
  have hbase_le :
      (∑ d ∈ pascadiBaseSupport D₀,
        lamMinus d *
          (((Finset.Ioc D N).filter (fun p => Nat.Prime p ∧ d ∣ (p + 2))).card : ℝ)) ≤
      ((siftedTwinCandidates (P 0) D N).card : ℝ) := by
    have h1 : (∑ d ∈ pascadiBaseSupport D₀,
        lamMinus d * (((P_win.filter (fun p => d ∣ (p + 2))).card : ℝ))) =
        ∑ p ∈ P_win, ∑ d ∈ pascadiBaseSupport D₀, if d ∣ (p + 2) then lamMinus d else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← Finset.sum_filter]; simp [mul_comm]
    have h2 : (∑ p ∈ P_win, if IsRough (P 0) (p + 2) then (1 : ℝ) else 0) =
        ((siftedTwinCandidates (P 0) D N).card : ℝ) := by
      rw [← Finset.sum_filter]
      have hset : P_win.filter (fun p => IsRough (P 0) (p + 2)) =
          siftedTwinCandidates (P 0) D N := by
        ext p; simp only [P_win, siftedTwinCandidates, Finset.mem_filter]; tauto
      rw [hset]; simp
    simp_rw [← hbase_filt]
    rw [h1, ← h2]
    exact Finset.sum_le_sum hlow
  have hint_le : ∀ j ∈ Finset.range K_col,
      ((siftedTwinPrimeIntervalSlice (P j) (P (j + 1)) D N).card : ℝ) ≤
        (∑ p₁ ∈ (Finset.Ico (P j) (P (j + 1))).filter Nat.Prime,
          ∑ c ∈ pascadiQuotientSupport (D_col j) p₁,
            lamProd j (p₁ * c) * pascadiTotientMainTerm D N (p₁ * c)) +
        |pascadiProductSignedIntervalDiscrepancy (D_col j) (P j) (P (j + 1)) D N (lamProd j)| := by
    intro j hj
    rw [siftedTwinPrimeIntervalSlice_card, Nat.cast_sum]
    have hp₁_le : ∀ p₁ ∈ (Finset.Ico (P j) (P (j + 1))).filter Nat.Prime,
        ((siftedTwinPrimeCollarSlice p₁ D N).card : ℝ) ≤
          ∑ c ∈ pascadiQuotientSupport (D_col j) p₁,
            lamProd j (p₁ * c) *
              (((Finset.Ioc D N).filter (fun p => Nat.Prime p ∧ p₁ * c ∣ (p + 2))).card : ℝ) := by
      intro p₁ hp₁
      have hsub : siftedTwinPrimeCollarSlice p₁ D N ⊆ P_win := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hp_ioc, hpr, _⟩
        exact Finset.mem_filter.mpr ⟨hp_ioc, hpr⟩
      have h1 : ((siftedTwinPrimeCollarSlice p₁ D N).card : ℝ) ≤
          ∑ p ∈ siftedTwinPrimeCollarSlice p₁ D N,
            ∑ c ∈ pascadiQuotientSupport (D_col j) p₁,
              if p₁ * c ∣ (p + 2) then lamProd j (p₁ * c) else 0 := by
        calc ((siftedTwinPrimeCollarSlice p₁ D N).card : ℝ)
            = ∑ _p ∈ siftedTwinPrimeCollarSlice p₁ D N, (1 : ℝ) := by simp
          _ ≤ _ := Finset.sum_le_sum (hhigh_one j hj p₁ hp₁)
      have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub
        fun p hpP _ => hhigh_nn j hj p₁ hp₁ p hpP
      have h3 : (∑ p ∈ P_win,
          ∑ c ∈ pascadiQuotientSupport (D_col j) p₁,
            if p₁ * c ∣ (p + 2) then lamProd j (p₁ * c) else 0) =
          ∑ c ∈ pascadiQuotientSupport (D_col j) p₁,
            lamProd j (p₁ * c) *
              (((Finset.Ioc D N).filter (fun p => Nat.Prime p ∧ p₁ * c ∣ (p + 2))).card : ℝ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [← Finset.sum_filter, hbase_filt]; simp [mul_comm]
      exact (h1.trans h2).trans_eq h3
    have hsum_p₁ := Finset.sum_le_sum hp₁_le
    have hid :
        (∑ p₁ ∈ (Finset.Ico (P j) (P (j + 1))).filter Nat.Prime,
          ∑ c ∈ pascadiQuotientSupport (D_col j) p₁,
            lamProd j (p₁ * c) *
              (((Finset.Ioc D N).filter (fun p => Nat.Prime p ∧ p₁ * c ∣ (p + 2))).card : ℝ)) =
        (∑ p₁ ∈ (Finset.Ico (P j) (P (j + 1))).filter Nat.Prime,
          ∑ c ∈ pascadiQuotientSupport (D_col j) p₁,
            lamProd j (p₁ * c) * pascadiTotientMainTerm D N (p₁ * c)) +
        pascadiProductSignedIntervalDiscrepancy (D_col j) (P j) (P (j + 1)) D N (lamProd j) := by
      unfold pascadiProductSignedIntervalDiscrepancy
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p₁ _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => by ring
    have habs := le_abs_self
      (pascadiProductSignedIntervalDiscrepancy (D_col j) (P j) (P (j + 1)) D N (lamProd j))
    linarith only [hsum_p₁, hid, habs]
  have hsum_int := Finset.sum_le_sum hint_le
  rw [Finset.sum_add_distrib] at hsum_int
  have hbase_id :
      (∑ d ∈ pascadiBaseSupport D₀,
        lamMinus d *
          (((Finset.Ioc D N).filter (fun p => Nat.Prime p ∧ d ∣ (p + 2))).card : ℝ)) =
      (∑ d ∈ pascadiBaseSupport D₀, lamMinus d * pascadiTotientMainTerm D N d) +
      pascadiBaseSignedDiscrepancy D₀ D N lamMinus := by
    unfold pascadiBaseSignedDiscrepancy
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => by ring
  have hbase_abs := neg_abs_le (pascadiBaseSignedDiscrepancy D₀ D N lamMinus)
  linarith only [hbuch, hbase_le, hbase_id, hbase_abs, hsum_int]

/-- **Interval-Common `< P_lo`-Smooth Core Quotient Support `pascadiCommonQuotientSupport`**:
Consists of all odd squarefree `< P_lo`-smooth `c ∈ [1, C_j] ∩ D_well(C_j)`, independent of `p₁`. -/
def pascadiCommonQuotientSupport (P_lo C_j : ℕ) : Finset ℕ :=
  (Finset.Icc 1 C_j).filter fun c =>
    c % 2 = 1 ∧ Squarefree c ∧
      (∀ q : ℕ, Nat.Prime q → q ∣ c → q < P_lo) ∧
      InPascadiDWellNat C_j c

/-- Whenever `p₁ ∈ [P_lo, P_hi) ∩ ℙ` satisfies `p₁ ^ 2 ≤ D_j` and `C_j ≤ D_j / p₁`, the
interval-common `< P_lo`-smooth support embeds inside `pascadiQuotientSupport D_j p₁`. -/
theorem pascadiCommonQuotientSupport_subset
    {D_j P_lo C_j p₁ : ℕ} (hp₁ : Nat.Prime p₁) (hPlo : P_lo ≤ p₁)
    (hp₁_sq : p₁ ^ 2 ≤ D_j) (hC_le : C_j ≤ D_j / p₁) :
    pascadiCommonQuotientSupport P_lo C_j ⊆ pascadiQuotientSupport D_j p₁ := by
  intro c hc
  unfold pascadiCommonQuotientSupport at hc
  rcases Finset.mem_filter.mp hc with ⟨hc_icc, hc_odd, hc_sq, hc_sm_lo, hwell_C⟩
  rcases Finset.mem_Icc.mp hc_icc with ⟨hc1, hc_leC⟩
  have hc_sm_p₁ : ∀ q : ℕ, Nat.Prime q → q ∣ c → q < p₁ :=
    fun q hq hd => lt_of_lt_of_le (hc_sm_lo q hq hd) hPlo
  have hwell_prod : InPascadiDWellNat D_j (p₁ * c) :=
    (inPascadiDWellNat_mul_prime_iff hp₁ hc1 hc_sm_p₁).mpr ⟨hp₁_sq, hwell_C.mono hC_le⟩
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨hc1, hc_leC.trans hC_le⟩, hc_odd, hc_sq, hc_sm_p₁, hwell_prod⟩

/-- **Exact Boundary Characterization Between `< p₁`-Smooth `pascadiQuotientSupport D_j p₁` and
`< P_lo`-Smooth `pascadiCommonQuotientSupport P_lo C_j`**:
Every quotient `c ∈ pascadiQuotientSupport D_j p₁ \ pascadiCommonQuotientSupport P_lo C_j` is either:
1. divisible by an **intermediate prime `q ∈ [P_lo, p₁) ∩ ℙ`** in the same collar interval, or
2. near the **interval endpoint ceiling** (`C_j < c` or `¬ InPascadiDWellNat C_j c`, while
   `InPascadiDWellNat (D_j / p₁) c` holds). -/
theorem pascadiQuotientSupport_sdiff_common_characterization
    {D_j P_lo C_j p₁ c : ℕ} (hp₁ : Nat.Prime p₁)
    (hc : c ∈ pascadiQuotientSupport D_j p₁ \ pascadiCommonQuotientSupport P_lo C_j) :
    InPascadiDWellNat (D_j / p₁) c ∧
      ((∃ q : ℕ, Nat.Prime q ∧ q ∣ c ∧ P_lo ≤ q ∧ q < p₁) ∨
        (C_j < c ∨ ¬ InPascadiDWellNat C_j c)) := by
  rcases Finset.mem_sdiff.mp hc with ⟨hc_p₁, hc_not_com⟩
  unfold pascadiQuotientSupport at hc_p₁
  rcases Finset.mem_filter.mp hc_p₁ with ⟨hc_icc, hc_odd, hc_sq, hc_sm, hwell_mul⟩
  have hc1 : 1 ≤ c := (Finset.mem_Icc.mp hc_icc).1
  have hwell_div : InPascadiDWellNat (D_j / p₁) c :=
    ((inPascadiDWellNat_mul_prime_iff hp₁ hc1 hc_sm).mp hwell_mul).2
  refine ⟨hwell_div, ?_⟩
  by_cases hsm_lo : ∀ q : ℕ, Nat.Prime q → q ∣ c → q < P_lo
  · right
    by_cases hle_C : c ≤ C_j
    · right
      intro hwell_C
      apply hc_not_com
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hc1, hle_C⟩, hc_odd, hc_sq, hsm_lo, hwell_C⟩
    · left; omega
  · left
    push Not at hsm_lo
    rcases hsm_lo with ⟨q, hq_pr, hq_dvd, hPlo_q⟩
    exact ⟨q, hq_pr, hq_dvd, hPlo_q, hc_sm q hq_pr hq_dvd⟩

/-- **Exact 4-Way Decomposition Comparing Pascadi's Product-Weight Signed Interval Discrepancy
Against Any Interval-Common `lamCollar c` and Model `M_collar p₁ c`**:
Makes completely explicit all three sources of difference when substituting an interval-common
`< P_lo`-smooth weight `lamCollar` (`∀ c ∉ pascadiCommonQuotientSupport P_lo C_j, lamCollar c = 0`
for `c ∈ Icc 1 C_j`) and main-term model `M_collar`:
1. Common-core product-vs-factorized weight difference `lamProd (p₁ * c) - lamCollar c`;
2. Boundary quotient discrepancy on `pascadiQuotientSupport D_j p₁ \ pascadiCommonQuotientSupport P_lo C_j`;
3. Main-term difference `M_collar p₁ c - pascadiTotientMainTerm D N (p₁ * c)` on the common core. -/
theorem pascadiProductIntervalDiscrepancy_eq_commonCollar_add_differences
    {D_j P_lo P_hi C_j D N : ℕ}
    (hp₁_sub : ∀ p₁ ∈ (Finset.Ico P_lo P_hi).filter Nat.Prime,
      p₁ ^ 2 ≤ D_j ∧ C_j ≤ D_j / p₁)
    (lamProd lamCollar : ℕ → ℝ) (M_collar : ℕ → ℕ → ℝ)
    (hlam_supp : ∀ c ∈ Finset.Icc 1 C_j,
      c ∉ pascadiCommonQuotientSupport P_lo C_j → lamCollar c = 0) :
    let Δ_tot : ℕ → ℕ → ℝ := fun p₁ c =>
      (((Finset.Ioc D N).filter (fun p => Nat.Prime p ∧ p₁ * c ∣ (p + 2))).card : ℝ) -
        pascadiTotientMainTerm D N (p₁ * c)
    pascadiProductSignedIntervalDiscrepancy D_j P_lo P_hi D N lamProd =
      (∑ p₁ ∈ (Finset.Ico P_lo P_hi).filter Nat.Prime,
        ∑ c ∈ Finset.Icc 1 C_j,
          lamCollar c *
            ((((Finset.Ioc D N).filter (fun p => Nat.Prime p ∧ p₁ * c ∣ (p + 2))).card : ℝ) -
              M_collar p₁ c)) +
      (∑ p₁ ∈ (Finset.Ico P_lo P_hi).filter Nat.Prime,
        ∑ c ∈ pascadiCommonQuotientSupport P_lo C_j,
          lamCollar c * (M_collar p₁ c - pascadiTotientMainTerm D N (p₁ * c))) +
      (∑ p₁ ∈ (Finset.Ico P_lo P_hi).filter Nat.Prime,
        ∑ c ∈ pascadiCommonQuotientSupport P_lo C_j,
          (lamProd (p₁ * c) - lamCollar c) * Δ_tot p₁ c) +
      (∑ p₁ ∈ (Finset.Ico P_lo P_hi).filter Nat.Prime,
        ∑ c ∈ pascadiQuotientSupport D_j p₁ \ pascadiCommonQuotientSupport P_lo C_j,
          lamProd (p₁ * c) * Δ_tot p₁ c) := by
  dsimp only
  unfold pascadiProductSignedIntervalDiscrepancy
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p₁ hp₁ => ?_
  rcases Finset.mem_filter.mp hp₁ with ⟨hp₁_ico, hp₁_pr⟩
  have hPlo : P_lo ≤ p₁ := (Finset.mem_Ico.mp hp₁_ico).1
  rcases hp₁_sub p₁ hp₁ with ⟨hp₁_sq, hC_le⟩
  have hsub : pascadiCommonQuotientSupport P_lo C_j ⊆ pascadiQuotientSupport D_j p₁ :=
    pascadiCommonQuotientSupport_subset hp₁_pr hPlo hp₁_sq hC_le
  have hcom_sub_Icc : pascadiCommonQuotientSupport P_lo C_j ⊆ Finset.Icc 1 C_j :=
    Finset.filter_subset _ _
  have hIcc_eq :
      (∑ c ∈ Finset.Icc 1 C_j,
        lamCollar c *
          ((((Finset.Ioc D N).filter (fun p => Nat.Prime p ∧ p₁ * c ∣ (p + 2))).card : ℝ) -
            M_collar p₁ c)) =
      ∑ c ∈ pascadiCommonQuotientSupport P_lo C_j,
        lamCollar c *
          ((((Finset.Ioc D N).filter (fun p => Nat.Prime p ∧ p₁ * c ∣ (p + 2))).card : ℝ) -
            M_collar p₁ c) := by
    symm
    refine Finset.sum_subset hcom_sub_Icc fun c hc_icc hc_not => ?_
    rw [hlam_supp c hc_icc hc_not, zero_mul]
  rw [hIcc_eq]
  have hsdiff := (Finset.sum_sdiff hsub
    (f := fun c => lamProd (p₁ * c) *
      ((((Finset.Ioc D N).filter (fun p => Nat.Prime p ∧ p₁ * c ∣ (p + 2))).card : ℝ) -
        pascadiTotientMainTerm D N (p₁ * c)))).symm
  rw [hsdiff]
  have hcore_alg :
      (∑ c ∈ pascadiCommonQuotientSupport P_lo C_j,
        lamCollar c *
          ((((Finset.Ioc D N).filter (fun p => Nat.Prime p ∧ p₁ * c ∣ (p + 2))).card : ℝ) -
            M_collar p₁ c)) +
      (∑ c ∈ pascadiCommonQuotientSupport P_lo C_j,
        lamCollar c * (M_collar p₁ c - pascadiTotientMainTerm D N (p₁ * c))) +
      (∑ c ∈ pascadiCommonQuotientSupport P_lo C_j,
        (lamProd (p₁ * c) - lamCollar c) *
          ((((Finset.Ioc D N).filter (fun p => Nat.Prime p ∧ p₁ * c ∣ (p + 2))).card : ℝ) -
            pascadiTotientMainTerm D N (p₁ * c))) =
      ∑ c ∈ pascadiCommonQuotientSupport P_lo C_j,
        lamProd (p₁ * c) *
          ((((Finset.Ioc D N).filter (fun p => Nat.Prime p ∧ p₁ * c ∣ (p + 2))).card : ℝ) -
            pascadiTotientMainTerm D N (p₁ * c)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => by ring
  linarith only [hcore_alg]

/-! ### Part 2: Exact 4-Term Hardy–Littlewood Parity Identity for
`centeredCrossingCollarPrimeDiscrepancy` & Reverse Twin-Free Parity Obstruction -/

/-- General finite-`N` decomposition `crossingCollarShiftedPrimeSum = R₀ + R₁ + R₂ + R₃` whenever
`1 ≤ z` and `N + 2 < z ^ 4`. -/
theorem crossingCollarShiftedPrimeSum_eq_sum_roughPartSlices
    {z E₀ D N : ℕ} (hz : 1 ≤ z) (hN : N + 2 < z ^ 4) :
    crossingCollarShiftedPrimeSum z E₀ D N =
      crossingCollarRoughPartSlice 0 z E₀ D N +
        crossingCollarRoughPartSlice 1 z E₀ D N +
        crossingCollarRoughPartSlice 2 z E₀ D N +
        crossingCollarRoughPartSlice 3 z E₀ D N := by
  unfold crossingCollarShiftedPrimeSum crossingCollarRoughPartSlice
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun dq hdq => ?_
  rcases mem_regimeIICrossingPairs_modulus_bounds hdq with ⟨hd1, _, _, hq_pr, _, _, hqz, _⟩
  have hdq_pos : 1 ≤ dq.1 * dq.2 := Nat.mul_pos hd1 hq_pr.pos
  let S := (Finset.Ioc D N).filter
    (fun p => Nat.Prime p ∧ dq.1 * dq.2 ∣ (p + 2) ∧ dq.1 * dq.2 < p + 2)
  let g : ℕ → ℝ := fun p =>
    (collarSiftedLiouville (regimeIIPrefixCutoff E₀ dq.1) dq.2
      (smoothPart z ((p + 2) / (dq.1 * dq.2))) : ℝ)
  let ω : ℕ → ℕ := fun p => roughOmega z ((p + 2) / (dq.1 * dq.2))
  have hpt : ∀ p ∈ S,
      (collarSiftedLiouville (regimeIIPrefixCutoff E₀ dq.1) dq.2
        ((p + 2) / (dq.1 * dq.2)) : ℝ) =
        (if ω p = 0 then (-1 : ℝ) ^ 0 * g p else 0) +
        (if ω p = 1 then (-1 : ℝ) ^ 1 * g p else 0) +
        (if ω p = 2 then (-1 : ℝ) ^ 2 * g p else 0) +
        (if ω p = 3 then (-1 : ℝ) ^ 3 * g p else 0) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp_ioc, _, hdvd, _⟩
    set m := (p + 2) / (dq.1 * dq.2)
    have hmul : dq.1 * dq.2 * m = p + 2 := Nat.mul_div_cancel' hdvd
    have hm0 : m ≠ 0 := by intro h0; rw [h0, mul_zero] at hmul; omega
    have hm_le : m ≤ N + 2 := by
      have hp_le : p ≤ N := (Finset.mem_Ioc.mp hp_ioc).2
      have h1 : 1 * m ≤ dq.1 * dq.2 * m := Nat.mul_le_mul_right m hdq_pos
      omega
    have hpow_lt : z ^ roughOmega z m < z ^ 4 :=
      lt_of_le_of_lt ((pow_roughOmega_le_roughPart z m).trans
        (by
          have hsm := smoothPart_mul_roughPart z hm0
          have hs_pos : 1 ≤ smoothPart z m := by
            by_contra hs0
            have : smoothPart z m = 0 := by omega
            rw [this, zero_mul] at hsm; exact hm0 hsm.symm
          calc roughPart z m = 1 * roughPart z m := (one_mul _).symm
            _ ≤ smoothPart z m * roughPart z m := Nat.mul_le_mul_right _ hs_pos
            _ = m := hsm))
        (lt_of_le_of_lt hm_le hN)
    have hω_le3 : ω p ≤ 3 := by
      change roughOmega z m ≤ 3
      by_contra hgt3
      have hge4 : 4 ≤ roughOmega z m := by omega
      have hz4_le : z ^ 4 ≤ z ^ roughOmega z m := Nat.pow_le_pow_right hz hge4
      omega
    have hfac := collarSiftedLiouville_eq_smoothPart_mul_sign
      (P := regimeIIPrefixCutoff E₀ dq.1) hqz hm0
    have hcast :
        (collarSiftedLiouville (regimeIIPrefixCutoff E₀ dq.1) dq.2 m : ℝ) =
          (-1 : ℝ) ^ (ω p) * g p := by
      dsimp [ω, g]; exact_mod_cast hfac
    rw [hcast]
    have hcases : ω p = 0 ∨ ω p = 1 ∨ ω p = 2 ∨ ω p = 3 := by omega
    rcases hcases with h0 | h1 | h2 | h3
    · simp [h0]
    · simp [h1]
    · simp [h2]
    · simp [h3]
  change (∑ p ∈ S, (collarSiftedLiouville (regimeIIPrefixCutoff E₀ dq.1) dq.2
    ((p + 2) / (dq.1 * dq.2)) : ℝ)) = _
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib]
  have hfilt : ∀ k : ℕ,
      (∑ p ∈ S, if ω p = k then (-1 : ℝ) ^ k * g p else 0) =
        ∑ p ∈ (Finset.Ioc D N).filter
            (fun p => Nat.Prime p ∧ dq.1 * dq.2 ∣ (p + 2) ∧ dq.1 * dq.2 < p + 2 ∧
              roughOmega z ((p + 2) / (dq.1 * dq.2)) = k),
          (-1 : ℝ) ^ k * g p := by
    intro k
    rw [← Finset.sum_filter]
    congr 1; ext p; simp only [S, ω, Finset.mem_filter]; tauto
  rw [hfilt 0, hfilt 1, hfilt 2, hfilt 3]

/-- **Exact 4-Term Hardy–Littlewood Parity Identity for `centeredCrossingCollarPrimeDiscrepancy`**:
For `2 ≤ z`, `1 ≤ E₀`, `z ≤ D`, and `N + 2 < z ^ 4`, matching `roughOneVarLiouvilleModel` against
`crossingCollarRoughPartSlices_global_duality` reveals the exact arithmetic parity content of
`centeredCrossingCollarPrimeDiscrepancy`:
`Δ_collar = (M_{rough,1} - |T(D, N)|) + (|S_{Ω=2}(z, D, N)| - M_{rough,2})
            - (|S_{Ω=3}(z, D, N)| - M_{rough,3}) - Δ_{RegI}`.
This makes two structural facts transparent:
1. If twin primes, shifted `z`-rough semiprimes, shifted `z`-rough triprimes, and Regime-I each
   satisfy their individual Hardy–Littlewood expectations (`|T| ~ M_{rough,1} ~ W`,
   `|S_{Ω=2}| ~ M_{rough,2} ~ ln(73/27) W`, `|S_{Ω=3}| ~ M_{rough,3} ~ I₃(0.27) W`, `Δ_{RegI} = o(W)`),
   then `Δ_collar = o(W)` truly vanishes asymptotically relative to `W`;
2. Centering shifts the origin by `M_rough` without widening the `~ 0.089 W` net analytic slack: in
   a hypothetical twin-free window (`|T(D, N)| = 0`) where semiprimes, triprimes, and `RegI` match
   their models, `Δ_collar ≈ M_{rough,1} ≈ +1.000 W ≫ +0.086 W`. Thus proving `Δ_collar ≤ 0.086 W`
   without assuming a twin-prime lower bound IS the core parity-breaking step. -/
theorem centeredCrossingCollarPrimeDiscrepancy_eq_hlParitySlices
    (C₂ : ℝ) {z E₀ D N : ℕ} (hz : 2 ≤ z) (hE₀ : 1 ≤ E₀) (hD : z ≤ D) (hN : N + 2 < z ^ 4) :
    centeredCrossingCollarPrimeDiscrepancy C₂ z E₀ D N =
      (roughOneVarOmegaSlice 1 C₂ z D N - ((twinPrimesInWindow D N).card : ℝ)) +
      (((siftedSemiprimeShifts z D N).card : ℝ) - roughOneVarOmegaSlice 2 C₂ z D N) -
      (((siftedTriprimeShifts z D N).card : ℝ) - roughOneVarOmegaSlice 3 C₂ z D N) -
      ((regimeIShiftedPrimeSlice 0 z E₀ D N +
          regimeIShiftedPrimeSlice 1 z E₀ D N +
          regimeIShiftedPrimeSlice 2 z E₀ D N +
          regimeIShiftedPrimeSlice 3 z E₀ D N) -
        regimeIOneVarLiouvilleModel C₂ z E₀ D N) := by
  have hD2 : 2 ≤ D := hz.trans hD
  have hcent := crossingCollarPrimeSum_eq_roughModel_sub_regIModel_add_centeredDiscrepancy
    C₂ z N hE₀ hD2
  have hrough3 := roughOneVarLiouvilleModel_eq_signed_omega_slices C₂ (D := D) hN
  have hsum4 := crossingCollarShiftedPrimeSum_eq_sum_roughPartSlices
    (E₀ := E₀) (D := D) (by omega : 1 ≤ z) hN
  have hdual := crossingCollarRoughPartSlices_global_duality (E₀ := E₀) hz hE₀ hD N
  linarith only [hcent, hrough3, hsum4, hdual]

/-- **Twin-Free Window Specialization of `centeredCrossingCollarPrimeDiscrepancy`**:
In any window `(D, N]` containing zero twin primes (`twinPrimesInWindow D N = ∅`),
`centeredCrossingCollarPrimeDiscrepancy` carries the full uncancelled `+M_{rough,1}` (`~ +1.000 W`)
prime baseline, certifying that `Δ_collar ≤ 0.086 W` directly rules out `twinPrimesInWindow D N = ∅`
whenever the semiprime/triprime/Regime-I fluctuations lie below `0.914 W`. -/
theorem centeredCrossingCollarPrimeDiscrepancy_eq_of_twinPrimes_empty
    (C₂ : ℝ) {z E₀ D N : ℕ} (hz : 2 ≤ z) (hE₀ : 1 ≤ E₀) (hD : z ≤ D) (hN : N + 2 < z ^ 4)
    (hempty : twinPrimesInWindow D N = ∅) :
    centeredCrossingCollarPrimeDiscrepancy C₂ z E₀ D N =
      roughOneVarOmegaSlice 1 C₂ z D N +
      (((siftedSemiprimeShifts z D N).card : ℝ) - roughOneVarOmegaSlice 2 C₂ z D N) -
      (((siftedTriprimeShifts z D N).card : ℝ) - roughOneVarOmegaSlice 3 C₂ z D N) -
      ((regimeIShiftedPrimeSlice 0 z E₀ D N +
          regimeIShiftedPrimeSlice 1 z E₀ D N +
          regimeIShiftedPrimeSlice 2 z E₀ D N +
          regimeIShiftedPrimeSlice 3 z E₀ D N) -
        regimeIOneVarLiouvilleModel C₂ z E₀ D N) := by
  rw [centeredCrossingCollarPrimeDiscrepancy_eq_hlParitySlices C₂ hz hE₀ hD hN,
    hempty, Finset.card_empty, Nat.cast_zero, sub_zero]

/-! ### Part 3A: Closed-Form Elementary Lower Antiderivative for `I₃(27/100)`, Certified
`-87 / 1000` 1-Variable Constant Bound, Unconditional Rational Prime Number Theorem, and
Rpow Mertens Reciprocal Sum Asymptotics -/

/-- Closed-form elementary lower antiderivative `2 log u - 2 log(1 - u) - 4 / (1 - u)` for the 1D
triprime density `log(1/u - 2) / (u(1 - u))` on `(0, 1/3]`. -/
def triprimeLowerAntideriv (u : ℝ) : ℝ :=
  2 * Real.log u - 2 * Real.log (1 - u) - 4 * (1 - u)⁻¹

/-- Exact derivative of `triprimeLowerAntideriv` and pointwise minorization of the 1D triprime
density `log(1/u - 2) / (u(1 - u))` on `(0, 1/3]`. -/
theorem triprimeIntegrand_ge_deriv_lower {u : ℝ} (hu0 : 0 < u) (hu3 : u ≤ 1 / 3) :
    HasDerivAt triprimeLowerAntideriv
        (2 * (1 - 3 * u) / (u * (1 - u) ^ 2)) u ∧
      2 * (1 - 3 * u) / (u * (1 - u) ^ 2) ≤
        Real.log (1 / u - 2) / (u * (1 - u)) := by
  have h1u_pos : 0 < 1 - u := by linarith
  have hu_ne : u ≠ 0 := hu0.ne'
  have h1u_ne : 1 - u ≠ 0 := h1u_pos.ne'
  constructor
  · unfold triprimeLowerAntideriv
    have hd1 := ((hasDerivAt_id' u).log hu_ne).const_mul (2 : ℝ)
    have hlin : HasDerivAt (fun x : ℝ => 1 - x) (0 - 1) u :=
      (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id' u)
    have hd2 := (hlin.log h1u_ne).const_mul (2 : ℝ)
    have hd3 := (hlin.inv h1u_ne).const_mul (4 : ℝ)
    convert (hd1.sub hd2).sub hd3 using 1
    field_simp [hu_ne, h1u_ne]
    ring
  · set w : ℝ := (1 - 3 * u) / (1 - u)
    have hw0 : 0 ≤ w := div_nonneg (by linarith) h1u_pos.le
    have hw1 : w < 1 := (div_lt_one h1u_pos).mpr (by linarith)
    have hcub := half_log_one_add_div_one_sub_ge_cubic hw0 hw1
    have hrat : (1 + w) / (1 - w) = 1 / u - 2 := by
      dsimp [w]
      have h1w : 1 - (1 - 3 * u) / (1 - u) = 2 * u / (1 - u) := by
        field_simp [h1u_ne]; ring
      have h1pw : 1 + (1 - 3 * u) / (1 - u) = 2 * (1 - 2 * u) / (1 - u) := by
        field_simp [h1u_ne]; ring
      rw [h1pw, h1w]
      field_simp [hu_ne, h1u_ne]
    have hw_nn : 0 ≤ w ^ 3 / 3 := by positivity
    have hlog_ge : 2 * w ≤ Real.log (1 / u - 2) := by
      rw [← hrat]; linarith
    calc
      2 * (1 - 3 * u) / (u * (1 - u) ^ 2)
          = (2 * w) / (u * (1 - u)) := by
              dsimp [w]; field_simp [hu_ne, h1u_ne]
      _ ≤ Real.log (1 / u - 2) / (u * (1 - u)) :=
            div_le_div_of_nonneg_right hlog_ge (mul_pos hu0 h1u_pos).le

/-- **Certified 1-Variable Asymptotic Baseline Constant Bound `< -87 / 1000 < -85 / 1000`**:
Evaluates `triprimeLowerAntideriv (1 / 3) - triprimeLowerAntideriv (27 / 100) =
2 * Real.log (73 / 54) - 38 / 73`, collapses `Real.log (73 / 27) - 2 * Real.log (73 / 54)` into the
single logarithm `Real.log (108 / 73)`, and applies `log_le_simpson_rational` to certify
`-1 + Real.log (73 / 27) - (triprimeLowerAntideriv (1 / 3) - triprimeLowerAntideriv (27 / 100)) <
-(87 / 1000 : ℝ)`. Also certifies `-1 + Real.log (73 / 27) < -(5 / 1000 : ℝ)` even without the
triprime slice. -/
theorem oneVarRoughAsymptoticConstant_lt_neg_87_div_1000 :
    -1 + Real.log (73 / 27 : ℝ) < -(5 / 1000 : ℝ) ∧
    (823 / 10000 : ℝ) <
      triprimeLowerAntideriv (1 / 3) - triprimeLowerAntideriv (27 / 100) ∧
    -1 + Real.log (73 / 27 : ℝ) -
        (triprimeLowerAntideriv (1 / 3) - triprimeLowerAntideriv (27 / 100)) <
      -(87 / 1000 : ℝ) := by
  have hdiff_eq :
      triprimeLowerAntideriv (1 / 3) - triprimeLowerAntideriv (27 / 100) =
        2 * Real.log (73 / 54 : ℝ) - (38 / 73 : ℝ) := by
    unfold triprimeLowerAntideriv
    have h1 : (1 : ℝ) - 1 / 3 = 2 / 3 := by norm_num
    have h2 : (1 : ℝ) - 27 / 100 = 73 / 100 := by norm_num
    rw [h1, h2,
      Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num),
      Real.log_one]
    have h54 : Real.log (73 / 54 : ℝ) = Real.log 73 - Real.log 2 - Real.log 27 := by
      rw [show (73 / 54 : ℝ) = 73 / (2 * 27) by norm_num,
        Real.log_div (by norm_num) (by norm_num),
        Real.log_mul (by norm_num) (by norm_num)]
      ring
    have h27 : Real.log (27 : ℝ) = 3 * Real.log 3 := by
      rw [show (27 : ℝ) = (3 : ℝ) ^ 3 by norm_num, Real.log_pow]; push_cast; rfl
    rw [h54, h27]
    ring
  have hcomb_eq :
      -1 + Real.log (73 / 27 : ℝ) -
          (triprimeLowerAntideriv (1 / 3) - triprimeLowerAntideriv (27 / 100)) =
        -(35 / 73 : ℝ) + Real.log (108 / 73 : ℝ) := by
    rw [hdiff_eq]
    have hlog108 : Real.log (108 / 73 : ℝ) =
        Real.log (73 / 27 : ℝ) - 2 * Real.log (73 / 54 : ℝ) := by
      have hrat : (108 / 73 : ℝ) = (73 / 27 : ℝ) / ((73 / 54 : ℝ) ^ 2) := by norm_num
      rw [hrat, Real.log_div (by norm_num) (by positivity), Real.log_pow]
      push_cast; rfl
    linarith
  have h108_ub := log_le_simpson_rational (t := 108 / 73) (by norm_num)
  have h73_54_lb : (30144 / 100000 : ℝ) ≤ Real.log (73 / 54 : ℝ) := by
    have hw : (73 / 54 : ℝ) = (1 + (19 / 127 : ℝ)) / (1 - (19 / 127 : ℝ)) := by norm_num
    have hc := half_log_one_add_div_one_sub_ge_cubic (w := 19 / 127) (by norm_num) (by norm_num)
    rw [← hw] at hc
    norm_num at hc
    linarith
  have h73_27_ub : Real.log (73 / 27 : ℝ) < (9949 / 10000 : ℝ) := by
    have hfac : (73 / 27 : ℝ) = (3 / 2 : ℝ) ^ 2 * (292 / 243 : ℝ) := by norm_num
    rw [hfac, Real.log_mul (by positivity) (by norm_num), Real.log_pow]
    have hs1 := log_le_simpson_rational (t := 3 / 2) (by norm_num)
    have hs2 := log_le_simpson_rational (t := 292 / 243) (by norm_num)
    push_cast; linarith
  refine ⟨by linarith, ?_, ?_⟩
  · rw [hdiff_eq]; linarith
  · rw [hcomb_eq]; linarith

section RationalPNT

open TruthMines.Core.NumberTheory.Arith.Prime.PIT

private def ratPrimeExp (p : Nat.Primes) (s : ℂ) : ℂ :=
  Complex.exp (-s * Real.log (p.val : ℝ))

private def ratPrimeDen (p : Nat.Primes) (s : ℂ) : ℂ :=
  1 - ratPrimeExp p s

private def ratPrimeTail (p : Nat.Primes) (s : ℂ) : ℂ :=
  (Real.log (p.val : ℝ) : ℂ) * (ratPrimeExp p s) ^ 2 / ratPrimeDen p s

private lemma ratPrimeExp_eq_cpow_inv (p : Nat.Primes) (s : ℂ) :
    ratPrimeExp p s = ((p.val : ℂ) ^ s)⁻¹ := by
  have hp_pos : (0 : ℝ) < (p.val : ℝ) := Nat.cast_pos.mpr p.prop.pos
  have hp_ne : (p.val : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.prop.ne_zero
  rw [ratPrimeExp, Complex.cpow_def_of_ne_zero hp_ne, ← Complex.ofReal_natCast,
    ← Complex.ofReal_log hp_pos.le, ← Complex.exp_neg]
  congr 1; ring

private lemma norm_ratPrimeExp_eq (p : Nat.Primes) (s : ℂ) :
    ‖ratPrimeExp p s‖ = (p.val : ℝ) ^ (-s.re) := by
  have hp_pos : (0 : ℝ) < (p.val : ℝ) := Nat.cast_pos.mpr p.prop.pos
  rw [ratPrimeExp, Complex.norm_exp, Real.rpow_def_of_pos hp_pos]
  congr 1
  simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]
  ring

private lemma norm_ratPrimeExp_le (p : Nat.Primes) {s : ℂ} {r : ℝ} (h : r ≤ s.re) :
    ‖ratPrimeExp p s‖ ≤ (p.val : ℝ) ^ (-r) := by
  have hp1 : (1 : ℝ) ≤ (p.val : ℝ) := Nat.one_le_cast.mpr p.prop.pos
  rw [norm_ratPrimeExp_eq]
  exact Real.rpow_le_rpow_of_exponent_le hp1 (neg_le_neg h)

private lemma norm_ratPrimeDen_ge_half (p : Nat.Primes) {s : ℂ} (hs : 1 ≤ s.re) :
    (1 / 2 : ℝ) ≤ ‖ratPrimeDen p s‖ := by
  have hp2 : (2 : ℝ) ≤ (p.val : ℝ) := Nat.cast_le.mpr p.prop.two_le
  have hx : ‖ratPrimeExp p s‖ ≤ 1 / 2 := by
    calc ‖ratPrimeExp p s‖ ≤ (p.val : ℝ) ^ (-1 : ℝ) := norm_ratPrimeExp_le p hs
      _ = ((p.val : ℝ))⁻¹ := Real.rpow_neg_one _
      _ ≤ (2 : ℝ)⁻¹ := inv_anti₀ zero_lt_two hp2
      _ = 1 / 2 := by norm_num
  have h1 : (1 : ℝ) = ‖ratPrimeDen p s + ratPrimeExp p s‖ := by
    have : ratPrimeDen p s + ratPrimeExp p s = 1 := by unfold ratPrimeDen; ring
    rw [this, norm_one]
  have h2 := norm_add_le (ratPrimeDen p s) (ratPrimeExp p s)
  linarith

private lemma ratPrimeDen_ne_zero (p : Nat.Primes) {s : ℂ} (hs : 1 ≤ s.re) :
    ratPrimeDen p s ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (norm_ratPrimeDen_ge_half p hs))

private lemma norm_ratPrimeTail_le (p : Nat.Primes) {s : ℂ} (hs : 1 ≤ s.re) :
    ‖ratPrimeTail p s‖ ≤ 8 * (p.val : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have hp2 : (2 : ℝ) ≤ (p.val : ℝ) := Nat.cast_le.mpr p.prop.two_le
  have hp_pos : (0 : ℝ) < (p.val : ℝ) := by linarith
  have hlog_nn : 0 ≤ Real.log (p.val : ℝ) := Real.log_nonneg (by linarith)
  have hlog_le : Real.log (p.val : ℝ) ≤ (p.val : ℝ) ^ (1 / 4 : ℝ) / (1 / 4 : ℝ) :=
    Real.log_le_rpow_div hp_pos.le (by norm_num)
  have hx1 : ‖ratPrimeExp p s‖ ≤ (p.val : ℝ) ^ (-1 : ℝ) := norm_ratPrimeExp_le p hs
  have hpd : (1 / 2 : ℝ) ≤ ‖ratPrimeDen p s‖ := norm_ratPrimeDen_ge_half p hs
  rw [ratPrimeTail, norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hlog_nn]
  have hnum :
      Real.log (p.val : ℝ) * ‖ratPrimeExp p s‖ ^ 2 ≤
        ((p.val : ℝ) ^ (1 / 4 : ℝ) / (1 / 4 : ℝ)) * ((p.val : ℝ) ^ (-1 : ℝ)) ^ 2 :=
    mul_le_mul hlog_le (pow_le_pow_left₀ (norm_nonneg _) hx1 2) (by positivity) (by positivity)
  calc
    (Real.log (p.val : ℝ) * ‖ratPrimeExp p s‖ ^ 2) / ‖ratPrimeDen p s‖
        ≤ (((p.val : ℝ) ^ (1 / 4 : ℝ) / (1 / 4 : ℝ)) * ((p.val : ℝ) ^ (-1 : ℝ)) ^ 2) /
            (1 / 2 : ℝ) :=
          div_le_div₀ (by positivity) hnum (by norm_num) hpd
    _ = 8 * ((p.val : ℝ) ^ (1 / 4 : ℝ) * ((p.val : ℝ) ^ (-1 : ℝ)) ^ 2) := by ring
    _ = 8 * (p.val : ℝ) ^ (-(7 / 4 : ℝ)) := by
          rw [← Real.rpow_natCast ((p.val : ℝ) ^ (-1 : ℝ)) 2,
            ← Real.rpow_mul hp_pos.le, ← Real.rpow_add hp_pos]
          congr 2; norm_num
    _ ≤ 8 * (p.val : ℝ) ^ (-(3 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)) (by norm_num)

private lemma summable_ratPrimeTail_bound :
    Summable (fun p : Nat.Primes => 8 * (p.val : ℝ) ^ (-(3 / 2 : ℝ))) :=
  ((Real.summable_nat_rpow.mpr (by norm_num : -(3 / 2 : ℝ) < -1)).subtype _).mul_left 8

private lemma continuousOn_tsum_ratPrimeTail :
    ContinuousOn (fun s : ℂ => ∑' p : Nat.Primes, ratPrimeTail p s) {s : ℂ | 1 ≤ s.re} := by
  refine continuousOn_tsum (fun p => ?_) summable_ratPrimeTail_bound
    (fun p s hs => norm_ratPrimeTail_le p hs)
  unfold ratPrimeTail ratPrimeDen ratPrimeExp
  exact ContinuousOn.div (by fun_prop) (by fun_prop) (fun s hs => ratPrimeDen_ne_zero p hs)

private lemma hasSum_ratPrime_powers (p : Nat.Primes) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun k : ℕ => LSeries.term ↗Λ s (p.val ^ (k + 1)))
      ((Real.log (p.val : ℝ) : ℂ) * ratPrimeExp p s + ratPrimeTail p s) := by
  have hx_lt1 : ‖ratPrimeExp p s‖ < 1 := by
    have hp2 : (1 : ℝ) < (p.val : ℝ) := Nat.one_lt_cast.mpr p.prop.one_lt
    rw [norm_ratPrimeExp_eq]
    exact Real.rpow_lt_one_of_one_lt_of_neg hp2 (by linarith)
  have hgeom := (hasSum_geometric_of_norm_lt_one hx_lt1).mul_left
    ((Real.log (p.val : ℝ) : ℂ) * ratPrimeExp p s)
  have hval :
      ((Real.log (p.val : ℝ) : ℂ) * ratPrimeExp p s) * (1 - ratPrimeExp p s)⁻¹ =
        (Real.log (p.val : ℝ) : ℂ) * ratPrimeExp p s + ratPrimeTail p s := by
    have hne : ratPrimeDen p s ≠ 0 := ratPrimeDen_ne_zero p hs.le
    unfold ratPrimeTail ratPrimeDen at hne ⊢
    field_simp [hne]; ring
  rw [hval] at hgeom
  have hfun :
      (fun k : ℕ => ((Real.log (p.val : ℝ) : ℂ) * ratPrimeExp p s) * (ratPrimeExp p s) ^ k) =
        (fun k : ℕ => LSeries.term ↗Λ s (p.val ^ (k + 1))) := by
    funext k
    have hpk_ne : p.val ^ (k + 1) ≠ 0 := pow_ne_zero _ p.prop.ne_zero
    rw [LSeries.term_of_ne_zero hpk_ne, vonMangoldt_apply_pow (Nat.succ_ne_zero k),
      vonMangoldt_apply_prime p.prop]
    have hpow_cpow : (((p.val ^ (k + 1) : ℕ) : ℂ) ^ s)⁻¹ = (ratPrimeExp p s) ^ (k + 1) := by
      rw [ratPrimeExp_eq_cpow_inv, inv_pow]
      congr 1
      set q : ℕ := p.val
      have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr p.prop.pos
      have h1 : (((q ^ (k + 1) : ℕ) : ℂ) ^ s) =
          Complex.exp (s * (((k + 1 : ℕ) : ℂ) * (Real.log (q : ℝ) : ℂ))) := by
        have hq_ne : (((q ^ (k + 1) : ℕ) : ℂ)) ≠ 0 :=
          Nat.cast_ne_zero.mpr (pow_ne_zero _ p.prop.ne_zero)
        rw [Complex.cpow_def_of_ne_zero hq_ne, ← Complex.ofReal_natCast,
          ← Complex.ofReal_log (Nat.cast_nonneg _), Nat.cast_pow, Real.log_pow]
        push_cast; ring_nf
      have h2 : ((q : ℂ) ^ s) ^ (k + 1) =
          Complex.exp (s * (((k + 1 : ℕ) : ℂ) * (Real.log (q : ℝ) : ℂ))) := by
        have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.prop.ne_zero
        have hclog : Complex.log (q : ℂ) = (Real.log (q : ℝ) : ℂ) := by
          rw [← Complex.ofReal_natCast, Complex.ofReal_log hq_pos.le]
        rw [Complex.cpow_def_of_ne_zero hq_ne, ← Complex.exp_nat_mul, hclog]
        congr 1; ring
      exact h1.trans h2.symm
    rw [div_eq_mul_inv, hpow_cpow, pow_succ']
    ring
  rwa [hfun] at hgeom

private lemma riemannZeta₁_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) :
    riemannZeta₁ s ≠ 0 := by
  by_cases h1 : s = 1
  · subst h1; simp [riemannZeta₁_one]
  · intro hzero
    have hzeta := riemannZeta_eq_inv_sub_mul h1
    rw [hzero, mul_zero] at hzeta
    exact riemannZeta_ne_zero_of_one_le_re hs hzeta

/-- Unconditional `PIT.Boundary (fun _ => 1)` for rational primes via `riemannZeta₁` and
`riemannZeta_ne_zero_of_one_le_re`. -/
theorem rationalPrimes_boundary_unit : Boundary (fun _ : Nat.Primes => (1 : ℝ)) := by
  let G : ℂ → ℂ := fun s => -deriv riemannZeta₁ s / riemannZeta₁ s
  let E : ℂ → ℂ := fun s => ∑' p : Nat.Primes, ratPrimeTail p s
  have hG_cts : ContinuousOn G {s : ℂ | 1 ≤ s.re} := by
    have hd_cts : Continuous (deriv riemannZeta₁) :=
      differentiable_riemannZeta₁.contDiff.continuous_deriv le_top
    exact ContinuousOn.div hd_cts.neg.continuousOn
      differentiable_riemannZeta₁.continuous.continuousOn
      (fun s hs => riemannZeta₁_ne_zero_of_one_le_re hs)
  refine ⟨fun s => G s - E s, hG_cts.sub continuousOn_tsum_ratPrimeTail, ?_⟩
  intro s hs
  have hs_ne1 : s ≠ 1 := by intro h; subst h; simp at hs
  have hsub_ne : s - 1 ≠ 0 := sub_ne_zero.mpr hs_ne1
  have hz1_ne : riemannZeta₁ s ≠ 0 := riemannZeta₁_ne_zero_of_one_le_re hs.le
  have hL_eq : LSeries ↗Λ s = G s + 1 / (s - 1) := by
    rw [LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs,
      riemannZeta_eq_inv_sub_mul hs_ne1,
      deriv_riemannZeta_eq_neg_inv_sub_sq_mul_add hs_ne1]
    dsimp [G]
    field_simp [hsub_ne, hz1_ne]
    ring
  have hΛ_sum : LSeriesSummable ↗Λ s := LSeriesSummable_vonMangoldt hs
  let ppMap : Nat.Primes × ℕ → ℕ := fun pk => pk.1.val ^ (pk.2 + 1)
  have hpp_inj : Function.Injective ppMap := by
    rintro ⟨p₁, k₁⟩ ⟨p₂, k₂⟩ heq
    dsimp [ppMap] at heq
    have hdvd : p₁.val ∣ p₂.val ^ (k₂ + 1) := ⟨p₁.val ^ k₁, by rw [← pow_succ', heq]⟩
    have hp_eq : p₁.val = p₂.val :=
      ((Nat.dvd_prime p₂.prop).mp (p₁.prop.dvd_of_dvd_pow hdvd)).resolve_left p₁.prop.ne_one
    have hp_sub : p₁ = p₂ := Subtype.ext hp_eq
    subst hp_sub
    have hk_eq : k₁ + 1 = k₂ + 1 := Nat.pow_right_injective p₁.prop.one_lt heq
    exact Prod.ext rfl (Nat.succ.inj hk_eq)
  have hsupp : ∀ n ∉ Set.range ppMap, LSeries.term ↗Λ s n = 0 := by
    intro n hn_not
    by_cases hn0 : n = 0
    · subst hn0; simp
    · by_cases hΛ0 : (Λ n : ℝ) = 0
      · simp [LSeries.term_of_ne_zero hn0, hΛ0]
      · exfalso; apply hn_not
        have hpp : IsPrimePow n := vonMangoldt_ne_zero_iff.mp hΛ0
        rcases hpp with ⟨p, k, hp_pr, hk_pos, rfl⟩
        exact ⟨⟨⟨p, Nat.prime_iff.mpr hp_pr⟩, k - 1⟩,
          by dsimp [ppMap]; rw [Nat.sub_add_cancel hk_pos]⟩
  have hhas_L : HasSum (fun pk : Nat.Primes × ℕ => LSeries.term ↗Λ s (ppMap pk)) (LSeries ↗Λ s) :=
    (Function.Injective.hasSum_iff hpp_inj hsupp).mpr hΛ_sum.LSeriesHasSum
  have hhas_p : HasSum
      (fun p : Nat.Primes => (Real.log (p.val : ℝ) : ℂ) * ratPrimeExp p s + ratPrimeTail p s)
      (LSeries ↗Λ s) :=
    hhas_L.prod_fiberwise fun p => hasSum_ratPrime_powers p hs
  have hE_has : HasSum (fun p : Nat.Primes => ratPrimeTail p s) (E s) :=
    (summable_ratPrimeTail_bound.of_norm_bounded fun p => norm_ratPrimeTail_le p hs.le).hasSum
  have hmain := hhas_p.sub hE_has
  rw [hL_eq] at hmain
  have hrhs : G s + 1 / (s - 1) - E s = (G s - E s) + 1 / (s - 1) := by ring
  rw [hrhs] at hmain
  have hfun2 :
      (fun p : Nat.Primes =>
        (Real.log (p.val : ℝ) : ℂ) * ratPrimeExp p s + ratPrimeTail p s - ratPrimeTail p s) =
      (fun p : Nat.Primes => ((1 * Real.log (p.val : ℝ) : ℝ) : ℂ) *
        Complex.exp (-s * (Real.log (p.val : ℝ) : ℂ))) := by
    funext p
    dsimp [ratPrimeExp]
    push_cast
    ring
  rwa [hfun2] at hmain

/-- **Unconditional Rational Prime Number Theorem (`(log n / n) * π(n) → 1`)**. -/
theorem tendsto_primeCounting_mul_log_div :
    Tendsto (fun n : ℕ => (Real.log (n : ℝ) / (n : ℝ)) * (n.primeCounting : ℝ))
      atTop (𝓝 1) := by
  have hm := rationalPrimes_boundary_unit.hasMean (C := 1) (fun _ => zero_le_one) (fun _ => le_rfl)
  have hcard : ∀ n : ℕ, (primes n).card = n.primeCounting := by
    intro n
    rw [primes]
    erw [Finset.card_subtype]
    rw [← Nat.primesLE_eq_filter_range, Nat.primesLE_card_eq_primeCounting]
  refine hm.congr' ?_
  filter_upwards with n
  simp [hcard]

end RationalPNT

/-- Pointwise difference `((n + 1).primeCounting : ℝ) - (n.primeCounting : ℝ)` equals the prime
indicator of `n + 1`. -/
lemma primeCounting_succ_sub (n : ℕ) :
    (((n + 1).primeCounting : ℕ) : ℝ) - (n.primeCounting : ℝ) =
      if Nat.Prime (n + 1) then 1 else 0 := by
  rw [← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_eq_filter_range, Nat.primesLE_eq_filter_range,
    Finset.range_add_one, Finset.filter_insert]
  split_ifs with hpr
  · rw [Finset.card_insert_of_notMem (by simp)]
    push_cast; ring
  · ring

/-- Exact cardinality of `(Finset.Ioc A B).filter Nat.Prime` (`A ≤ B`) as `B.primeCounting - A.primeCounting`. -/
theorem card_Ioc_filter_prime_eq_sub {A B : ℕ} (hAB : A ≤ B) :
    (((Finset.Ioc A B).filter Nat.Prime).card : ℝ) =
      (B.primeCounting : ℝ) - (A.primeCounting : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hAB
  induction k with
  | zero => simp
  | succ m ih =>
      have hsub : A ≤ A + m := Nat.le_add_right A m
      have hioc : Finset.Ioc A (A + (m + 1)) = insert (A + m + 1) (Finset.Ioc A (A + m)) := by
        ext u; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      rw [hioc, Finset.filter_insert]
      have hdiff := primeCounting_succ_sub (A + m)
      have hnot : A + m + 1 ∉ (Finset.Ioc A (A + m)).filter Nat.Prime := by
        simp only [Finset.mem_filter, Finset.mem_Ioc]; omega
      have hadd_eq : A + (m + 1) = A + m + 1 := by omega
      rw [hadd_eq]
      split_ifs with hpr
      · simp only [hpr, ↓reduceIte] at hdiff
        rw [Finset.card_insert_of_notMem hnot, Nat.cast_add, Nat.cast_one, ih hsub]
        linarith
      · simp only [hpr, ↓reduceIte] at hdiff
        rw [ih hsub]
        linarith

/-- Exact discrete Abel summation identity for `∑_{p ∈ (A, B] ∩ ℙ} 1 / p` (`1 ≤ A ≤ B`). -/
theorem sum_Ioc_filter_prime_inv_eq_abel {A B : ℕ} (hA1 : 1 ≤ A) (hAB : A ≤ B) :
    (∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) =
      (B.primeCounting : ℝ) / (B : ℝ) - (A.primeCounting : ℝ) / (A : ℝ) +
        ∑ n ∈ Finset.Ico A B,
          (n.primeCounting : ℝ) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hAB
  induction k with
  | zero => simp
  | succ m ih =>
      have hsub : A ≤ A + m := Nat.le_add_right A m
      have hioc : Finset.Ioc A (A + (m + 1)) = insert (A + m + 1) (Finset.Ioc A (A + m)) := by
        ext u; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hnot : A + m + 1 ∉ (Finset.Ioc A (A + m)).filter Nat.Prime := by
        simp only [Finset.mem_filter, Finset.mem_Ioc]; omega
      have hadd_eq : A + (m + 1) = A + m + 1 := by omega
      rw [hioc, Finset.filter_insert, hadd_eq, Finset.sum_Ico_succ_top hsub]
      have hm_pos : (0 : ℝ) < ((A + m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hm1_pos : (0 : ℝ) < ((A + m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hdiff := primeCounting_succ_sub (A + m)
      have hstep_alg :
          (((A + m).primeCounting : ℝ) / ((A + m : ℕ) : ℝ)) +
            (((A + m + 1).primeCounting : ℝ) - ((A + m).primeCounting : ℝ)) /
              ((A + m + 1 : ℕ) : ℝ) =
          (((A + m + 1).primeCounting : ℝ) / ((A + m + 1 : ℕ) : ℝ)) +
            ((A + m).primeCounting : ℝ) /
              (((A + m : ℕ) : ℝ) * ((A + m + 1 : ℕ) : ℝ)) := by
        have hcast1 : ((A + m + 1 : ℕ) : ℝ) = ((A + m : ℕ) : ℝ) + 1 := by push_cast; ring
        have hm_ne : ((A + m : ℕ) : ℝ) ≠ 0 := hm_pos.ne'
        have hm1_ne : ((A + m + 1 : ℕ) : ℝ) ≠ 0 := hm1_pos.ne'
        field_simp [hm_ne, hm1_ne]
        rw [hcast1]; ring
      split_ifs with hpr
      · rw [Finset.sum_insert hnot, ih hsub]
        simp only [hpr, ↓reduceIte] at hdiff
        have h1 : (1 : ℝ) / ((A + m + 1 : ℕ) : ℝ) =
            ((((A + m + 1).primeCounting : ℝ) - ((A + m).primeCounting : ℝ)) /
              ((A + m + 1 : ℕ) : ℝ)) := by rw [hdiff]
        linarith only [hstep_alg, h1]
      · rw [ih hsub]
        simp only [hpr, ↓reduceIte] at hdiff
        have h0 : (0 : ℝ) =
            ((((A + m + 1).primeCounting : ℝ) - ((A + m).primeCounting : ℝ)) /
              ((A + m + 1 : ℕ) : ℝ)) := by rw [hdiff, zero_div]
        linarith only [hstep_alg, h0]

/-- Elementary MVT sandwich on `log(log(n + 1)) - log(log n)` for `n ≥ 3`. -/
lemma log_log_succ_sub_bounds {n : ℕ} (hn3 : 3 ≤ n) :
    (1 : ℝ) / (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)) ≤
      Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ)) ∧
    Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ)) ≤
      (1 : ℝ) / ((n : ℝ) * Real.log (n : ℝ)) := by
  let L₂ : ℝ → ℝ := fun x => Real.log (Real.log x)
  have hn_lt : (n : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self n
  have hlog3_gt1 : (1 : ℝ) < Real.log (3 : ℝ) := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have h1 := Real.exp_one_lt_d9
    linarith
  have hn3_r : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
  have hderiv : ∀ x ∈ Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ),
      HasDerivAt L₂ (1 / (x * Real.log x)) x := by
    intro x hx
    have hx_ge3 : (3 : ℝ) ≤ x := hn3_r.trans hx.1
    have hx_pos : 0 < x := by linarith
    have hlogx_gt1 : 1 < Real.log x := lt_of_lt_of_le hlog3_gt1 (Real.log_le_log (by norm_num) hx_ge3)
    have hlogx_pos : 0 < Real.log x := lt_trans zero_lt_one hlogx_gt1
    have hd1 : HasDerivAt Real.log (1 / x) x := (hasDerivAt_id' x).log hx_pos.ne'
    have hd2 := hd1.log hlogx_pos.ne'
    convert hd2 using 1
    field_simp [hx_pos.ne', hlogx_pos.ne']
  have hcont : ContinuousOn L₂ (Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ)) :=
    fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
  rcases exists_hasDerivAt_eq_slope L₂ _ hn_lt hcont
      (fun x hx => hderiv x ⟨hx.1.le, hx.2.le⟩) with ⟨c, hc, hslope⟩
  have hsub1 : ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := by push_cast; ring
  rw [hsub1, div_one] at hslope
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hc_pos : (0 : ℝ) < c := lt_trans hn_pos hc.1
  have hlogn_pos : 0 < Real.log (n : ℝ) :=
    lt_trans zero_lt_one (lt_of_lt_of_le hlog3_gt1 (Real.log_le_log (by norm_num) hn3_r))
  have hlogc_pos : 0 < Real.log c :=
    lt_of_lt_of_le hlogn_pos (Real.log_le_log hn_pos hc.1.le)
  dsimp [L₂] at hslope
  rw [← hslope]
  constructor
  · refine one_div_le_one_div_of_le (mul_pos hc_pos hlogc_pos) ?_
    exact mul_le_mul hc.2.le (Real.log_le_log hc_pos hc.2.le) hlogc_pos.le (by positivity)
  · refine one_div_le_one_div_of_le (mul_pos hn_pos hlogn_pos) ?_
    exact mul_le_mul hc.1.le (Real.log_le_log hn_pos hc.1.le) hlogn_pos.le hc_pos.le

/-- Asymptotic ratio `log ⌊N^a⌋₊ / log N → a` for `0 < a`. -/
lemma tendsto_log_floor_rpow_div_log {a : ℝ} (ha : 0 < a) :
    Tendsto (fun N : ℕ => Real.log ((⌊(N : ℝ) ^ a⌋₊ : ℕ) : ℝ) / Real.log (N : ℝ))
      atTop (𝓝 a) := by
  have hr : Tendsto (fun N : ℕ => (N : ℝ) ^ a) atTop atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  have hlog_inf : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlo : Tendsto (fun N : ℕ => a - Real.log 2 / Real.log (N : ℝ)) atTop (𝓝 a) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hlog_inf)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 3, hr.eventually_ge_atTop 2] with N hN3 hra
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hfl_lo : (1 / 2 : ℝ) * (N : ℝ) ^ a ≤ ((⌊(N : ℝ) ^ a⌋₊ : ℕ) : ℝ) := by
      have := Nat.sub_one_lt_floor ((N : ℝ) ^ a)
      linarith
    have h1 := Real.log_le_log (by positivity) hfl_lo
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hN_pos,
      show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv] at h1
    rw [le_div_iff₀ hlogN_pos]
    have h2 : (a - Real.log 2 / Real.log (N : ℝ)) * Real.log (N : ℝ) =
        a * Real.log (N : ℝ) - Real.log 2 := by
      field_simp [hlogN_pos.ne']
    linarith
  · filter_upwards [Filter.eventually_ge_atTop 3, hr.eventually_ge_atTop 2] with N hN3 hra
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hfl_pos : (0 : ℝ) < ((⌊(N : ℝ) ^ a⌋₊ : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.floor_pos.mpr (by linarith))
    have hfl_hi : ((⌊(N : ℝ) ^ a⌋₊ : ℕ) : ℝ) ≤ (N : ℝ) ^ a := Nat.floor_le (by positivity)
    have h1 := Real.log_le_log hfl_pos hfl_hi
    rw [Real.log_rpow hN_pos] at h1
    exact (div_le_iff₀ hlogN_pos).mpr (by linarith)

/-- **Unconditional Rpow Mertens Reciprocal Sum Theorem**:
For any `0 < a ≤ b`, `∑_{p ∈ (⌊N^a⌋₊, ⌊N^b⌋₊] ∩ ℙ} 1 / p → Real.log (b / a)` as `N → ∞`. -/
theorem tendsto_sum_prime_inv_rpow {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Tendsto
      (fun N : ℕ =>
        ∑ p ∈ (Finset.Ioc ⌊(N : ℝ) ^ a⌋₊ ⌊(N : ℝ) ^ b⌋₊).filter Nat.Prime,
          (1 : ℝ) / (p : ℝ))
      atTop (𝓝 (Real.log (b / a))) := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · simp [div_self ha.ne', Real.log_one]
  have hb : 0 < b := lt_trans ha hab_lt
  let Afn : ℕ → ℕ := fun N => ⌊(N : ℝ) ^ a⌋₊
  let Bfn : ℕ → ℕ := fun N => ⌊(N : ℝ) ^ b⌋₊
  have hA_top : Tendsto Afn atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop)
  have hB_top : Tendsto Bfn atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop hb).comp tendsto_natCast_atTop_atTop)
  -- `π(n) / n → 0`:
  have hpi_div_zero : Tendsto (fun n : ℕ => (n.primeCounting : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    have h1 := tendsto_primeCounting_mul_log_div.mul
      (tendsto_const_nhds (x := (1 : ℝ)).div_atTop
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
    rw [mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 3] with n hn3
    dsimp only [Function.comp_apply]
    have hlog_ne : Real.log (n : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hlog_ne, hn_ne]
  -- `log(log Bfn / log Afn) → log(b / a)`:
  have hlog_ratio :
      Tendsto (fun N : ℕ => Real.log (Real.log (Bfn N : ℝ) / Real.log (Afn N : ℝ)))
        atTop (𝓝 (Real.log (b / a))) := by
    have hquot : Tendsto (fun N : ℕ => Real.log (Bfn N : ℝ) / Real.log (Afn N : ℝ))
        atTop (𝓝 (b / a)) := by
      have hdiv := (tendsto_log_floor_rpow_div_log hb).div (tendsto_log_floor_rpow_div_log ha) ha.ne'
      refine hdiv.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 3, hA_top.eventually_ge_atTop 3] with N hN3 hA3
      have hlogN_ne : Real.log (N : ℝ) ≠ 0 :=
        (Real.log_pos (by exact_mod_cast (by omega : 1 < N))).ne'
      dsimp [Afn, Bfn]
      field_simp [hlogN_ne]
    exact (Real.continuousAt_log (div_pos hb ha).ne').tendsto.comp hquot
  -- Squeeze the Abel sum for arbitrary `η > 0`:
  rw [Metric.tendsto_atTop]
  intro η hη
  set L_val : ℝ := Real.log (b / a)
  have hL_pos : 0 < L_val := Real.log_pos ((one_lt_div ha).mpr hab_lt)
  set ε : ℝ := min (1 / 4 : ℝ) (η / (16 * (L_val + 1)))
  have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  have hpnt_ev := (Metric.tendsto_atTop.mp tendsto_primeCounting_mul_log_div) ε hε_pos
  rcases hpnt_ev with ⟨N_pnt, hNpnt⟩
  have hev_all : ∀ᶠ N : ℕ in atTop,
      3 ≤ Afn N ∧ N_pnt ≤ Afn N ∧ Afn N ≤ Bfn N ∧
      1 / ε ≤ (Afn N : ℝ) ∧ 1 / ε ≤ Real.log (Afn N : ℝ) ∧
      |(Bfn N).primeCounting / (Bfn N : ℝ)| < η / 8 ∧
      |(Afn N).primeCounting / (Afn N : ℝ)| < η / 8 ∧
      |Real.log (Real.log (Bfn N : ℝ) / Real.log (Afn N : ℝ)) - L_val| < min (η / 4) 1 := by
    have hAB_ev : ∀ᶠ N : ℕ in atTop, Afn N ≤ Bfn N := by
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN1
      exact Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hN1) hab_lt.le)
    have hAc_top : Tendsto (fun N : ℕ => (Afn N : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hA_top
    have hAlog_top : Tendsto (fun N : ℕ => Real.log (Afn N : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp hAc_top
    have hpiB := ((Metric.tendsto_nhds.mp (hpi_div_zero.comp hB_top)) (η / 8) (by positivity))
    have hpiA := ((Metric.tendsto_nhds.mp (hpi_div_zero.comp hA_top)) (η / 8) (by positivity))
    have hlr := ((Metric.tendsto_nhds.mp hlog_ratio) (min (η / 4) 1) (lt_min (by positivity) zero_lt_one))
    filter_upwards [hA_top.eventually_ge_atTop 3,
      hA_top.eventually_ge_atTop N_pnt,
      hAB_ev,
      hAc_top.eventually_ge_atTop (1 / ε),
      hAlog_top.eventually_ge_atTop (1 / ε),
      hpiB, hpiA, hlr] with N h1 h2 h3 h4 h5 h6 h7 h8
    simp only [Real.dist_eq, sub_zero, Function.comp_apply] at h6 h7 h8
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  rcases Filter.eventually_atTop.mp hev_all with ⟨N₁, hN₁⟩
  refine ⟨N₁, fun N hN => ?_⟩
  rcases hN₁ N hN with ⟨hA3, hA_pnt, hAB, hA_inv, hlogA_inv, hpiB, hpiA, hlr⟩
  rw [Real.dist_eq]
  have habel := sum_Ioc_filter_prime_inv_eq_abel (A := Afn N) (B := Bfn N) (by omega) hAB
  change |(∑ p ∈ (Finset.Ioc (Afn N) (Bfn N)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) - L_val| < η
  rw [habel]
  -- Telescope `L₂(n + 1) - L₂(n)` across `n ∈ Ico (Afn N) (Bfn N)`:
  let L₂ : ℕ → ℝ := fun n => Real.log (Real.log (n : ℝ))
  have htel :
      (∑ n ∈ Finset.Ico (Afn N) (Bfn N), (L₂ (n + 1) - L₂ n)) =
        Real.log (Real.log (Bfn N : ℝ) / Real.log (Afn N : ℝ)) := by
    rw [Finset.sum_Ico_sub L₂ hAB]
    dsimp [L₂]
    have hlogA_pos : 0 < Real.log (Afn N : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < Afn N))
    have hlogB_pos : 0 < Real.log (Bfn N : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < Bfn N))
    rw [Real.log_div hlogB_pos.ne' hlogA_pos.ne']
  have hLR_nn : 0 ≤ Real.log (Real.log (Bfn N : ℝ) / Real.log (Afn N : ℝ)) := by
    refine Real.log_nonneg ((one_le_div
      (Real.log_pos (by exact_mod_cast (by omega : 1 < Afn N)))).mpr ?_)
    exact Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hAB)
  have hLR_hi : Real.log (Real.log (Bfn N : ℝ) / Real.log (Afn N : ℝ)) ≤ L_val + 1 := by
    have := (abs_lt.mp (lt_of_lt_of_le hlr (min_le_right _ _))).2
    linarith
  -- Termwise upper and lower bounds on `(n.primeCounting : ℝ) / (n * (n + 1))`:
  have hterm_bounds : ∀ n ∈ Finset.Ico (Afn N) (Bfn N),
      (1 - 2 * ε) * (L₂ (n + 1) - L₂ n) ≤
        (n.primeCounting : ℝ) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) ∧
      (n.primeCounting : ℝ) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) ≤
        (1 + 3 * ε) * (L₂ (n + 1) - L₂ n) := by
    intro n hn
    rcases Finset.mem_Ico.mp hn with ⟨hAn, _⟩
    have hn3 : 3 ≤ n := hA3.trans hAn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogn_pos : 0 < Real.log (n : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hlogn1_pos : 0 < Real.log ((n + 1 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < n + 1))
    have hpnt_n := hNpnt n (hA_pnt.trans hAn)
    rw [Real.dist_eq] at hpnt_n
    rcases abs_lt.mp hpnt_n with ⟨hpnt_lo, hpnt_hi⟩
    have hpi_lo : (1 - ε) * ((n : ℝ) / Real.log (n : ℝ)) ≤ (n.primeCounting : ℝ) := by
      have h1 : 1 - ε < (Real.log (n : ℝ) / (n : ℝ)) * (n.primeCounting : ℝ) := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1.le (div_nonneg hn_pos.le hlogn_pos.le)
      have hc : ((n : ℝ) / Real.log (n : ℝ)) *
          ((Real.log (n : ℝ) / (n : ℝ)) * (n.primeCounting : ℝ)) = (n.primeCounting : ℝ) := by
        field_simp [hn_pos.ne', hlogn_pos.ne']
      rw [hc] at h2
      linarith
    have hpi_hi : (n.primeCounting : ℝ) ≤ (1 + ε) * ((n : ℝ) / Real.log (n : ℝ)) := by
      have h1 : (Real.log (n : ℝ) / (n : ℝ)) * (n.primeCounting : ℝ) < 1 + ε := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1.le (div_nonneg hn_pos.le hlogn_pos.le)
      have hc : ((n : ℝ) / Real.log (n : ℝ)) *
          ((Real.log (n : ℝ) / (n : ℝ)) * (n.primeCounting : ℝ)) = (n.primeCounting : ℝ) := by
        field_simp [hn_pos.ne', hlogn_pos.ne']
      rw [hc] at h2
      linarith
    rcases log_log_succ_sub_bounds hn3 with ⟨hL2_lo, hL2_hi⟩
    have hε_le : ε ≤ 1 / 4 := min_le_left _ _
    constructor
    · -- Lower bound: `n / (n + 1) ≥ 1 - ε`:
      have hrat_n : 1 - ε ≤ (n : ℝ) / ((n + 1 : ℕ) : ℝ) := by
        rw [le_div_iff₀ hn1_pos]
        have h1 : (1 : ℝ) ≤ (Afn N : ℝ) * ε := (div_le_iff₀ hε_pos).mp hA_inv
        have h2 : (Afn N : ℝ) * ε ≤ (n : ℝ) * ε :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hAn) hε_pos.le
        have h3 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
        have h4 : (1 - ε) * ((n : ℝ) + 1) = (n : ℝ) + 1 - (n : ℝ) * ε - ε := by ring
        rw [h3, h4]
        linarith only [h1, h2, hε_pos]
      have hdiv_lo :
          ((1 - ε) * (1 - ε)) * ((1 : ℝ) / ((n : ℝ) * Real.log (n : ℝ))) ≤
            (n.primeCounting : ℝ) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
        calc
          ((1 - ε) * (1 - ε)) * ((1 : ℝ) / ((n : ℝ) * Real.log (n : ℝ)))
              = ((1 - ε) / Real.log (n : ℝ)) * ((1 - ε) / (n : ℝ)) := by ring
          _ ≤ ((1 - ε) / Real.log (n : ℝ)) * (((n : ℝ) / ((n + 1 : ℕ) : ℝ)) / (n : ℝ)) :=
                mul_le_mul_of_nonneg_left
                  (div_le_div_of_nonneg_right hrat_n hn_pos.le)
                  (div_nonneg (by linarith only [hε_le]) hlogn_pos.le)
          _ = ((1 - ε) * ((n : ℝ) / Real.log (n : ℝ))) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
                field_simp [hn_pos.ne', hn1_pos.ne', hlogn_pos.ne']
          _ ≤ (n.primeCounting : ℝ) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) :=
                div_le_div_of_nonneg_right hpi_lo (by positivity)
      have h12 : 1 - 2 * ε ≤ (1 - ε) * (1 - ε) := by
        have hsq : 0 ≤ ε ^ 2 := sq_nonneg ε
        linarith [show (1 - ε) * (1 - ε) = 1 - 2 * ε + ε ^ 2 by ring]
      have hL2_nn : 0 ≤ L₂ (n + 1) - L₂ n :=
        (by positivity : (0 : ℝ) ≤ 1 / (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ))).trans hL2_lo
      calc
        (1 - 2 * ε) * (L₂ (n + 1) - L₂ n)
            ≤ ((1 - ε) * (1 - ε)) * (L₂ (n + 1) - L₂ n) :=
              mul_le_mul_of_nonneg_right h12 hL2_nn
        _ ≤ ((1 - ε) * (1 - ε)) * ((1 : ℝ) / ((n : ℝ) * Real.log (n : ℝ))) :=
              mul_le_mul_of_nonneg_left hL2_hi (by linarith only [h12, hε_le])
        _ ≤ (n.primeCounting : ℝ) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) := hdiv_lo
    · -- Upper bound: `log(n + 1) ≤ (1 + ε) * log n`:
      have hlog_step : Real.log ((n + 1 : ℕ) : ℝ) ≤ (1 + ε) * Real.log (n : ℝ) := by
        have h1 : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
          have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
          push_cast; linarith
        have h2 := Real.log_le_log hn1_pos h1
        rw [Real.log_mul zero_lt_two.ne' hn_pos.ne'] at h2
        have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
          rw [Real.log_le_iff_le_exp zero_lt_two]
          linarith [Real.add_one_le_exp (1 : ℝ)]
        have h3 : (1 : ℝ) ≤ Real.log (Afn N : ℝ) * ε := (div_le_iff₀ hε_pos).mp hlogA_inv
        have h4 : Real.log (Afn N : ℝ) * ε ≤ Real.log (n : ℝ) * ε :=
          mul_le_mul_of_nonneg_right
            (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hAn)) hε_pos.le
        have h5 : (1 + ε) * Real.log (n : ℝ) = Real.log (n : ℝ) + Real.log (n : ℝ) * ε := by ring
        linarith only [h2, hlog2, h3, h4, h5]
      have hinv_log :
          (1 : ℝ) / Real.log (n : ℝ) ≤ (1 + ε) * ((1 : ℝ) / Real.log ((n + 1 : ℕ) : ℝ)) := by
        rw [div_le_iff₀ hlogn_pos,
          show (1 + ε) * (1 / Real.log ((n + 1 : ℕ) : ℝ)) * Real.log (n : ℝ) =
            ((1 + ε) * Real.log (n : ℝ)) / Real.log ((n + 1 : ℕ) : ℝ) by ring,
          one_le_div hlogn1_pos]
        exact hlog_step
      have hdiv_hi :
          (n.primeCounting : ℝ) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) ≤
            ((1 + ε) * (1 + ε)) * ((1 : ℝ) / (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ))) := by
        calc
          (n.primeCounting : ℝ) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))
              ≤ ((1 + ε) * ((n : ℝ) / Real.log (n : ℝ))) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) :=
                div_le_div_of_nonneg_right hpi_hi (by positivity)
          _ = ((1 + ε) / ((n + 1 : ℕ) : ℝ)) * ((1 : ℝ) / Real.log (n : ℝ)) := by
                field_simp [hn_pos.ne', hn1_pos.ne', hlogn_pos.ne']
          _ ≤ ((1 + ε) / ((n + 1 : ℕ) : ℝ)) * ((1 + ε) * ((1 : ℝ) / Real.log ((n + 1 : ℕ) : ℝ))) :=
                mul_le_mul_of_nonneg_left hinv_log (by positivity)
          _ = ((1 + ε) * (1 + ε)) * ((1 : ℝ) / (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ))) := by
                ring
      have h13 : (1 + ε) * (1 + ε) ≤ 1 + 3 * ε := by
        have hsq : ε * ε ≤ ε := mul_le_of_le_one_left hε_pos.le (by linarith only [hε_le])
        linarith [show (1 + ε) * (1 + ε) = 1 + 2 * ε + ε * ε by ring]
      calc
        (n.primeCounting : ℝ) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))
            ≤ ((1 + ε) * (1 + ε)) * ((1 : ℝ) / (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ))) :=
              hdiv_hi
        _ ≤ ((1 + ε) * (1 + ε)) * (L₂ (n + 1) - L₂ n) :=
              mul_le_mul_of_nonneg_left hL2_lo (by positivity)
        _ ≤ (1 + 3 * ε) * (L₂ (n + 1) - L₂ n) :=
              mul_le_mul_of_nonneg_right h13
                ((by positivity : (0 : ℝ) ≤ 1 / (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ))).trans hL2_lo)
  have hsum_lo :
      (1 - 2 * ε) * Real.log (Real.log (Bfn N : ℝ) / Real.log (Afn N : ℝ)) ≤
        ∑ n ∈ Finset.Ico (Afn N) (Bfn N),
          (n.primeCounting : ℝ) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
    rw [← htel, Finset.mul_sum]
    exact Finset.sum_le_sum fun n hn => (hterm_bounds n hn).1
  have hsum_hi :
      (∑ n ∈ Finset.Ico (Afn N) (Bfn N),
        (n.primeCounting : ℝ) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))) ≤
      (1 + 3 * ε) * Real.log (Real.log (Bfn N : ℝ) / Real.log (Afn N : ℝ)) := by
    rw [← htel, Finset.mul_sum]
    exact Finset.sum_le_sum fun n hn => (hterm_bounds n hn).2
  have hε_bound : 3 * ε * (L_val + 1) < η / 4 := by
    have h1 : ε ≤ η / (16 * (L_val + 1)) := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 3 * (L_val + 1))
    have hc : (η / (16 * (L_val + 1))) * (3 * (L_val + 1)) = (3 / 16 : ℝ) * η := by
      field_simp [show L_val + 1 ≠ 0 by positivity]
    linarith only [h2, hc, hη]
  have hsum_diff :
      |(∑ n ∈ Finset.Ico (Afn N) (Bfn N),
          (n.primeCounting : ℝ) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))) -
        Real.log (Real.log (Bfn N : ℝ) / Real.log (Afn N : ℝ))| < η / 4 := by
    set LR := Real.log (Real.log (Bfn N : ℝ) / Real.log (Afn N : ℝ))
    have hmul_lr : 3 * ε * LR ≤ 3 * ε * (L_val + 1) :=
      mul_le_mul_of_nonneg_left hLR_hi (by positivity)
    have h2_le_3 : 2 * ε * LR ≤ 3 * ε * LR :=
      mul_le_mul_of_nonneg_right (by linarith only [hε_pos]) hLR_nn
    rw [abs_lt]
    constructor
    · have h1 : (1 - 2 * ε) * LR - LR = -(2 * ε * LR) := by ring
      linarith only [hsum_lo, h1, h2_le_3, hmul_lr, hε_bound]
    · have h1 : (1 + 3 * ε) * LR - LR = 3 * ε * LR := by ring
      linarith only [hsum_hi, h1, hmul_lr, hε_bound]
  have hlr_d4 : |Real.log (Real.log (Bfn N : ℝ) / Real.log (Afn N : ℝ)) - L_val| < η / 4 :=
    lt_of_lt_of_le hlr (min_le_left _ _)
  rcases abs_lt.mp hpiB with ⟨hpiB1, hpiB2⟩
  rcases abs_lt.mp hpiA with ⟨hpiA1, hpiA2⟩
  rcases abs_lt.mp hsum_diff with ⟨hsd1, hsd2⟩
  rcases abs_lt.mp hlr_d4 with ⟨hlr1, hlr2⟩
  rw [abs_lt]
  constructor <;> linarith only [hpiB1, hpiB2, hpiA1, hpiA2, hsd1, hsd2, hlr1, hlr2]

/-! ### Part 3B: Unconditional Lean Discharge of `hrough_oneVar` (`roughOneVarLiouvilleModel ≤
-(85 / 1000) * twinSieveScale`) Purely From Rational PNT & Rpow Mertens Telescoping -/

private lemma log_div_le_sub_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.log (b / a) ≤ (b - a) / a := by
  have h := Real.log_le_sub_one_of_pos (div_pos hb ha)
  have halg : b / a - 1 = (b - a) / a := by field_simp [ha.ne']
  linarith

private lemma sub_div_le_log_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (b - a) / b ≤ Real.log (b / a) := by
  have h := Real.log_le_sub_one_of_pos (div_pos ha hb)
  have hlog : Real.log (a / b) = -Real.log (b / a) := by
    rw [Real.log_div ha.ne' hb.ne', Real.log_div hb.ne' ha.ne']; ring
  have halg : a / b - 1 = -((b - a) / b) := by field_simp [hb.ne']; ring
  linarith

/-- On `z`-rough integers `1 ≤ n < z ^ 4` (`3 ≤ z`), `oddSingularSeries n` has at most `3` prime
factors `≥ z`, trapping `oddSingularSeries n` inside `[1, (1 + 1 / (z - 2))^3]`. -/
theorem oddSingularSeries_rough_bounds {z n : ℕ}
    (hz3 : 3 ≤ z) (hn1 : 1 ≤ n) (hrough : IsRough z n) (hlt : n < z ^ 4) :
    1 ≤ oddSingularSeries n ∧
      oddSingularSeries n ≤ (1 + (1 : ℝ) / ((z - 2 : ℕ) : ℝ)) ^ 3 := by
  unfold oddSingularSeries
  let P := n.primeFactors.filter (fun p => 3 ≤ p)
  have hz_each : ∀ p ∈ P, z ≤ p := by
    intro p hp
    rcases Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1 with ⟨hp_pr, hp_dvd, _⟩
    exact hrough p hp_pr hp_dvd
  have hcard_le3 : P.card ≤ 3 := by
    have hpow_le : z ^ P.card ≤ ∏ p ∈ P, p := by
      calc z ^ P.card = ∏ _p ∈ P, z := by simp
        _ ≤ ∏ p ∈ P, p := Finset.prod_le_prod fun p hp => hz_each p hp
    have hsub_pf : P ⊆ n.primeFactors := Finset.filter_subset _ _
    have hprod_pf : (∏ p ∈ P, p) ≤ ∏ p ∈ n.primeFactors, p :=
      Finset.prod_le_prod_of_subset_of_one_le hsub_pf
        fun p hp _ => (Nat.mem_primeFactors.mp hp).1.pos
    have hdvd_n : (∏ p ∈ n.primeFactors, p) ≤ n :=
      Nat.le_of_dvd hn1 (Nat.prod_primeFactors_dvd n)
    have hpow_lt : z ^ P.card < z ^ 4 :=
      lt_of_le_of_lt (hpow_le.trans (hprod_pf.trans hdvd_n)) hlt
    by_contra hgt3
    have hge4 : 4 ≤ P.card := by omega
    have := Nat.pow_le_pow_right (by omega : 0 < z) hge4
    omega
  have hterm_bounds : ∀ p ∈ P,
      (1 : ℝ) ≤ (((p - 1 : ℕ) : ℝ) / ((p - 2 : ℕ) : ℝ)) ∧
        (((p - 1 : ℕ) : ℝ) / ((p - 2 : ℕ) : ℝ)) ≤ 1 + (1 : ℝ) / ((z - 2 : ℕ) : ℝ) := by
    intro p hp
    have hzp : z ≤ p := hz_each p hp
    have hp3 : 3 ≤ p := hz3.trans hzp
    have hp2_pos : (0 : ℝ) < ((p - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hz2_pos : (0 : ℝ) < ((z - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsplit : (((p - 1 : ℕ) : ℝ) / ((p - 2 : ℕ) : ℝ)) =
        1 + (1 : ℝ) / ((p - 2 : ℕ) : ℝ) := by
      have hc : ((p - 1 : ℕ) : ℝ) = ((p - 2 : ℕ) : ℝ) + 1 := by
        have : p - 1 = (p - 2) + 1 := by omega
        exact_mod_cast this
      rw [hc, add_div, div_self hp2_pos.ne']
    rw [hsplit]
    refine ⟨le_add_of_nonneg_right (by positivity), add_le_add_right ?_ 1⟩
    exact one_div_le_one_div_of_le hz2_pos (Nat.cast_le.mpr (by omega))
  have hbase_ge1 : (1 : ℝ) ≤ 1 + (1 : ℝ) / ((z - 2 : ℕ) : ℝ) :=
    le_add_of_nonneg_right (by positivity)
  constructor
  · calc (1 : ℝ) = ∏ _p ∈ P, (1 : ℝ) := by simp
      _ ≤ ∏ p ∈ P, (((p - 1 : ℕ) : ℝ) / ((p - 2 : ℕ) : ℝ)) :=
          Finset.prod_le_prod₀ (fun _ _ => zero_le_one) (fun p hp => (hterm_bounds p hp).1)
  · calc (∏ p ∈ P, (((p - 1 : ℕ) : ℝ) / ((p - 2 : ℕ) : ℝ)))
        ≤ ∏ _p ∈ P, (1 + (1 : ℝ) / ((z - 2 : ℕ) : ℝ)) :=
          Finset.prod_le_prod₀ (fun p hp => zero_le_one.trans (hterm_bounds p hp).1)
            (fun p hp => (hterm_bounds p hp).2)
      _ = (1 + (1 : ℝ) / ((z - 2 : ℕ) : ℝ)) ^ P.card := by simp
      _ ≤ (1 + (1 : ℝ) / ((z - 2 : ℕ) : ℝ)) ^ 3 :=
          pow_le_pow_right₀ hbase_ge1 hcard_le3

lemma localTwinWeight_nonneg {C₂ : ℝ} (hC₂ : 0 ≤ C₂) (n : ℕ) :
    0 ≤ localTwinWeight C₂ n := by
  unfold localTwinWeight
  split_ifs with hle
  · exact le_rfl
  · have hn4 : 4 ≤ n := by omega
    have hoss : 0 ≤ oddSingularSeries n := by
      rw [oddSingularSeries_eq_sum_oddSqfreeDivisors (by omega)]
      exact Finset.sum_nonneg fun _ _ => by positivity
    have hlog : 0 < Real.log ((n - 2 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < n - 2))
    exact div_nonneg (mul_nonneg (mul_nonneg zero_le_two hC₂) hoss) hlog.le

/-- **Unconditional `Ω = 1` Slice Lower Bound (`M_{rough,1} ≥ (9995 / 10000) * W`)**. -/
theorem eventually_roughOneVarOmegaSlice_one_ge {C₂ : ℝ} (hC₂ : 0 < C₂) :
    ∀ᶠ N : ℕ in atTop,
      (9995 / 10000 : ℝ) * twinSieveScale C₂ N ≤
        roughOneVarOmegaSlice 1 C₂
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N := by
  have hpnt_N := (Metric.tendsto_atTop.mp tendsto_primeCounting_mul_log_div)
    (2 / 10000 : ℝ) (by norm_num)
  rcases hpnt_N with ⟨N₀, hN₀⟩
  have hr73 : Tendsto (fun N : ℕ => (N : ℝ) ^ (73 / 100 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 73 / 100)).comp tendsto_natCast_atTop_atTop
  have hr27 : Tendsto (fun N : ℕ => (N : ℝ) ^ (27 / 100 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 27 / 100)).comp tendsto_natCast_atTop_atTop
  have hlog_top : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_ge_atTop (max 40000 (10000 * (N₀ + 4))),
    hr73.eventually_ge_atTop 40000,
    hr27.eventually_ge_atTop 8,
    hlog_top.eventually_ge_atTop 100] with N hN_big h73 h27 hlog100
  set z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
  set A := N / 10000
  have hN_ge_40k : 40000 ≤ N := (le_max_left _ _).trans hN_big
  have hN_ge_N0 : 10000 * (N₀ + 4) ≤ N := (le_max_right _ _).trans hN_big
  have hA_ge_N0 : N₀ ≤ A := by dsimp [A]; omega
  have hA_ge4 : 4 ≤ A := by dsimp [A]; omega
  have hN_ge_N0' : N₀ ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  have hz_add2_le_A : z + 2 ≤ A := by
    have hz_r : (z : ℝ) ≤ (N : ℝ) ^ (27 / 100 : ℝ) := Nat.floor_le (by positivity)
    have hN_split : (N : ℝ) = (N : ℝ) ^ (27 / 100 : ℝ) * (N : ℝ) ^ (73 / 100 : ℝ) := by
      conv_lhs => rw [← Real.rpow_one (N : ℝ)]
      rw [← Real.rpow_add hN_pos]; congr 1; norm_num
    have hz_le_div : 40000 * (z : ℝ) ≤ (N : ℝ) := by
      rw [hN_split]
      calc 40000 * (z : ℝ)
          ≤ (N : ℝ) ^ (73 / 100 : ℝ) * (N : ℝ) ^ (27 / 100 : ℝ) :=
            mul_le_mul h73 hz_r (Nat.cast_nonneg _) (by positivity)
        _ = (N : ℝ) ^ (27 / 100 : ℝ) * (N : ℝ) ^ (73 / 100 : ℝ) := mul_comm _ _
    have hz_nat : 40000 * z ≤ N := by exact_mod_cast hz_le_div
    dsimp [A]; omega
  -- Embed `P_sub := (Ioc A N).filter Nat.Prime` into the `Ω = 1` slice:
  let P_sub := (Finset.Ioc A N).filter Nat.Prime
  let S₁ := (Finset.Ioc (z + 2) (N + 2)).filter
    (fun n => n % 2 = 1 ∧ IsRough z n ∧ bigOmega n = 1)
  have hsub : P_sub ⊆ S₁ := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp_ioc, hp_pr⟩
    rcases Finset.mem_Ioc.mp hp_ioc with ⟨hAp, hpN⟩
    have hp_odd : p % 2 = 1 := hp_pr.eq_two_or_odd.resolve_left (by omega)
    have hp_rough : IsRough z p := by
      intro q hq_pr hq_dvd
      have hqp := ((Nat.dvd_prime hp_pr).mp hq_dvd).resolve_left hq_pr.ne_one
      omega
    have hp_om1 : bigOmega p = 1 := (natPrime_iff_bigOmega_eq_one (by omega)).mp hp_pr
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, hp_odd, hp_rough, hp_om1⟩
  have hz3 : 3 ≤ z := by have : 8 ≤ z := Nat.le_floor h27; omega
  have hN2_lt_z4 : N + 2 < z ^ 4 := by
    have hz_lo : (1 / 2 : ℝ) * (N : ℝ) ^ (27 / 100 : ℝ) ≤ (z : ℝ) := by
      have := Nat.sub_one_lt_floor ((N : ℝ) ^ (27 / 100 : ℝ)); linarith
    have hz4 : (1 / 16 : ℝ) * (N : ℝ) ^ (108 / 100 : ℝ) ≤ (z : ℝ) ^ 4 := by
      have h1 := pow_le_pow_left₀ (by positivity) hz_lo 4
      have h2 : ((1 / 2 : ℝ) * (N : ℝ) ^ (27 / 100 : ℝ)) ^ 4 =
          (1 / 16 : ℝ) * (N : ℝ) ^ (108 / 100 : ℝ) := by
        rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (27 / 100 : ℝ)) 4, ← Real.rpow_mul hN_pos.le]
        norm_num
      linarith
    have hN8 : (32 : ℝ) ≤ (N : ℝ) ^ (8 / 100 : ℝ) := by
      have hexp := Real.exp_le_exp.mpr (show (4 : ℝ) ≤ (8 / 100 : ℝ) * Real.log (N : ℝ) by
        linarith only [hlog100])
      rw [mul_comm, ← Real.rpow_def_of_pos hN_pos] at hexp
      have he4 : (32 : ℝ) ≤ Real.exp 4 := by
        have h27 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have h4 : (Real.exp 1) ^ 4 = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
        calc (32 : ℝ) ≤ (2.7 : ℝ) ^ 4 := by norm_num
          _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) h27 4
          _ = Real.exp 4 := h4
      exact he4.trans hexp
    have h108 : (N : ℝ) ^ (108 / 100 : ℝ) = (N : ℝ) * (N : ℝ) ^ (8 / 100 : ℝ) := by
      rw [← Real.rpow_one_add' hN_pos.le (by norm_num)]; congr 1; norm_num
    have hr : (N + 2 : ℝ) < (z : ℝ) ^ 4 := by
      have hN4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 4 ≤ N by omega)
      calc (N + 2 : ℝ) < 2 * (N : ℝ) := by linarith only [hN4]
        _ = (1 / 16 : ℝ) * ((N : ℝ) * 32) := by ring
        _ ≤ (1 / 16 : ℝ) * ((N : ℝ) * (N : ℝ) ^ (8 / 100 : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hN8 hN_pos.le) (by norm_num)
        _ = (1 / 16 : ℝ) * (N : ℝ) ^ (108 / 100 : ℝ) := by rw [← h108]
        _ ≤ (z : ℝ) ^ 4 := hz4
    exact_mod_cast hr
  have hpt_lo : ∀ p ∈ P_sub, 2 * C₂ / Real.log (N : ℝ) ≤ localTwinWeight C₂ p := by
    intro p hp
    have hpS := hsub hp
    rcases Finset.mem_filter.mp hpS with ⟨_, _, hrough, _⟩
    rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1 with ⟨hAp, hpN⟩
    have hp4 : 4 < p := lt_of_le_of_lt hA_ge4 hAp
    unfold localTwinWeight
    rw [ite_eq_right_iff.mpr (fun h => by omega)]
    have hoss1 : 1 ≤ oddSingularSeries p :=
      (oddSingularSeries_rough_bounds hz3 (by omega) hrough (by omega)).1
    have hlogp_pos : 0 < Real.log ((p - 2 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < p - 2))
    have hlogp_le : Real.log ((p - 2 : ℕ) : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr (by omega))
    calc 2 * C₂ / Real.log (N : ℝ)
        ≤ (2 * C₂ * oddSingularSeries p) / Real.log (N : ℝ) :=
          div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) hoss1) hlogN_pos.le
      _ ≤ (2 * C₂ * oddSingularSeries p) / Real.log ((p - 2 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hlogp_pos hlogp_le
  -- Lower bound `P_sub.card`:
  have hAN : A ≤ N := Nat.div_le_self N 10000
  have hcard_eq : (P_sub.card : ℝ) = (N.primeCounting : ℝ) - (A.primeCounting : ℝ) :=
    card_Ioc_filter_prime_eq_sub hAN
  have hpN := hN₀ N hN_ge_N0'
  rw [Real.dist_eq] at hpN
  have hpiN_lo : (9998 / 10000 : ℝ) * ((N : ℝ) / Real.log (N : ℝ)) ≤ (N.primeCounting : ℝ) := by
    have h1 : (9998 / 10000 : ℝ) < (Real.log (N : ℝ) / (N : ℝ)) * (N.primeCounting : ℝ) := by
      linarith [(abs_lt.mp hpN).1]
    have h2 := mul_le_mul_of_nonneg_left h1.le (div_nonneg hN_pos.le hlogN_pos.le)
    have hc : ((N : ℝ) / Real.log (N : ℝ)) *
        ((Real.log (N : ℝ) / (N : ℝ)) * (N.primeCounting : ℝ)) = (N.primeCounting : ℝ) := by
      field_simp [hN_pos.ne', hlogN_pos.ne']
    rwa [hc, mul_comm ((N : ℝ) / Real.log (N : ℝ))] at h2
  have hpA := hN₀ A hA_ge_N0
  rw [Real.dist_eq] at hpA
  have hpiA_hi : (A.primeCounting : ℝ) ≤ (3 / 10000 : ℝ) * ((N : ℝ) / Real.log (N : ℝ)) := by
    have hA_pos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr (by omega)
    have hA_le : (A : ℝ) ≤ (N : ℝ) / 10000 := Nat.cast_div_le
    have hA_lo : (N : ℝ) / 20000 ≤ (A : ℝ) := by
      have h1 : N < 10000 * (A + 1) := by dsimp [A]; omega
      have h2 : (N : ℝ) < 10000 * ((A : ℝ) + 1) := by exact_mod_cast h1
      have h3 : (40000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge_40k
      linarith
    have hlog20k : Real.log (20000 : ℝ) ≤ 20 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have h27 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hp : (20000 : ℝ) ≤ (2.7 : ℝ) ^ 20 := by norm_num
      have he : (Real.exp 1) ^ 20 = Real.exp 20 := by rw [← Real.exp_nat_mul]; norm_num
      linarith [pow_le_pow_left₀ (by norm_num) h27 20]
    have hlogA_lo : (4 / 5 : ℝ) * Real.log (N : ℝ) ≤ Real.log (A : ℝ) := by
      have h1 := Real.log_le_log (by positivity) hA_lo
      rw [Real.log_div hN_pos.ne' (by norm_num)] at h1
      linarith
    have hlogA_pos : 0 < Real.log (A : ℝ) := by linarith
    have h1 : (Real.log (A : ℝ) / (A : ℝ)) * (A.primeCounting : ℝ) < 6 / 5 := by
      linarith [(abs_lt.mp hpA).2]
    have h2 := mul_le_mul_of_nonneg_left h1.le (div_nonneg hA_pos.le hlogA_pos.le)
    have hc : ((A : ℝ) / Real.log (A : ℝ)) *
        ((Real.log (A : ℝ) / (A : ℝ)) * (A.primeCounting : ℝ)) = (A.primeCounting : ℝ) := by
      field_simp [hA_pos.ne', hlogA_pos.ne']
    rw [hc] at h2
    calc (A.primeCounting : ℝ)
        ≤ ((A : ℝ) / Real.log (A : ℝ)) * (6 / 5 : ℝ) := h2
      _ ≤ (((N : ℝ) / 10000) / ((4 / 5 : ℝ) * Real.log (N : ℝ))) * (6 / 5 : ℝ) :=
          mul_le_mul_of_nonneg_right
            (div_le_div₀ (by positivity) hA_le (by positivity) hlogA_lo) (by norm_num)
      _ = (3 / 20000 : ℝ) * ((N : ℝ) / Real.log (N : ℝ)) := by ring
      _ ≤ (3 / 10000 : ℝ) * ((N : ℝ) / Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_right (by norm_num) (div_nonneg hN_pos.le hlogN_pos.le)
  have hcard_lo : (9995 / 10000 : ℝ) * ((N : ℝ) / Real.log (N : ℝ)) ≤ (P_sub.card : ℝ) := by
    rw [hcard_eq]
    linarith only [hpiN_lo, hpiA_hi]
  have hslice_ge : ∑ p ∈ P_sub, localTwinWeight C₂ p ≤ roughOneVarOmegaSlice 1 C₂ z z N := by
    unfold roughOneVarOmegaSlice
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => localTwinWeight_nonneg hC₂.le n
  have hsum_lo : (P_sub.card : ℝ) * (2 * C₂ / Real.log (N : ℝ)) ≤
      ∑ p ∈ P_sub, localTwinWeight C₂ p := by
    calc (P_sub.card : ℝ) * (2 * C₂ / Real.log (N : ℝ))
        = ∑ _p ∈ P_sub, (2 * C₂ / Real.log (N : ℝ)) := by simp
      _ ≤ ∑ p ∈ P_sub, localTwinWeight C₂ p := Finset.sum_le_sum hpt_lo
  calc (9995 / 10000 : ℝ) * twinSieveScale C₂ N
      = ((9995 / 10000 : ℝ) * ((N : ℝ) / Real.log (N : ℝ))) * (2 * C₂ / Real.log (N : ℝ)) := by
          unfold twinSieveScale; ring
    _ ≤ (P_sub.card : ℝ) * (2 * C₂ / Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard_lo (by positivity)
    _ ≤ ∑ p ∈ P_sub, localTwinWeight C₂ p := hsum_lo
    _ ≤ roughOneVarOmegaSlice 1 C₂ z z N := hslice_ge


/-- For all sufficiently large `N`, `N + 2 < ⌊N^{27/100}⌋₊ ^ 4`. -/
theorem eventually_add_two_lt_floor_rpow_27_100_pow_four :
    ∀ᶠ N : ℕ in atTop, N + 2 < ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ ^ 4 := by
  have hlog_top : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hr27 : Tendsto (fun N : ℕ => (N : ℝ) ^ (27 / 100 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 27 / 100)).comp tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_ge_atTop (4 : ℕ),
    hr27.eventually_ge_atTop 4,
    hlog_top.eventually_ge_atTop 100] with N hN4 h27 hlog100
  set z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hz_lo : (1 / 2 : ℝ) * (N : ℝ) ^ (27 / 100 : ℝ) ≤ (z : ℝ) := by
    have := Nat.sub_one_lt_floor ((N : ℝ) ^ (27 / 100 : ℝ)); linarith
  have hz4 : (1 / 16 : ℝ) * (N : ℝ) ^ (108 / 100 : ℝ) ≤ (z : ℝ) ^ 4 := by
    have h1 := pow_le_pow_left₀ (by positivity) hz_lo 4
    have h2 : ((1 / 2 : ℝ) * (N : ℝ) ^ (27 / 100 : ℝ)) ^ 4 =
        (1 / 16 : ℝ) * (N : ℝ) ^ (108 / 100 : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (27 / 100 : ℝ)) 4, ← Real.rpow_mul hN_pos.le]
      norm_num
    linarith
  have hN8 : (32 : ℝ) ≤ (N : ℝ) ^ (8 / 100 : ℝ) := by
    have hexp := Real.exp_le_exp.mpr (show (4 : ℝ) ≤ (8 / 100 : ℝ) * Real.log (N : ℝ) by
      linarith only [hlog100])
    rw [mul_comm, ← Real.rpow_def_of_pos hN_pos] at hexp
    have he4 : (32 : ℝ) ≤ Real.exp 4 := by
      have h27e : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h4 : (Real.exp 1) ^ 4 = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
      calc (32 : ℝ) ≤ (2.7 : ℝ) ^ 4 := by norm_num
        _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) h27e 4
        _ = Real.exp 4 := h4
    exact he4.trans hexp
  have h108 : (N : ℝ) ^ (108 / 100 : ℝ) = (N : ℝ) * (N : ℝ) ^ (8 / 100 : ℝ) := by
    rw [← Real.rpow_one_add' hN_pos.le (by norm_num)]; congr 1; norm_num
  have hr : (N + 2 : ℝ) < (z : ℝ) ^ 4 := by
    have hN4r : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
    calc (N + 2 : ℝ) < 2 * (N : ℝ) := by linarith only [hN4r]
      _ = (1 / 16 : ℝ) * ((N : ℝ) * 32) := by ring
      _ ≤ (1 / 16 : ℝ) * ((N : ℝ) * (N : ℝ) ^ (8 / 100 : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hN8 hN_pos.le) (by norm_num)
      _ = (1 / 16 : ℝ) * (N : ℝ) ^ (108 / 100 : ℝ) := by rw [← h108]
      _ ≤ (z : ℝ) ^ 4 := hz4
  exact_mod_cast hr

private lemma biUnion_Ioc_range_eq {f : ℕ → ℕ} {K : ℕ} (hmono : ∀ j < K, f j ≤ f (j + 1)) :
    (Finset.range K).biUnion (fun j => Finset.Ioc (f j) (f (j + 1))) = Finset.Ioc (f 0) (f K) ∧
      Set.PairwiseDisjoint (Finset.range K : Set ℕ) (fun j => Finset.Ioc (f j) (f (j + 1))) := by
  have hf0_le : ∀ m, (∀ j < m, f j ≤ f (j + 1)) → f 0 ≤ f m := by
    intro m hm
    induction m with
    | zero => exact le_rfl
    | succ n ihn =>
      exact (ihn fun j hj => hm j (Nat.lt_succ_of_lt hj)).trans (hm n (Nat.lt_succ_self n))
  induction K with
  | zero =>
    simp [Set.PairwiseDisjoint]
  | succ n ih =>
    have hmonon : ∀ j < n, f j ≤ f (j + 1) := fun j hj => hmono j (Nat.lt_succ_of_lt hj)
    rcases ih hmonon with ⟨hunion, hdisj⟩
    have hf0n : f 0 ≤ f n := hf0_le n hmonon
    have hfn1 : f n ≤ f (n + 1) := hmono n (Nat.lt_succ_self n)
    have hdisj_top : Disjoint (Finset.Ioc (f 0) (f n)) (Finset.Ioc (f n) (f (n + 1))) :=
      Finset.disjoint_left.mpr fun x hx1 hx2 => by
        simp only [Finset.mem_Ioc] at hx1 hx2; omega
    constructor
    · rw [Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm, hunion]
      ext x
      simp only [Finset.mem_union, Finset.mem_Ioc]
      omega
    · intro i hi j hj hij
      rw [Finset.mem_coe, Finset.mem_range] at hi hj
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with hi_eq | hin
      · subst hi_eq
        have hjn : j < i := by omega
        have hsub : Finset.Ioc (f j) (f (j + 1)) ⊆ Finset.Ioc (f 0) (f i) := by
          rw [← hunion]
          exact Finset.subset_biUnion_of_mem (fun m => Finset.Ioc (f m) (f (m + 1)))
            (Finset.mem_range.mpr hjn)
        exact hdisj_top.symm.mono_right hsub
      · rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with hj_eq | hjn
        · subst hj_eq
          have hsub : Finset.Ioc (f i) (f (i + 1)) ⊆ Finset.Ioc (f 0) (f j) := by
            rw [← hunion]
            exact Finset.subset_biUnion_of_mem (fun m => Finset.Ioc (f m) (f (m + 1)))
              (Finset.mem_range.mpr hin)
          exact hdisj_top.mono_left hsub
        · exact hdisj (Finset.mem_coe.mpr (Finset.mem_range.mpr hin))
            (Finset.mem_coe.mpr (Finset.mem_range.mpr hjn)) hij

private def semiprimeGridExp (j : ℕ) : ℝ :=
  (27 / 100 : ℝ) + (j : ℝ) * (23 / 1000000 : ℝ)

private lemma semiprimeRiemannSum_le :
    (∑ j ∈ Finset.range 10000,
      (1 / (1 - semiprimeGridExp (j + 1))) *
        Real.log (semiprimeGridExp (j + 1) / semiprimeGridExp j)) ≤
      (9952 / 10000 : ℝ) := by
  let H₂ : ℕ → ℝ := fun j => Real.log (semiprimeGridExp j) - Real.log (1 - semiprimeGridExp j)
  have hstep : ∀ j ∈ Finset.range 10000,
      (1 / (1 - semiprimeGridExp (j + 1))) *
        Real.log (semiprimeGridExp (j + 1) / semiprimeGridExp j) ≤
      (5001 / 5000 : ℝ) * (H₂ (j + 1) - H₂ j) := by
    intro j hj
    have hj_le : (j : ℝ) + 1 ≤ 10000 := by
      have : j + 1 ≤ 10000 := Finset.mem_range.mp hj
      exact_mod_cast this
    set a := semiprimeGridExp j
    set b := semiprimeGridExp (j + 1)
    have hba : b - a = (23 / 1000000 : ℝ) := by
      dsimp [a, b, semiprimeGridExp]; push_cast; ring
    have ha_lo : (27 / 100 : ℝ) ≤ a := by
      dsimp [a, semiprimeGridExp]; exact le_add_of_nonneg_right (by positivity)
    have hb_hi : b ≤ (1 / 2 : ℝ) := by
      have : b = (27 / 100 : ℝ) + ((j : ℝ) + 1) * (23 / 1000000 : ℝ) := by
        dsimp [b, semiprimeGridExp]; push_cast; ring
      linarith only [this, hj_le]
    have ha_pos : 0 < a := by linarith only [ha_lo]
    have hb_pos : 0 < b := by linarith only [ha_lo, hba]
    have h1a_pos : 0 < 1 - a := by linarith only [hb_hi, hba]
    have h1b_pos : 0 < 1 - b := by linarith only [hb_hi]
    have hlog_ub : Real.log (b / a) ≤ (b - a) / a := log_div_le_sub_div ha_pos hb_pos
    have hH_diff : H₂ (j + 1) - H₂ j = Real.log (b / a) + Real.log ((1 - a) / (1 - b)) := by
      dsimp [H₂, a, b]
      rw [Real.log_div hb_pos.ne' ha_pos.ne', Real.log_div h1a_pos.ne' h1b_pos.ne']
      ring
    have hlog1 : (b - a) / b ≤ Real.log (b / a) := sub_div_le_log_div ha_pos hb_pos
    have hlog2 : (b - a) / (1 - a) ≤ Real.log ((1 - a) / (1 - b)) := by
      have := sub_div_le_log_div h1b_pos h1a_pos
      have hsub : (1 - a) - (1 - b) = b - a := by ring
      rwa [hsub] at this
    have hH_lb : (b - a) / (b * (1 - a)) ≤ H₂ (j + 1) - H₂ j := by
      rw [hH_diff]
      have hsum : (b - a) / b + (b - a) / (1 - a) =
          ((b - a) * (1 - a + b)) / (b * (1 - a)) := by
        field_simp [hb_pos.ne', h1a_pos.ne']
      have hge1 : (1 : ℝ) ≤ 1 - a + b := by linarith only [hba]
      have hmul : b - a ≤ (b - a) * (1 - a + b) :=
        le_mul_of_one_le_right (by linarith only [hba]) hge1
      calc (b - a) / (b * (1 - a))
          ≤ ((b - a) * (1 - a + b)) / (b * (1 - a)) :=
            div_le_div_of_nonneg_right hmul (mul_pos hb_pos h1a_pos).le
        _ = (b - a) / b + (b - a) / (1 - a) := hsum.symm
        _ ≤ Real.log (b / a) + Real.log ((1 - a) / (1 - b)) := add_le_add hlog1 hlog2
    have hab_prod : (27 / 200 : ℝ) ≤ a * (1 - b) := by
      calc (27 / 200 : ℝ) = (27 / 100 : ℝ) * (1 / 2 : ℝ) := by norm_num
        _ ≤ a * (1 - b) := mul_le_mul ha_lo (by linarith only [hb_hi]) (by norm_num) ha_pos.le
    have hden_rel : b * (1 - a) ≤ (5001 / 5000 : ℝ) * (a * (1 - b)) := by
      have hid : b * (1 - a) = a * (1 - b) + (b - a) := by ring
      linarith only [hid, hba, hab_prod]
    have hfrac_le : (b - a) / (a * (1 - b)) ≤ (5001 / 5000 : ℝ) * ((b - a) / (b * (1 - a))) := by
      rw [mul_div_assoc', le_div_iff₀ (mul_pos hb_pos h1a_pos), div_mul_eq_mul_div,
        div_le_iff₀ (mul_pos ha_pos h1b_pos)]
      have h1 := mul_le_mul_of_nonneg_left hden_rel (show 0 ≤ b - a by linarith only [hba])
      linarith only [h1]
    calc (1 / (1 - b)) * Real.log (b / a)
        ≤ (1 / (1 - b)) * ((b - a) / a) :=
          mul_le_mul_of_nonneg_left hlog_ub (by positivity)
      _ = (b - a) / (a * (1 - b)) := by field_simp [ha_pos.ne', h1b_pos.ne']
      _ ≤ (5001 / 5000 : ℝ) * ((b - a) / (b * (1 - a))) := hfrac_le
      _ ≤ (5001 / 5000 : ℝ) * (H₂ (j + 1) - H₂ j) :=
          mul_le_mul_of_nonneg_left hH_lb (by norm_num)
  have hsum_le :
      (∑ j ∈ Finset.range 10000,
        (1 / (1 - semiprimeGridExp (j + 1))) *
          Real.log (semiprimeGridExp (j + 1) / semiprimeGridExp j)) ≤
        (5001 / 5000 : ℝ) * (H₂ 10000 - H₂ 0) := by
    calc (∑ j ∈ Finset.range 10000,
            (1 / (1 - semiprimeGridExp (j + 1))) *
              Real.log (semiprimeGridExp (j + 1) / semiprimeGridExp j))
        ≤ ∑ j ∈ Finset.range 10000, (5001 / 5000 : ℝ) * (H₂ (j + 1) - H₂ j) :=
          Finset.sum_le_sum hstep
      _ = (5001 / 5000 : ℝ) * ∑ j ∈ Finset.range 10000, (H₂ (j + 1) - H₂ j) := by
          rw [← Finset.mul_sum]
      _ = (5001 / 5000 : ℝ) * (H₂ 10000 - H₂ 0) := by
          rw [Finset.sum_range_sub]
  have htel_val : H₂ 10000 - H₂ 0 = Real.log (73 / 27 : ℝ) := by
    have he10k : semiprimeGridExp 10000 = 1 / 2 := by unfold semiprimeGridExp; norm_num
    have he0 : semiprimeGridExp 0 = 27 / 100 := by unfold semiprimeGridExp; norm_num
    dsimp [H₂]
    rw [he10k, he0,
      show (1 : ℝ) - (1 / 2 : ℝ) = 1 / 2 by norm_num,
      show (1 : ℝ) - (27 / 100 : ℝ) = 73 / 100 by norm_num,
      sub_self, zero_sub, neg_sub, ← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  have h73_27_ub : Real.log (73 / 27 : ℝ) < (9949 / 10000 : ℝ) := by
    have hfac : (73 / 27 : ℝ) = (3 / 2 : ℝ) ^ 2 * (292 / 243 : ℝ) := by norm_num
    rw [hfac, Real.log_mul (by positivity) (by norm_num), Real.log_pow]
    have hs1 := log_le_simpson_rational (t := 3 / 2) (by norm_num)
    have hs2 := log_le_simpson_rational (t := 292 / 243) (by norm_num)
    push_cast; linarith
  rw [htel_val] at hsum_le
  linarith only [hsum_le, h73_27_ub]

private lemma triprimeLowerAntideriv_sub_le {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    triprimeLowerAntideriv b - triprimeLowerAntideriv a ≤
      2 * (b - a) * (1 - 2 * a - b + a * (b - a)) / (a * (1 - a) * (1 - b)) := by
  have hb_pos : 0 < b := lt_of_lt_of_le ha hab
  have h1a_pos : 0 < 1 - a := by linarith
  have h1b_pos : 0 < 1 - b := by linarith
  have hdiff : triprimeLowerAntideriv b - triprimeLowerAntideriv a =
      2 * Real.log (b / a) + 2 * Real.log ((1 - a) / (1 - b)) -
        4 * (b - a) / ((1 - a) * (1 - b)) := by
    unfold triprimeLowerAntideriv
    rw [Real.log_div hb_pos.ne' ha.ne', Real.log_div h1a_pos.ne' h1b_pos.ne']
    field_simp [h1a_pos.ne', h1b_pos.ne']; ring
  have hl1 : Real.log (b / a) ≤ (b - a) / a := log_div_le_sub_div ha hb_pos
  have hl2 : Real.log ((1 - a) / (1 - b)) ≤ (b - a) / (1 - b) := by
    have := log_div_le_sub_div h1b_pos h1a_pos
    have hsub : (1 - a) - (1 - b) = b - a := by ring
    rwa [hsub] at this
  have halg : 2 * ((b - a) / a) + 2 * ((b - a) / (1 - b)) - 4 * (b - a) / ((1 - a) * (1 - b)) =
      2 * (b - a) * (1 - 2 * a - b + a * (b - a)) / (a * (1 - a) * (1 - b)) := by
    field_simp [ha.ne', h1a_pos.ne', h1b_pos.ne']; ring
  linarith only [hdiff, hl1, hl2, halg]

private def triprimeOuterExp (i : ℕ) : ℝ :=
  (27 / 100 : ℝ) + (i : ℝ) * (6333 / 1000000000 : ℝ)

private def triprimeInnerExp (i k : ℕ) : ℝ :=
  triprimeOuterExp (i + 1) +
    (k : ℝ) * (((99999 / 100000 : ℝ) - 3 * triprimeOuterExp (i + 1)) / 20000)

private lemma triprimeRiemannSum_ge :
    (819 / 10000 : ℝ) ≤
      ∑ i ∈ Finset.range 10000,
        Real.log (triprimeOuterExp (i + 1) / triprimeOuterExp i) *
          (∑ k ∈ Finset.range 10000,
            (1 / (1 - triprimeOuterExp i - triprimeInnerExp i k)) *
              Real.log (triprimeInnerExp i (k + 1) / triprimeInnerExp i k)) := by
  have houter_step : ∀ i ∈ Finset.range 10000,
      (5000 / 5001 : ℝ) *
        ((triprimeLowerAntideriv (triprimeOuterExp (i + 1)) -
            triprimeLowerAntideriv (triprimeOuterExp i)) -
          (3 / 2000 : ℝ) * (triprimeOuterExp (i + 1) - triprimeOuterExp i)) ≤
        Real.log (triprimeOuterExp (i + 1) / triprimeOuterExp i) *
          (∑ k ∈ Finset.range 10000,
            (1 / (1 - triprimeOuterExp i - triprimeInnerExp i k)) *
              Real.log (triprimeInnerExp i (k + 1) / triprimeInnerExp i k)) := by
    intro i hi
    have hi_le : (i : ℝ) + 1 ≤ 10000 := by
      have : i + 1 ≤ 10000 := Finset.mem_range.mp hi
      exact_mod_cast this
    set a := triprimeOuterExp i
    set b := triprimeOuterExp (i + 1)
    have hba : b - a = (6333 / 1000000000 : ℝ) := by
      dsimp [a, b, triprimeOuterExp]; push_cast; ring
    have ha_lo : (27 / 100 : ℝ) ≤ a := by
      dsimp [a, triprimeOuterExp]; exact le_add_of_nonneg_right (by positivity)
    have hb_hi : b ≤ (33333 / 100000 : ℝ) := by
      have : b = (27 / 100 : ℝ) + ((i : ℝ) + 1) * (6333 / 1000000000 : ℝ) := by
        dsimp [b, triprimeOuterExp]; push_cast; ring
      linarith only [this, hi_le]
    have ha_pos : 0 < a := by linarith only [ha_lo]
    have hb_pos : 0 < b := by linarith only [ha_lo, hba]
    have h1a_pos : 0 < 1 - a := by linarith only [hb_hi, hba]
    have h1b_pos : 0 < 1 - b := by linarith only [hb_hi]
    -- Step 1: Inner `k`-telescoping against `G(v) = (1 / (1 - a)) * (log v - log(1 - a - v))`:
    let G : ℕ → ℝ := fun k =>
      (1 / (1 - a)) * (Real.log (triprimeInnerExp i k) - Real.log (1 - a - triprimeInnerExp i k))
    have hinner_each : ∀ k ∈ Finset.range 10000,
        (5000 / 5001 : ℝ) * (G (k + 1) - G k) ≤
          (1 / (1 - a - triprimeInnerExp i k)) *
            Real.log (triprimeInnerExp i (k + 1) / triprimeInnerExp i k) := by
      intro k hk
      have hk_le : (k : ℝ) + 1 ≤ 10000 := by
        have : k + 1 ≤ 10000 := Finset.mem_range.mp hk
        exact_mod_cast this
      set c := triprimeInnerExp i k
      set d := triprimeInnerExp i (k + 1)
      have hdc : d - c = ((99999 / 100000 : ℝ) - 3 * b) / 20000 := by
        dsimp [c, d, triprimeInnerExp, b]; push_cast; ring
      have hdc_nn : 0 ≤ d - c := by linarith only [hdc, hb_hi]
      have hdc_ub : d - c ≤ (1 / 100000 : ℝ) := by linarith only [hdc, ha_lo, hba]
      have hc_lo : b ≤ c := by
        have h3b : 0 ≤ ((99999 / 100000 : ℝ) - 3 * b) / 20000 := by linarith only [hb_hi]
        have : c = b + (k : ℝ) * (((99999 / 100000 : ℝ) - 3 * b) / 20000) := by
          dsimp [c, triprimeInnerExp, b]
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
      have hd_hi : d ≤ ((99999 / 100000 : ℝ) - b) / 2 := by
        have hstep_nn : 0 ≤ ((99999 / 100000 : ℝ) - 3 * b) / 20000 := by linarith only [hb_hi]
        have h1 : d = b + ((k : ℝ) + 1) * (((99999 / 100000 : ℝ) - 3 * b) / 20000) := by
          dsimp [d, triprimeInnerExp, b]; push_cast; ring
        have h2 := mul_le_mul_of_nonneg_right hk_le hstep_nn
        linarith only [h1, h2]
      have hc_pos : 0 < c := lt_of_lt_of_le hb_pos hc_lo
      have hd_pos : 0 < d := by linarith only [hc_pos, hdc_nn]
      have h1ad_lo : (1 / 3 : ℝ) ≤ 1 - a - d := by linarith only [hd_hi, hb_hi, hba]
      have h1ad_pos : 0 < 1 - a - d := by linarith only [h1ad_lo]
      have h1ac_pos : 0 < 1 - a - c := by linarith only [h1ad_pos, hdc_nn]
      have hG_diff : G (k + 1) - G k =
          (1 / (1 - a)) * (Real.log (d / c) + Real.log ((1 - a - c) / (1 - a - d))) := by
        dsimp [G, c, d]
        rw [Real.log_div hd_pos.ne' hc_pos.ne', Real.log_div h1ac_pos.ne' h1ad_pos.ne']
        ring
      have hl1 : Real.log (d / c) ≤ (d - c) / c := log_div_le_sub_div hc_pos hd_pos
      have hl2 : Real.log ((1 - a - c) / (1 - a - d)) ≤ (d - c) / (1 - a - d) := by
        have := log_div_le_sub_div h1ad_pos h1ac_pos
        have hsub : (1 - a - c) - (1 - a - d) = d - c := by ring
        rwa [hsub] at this
      have hG_ub : G (k + 1) - G k ≤ (d - c) / (c * (1 - a - d)) := by
        rw [hG_diff]
        have hsum : (d - c) / c + (d - c) / (1 - a - d) =
            ((d - c) * ((1 - a) - (d - c))) / (c * (1 - a - d)) := by
          field_simp [hc_pos.ne', h1ad_pos.ne']; ring
        have hnum_le : (d - c) * ((1 - a) - (d - c)) ≤ (d - c) * (1 - a) :=
          mul_le_mul_of_nonneg_left (by linarith only [hdc_nn]) hdc_nn
        calc (1 / (1 - a)) * (Real.log (d / c) + Real.log ((1 - a - c) / (1 - a - d)))
            ≤ (1 / (1 - a)) * ((d - c) / c + (d - c) / (1 - a - d)) :=
              mul_le_mul_of_nonneg_left (add_le_add hl1 hl2) (by positivity)
          _ = (1 / (1 - a)) * (((d - c) * ((1 - a) - (d - c))) / (c * (1 - a - d))) := by
              rw [hsum]
          _ ≤ (1 / (1 - a)) * (((d - c) * (1 - a)) / (c * (1 - a - d))) :=
              mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_right hnum_le (mul_pos hc_pos h1ad_pos).le) (by positivity)
          _ = (d - c) / (c * (1 - a - d)) := by field_simp [h1a_pos.ne']
      have hcd_prod : (9 / 100 : ℝ) ≤ c * (1 - a - d) := by
        calc (9 / 100 : ℝ) = (27 / 100 : ℝ) * (1 / 3 : ℝ) := by norm_num
          _ ≤ c * (1 - a - d) := mul_le_mul (by linarith only [ha_lo, hba, hc_lo]) h1ad_lo
              (by norm_num) hc_pos.le
      have hden_rel : d * (1 - a - c) ≤ (5001 / 5000 : ℝ) * (c * (1 - a - d)) := by
        have hid : d * (1 - a - c) - c * (1 - a - d) = (d - c) * (1 - a) := by ring
        have h1 : (d - c) * (1 - a) ≤ d - c :=
          mul_le_of_le_one_right hdc_nn (by linarith only [ha_pos])
        linarith only [hid, h1, hdc_ub, hcd_prod]
      have hfrac_le :
          (5000 / 5001 : ℝ) * ((d - c) / (c * (1 - a - d))) ≤ (d - c) / (d * (1 - a - c)) := by
        rw [mul_div_assoc', div_le_div_iff₀ (mul_pos hc_pos h1ad_pos) (mul_pos hd_pos h1ac_pos)]
        have h1 := mul_le_mul_of_nonneg_left hden_rel
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 5000 / 5001) hdc_nn)
        linarith only [h1]
      have hlog_lb : (d - c) / d ≤ Real.log (d / c) := sub_div_le_log_div hc_pos hd_pos
      calc (5000 / 5001 : ℝ) * (G (k + 1) - G k)
          ≤ (5000 / 5001 : ℝ) * ((d - c) / (c * (1 - a - d))) :=
            mul_le_mul_of_nonneg_left hG_ub (by norm_num)
        _ ≤ (d - c) / (d * (1 - a - c)) := hfrac_le
        _ = (1 / (1 - a - c)) * ((d - c) / d) := by field_simp [hd_pos.ne', h1ac_pos.ne']
        _ ≤ (1 / (1 - a - c)) * Real.log (d / c) :=
            mul_le_mul_of_nonneg_left hlog_lb (by positivity)
    have hinner_sum :
        (5000 / 5001 : ℝ) * (G 10000 - G 0) ≤
          ∑ k ∈ Finset.range 10000,
            (1 / (1 - a - triprimeInnerExp i k)) *
              Real.log (triprimeInnerExp i (k + 1) / triprimeInnerExp i k) := by
      calc (5000 / 5001 : ℝ) * (G 10000 - G 0)
          = (5000 / 5001 : ℝ) * ∑ k ∈ Finset.range 10000, (G (k + 1) - G k) := by
              rw [Finset.sum_range_sub]
        _ = ∑ k ∈ Finset.range 10000, (5000 / 5001 : ℝ) * (G (k + 1) - G k) := by
              rw [Finset.mul_sum]
        _ ≤ ∑ k ∈ Finset.range 10000,
              (1 / (1 - a - triprimeInnerExp i k)) *
                Real.log (triprimeInnerExp i (k + 1) / triprimeInnerExp i k) :=
              Finset.sum_le_sum hinner_each
    -- Step 2: Lower-bound `G 10000 - G 0 ≥ 2 * (99999 / 100000 - 3 * b) / (1 - a) ^ 2`:
    set v_top := ((99999 / 100000 : ℝ) - b) / 2
    have hv0 : triprimeInnerExp i 0 = b := by dsimp [triprimeInnerExp, b]; ring
    have hv10k : triprimeInnerExp i 10000 = v_top := by
      dsimp [triprimeInnerExp, b, v_top]; ring
    have hv_top_pos : 0 < v_top := by dsimp [v_top]; linarith only [hb_hi]
    have h1ab_pos : 0 < 1 - a - b := by linarith only [hb_hi, hba]
    have h1av_pos : 0 < 1 - a - v_top := by dsimp [v_top]; linarith only [hb_hi, hba]
    set X := 2 * v_top * (1 - a - b)
    set Y := 2 * b * (1 - a - v_top)
    have hX_pos : 0 < X := by dsimp [X]; positivity
    have hY_pos : 0 < Y := by dsimp [Y]; positivity
    have hXY_pos : 0 < X + Y := add_pos hX_pos hY_pos
    have hX_sub_Y : X - Y = (1 - a) * ((99999 / 100000 : ℝ) - 3 * b) := by
      dsimp [X, Y, v_top]; ring
    have hXY_le : X + Y ≤ (1 - a) ^ 2 := by
      have hid : (1 - a) ^ 2 - (X + Y) =
          (1 - a - 2 * b) * (b - a + (1 / 100000 : ℝ)) := by
        dsimp [X, Y, v_top]; ring
      have h1 : 0 ≤ 1 - a - 2 * b := by linarith only [hb_hi, hba]
      have h2 : 0 ≤ b - a + (1 / 100000 : ℝ) := by linarith only [hba]
      linarith [mul_nonneg h1 h2]
    set w := (X - Y) / (X + Y)
    have hw0 : 0 ≤ w := div_nonneg (by rw [hX_sub_Y]; exact mul_nonneg h1a_pos.le (by linarith only [hb_hi])) hXY_pos.le
    have hw1 : w < 1 := (div_lt_one hXY_pos).mpr (by linarith only [hY_pos])
    have hrat : (1 + w) / (1 - w) = (v_top * (1 - a - b)) / (b * (1 - a - v_top)) := by
      have h1pw : 1 + w = 2 * X / (X + Y) := by dsimp [w]; field_simp [hXY_pos.ne']; ring
      have h1mw : 1 - w = 2 * Y / (X + Y) := by dsimp [w]; field_simp [hXY_pos.ne']; ring
      rw [h1pw, h1mw]
      dsimp [X, Y]
      field_simp [hXY_pos.ne', hb_pos.ne', h1av_pos.ne']
    have hG_lb : 2 * ((99999 / 100000 : ℝ) - 3 * b) / (1 - a) ^ 2 ≤ G 10000 - G 0 := by
      have hGeval : G 10000 - G 0 =
          (1 / (1 - a)) * Real.log ((v_top * (1 - a - b)) / (b * (1 - a - v_top))) := by
        dsimp [G]
        rw [hv10k, hv0]
        have hrearr :
            (1 / (1 - a)) * (Real.log v_top - Real.log (1 - a - v_top)) -
              (1 / (1 - a)) * (Real.log b - Real.log (1 - a - b)) =
            (1 / (1 - a)) *
              ((Real.log v_top - Real.log b) + (Real.log (1 - a - b) - Real.log (1 - a - v_top))) := by
          ring
        rw [hrearr, ← Real.log_div hv_top_pos.ne' hb_pos.ne',
          ← Real.log_div h1ab_pos.ne' h1av_pos.ne',
          ← Real.log_mul (div_pos hv_top_pos hb_pos).ne' (div_pos h1ab_pos h1av_pos).ne']
        congr 2; field_simp [hb_pos.ne', h1av_pos.ne']
      have hcub := half_log_one_add_div_one_sub_ge_cubic hw0 hw1
      have hw_nn : 0 ≤ w ^ 3 / 3 := by positivity
      have hlog_ge : 2 * w ≤ Real.log ((v_top * (1 - a - b)) / (b * (1 - a - v_top))) := by
        rw [← hrat]; linarith only [hcub, hw_nn]
      have hw_ge : (1 - a) * ((99999 / 100000 : ℝ) - 3 * b) / (1 - a) ^ 2 ≤ w := by
        dsimp [w]
        rw [hX_sub_Y]
        exact div_le_div_of_nonneg_left
          (mul_nonneg h1a_pos.le (by linarith only [hb_hi])) hXY_pos hXY_le
      rw [hGeval]
      calc 2 * ((99999 / 100000 : ℝ) - 3 * b) / (1 - a) ^ 2
          = (1 / (1 - a)) * (2 * ((1 - a) * ((99999 / 100000 : ℝ) - 3 * b) / (1 - a) ^ 2)) := by
              field_simp [h1a_pos.ne']
        _ ≤ (1 / (1 - a)) * (2 * w) :=
              mul_le_mul_of_nonneg_left (by linarith only [hw_ge]) (by positivity)
        _ ≤ (1 / (1 - a)) * Real.log ((v_top * (1 - a - b)) / (b * (1 - a - v_top))) :=
              mul_le_mul_of_nonneg_left hlog_ge (by positivity)
    -- Step 3: Compare `((b - a) / b) * (2 * (99999/100000 - 3 * b) / (1 - a)^2)` with `F b - F a`:
    have hF_ub := triprimeLowerAntideriv_sub_le (a := a) (b := b) ha_pos
      (by linarith only [hba]) (by linarith only [hb_hi])
    have hgap :
        (triprimeLowerAntideriv b - triprimeLowerAntideriv a) -
            ((b - a) / b) * (2 * ((99999 / 100000 : ℝ) - 3 * b) / (1 - a) ^ 2) ≤
          (3 / 2000 : ℝ) * (b - a) := by
      let s := b - a
      let τ := (1 / 100000 : ℝ)
      have hs_pos : 0 < s := by dsimp [s]; linarith only [hba]
      have hb_eq : b = a + s := by dsimp [s]; ring
      let D := a * b * (1 - a) ^ 2 * (1 - b)
      have hD_lo : (1 / 50 : ℝ) ≤ D := by
        have h1 : (2 / 3 : ℝ) ≤ 1 - a := by linarith only [hb_hi, hba]
        have h2 : (2 / 3 : ℝ) ≤ 1 - b := by linarith only [hb_hi]
        have h1sq : (4 / 9 : ℝ) ≤ (1 - a) ^ 2 := by
          calc (4 / 9 : ℝ) = (2 / 3 : ℝ) ^ 2 := by norm_num
            _ ≤ (1 - a) ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
        have hab : (729 / 10000 : ℝ) ≤ a * b := by
          calc (729 / 10000 : ℝ) = (27 / 100 : ℝ) * (27 / 100 : ℝ) := by norm_num
            _ ≤ a * b := mul_le_mul ha_lo (by linarith only [ha_lo, hba]) (by norm_num) ha_pos.le
        have hab1 : (81 / 2500 : ℝ) ≤ a * b * (1 - a) ^ 2 := by
          calc (81 / 2500 : ℝ) = (729 / 10000 : ℝ) * (4 / 9 : ℝ) := by norm_num
            _ ≤ (a * b) * (1 - a) ^ 2 := mul_le_mul hab h1sq (by norm_num) (by positivity)
        calc (1 / 50 : ℝ) ≤ (81 / 2500 : ℝ) * (2 / 3 : ℝ) := by norm_num
          _ ≤ (a * b * (1 - a) ^ 2) * (1 - b) := mul_le_mul hab1 h2 (by norm_num) (by positivity)
      have hD_pos : 0 < D := lt_of_lt_of_le (by norm_num) hD_lo
      let Np := 2 * b * (1 - a) * (1 - 2 * a - b + a * s) - 2 * a * (1 - b) * ((1 - τ) - 3 * b)
      have hdiff_eq :
          2 * s * (1 - 2 * a - b + a * s) / (a * (1 - a) * (1 - b)) -
            (s / b) * (2 * ((99999 / 100000 : ℝ) - 3 * b) / (1 - a) ^ 2) =
          s * (Np / D) := by
        have h99 : (99999 / 100000 : ℝ) = 1 - τ := by dsimp [τ]; norm_num
        rw [h99]
        dsimp [Np, D]
        field_simp [ha_pos.ne', hb_pos.ne', h1a_pos.ne', h1b_pos.ne']
      have hNp_le : Np ≤ 2 * s + τ := by
        have hid : (2 * s + τ) - Np =
            2 * a * (1 + a + a ^ 2 + τ) * s + 2 * (1 + a + a ^ 2) * s ^ 2 +
              (a ^ 2 + (1 - a) ^ 2) * τ := by
          dsimp [Np]; rw [hb_eq]; ring
        have hnn : 0 ≤ 2 * a * (1 + a + a ^ 2 + τ) * s + 2 * (1 + a + a ^ 2) * s ^ 2 +
            (a ^ 2 + (1 - a) ^ 2) * τ := by positivity
        linarith only [hid, hnn]
      have hNp_ub : Np ≤ (3 / 100000 : ℝ) := by
        dsimp [s, τ] at hNp_le
        linarith only [hNp_le, hba]
      have hquot : Np / D ≤ (3 / 2000 : ℝ) := by
        rw [div_le_iff₀ hD_pos]
        calc Np ≤ (3 / 100000 : ℝ) := hNp_ub
          _ = (3 / 2000 : ℝ) * (1 / 50 : ℝ) := by norm_num
          _ ≤ (3 / 2000 : ℝ) * D := mul_le_mul_of_nonneg_left hD_lo (by norm_num)
      have hmul_s : s * (Np / D) ≤ (3 / 2000 : ℝ) * s := by
        have := mul_le_mul_of_nonneg_left hquot hs_pos.le
        linarith only [this]
      dsimp [s] at hdiff_eq hmul_s
      linarith only [hF_ub, hdiff_eq, hmul_s]
    have hlog_ba : (b - a) / b ≤ Real.log (b / a) := sub_div_le_log_div ha_pos hb_pos
    have hlog_nn : 0 ≤ Real.log (b / a) :=
      le_trans (div_nonneg (by linarith only [hba]) hb_pos.le) hlog_ba
    have hG_nn : 0 ≤ 2 * ((99999 / 100000 : ℝ) - 3 * b) / (1 - a) ^ 2 :=
      div_nonneg (by linarith only [hb_hi]) (by positivity)
    calc (5000 / 5001 : ℝ) *
          ((triprimeLowerAntideriv b - triprimeLowerAntideriv a) - (3 / 2000 : ℝ) * (b - a))
        ≤ (5000 / 5001 : ℝ) * (((b - a) / b) * (2 * ((99999 / 100000 : ℝ) - 3 * b) / (1 - a) ^ 2)) :=
          mul_le_mul_of_nonneg_left (by linarith only [hgap]) (by norm_num)
      _ ≤ (5000 / 5001 : ℝ) * (Real.log (b / a) * (G 10000 - G 0)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hlog_ba hG_lb hG_nn hlog_nn) (by norm_num)
      _ = Real.log (b / a) * ((5000 / 5001 : ℝ) * (G 10000 - G 0)) := by ring
      _ ≤ Real.log (b / a) *
            (∑ k ∈ Finset.range 10000,
              (1 / (1 - a - triprimeInnerExp i k)) *
                Real.log (triprimeInnerExp i (k + 1) / triprimeInnerExp i k)) :=
          mul_le_mul_of_nonneg_left hinner_sum hlog_nn
  -- Telescope outer sum over `i ∈ Finset.range 10000`:
  have hsum_ge :
      (5000 / 5001 : ℝ) *
        ((triprimeLowerAntideriv (triprimeOuterExp 10000) -
            triprimeLowerAntideriv (triprimeOuterExp 0)) -
          (3 / 2000 : ℝ) * (triprimeOuterExp 10000 - triprimeOuterExp 0)) ≤
      ∑ i ∈ Finset.range 10000,
        Real.log (triprimeOuterExp (i + 1) / triprimeOuterExp i) *
          (∑ k ∈ Finset.range 10000,
            (1 / (1 - triprimeOuterExp i - triprimeInnerExp i k)) *
              Real.log (triprimeInnerExp i (k + 1) / triprimeInnerExp i k)) := by
    let Φ : ℕ → ℝ := fun i =>
      triprimeLowerAntideriv (triprimeOuterExp i) - (3 / 2000 : ℝ) * triprimeOuterExp i
    have htel : ∑ i ∈ Finset.range 10000, (Φ (i + 1) - Φ i) = Φ 10000 - Φ 0 :=
      Finset.sum_range_sub Φ 10000
    calc (5000 / 5001 : ℝ) *
          ((triprimeLowerAntideriv (triprimeOuterExp 10000) -
              triprimeLowerAntideriv (triprimeOuterExp 0)) -
            (3 / 2000 : ℝ) * (triprimeOuterExp 10000 - triprimeOuterExp 0))
        = (5000 / 5001 : ℝ) * (Φ 10000 - Φ 0) := by dsimp [Φ]; ring
      _ = ∑ i ∈ Finset.range 10000, (5000 / 5001 : ℝ) * (Φ (i + 1) - Φ i) := by
          rw [← htel, Finset.mul_sum]
      _ ≤ ∑ i ∈ Finset.range 10000,
            Real.log (triprimeOuterExp (i + 1) / triprimeOuterExp i) *
              (∑ k ∈ Finset.range 10000,
                (1 / (1 - triprimeOuterExp i - triprimeInnerExp i k)) *
                  Real.log (triprimeInnerExp i (k + 1) / triprimeInnerExp i k)) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have heq : Φ (i + 1) - Φ i =
              (triprimeLowerAntideriv (triprimeOuterExp (i + 1)) -
                triprimeLowerAntideriv (triprimeOuterExp i)) -
              (3 / 2000 : ℝ) * (triprimeOuterExp (i + 1) - triprimeOuterExp i) := by
            dsimp [Φ]; ring
          rw [heq]
          exact houter_step i hi
  have hu0 : triprimeOuterExp 0 = (27 / 100 : ℝ) := by
    unfold triprimeOuterExp; norm_num
  have hu10k : triprimeOuterExp 10000 = (33333 / 100000 : ℝ) := by
    unfold triprimeOuterExp; norm_num
  have htop_gap :
      triprimeLowerAntideriv (1 / 3 : ℝ) - triprimeLowerAntideriv (33333 / 100000 : ℝ) ≤
        (1 / 100000 : ℝ) := by
    have h := triprimeLowerAntideriv_sub_le (a := 33333 / 100000) (b := 1 / 3)
      (by norm_num) (by norm_num) (by norm_num)
    linarith
  have hF_full := oneVarRoughAsymptoticConstant_lt_neg_87_div_1000.2.1
  rw [hu0, hu10k] at hsum_ge
  linarith only [hsum_ge, htop_gap, hF_full]

private lemma card_Ioc_zero_filter_prime_eq (m : ℕ) :
    (((Finset.Ioc 0 m).filter Nat.Prime).card : ℝ) = (m.primeCounting : ℝ) := by
  rw [card_Ioc_filter_prime_eq_sub (Nat.zero_le m)]
  have h0 : (0 : ℕ).primeCounting = 0 := by decide
  simp [h0]

private lemma primeCounting_le_self_real (m : ℕ) : (m.primeCounting : ℝ) ≤ (m : ℝ) := by
  rw [← card_Ioc_zero_filter_prime_eq]
  have hsub : ((Finset.Ioc 0 m).filter Nat.Prime).card ≤ (Finset.Ioc 0 m).card :=
    Finset.card_filter_le _ _
  have hcard : (Finset.Ioc 0 m).card = m := by simp
  rw [hcard] at hsub
  exact_mod_cast hsub

/-- **Unconditional `Ω = 2` Slice Upper Bound (`M_{rough,2} ≤ (9961 / 10000) * W`)**. -/
theorem eventually_roughOneVarOmegaSlice_two_le {C₂ : ℝ} (hC₂ : 0 < C₂) :
    ∀ᶠ N : ℕ in atTop,
      roughOneVarOmegaSlice 2 C₂
        ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N ≤
        (9961 / 10000 : ℝ) * twinSieveScale C₂ N := by
  rcases (Metric.tendsto_atTop.mp tendsto_primeCounting_mul_log_div)
    (1 / 10000 : ℝ) (by norm_num) with ⟨N₀, hN₀⟩
  let f_j : ℕ → ℕ → ℝ := fun j N =>
    (1 / (1 - semiprimeGridExp (j + 1))) *
      (∑ p ∈ (Finset.Ioc ⌊(N : ℝ) ^ (semiprimeGridExp j)⌋₊
          ⌊(N : ℝ) ^ (semiprimeGridExp (j + 1))⌋₊).filter Nat.Prime,
        (1 : ℝ) / (p : ℝ))
  let L_j : ℕ → ℝ := fun j =>
    (1 / (1 - semiprimeGridExp (j + 1))) *
      Real.log (semiprimeGridExp (j + 1) / semiprimeGridExp j)
  have htend_sum :
      Tendsto (fun N : ℕ => ∑ j ∈ Finset.range 10000, f_j j N) atTop
        (𝓝 (∑ j ∈ Finset.range 10000, L_j j)) := by
    refine tendsto_finsetSum (Finset.range 10000) fun j _ => ?_
    have ha_pos : 0 < semiprimeGridExp j := by
      unfold semiprimeGridExp
      exact lt_of_lt_of_le (by norm_num) (le_add_of_nonneg_right (by positivity))
    have hab : semiprimeGridExp j ≤ semiprimeGridExp (j + 1) := by
      have : semiprimeGridExp (j + 1) - semiprimeGridExp j = (23 / 1000000 : ℝ) := by
        unfold semiprimeGridExp; push_cast; ring
      linarith only [this]
    exact (tendsto_sum_prime_inv_rpow ha_pos hab).const_mul _
  rcases (Metric.tendsto_atTop.mp htend_sum) (1 / 10000 : ℝ) (by norm_num) with ⟨N₁, hN₁⟩
  have hr27 : Tendsto (fun N : ℕ => (N : ℝ) ^ (27 / 100 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 27 / 100)).comp tendsto_natCast_atTop_atTop
  have hr50 : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 2 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
  have hr17 : Tendsto (fun N : ℕ => (N : ℝ) ^ (17 / 100 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 17 / 100)).comp tendsto_natCast_atTop_atTop
  have hlog_top : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_ge_atTop (max N₁ 100000),
    eventually_add_two_lt_floor_rpow_27_100_pow_four,
    hr27.eventually_ge_atTop 50000,
    hr50.eventually_ge_atTop (max 200000 (2 * ((N₀ : ℝ) + 4))),
    hr17.eventually_ge_atTop 1000000,
    hlog_top.eventually_ge_atTop 1000000] with N hN_ge hlt_z4 h27 h50 h17 hlog1M
  set z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
  have hN_ge100k : 100000 ≤ N := (le_max_right _ _).trans hN_ge
  have hN_geN1 : N₁ ≤ N := (le_max_left _ _).trans hN_ge
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN1_r : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith only [hlog1M]
  have hz_ge50k : 50000 ≤ z := Nat.le_floor h27
  have hz3 : 3 ≤ z := by omega
  let S₂ := (Finset.Ioc (z + 2) (N + 2)).filter
    (fun n => n % 2 = 1 ∧ IsRough z n ∧ bigOmega n = 2)
  set B_low := ⌊(N : ℝ) / (Real.log (N : ℝ)) ^ 2⌋₊
  -- Step 1: Split `S₂` at `B_low`:
  have hsplit_S2 :
      roughOneVarOmegaSlice 2 C₂ z z N =
        (∑ n ∈ S₂.filter (fun n => n ≤ B_low), localTwinWeight C₂ n) +
          (∑ n ∈ S₂.filter (fun n => ¬(n ≤ B_low)), localTwinWeight C₂ n) := by
    unfold roughOneVarOmegaSlice
    exact (Finset.sum_filter_add_sum_filter_not S₂ (fun n => n ≤ B_low) _).symm
  -- Upper bound on `oddSingularSeries n` for `n ∈ S₂`:
  have hoss_S2 : ∀ n ∈ S₂, oddSingularSeries n ≤ (1 + 1 / 10000 : ℝ) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hn_ioc, _, hrough, _⟩
    rcases Finset.mem_Ioc.mp hn_ioc with ⟨hn_gt, hn_le⟩
    have hob := (oddSingularSeries_rough_bounds hz3 (by omega) hrough (lt_of_le_of_lt hn_le hlt_z4)).2
    have hz2_ge : (40000 : ℝ) ≤ ((z - 2 : ℕ) : ℝ) := by exact_mod_cast (show 40000 ≤ z - 2 by omega)
    have hinv : (1 : ℝ) / ((z - 2 : ℕ) : ℝ) ≤ 1 / 40000 :=
      one_div_le_one_div_of_le (by norm_num) hz2_ge
    calc oddSingularSeries n
        ≤ (1 + (1 : ℝ) / ((z - 2 : ℕ) : ℝ)) ^ 3 := hob
      _ ≤ (1 + (1 / 40000 : ℝ)) ^ 3 :=
          pow_le_pow_left₀ (by positivity) (by linarith only [hinv]) 3
      _ ≤ 1 + 1 / 10000 := by norm_num
  -- Bound low part `n ≤ B_low`:
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlow_ub :
      (∑ n ∈ S₂.filter (fun n => n ≤ B_low), localTwinWeight C₂ n) ≤
        (1 / 10000 : ℝ) * twinSieveScale C₂ N := by
    have hz_r_lo : (1 / 2 : ℝ) * (N : ℝ) ^ (27 / 100 : ℝ) ≤ (z : ℝ) := by
      have := Nat.sub_one_lt_floor ((N : ℝ) ^ (27 / 100 : ℝ)); linarith
    have hlogz_lo : (1 / 5 : ℝ) * Real.log (N : ℝ) ≤ Real.log (z : ℝ) := by
      have h1 := Real.log_le_log (by positivity) hz_r_lo
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hN_pos] at h1
      have h2 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
      linarith only [h1, h2, hlog2_le1, hlog1M]
    have hlogz_pos : 0 < Real.log (z : ℝ) := by linarith only [hlogz_lo, hlogN_pos]
    have hpt_low : ∀ n ∈ S₂.filter (fun n => n ≤ B_low),
        localTwinWeight C₂ n ≤ 20 * C₂ / Real.log (N : ℝ) := by
      intro n hn
      have hnS := (Finset.mem_filter.mp hn).1
      rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp hnS).1 with ⟨hn_gt, _⟩
      unfold localTwinWeight
      rw [ite_eq_right_iff.mpr (fun h => by omega)]
      have hoss2 : oddSingularSeries n ≤ 2 := (hoss_S2 n hnS).trans (by norm_num)
      have hlogn_ge : Real.log (z : ℝ) ≤ Real.log ((n - 2 : ℕ) : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr (by omega))
      calc (2 * C₂ * oddSingularSeries n) / Real.log ((n - 2 : ℕ) : ℝ)
          ≤ (2 * C₂ * 2) / Real.log (z : ℝ) :=
            div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_left hoss2 (by positivity)) hlogz_pos hlogn_ge
        _ ≤ (4 * C₂) / ((1 / 5 : ℝ) * Real.log (N : ℝ)) :=
            div_le_div₀ (by positivity) (by linarith only [hC₂]) (by positivity) hlogz_lo
        _ = 20 * C₂ / Real.log (N : ℝ) := by ring
    have hcard_low : ((S₂.filter (fun n => n ≤ B_low)).card : ℝ) ≤
        (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
      have hsub : S₂.filter (fun n => n ≤ B_low) ⊆ Finset.Ioc 0 B_low := by
        intro n hn
        rcases Finset.mem_filter.mp hn with ⟨hnS, hnB⟩
        rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp hnS).1 with ⟨hn_gt, _⟩
        exact Finset.mem_Ioc.mpr ⟨by omega, hnB⟩
      have hc1 : (S₂.filter (fun n => n ≤ B_low)).card ≤ B_low := by
        have := Finset.card_le_card hsub; simpa using this
      exact (Nat.cast_le.mpr hc1).trans (Nat.floor_le (by positivity))
    calc (∑ n ∈ S₂.filter (fun n => n ≤ B_low), localTwinWeight C₂ n)
        ≤ ∑ _n ∈ S₂.filter (fun n => n ≤ B_low), (20 * C₂ / Real.log (N : ℝ)) :=
          Finset.sum_le_sum hpt_low
      _ = ((S₂.filter (fun n => n ≤ B_low)).card : ℝ) * (20 * C₂ / Real.log (N : ℝ)) := by simp
      _ ≤ ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) * (20 * C₂ / Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard_low (by positivity)
      _ = (10 / Real.log (N : ℝ)) * twinSieveScale C₂ N := by
          unfold twinSieveScale; field_simp [hlogN_pos.ne']; ring
      _ ≤ (1 / 10000 : ℝ) * twinSieveScale C₂ N := by
          refine mul_le_mul_of_nonneg_right ?_ (by unfold twinSieveScale; positivity)
          rw [div_le_iff₀ hlogN_pos]; linarith only [hlog1M]
  -- Pointwise bound on high part `B_low < n`:
  have hhi_ub :
      (∑ n ∈ S₂.filter (fun n => ¬(n ≤ B_low)), localTwinWeight C₂ n) ≤
        (1 + 3 / 10000 : ℝ) * (2 * C₂ / Real.log (N : ℝ)) * (S₂.card : ℝ) := by
    have hBlow_lo : (100 : ℝ) ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
      have hlr : Real.log (N : ℝ) ≤ 4 * (N : ℝ) ^ (1 / 4 : ℝ) := by
        have h := Real.log_le_rpow_div hN_pos.le (by norm_num : (0 : ℝ) < 1 / 4)
        linarith only [h]
      have hlrsq : (Real.log (N : ℝ)) ^ 2 ≤ 16 * (N : ℝ) ^ (1 / 2 : ℝ) := by
        have h1 := pow_le_pow_left₀ hlogN_pos.le hlr 2
        have h2 : (4 * (N : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = 16 * (N : ℝ) ^ (1 / 2 : ℝ) := by
          rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hN_pos.le]
          norm_num
        linarith only [h1, h2]
      have h50_lo : (200000 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := (le_max_left _ _).trans h50
      have hN_split : (N : ℝ) = (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hN_pos]; norm_num
      rw [le_div_iff₀ (by positivity)]
      calc 100 * (Real.log (N : ℝ)) ^ 2
          ≤ 100 * (16 * (N : ℝ) ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hlrsq (by norm_num)
        _ = 1600 * (N : ℝ) ^ (1 / 2 : ℝ) := by ring
        _ ≤ (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith only [h50_lo]) (by positivity)
        _ = (N : ℝ) := hN_split.symm
    have hlog40k : Real.log (40000 : ℝ) ≤ 12 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have h27e : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have he12 : (Real.exp 1) ^ 12 = Real.exp 12 := by rw [← Real.exp_nat_mul]; norm_num
      calc (40000 : ℝ) ≤ (2.7 : ℝ) ^ 12 := by norm_num
        _ ≤ (Real.exp 1) ^ 12 := pow_le_pow_left₀ (by norm_num) h27e 12
        _ = Real.exp 12 := he12
    have hloglog : Real.log (Real.log (N : ℝ)) ≤ 12 + Real.log (N : ℝ) / 40000 := by
      have heq : Real.log (N : ℝ) = 40000 * (Real.log (N : ℝ) / 40000) := by ring
      conv_lhs => rw [heq]
      rw [Real.log_mul (by norm_num) (by positivity)]
      have hsub := Real.log_le_sub_one_of_pos (div_pos hlogN_pos (by norm_num : (0 : ℝ) < 40000))
      linarith only [hlog40k, hsub]
    have hpt_hi : ∀ n ∈ S₂.filter (fun n => ¬(n ≤ B_low)),
        localTwinWeight C₂ n ≤ (1 + 3 / 10000 : ℝ) * (2 * C₂ / Real.log (N : ℝ)) := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnS, hn_gtB⟩
      have hBn : B_low + 1 ≤ n := by omega
      have hn4 : 4 < n := by
        have : 99 ≤ B_low := Nat.le_floor (by linarith only [hBlow_lo])
        omega
      unfold localTwinWeight
      rw [ite_eq_right_iff.mpr (fun h => by omega)]
      have hn2_lo : (1 / 2 : ℝ) * ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) ≤ ((n - 2 : ℕ) : ℝ) := by
        have h1 : (N : ℝ) / (Real.log (N : ℝ)) ^ 2 < (B_low : ℝ) + 1 := Nat.lt_floor_add_one _
        have h2 : (B_low : ℝ) - 1 ≤ ((n - 2 : ℕ) : ℝ) := by
          have hle_nat : B_low - 1 ≤ n - 2 := by omega
          have hB1 : 1 ≤ B_low := Nat.le_floor (by linarith only [hBlow_lo])
          have hcast : ((B_low - 1 : ℕ) : ℝ) ≤ ((n - 2 : ℕ) : ℝ) := Nat.cast_le.mpr hle_nat
          rwa [Nat.cast_sub hB1, Nat.cast_one] at hcast
        linarith only [h1, h2, hBlow_lo]
      have hlogn_lo : (9999 / 10000 : ℝ) * Real.log (N : ℝ) ≤ Real.log ((n - 2 : ℕ) : ℝ) := by
        have h1 := Real.log_le_log (by positivity) hn2_lo
        rw [Real.log_mul (by norm_num) (by positivity),
          Real.log_div hN_pos.ne' (by positivity), Real.log_pow] at h1
        have h2 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
        push_cast at h1
        linarith only [h1, h2, hlog2_le1, hloglog, hlog1M]
      have hoss := hoss_S2 n hnS
      calc (2 * C₂ * oddSingularSeries n) / Real.log ((n - 2 : ℕ) : ℝ)
          ≤ (2 * C₂ * (1 + 1 / 10000 : ℝ)) / ((9999 / 10000 : ℝ) * Real.log (N : ℝ)) :=
            div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_left hoss (by positivity))
              (by positivity) hlogn_lo
        _ = ((10001 / 9999 : ℝ)) * (2 * C₂ / Real.log (N : ℝ)) := by ring
        _ ≤ (1 + 3 / 10000 : ℝ) * (2 * C₂ / Real.log (N : ℝ)) :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    have hcard_hi : ((S₂.filter (fun n => ¬(n ≤ B_low))).card : ℝ) ≤ (S₂.card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_filter_le _ _)
    calc (∑ n ∈ S₂.filter (fun n => ¬(n ≤ B_low)), localTwinWeight C₂ n)
        ≤ ∑ _n ∈ S₂.filter (fun n => ¬(n ≤ B_low)),
            ((1 + 3 / 10000 : ℝ) * (2 * C₂ / Real.log (N : ℝ))) :=
          Finset.sum_le_sum hpt_hi
      _ = ((S₂.filter (fun n => ¬(n ≤ B_low))).card : ℝ) *
            ((1 + 3 / 10000 : ℝ) * (2 * C₂ / Real.log (N : ℝ))) := by simp
      _ ≤ (S₂.card : ℝ) * ((1 + 3 / 10000 : ℝ) * (2 * C₂ / Real.log (N : ℝ))) :=
          mul_le_mul_of_nonneg_right hcard_hi (by positivity)
      _ = (1 + 3 / 10000 : ℝ) * (2 * C₂ / Real.log (N : ℝ)) * (S₂.card : ℝ) := by ring
  -- Step 2: Inject `S₂` into ordered prime pairs `(p₁, p₂)`:
  let P₁_all := (Finset.Icc z (⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊ + 1)).filter Nat.Prime
  let Pairs := P₁_all.sigma fun p₁ => (Finset.Ioc 0 ((N + 2) / p₁)).filter Nat.Prime
  have hcard_S2_le : (S₂.card : ℝ) ≤ ∑ p₁ ∈ P₁_all, (((N + 2) / p₁).primeCounting : ℝ) := by
    have hmap : ∀ n ∈ S₂, (⟨n.minFac, n / n.minFac⟩ : (_ : ℕ) × ℕ) ∈ Pairs := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hn_ioc, _, hrough, hom2⟩
      rcases Finset.mem_Ioc.mp hn_ioc with ⟨hn_gt, hn_le⟩
      set p₁ := n.minFac
      set p₂ := n / p₁
      have hp₁ : Nat.Prime p₁ := Nat.minFac_prime (by omega)
      have hp₁_dvd : p₁ ∣ n := Nat.minFac_dvd n
      have hzp₁ : z ≤ p₁ := hrough p₁ hp₁ hp₁_dvd
      have hmul : p₁ * p₂ = n := Nat.mul_div_cancel' hp₁_dvd
      have hp₂_ne0 : p₂ ≠ 0 := by intro h0; rw [h0, mul_zero] at hmul; omega
      have hp₂_om1 : bigOmega p₂ = 1 := by
        unfold bigOmega at hom2 ⊢
        rw [← hmul, (Nat.perm_primeFactorsList_mul hp₁.ne_zero hp₂_ne0).length_eq,
          List.length_append, Nat.primeFactorsList_prime hp₁] at hom2
        have hlen1 : ([p₁] : List ℕ).length = 1 := rfl
        rw [hlen1] at hom2
        omega
      have hp₂_ge2 : 2 ≤ p₂ := by
        have hp₂_ne1 : p₂ ≠ 1 := by
          intro h1
          have : bigOmega 1 = 1 := h1 ▸ hp₂_om1
          simp [bigOmega] at this
        exact (Nat.two_le_iff p₂).mpr ⟨hp₂_ne0, hp₂_ne1⟩
      have hp₂ : Nat.Prime p₂ := (natPrime_iff_bigOmega_eq_one hp₂_ge2).mpr hp₂_om1
      have hp₁_le_p₂ : p₁ ≤ p₂ := Nat.minFac_le_of_dvd hp₂.two_le ⟨p₁, by linarith⟩
      have hp₁_sq : p₁ * p₁ ≤ N + 2 :=
        (Nat.mul_le_mul_left p₁ hp₁_le_p₂).trans (hmul.le.trans hn_le)
      have hp₁_hi : p₁ ≤ ⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊ + 1 := by
        by_contra hgt
        have hge2 : ⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊ + 2 ≤ p₁ := by omega
        have hlt_r : (N : ℝ) ^ (1 / 2 : ℝ) + 1 < (p₁ : ℝ) := by
          have h1 : (N : ℝ) ^ (1 / 2 : ℝ) < (⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊ : ℝ) + 1 :=
            Nat.lt_floor_add_one _
          have h2 : (⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊ : ℝ) + 2 ≤ (p₁ : ℝ) := by exact_mod_cast hge2
          linarith only [h1, h2]
        have hsq_lt : ((N : ℝ) ^ (1 / 2 : ℝ) + 1) ^ 2 < (p₁ : ℝ) ^ 2 :=
          pow_lt_pow_left₀ hlt_r (by positivity) (by omega)
        have hsq_le : (p₁ : ℝ) ^ 2 ≤ (N + 2 : ℝ) := by
          have : p₁ ^ 2 ≤ N + 2 := by simpa [sq] using hp₁_sq
          exact_mod_cast this
        have hexp_sq : ((N : ℝ) ^ (1 / 2 : ℝ) + 1) ^ 2 =
            (N : ℝ) + 2 * (N : ℝ) ^ (1 / 2 : ℝ) + 1 := by
          have hr2 : ((N : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (N : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]; norm_num
          calc ((N : ℝ) ^ (1 / 2 : ℝ) + 1) ^ 2
              = ((N : ℝ) ^ (1 / 2 : ℝ)) ^ 2 + 2 * (N : ℝ) ^ (1 / 2 : ℝ) + 1 := by ring
            _ = (N : ℝ) + 2 * (N : ℝ) ^ (1 / 2 : ℝ) + 1 := by rw [hr2]
        have h50_lo : (200000 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := (le_max_left _ _).trans h50
        linarith only [hsq_lt, hsq_le, hexp_sq, h50_lo]
      have hp₂_hi : p₂ ≤ (N + 2) / p₁ := (Nat.le_div_iff_mul_le hp₁.pos).mpr (by linarith)
      exact Finset.mem_sigma.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hzp₁, hp₁_hi⟩, hp₁⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp₂.pos, hp₂_hi⟩, hp₂⟩⟩
    have hinj : Set.InjOn (fun n : ℕ => (⟨n.minFac, n / n.minFac⟩ : (_ : ℕ) × ℕ)) (S₂ : Set ℕ) := by
      intro a _ b _ hab
      rcases Sigma.mk.inj_iff.mp hab with ⟨h1, h2⟩
      have h2' : a / a.minFac = b / b.minFac := eq_of_heq h2
      rw [← Nat.mul_div_cancel' (Nat.minFac_dvd a), ← Nat.mul_div_cancel' (Nat.minFac_dvd b),
        h2', h1]
    have hc : S₂.card ≤ Pairs.card := Finset.card_le_card_of_injOn _ hmap hinj
    have hcs : (Pairs.card : ℝ) = ∑ p₁ ∈ P₁_all, (((N + 2) / p₁).primeCounting : ℝ) := by
      rw [Finset.card_sigma, Nat.cast_sum]
      refine Finset.sum_congr rfl fun p₁ _ => card_Ioc_zero_filter_prime_eq _
    exact (Nat.cast_le.mpr hc).trans_eq hcs
  -- Step 3: Split `P₁_all` into interior `Ioc z ⌊N^{1/2}⌋₊` and ≤ 2 boundary points:
  let P₁_int := (Finset.Ioc z ⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊).filter Nat.Prime
  let Bnd : Finset ℕ := {z, ⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊ + 1}
  have hP₁_split :
      (∑ p₁ ∈ P₁_all, (((N + 2) / p₁).primeCounting : ℝ)) ≤
        (∑ p₁ ∈ P₁_int, (((N + 2) / p₁).primeCounting : ℝ)) +
          (1 / 10000 : ℝ) * ((N : ℝ) / Real.log (N : ℝ)) := by
    have hsub_u : P₁_all ⊆ P₁_int ∪ Bnd := by
      intro p hp
      simp only [P₁_all, P₁_int, Bnd, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc,
        Finset.mem_Ioc, Finset.mem_insert, Finset.mem_singleton] at hp ⊢
      rcases hp with ⟨⟨hzp, hp_hi⟩, hp_pr⟩
      rcases eq_or_lt_of_le hzp with rfl | hgt
      · exact Or.inr (Or.inl rfl)
      · rcases Nat.lt_or_eq_of_le hp_hi with hlt | htop
        · exact Or.inl ⟨⟨hgt, Nat.le_of_lt_succ hlt⟩, hp_pr⟩
        · exact Or.inr (Or.inr htop)
    have hsum_u :
        (∑ p₁ ∈ P₁_all, (((N + 2) / p₁).primeCounting : ℝ)) ≤
          (∑ p₁ ∈ P₁_int, (((N + 2) / p₁).primeCounting : ℝ)) +
            (∑ p₁ ∈ Bnd, (((N + 2) / p₁).primeCounting : ℝ)) := by
      have hu_eq := Finset.sum_union_inter (s₁ := P₁_int) (s₂ := Bnd)
        (f := fun p₁ => (((N + 2) / p₁).primeCounting : ℝ))
      have hinter_nn : 0 ≤ ∑ p₁ ∈ P₁_int ∩ Bnd, (((N + 2) / p₁).primeCounting : ℝ) :=
        Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
      have hsub_sum :
          (∑ p₁ ∈ P₁_all, (((N + 2) / p₁).primeCounting : ℝ)) ≤
            ∑ p₁ ∈ P₁_int ∪ Bnd, (((N + 2) / p₁).primeCounting : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_u fun _ _ _ => Nat.cast_nonneg _
      linarith only [hsub_sum, hu_eq, hinter_nn]
    have hz_le_50 : z ≤ ⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊ :=
      Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hN1_r (by norm_num))
    have hbnd_each : ∀ p₁ ∈ Bnd,
        (((N + 2) / p₁).primeCounting : ℝ) ≤ 4 * (N : ℝ) ^ (73 / 100 : ℝ) := by
      intro p₁ hp₁
      have hzp₁ : z ≤ p₁ := by
        simp only [Bnd, Finset.mem_insert, Finset.mem_singleton] at hp₁
        rcases hp₁ with rfl | rfl <;> omega
      have hdiv_le : (N + 2) / p₁ ≤ (N + 2) / z := Nat.div_le_div_left hzp₁ (by omega)
      have hz_r_lo : (1 / 2 : ℝ) * (N : ℝ) ^ (27 / 100 : ℝ) ≤ (z : ℝ) := by
        have := Nat.sub_one_lt_floor ((N : ℝ) ^ (27 / 100 : ℝ)); linarith
      have hN2_le : ((N + 2 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
        push_cast
        have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 2 ≤ N by omega)
        linarith
      have hN_split : (N : ℝ) = (N : ℝ) ^ (27 / 100 : ℝ) * (N : ℝ) ^ (73 / 100 : ℝ) := by
        conv_lhs => rw [← Real.rpow_one (N : ℝ)]
        rw [← Real.rpow_add hN_pos]; congr 1; norm_num
      calc (((N + 2) / p₁).primeCounting : ℝ)
          ≤ (((N + 2) / p₁ : ℕ) : ℝ) := primeCounting_le_self_real _
        _ ≤ (((N + 2) / z : ℕ) : ℝ) := Nat.cast_le.mpr hdiv_le
        _ ≤ ((N + 2 : ℕ) : ℝ) / (z : ℝ) := Nat.cast_div_le
        _ ≤ (2 * (N : ℝ)) / ((1 / 2 : ℝ) * (N : ℝ) ^ (27 / 100 : ℝ)) :=
            div_le_div₀ (by positivity) hN2_le (by positivity) hz_r_lo
        _ = (2 * ((N : ℝ) ^ (27 / 100 : ℝ) * (N : ℝ) ^ (73 / 100 : ℝ))) /
              ((1 / 2 : ℝ) * (N : ℝ) ^ (27 / 100 : ℝ)) := by
            congr 2
        _ = 4 * (N : ℝ) ^ (73 / 100 : ℝ) := by
            field_simp [(Real.rpow_pos_of_pos hN_pos _).ne']; ring
    have hbnd_sum :
        (∑ p₁ ∈ Bnd, (((N + 2) / p₁).primeCounting : ℝ)) ≤
          (1 / 10000 : ℝ) * ((N : ℝ) / Real.log (N : ℝ)) := by
      have hc2 : (Bnd.card : ℝ) ≤ 2 := Nat.cast_le.mpr (Finset.card_le_two)
      have hlr10 : Real.log (N : ℝ) ≤ 10 * (N : ℝ) ^ (1 / 10 : ℝ) := by
        have h := Real.log_le_rpow_div hN_pos.le (by norm_num : (0 : ℝ) < 1 / 10)
        linarith only [h]
      have hN_split : (N : ℝ) =
          (N : ℝ) ^ (73 / 100 : ℝ) * (N : ℝ) ^ (1 / 10 : ℝ) * (N : ℝ) ^ (17 / 100 : ℝ) := by
        conv_lhs => rw [← Real.rpow_one (N : ℝ)]
        rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]; congr 1; norm_num
      have h8 : 8 * (N : ℝ) ^ (73 / 100 : ℝ) ≤ (1 / 10000 : ℝ) * ((N : ℝ) / Real.log (N : ℝ)) := by
        rw [mul_div_assoc', le_div_iff₀ hlogN_pos]
        calc (8 * (N : ℝ) ^ (73 / 100 : ℝ)) * Real.log (N : ℝ)
            ≤ (8 * (N : ℝ) ^ (73 / 100 : ℝ)) * (10 * (N : ℝ) ^ (1 / 10 : ℝ)) :=
              mul_le_mul_of_nonneg_left hlr10 (by positivity)
          _ = (1 / 10000 : ℝ) *
                ((N : ℝ) ^ (73 / 100 : ℝ) * (N : ℝ) ^ (1 / 10 : ℝ) * 800000) := by ring
          _ ≤ (1 / 10000 : ℝ) *
                ((N : ℝ) ^ (73 / 100 : ℝ) * (N : ℝ) ^ (1 / 10 : ℝ) * (N : ℝ) ^ (17 / 100 : ℝ)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (by linarith only [h17]) (by positivity)) (by norm_num)
          _ = (1 / 10000 : ℝ) * (N : ℝ) := by rw [← hN_split]
      calc (∑ p₁ ∈ Bnd, (((N + 2) / p₁).primeCounting : ℝ))
          ≤ ∑ _p₁ ∈ Bnd, (4 * (N : ℝ) ^ (73 / 100 : ℝ)) := Finset.sum_le_sum hbnd_each
        _ = (Bnd.card : ℝ) * (4 * (N : ℝ) ^ (73 / 100 : ℝ)) := by simp
        _ ≤ 2 * (4 * (N : ℝ) ^ (73 / 100 : ℝ)) :=
            mul_le_mul_of_nonneg_right hc2 (by positivity)
        _ = 8 * (N : ℝ) ^ (73 / 100 : ℝ) := by ring
        _ ≤ (1 / 10000 : ℝ) * ((N : ℝ) / Real.log (N : ℝ)) := h8
    linarith only [hsum_u, hbnd_sum]
  -- Step 4: Partition `P₁_int` along `semiprimeGridExp` (`j ∈ Finset.range 10000`):
  let g₂ : ℕ → ℕ := fun j => ⌊(N : ℝ) ^ (semiprimeGridExp j)⌋₊
  have hg₂_mono : ∀ j < 10000, g₂ j ≤ g₂ (j + 1) := by
    intro j _
    refine Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hN1_r ?_)
    have : semiprimeGridExp (j + 1) - semiprimeGridExp j = (23 / 1000000 : ℝ) := by
      unfold semiprimeGridExp; push_cast; ring
    linarith only [this]
  rcases biUnion_Ioc_range_eq hg₂_mono with ⟨hg₂_union, hg₂_disj⟩
  have hg₂_0 : g₂ 0 = z := by
    dsimp [g₂, z]; congr 2; unfold semiprimeGridExp; norm_num
  have hg₂_10k : g₂ 10000 = ⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊ := by
    dsimp [g₂]; congr 2; unfold semiprimeGridExp; norm_num
  have hP₁_int_eq :
      (∑ p₁ ∈ P₁_int, (((N + 2) / p₁).primeCounting : ℝ)) =
        ∑ j ∈ Finset.range 10000,
          ∑ p₁ ∈ (Finset.Ioc (g₂ j) (g₂ (j + 1))).filter Nat.Prime,
            (((N + 2) / p₁).primeCounting : ℝ) := by
    have hfilt : P₁_int =
        (Finset.range 10000).biUnion
          (fun j => (Finset.Ioc (g₂ j) (g₂ (j + 1))).filter Nat.Prime) := by
      dsimp [P₁_int]
      rw [← hg₂_0, ← hg₂_10k, ← hg₂_union, Finset.filter_biUnion]
    have hdisj_f : Set.PairwiseDisjoint (Finset.range 10000 : Set ℕ)
        (fun j => (Finset.Ioc (g₂ j) (g₂ (j + 1))).filter Nat.Prime) :=
      fun i hi j hj hij => (hg₂_disj hi hj hij).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    rw [hfilt, Finset.sum_biUnion hdisj_f]
  have hint_step : ∀ j ∈ Finset.range 10000,
      (∑ p₁ ∈ (Finset.Ioc (g₂ j) (g₂ (j + 1))).filter Nat.Prime,
        (((N + 2) / p₁).primeCounting : ℝ)) ≤
      (1 + 3 / 10000 : ℝ) * ((N : ℝ) / Real.log (N : ℝ)) * f_j j N := by
    intro j hj
    have hj_le : (j : ℝ) + 1 ≤ 10000 := by
      have : j + 1 ≤ 10000 := Finset.mem_range.mp hj
      exact_mod_cast this
    set b := semiprimeGridExp (j + 1)
    have hb_hi : b ≤ (1 / 2 : ℝ) := by
      have : b = (27 / 100 : ℝ) + ((j : ℝ) + 1) * (23 / 1000000 : ℝ) := by
        dsimp [b, semiprimeGridExp]; push_cast; ring
      linarith only [this, hj_le]
    have h1b_lo : (1 / 2 : ℝ) ≤ 1 - b := by linarith only [hb_hi]
    have hp₁_pt : ∀ p₁ ∈ (Finset.Ioc (g₂ j) (g₂ (j + 1))).filter Nat.Prime,
        (((N + 2) / p₁).primeCounting : ℝ) ≤
          (1 + 3 / 10000 : ℝ) * ((N : ℝ) / Real.log (N : ℝ)) *
            ((1 / (1 - b)) * ((1 : ℝ) / (p₁ : ℝ))) := by
      intro p₁ hp₁
      rcases Finset.mem_filter.mp hp₁ with ⟨hp₁_ioc, hp₁_pr⟩
      rcases Finset.mem_Ioc.mp hp₁_ioc with ⟨_, hp₁_le⟩
      have hp₁_r : (p₁ : ℝ) ≤ (N : ℝ) ^ b :=
        (Nat.cast_le.mpr hp₁_le).trans (Nat.floor_le (by positivity))
      have hp₁_pos : (0 : ℝ) < (p₁ : ℝ) := Nat.cast_pos.mpr hp₁_pr.pos
      set m := (N + 2) / p₁
      have hm_r_lo : (1 / 2 : ℝ) * (N : ℝ) ^ (1 - b) ≤ (m : ℝ) := by
        have h1 : ((N + 2 : ℝ) / (p₁ : ℝ)) - 1 < (m : ℝ) := by
          have : N + 2 < p₁ * (m + 1) := Nat.lt_mul_div_succ (N + 2) hp₁_pr.pos
          have hr : (N + 2 : ℝ) < (p₁ : ℝ) * ((m : ℝ) + 1) := by exact_mod_cast this
          rw [sub_lt_iff_lt_add, div_lt_iff₀ hp₁_pos]
          linarith only [hr]
        have h2 : (N : ℝ) ^ (1 - b) ≤ (N + 2 : ℝ) / (p₁ : ℝ) := by
          have hN_sp : (N : ℝ) = (N : ℝ) ^ (1 - b) * (N : ℝ) ^ b := by
            conv_lhs => rw [← Real.rpow_one (N : ℝ)]
            rw [← Real.rpow_add hN_pos]; congr 1; ring
          rw [le_div_iff₀ hp₁_pos]
          calc (N : ℝ) ^ (1 - b) * (p₁ : ℝ)
              ≤ (N : ℝ) ^ (1 - b) * (N : ℝ) ^ b :=
                mul_le_mul_of_nonneg_left hp₁_r (by positivity)
            _ = (N : ℝ) := hN_sp.symm
            _ ≤ (N + 2 : ℝ) := by linarith
        have h3 : (4 : ℝ) ≤ (N : ℝ) ^ (1 - b) := by
          have h50_lo : (200000 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := (le_max_left _ _).trans h50
          have hr_ge : (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) ^ (1 - b) :=
            Real.rpow_le_rpow_of_exponent_le hN1_r h1b_lo
          linarith only [h50_lo, hr_ge]
        linarith only [h1, h2, h3]
      have hm_ge_N0 : N₀ ≤ m := by
        have h50_n0 : 2 * ((N₀ : ℝ) + 4) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := (le_max_right _ _).trans h50
        have hr_ge : (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) ^ (1 - b) :=
          Real.rpow_le_rpow_of_exponent_le hN1_r h1b_lo
        have : (N₀ : ℝ) ≤ (m : ℝ) := by linarith only [hm_r_lo, h50_n0, hr_ge]
        exact_mod_cast this
      have hlogm_lo : (9999 / 10000 : ℝ) * ((1 - b) * Real.log (N : ℝ)) ≤ Real.log (m : ℝ) := by
        have h1 := Real.log_le_log (by positivity) hm_r_lo
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hN_pos] at h1
        have h2 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
        have h3 : (500000 : ℝ) ≤ (1 - b) * Real.log (N : ℝ) := by
          have := mul_le_mul h1b_lo hlog1M (by norm_num) (by positivity)
          linarith only [this]
        linarith only [h1, h2, hlog2_le1, h3]
      have hlogm_pos : 0 < Real.log (m : ℝ) := by
        have : 0 < (1 - b) * Real.log (N : ℝ) := mul_pos (by linarith only [h1b_lo]) hlogN_pos
        linarith only [hlogm_lo, this]
      have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (by positivity) hm_r_lo
      have hpm := hN₀ m hm_ge_N0
      rw [Real.dist_eq] at hpm
      have hpm_ub : (m.primeCounting : ℝ) ≤ (1 + 1 / 10000 : ℝ) * ((m : ℝ) / Real.log (m : ℝ)) := by
        have h1 : (Real.log (m : ℝ) / (m : ℝ)) * (m.primeCounting : ℝ) < 1 + 1 / 10000 := by
          linarith [(abs_lt.mp hpm).2]
        have h2 := mul_le_mul_of_nonneg_left h1.le (div_nonneg hm_pos.le hlogm_pos.le)
        have hc : ((m : ℝ) / Real.log (m : ℝ)) *
            ((Real.log (m : ℝ) / (m : ℝ)) * (m.primeCounting : ℝ)) = (m.primeCounting : ℝ) := by
          field_simp [hm_pos.ne', hlogm_pos.ne']
        rwa [hc, mul_comm ((m : ℝ) / Real.log (m : ℝ))] at h2
      have hm_le_div : (m : ℝ) ≤ ((1 + 1 / 50000 : ℝ) * (N : ℝ)) / (p₁ : ℝ) := by
        have h1 : (m : ℝ) ≤ ((N + 2 : ℕ) : ℝ) / (p₁ : ℝ) := Nat.cast_div_le
        have h2 : ((N + 2 : ℕ) : ℝ) ≤ (1 + 1 / 50000 : ℝ) * (N : ℝ) := by
          push_cast
          have : (100000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge100k
          linarith only [this]
        exact h1.trans (div_le_div_of_nonneg_right h2 hp₁_pos.le)
      calc (m.primeCounting : ℝ)
          ≤ (1 + 1 / 10000 : ℝ) * ((m : ℝ) / Real.log (m : ℝ)) := hpm_ub
        _ ≤ (1 + 1 / 10000 : ℝ) *
              ((((1 + 1 / 50000 : ℝ) * (N : ℝ)) / (p₁ : ℝ)) /
                ((9999 / 10000 : ℝ) * ((1 - b) * Real.log (N : ℝ)))) :=
            mul_le_mul_of_nonneg_left
              (div_le_div₀ (by positivity) hm_le_div (by positivity) hlogm_lo) (by norm_num)
        _ = (((1 + 1 / 10000) * (1 + 1 / 50000)) / (9999 / 10000) : ℝ) *
              (((N : ℝ) / Real.log (N : ℝ)) * ((1 / (1 - b)) * ((1 : ℝ) / (p₁ : ℝ)))) := by
            field_simp [hp₁_pos.ne', hlogN_pos.ne', (show 1 - b ≠ 0 by linarith only [h1b_lo])]
        _ ≤ (1 + 3 / 10000 : ℝ) *
              (((N : ℝ) / Real.log (N : ℝ)) * ((1 / (1 - b)) * ((1 : ℝ) / (p₁ : ℝ)))) :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = (1 + 3 / 10000 : ℝ) * ((N : ℝ) / Real.log (N : ℝ)) *
              ((1 / (1 - b)) * ((1 : ℝ) / (p₁ : ℝ))) := by ring
    calc (∑ p₁ ∈ (Finset.Ioc (g₂ j) (g₂ (j + 1))).filter Nat.Prime,
            (((N + 2) / p₁).primeCounting : ℝ))
        ≤ ∑ p₁ ∈ (Finset.Ioc (g₂ j) (g₂ (j + 1))).filter Nat.Prime,
            ((1 + 3 / 10000 : ℝ) * ((N : ℝ) / Real.log (N : ℝ)) *
              ((1 / (1 - b)) * ((1 : ℝ) / (p₁ : ℝ)))) :=
          Finset.sum_le_sum hp₁_pt
      _ = (1 + 3 / 10000 : ℝ) * ((N : ℝ) / Real.log (N : ℝ)) * f_j j N := by
          dsimp [f_j, g₂, b]
          rw [← Finset.mul_sum, ← Finset.mul_sum, mul_assoc]
  -- Combine Steps 1–4:
  have hsum_fj_ub : (∑ j ∈ Finset.range 10000, f_j j N) ≤ (9953 / 10000 : ℝ) := by
    have hdist := hN₁ N hN_geN1
    rw [Real.dist_eq] at hdist
    have hlt := (abs_lt.mp hdist).2
    have hriem := semiprimeRiemannSum_le
    dsimp [L_j] at hlt
    linarith only [hlt, hriem]
  have hcard_S2_ub : (S₂.card : ℝ) ≤ (9957 / 10000 : ℝ) * ((N : ℝ) / Real.log (N : ℝ)) := by
    have hint_ub :
        (∑ p₁ ∈ P₁_int, (((N + 2) / p₁).primeCounting : ℝ)) ≤
          ((1 + 3 / 10000 : ℝ) * (9953 / 10000 : ℝ)) * ((N : ℝ) / Real.log (N : ℝ)) := by
      rw [hP₁_int_eq]
      calc (∑ j ∈ Finset.range 10000,
              ∑ p₁ ∈ (Finset.Ioc (g₂ j) (g₂ (j + 1))).filter Nat.Prime,
                (((N + 2) / p₁).primeCounting : ℝ))
          ≤ ∑ j ∈ Finset.range 10000,
              ((1 + 3 / 10000 : ℝ) * ((N : ℝ) / Real.log (N : ℝ)) * f_j j N) :=
            Finset.sum_le_sum hint_step
        _ = ((1 + 3 / 10000 : ℝ) * ((N : ℝ) / Real.log (N : ℝ))) *
              (∑ j ∈ Finset.range 10000, f_j j N) := by rw [← Finset.mul_sum]
        _ ≤ ((1 + 3 / 10000 : ℝ) * ((N : ℝ) / Real.log (N : ℝ))) * (9953 / 10000 : ℝ) :=
            mul_le_mul_of_nonneg_left hsum_fj_ub (by positivity)
        _ = ((1 + 3 / 10000 : ℝ) * (9953 / 10000 : ℝ)) * ((N : ℝ) / Real.log (N : ℝ)) := by ring
    have htot :
        ((1 + 3 / 10000 : ℝ) * (9953 / 10000 : ℝ)) * ((N : ℝ) / Real.log (N : ℝ)) +
          (1 / 10000 : ℝ) * ((N : ℝ) / Real.log (N : ℝ)) ≤
        (9957 / 10000 : ℝ) * ((N : ℝ) / Real.log (N : ℝ)) := by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    linarith only [hcard_S2_le, hP₁_split, hint_ub, htot]
  have hhi_final :
      (∑ n ∈ S₂.filter (fun n => ¬(n ≤ B_low)), localTwinWeight C₂ n) ≤
        (9960 / 10000 : ℝ) * twinSieveScale C₂ N := by
    calc (∑ n ∈ S₂.filter (fun n => ¬(n ≤ B_low)), localTwinWeight C₂ n)
        ≤ (1 + 3 / 10000 : ℝ) * (2 * C₂ / Real.log (N : ℝ)) * (S₂.card : ℝ) := hhi_ub
      _ ≤ (1 + 3 / 10000 : ℝ) * (2 * C₂ / Real.log (N : ℝ)) *
            ((9957 / 10000 : ℝ) * ((N : ℝ) / Real.log (N : ℝ))) :=
          mul_le_mul_of_nonneg_left hcard_S2_ub (by positivity)
      _ = ((1 + 3 / 10000 : ℝ) * (9957 / 10000 : ℝ)) * twinSieveScale C₂ N := by
          unfold twinSieveScale; ring
      _ ≤ (9960 / 10000 : ℝ) * twinSieveScale C₂ N :=
          mul_le_mul_of_nonneg_right (by norm_num) (by unfold twinSieveScale; positivity)
  rw [hsplit_S2]
  linarith only [hlow_ub, hhi_final]

/-- **Unconditional `Ω = 3` Slice Lower Bound (`M_{rough,3} ≥ (816 / 10000) * W`)**. -/
theorem eventually_roughOneVarOmegaSlice_three_ge {C₂ : ℝ} (hC₂ : 0 < C₂) :
    ∀ᶠ N : ℕ in atTop,
      (816 / 10000 : ℝ) * twinSieveScale C₂ N ≤
        roughOneVarOmegaSlice 3 C₂
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N := by
  rcases (Metric.tendsto_atTop.mp tendsto_primeCounting_mul_log_div)
    (1 / 10000 : ℝ) (by norm_num) with ⟨N₀, hN₀⟩
  let P₁_set : ℕ → ℕ → Finset ℕ := fun N i =>
    (Finset.Ioc ⌊(N : ℝ) ^ (triprimeOuterExp i)⌋₊
      ⌊(N : ℝ) ^ (triprimeOuterExp (i + 1))⌋₊).filter Nat.Prime
  let P₂_set : ℕ → ℕ → ℕ → Finset ℕ := fun N i k =>
    (Finset.Ioc ⌊(N : ℝ) ^ (triprimeInnerExp i k)⌋₊
      ⌊(N : ℝ) ^ (triprimeInnerExp i (k + 1))⌋₊).filter Nat.Prime
  let F_ik : ℕ → ℕ → ℕ → ℝ := fun i k N =>
    (1 / (1 - triprimeOuterExp i - triprimeInnerExp i k)) *
      ((∑ p₁ ∈ P₁_set N i, (1 : ℝ) / (p₁ : ℝ)) *
        (∑ p₂ ∈ P₂_set N i k, (1 : ℝ) / (p₂ : ℝ)))
  let L_ik : ℕ → ℕ → ℝ := fun i k =>
    Real.log (triprimeOuterExp (i + 1) / triprimeOuterExp i) *
      ((1 / (1 - triprimeOuterExp i - triprimeInnerExp i k)) *
        Real.log (triprimeInnerExp i (k + 1) / triprimeInnerExp i k))
  have htend_dbl :
      Tendsto
        (fun N : ℕ => ∑ i ∈ Finset.range 10000, ∑ k ∈ Finset.range 10000, F_ik i k N) atTop
        (𝓝 (∑ i ∈ Finset.range 10000, ∑ k ∈ Finset.range 10000, L_ik i k)) := by
    refine tendsto_finsetSum (Finset.range 10000) fun i hi => ?_
    refine tendsto_finsetSum (Finset.range 10000) fun k _ => ?_
    have hi_le : (i : ℝ) + 1 ≤ 10000 := by
      have : i + 1 ≤ 10000 := Finset.mem_range.mp hi
      exact_mod_cast this
    have ha_pos : 0 < triprimeOuterExp i := by
      unfold triprimeOuterExp
      exact lt_of_lt_of_le (by norm_num) (le_add_of_nonneg_right (by positivity))
    have hab : triprimeOuterExp i ≤ triprimeOuterExp (i + 1) := by
      have : triprimeOuterExp (i + 1) - triprimeOuterExp i = (6333 / 1000000000 : ℝ) := by
        unfold triprimeOuterExp; push_cast; ring
      linarith only [this]
    have hb_hi : triprimeOuterExp (i + 1) ≤ (33333 / 100000 : ℝ) := by
      have : triprimeOuterExp (i + 1) =
          (27 / 100 : ℝ) + ((i : ℝ) + 1) * (6333 / 1000000000 : ℝ) := by
        unfold triprimeOuterExp; push_cast; ring
      linarith only [this, hi_le]
    have hstep_in : 0 ≤ ((99999 / 100000 : ℝ) - 3 * triprimeOuterExp (i + 1)) / 20000 := by
      linarith only [hb_hi]
    have hc_pos : 0 < triprimeInnerExp i k := by
      unfold triprimeInnerExp
      exact lt_of_lt_of_le (lt_of_lt_of_le ha_pos hab)
        (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hstep_in))
    have hcd : triprimeInnerExp i k ≤ triprimeInnerExp i (k + 1) := by
      have : triprimeInnerExp i (k + 1) - triprimeInnerExp i k =
          ((99999 / 100000 : ℝ) - 3 * triprimeOuterExp (i + 1)) / 20000 := by
        unfold triprimeInnerExp; push_cast; ring
      linarith only [this, hstep_in]
    have ht1 := tendsto_sum_prime_inv_rpow ha_pos hab
    have ht2 := tendsto_sum_prime_inv_rpow hc_pos hcd
    have hmul := (ht1.mul ht2).const_mul (1 / (1 - triprimeOuterExp i - triprimeInnerExp i k))
    have hL_eq :
        (1 / (1 - triprimeOuterExp i - triprimeInnerExp i k)) *
          (Real.log (triprimeOuterExp (i + 1) / triprimeOuterExp i) *
            Real.log (triprimeInnerExp i (k + 1) / triprimeInnerExp i k)) =
        L_ik i k := by
      dsimp [L_ik]; ring
    rwa [hL_eq] at hmul
  rcases (Metric.tendsto_atTop.mp htend_dbl) (1 / 10000 : ℝ) (by norm_num) with ⟨N₁, hN₁⟩
  have hrtau2 : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 200000 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 200000)).comp tendsto_natCast_atTop_atTop
  have hr27 : Tendsto (fun N : ℕ => (N : ℝ) ^ (27 / 100 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 27 / 100)).comp tendsto_natCast_atTop_atTop
  have hlog_top : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_ge_atTop (max N₁ 100),
    eventually_add_two_lt_floor_rpow_27_100_pow_four,
    hrtau2.eventually_ge_atTop 4000000000,
    hr27.eventually_ge_atTop (max 20000 ((N₀ : ℝ) + 10)),
    hlog_top.eventually_ge_atTop 100] with N hN_ge hlt_z4 hrt2 h27 hlog100
  set z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
  have hN_geN1 : N₁ ≤ N := (le_max_left _ _).trans hN_ge
  have hN_ge100 : 100 ≤ N := (le_max_right _ _).trans hN_ge
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN1_r : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith only [hlog100]
  have hz3 : 3 ≤ z := by
    have : 20000 ≤ z := Nat.le_floor ((le_max_left _ _).trans h27)
    omega
  have htau_bound : 20000 * Real.log (N : ℝ) ≤ (N : ℝ) ^ (1 / 100000 : ℝ) := by
    have hlr : Real.log (N : ℝ) ≤ 200000 * (N : ℝ) ^ (1 / 200000 : ℝ) := by
      have h := Real.log_le_rpow_div hN_pos.le (by norm_num : (0 : ℝ) < 1 / 200000)
      linarith only [h]
    have hsp : (N : ℝ) ^ (1 / 100000 : ℝ) =
        (N : ℝ) ^ (1 / 200000 : ℝ) * (N : ℝ) ^ (1 / 200000 : ℝ) := by
      rw [← Real.rpow_add hN_pos]; congr 1; norm_num
    calc 20000 * Real.log (N : ℝ)
        ≤ 20000 * (200000 * (N : ℝ) ^ (1 / 200000 : ℝ)) :=
          mul_le_mul_of_nonneg_left hlr (by norm_num)
      _ = 4000000000 * (N : ℝ) ^ (1 / 200000 : ℝ) := by ring
      _ ≤ (N : ℝ) ^ (1 / 200000 : ℝ) * (N : ℝ) ^ (1 / 200000 : ℝ) :=
          mul_le_mul_of_nonneg_right hrt2 (by positivity)
      _ = (N : ℝ) ^ (1 / 100000 : ℝ) := hsp.symm
  let S₃ := (Finset.Ioc (z + 2) (N + 2)).filter
    (fun n => n % 2 = 1 ∧ IsRough z n ∧ bigOmega n = 3)
  -- Step 1: Flat `Finset ℕ` `biUnion` of ordered triprime products `p₁ * p₂ * p₃ ∈ S₃`:
  have houter_disj :
      Set.PairwiseDisjoint (Finset.range 10000 : Set ℕ)
        (fun i => Finset.Ioc ⌊(N : ℝ) ^ (triprimeOuterExp i)⌋₊
          ⌊(N : ℝ) ^ (triprimeOuterExp (i + 1))⌋₊) := by
    refine (biUnion_Ioc_range_eq (f := fun i => ⌊(N : ℝ) ^ (triprimeOuterExp i)⌋₊) ?_).2
    intro i _
    refine Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hN1_r ?_)
    have : triprimeOuterExp (i + 1) - triprimeOuterExp i = (6333 / 1000000000 : ℝ) := by
      unfold triprimeOuterExp; push_cast; ring
    linarith only [this]
  have hinner_disj : ∀ i ∈ Finset.range 10000,
      Set.PairwiseDisjoint (Finset.range 10000 : Set ℕ)
        (fun k => Finset.Ioc ⌊(N : ℝ) ^ (triprimeInnerExp i k)⌋₊
          ⌊(N : ℝ) ^ (triprimeInnerExp i (k + 1))⌋₊) := by
    intro i hi
    have hi_le : (i : ℝ) + 1 ≤ 10000 := by
      have : i + 1 ≤ 10000 := Finset.mem_range.mp hi
      exact_mod_cast this
    have hb_hi : triprimeOuterExp (i + 1) ≤ (33333 / 100000 : ℝ) := by
      have : triprimeOuterExp (i + 1) =
          (27 / 100 : ℝ) + ((i : ℝ) + 1) * (6333 / 1000000000 : ℝ) := by
        unfold triprimeOuterExp; push_cast; ring
      linarith only [this, hi_le]
    refine (biUnion_Ioc_range_eq (f := fun k => ⌊(N : ℝ) ^ (triprimeInnerExp i k)⌋₊) ?_).2
    intro k _
    refine Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hN1_r ?_)
    have : triprimeInnerExp i (k + 1) - triprimeInnerExp i k =
        ((99999 / 100000 : ℝ) - 3 * triprimeOuterExp (i + 1)) / 20000 := by
      unfold triprimeInnerExp; push_cast; ring
    linarith only [this, hb_hi]
  let sliceSet : ℕ → ℕ → Finset ℕ := fun p₁ p₂ =>
    ((Finset.Ioc p₂ (N / (p₁ * p₂))).filter Nat.Prime).image (fun p₃ => p₁ * p₂ * p₃)
  have hpair_ord : ∀ i ∈ Finset.range 10000, ∀ k ∈ Finset.range 10000,
      ∀ p₁ ∈ P₁_set N i, ∀ p₂ ∈ P₂_set N i k,
        Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ z < p₁ ∧ p₁ < p₂ := by
    intro i hi k _ p₁ hp₁ p₂ hp₂
    rcases Finset.mem_filter.mp hp₁ with ⟨hp₁_ioc, hp₁_pr⟩
    rcases Finset.mem_filter.mp hp₂ with ⟨hp₂_ioc, hp₂_pr⟩
    rcases Finset.mem_Ioc.mp hp₁_ioc with ⟨hp₁_gt, hp₁_le⟩
    rcases Finset.mem_Ioc.mp hp₂_ioc with ⟨hp₂_gt, _⟩
    have hz_le_u : z ≤ ⌊(N : ℝ) ^ (triprimeOuterExp i)⌋₊ :=
      Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hN1_r
        (by unfold triprimeOuterExp; exact le_add_of_nonneg_right (by positivity)))
    have hi_le : (i : ℝ) + 1 ≤ 10000 := by
      have : i + 1 ≤ 10000 := Finset.mem_range.mp hi
      exact_mod_cast this
    have hb_hi : triprimeOuterExp (i + 1) ≤ (33333 / 100000 : ℝ) := by
      have : triprimeOuterExp (i + 1) =
          (27 / 100 : ℝ) + ((i : ℝ) + 1) * (6333 / 1000000000 : ℝ) := by
        unfold triprimeOuterExp; push_cast; ring
      linarith only [this, hi_le]
    have hu_le_v : ⌊(N : ℝ) ^ (triprimeOuterExp (i + 1))⌋₊ ≤ ⌊(N : ℝ) ^ (triprimeInnerExp i k)⌋₊ :=
      Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hN1_r
        (by
          unfold triprimeInnerExp
          exact le_add_of_nonneg_right
            (mul_nonneg (Nat.cast_nonneg _) (by linarith only [hb_hi]))))
    exact ⟨hp₁_pr, hp₂_pr, lt_of_le_of_lt hz_le_u hp₁_gt,
      lt_of_le_of_lt (hp₁_le.trans hu_le_v) hp₂_gt⟩
  have hslice_disj : ∀ {p₁ p₂ q₁ q₂ : ℕ},
      Nat.Prime p₁ → Nat.Prime p₂ → p₁ < p₂ →
      Nat.Prime q₁ → Nat.Prime q₂ → q₁ < q₂ →
      (p₁ ≠ q₁ ∨ p₂ ≠ q₂) → Disjoint (sliceSet p₁ p₂) (sliceSet q₁ q₂) := by
    intro p₁ p₂ q₁ q₂ hp₁ hp₂ hp12 hq₁ hq₂ hq12 hne
    refine Finset.disjoint_left.mpr fun n hn1 hn2 => ?_
    rcases Finset.mem_image.mp hn1 with ⟨p₃, hp₃_mem, rfl⟩
    rcases Finset.mem_image.mp hn2 with ⟨q₃, hq₃_mem, heq⟩
    rcases Finset.mem_filter.mp hp₃_mem with ⟨hp₃_ioc, hp₃⟩
    rcases Finset.mem_filter.mp hq₃_mem with ⟨hq₃_ioc, hq₃⟩
    have hp23 : p₂ < p₃ := (Finset.mem_Ioc.mp hp₃_ioc).1
    have hq23 : q₂ < q₃ := (Finset.mem_Ioc.mp hq₃_ioc).1
    rcases eq_of_ordered_triprime_mul_eq hp₁ hp₂ hp₃ hq₁ hq₂ hq₃
      hp12.le hp23.le hq12.le hq23.le heq.symm with ⟨rfl, rfl, _⟩
    rcases hne with h1 | h2
    · exact h1 rfl
    · exact h2 rfl
  have hslice_card : ∀ {p₁ p₂ : ℕ}, Nat.Prime p₁ → Nat.Prime p₂ →
      (sliceSet p₁ p₂).card = ((Finset.Ioc p₂ (N / (p₁ * p₂))).filter Nat.Prime).card := by
    intro p₁ p₂ hp₁ hp₂
    refine Finset.card_image_of_injOn fun a _ b _ hab => ?_
    exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hp₁.pos hp₂.pos) hab
  -- Generalize `K ≤ 10000` so `Finset.range K` is never unfolded in `whnf`:
  have hgrid_sum : ∀ K : ℕ, K ≤ 10000 →
      (∑ i ∈ Finset.range K, ∑ k ∈ Finset.range K,
        ∑ p₁ ∈ P₁_set N i, ∑ p₂ ∈ P₂_set N i k,
          (((Finset.Ioc p₂ (N / (p₁ * p₂))).filter Nat.Prime).card : ℝ)) *
        (2 * C₂ / Real.log (N : ℝ)) ≤
      roughOneVarOmegaSlice 3 C₂ z z N := by
    intro K hK_le
    have hsubK : Finset.range K ⊆ Finset.range 10000 := Finset.range_mono hK_le
    let allTri : Finset ℕ :=
      (Finset.range K).biUnion fun i =>
        (Finset.range K).biUnion fun k =>
          (P₁_set N i).biUnion fun p₁ =>
            (P₂_set N i k).biUnion fun p₂ => sliceSet p₁ p₂
    have hall_props : ∀ n ∈ allTri, n ∈ S₃ ∧ 2 * C₂ / Real.log (N : ℝ) ≤ localTwinWeight C₂ n := by
      intro n hn
      rcases Finset.mem_biUnion.mp hn with ⟨i, hiK, hn1⟩
      rcases Finset.mem_biUnion.mp hn1 with ⟨k, hkK, hn2⟩
      have hi := hsubK hiK
      have hk := hsubK hkK
      rcases Finset.mem_biUnion.mp hn2 with ⟨p₁, hp₁_m, hn3⟩
      rcases Finset.mem_biUnion.mp hn3 with ⟨p₂, hp₂_m, hn4⟩
      rcases hpair_ord i hi k hk p₁ hp₁_m p₂ hp₂_m with ⟨hp₁, hp₂, hzp₁, hp12⟩
      rcases Finset.mem_image.mp hn4 with ⟨p₃, hp₃_m, rfl⟩
      rcases Finset.mem_filter.mp hp₃_m with ⟨hp₃_ioc, hp₃⟩
      rcases Finset.mem_Ioc.mp hp₃_ioc with ⟨hp23, hp₃_le⟩
      have hmulN : p₁ * p₂ * p₃ ≤ N := by
        have := (Nat.le_div_iff_mul_le (Nat.mul_pos hp₁.pos hp₂.pos)).mp hp₃_le
        linarith
      have hodd1 : p₁ % 2 = 1 := hp₁.eq_two_or_odd.resolve_left (by omega)
      have hodd2 : p₂ % 2 = 1 := hp₂.eq_two_or_odd.resolve_left (by omega)
      have hodd3 : p₃ % 2 = 1 := hp₃.eq_two_or_odd.resolve_left (by omega)
      have hodd : (p₁ * p₂ * p₃) % 2 = 1 := by
        rw [Nat.mul_mod, Nat.mul_mod p₁ p₂, hodd1, hodd2, hodd3]
      rcases isRough_and_bigOmega_eq_three_of_ordered_triprime
        hp₁ hp₂ hp₃ hzp₁.le hp12.le hp23.le with ⟨hrough, hom3⟩
      have hgt_z2 : z + 2 < p₁ * p₂ * p₃ := by
        have h1 : 4 * 4 * z ≤ p₁ * p₂ * p₃ :=
          Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
        omega
      have hnS : p₁ * p₂ * p₃ ∈ S₃ := Finset.mem_filter.mpr
        ⟨Finset.mem_Ioc.mpr ⟨hgt_z2, by omega⟩, hodd, hrough, hom3⟩
      refine ⟨hnS, ?_⟩
      unfold localTwinWeight
      rw [ite_eq_right_iff.mpr (fun h => by omega)]
      have hoss1 : 1 ≤ oddSingularSeries (p₁ * p₂ * p₃) :=
        (oddSingularSeries_rough_bounds hz3 (by omega) hrough
          (lt_of_le_of_lt (by omega : p₁ * p₂ * p₃ ≤ N + 2) hlt_z4)).1
      have hlogn_pos : 0 < Real.log (((p₁ * p₂ * p₃ - 2 : ℕ) : ℝ)) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < p₁ * p₂ * p₃ - 2))
      have hlogn_le : Real.log (((p₁ * p₂ * p₃ - 2 : ℕ) : ℝ)) ≤ Real.log (N : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr (by omega))
      calc 2 * C₂ / Real.log (N : ℝ)
          ≤ (2 * C₂ * oddSingularSeries (p₁ * p₂ * p₃)) / Real.log (N : ℝ) :=
            div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) hoss1) hlogN_pos.le
        _ ≤ (2 * C₂ * oddSingularSeries (p₁ * p₂ * p₃)) / Real.log (((p₁ * p₂ * p₃ - 2 : ℕ) : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity) hlogn_pos hlogn_le
    have hslice_ge :
        (allTri.card : ℝ) * (2 * C₂ / Real.log (N : ℝ)) ≤ roughOneVarOmegaSlice 3 C₂ z z N := by
      unfold roughOneVarOmegaSlice
      calc (allTri.card : ℝ) * (2 * C₂ / Real.log (N : ℝ))
          = ∑ _n ∈ allTri, (2 * C₂ / Real.log (N : ℝ)) := by simp
        _ ≤ ∑ n ∈ allTri, localTwinWeight C₂ n := Finset.sum_le_sum fun n hn => (hall_props n hn).2
        _ ≤ ∑ n ∈ S₃, localTwinWeight C₂ n :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => (hall_props n hn).1)
              fun m _ _ => localTwinWeight_nonneg hC₂.le m
    have hd1 : Set.PairwiseDisjoint (Finset.range K : Set ℕ)
        (fun i => (Finset.range K).biUnion fun k =>
          (P₁_set N i).biUnion fun p₁ => (P₂_set N i k).biUnion fun p₂ => sliceSet p₁ p₂) := by
      intro i₁ hi₁K i₂ hi₂K hne
      have hi₁ := Finset.mem_coe.mpr (hsubK hi₁K)
      have hi₂ := Finset.mem_coe.mpr (hsubK hi₂K)
      refine Finset.disjoint_left.mpr fun n hn1 hn2 => ?_
      rcases Finset.mem_biUnion.mp hn1 with ⟨k₁, hk₁K, hn1'⟩
      rcases Finset.mem_biUnion.mp hn1' with ⟨p₁, hp₁_m, hn1''⟩
      rcases Finset.mem_biUnion.mp hn1'' with ⟨p₂, hp₂_m, hn1'''⟩
      rcases Finset.mem_biUnion.mp hn2 with ⟨k₂, hk₂K, hn2'⟩
      rcases Finset.mem_biUnion.mp hn2' with ⟨q₁, hq₁_m, hn2''⟩
      rcases Finset.mem_biUnion.mp hn2'' with ⟨q₂, hq₂_m, hn2'''⟩
      rcases hpair_ord i₁ hi₁ k₁ (hsubK hk₁K) p₁ hp₁_m p₂ hp₂_m with ⟨hp₁, hp₂, _, hp12⟩
      rcases hpair_ord i₂ hi₂ k₂ (hsubK hk₂K) q₁ hq₁_m q₂ hq₂_m with ⟨hq₁, hq₂, _, hq12⟩
      have hpq₁ : p₁ ≠ q₁ := by
        intro heq; subst heq
        exact Finset.disjoint_left.mp (houter_disj hi₁ hi₂ hne)
          (Finset.mem_filter.mp hp₁_m).1 (Finset.mem_filter.mp hq₁_m).1
      exact Finset.disjoint_left.mp
        (hslice_disj hp₁ hp₂ hp12 hq₁ hq₂ hq12 (Or.inl hpq₁)) hn1''' hn2'''
    have hc_all : allTri.card =
        ∑ i ∈ Finset.range K, ∑ k ∈ Finset.range K,
          ∑ p₁ ∈ P₁_set N i, ∑ p₂ ∈ P₂_set N i k,
            ((Finset.Ioc p₂ (N / (p₁ * p₂))).filter Nat.Prime).card := by
      dsimp [allTri]
      rw [Finset.card_biUnion hd1]
      refine Finset.sum_congr rfl fun i hiK => ?_
      have hi := hsubK hiK
      have hd2 : Set.PairwiseDisjoint (Finset.range K : Set ℕ)
          (fun k => (P₁_set N i).biUnion fun p₁ =>
            (P₂_set N i k).biUnion fun p₂ => sliceSet p₁ p₂) := by
        intro k₁ hk₁K k₂ hk₂K hne
        have hk₁ := Finset.mem_coe.mpr (hsubK hk₁K)
        have hk₂ := Finset.mem_coe.mpr (hsubK hk₂K)
        refine Finset.disjoint_left.mpr fun n hn1 hn2 => ?_
        rcases Finset.mem_biUnion.mp hn1 with ⟨p₁, hp₁_m, hn1'⟩
        rcases Finset.mem_biUnion.mp hn1' with ⟨p₂, hp₂_m, hn1''⟩
        rcases Finset.mem_biUnion.mp hn2 with ⟨q₁, hq₁_m, hn2'⟩
        rcases Finset.mem_biUnion.mp hn2' with ⟨q₂, hq₂_m, hn2''⟩
        rcases hpair_ord i hi k₁ hk₁ p₁ hp₁_m p₂ hp₂_m with ⟨hp₁, hp₂, _, hp12⟩
        rcases hpair_ord i hi k₂ hk₂ q₁ hq₁_m q₂ hq₂_m with ⟨hq₁, hq₂, _, hq12⟩
        have hpq₂ : p₂ ≠ q₂ := by
          intro heq; subst heq
          exact Finset.disjoint_left.mp (hinner_disj i hi hk₁ hk₂ hne)
            (Finset.mem_filter.mp hp₂_m).1 (Finset.mem_filter.mp hq₂_m).1
        exact Finset.disjoint_left.mp
          (hslice_disj hp₁ hp₂ hp12 hq₁ hq₂ hq12 (Or.inr hpq₂)) hn1'' hn2''
      rw [Finset.card_biUnion hd2]
      refine Finset.sum_congr rfl fun k hkK => ?_
      have hk := hsubK hkK
      have hd3 : Set.PairwiseDisjoint (P₁_set N i : Set ℕ)
          (fun p₁ => (P₂_set N i k).biUnion fun p₂ => sliceSet p₁ p₂) := by
        intro p₁ hp₁_m q₁ hq₁_m hne
        refine Finset.disjoint_left.mpr fun n hn1 hn2 => ?_
        rcases Finset.mem_biUnion.mp hn1 with ⟨p₂, hp₂_m, hn1'⟩
        rcases Finset.mem_biUnion.mp hn2 with ⟨q₂, hq₂_m, hn2'⟩
        rcases hpair_ord i hi k hk p₁ hp₁_m p₂ hp₂_m with ⟨hp₁, hp₂, _, hp12⟩
        rcases hpair_ord i hi k hk q₁ hq₁_m q₂ hq₂_m with ⟨hq₁, hq₂, _, hq12⟩
        exact Finset.disjoint_left.mp
          (hslice_disj hp₁ hp₂ hp12 hq₁ hq₂ hq12 (Or.inl hne)) hn1' hn2'
      rw [Finset.card_biUnion hd3]
      refine Finset.sum_congr rfl fun p₁ hp₁_m => ?_
      have hd4 : Set.PairwiseDisjoint (P₂_set N i k : Set ℕ) (sliceSet p₁) := by
        intro p₂ hp₂_m q₂ hq₂_m hne
        rcases hpair_ord i hi k hk p₁ hp₁_m p₂ hp₂_m with ⟨hp₁, hp₂, _, hp12⟩
        rcases hpair_ord i hi k hk p₁ hp₁_m q₂ hq₂_m with ⟨_, hq₂, _, hq12⟩
        exact hslice_disj hp₁ hp₂ hp12 hp₁ hq₂ hq12 (Or.inr hne)
      rw [Finset.card_biUnion hd4]
      refine Finset.sum_congr rfl fun p₂ hp₂_m => ?_
      rcases hpair_ord i hi k hk p₁ hp₁_m p₂ hp₂_m with ⟨hp₁, hp₂, _, _⟩
      exact hslice_card hp₁ hp₂
    have hc_real : (allTri.card : ℝ) =
        ∑ i ∈ Finset.range K, ∑ k ∈ Finset.range K,
          ∑ p₁ ∈ P₁_set N i, ∑ p₂ ∈ P₂_set N i k,
            (((Finset.Ioc p₂ (N / (p₁ * p₂))).filter Nat.Prime).card : ℝ) := by
      rw [hc_all]; simp only [Nat.cast_sum]
    rwa [hc_real] at hslice_ge
  have hp3_lb : ∀ i ∈ Finset.range 10000, ∀ k ∈ Finset.range 10000,
      ∀ p₁ ∈ P₁_set N i, ∀ p₂ ∈ P₂_set N i k,
        (9997 / 10000 : ℝ) * ((N : ℝ) / Real.log (N : ℝ)) *
          ((1 / (1 - triprimeOuterExp i - triprimeInnerExp i k)) *
            (((1 : ℝ) / (p₁ : ℝ)) * ((1 : ℝ) / (p₂ : ℝ)))) ≤
        (((Finset.Ioc p₂ (N / (p₁ * p₂))).filter Nat.Prime).card : ℝ) := by
    intro i hi k hk p₁ hp₁ p₂ hp₂
    have hi_le : (i : ℝ) + 1 ≤ 10000 := by
      have : i + 1 ≤ 10000 := Finset.mem_range.mp hi
      exact_mod_cast this
    have hk_le : (k : ℝ) + 1 ≤ 10000 := by
      have : k + 1 ≤ 10000 := Finset.mem_range.mp hk
      exact_mod_cast this
    set a := triprimeOuterExp i
    set b := triprimeOuterExp (i + 1)
    set c := triprimeInnerExp i k
    set d := triprimeInnerExp i (k + 1)
    have hba : b - a = (6333 / 1000000000 : ℝ) := by
      dsimp [a, b, triprimeOuterExp]; push_cast; ring
    have ha_lo : (27 / 100 : ℝ) ≤ a := by
      dsimp [a, triprimeOuterExp]; exact le_add_of_nonneg_right (by positivity)
    have hb_hi : b ≤ (33333 / 100000 : ℝ) := by
      have : b = (27 / 100 : ℝ) + ((i : ℝ) + 1) * (6333 / 1000000000 : ℝ) := by
        dsimp [b, triprimeOuterExp]; push_cast; ring
      linarith only [this, hi_le]
    have hd_hi : d ≤ ((99999 / 100000 : ℝ) - b) / 2 := by
      have hstep_nn : 0 ≤ ((99999 / 100000 : ℝ) - 3 * b) / 20000 := by linarith only [hb_hi]
      have h1 : d = b + ((k : ℝ) + 1) * (((99999 / 100000 : ℝ) - 3 * b) / 20000) := by
        dsimp [d, triprimeInnerExp, b]; push_cast; ring
      have h2 := mul_le_mul_of_nonneg_right hk_le hstep_nn
      linarith only [h1, h2]
    have hdc_nn : 0 ≤ d - c := by
      have : d - c = ((99999 / 100000 : ℝ) - 3 * b) / 20000 := by
        dsimp [c, d, triprimeInnerExp, b]; push_cast; ring
      linarith only [this, hb_hi]
    have hc_lo : b ≤ c := by
      have hstep_nn : 0 ≤ ((99999 / 100000 : ℝ) - 3 * b) / 20000 := by linarith only [hb_hi]
      dsimp [c, triprimeInnerExp, b]
      exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hstep_nn)
    have h1ac_pos : 0 < 1 - a - c := by linarith only [hd_hi, hb_hi, hba, hdc_nn]
    have h1ac_le1 : 1 - a - c ≤ 1 := by linarith only [ha_lo, hba, hc_lo]
    rcases Finset.mem_filter.mp hp₁ with ⟨hp₁_ioc, hp₁_pr⟩
    rcases Finset.mem_filter.mp hp₂ with ⟨hp₂_ioc, hp₂_pr⟩
    rcases Finset.mem_Ioc.mp hp₁_ioc with ⟨hp₁_gt, hp₁_le⟩
    rcases Finset.mem_Ioc.mp hp₂_ioc with ⟨hp₂_gt, hp₂_le⟩
    have hp₁_pos : (0 : ℝ) < (p₁ : ℝ) := Nat.cast_pos.mpr hp₁_pr.pos
    have hp₂_pos : (0 : ℝ) < (p₂ : ℝ) := Nat.cast_pos.mpr hp₂_pr.pos
    have hp₁_r_gt : (N : ℝ) ^ a < (p₁ : ℝ) := Nat.lt_of_floor_lt hp₁_gt
    have hp₂_r_gt : (N : ℝ) ^ c < (p₂ : ℝ) := Nat.lt_of_floor_lt hp₂_gt
    have hp₁_r_le : (p₁ : ℝ) ≤ (N : ℝ) ^ b :=
      (Nat.cast_le.mpr hp₁_le).trans (Nat.floor_le (by positivity))
    have hp₂_r_le : (p₂ : ℝ) ≤ (N : ℝ) ^ d :=
      (Nat.cast_le.mpr hp₂_le).trans (Nat.floor_le (by positivity))
    set m := N / (p₁ * p₂)
    set Q := (N : ℝ) / ((p₁ : ℝ) * (p₂ : ℝ))
    have hQ_ge_tau : (p₂ : ℝ) * (N : ℝ) ^ (1 / 100000 : ℝ) ≤ Q := by
      have hexp_ge : d + (1 / 100000 : ℝ) ≤ 1 - b - d := by linarith only [hd_hi]
      have hN_sp : (N : ℝ) = (N : ℝ) ^ (1 - b - d) * ((N : ℝ) ^ b * (N : ℝ) ^ d) := by
        conv_lhs => rw [← Real.rpow_one (N : ℝ)]
        rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]; congr 1; ring
      dsimp [Q]
      rw [le_div_iff₀ (mul_pos hp₁_pos hp₂_pos)]
      calc ((p₂ : ℝ) * (N : ℝ) ^ (1 / 100000 : ℝ)) * ((p₁ : ℝ) * (p₂ : ℝ))
          ≤ ((N : ℝ) ^ d * (N : ℝ) ^ (1 / 100000 : ℝ)) * ((N : ℝ) ^ b * (N : ℝ) ^ d) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hp₂_r_le (by positivity))
              (mul_le_mul hp₁_r_le hp₂_r_le hp₂_pos.le (by positivity))
              (by positivity) (by positivity)
        _ = (N : ℝ) ^ (d + (1 / 100000 : ℝ)) * ((N : ℝ) ^ b * (N : ℝ) ^ d) := by
            rw [← Real.rpow_add hN_pos]
        _ ≤ (N : ℝ) ^ (1 - b - d) * ((N : ℝ) ^ b * (N : ℝ) ^ d) :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_exponent_le hN1_r hexp_ge) (by positivity)
        _ = (N : ℝ) := hN_sp.symm
    have hQ_ge_20k : 20000 ≤ Q := by
      have hp₂_ge : (N : ℝ) ^ (27 / 100 : ℝ) ≤ (p₂ : ℝ) :=
        le_trans (Real.rpow_le_rpow_of_exponent_le hN1_r (by linarith only [ha_lo, hba, hc_lo]))
          hp₂_r_gt.le
      have h27_lo : (20000 : ℝ) ≤ (N : ℝ) ^ (27 / 100 : ℝ) := (le_max_left _ _).trans h27
      have h1 : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 100000 : ℝ) :=
        Real.one_le_rpow hN1_r (by norm_num)
      calc (20000 : ℝ) = 20000 * 1 := by ring
        _ ≤ (p₂ : ℝ) * (N : ℝ) ^ (1 / 100000 : ℝ) :=
            mul_le_mul (h27_lo.trans hp₂_ge) h1 zero_le_one hp₂_pos.le
        _ ≤ Q := hQ_ge_tau
    have hm_r_lo : (9999 / 10000 : ℝ) * Q ≤ (m : ℝ) := by
      have h1 : Q - 1 < (m : ℝ) := by
        have : N < (p₁ * p₂) * (m + 1) :=
          Nat.lt_mul_div_succ N (Nat.mul_pos hp₁_pr.pos hp₂_pr.pos)
        have hr : (N : ℝ) < ((p₁ : ℝ) * (p₂ : ℝ)) * ((m : ℝ) + 1) := by exact_mod_cast this
        dsimp [Q]
        rw [sub_lt_iff_lt_add, div_lt_iff₀ (mul_pos hp₁_pos hp₂_pos)]
        linarith only [hr]
      linarith only [h1, hQ_ge_20k]
    have hm_ge_p₂ : p₂ ≤ m := by
      have hlog_ge1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by linarith only [hlog100]
      have htau_20k : (20000 : ℝ) ≤ (N : ℝ) ^ (1 / 100000 : ℝ) := by
        linarith only [htau_bound, hlog_ge1]
      have h1 : 20000 * (p₂ : ℝ) ≤ Q := by
        calc 20000 * (p₂ : ℝ) = (p₂ : ℝ) * 20000 := mul_comm _ _
          _ ≤ (p₂ : ℝ) * (N : ℝ) ^ (1 / 100000 : ℝ) :=
              mul_le_mul_of_nonneg_left htau_20k hp₂_pos.le
          _ ≤ Q := hQ_ge_tau
      have h2 : (p₂ : ℝ) ≤ (m : ℝ) := by linarith only [hm_r_lo, h1, hp₂_pos]
      exact_mod_cast h2
    have hm_ge_N0 : N₀ ≤ m := by
      have hp₂_ge : (N : ℝ) ^ (27 / 100 : ℝ) ≤ (p₂ : ℝ) :=
        le_trans (Real.rpow_le_rpow_of_exponent_le hN1_r (by linarith only [ha_lo, hba, hc_lo]))
          hp₂_r_gt.le
      have h27_n0 : (N₀ : ℝ) + 10 ≤ (N : ℝ) ^ (27 / 100 : ℝ) := (le_max_right _ _).trans h27
      have : N₀ ≤ p₂ := by
        have : (N₀ : ℝ) ≤ (p₂ : ℝ) := by linarith only [h27_n0, hp₂_ge]
        exact_mod_cast this
      exact this.trans hm_ge_p₂
    have hm_r_hi : (m : ℝ) ≤ (N : ℝ) ^ (1 - a - c) := by
      have h1 : (m : ℝ) ≤ Q := by
        dsimp [m, Q]
        have := (Nat.cast_div_le : ((N / (p₁ * p₂) : ℕ) : ℝ) ≤ (N : ℝ) / ((p₁ * p₂ : ℕ) : ℝ))
        simpa using this
      have h2 : Q ≤ (N : ℝ) ^ (1 - a - c) := by
        have hN_sp : (N : ℝ) = (N : ℝ) ^ (1 - a - c) * ((N : ℝ) ^ a * (N : ℝ) ^ c) := by
          conv_lhs => rw [← Real.rpow_one (N : ℝ)]
          rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]; congr 1; ring
        dsimp [Q]
        rw [div_le_iff₀ (mul_pos hp₁_pos hp₂_pos)]
        calc (N : ℝ) = (N : ℝ) ^ (1 - a - c) * ((N : ℝ) ^ a * (N : ℝ) ^ c) := hN_sp
          _ ≤ (N : ℝ) ^ (1 - a - c) * ((p₁ : ℝ) * (p₂ : ℝ)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul hp₁_r_gt.le hp₂_r_gt.le (by positivity) hp₁_pos.le) (by positivity)
      exact h1.trans h2
    have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith only [hm_r_lo, hQ_ge_20k]
    have hlogm_pos : 0 < Real.log (m : ℝ) :=
      Real.log_pos (by linarith only [hm_r_lo, hQ_ge_20k])
    have hlogm_hi : Real.log (m : ℝ) ≤ (1 - a - c) * Real.log (N : ℝ) := by
      have h := Real.log_le_log hm_pos hm_r_hi
      rwa [Real.log_rpow hN_pos] at h
    have hpm := hN₀ m hm_ge_N0
    rw [Real.dist_eq] at hpm
    have hpm_lo : (9999 / 10000 : ℝ) * ((m : ℝ) / Real.log (m : ℝ)) ≤ (m.primeCounting : ℝ) := by
      have h1 : (9999 / 10000 : ℝ) < (Real.log (m : ℝ) / (m : ℝ)) * (m.primeCounting : ℝ) := by
        linarith [(abs_lt.mp hpm).1]
      have h2 := mul_le_mul_of_nonneg_left h1.le (div_nonneg hm_pos.le hlogm_pos.le)
      have hc : ((m : ℝ) / Real.log (m : ℝ)) *
          ((Real.log (m : ℝ) / (m : ℝ)) * (m.primeCounting : ℝ)) = (m.primeCounting : ℝ) := by
        field_simp [hm_pos.ne', hlogm_pos.ne']
      rwa [hc, mul_comm ((m : ℝ) / Real.log (m : ℝ))] at h2
    have hpm_q :
        (9998 / 10000 : ℝ) * (Q / ((1 - a - c) * Real.log (N : ℝ))) ≤ (m.primeCounting : ℝ) := by
      calc (9998 / 10000 : ℝ) * (Q / ((1 - a - c) * Real.log (N : ℝ)))
          ≤ ((9999 / 10000 : ℝ) * (9999 / 10000 : ℝ)) *
              (Q / ((1 - a - c) * Real.log (N : ℝ))) :=
            mul_le_mul_of_nonneg_right (by norm_num)
              (div_nonneg (by linarith only [hQ_ge_20k]) (by positivity))
        _ = (9999 / 10000 : ℝ) * (((9999 / 10000 : ℝ) * Q) / ((1 - a - c) * Real.log (N : ℝ))) := by
            ring
        _ ≤ (9999 / 10000 : ℝ) * ((m : ℝ) / Real.log (m : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (div_le_div₀ hm_pos.le hm_r_lo hlogm_pos hlogm_hi) (by norm_num)
        _ ≤ (m.primeCounting : ℝ) := hpm_lo
    have hpp2_hi :
        (p₂.primeCounting : ℝ) ≤ (1 / 10000 : ℝ) * (Q / ((1 - a - c) * Real.log (N : ℝ))) := by
      have hp₂_tau : (p₂ : ℝ) * (20000 * Real.log (N : ℝ)) ≤ Q := by
        calc (p₂ : ℝ) * (20000 * Real.log (N : ℝ))
            ≤ (p₂ : ℝ) * (N : ℝ) ^ (1 / 100000 : ℝ) :=
              mul_le_mul_of_nonneg_left htau_bound hp₂_pos.le
          _ ≤ Q := hQ_ge_tau
      have hp₂_div : (p₂ : ℝ) ≤ (1 / 20000 : ℝ) * (Q / Real.log (N : ℝ)) := by
        rw [mul_div_assoc', le_div_iff₀ hlogN_pos]
        linarith only [hp₂_tau]
      have h1ac_inv : Q / Real.log (N : ℝ) ≤ Q / ((1 - a - c) * Real.log (N : ℝ)) :=
        div_le_div_of_nonneg_left (by linarith only [hQ_ge_20k])
          (mul_pos h1ac_pos hlogN_pos)
          (mul_le_of_le_one_left hlogN_pos.le h1ac_le1)
      calc (p₂.primeCounting : ℝ)
          ≤ (p₂ : ℝ) := primeCounting_le_self_real p₂
        _ ≤ (1 / 20000 : ℝ) * (Q / Real.log (N : ℝ)) := hp₂_div
        _ ≤ (1 / 20000 : ℝ) * (Q / ((1 - a - c) * Real.log (N : ℝ))) :=
            mul_le_mul_of_nonneg_left h1ac_inv (by norm_num)
        _ ≤ (1 / 10000 : ℝ) * (Q / ((1 - a - c) * Real.log (N : ℝ))) :=
            mul_le_mul_of_nonneg_right (by norm_num)
              (div_nonneg (by linarith only [hQ_ge_20k]) (by positivity))
    rw [card_Ioc_filter_prime_eq_sub hm_ge_p₂]
    have halg :
        (9997 / 10000 : ℝ) * ((N : ℝ) / Real.log (N : ℝ)) *
          ((1 / (1 - a - c)) * (((1 : ℝ) / (p₁ : ℝ)) * ((1 : ℝ) / (p₂ : ℝ)))) =
        (9997 / 10000 : ℝ) * (Q / ((1 - a - c) * Real.log (N : ℝ))) := by
      dsimp [Q]
      field_simp [hp₁_pos.ne', hp₂_pos.ne', h1ac_pos.ne', hlogN_pos.ne']
    rw [halg]
    linarith only [hpm_q, hpp2_hi]
  -- Step 3: Sum `hp3_lb` over `(i, k, p₁, p₂)` and combine with `triprimeRiemannSum_ge`:
  have hsum_F_lb :
      (818 / 10000 : ℝ) ≤
        ∑ i ∈ Finset.range 10000, ∑ k ∈ Finset.range 10000, F_ik i k N := by
    have hd := hN₁ N hN_geN1
    rw [Real.dist_eq] at hd
    have hgt := (abs_lt.mp hd).1
    have hriem := triprimeRiemannSum_ge
    have hL_eq :
        (∑ i ∈ Finset.range 10000, ∑ k ∈ Finset.range 10000, L_ik i k) =
          ∑ i ∈ Finset.range 10000,
            Real.log (triprimeOuterExp (i + 1) / triprimeOuterExp i) *
              (∑ k ∈ Finset.range 10000,
                (1 / (1 - triprimeOuterExp i - triprimeInnerExp i k)) *
                  Real.log (triprimeInnerExp i (k + 1) / triprimeInnerExp i k)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
    rw [hL_eq] at hgt
    linarith only [hgt, hriem]
  have hcard_triples_lb :
      ((9997 / 10000 : ℝ) * (818 / 10000 : ℝ)) * ((N : ℝ) / Real.log (N : ℝ)) ≤
        ∑ i ∈ Finset.range 10000, ∑ k ∈ Finset.range 10000,
          ∑ p₁ ∈ P₁_set N i, ∑ p₂ ∈ P₂_set N i k,
            (((Finset.Ioc p₂ (N / (p₁ * p₂))).filter Nat.Prime).card : ℝ) := by
    have h1 :
        (9997 / 10000 : ℝ) * ((N : ℝ) / Real.log (N : ℝ)) *
          (∑ i ∈ Finset.range 10000, ∑ k ∈ Finset.range 10000, F_ik i k N) ≤
        ∑ i ∈ Finset.range 10000, ∑ k ∈ Finset.range 10000,
          ∑ p₁ ∈ P₁_set N i, ∑ p₂ ∈ P₂_set N i k,
            (((Finset.Ioc p₂ (N / (p₁ * p₂))).filter Nat.Prime).card : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      have hf_eq :
          (9997 / 10000 : ℝ) * ((N : ℝ) / Real.log (N : ℝ)) * F_ik i k N =
            ∑ p₁ ∈ P₁_set N i, ∑ p₂ ∈ P₂_set N i k,
              (9997 / 10000 : ℝ) * ((N : ℝ) / Real.log (N : ℝ)) *
                ((1 / (1 - triprimeOuterExp i - triprimeInnerExp i k)) *
                  (((1 : ℝ) / (p₁ : ℝ)) * ((1 : ℝ) / (p₂ : ℝ)))) := by
        dsimp [F_ik]
        rw [Finset.sum_mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p₁ _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
      rw [hf_eq]
      exact Finset.sum_le_sum fun p₁ hp₁ => Finset.sum_le_sum fun p₂ hp₂ =>
        hp3_lb i hi k hk p₁ hp₁ p₂ hp₂
    calc ((9997 / 10000 : ℝ) * (818 / 10000 : ℝ)) * ((N : ℝ) / Real.log (N : ℝ))
        = ((9997 / 10000 : ℝ) * ((N : ℝ) / Real.log (N : ℝ))) * (818 / 10000 : ℝ) := by ring
      _ ≤ ((9997 / 10000 : ℝ) * ((N : ℝ) / Real.log (N : ℝ))) *
            (∑ i ∈ Finset.range 10000, ∑ k ∈ Finset.range 10000, F_ik i k N) :=
          mul_le_mul_of_nonneg_left hsum_F_lb (by positivity)
      _ ≤ _ := h1
  calc (816 / 10000 : ℝ) * twinSieveScale C₂ N
      ≤ ((9997 / 10000 : ℝ) * (818 / 10000 : ℝ)) * twinSieveScale C₂ N :=
          mul_le_mul_of_nonneg_right (by norm_num) (by unfold twinSieveScale; positivity)
    _ = (((9997 / 10000 : ℝ) * (818 / 10000 : ℝ)) * ((N : ℝ) / Real.log (N : ℝ))) *
          (2 * C₂ / Real.log (N : ℝ)) := by unfold twinSieveScale; ring
    _ ≤ (∑ i ∈ Finset.range 10000, ∑ k ∈ Finset.range 10000,
          ∑ p₁ ∈ P₁_set N i, ∑ p₂ ∈ P₂_set N i k,
            (((Finset.Ioc p₂ (N / (p₁ * p₂))).filter Nat.Prime).card : ℝ)) *
          (2 * C₂ / Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard_triples_lb (by positivity)
    _ ≤ roughOneVarOmegaSlice 3 C₂ z z N := hgrid_sum 10000 le_rfl

/-- **Unconditional 1-Variable Rough Liouville Baseline Theorem
(`roughOneVarLiouvilleModel ≤ -(85 / 1000) * twinSieveScale`)**:
Completely discharges the `hrough_oneVar` hypothesis of
`twinPrimeConjecture_of_centeredCollarDiscrepancy_and_twoPointMeanSquare` in Lean from first
principles via rational PNT (`tendsto_primeCounting_mul_log_div`) and rpow Mertens telescoping
(`tendsto_sum_prime_inv_rpow`), with **zero unproved hypotheses**. -/
theorem eventually_roughOneVarLiouvilleModel_le_neg_85_div_1000
    {C₂ : ℝ} (hC₂ : 0 < C₂) :
    ∀ᶠ N : ℕ in atTop,
      roughOneVarLiouvilleModel C₂
        ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N ≤
        -(85 / 1000 : ℝ) * twinSieveScale C₂ N := by
  filter_upwards [eventually_add_two_lt_floor_rpow_27_100_pow_four,
    eventually_roughOneVarOmegaSlice_one_ge hC₂,
    eventually_roughOneVarOmegaSlice_two_le hC₂,
    eventually_roughOneVarOmegaSlice_three_ge hC₂] with N hlt_z4 h1 h2 h3
  have hW_nn : 0 ≤ twinSieveScale C₂ N := by
    unfold twinSieveScale
    exact div_nonneg (by positivity) (sq_nonneg _)
  rw [roughOneVarLiouvilleModel_eq_signed_omega_slices C₂ hlt_z4]
  have hnum :
      -(9995 / 10000 : ℝ) * twinSieveScale C₂ N +
          (9961 / 10000 : ℝ) * twinSieveScale C₂ N -
          (816 / 10000 : ℝ) * twinSieveScale C₂ N ≤
        -(85 / 1000 : ℝ) * twinSieveScale C₂ N := by
    linarith only [hW_nn]
  linarith only [h1, h2, h3, hnum]

/-- **Regime A (`θ_E = 10/100`) Centered Collar Master Reduction With `hrough_oneVar` Eliminated**:
Upgrades `twinPrimeConjecture_of_centeredCollarDiscrepancy_and_twoPointMeanSquare` by discharging
`hrough_oneVar` unconditionally via `eventually_roughOneVarLiouvilleModel_le_neg_85_div_1000`. -/
theorem twinPrimeConjecture_of_centeredCollarDiscrepancy_and_twoPointMeanSquare_noRoughHyp
    {C₂ C_BV C_ms C_M2 θ_switch ε : ℝ} (J : ℕ)
    (hC₂ : 0 < C₂) (hCBV : 0 ≤ C_BV) (hCms : 0 ≤ C_ms) (hCM2 : 0 ≤ C_M2)
    (hθ : 54 / 100 ≤ θ_switch - ε) (hθ_hi : θ_switch ≤ 545 / 1000)
    (hε_pos : 0 < ε) (hε_hi : ε ≤ 1 / 1000)
    (M_BV : ℕ → ℕ → ℝ)
    (hM_nn : ∀ X d : ℕ, 0 ≤ M_BV X d)
    (hM_ap : ∀ X A d r : ℕ, 1 ≤ d →
      ∀ K ∈ Finset.Ioc A X,
        |∑ k ∈ apIoc A K d r, (liouvilleSign k : ℝ)| ≤ M_BV X d)
    (hbv_liouville : ∀ᶠ X : ℕ in Filter.atTop,
      (∑ d ∈ (Finset.Icc 1 X).filter (fun d => d ^ 3 ≤ X), M_BV X d) ≤
        C_BV * (X : ℝ) / (Real.log (X : ℝ)) ^ 4)
    (D_switch : ℕ → ℕ) (lamPlus : ℕ → ℕ → ℝ)
    (E_disc E_switch_main : ℕ → ℝ)
    (hfreq : ∃ᶠ N : ℕ in Filter.atTop,
      (N : ℝ) ^ (θ_switch - ε) ≤ (D_switch N : ℝ) ∧
      (D_switch N : ℝ) ≤ (N : ℝ) ^ θ_switch ∧
      IsOddSplitWellFactorable J (D_switch N : ℝ) (lamPlus N) ∧
      (∀ n : ℕ, 1 ≤ n →
        0 ≤ ∑ d ∈ Finset.Icc 1 (D_switch N), if d ∣ n then lamPlus N d else 0) ∧
      (∀ p : ℕ, Nat.Prime p → ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ < p →
        1 ≤ ∑ d ∈ Finset.Icc 1 (D_switch N), if d ∣ p then lamPlus N d else 0) ∧
      ((pascadiBuchstabDensity (27 / 100) - 4 * ε) * twinSieveScale C₂ N - E_disc N) ≤
        ((siftedTwinCandidates ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N).card : ℝ) ∧
      (∑ d ∈ Finset.Icc 1 (D_switch N),
        lamPlus N d *
          ∑ b ∈ triprimeTopBandBoxes ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
              ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N,
            triprimeShortPrimeMainTerm ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N b d) ≤
        (2 / (θ_switch - ε)) *
          (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) *
          twinSieveScale C₂ N + E_switch_main N ∧
      (∀ b ∈ triprimeTopBandBoxes ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N,
        ∀ α β : ℕ → ℝ,
          IsOddBoundedConvolution
            (topBandMaynardSplitQ₁ ε N b)
            (topBandMaynardSplitQ₂ θ_switch ε N b) α β →
          |∑ d ∈ Finset.Icc 1 ⌊(N : ℝ) ^ θ_switch⌋₊,
            (∑ mn ∈ d.divisorsAntidiagonal, α mn.1 * β mn.2) *
              triprimeShortPrimeDiscrepancy ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N b d| ≤
            maynardIIBoxPolylogBound C_M2 41 N b) ∧
      weightedLongInnerTwoPointSqSum ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (10 / 100) N) N ≤
        C_ms * (N : ℝ) / (1 + Real.log (N : ℝ)) ^ 21 ∧
      (centeredCrossingCollarPrimeDiscrepancy C₂
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (10 / 100) N)
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N +
        E_disc N + 2 * E_switch_main N) ≤
        (86 / 1000 : ℝ) * twinSieveScale C₂ N) :
    TwinPrimeConjecture :=
  twinPrimeConjecture_of_centeredCollarDiscrepancy_and_twoPointMeanSquare
    J hC₂ hCBV hCms hCM2 hθ hθ_hi hε_pos hε_hi
    M_BV hM_nn hM_ap hbv_liouville
    (eventually_roughOneVarLiouvilleModel_le_neg_85_div_1000 hC₂)
    D_switch lamPlus E_disc E_switch_main hfreq

/-! ### Part 4: Unified `θ_E = 39/200` (`R₃ = 0`) Sub-Scale Discharge Lemmas & End-to-End Master
Reductions With Explicit `18 * ε_P` Pascadi Level-Retreat Allocation and Zero `hrough_oneVar`
Hypothesis -/

/-- Unconditional sub-scale bound `crossingCollarMOnePrimeSum < ε₀ * W` (`O(N^{465/1000}) = o(W)`)
at `E₀ = R_scale (39 / 200) N`. -/
theorem eventually_crossingCollarMOnePrimeSum_39_200_lt
    {C₂ ε₀ : ℝ} (hC₂ : 0 < C₂) (hε₀ : 0 < ε₀) :
    ∀ᶠ N : ℕ in Filter.atTop,
      0 ≤ crossingCollarMOnePrimeSum
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (39 / 200) N)
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N ∧
      crossingCollarMOnePrimeSum
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (39 / 200) N)
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N <
        ε₀ * twinSieveScale C₂ N := by
  let η : ℝ := (535 / 1000 : ℝ) / 3
  have hη_pos : 0 < η := by dsimp [η]; norm_num
  let K : ℝ := (1 / η) ^ 2 / (2 * C₂ * ε₀) + 1
  have hrpow : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ η) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hη_pos).comp tendsto_natCast_atTop_atTop
  have hev_log : ∀ᶠ N : ℕ in Filter.atTop, (1 : ℝ) < Real.log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 1
  filter_upwards [Filter.eventually_ge_atTop 3, hev_log, hrpow.eventually_gt_atTop K]
    with N hN3 hlog1 hNη
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hlog_pos : 0 < Real.log (N : ℝ) := lt_trans zero_lt_one hlog1
  have hnn :
      0 ≤ crossingCollarMOnePrimeSum
        ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (39 / 200) N)
        ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N := by
    unfold crossingCollarMOnePrimeSum
    refine Finset.sum_nonneg fun _ _ => ?_
    split_ifs <;> norm_num
  refine ⟨hnn, ?_⟩
  have hcard_hi :
      crossingCollarMOnePrimeSum
        ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (39 / 200) N)
        ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N ≤ (N : ℝ) ^ (465 / 1000 : ℝ) := by
    unfold crossingCollarMOnePrimeSum
    have h1 :
        (∑ dq ∈ regimeIICrossingPairs ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (39 / 200) N),
          if dq.1 * dq.2 - 2 ∈ (Finset.Ioc ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N).filter Nat.Prime
          then (1 : ℝ) else 0) ≤
        ((regimeIICrossingPairs ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (39 / 200) N)).card : ℝ) := by
      calc
        _ ≤ ∑ _dq ∈ regimeIICrossingPairs ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (39 / 200) N),
              (1 : ℝ) := Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
        _ = _ := by simp
    have h2 :
        ((regimeIICrossingPairs ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (39 / 200) N)).card : ℝ) ≤
          ((R_scale (39 / 200) N : ℕ) : ℝ) * ((⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ : ℕ) : ℝ) := by
      exact_mod_cast card_regimeIICrossingPairs_le
        ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (39 / 200) N)
    have hE : ((R_scale (39 / 200) N : ℕ) : ℝ) ≤ (N : ℝ) ^ (39 / 200 : ℝ) :=
      R_scale_cast_le_rpow (by norm_num) hN1
    have hz : ((⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ : ℕ) : ℝ) ≤ (N : ℝ) ^ (27 / 100 : ℝ) :=
      Nat.floor_le (Real.rpow_nonneg hN_pos.le _)
    calc
      _ ≤ ((R_scale (39 / 200) N : ℕ) : ℝ) * ((⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ : ℕ) : ℝ) :=
        h1.trans h2
      _ ≤ (N : ℝ) ^ (39 / 200 : ℝ) * (N : ℝ) ^ (27 / 100 : ℝ) :=
        mul_le_mul hE hz (Nat.cast_nonneg _) (Real.rpow_nonneg hN_pos.le _)
      _ = (N : ℝ) ^ (465 / 1000 : ℝ) := by
        rw [← Real.rpow_add hN_pos]; congr 1; norm_num
  have hlog_le : Real.log (N : ℝ) ≤ (1 / η) * (N : ℝ) ^ η := by
    have hexp := Real.add_one_le_exp (η * Real.log (N : ℝ))
    have hr : Real.exp (η * Real.log (N : ℝ)) = (N : ℝ) ^ η := by
      rw [Real.rpow_def_of_pos hN_pos, mul_comm]
    rw [hr] at hexp
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hη_pos]
    linarith only [hexp]
  have hlog2_le : (Real.log (N : ℝ)) ^ 2 ≤ (1 / η) ^ 2 * (N : ℝ) ^ ((2 : ℝ) * η) := by
    calc
      (Real.log (N : ℝ)) ^ 2 ≤ ((1 / η) * (N : ℝ) ^ η) ^ 2 :=
        pow_le_pow_left₀ hlog_pos.le hlog_le 2
      _ = (1 / η) ^ 2 * ((N : ℝ) ^ η) ^ 2 := mul_pow _ _ _
      _ = (1 / η) ^ 2 * (N : ℝ) ^ ((2 : ℝ) * η) := by
            rw [← Real.rpow_natCast ((N : ℝ) ^ η) 2, ← Real.rpow_mul hN_pos.le]
            congr 2; norm_num
  have hsplit : (N : ℝ) =
      (N : ℝ) ^ (465 / 1000 : ℝ) * (N : ℝ) ^ ((2 : ℝ) * η) * (N : ℝ) ^ η := by
    conv_lhs => rw [← Real.rpow_one (N : ℝ)]
    rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
    congr 1; dsimp [η]; norm_num
  have hK_lt : (1 / η) ^ 2 < 2 * C₂ * ε₀ * (N : ℝ) ^ η := by
    have hgt : (1 / η) ^ 2 / (2 * C₂ * ε₀) < (N : ℝ) ^ η := by
      dsimp [K] at hNη; linarith only [hNη]
    have hm := (div_lt_iff₀ (by positivity : 0 < 2 * C₂ * ε₀)).mp hgt
    linarith
  unfold twinSieveScale
  rw [← mul_div_assoc, lt_div_iff₀ (sq_pos_of_pos hlog_pos)]
  calc
    crossingCollarMOnePrimeSum
        ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (39 / 200) N)
        ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N * (Real.log (N : ℝ)) ^ 2
        ≤ (N : ℝ) ^ (465 / 1000 : ℝ) * ((1 / η) ^ 2 * (N : ℝ) ^ ((2 : ℝ) * η)) :=
          mul_le_mul hcard_hi hlog2_le (sq_nonneg _) (Real.rpow_nonneg hN_pos.le _)
    _ = ((N : ℝ) ^ (465 / 1000 : ℝ) * (N : ℝ) ^ ((2 : ℝ) * η)) * (1 / η) ^ 2 := by ring
    _ < ((N : ℝ) ^ (465 / 1000 : ℝ) * (N : ℝ) ^ ((2 : ℝ) * η)) *
          (2 * C₂ * ε₀ * (N : ℝ) ^ η) :=
          mul_lt_mul_of_pos_left hK_lt (by positivity)
    _ = ε₀ * (2 * C₂ * ((N : ℝ) ^ (465 / 1000 : ℝ) * (N : ℝ) ^ ((2 : ℝ) * η) * (N : ℝ) ^ η)) := by
          ring
    _ = ε₀ * (2 * C₂ * (N : ℝ)) := by rw [← hsplit]

/-- Unconditional sub-scale bound `|crossingCollarNonPrimeVonMangoldtSum| < ε₀ * W`
(`O(N^{695/1000} \log N) = o(W)`) at `E₀ = R_scale (39 / 200) N`. -/
theorem eventually_abs_crossingCollarNonPrimeVonMangoldtSum_39_200_lt
    {C₂ ε₀ : ℝ} (hC₂ : 0 < C₂) (hε₀ : 0 < ε₀) :
    ∀ᶠ N : ℕ in Filter.atTop,
      |crossingCollarNonPrimeVonMangoldtSum
        ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (39 / 200) N)
        ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N| <
        ε₀ * twinSieveScale C₂ N := by
  let η : ℝ := (305 / 1000 : ℝ) / 4
  have hη_pos : 0 < η := by dsimp [η]; norm_num
  let K : ℝ := 3 * (1 / η) ^ 3 / (2 * C₂ * ε₀) + 1
  have hr27 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (27 / 100 : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 27 / 100)).comp tendsto_natCast_atTop_atTop
  have hrη : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ η) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hη_pos).comp tendsto_natCast_atTop_atTop
  have hev_log : ∀ᶠ N : ℕ in Filter.atTop, (1 : ℝ) < Real.log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 1
  filter_upwards [Filter.eventually_ge_atTop 3, hr27.eventually_ge_atTop 2,
    hev_log, hrη.eventually_gt_atTop K] with N hN3 h27 hlog1 hNη
  have hN1 : 1 ≤ N := by omega
  have hN1_r : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hlog_pos : 0 < Real.log (N : ℝ) := lt_trans zero_lt_one hlog1
  let D := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
  let E₀ := R_scale (39 / 200) N
  have hD1 : 1 ≤ D := le_trans (by decide : 1 ≤ 2) (Nat.le_floor h27)
  let F := (Finset.Ioc D N).filter (fun n => ¬ Nat.Prime n)
  let F_nz := F.filter (fun n => ArithmeticFunction.vonMangoldt n ≠ 0)
  have hsum_eq :
      crossingCollarNonPrimeVonMangoldtSum D E₀ D N =
        ∑ n ∈ F_nz,
          ((ArithmeticFunction.vonMangoldt n : ℝ) / Real.log (n : ℝ)) *
            (oddHyperbolaRegimeII D E₀ (n + 2) : ℝ) := by
    unfold crossingCollarNonPrimeVonMangoldtSum
    symm
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hnz : ArithmeticFunction.vonMangoldt n ≠ 0
    · simp [hnz]
    · push Not at hnz; simp [hnz]
  have hsub : F_nz ⊆ properPrimePowersUpTo N := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnF, hnz⟩
    rcases Finset.mem_filter.mp hnF with ⟨hnIoc, hnp⟩
    rcases Finset.mem_Ioc.mp hnIoc with ⟨hDn, hnN⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hnN⟩,
      ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hnz, hnp⟩
  have habs_le :
      |crossingCollarNonPrimeVonMangoldtSum D E₀ D N| ≤
        (1 + (E₀ : ℝ)) * ((N.sqrt * Nat.log 2 N : ℕ) : ℝ) := by
    rw [hsum_eq]
    calc
      |∑ n ∈ F_nz,
          ((ArithmeticFunction.vonMangoldt n : ℝ) / Real.log (n : ℝ)) *
            (oddHyperbolaRegimeII D E₀ (n + 2) : ℝ)|
          ≤ ∑ n ∈ F_nz,
              |((ArithmeticFunction.vonMangoldt n : ℝ) / Real.log (n : ℝ)) *
                (oddHyperbolaRegimeII D E₀ (n + 2) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n ∈ F_nz, (1 + (E₀ : ℝ)) := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hnIoc := (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1
            have hn_gt1 : (1 : ℝ) < (n : ℝ) :=
              Nat.one_lt_cast.mpr (lt_of_le_of_lt hD1 (Finset.mem_Ioc.mp hnIoc).1)
            have hlog_n : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
            have hdiv_nn : 0 ≤ (ArithmeticFunction.vonMangoldt n : ℝ) / Real.log (n : ℝ) :=
              div_nonneg ArithmeticFunction.vonMangoldt_nonneg hlog_n.le
            have hdiv_le1 : (ArithmeticFunction.vonMangoldt n : ℝ) / Real.log (n : ℝ) ≤ 1 :=
              (div_le_one hlog_n).mpr ArithmeticFunction.vonMangoldt_le_log
            rw [abs_mul, abs_of_nonneg hdiv_nn]
            calc
              ((ArithmeticFunction.vonMangoldt n : ℝ) / Real.log (n : ℝ)) *
                  |(oddHyperbolaRegimeII D E₀ (n + 2) : ℝ)|
                  ≤ 1 * (1 + (E₀ : ℝ)) :=
                    mul_le_mul hdiv_le1
                      (abs_oddHyperbolaRegimeII_cast_le D E₀ (by omega))
                      (abs_nonneg _) zero_le_one
              _ = 1 + (E₀ : ℝ) := one_mul _
      _ = (F_nz.card : ℝ) * (1 + (E₀ : ℝ)) := by simp; ring
      _ = (1 + (E₀ : ℝ)) * (F_nz.card : ℝ) := mul_comm _ _
      _ ≤ (1 + (E₀ : ℝ)) * ((N.sqrt * Nat.log 2 N : ℕ) : ℝ) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact_mod_cast (Finset.card_le_card hsub).trans (properPrimePowersUpTo_card_le N)
  have h1E_le : 1 + (E₀ : ℝ) ≤ 2 * (N : ℝ) ^ (39 / 200 : ℝ) := by
    have hE : (E₀ : ℝ) ≤ (N : ℝ) ^ (39 / 200 : ℝ) := R_scale_cast_le_rpow (by norm_num) hN1
    have h1_r : (1 : ℝ) ≤ (N : ℝ) ^ (39 / 200 : ℝ) := Real.one_le_rpow hN1_r (by norm_num)
    linarith only [hE, h1_r]
  have hsqrt_le : (N.sqrt : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
    have hsq_nat : N.sqrt * N.sqrt ≤ N := Nat.sqrt_le N
    have hsq_r : (N.sqrt : ℝ) ^ 2 ≤ ((N : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by
      have hr : ((N : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (N : ℝ) := by
        rw [← Real.rpow_natCast ((N : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hN_pos.le]
        norm_num
      rw [hr]
      have hc : ((N.sqrt * N.sqrt : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hsq_nat
      simpa [sq] using hc
    by_contra hgt
    push Not at hgt
    have := pow_lt_pow_left₀ hgt (Real.rpow_nonneg hN_pos.le _) (by decide : 2 ≠ 0)
    linarith only [hsq_r, this]
  have hlog2N_le : ((Nat.log 2 N : ℕ) : ℝ) ≤ (3 / 2 : ℝ) * Real.log (N : ℝ) := by
    set L2 := Nat.log 2 N
    have h2L : 2 ^ L2 ≤ N := Nat.pow_log_le_self 2 (by omega)
    have hL_log : (L2 : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
      have h := Real.log_le_log (by positivity : (0 : ℝ) < ((2 ^ L2 : ℕ) : ℝ))
        (by exact_mod_cast h2L : ((2 ^ L2 : ℕ) : ℝ) ≤ (N : ℝ))
      simpa [Nat.cast_pow, Real.log_pow] using h
    nlinarith [hL_log, two_div_three_le_log_two]
  have h695_le :
      |crossingCollarNonPrimeVonMangoldtSum D E₀ D N| ≤
        3 * (N : ℝ) ^ (695 / 1000 : ℝ) * Real.log (N : ℝ) := by
    have hprod_nat : ((N.sqrt * Nat.log 2 N : ℕ) : ℝ) ≤
        (N : ℝ) ^ (1 / 2 : ℝ) * ((3 / 2 : ℝ) * Real.log (N : ℝ)) := by
      rw [Nat.cast_mul]
      exact mul_le_mul hsqrt_le hlog2N_le (Nat.cast_nonneg _) (Real.rpow_nonneg hN_pos.le _)
    have hadd_exp : (N : ℝ) ^ (39 / 200 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) =
        (N : ℝ) ^ (695 / 1000 : ℝ) := by
      rw [← Real.rpow_add hN_pos]; congr 1; norm_num
    calc
      |crossingCollarNonPrimeVonMangoldtSum D E₀ D N|
          ≤ (2 * (N : ℝ) ^ (39 / 200 : ℝ)) *
              ((N : ℝ) ^ (1 / 2 : ℝ) * ((3 / 2 : ℝ) * Real.log (N : ℝ))) :=
            habs_le.trans (mul_le_mul h1E_le hprod_nat (Nat.cast_nonneg _) (by positivity))
      _ = 3 * ((N : ℝ) ^ (39 / 200 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ)) * Real.log (N : ℝ) := by ring
      _ = 3 * (N : ℝ) ^ (695 / 1000 : ℝ) * Real.log (N : ℝ) := by rw [hadd_exp]
  have hlog_le : Real.log (N : ℝ) ≤ (1 / η) * (N : ℝ) ^ η := by
    have hexp := Real.add_one_le_exp (η * Real.log (N : ℝ))
    have hr : Real.exp (η * Real.log (N : ℝ)) = (N : ℝ) ^ η := by
      rw [Real.rpow_def_of_pos hN_pos, mul_comm]
    rw [hr] at hexp
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hη_pos]
    linarith only [hexp]
  have hlog3_le : (Real.log (N : ℝ)) ^ 3 ≤ (1 / η) ^ 3 * (N : ℝ) ^ ((3 : ℝ) * η) := by
    calc
      (Real.log (N : ℝ)) ^ 3 ≤ ((1 / η) * (N : ℝ) ^ η) ^ 3 :=
        pow_le_pow_left₀ hlog_pos.le hlog_le 3
      _ = (1 / η) ^ 3 * ((N : ℝ) ^ η) ^ 3 := mul_pow _ _ _
      _ = (1 / η) ^ 3 * (N : ℝ) ^ ((3 : ℝ) * η) := by
            rw [← Real.rpow_natCast ((N : ℝ) ^ η) 3, ← Real.rpow_mul hN_pos.le]
            congr 2; norm_num
  have hsplit : (N : ℝ) =
      (N : ℝ) ^ (695 / 1000 : ℝ) * (N : ℝ) ^ ((3 : ℝ) * η) * (N : ℝ) ^ η := by
    conv_lhs => rw [← Real.rpow_one (N : ℝ)]
    rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
    congr 1; dsimp [η]; norm_num
  have hK_lt : 3 * (1 / η) ^ 3 < 2 * C₂ * ε₀ * (N : ℝ) ^ η := by
    have hgt : 3 * (1 / η) ^ 3 / (2 * C₂ * ε₀) < (N : ℝ) ^ η := by
      dsimp [K] at hNη; linarith only [hNη]
    have hm := (div_lt_iff₀ (by positivity : 0 < 2 * C₂ * ε₀)).mp hgt
    linarith
  unfold twinSieveScale
  rw [← mul_div_assoc, lt_div_iff₀ (sq_pos_of_pos hlog_pos)]
  calc
    |crossingCollarNonPrimeVonMangoldtSum D E₀ D N| * (Real.log (N : ℝ)) ^ 2
        ≤ (3 * (N : ℝ) ^ (695 / 1000 : ℝ) * Real.log (N : ℝ)) * (Real.log (N : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_right h695_le (sq_nonneg _)
    _ = 3 * (N : ℝ) ^ (695 / 1000 : ℝ) * (Real.log (N : ℝ)) ^ 3 := by ring
    _ ≤ 3 * (N : ℝ) ^ (695 / 1000 : ℝ) * ((1 / η) ^ 3 * (N : ℝ) ^ ((3 : ℝ) * η)) :=
          mul_le_mul_of_nonneg_left hlog3_le (by positivity)
    _ = ((N : ℝ) ^ (695 / 1000 : ℝ) * (N : ℝ) ^ ((3 : ℝ) * η)) * (3 * (1 / η) ^ 3) := by ring
    _ < ((N : ℝ) ^ (695 / 1000 : ℝ) * (N : ℝ) ^ ((3 : ℝ) * η)) *
          (2 * C₂ * ε₀ * (N : ℝ) ^ η) :=
          mul_lt_mul_of_pos_left hK_lt (by positivity)
    _ = ε₀ * (2 * C₂ * ((N : ℝ) ^ (695 / 1000 : ℝ) * (N : ℝ) ^ ((3 : ℝ) * η) * (N : ℝ) ^ η)) := by
          ring
    _ = ε₀ * (2 * C₂ * (N : ℝ)) := by rw [← hsplit]

/-- Unconditional sub-scale bound `|crossingCollarR2DiagSum| < ε₀ * W` (`O(N^{925/1000}) = o(W)`)
at `E₀ = R_scale (39 / 200) N`. -/
theorem eventually_abs_crossingCollarR2DiagSum_39_200_lt_twinSieveScale
    {C₂ ε₀ : ℝ} (hC₂ : 0 < C₂) (hε₀ : 0 < ε₀) :
    ∀ᶠ N : ℕ in Filter.atTop,
      |crossingCollarR2DiagSum ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (39 / 200) N)
        ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N| <
        ε₀ * twinSieveScale C₂ N := by
  have hr27 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (27 / 100 : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 27 / 100)).comp tendsto_natCast_atTop_atTop
  have hr035 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (35 / 1000 : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 35 / 1000)).comp tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_ge_atTop 4,
    hr27.eventually_ge_atTop 4,
    hr035.eventually_gt_atTop (20000 / (2 * ε₀ * C₂))]
    with N hN4 hz4 hgap
  set z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
  set E₀ := R_scale (39 / 200) N
  have hz2 : 2 ≤ z := by have : 4 ≤ z := Nat.le_floor hz4; omega
  have hE1 : 1 ≤ E₀ := one_le_R_scale (39 / 200) N
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : (0 : ℝ) < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hdiag_le := abs_crossingCollarR2DiagSum_le hz2 hE1 hz2 N
  have hz1_lo : (1 / 4 : ℝ) * (N : ℝ) ^ (27 / 100 : ℝ) ≤ ((z - 1 : ℕ) : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((N : ℝ) ^ (27 / 100 : ℝ))
    have hz1_cast : ((z - 1 : ℕ) : ℝ) = (z : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ z), Nat.cast_one]
    rw [hz1_cast]; dsimp [z] at hlt ⊢; linarith
  have hz1_pos : (0 : ℝ) < ((z - 1 : ℕ) : ℝ) := lt_of_lt_of_le (by positivity) hz1_lo
  have hE_hi : (E₀ : ℝ) ≤ (N : ℝ) ^ (39 / 200 : ℝ) :=
    R_scale_cast_le_rpow (by norm_num) (by omega)
  have hN2_hi : ((N + 2 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
    have : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
    push_cast; linarith
  have hquot_hi :
      ((E₀ : ℝ) * ((N + 2 : ℕ) : ℝ)) / ((z - 1 : ℕ) : ℝ) ≤
        8 * (N : ℝ) ^ (925 / 1000 : ℝ) := by
    rw [div_le_iff₀ hz1_pos]
    calc
      (E₀ : ℝ) * ((N + 2 : ℕ) : ℝ)
          ≤ (N : ℝ) ^ (39 / 200 : ℝ) * (2 * (N : ℝ)) :=
            mul_le_mul hE_hi hN2_hi (Nat.cast_nonneg _) (by positivity)
      _ = 8 * (N : ℝ) ^ (925 / 1000 : ℝ) * ((1 / 4 : ℝ) * (N : ℝ) ^ (27 / 100 : ℝ)) := by
          have hr : (N : ℝ) ^ (925 / 1000 : ℝ) * (N : ℝ) ^ (27 / 100 : ℝ) =
              (N : ℝ) ^ (39 / 200 : ℝ) * (N : ℝ) := by
            nth_rw 4 [← Real.rpow_one (N : ℝ)]
            rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
            congr 1; norm_num
          linear_combination 2 * hr.symm
      _ ≤ 8 * (N : ℝ) ^ (925 / 1000 : ℝ) * ((z - 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hz1_lo (by positivity)
  have hlog_sq : (Real.log (N : ℝ)) ^ 2 ≤ 2500 * (N : ℝ) ^ (40 / 1000 : ℝ) := by
    have hexp := Real.add_one_le_exp ((20 / 1000 : ℝ) * Real.log (N : ℝ))
    rw [mul_comm, ← Real.rpow_def_of_pos hN_pos] at hexp
    have hlog1 : Real.log (N : ℝ) ≤ 50 * (N : ℝ) ^ (20 / 1000 : ℝ) := by linarith
    calc
      (Real.log (N : ℝ)) ^ 2 ≤ (50 * (N : ℝ) ^ (20 / 1000 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ hlog_pos.le hlog1 2
      _ = 2500 * ((N : ℝ) ^ (20 / 1000 : ℝ)) ^ 2 := by ring
      _ = 2500 * (N : ℝ) ^ (40 / 1000 : ℝ) := by
        rw [← Real.rpow_natCast ((N : ℝ) ^ (20 / 1000 : ℝ)) 2, ← Real.rpow_mul hN_pos.le]
        congr 2; norm_num
  have hlt_W : 8 * (N : ℝ) ^ (925 / 1000 : ℝ) < ε₀ * twinSieveScale C₂ N := by
    unfold twinSieveScale
    rw [mul_div_assoc', lt_div_iff₀ (sq_pos_of_pos hlog_pos)]
    have h1 : 8 * (N : ℝ) ^ (925 / 1000 : ℝ) * (Real.log (N : ℝ)) ^ 2 ≤
        20000 * (N : ℝ) ^ (965 / 1000 : ℝ) := by
      calc
        8 * (N : ℝ) ^ (925 / 1000 : ℝ) * (Real.log (N : ℝ)) ^ 2
            ≤ 8 * (N : ℝ) ^ (925 / 1000 : ℝ) * (2500 * (N : ℝ) ^ (40 / 1000 : ℝ)) :=
              mul_le_mul_of_nonneg_left hlog_sq (by positivity)
        _ = 20000 * ((N : ℝ) ^ (925 / 1000 : ℝ) * (N : ℝ) ^ (40 / 1000 : ℝ)) := by ring
        _ = 20000 * (N : ℝ) ^ (965 / 1000 : ℝ) := by
              rw [← Real.rpow_add hN_pos]; congr 2; norm_num
    have h2 : 20000 * (N : ℝ) ^ (965 / 1000 : ℝ) < ε₀ * (2 * C₂ * (N : ℝ)) := by
      have hm := (div_lt_iff₀ (by positivity : 0 < 2 * ε₀ * C₂)).mp hgap
      have hsplit : (N : ℝ) = (N : ℝ) ^ (965 / 1000 : ℝ) * (N : ℝ) ^ (35 / 1000 : ℝ) := by
        conv_lhs => rw [← Real.rpow_one (N : ℝ)]
        rw [← Real.rpow_add hN_pos]; congr 1; norm_num
      calc 20000 * (N : ℝ) ^ (965 / 1000 : ℝ)
          = (N : ℝ) ^ (965 / 1000 : ℝ) * 20000 := mul_comm _ _
        _ < (N : ℝ) ^ (965 / 1000 : ℝ) * ((N : ℝ) ^ (35 / 1000 : ℝ) * (2 * ε₀ * C₂)) :=
              mul_lt_mul_of_pos_left hm (by positivity)
        _ = ε₀ * (2 * C₂ * ((N : ℝ) ^ (965 / 1000 : ℝ) * (N : ℝ) ^ (35 / 1000 : ℝ))) := by ring
        _ = ε₀ * (2 * C₂ * (N : ℝ)) := by rw [← hsplit]
    exact lt_of_le_of_lt h1 h2
  exact lt_of_le_of_lt (hdiag_le.trans hquot_hi) hlt_W

/-- Sub-scale bound `|regimeIOneVarLiouvilleModel| < ε₀ * W` at `E₀ = R_scale (39 / 200) N`
from the `d = 1` specialization of `hbv49`. -/
theorem eventually_abs_regimeIOneVarLiouvilleModel_39_200_lt_twinSieveScale
    {C₂ C_BV ε₀ : ℝ} (hC₂ : 0 < C₂) (hCBV : 0 ≤ C_BV) (hε₀ : 0 < ε₀)
    (M_BV : ℕ → ℕ → ℝ)
    (hM_nn : ∀ X d : ℕ, 0 ≤ M_BV X d)
    (hM_ap : ∀ X A d r : ℕ, 1 ≤ d →
      ∀ K ∈ Finset.Ioc A X,
        |∑ k ∈ apIoc A K d r, (liouvilleSign k : ℝ)| ≤ M_BV X d)
    (hbv49 : ∀ᶠ X : ℕ in Filter.atTop,
      (∑ d ∈ (Finset.Icc 1 X).filter (fun d : ℕ => (d : ℝ) ≤ (X : ℝ) ^ (49 / 100 : ℝ)), M_BV X d) ≤
        C_BV * (X : ℝ) / (Real.log (X : ℝ)) ^ 4) :
    ∀ᶠ N : ℕ in Filter.atTop,
      |regimeIOneVarLiouvilleModel C₂
        ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (39 / 200) N)
        ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N| < ε₀ * twinSieveScale C₂ N := by
  rcases Filter.eventually_atTop.mp hbv49 with ⟨X₀, hX₀_bv⟩
  have hM1_bound : ∀ X : ℕ, max 2 X₀ ≤ X →
      M_BV X 1 ≤ C_BV * (X : ℝ) / (Real.log (X : ℝ)) ^ 4 := by
    intro X hX
    have hX1 : 1 ≤ X := by omega
    have h1_r : ((1 : ℕ) : ℝ) ≤ (X : ℝ) ^ (49 / 100 : ℝ) := by
      push_cast; exact Real.one_le_rpow (Nat.one_le_cast.mpr hX1) (by norm_num)
    have h1_mem : 1 ∈ (Finset.Icc 1 X).filter (fun d : ℕ => (d : ℝ) ≤ (X : ℝ) ^ (49 / 100 : ℝ)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hX1⟩, h1_r⟩
    calc M_BV X 1
        ≤ ∑ d ∈ (Finset.Icc 1 X).filter (fun d : ℕ => (d : ℝ) ≤ (X : ℝ) ^ (49 / 100 : ℝ)),
            M_BV X d := Finset.single_le_sum (fun d _ => hM_nn X d) h1_mem
      _ ≤ C_BV * (X : ℝ) / (Real.log (X : ℝ)) ^ 4 := hX₀_bv X (le_of_max_le_right hX)
  have hr27 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (27 / 100 : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 27 / 100)).comp tendsto_natCast_atTop_atTop
  have hr25 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 4 : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
  have hr555 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (555 / 1000 : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 555 / 1000)).comp tendsto_natCast_atTop_atTop
  have hlog_inf : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have htail_tend : Filter.Tendsto
      (fun x : ℝ => (1 + Real.log x) ^ (7 : ℕ) / x ^ (1 / 4 : ℝ))
      Filter.atTop (nhds 0) := by
    have ho := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 28)).tendsto_div_nhds_zero
    have h1 : Filter.Tendsto (fun x : ℝ => (2 * Real.log x) / x ^ (1 / 28 : ℝ))
        Filter.atTop (nhds 0) := by
      have h2 := ho.const_mul (2 : ℝ)
      rw [mul_zero] at h2
      exact h2.congr (fun x => mul_div_assoc' 2 (Real.log x) _)
    have h7 := h1.pow 7
    simp only [zero_pow (by norm_num : 7 ≠ 0)] at h7
    refine squeeze_zero_norm' ?_ h7
    filter_upwards [Filter.eventually_ge_atTop (Real.exp 1)] with x hx
    have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
    have hlog1 : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx_pos).mpr hx
    rw [Real.norm_of_nonneg (by positivity), div_pow,
      ← Real.rpow_natCast (x ^ (1 / 28 : ℝ)) 7, ← Real.rpow_mul hx_pos.le]
    have hexp : (1 / 28 : ℝ) * (7 : ℕ) = 1 / 4 := by norm_num
    rw [hexp]
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by linarith) 7) (by positivity)
  have hev_tail_small : ∀ᶠ N : ℕ in Filter.atTop,
      (2000000 : ℝ) *
        ((1 + Real.log ((N + 2 : ℕ) : ℝ)) ^ (7 : ℕ) / ((N + 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) <
        ε₀ / 2 := by
    have hsh : Filter.Tendsto (fun N : ℕ => ((N + 2 : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 2)
    have hlt := (htail_tend.comp hsh).eventually
      (gt_mem_nhds (by positivity : (0 : ℝ) < (ε₀ / 2) / (2000000 : ℝ)))
    filter_upwards [hlt] with N hN
    dsimp only [Function.comp_apply] at hN
    linarith
  have hev_head_small : ∀ᶠ N : ℕ in Filter.atTop,
      ((30000000000 : ℝ) * (C_BV + 1)) / (Real.log (N : ℝ)) ^ 2 < ε₀ / 2 := by
    have hsq : Filter.Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ 2) Filter.atTop Filter.atTop :=
      (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hlog_inf
    filter_upwards [hsq.eventually_gt_atTop (((30000000000 : ℝ) * (C_BV + 1)) / (ε₀ / 2)),
      hlog_inf.eventually_gt_atTop 1] with N hN _
    have hpos : 0 < (Real.log (N : ℝ)) ^ 2 := by positivity
    rw [div_lt_iff₀ hpos]
    have h1 := (div_lt_iff₀ (by positivity : 0 < ε₀ / 2)).mp hN
    linarith
  filter_upwards [Filter.eventually_ge_atTop 16,
    hr27.eventually_ge_atTop 8,
    hr25.eventually_ge_atTop 4,
    hr555.eventually_ge_atTop (2 * ((max 2 X₀ : ℕ) : ℝ) + 4),
    hlog_inf.eventually_ge_atTop 40,
    hev_tail_small, hev_head_small] with
    N hN16 hz_ge8 hB_ge4 hU_geX0 hlog_ge40 htail_lt hhead_lt
  set z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
  set E₀ := R_scale (39 / 200) N
  set B_cut := ⌊(N : ℝ) ^ (1 / 4 : ℝ)⌋₊
  have hN16_r : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN16
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hN1_r : (1 : ℝ) ≤ (N : ℝ) := by linarith
  have hz3 : 3 ≤ z := by have : 8 ≤ z := Nat.le_floor hz_ge8; omega
  have hE1 : 1 ≤ E₀ := one_le_R_scale (39 / 200) N
  have hE_le : (E₀ : ℝ) ≤ (N : ℝ) ^ (39 / 200 : ℝ) := R_scale_cast_le_rpow (by norm_num) (by omega)
  have hB1 : 1 ≤ B_cut := by have : 4 ≤ B_cut := Nat.le_floor hB_ge4; omega
  have hB_le : (B_cut : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
  have hlog2_le_one : Real.log (2 : ℝ) ≤ 1 := by
    rw [Real.log_le_iff_le_exp zero_lt_two]
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hN2_le_2N : ((N + 2 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by push_cast; linarith
  have hB_lo : (1 / 2 : ℝ) * ((N + 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ) ≤ (B_cut : ℝ) := by
    have h1 : (N : ℝ) ^ (1 / 4 : ℝ) - 1 < (B_cut : ℝ) := Nat.sub_one_lt_floor _
    have h2_14 : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 3 / 2 := by
      have : ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) ≤ (3 / 2 : ℝ) ^ (4 : ℕ) := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul zero_le_two]
        norm_num
      by_contra hnot
      have hgt : (3 / 2 : ℝ) < (2 : ℝ) ^ (1 / 4 : ℝ) := lt_of_not_ge hnot
      have := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num : 4 ≠ 0)
      linarith
    have hr_N2 : ((N + 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ) ≤ (3 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) := by
      calc ((N + 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ)
          ≤ (2 * (N : ℝ)) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hN2_le_2N (by norm_num)
        _ = (2 : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) :=
            Real.mul_rpow zero_le_two hN_pos.le
        _ ≤ (3 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_right h2_14 (by positivity)
    linarith
  have hlogD_lo : (1 / 5 : ℝ) * Real.log (N : ℝ) ≤ Real.log (z : ℝ) := by
    have hz_lo : (1 / 2 : ℝ) * (N : ℝ) ^ (27 / 100 : ℝ) ≤ (z : ℝ) := by
      have := Nat.sub_one_lt_floor ((N : ℝ) ^ (27 / 100 : ℝ))
      linarith
    have h1 := Real.log_le_log (by positivity) hz_lo
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hN_pos,
      show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv] at h1
    linarith [hlog2_le_one, hlog_ge40, h1]
  have hL_pos : 0 < (1 / 2 : ℝ) * Real.log (N : ℝ) := by linarith
  have hhead_bv : ∀ e ∈ smoothShortOddModuli z E₀, ∀ b : ℕ, 1 ≤ b → b ≤ B_cut →
      M_BV ((N + 2) / (e * b)) 1 ≤
        (C_BV * ((N + 2 : ℕ) : ℝ)) /
          (((e : ℝ) * (b : ℝ)) * ((1 / 2 : ℝ) * Real.log (N : ℝ)) ^ 4) := by
    intro e he b hb1 hb_leB
    have he_icc := (Finset.mem_filter.mp he).1
    rcases Finset.mem_Icc.mp he_icc with ⟨he1, heE⟩
    set U₂ := (N + 2) / (e * b)
    have heb1 : 1 ≤ e * b := Nat.mul_pos he1 hb1
    have heb_pos : (0 : ℝ) < ((e * b : ℕ) : ℝ) := Nat.cast_pos.mpr heb1
    have heb_rpow : ((e * b : ℕ) : ℝ) ≤ (N : ℝ) ^ (445 / 1000 : ℝ) := by
      push_cast
      calc (e : ℝ) * (b : ℝ)
          ≤ (E₀ : ℝ) * (B_cut : ℝ) :=
            mul_le_mul (Nat.cast_le.mpr heE) (Nat.cast_le.mpr hb_leB)
              (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        _ ≤ (N : ℝ) ^ (39 / 200 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) :=
            mul_le_mul hE_le hB_le (by positivity) (by positivity)
        _ = (N : ℝ) ^ (445 / 1000 : ℝ) := by
            rw [← Real.rpow_add hN_pos]; congr 1; norm_num
    have hU2_le : (U₂ : ℝ) ≤ ((N + 2 : ℕ) : ℝ) / ((e * b : ℕ) : ℝ) := Nat.cast_div_le
    have hU2_lo : (1 / 2 : ℝ) * (N : ℝ) ^ (555 / 1000 : ℝ) ≤ (U₂ : ℝ) := by
      have h1 : (N + 2 : ℕ) < (e * b) * (U₂ + 1) := Nat.lt_mul_div_succ (N + 2) heb1
      have h2 : ((N + 2 : ℕ) : ℝ) < ((U₂ : ℝ) + 1) * ((e * b : ℕ) : ℝ) := by
        have h2' : ((N + 2 : ℕ) : ℝ) < ((e * b : ℕ) : ℝ) * ((U₂ : ℝ) + 1) := by exact_mod_cast h1
        linarith
      have h3 : ((N + 2 : ℕ) : ℝ) / ((e * b : ℕ) : ℝ) - 1 < (U₂ : ℝ) := by
        have := (div_lt_iff₀ heb_pos).mpr h2; linarith
      have h4 : (N : ℝ) ^ (555 / 1000 : ℝ) ≤ ((N + 2 : ℕ) : ℝ) / ((e * b : ℕ) : ℝ) := by
        rw [le_div_iff₀ heb_pos]
        calc (N : ℝ) ^ (555 / 1000 : ℝ) * ((e * b : ℕ) : ℝ)
            ≤ (N : ℝ) ^ (555 / 1000 : ℝ) * (N : ℝ) ^ (445 / 1000 : ℝ) :=
              mul_le_mul_of_nonneg_left heb_rpow (by positivity)
          _ = (N : ℝ) := by rw [← Real.rpow_add hN_pos]; norm_num
          _ ≤ ((N + 2 : ℕ) : ℝ) := by push_cast; linarith
      linarith
    have hU2_ge_X0 : max 2 X₀ ≤ U₂ := by
      have : ((max 2 X₀ : ℕ) : ℝ) ≤ (U₂ : ℝ) := by linarith
      exact_mod_cast this
    have hlogU2_lo : (1 / 2 : ℝ) * Real.log (N : ℝ) ≤ Real.log (U₂ : ℝ) := by
      have h1 := Real.log_le_log (by positivity) hU2_lo
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hN_pos,
        show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv] at h1
      linarith [hlog2_le_one, hlog_ge40, h1]
    have h1 := hM1_bound U₂ hU2_ge_X0
    have hlog_pow : ((1 / 2 : ℝ) * Real.log (N : ℝ)) ^ 4 ≤ (Real.log (U₂ : ℝ)) ^ 4 :=
      pow_le_pow_left₀ hL_pos.le hlogU2_lo 4
    calc M_BV U₂ 1
        ≤ C_BV * (U₂ : ℝ) / (Real.log (U₂ : ℝ)) ^ 4 := h1
      _ ≤ C_BV * (((N + 2 : ℕ) : ℝ) / ((e * b : ℕ) : ℝ)) /
            ((1 / 2 : ℝ) * Real.log (N : ℝ)) ^ 4 :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hU2_le hCBV)
            (by positivity) hlog_pow
      _ = (C_BV * ((N + 2 : ℕ) : ℝ)) /
            (((e : ℝ) * (b : ℝ)) * ((1 / 2 : ℝ) * Real.log (N : ℝ)) ^ 4) := by
          push_cast; ring
  have hmain := abs_regimeIOneVarLiouvilleModel_le_head_add_tail hC₂ hCBV
    hz3 hE1 hB1 (by omega : 1 ≤ N) hL_pos M_BV hM_nn hM_ap hhead_bv
  have h1logE_le : 1 + Real.log (E₀ : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    have hEN : (E₀ : ℝ) ≤ (N : ℝ) :=
      (hE_le.trans (Real.rpow_le_rpow_of_exponent_le hN1_r (by norm_num : (39 / 200 : ℝ) ≤ 1))).trans_eq
        (Real.rpow_one (N : ℝ))
    have := Real.log_le_log (Nat.cast_pos.mpr hE1) hEN
    linarith
  have hlogN_le_1logN2 : Real.log (N : ℝ) ≤ 1 + Real.log ((N + 2 : ℕ) : ℝ) := by
    have hle : (N : ℝ) ≤ ((N + 2 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_add_right N 2)
    have := Real.log_le_log hN_pos hle
    linarith
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  have hhead_dom :
      2 * C₂ * (6400 * (1 + Real.log (E₀ : ℝ))) *
          (6400 * (2 * C_BV * ((N + 2 : ℕ) : ℝ)) /
            (Real.log (z : ℝ) * ((1 / 2 : ℝ) * Real.log (N : ℝ)) ^ 4)) <
        (ε₀ / 2) * twinSieveScale C₂ N := by
    unfold twinSieveScale
    have hden_lo :
        (1 / 80 : ℝ) * (Real.log (N : ℝ)) ^ 5 ≤
          Real.log (z : ℝ) * ((1 / 2 : ℝ) * Real.log (N : ℝ)) ^ 4 := by
      calc (1 / 80 : ℝ) * (Real.log (N : ℝ)) ^ 5
          = ((1 / 5 : ℝ) * Real.log (N : ℝ)) * ((1 / 2 : ℝ) * Real.log (N : ℝ)) ^ 4 := by ring
        _ ≤ Real.log (z : ℝ) * ((1 / 2 : ℝ) * Real.log (N : ℝ)) ^ 4 :=
            mul_le_mul_of_nonneg_right hlogD_lo (by positivity)
    have hnum_le :
        (6400 * (1 + Real.log (E₀ : ℝ))) * (6400 * (2 * C_BV * ((N + 2 : ℕ) : ℝ))) ≤
          (327680000 * (C_BV + 1)) * (N : ℝ) * Real.log (N : ℝ) := by
      calc (6400 * (1 + Real.log (E₀ : ℝ))) * (6400 * (2 * C_BV * ((N + 2 : ℕ) : ℝ)))
          ≤ (6400 * (2 * Real.log (N : ℝ))) * (6400 * (2 * (C_BV + 1) * (2 * (N : ℝ)))) := by
            refine mul_le_mul
              (mul_le_mul_of_nonneg_left h1logE_le (by norm_num))
              (mul_le_mul_of_nonneg_left
                (mul_le_mul (by linarith) hN2_le_2N (Nat.cast_nonneg _) (by positivity))
                (by norm_num))
              (by positivity) (by positivity)
        _ = (327680000 * (C_BV + 1)) * (N : ℝ) * Real.log (N : ℝ) := by ring
    have hfrac_le :
        (6400 * (1 + Real.log (E₀ : ℝ))) *
            (6400 * (2 * C_BV * ((N + 2 : ℕ) : ℝ)) /
              (Real.log (z : ℝ) * ((1 / 2 : ℝ) * Real.log (N : ℝ)) ^ 4)) ≤
          (((30000000000 : ℝ) * (C_BV + 1)) / (Real.log (N : ℝ)) ^ 2) *
            ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) := by
      have hconst : (80 * 327680000 : ℝ) ≤ (30000000000 : ℝ) := by norm_num
      have hdiv_eq :
          ((327680000 * (C_BV + 1)) * (N : ℝ) * Real.log (N : ℝ)) /
            ((1 / 80 : ℝ) * (Real.log (N : ℝ)) ^ 5) =
          (((80 * 327680000) * (C_BV + 1)) / (Real.log (N : ℝ)) ^ 2) *
            ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) := by
        have hpow5 : (Real.log (N : ℝ)) ^ 5 =
            Real.log (N : ℝ) * (Real.log (N : ℝ)) ^ 2 * (Real.log (N : ℝ)) ^ 2 := by ring
        rw [hpow5]
        field_simp [hlogN_pos.ne']
      calc
        (6400 * (1 + Real.log (E₀ : ℝ))) *
            (6400 * (2 * C_BV * ((N + 2 : ℕ) : ℝ)) /
              (Real.log (z : ℝ) * ((1 / 2 : ℝ) * Real.log (N : ℝ)) ^ 4))
            = ((6400 * (1 + Real.log (E₀ : ℝ))) * (6400 * (2 * C_BV * ((N + 2 : ℕ) : ℝ)))) /
                (Real.log (z : ℝ) * ((1 / 2 : ℝ) * Real.log (N : ℝ)) ^ 4) := by ring
        _ ≤ ((327680000 * (C_BV + 1)) * (N : ℝ) * Real.log (N : ℝ)) /
              ((1 / 80 : ℝ) * (Real.log (N : ℝ)) ^ 5) :=
            div_le_div₀ (by positivity) hnum_le (by positivity) hden_lo
        _ = (((80 * 327680000) * (C_BV + 1)) / (Real.log (N : ℝ)) ^ 2) *
              ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) := hdiv_eq
        _ ≤ (((30000000000 : ℝ) * (C_BV + 1)) / (Real.log (N : ℝ)) ^ 2) *
              ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right hconst (by positivity)) (by positivity))
              (by positivity)
    calc
      2 * C₂ * (6400 * (1 + Real.log (E₀ : ℝ))) *
          (6400 * (2 * C_BV * ((N + 2 : ℕ) : ℝ)) /
            (Real.log (z : ℝ) * ((1 / 2 : ℝ) * Real.log (N : ℝ)) ^ 4))
          = (2 * C₂) * ((6400 * (1 + Real.log (E₀ : ℝ))) *
              (6400 * (2 * C_BV * ((N + 2 : ℕ) : ℝ)) /
                (Real.log (z : ℝ) * ((1 / 2 : ℝ) * Real.log (N : ℝ)) ^ 4))) := by ring
      _ ≤ (2 * C₂) * ((((30000000000 : ℝ) * (C_BV + 1)) / (Real.log (N : ℝ)) ^ 2) *
            ((N : ℝ) / (Real.log (N : ℝ)) ^ 2)) :=
          mul_le_mul_of_nonneg_left hfrac_le (by positivity)
      _ = (((30000000000 : ℝ) * (C_BV + 1)) / (Real.log (N : ℝ)) ^ 2) *
            (2 * C₂ * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) := by ring
      _ < (ε₀ / 2) * (2 * C₂ * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) :=
          mul_lt_mul_of_pos_right hhead_lt (by positivity)
  have htail_dom :
      2 * C₂ * (6400 * (1 + Real.log (E₀ : ℝ))) *
          ((((N + 2 : ℕ) : ℝ) / Real.log (z : ℝ)) *
            (4 * (1 + Real.log ((N + 2 : ℕ) : ℝ)) ^ 4 / (B_cut : ℝ))) <
        (ε₀ / 2) * twinSieveScale C₂ N := by
    unfold twinSieveScale
    set L₂ := 1 + Real.log ((N + 2 : ℕ) : ℝ)
    have hL2 : 1 ≤ L₂ :=
      le_add_of_nonneg_right (Real.log_nonneg (Nat.one_le_cast.mpr (by omega)))
    have h1logE_L2 : 1 + Real.log (E₀ : ℝ) ≤ 2 * L₂ := by
      dsimp [L₂]; linarith [h1logE_le, hlogN_le_1logN2]
    have hstep1 :
        ((N + 2 : ℕ) : ℝ) / Real.log (z : ℝ) ≤ 10 * (N : ℝ) / Real.log (N : ℝ) := by
      calc ((N + 2 : ℕ) : ℝ) / Real.log (z : ℝ)
          ≤ (2 * (N : ℝ)) / ((1 / 5 : ℝ) * Real.log (N : ℝ)) :=
            div_le_div₀ (by positivity) hN2_le_2N (by positivity) hlogD_lo
        _ = 10 * (N : ℝ) / Real.log (N : ℝ) := by ring
    have hstep2 :
        4 * L₂ ^ 4 / (B_cut : ℝ) ≤ 8 * L₂ ^ 4 / ((N + 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by
      calc 4 * L₂ ^ 4 / (B_cut : ℝ)
          ≤ 4 * L₂ ^ 4 / ((1 / 2 : ℝ) * ((N + 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hB_lo
        _ = 8 * L₂ ^ 4 / ((N + 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by ring
    have hstep3 :
        (1 : ℝ) / Real.log (N : ℝ) ≤ L₂ ^ 2 / (Real.log (N : ℝ)) ^ 2 := by
      rw [div_le_div_iff₀ hlogN_pos (by positivity)]
      have hln_le_sq : Real.log (N : ℝ) ≤ L₂ ^ 2 := by
        calc Real.log (N : ℝ) ≤ 1 * L₂ := by linarith only [hlogN_le_1logN2]
          _ ≤ L₂ * L₂ := mul_le_mul_of_nonneg_right hL2 (by linarith only [hL2])
          _ = L₂ ^ 2 := by ring
      calc 1 * (Real.log (N : ℝ)) ^ 2
          = Real.log (N : ℝ) * Real.log (N : ℝ) := by ring
        _ ≤ L₂ ^ 2 * Real.log (N : ℝ) :=
            mul_le_mul_of_nonneg_right hln_le_sq hlogN_pos.le
    have hfrac_tail :
        (6400 * (1 + Real.log (E₀ : ℝ))) *
            ((((N + 2 : ℕ) : ℝ) / Real.log (z : ℝ)) * (4 * L₂ ^ 4 / (B_cut : ℝ))) ≤
          ((2000000 : ℝ) * (L₂ ^ (7 : ℕ) / ((N + 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ))) *
            ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) := by
      have hc : (1024000 : ℝ) ≤ (2000000 : ℝ) := by norm_num
      calc
        (6400 * (1 + Real.log (E₀ : ℝ))) *
            ((((N + 2 : ℕ) : ℝ) / Real.log (z : ℝ)) * (4 * L₂ ^ 4 / (B_cut : ℝ)))
            ≤ (6400 * (2 * L₂)) *
                ((10 * (N : ℝ) / Real.log (N : ℝ)) *
                  (8 * L₂ ^ 4 / ((N + 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ))) := by
              refine mul_le_mul
                (mul_le_mul_of_nonneg_left h1logE_L2 (by norm_num))
                (mul_le_mul hstep1 hstep2 (by positivity) (by positivity))
                (by positivity) (by positivity)
        _ = (1024000 * (L₂ ^ 5 / ((N + 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) * (N : ℝ)) *
              ((1 : ℝ) / Real.log (N : ℝ)) := by ring
        _ ≤ (1024000 * (L₂ ^ 5 / ((N + 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) * (N : ℝ)) *
              (L₂ ^ 2 / (Real.log (N : ℝ)) ^ 2) :=
              mul_le_mul_of_nonneg_left hstep3 (by positivity)
        _ = (1024000 * (L₂ ^ (7 : ℕ) / ((N + 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ))) *
              ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) := by ring
        _ ≤ ((2000000 : ℝ) * (L₂ ^ (7 : ℕ) / ((N + 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ))) *
              ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hc (by positivity)) (by positivity)
    calc
      2 * C₂ * (6400 * (1 + Real.log (E₀ : ℝ))) *
          ((((N + 2 : ℕ) : ℝ) / Real.log (z : ℝ)) * (4 * L₂ ^ 4 / (B_cut : ℝ)))
          = (2 * C₂) * ((6400 * (1 + Real.log (E₀ : ℝ))) *
              ((((N + 2 : ℕ) : ℝ) / Real.log (z : ℝ)) * (4 * L₂ ^ 4 / (B_cut : ℝ)))) := by ring
      _ ≤ (2 * C₂) * (((2000000 : ℝ) * (L₂ ^ (7 : ℕ) / ((N + 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ))) *
            ((N : ℝ) / (Real.log (N : ℝ)) ^ 2)) :=
          mul_le_mul_of_nonneg_left hfrac_tail (by positivity)
      _ = ((2000000 : ℝ) * (L₂ ^ (7 : ℕ) / ((N + 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ))) *
            (2 * C₂ * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) := by ring
      _ < (ε₀ / 2) * (2 * C₂ * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) :=
          mul_lt_mul_of_pos_right htail_lt (by positivity)
  linarith only [hmain, hhead_dom, htail_dom]

/-- Per-`N` eventual quarter-rough surplus implication at `(39/200, 197/1000, 197/1000, 27/100)`,
shared by both `∀ᶠ N` quantitative `twinPrimesInWindow` lower bounds and `∃ᶠ N` `TwinPrimeConjecture`
master reductions. -/
theorem eventually_unified39_200_R3Zero_quarterRough_surplus_core
    {C₂ C_BV C_ms θ_switch ε ε_P : ℝ} (J : ℕ)
    (hC₂ : 0 < C₂) (hCBV : 0 ≤ C_BV) (hCms : 0 ≤ C_ms)
    (hθ : 54 / 100 ≤ θ_switch - ε) (hθ_hi : θ_switch ≤ 545 / 1000)
    (hε_pos : 0 < ε) (hε_hi : ε ≤ 1 / 1000)
    (hεP_nn : 0 ≤ ε_P) (hεP_hi : ε_P ≤ 1 / 5000)
    (M_BV : ℕ → ℕ → ℝ)
    (hM_nn : ∀ X d : ℕ, 0 ≤ M_BV X d)
    (hM_ap : ∀ X A d r : ℕ, 1 ≤ d →
      ∀ K ∈ Finset.Ioc A X,
        |∑ k ∈ apIoc A K d r, (liouvilleSign k : ℝ)| ≤ M_BV X d)
    (hbv49 : ∀ᶠ X : ℕ in Filter.atTop,
      (∑ d ∈ (Finset.Icc 1 X).filter (fun d : ℕ => (d : ℝ) ≤ (X : ℝ) ^ (49 / 100 : ℝ)), M_BV X d) ≤
        C_BV * (X : ℝ) / (Real.log (X : ℝ)) ^ 4)
    (D_switch : ℕ → ℕ) (lamPlus : ℕ → ℕ → ℝ)
    (E_disc E_switch_main : ℕ → ℝ) (E_box_conv : ℕ → ℕ → ℝ) :
    ∀ᶠ N : ℕ in Filter.atTop,
      ((N : ℝ) ^ (θ_switch - ε) ≤ (D_switch N : ℝ) ∧
      (D_switch N : ℝ) ≤ (N : ℝ) ^ θ_switch ∧
      IsOddSplitWellFactorable J (D_switch N : ℝ) (lamPlus N) ∧
      (∀ n : ℕ, 1 ≤ n →
        0 ≤ ∑ d ∈ Finset.Icc 1 (D_switch N), if d ∣ n then lamPlus N d else 0) ∧
      (∀ p : ℕ, Nat.Prime p → ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ < p →
        1 ≤ ∑ d ∈ Finset.Icc 1 (D_switch N), if d ∣ p then lamPlus N d else 0) ∧
      ((pascadiBuchstabDensity (27 / 100) - 18 * ε_P - 4 * ε) * twinSieveScale C₂ N - E_disc N) ≤
        ((siftedTwinCandidates ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N).card : ℝ) ∧
      (∑ d ∈ Finset.Icc 1 (D_switch N),
        lamPlus N d *
          ∑ b ∈ triprimeTopBandBoxes ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
              ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N,
            triprimeShortPrimeMainTerm ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N b d) ≤
        (2 / (θ_switch - ε)) *
          (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) *
          twinSieveScale C₂ N + E_switch_main N ∧
      (∀ b ∈ triprimeTopBandBoxes ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N,
        ∀ α β : ℕ → ℝ,
          IsOddBoundedConvolution
            (topBandMaynardSplitQ₁ ε N b)
            (topBandMaynardSplitQ₂ θ_switch ε N b) α β →
          |∑ d ∈ Finset.Icc 1 ⌊(N : ℝ) ^ θ_switch⌋₊,
            (∑ mn ∈ d.divisorsAntidiagonal, α mn.1 * β mn.2) *
              triprimeShortPrimeDiscrepancy ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N b d| ≤
            E_box_conv N b) ∧
      weightedLongInnerTwoPointSqSum39_200 ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (39 / 200) N) N ≤
        C_ms * (N : ℝ) / (1 + Real.log (N : ℝ)) ^ 21 ∧
      (crossingCollarRoughPartSlice 0 ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (39 / 200) N)
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N +
        crossingCollarRoughPartSlice 1 ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (39 / 200) N)
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N +
        crossingCollarRoughPartSlice 2 ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (39 / 200) N)
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N +
        E_disc N +
        2 * (E_switch_main N +
          (J : ℝ) * ∑ b ∈ triprimeTopBandBoxes ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
              ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N, E_box_conv N b)) ≤
        (1 / 500 : ℝ) * twinSieveScale C₂ N) →
      (1 / 1000 : ℝ) * twinSieveScale C₂ N ≤
        ((siftedTwinCandidates ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N).card : ℝ) -
        2 * ((siftedTriprimeShifts ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N).card : ℝ) -
        ((∑ p ∈ siftedTwinCandidates ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N, liouvilleSign (p + 2) : ℤ) : ℝ) := by
  let Dfn : ℕ → ℕ := fun N => ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
  have hr27 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (27 / 100 : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 27 / 100)).comp tendsto_natCast_atTop_atTop
  have hev_D2 : ∀ᶠ N : ℕ in Filter.atTop, 2 ≤ Dfn N :=
    (hr27.eventually_ge_atTop 2).mono fun _ h => Nat.le_floor h
  have hev_split := eventually_triprimeTopBandBoxes_explicit_split_maynardII
    (by linarith : 54 / 100 ≤ θ_switch) hθ_hi hε_pos hε_hi
  have hev_pp := oddRoughNonPrimeVonMangoldtSum_eventually_lt_twinSieveScale
    (C₂ := C₂) (ε := (1 / 8000 : ℝ)) hC₂ (by norm_num) Dfn Dfn (hev_D2.mono fun _ h => by omega)
  have hev_typeI := vaughanTypeIOddSmoothSum_39_200_eventually_lt_of_level49_100_liouville_bv
    (C₂ := C₂) (C_BV := C_BV) (ε₀ := (1 / 8000 : ℝ))
    hC₂ hCBV (by norm_num) M_BV hM_nn hM_ap hbv49
  have hev_tri_unc := eventually_triprimeShortPrimeUncovered_card_lt
    (C₂ := C₂) (ε₀ := (1 / 8000 : ℝ)) hC₂ (by norm_num)
  have hev_tri_sub := eventually_triprimeSubTopBoxes_triples_card_lt
    (C₂ := C₂) (ε₀ := (1 / 8000 : ℝ)) hC₂ (by norm_num) Dfn Dfn
  have hev_m1 := eventually_crossingCollarMOnePrimeSum_39_200_lt
    (C₂ := C₂) (ε₀ := (1 / 4000 : ℝ)) hC₂ (by norm_num)
  have hev_np := eventually_abs_crossingCollarNonPrimeVonMangoldtSum_39_200_lt
    (C₂ := C₂) (ε₀ := (1 / 4000 : ℝ)) hC₂ (by norm_num)
  have hev_slices := eventually_39_200_shiftedPrimeSum_eq_R0_add_R1_add_R2
  have hCd : (0 : ℝ) ≤ (2 : ℝ) ^ 19 := pow_nonneg zero_le_two 19
  have hCl : (0 : ℝ) ≤ 3 * (3 : ℝ) ^ 18 :=
    mul_nonneg zero_le_three (pow_nonneg zero_le_three 18)
  have hCunc : (0 : ℝ) ≤ 4 * (3 : ℝ) ^ 18 :=
    mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (pow_nonneg zero_le_three 18)
  have hbox_mass_zero : ∀ᶠ N : ℕ in Filter.atTop,
      (∑ b ∈ fineBoxes39_200 N,
        ((concreteU₂ N b - 0 : ℕ) : ℝ) * ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) ≤
        ((2 : ℝ) ^ 19 * 1) * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ (1 + 2 * 9) := by
    filter_upwards [Filter.eventually_ge_atTop 1, eventually_fineBoxes39_200_mass,
      eventually_fineBoxes39_200_fine] with N hN1 hmassN hfineN
    have h1log_nn : 0 ≤ 1 + Real.log (N : ℝ) :=
      add_nonneg zero_le_one (Real.log_nonneg (Nat.one_le_cast.mpr hN1))
    calc
      (∑ b ∈ fineBoxes39_200 N,
        ((concreteU₂ N b - 0 : ℕ) : ℝ) * ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ))
          ≤ ∑ b ∈ fineBoxes39_200 N, ((2 : ℝ) ^ 19 * (1 + Real.log (N : ℝ)) ^ (2 * 9)) *
              (((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
                ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) := by
            refine Finset.sum_le_sum fun b hb => ?_
            rcases hfineN b hb with ⟨_, _, _, _, _, _, _, _, _, _, hdy, _⟩
            simp only [Nat.sub_zero]
            calc (concreteU₂ N b : ℝ) * ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)
                ≤ ((2 : ℝ) ^ 19 * (1 + Real.log (N : ℝ)) ^ (2 * 9) *
                    ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ)) *
                    ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) :=
                  mul_le_mul_of_nonneg_right hdy (Nat.cast_nonneg _)
              _ = ((2 : ℝ) ^ 19 * (1 + Real.log (N : ℝ)) ^ (2 * 9)) *
                    (((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
                      ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) := by ring
      _ = ((2 : ℝ) ^ 19 * (1 + Real.log (N : ℝ)) ^ (2 * 9)) *
            ∑ b ∈ fineBoxes39_200 N,
              ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
                ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ ((2 : ℝ) ^ 19 * (1 + Real.log (N : ℝ)) ^ (2 * 9)) *
            ((1 : ℝ) * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 1) :=
          mul_le_mul_of_nonneg_left hmassN (mul_nonneg hCd (pow_nonneg h1log_nn _))
      _ = ((2 : ℝ) ^ 19 * 1) * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ (1 + 2 * 9) := by
          rw [pow_add]; ring
  have hbox_u_zero : ∀ᶠ N : ℕ in Filter.atTop,
      ∀ b ∈ fineBoxes39_200 N,
        concreteU₂ N b ≤ N ∧
        (1 / 4 : ℝ) * (N : ℝ) ^ (197 / 1000 : ℝ) ≤ (concreteU₂ N b : ℝ) ∧
        (concreteU₂ N b : ℝ) ≤ (1 : ℝ) * ((concreteU₂ N b - 0 : ℕ) : ℝ) :=
    eventually_fineBoxes39_200_fine.mono fun _ hfine b hb => by
      rcases hfine b hb with ⟨_, _, hUleN, hUlo, _, _, _, _, _, _, _, _⟩
      exact ⟨hUleN, hUlo, by simp⟩
  have hbox_fine_strip : ∀ᶠ N : ℕ in Filter.atTop,
      ∀ b ∈ fineBoxes39_200 N,
        1 ≤ concreteU₁ N b ∧ concreteU₁ N b ≤ concreteU₂ N b ∧ concreteU₂ N b ≤ N ∧
        1 ≤ concreteV₁ N b ∧ 2 ≤ concreteV₂ N b ∧ concreteV₁ N b ≤ concreteV₂ N b ∧
        concreteV₂ N b ≤ N ∧ 2 ≤ (concreteU₁ N b + 1) * (concreteV₁ N b + 1) ∧
        R_scale (39 / 200) N ≤ concreteV₂ N b - concreteV₁ N b ∧
        (concreteU₂ N b : ℝ) ≤
          (2 : ℝ) ^ 19 * (1 + Real.log (N : ℝ)) ^ (2 * 9) *
            ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) ∧
        Real.log (((concreteU₂ N b * concreteV₂ N b : ℕ) : ℝ) /
            (((concreteU₁ N b + 1) * (concreteV₁ N b + 1) : ℕ) : ℝ)) /
          (Real.log (((concreteU₁ N b + 1) * (concreteV₁ N b + 1) : ℕ) : ℝ)) ^ 2 ≤
          (3 * (3 : ℝ) ^ 18) / (1 + Real.log (N : ℝ)) ^ (1 + 9 + 7) :=
    eventually_fineBoxes39_200_fine.mono fun _ hfine b hb => by
      rcases hfine b hb with ⟨h1, h2, h3, _, h4, h5, h6, h7, h8, h9, h10, h11⟩
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  have hU₀_geom : ∀ᶠ N : ℕ in Filter.atTop,
      1 ≤ cutoff39_200 N ∧ cutoff39_200 N ≤ N ∧ 1 ≤ cutoff39_200 N ∧
        (1 / 4 : ℝ) * (N : ℝ) ^ (197 / 1000 : ℝ) ≤ (cutoff39_200 N : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 2, eventually_cutoff39_200_UV₀]
      with N hN2 ⟨h1, hUD, hV1, _, _, hlo⟩
    have hDN : Dfn N ≤ N := by
      dsimp [Dfn]
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr (by omega : 1 ≤ N)
      exact Nat.floor_le_of_le
        ((Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)).trans_eq (Real.rpow_one _))
    exact ⟨h1, hUD.trans hDN, hV1, hlo⟩
  have hev_diag := unnormalizedVaughan_diagonal_eventually_lt_twinSieveScale
    hC₂ (mul_nonneg hCd zero_le_one) zero_le_one (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num : (0 : ℝ) ≤ 39 / 200) (by norm_num : (39 / 200 : ℝ) < 197 / 1000)
    (by norm_num : (0 : ℝ) < 1 / 4000)
    (1 + 2 * 9) fineBoxes39_200 (fun _ _ => 0) concreteU₂ concreteV₁ concreteV₂
    hbox_mass_zero hbox_u_zero
  have hev_logDisc := vaughanTypeIILogDiscSum_eventually_lt_twinSieveScale
    hC₂ zero_le_one hCd hCl (by norm_num : (0 : ℝ) ≤ 39 / 200) (by norm_num : (39 / 200 : ℝ) ≤ 1)
    (by norm_num : (0 : ℝ) < 1 / 8000)
    1 9 Dfn cutoff39_200 cutoff39_200 fineBoxes39_200
    concreteU₁ concreteU₂ concreteV₁ concreteV₂ eventually_fineBoxes39_200_mass hbox_fine_strip
  have hev_unc := vaughanTypeIIUncoveredSum_eventually_lt_twinSieveScale
    hC₂ hCunc (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num : (0 : ℝ) ≤ 39 / 200) (by norm_num : (39 / 200 : ℝ) < 197 / 1000)
    (by norm_num : (39 / 200 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) < 1 / 8000)
    Dfn Dfn cutoff39_200 cutoff39_200 fineBoxes39_200
    concreteU₁ concreteU₂ concreteV₁ concreteV₂ concreteW₁ concreteW₂
    hU₀_geom eventually_fineBoxes39_200_cover
  have hev_wdisp := eventually_39_200_typeIIBoxSum_le_of_weightedTwoPointSq
  have hev_wbud := eventually_weightedTwoPointBudget_lt
    (C₂ := C₂) (C_avg := C_ms) (ε₀ := (1 / 4000 : ℝ)) hC₂ hCms (by norm_num)
  have hnet_pos : (5 / 1000 : ℝ) <
      (pascadiBuchstabDensity (27 / 100) - 18 * ε_P - 4 * ε) -
        (4 / (θ_switch - ε)) *
          (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) :=
    (pascadiQuarterRoughNetBudget_with_epsRetreat_gt_pos hθ hε_pos hε_hi hεP_nn hεP_hi).2
  have hev_all :=
    (Filter.eventually_ge_atTop 2).and
    (hev_split.and
    (hev_D2.and
    (eventually_cutoff39_200_UV₀.and
    (eventually_fineBoxes39_200_tiling.and
    (hev_pp.and
    (hev_typeI.and
    (hev_tri_unc.and
    (hev_tri_sub.and
    (hev_m1.and
    (hev_np.and
    (hev_slices.and
    (hev_diag.and
    (hev_logDisc.and
    (hev_unc.and
    (hev_wdisp.and hev_wbud)))))))))))))))
  refine hev_all.mono ?_
  intro N ⟨hN2, hsplitN, hD2_N, ⟨hU₀1, hU₀D, hV₀1, _⟩, ⟨hbox_sub, hbox_disj⟩,
    hpp_lt, htypeI_lt, htri_unc_lt, htri_sub_lt, ⟨_, hm1_lt⟩, hnp_lt, ⟨_, hslice_eq⟩,
    hdiag_lt_raw, hlog_lt, hunc_lt, hwdisp_le, hwbud_lt⟩
  rintro ⟨hDs_lo, hDs_hi, hwf_split, hlam_nn, hlam_pr, hcand_hi, hsw_main, hbfi, hw2sq, hbud⟩
  have hdiag_lt :
      (∑ b ∈ fineBoxes39_200 N,
        4 * Real.sqrt ((R_scale (39 / 200) N : ℕ) : ℝ) *
          ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) *
          Real.sqrt ((concreteU₂ N b : ℝ) * (1 + Real.log (concreteU₂ N b : ℝ)) ^ 3)) <
        (1 / 4000 : ℝ) * twinSieveScale C₂ N := by
    simpa using hdiag_lt_raw
  have hN1_r : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hDs_ge1_r : (1 : ℝ) ≤ (D_switch N : ℝ) :=
    (Real.one_le_rpow hN1_r (by linarith : 0 ≤ θ_switch - ε)).trans hDs_lo
  have hDs1 : 1 ≤ D_switch N := Nat.one_le_cast.mp hDs_ge1_r
  have hDs_le_fl : D_switch N ≤ ⌊(N : ℝ) ^ θ_switch⌋₊ := Nat.le_floor hDs_hi
  have hwf_lift : IsOddSplitWellFactorable J ((N : ℝ) ^ θ_switch) (lamPlus N) :=
    hwf_split.mono hDs_ge1_r hDs_hi
  have hrem_eq :
      (∑ d ∈ Finset.Icc 1 (D_switch N),
        lamPlus N d *
          ∑ b ∈ triprimeTopBandBoxes (Dfn N) (Dfn N) N,
            triprimeShortPrimeDiscrepancy (Dfn N) N b d) =
      (∑ d ∈ Finset.Icc 1 ⌊(N : ℝ) ^ θ_switch⌋₊,
        lamPlus N d *
          ∑ b ∈ triprimeTopBandBoxes (Dfn N) (Dfn N) N,
            triprimeShortPrimeDiscrepancy (Dfn N) N b d) := by
    refine Finset.sum_subset
      (Finset.Icc_subset_Icc_right hDs_le_fl) fun d hd hnot => ?_
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hgt_nat : D_switch N < d := by
      by_contra hle
      exact hnot (Finset.mem_Icc.mpr ⟨hd1, not_lt.mp hle⟩)
    have hzero : lamPlus N d = 0 :=
      hwf_split.support_or_even_zero d (Or.inr (Or.inl (Nat.cast_lt.mpr hgt_nat)))
    rw [hzero, zero_mul]
  let E_rem_sum : ℝ :=
    ∑ b ∈ triprimeTopBandBoxes (Dfn N) (Dfn N) N, E_box_conv N b
  have hrem_hi :
      (∑ d ∈ Finset.Icc 1 (D_switch N),
        lamPlus N d *
          ∑ b ∈ triprimeTopBandBoxes (Dfn N) (Dfn N) N,
            triprimeShortPrimeDiscrepancy (Dfn N) N b d) ≤
        (J : ℝ) * E_rem_sum := by
    rw [hrem_eq]
    refine (le_abs_self _).trans ?_
    refine abs_topBandDiscrepancy_le_of_isOddSplitWellFactorable hwf_lift
      (triprimeTopBandBoxes (Dfn N) (Dfn N) N)
      (triprimeShortPrimeDiscrepancy (Dfn N) N)
      (topBandMaynardSplitQ₁ ε N) (topBandMaynardSplitQ₂ θ_switch ε N)
      (E_box_conv N) ?_ ?_
    · intro b hb
      rcases hsplitN b hb with ⟨h1, h2, hprod, _, _, _⟩
      exact ⟨h1, h2, hprod⟩
    · intro b hb α β hconv
      exact hbfi b hb α β hconv
  have hT_dec := siftedTriprimeShifts_card_le_topBandMain_add_discrepancy
    (z := Dfn N) (D := Dfn N) (N := N) (by omega : 1 ≤ Dfn N) hDs1 (lamPlus N) hlam_nn hlam_pr
  have hT_hi :
      ((siftedTriprimeShifts (Dfn N) (Dfn N) N).card : ℝ) ≤
        (1 / 4000 : ℝ) * twinSieveScale C₂ N +
          (2 / (θ_switch - ε)) *
            (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) *
            twinSieveScale C₂ N +
          E_switch_main N + (J : ℝ) * E_rem_sum := by
    dsimp [Dfn, E_rem_sum] at htri_unc_lt htri_sub_lt hsw_main hrem_hi hT_dec ⊢
    linarith only [hT_dec, htri_unc_lt, htri_sub_lt, hsw_main, hrem_hi]
  have htypeII_box_hi :
      vaughanTypeIISmoothBoxFiberSum (Dfn N) (R_scale (39 / 200) N)
        (cutoff39_200 N) (cutoff39_200 N) (fineBoxes39_200 N)
        (concreteU₁ N) (concreteU₂ N) (concreteV₁ N) (concreteV₂ N) ≤
        (1 / 2000 : ℝ) * twinSieveScale C₂ N := by
    have hL_nn : (0 : ℝ) ≤ 1 + Real.log (N : ℝ) :=
      add_nonneg zero_le_one (Real.log_nonneg hN1_r)
    have hCms_nn : (0 : ℝ) ≤ C_ms * (N : ℝ) / (1 + Real.log (N : ℝ)) ^ 21 := by positivity
    have hN_div_nn : (0 : ℝ) ≤ (N : ℝ) / (1 + Real.log (N : ℝ)) ^ 21 := by positivity
    have hmono_w :
        4 * Real.sqrt (N : ℝ) * Real.sqrt (Real.sqrt (N : ℝ)) *
            (1 + Real.log (N : ℝ)) ^ 3 *
            Real.sqrt (Real.sqrt
              (2 * weightedLongInnerTwoPointSqSum39_200 (Dfn N) (R_scale (39 / 200) N) N +
                (N : ℝ) / (1 + Real.log (N : ℝ)) ^ 21)) ≤
        4 * Real.sqrt (N : ℝ) * Real.sqrt (Real.sqrt (N : ℝ)) *
            (1 + Real.log (N : ℝ)) ^ 3 *
            Real.sqrt (Real.sqrt
              (4 * (C_ms * (N : ℝ) / (1 + Real.log (N : ℝ)) ^ 21) +
                2 * (N : ℝ) / (1 + Real.log (N : ℝ)) ^ 21)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine Real.sqrt_le_sqrt (Real.sqrt_le_sqrt ?_)
      dsimp [Dfn] at hw2sq ⊢
      have : 2 * (N : ℝ) / (1 + Real.log (N : ℝ)) ^ 21 =
          (N : ℝ) / (1 + Real.log (N : ℝ)) ^ 21 + (N : ℝ) / (1 + Real.log (N : ℝ)) ^ 21 := by ring
      linarith only [hw2sq, hCms_nn, hN_div_nn, this]
    have h1 := (le_abs_self _).trans hwdisp_le
    dsimp [Dfn] at h1 hmono_w hdiag_lt hwbud_lt ⊢
    linarith only [h1, hmono_w, hdiag_lt, hwbud_lt]
  have hexact := sum_siftedTwinCandidates_liouville_exact_vaughan_hyperbola
    (Dfn N) (R_scale (39 / 200) N) (cutoff39_200 N) (cutoff39_200 N) (Dfn N) N
    hD2_N hU₀1 hU₀D hV₀1 (fineBoxes39_200 N)
    (concreteU₁ N) (concreteU₂ N) (concreteV₁ N) (concreteV₂ N) hbox_sub hbox_disj
  have hcollar := oddRegimeIIVonMangoldtSum_eq_crossingCollarRegimeIISum
    (Dfn N) (Dfn N) N (one_le_R_scale (39 / 200) N)
  have hregII_split := crossingCollarRegimeIISum_eq_shiftedPrimes_add_mOne_add_nonPrime
    (Dfn N) N (one_le_R_scale (39 / 200) N) (by omega : 1 ≤ Dfn N)
  have hregII_hi :
      crossingCollarRegimeIISum (Dfn N) (R_scale (39 / 200) N) (Dfn N) N +
        E_disc N + 2 * (E_switch_main N + (J : ℝ) * E_rem_sum) ≤
      (5 / 2000 : ℝ) * twinSieveScale C₂ N := by
    rw [hregII_split]
    dsimp [Dfn, E_rem_sum] at hslice_eq hm1_lt hnp_lt hbud ⊢
    rw [hslice_eq]
    have hnp_hi := (le_abs_self _).trans hnp_lt.le
    linarith only [hbud, hm1_lt, hnp_hi]
  have htypeI_hi : vaughanTypeIOddSmoothSum (Dfn N) (R_scale (39 / 200) N)
      (cutoff39_200 N) (cutoff39_200 N) (Dfn N) N ≤ (1 / 8000 : ℝ) * twinSieveScale C₂ N :=
    (le_abs_self _).trans htypeI_lt.le
  have hlog_hi := (le_abs_self _).trans hlog_lt.le
  have hunc_hi := (le_abs_self _).trans hunc_lt.le
  have hpp_lo := (abs_lt.mp hpp_lt).1
  have hcast_sum :
      ((∑ p ∈ siftedTwinCandidates (Dfn N) (Dfn N) N, liouvilleSign (p + 2) : ℤ) : ℝ) =
        ∑ p ∈ siftedTwinCandidates (Dfn N) (Dfn N) N, (liouvilleSign (p + 2) : ℝ) := by
    push_cast; rfl
  have hliouv_upper :
      ((∑ p ∈ siftedTwinCandidates (Dfn N) (Dfn N) N, liouvilleSign (p + 2) : ℤ) : ℝ) +
          E_disc N + 2 * (E_switch_main N + (J : ℝ) * E_rem_sum) ≤
        (7 / 2000 : ℝ) * twinSieveScale C₂ N := by
    rw [hcast_sum, hexact, hcollar]
    dsimp [Dfn] at htypeI_hi htypeII_box_hi hlog_hi hunc_hi hpp_lo hregII_hi ⊢
    linarith only [htypeI_hi, htypeII_box_hi, hlog_hi, hunc_hi, hpp_lo, hregII_hi]
  have hW_nn : 0 ≤ twinSieveScale C₂ N := by
    unfold twinSieveScale
    exact div_nonneg (by positivity) (sq_nonneg _)
  have h2T : 2 * ((siftedTriprimeShifts (Dfn N) (Dfn N) N).card : ℝ) ≤
      (1 / 2000 : ℝ) * twinSieveScale C₂ N +
        (4 / (θ_switch - ε)) *
          (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) *
          twinSieveScale C₂ N +
        2 * (E_switch_main N + (J : ℝ) * E_rem_sum) := by
    have hrew :
        2 * ((2 / (θ_switch - ε)) *
          (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) *
          twinSieveScale C₂ N) =
        (4 / (θ_switch - ε)) *
          (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) *
          twinSieveScale C₂ N := by ring
    dsimp [Dfn] at hT_hi ⊢
    linarith only [hT_hi, hrew]
  have hmargin_W : (5 / 1000 : ℝ) * twinSieveScale C₂ N ≤
      ((pascadiBuchstabDensity (27 / 100) - 18 * ε_P - 4 * ε) -
        (4 / (θ_switch - ε)) *
          (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100))) *
        twinSieveScale C₂ N :=
    mul_le_mul_of_nonneg_right hnet_pos.le hW_nn
  dsimp [Dfn] at hcand_hi h2T hliouv_upper ⊢
  linarith only [hcand_hi, h2T, hliouv_upper, hmargin_W]

/-- **Unified `θ_E = 39/200` (`R₃ = 0`) Core Master Reduction With Explicit `18 * ε_P` Pascadi
Retreat Allocation**:
Assembles the complete `θ_E = 39/200`, `θ_{U₀} = θ_{V₀} = 197/1000`, `β = 27/100` hyperbola
architecture (`fineBoxes39_200 N`, Type-I sub-BV level `X^{49/100}`, `R₃ = 0` identically, and
net main-term budget `(pascadiBuchstabDensity (27 / 100) - 18 * ε_P - 4 * ε) * W > (5 / 1000) * W`
after `4 / (θ_switch - ε)` triprime switching) on a **single `∃ᶠ N : ℕ in Filter.atTop`
subsequence**, reducing `TwinPrimeConjecture` to `R₀ + R₁ + R₂` (`R₃` completely eliminated). -/
theorem twinPrimeConjecture_of_unified39_200_R3Zero_with_epsPRetreat_core
    {C₂ C_BV C_ms θ_switch ε ε_P : ℝ} (J : ℕ)
    (hC₂ : 0 < C₂) (hCBV : 0 ≤ C_BV) (hCms : 0 ≤ C_ms)
    (hθ : 54 / 100 ≤ θ_switch - ε) (hθ_hi : θ_switch ≤ 545 / 1000)
    (hε_pos : 0 < ε) (hε_hi : ε ≤ 1 / 1000)
    (hεP_nn : 0 ≤ ε_P) (hεP_hi : ε_P ≤ 1 / 5000)
    (M_BV : ℕ → ℕ → ℝ)
    (hM_nn : ∀ X d : ℕ, 0 ≤ M_BV X d)
    (hM_ap : ∀ X A d r : ℕ, 1 ≤ d →
      ∀ K ∈ Finset.Ioc A X,
        |∑ k ∈ apIoc A K d r, (liouvilleSign k : ℝ)| ≤ M_BV X d)
    (hbv49 : ∀ᶠ X : ℕ in Filter.atTop,
      (∑ d ∈ (Finset.Icc 1 X).filter (fun d : ℕ => (d : ℝ) ≤ (X : ℝ) ^ (49 / 100 : ℝ)), M_BV X d) ≤
        C_BV * (X : ℝ) / (Real.log (X : ℝ)) ^ 4)
    (D_switch : ℕ → ℕ) (lamPlus : ℕ → ℕ → ℝ)
    (E_disc E_switch_main : ℕ → ℝ) (E_box_conv : ℕ → ℕ → ℝ)
    (hfreq : ∃ᶠ N : ℕ in Filter.atTop,
      (N : ℝ) ^ (θ_switch - ε) ≤ (D_switch N : ℝ) ∧
      (D_switch N : ℝ) ≤ (N : ℝ) ^ θ_switch ∧
      IsOddSplitWellFactorable J (D_switch N : ℝ) (lamPlus N) ∧
      (∀ n : ℕ, 1 ≤ n →
        0 ≤ ∑ d ∈ Finset.Icc 1 (D_switch N), if d ∣ n then lamPlus N d else 0) ∧
      (∀ p : ℕ, Nat.Prime p → ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ < p →
        1 ≤ ∑ d ∈ Finset.Icc 1 (D_switch N), if d ∣ p then lamPlus N d else 0) ∧
      ((pascadiBuchstabDensity (27 / 100) - 18 * ε_P - 4 * ε) * twinSieveScale C₂ N - E_disc N) ≤
        ((siftedTwinCandidates ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N).card : ℝ) ∧
      (∑ d ∈ Finset.Icc 1 (D_switch N),
        lamPlus N d *
          ∑ b ∈ triprimeTopBandBoxes ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
              ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N,
            triprimeShortPrimeMainTerm ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N b d) ≤
        (2 / (θ_switch - ε)) *
          (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) *
          twinSieveScale C₂ N + E_switch_main N ∧
      (∀ b ∈ triprimeTopBandBoxes ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N,
        ∀ α β : ℕ → ℝ,
          IsOddBoundedConvolution
            (topBandMaynardSplitQ₁ ε N b)
            (topBandMaynardSplitQ₂ θ_switch ε N b) α β →
          |∑ d ∈ Finset.Icc 1 ⌊(N : ℝ) ^ θ_switch⌋₊,
            (∑ mn ∈ d.divisorsAntidiagonal, α mn.1 * β mn.2) *
              triprimeShortPrimeDiscrepancy ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N b d| ≤
            E_box_conv N b) ∧
      weightedLongInnerTwoPointSqSum39_200 ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (39 / 200) N) N ≤
        C_ms * (N : ℝ) / (1 + Real.log (N : ℝ)) ^ 21 ∧
      (crossingCollarRoughPartSlice 0 ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (39 / 200) N)
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N +
        crossingCollarRoughPartSlice 1 ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (39 / 200) N)
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N +
        crossingCollarRoughPartSlice 2 ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (39 / 200) N)
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N +
        E_disc N +
        2 * (E_switch_main N +
          (J : ℝ) * ∑ b ∈ triprimeTopBandBoxes ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
              ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N, E_box_conv N b)) ≤
        (1 / 500 : ℝ) * twinSieveScale C₂ N) :
    TwinPrimeConjecture := by
  refine twinPrimeConjecture_of_macroScale_quarterRough_liouville
    (β := 27 / 100) (c₀ := 1 / 1000) (C₂ := C₂)
    (by norm_num) (by norm_num) hC₂ ?_
  have hev := eventually_unified39_200_R3Zero_quarterRough_surplus_core
    J hC₂ hCBV hCms hθ hθ_hi hε_pos hε_hi hεP_nn hεP_hi
    M_BV hM_nn hM_ap hbv49 D_switch lamPlus E_disc E_switch_main E_box_conv
  exact (hfreq.and_eventually hev).mono fun _ ⟨hN, himp⟩ => himp hN

/-- **End-to-End Unified `θ_E = 39/200` (`R₃ = 0`) Un-Centered Bilinear `(M, r)` Master Theorem
With Explicit `18 * ε_P` Pascadi Retreat Allocation**:
At `E₀ = R_scale (39 / 200) N`, `R₃ = 0` identically, so collapsing `R₁ + R₂` via
`crossingCollarR1AddR2_eq_bilinear_add_diag` leaves **zero Regime-II triprime slice** and preserves
the `(1 / 1000) * W` threshold on `crossingCollarR12BilinearSum - regimeIShiftedPrimeSlice 0` while
allocating `18 * ε_P * W` (`0 ≤ ε_P ≤ 1 / 5000`) for Pascadi's `N^{-ε_P}` retreated well-factorable
level on a single `∃ᶠ N : ℕ in Filter.atTop` subsequence. -/
theorem twinPrimeConjecture_at_39_200_R3Zero_with_epsPRetreat_and_bilinearR1R2
    {C₂ C_BV C_ms C_M2 θ_switch ε ε_P : ℝ} (J : ℕ)
    (hC₂ : 0 < C₂) (hCBV : 0 ≤ C_BV) (hCms : 0 ≤ C_ms) (hCM2 : 0 ≤ C_M2)
    (hθ : 54 / 100 ≤ θ_switch - ε) (hθ_hi : θ_switch ≤ 545 / 1000)
    (hε_pos : 0 < ε) (hε_hi : ε ≤ 1 / 1000)
    (hεP_nn : 0 ≤ ε_P) (hεP_hi : ε_P ≤ 1 / 5000)
    (M_BV : ℕ → ℕ → ℝ)
    (hM_nn : ∀ X d : ℕ, 0 ≤ M_BV X d)
    (hM_ap : ∀ X A d r : ℕ, 1 ≤ d →
      ∀ K ∈ Finset.Ioc A X,
        |∑ k ∈ apIoc A K d r, (liouvilleSign k : ℝ)| ≤ M_BV X d)
    (hbv49 : ∀ᶠ X : ℕ in Filter.atTop,
      (∑ d ∈ (Finset.Icc 1 X).filter (fun d : ℕ => (d : ℝ) ≤ (X : ℝ) ^ (49 / 100 : ℝ)), M_BV X d) ≤
        C_BV * (X : ℝ) / (Real.log (X : ℝ)) ^ 4)
    (D_switch : ℕ → ℕ) (lamPlus : ℕ → ℕ → ℝ)
    (E_disc E_switch_main : ℕ → ℝ)
    (hfreq : ∃ᶠ N : ℕ in Filter.atTop,
      (N : ℝ) ^ (θ_switch - ε) ≤ (D_switch N : ℝ) ∧
      (D_switch N : ℝ) ≤ (N : ℝ) ^ θ_switch ∧
      IsOddSplitWellFactorable J (D_switch N : ℝ) (lamPlus N) ∧
      (∀ n : ℕ, 1 ≤ n →
        0 ≤ ∑ d ∈ Finset.Icc 1 (D_switch N), if d ∣ n then lamPlus N d else 0) ∧
      (∀ p : ℕ, Nat.Prime p → ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ < p →
        1 ≤ ∑ d ∈ Finset.Icc 1 (D_switch N), if d ∣ p then lamPlus N d else 0) ∧
      ((pascadiBuchstabDensity (27 / 100) - 18 * ε_P - 4 * ε) * twinSieveScale C₂ N - E_disc N) ≤
        ((siftedTwinCandidates ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N).card : ℝ) ∧
      (∑ d ∈ Finset.Icc 1 (D_switch N),
        lamPlus N d *
          ∑ b ∈ triprimeTopBandBoxes ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
              ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N,
            triprimeShortPrimeMainTerm ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N b d) ≤
        (2 / (θ_switch - ε)) *
          (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) *
          twinSieveScale C₂ N + E_switch_main N ∧
      (∀ b ∈ triprimeTopBandBoxes ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N,
        ∀ α β : ℕ → ℝ,
          IsOddBoundedConvolution
            (topBandMaynardSplitQ₁ ε N b)
            (topBandMaynardSplitQ₂ θ_switch ε N b) α β →
          |∑ d ∈ Finset.Icc 1 ⌊(N : ℝ) ^ θ_switch⌋₊,
            (∑ mn ∈ d.divisorsAntidiagonal, α mn.1 * β mn.2) *
              triprimeShortPrimeDiscrepancy ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N b d| ≤
            maynardIIBoxPolylogBound C_M2 41 N b) ∧
      weightedLongInnerTwoPointSqSum39_200 ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (39 / 200) N) N ≤
        C_ms * (N : ℝ) / (1 + Real.log (N : ℝ)) ^ 21 ∧
      (crossingCollarR12BilinearSum ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (39 / 200) N)
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N -
        regimeIShiftedPrimeSlice 0 ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (39 / 200) N)
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N +
        E_disc N + 2 * E_switch_main N) ≤
        (1 / 1000 : ℝ) * twinSieveScale C₂ N) :
    TwinPrimeConjecture := by
  have hr27 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (27 / 100 : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 27 / 100)).comp tendsto_natCast_atTop_atTop
  have hev_z3 : ∀ᶠ N : ℕ in Filter.atTop, 3 ≤ ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ :=
    (hr27.eventually_ge_atTop 3).mono fun _ h => Nat.le_floor h
  have hev_diag := eventually_abs_crossingCollarR2DiagSum_39_200_lt_twinSieveScale
    (C₂ := C₂) (ε₀ := (1 / 4000 : ℝ)) hC₂ (by norm_num)
  have hev_m1 := eventually_crossingCollarMOnePrimeSum_39_200_lt
    (C₂ := C₂) (ε₀ := (1 / 4000 : ℝ)) hC₂ (by norm_num)
  have hev_m2 := eventually_sum_triprimeTopBandBoxes_maynardIIPolylog_lt_twinSieveScale
    (C₂ := C₂) (C_M2 := C_M2) (ε₀ := (1 / 4000 : ℝ)) J (le_refl 41) hC₂ hCM2 (by norm_num)
  refine twinPrimeConjecture_of_unified39_200_R3Zero_with_epsPRetreat_core
    J hC₂ hCBV hCms hθ hθ_hi hε_pos hε_hi hεP_nn hεP_hi
    M_BV hM_nn hM_ap hbv49 D_switch lamPlus E_disc E_switch_main
    (maynardIIBoxPolylogBound C_M2 41) ?_
  refine (hfreq.and_eventually (hev_z3.and (hev_diag.and (hev_m1.and hev_m2)))).mono ?_
  rintro N ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hbilin⟩, hz3, hdiag_lt, ⟨hm1_nn, _⟩, hm2_lt⟩
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, ?_⟩
  set z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
  set E₀ := R_scale (39 / 200) N
  have hE1 : 1 ≤ E₀ := one_le_R_scale (39 / 200) N
  have hz2 : 2 ≤ z := by omega
  have h0_dual := crossingCollarRoughPartSlice_zero_duality z hE1 hz2 N
  have h12_col := crossingCollarR1AddR2_eq_bilinear_add_diag hz3 hE1 hz2 N
  have hdiag_hi : crossingCollarR2DiagSum z E₀ z N ≤ (1 / 4000 : ℝ) * twinSieveScale C₂ N :=
    (le_abs_self _).trans hdiag_lt.le
  have hW_nn : 0 ≤ twinSieveScale C₂ N := by
    unfold twinSieveScale
    exact div_nonneg (by positivity) (sq_nonneg _)
  linarith only [hbilin, h0_dual, h12_col, hdiag_hi, hm1_nn, hm2_lt.le, hW_nn]

/-- **End-to-End Unified `θ_E = 39/200` (`R₃ = 0`) Centered-Collar Master Theorem With Explicit
`18 * ε_P` Pascadi Retreat Allocation and Zero `hrough_oneVar` Hypothesis**:
Combines `R₃ = 0` at `E₀ = R_scale (39 / 200) N`, the unconditional PNT+Mertens theorem
`eventually_roughOneVarLiouvilleModel_le_neg_85_div_1000` (zero `hrough_oneVar` assumption),
and explicit `18 * ε_P * W` (`0 ≤ ε_P ≤ 1 / 5000`) Pascadi level-retreat budgeting on a single
`∃ᶠ N : ℕ in Filter.atTop` subsequence. -/
theorem twinPrimeConjecture_at_39_200_R3Zero_with_epsPRetreat_and_centeredCollar
    {C₂ C_BV C_ms C_M2 θ_switch ε ε_P : ℝ} (J : ℕ)
    (hC₂ : 0 < C₂) (hCBV : 0 ≤ C_BV) (hCms : 0 ≤ C_ms) (hCM2 : 0 ≤ C_M2)
    (hθ : 54 / 100 ≤ θ_switch - ε) (hθ_hi : θ_switch ≤ 545 / 1000)
    (hε_pos : 0 < ε) (hε_hi : ε ≤ 1 / 1000)
    (hεP_nn : 0 ≤ ε_P) (hεP_hi : ε_P ≤ 1 / 5000)
    (M_BV : ℕ → ℕ → ℝ)
    (hM_nn : ∀ X d : ℕ, 0 ≤ M_BV X d)
    (hM_ap : ∀ X A d r : ℕ, 1 ≤ d →
      ∀ K ∈ Finset.Ioc A X,
        |∑ k ∈ apIoc A K d r, (liouvilleSign k : ℝ)| ≤ M_BV X d)
    (hbv49 : ∀ᶠ X : ℕ in Filter.atTop,
      (∑ d ∈ (Finset.Icc 1 X).filter (fun d : ℕ => (d : ℝ) ≤ (X : ℝ) ^ (49 / 100 : ℝ)), M_BV X d) ≤
        C_BV * (X : ℝ) / (Real.log (X : ℝ)) ^ 4)
    (D_switch : ℕ → ℕ) (lamPlus : ℕ → ℕ → ℝ)
    (E_disc E_switch_main : ℕ → ℝ)
    (hfreq : ∃ᶠ N : ℕ in Filter.atTop,
      (N : ℝ) ^ (θ_switch - ε) ≤ (D_switch N : ℝ) ∧
      (D_switch N : ℝ) ≤ (N : ℝ) ^ θ_switch ∧
      IsOddSplitWellFactorable J (D_switch N : ℝ) (lamPlus N) ∧
      (∀ n : ℕ, 1 ≤ n →
        0 ≤ ∑ d ∈ Finset.Icc 1 (D_switch N), if d ∣ n then lamPlus N d else 0) ∧
      (∀ p : ℕ, Nat.Prime p → ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ < p →
        1 ≤ ∑ d ∈ Finset.Icc 1 (D_switch N), if d ∣ p then lamPlus N d else 0) ∧
      ((pascadiBuchstabDensity (27 / 100) - 18 * ε_P - 4 * ε) * twinSieveScale C₂ N - E_disc N) ≤
        ((siftedTwinCandidates ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N).card : ℝ) ∧
      (∑ d ∈ Finset.Icc 1 (D_switch N),
        lamPlus N d *
          ∑ b ∈ triprimeTopBandBoxes ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
              ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N,
            triprimeShortPrimeMainTerm ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N b d) ≤
        (2 / (θ_switch - ε)) *
          (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) *
          twinSieveScale C₂ N + E_switch_main N ∧
      (∀ b ∈ triprimeTopBandBoxes ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N,
        ∀ α β : ℕ → ℝ,
          IsOddBoundedConvolution
            (topBandMaynardSplitQ₁ ε N b)
            (topBandMaynardSplitQ₂ θ_switch ε N b) α β →
          |∑ d ∈ Finset.Icc 1 ⌊(N : ℝ) ^ θ_switch⌋₊,
            (∑ mn ∈ d.divisorsAntidiagonal, α mn.1 * β mn.2) *
              triprimeShortPrimeDiscrepancy ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N b d| ≤
            maynardIIBoxPolylogBound C_M2 41 N b) ∧
      weightedLongInnerTwoPointSqSum39_200 ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (39 / 200) N) N ≤
        C_ms * (N : ℝ) / (1 + Real.log (N : ℝ)) ^ 21 ∧
      (centeredCrossingCollarPrimeDiscrepancy C₂
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (39 / 200) N)
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N +
        E_disc N + 2 * E_switch_main N) ≤
        (86 / 1000 : ℝ) * twinSieveScale C₂ N) :
    TwinPrimeConjecture := by
  have hr27 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (27 / 100 : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 27 / 100)).comp tendsto_natCast_atTop_atTop
  have hev_z2 : ∀ᶠ N : ℕ in Filter.atTop, 2 ≤ ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ :=
    (hr27.eventually_ge_atTop 2).mono fun _ h => Nat.le_floor h
  have hev_slices := eventually_39_200_shiftedPrimeSum_eq_R0_add_R1_add_R2
  have hev_m1 := eventually_crossingCollarMOnePrimeSum_39_200_lt
    (C₂ := C₂) (ε₀ := (1 / 4000 : ℝ)) hC₂ (by norm_num)
  have hev_regI_mod := eventually_abs_regimeIOneVarLiouvilleModel_39_200_lt_twinSieveScale
    (C₂ := C₂) (C_BV := C_BV) (ε₀ := (1 / 2000 : ℝ))
    hC₂ hCBV (by norm_num) M_BV hM_nn hM_ap hbv49
  have hev_rough := eventually_roughOneVarLiouvilleModel_le_neg_85_div_1000 hC₂
  have hev_m2 := eventually_sum_triprimeTopBandBoxes_maynardIIPolylog_lt_twinSieveScale
    (C₂ := C₂) (C_M2 := C_M2) (ε₀ := (1 / 4000 : ℝ)) J (le_refl 41) hC₂ hCM2 (by norm_num)
  refine twinPrimeConjecture_of_unified39_200_R3Zero_with_epsPRetreat_core
    J hC₂ hCBV hCms hθ hθ_hi hε_pos hε_hi hεP_nn hεP_hi
    M_BV hM_nn hM_ap hbv49 D_switch lamPlus E_disc E_switch_main
    (maynardIIBoxPolylogBound C_M2 41) ?_
  refine (hfreq.and_eventually
    (hev_z2.and (hev_slices.and (hev_m1.and (hev_regI_mod.and (hev_rough.and hev_m2)))))).mono ?_
  rintro N ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hcent⟩,
    hz2, ⟨_, hslice_eq⟩, ⟨hm1_nn, _⟩, hregI_lt, hrough_le, hm2_lt⟩
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, ?_⟩
  set z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
  set E₀ := R_scale (39 / 200) N
  have hE1 : 1 ≤ E₀ := one_le_R_scale (39 / 200) N
  have hdecomp := crossingCollarPrimeSum_eq_roughModel_sub_regIModel_add_centeredDiscrepancy
    C₂ z N hE1 hz2
  change (crossingCollarRoughPartSlice 0 z E₀ z N +
    crossingCollarRoughPartSlice 1 z E₀ z N +
    crossingCollarRoughPartSlice 2 z E₀ z N +
    E_disc N +
    2 * (E_switch_main N +
      (J : ℝ) * ∑ b ∈ triprimeTopBandBoxes z z N, maynardIIBoxPolylogBound C_M2 41 N b)) ≤
    (1 / 500 : ℝ) * twinSieveScale C₂ N
  rw [← hslice_eq]
  have hregI_lo : -(1 / 2000 : ℝ) * twinSieveScale C₂ N <
      regimeIOneVarLiouvilleModel C₂ z E₀ z N := by
    have := (abs_lt.mp hregI_lt).1; linarith
  have hW_nn : 0 ≤ twinSieveScale C₂ N := by
    unfold twinSieveScale
    exact div_nonneg (by positivity) (sq_nonneg _)
  linarith only [hdecomp, hm1_nn, hrough_le, hregI_lo.le, hcent, hm2_lt.le, hW_nn]

/-- **Self-Contained Dirichlet-Twist + Random-Walk Unified `θ_E = 39/200` (`R₃ = 0`) Master
Corollary**:
Discharges `hbv49` directly from square-root Dirichlet-character Liouville cancellation
(`‖∑_{k ≤ Y} λ(k) χ(k)‖ ≤ C_χ Y^{1/2 + ε_χ} d^{ε_χ}` for `0 ≤ ε_χ ≤ 1 / 200`), accepts the
random-walk 2-point mean-square bound `weightedLongInnerTwoPointSqSum39_200 ≤ C_rw * N^{805/1000}`
on the `∃ᶠ N` subsequence alongside the `18 * ε_P * W` Pascadi retreat and centered collar
discrepancy bound, with `R₃ = 0` identically and **zero `hrough_oneVar` hypothesis**. -/
theorem twinPrimeConjecture_at_39_200_R3Zero_of_dirichletTwist_randomWalk_and_centeredCollar
    {C₂ C_χ ε_χ C_rw C_M2 θ_switch ε ε_P : ℝ} (J : ℕ)
    (hC₂ : 0 < C₂) (hCχ : 0 ≤ C_χ) (hεχ_nn : 0 ≤ ε_χ) (hεχ_hi : ε_χ ≤ 1 / 200)
    (hCrw : 0 ≤ C_rw) (hCM2 : 0 ≤ C_M2)
    (hθ : 54 / 100 ≤ θ_switch - ε) (hθ_hi : θ_switch ≤ 545 / 1000)
    (hε_pos : 0 < ε) (hε_hi : ε ≤ 1 / 1000)
    (hεP_nn : 0 ≤ ε_P) (hεP_hi : ε_P ≤ 1 / 5000)
    (hchar : ∀ d : ℕ, 1 ≤ d → ∀ χ : DirichletCharacter ℂ d, ∀ Y : ℕ, 1 ≤ Y →
      ‖∑ k ∈ Finset.Icc 1 Y, (liouvilleSign k : ℂ) * χ (k : ZMod d)‖ ≤
        C_χ * (Y : ℝ) ^ ((1 / 2 : ℝ) + ε_χ) * (d : ℝ) ^ ε_χ)
    (D_switch : ℕ → ℕ) (lamPlus : ℕ → ℕ → ℝ)
    (E_disc E_switch_main : ℕ → ℝ)
    (hfreq : ∃ᶠ N : ℕ in Filter.atTop,
      (N : ℝ) ^ (θ_switch - ε) ≤ (D_switch N : ℝ) ∧
      (D_switch N : ℝ) ≤ (N : ℝ) ^ θ_switch ∧
      IsOddSplitWellFactorable J (D_switch N : ℝ) (lamPlus N) ∧
      (∀ n : ℕ, 1 ≤ n →
        0 ≤ ∑ d ∈ Finset.Icc 1 (D_switch N), if d ∣ n then lamPlus N d else 0) ∧
      (∀ p : ℕ, Nat.Prime p → ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ < p →
        1 ≤ ∑ d ∈ Finset.Icc 1 (D_switch N), if d ∣ p then lamPlus N d else 0) ∧
      ((pascadiBuchstabDensity (27 / 100) - 18 * ε_P - 4 * ε) * twinSieveScale C₂ N - E_disc N) ≤
        ((siftedTwinCandidates ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N).card : ℝ) ∧
      (∑ d ∈ Finset.Icc 1 (D_switch N),
        lamPlus N d *
          ∑ b ∈ triprimeTopBandBoxes ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
              ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N,
            triprimeShortPrimeMainTerm ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N b d) ≤
        (2 / (θ_switch - ε)) *
          (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) *
          twinSieveScale C₂ N + E_switch_main N ∧
      (∀ b ∈ triprimeTopBandBoxes ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N,
        ∀ α β : ℕ → ℝ,
          IsOddBoundedConvolution
            (topBandMaynardSplitQ₁ ε N b)
            (topBandMaynardSplitQ₂ θ_switch ε N b) α β →
          |∑ d ∈ Finset.Icc 1 ⌊(N : ℝ) ^ θ_switch⌋₊,
            (∑ mn ∈ d.divisorsAntidiagonal, α mn.1 * β mn.2) *
              triprimeShortPrimeDiscrepancy ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N b d| ≤
            maynardIIBoxPolylogBound C_M2 41 N b) ∧
      weightedLongInnerTwoPointSqSum39_200 ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (39 / 200) N) N ≤
        C_rw * (N : ℝ) ^ (805 / 1000 : ℝ) ∧
      (centeredCrossingCollarPrimeDiscrepancy C₂
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (39 / 200) N)
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N +
        E_disc N + 2 * E_switch_main N) ≤
        (86 / 1000 : ℝ) * twinSieveScale C₂ N) :
    TwinPrimeConjecture := by
  rcases level49_100_liouville_bv_of_dirichletTwist_sqrt hCχ hεχ_nn hεχ_hi hchar with
    ⟨hM_nn, hM_ap, _, hbv49⟩
  -- Dominate `C_rw * N^{805/1000} ≤ 1 * N / (1 + log N)^21` eventually:
  have hr_dom : ∀ᶠ N : ℕ in Filter.atTop,
      C_rw * (N : ℝ) ^ (805 / 1000 : ℝ) ≤
        (1 : ℝ) * (N : ℝ) / (1 + Real.log (N : ℝ)) ^ 21 := by
    have hr09 : Tendsto (fun N : ℕ => (N : ℝ) ^ (9 / 100 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9 / 100)).comp tendsto_natCast_atTop_atTop
    have hlog_top : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [Filter.eventually_ge_atTop 4,
      hlog_top.eventually_ge_atTop 1,
      hr09.eventually_ge_atTop ((C_rw + 1) * (400 : ℝ) ^ 21)] with N hN4 hlog1 hr9
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1log_pos : 0 < 1 + Real.log (N : ℝ) := by linarith only [hlog1]
    have h1log_le : 1 + Real.log (N : ℝ) ≤ 400 * (N : ℝ) ^ (1 / 200 : ℝ) := by
      have hlr : Real.log (N : ℝ) ≤ 200 * (N : ℝ) ^ (1 / 200 : ℝ) := by
        have h := Real.log_le_rpow_div hN_pos.le (by norm_num : (0 : ℝ) < 1 / 200)
        linarith only [h]
      linarith only [hlr, hlog1]
    have hpow21 : (1 + Real.log (N : ℝ)) ^ 21 ≤ (400 : ℝ) ^ 21 * (N : ℝ) ^ (105 / 1000 : ℝ) := by
      calc (1 + Real.log (N : ℝ)) ^ 21
          ≤ (400 * (N : ℝ) ^ (1 / 200 : ℝ)) ^ 21 :=
            pow_le_pow_left₀ h1log_pos.le h1log_le 21
        _ = (400 : ℝ) ^ 21 * ((N : ℝ) ^ (1 / 200 : ℝ)) ^ 21 := mul_pow _ _ _
        _ = (400 : ℝ) ^ 21 * (N : ℝ) ^ (105 / 1000 : ℝ) := by
            rw [← Real.rpow_natCast ((N : ℝ) ^ (1 / 200 : ℝ)) 21, ← Real.rpow_mul hN_pos.le]
            congr 2; norm_num
    have hsp : (N : ℝ) =
        (N : ℝ) ^ (805 / 1000 : ℝ) * (N : ℝ) ^ (105 / 1000 : ℝ) * (N : ℝ) ^ (9 / 100 : ℝ) := by
      conv_lhs => rw [← Real.rpow_one (N : ℝ)]
      rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]; congr 1; norm_num
    rw [le_div_iff₀ (by positivity)]
    calc (C_rw * (N : ℝ) ^ (805 / 1000 : ℝ)) * (1 + Real.log (N : ℝ)) ^ 21
        ≤ ((C_rw + 1) * (N : ℝ) ^ (805 / 1000 : ℝ)) *
            ((400 : ℝ) ^ 21 * (N : ℝ) ^ (105 / 1000 : ℝ)) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_right (by linarith only [hCrw]) (by positivity))
            hpow21 (by positivity) (by positivity)
      _ = ((N : ℝ) ^ (805 / 1000 : ℝ) * (N : ℝ) ^ (105 / 1000 : ℝ)) *
            ((C_rw + 1) * (400 : ℝ) ^ 21) := by ring
      _ ≤ ((N : ℝ) ^ (805 / 1000 : ℝ) * (N : ℝ) ^ (105 / 1000 : ℝ)) * (N : ℝ) ^ (9 / 100 : ℝ) :=
          mul_le_mul_of_nonneg_left hr9 (by positivity)
      _ = (1 : ℝ) * (N : ℝ) := by rw [← hsp]; ring
  refine twinPrimeConjecture_at_39_200_R3Zero_with_epsPRetreat_and_centeredCollar
    (C_BV := 1) (C_ms := 1) J hC₂ zero_le_one zero_le_one hCM2
    hθ hθ_hi hε_pos hε_hi hεP_nn hεP_hi
    (fun X d => 2 * C_χ * (X : ℝ) ^ ((1 / 2 : ℝ) + ε_χ) * (d : ℝ) ^ ε_χ)
    hM_nn hM_ap hbv49 D_switch lamPlus E_disc E_switch_main ?_
  refine (hfreq.and_eventually hr_dom).mono ?_
  rintro N ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, hrwN, h10⟩, hdomN⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, hrwN.trans hdomN, h10⟩


/-! ### Part 5: Concrete Pascadi Variable-Level Partition & Non-Vacuity Witness, Two-Way Centered
vs. Un-Centered & Reverse-Engineered Parity Transfer, Twin-Prime-Free Composite `(M, r)`
Decomposition at `R₃ = 0`, and Fully Wired `∀ᶠ N` Quantitative & `∃ᶠ N` `TwinPrimeConjecture`
Master Theorems -/

private lemma ite_true {α : Sort*} {P : Prop} [Decidable P] (h : P) (a b : α) :
    (if P then a else b) = a :=
  ite_eq_left_iff.mpr fun h' => absurd h h'

private lemma ite_false {α : Sort*} {P : Prop} [Decidable P] (h : ¬ P) (a b : α) :
    (if P then a else b) = b :=
  ite_eq_right_iff.mpr fun h' => absurd h' h

/-- Concavity lower bound for Pascadi's variable distribution exponent
`ϑ(t) = min((1 + t)/2, (2 - 3 t)/2)` on any interval `[t₁, t₂]`. -/
theorem min_pascadiWellExp_le_of_mem_Icc {t₁ t t₂ : ℝ} (h₁ : t₁ ≤ t) (h₂ : t ≤ t₂) :
    min (pascadiWellExp t₁) (pascadiWellExp t₂) ≤ pascadiWellExp t := by
  unfold pascadiWellExp
  refine le_min ?_ ?_
  · calc min (min ((1 + t₁) / 2) ((2 - 3 * t₁) / 2))
          (min ((1 + t₂) / 2) ((2 - 3 * t₂) / 2))
        ≤ min ((1 + t₁) / 2) ((2 - 3 * t₁) / 2) := min_le_left _ _
      _ ≤ (1 + t₁) / 2 := min_le_left _ _
      _ ≤ (1 + t) / 2 := by linarith
  · calc min (min ((1 + t₁) / 2) ((2 - 3 * t₁) / 2))
          (min ((1 + t₂) / 2) ((2 - 3 * t₂) / 2))
        ≤ min ((1 + t₂) / 2) ((2 - 3 * t₂) / 2) := min_le_right _ _
      _ ≤ (2 - 3 * t₂) / 2 := min_le_right _ _
      _ ≤ (2 - 3 * t) / 2 := by linarith

/-- Uniform `4 / 7` floor for `pascadiWellExp t` across `[1 / 7, 27 / 100]`. -/
theorem four_div_seven_le_pascadiWellExp_of_mem {t : ℝ} (h₁ : 1 / 7 ≤ t) (h₂ : t ≤ 27 / 100) :
    (4 / 7 : ℝ) ≤ pascadiWellExp t := by
  have hlo : pascadiWellExp (1 / 7) = 4 / 7 := by
    unfold pascadiWellExp; rw [min_eq_left (by norm_num)]; norm_num
  have hhi : pascadiWellExp (27 / 100) = 595 / 1000 := by
    unfold pascadiWellExp; rw [min_eq_right (by norm_num)]; norm_num
  have hmin := min_pascadiWellExp_le_of_mem_Icc h₁ h₂
  rw [hlo, hhi] at hmin
  exact (show (4 / 7 : ℝ) ≤ min (4 / 7) (595 / 1000) by norm_num).trans hmin

/-- Concrete uniform log-exponent mesh `t_j = 1/7 + (j / K_col) * (27/100 - 1/7)` spanning
Pascadi's 1-step Buchstab collar `[1/7, 27/100]` (`27/100 - 1/7 = 89/700`). -/
def pascadiCollarExp (K_col j : ℕ) : ℝ :=
  (1 / 7 : ℝ) + ((j : ℝ) / (K_col : ℝ)) * (89 / 700 : ℝ)

/-- **Concrete Pascadi Theorem 5.4 Discrete Collar Partition** `P_j = ⌊N^{t_j}⌋₊` (`0 ≤ j ≤ K_col`),
running from `P_0 = ⌊N^{1/7}⌋₊` to `P_{K_col} = ⌊N^{27/100}⌋₊`. -/
def pascadiCollarPartition (K_col N j : ℕ) : ℕ :=
  ⌊(N : ℝ) ^ (pascadiCollarExp K_col j)⌋₊

/-- **Concrete Retreated Pascadi Base Distribution Level** `D₀ = ⌊N^{ϑ(1/7) - ε_P}⌋₊ = ⌊N^{4/7 - ε_P}⌋₊`. -/
def pascadiBaseLevel (ε_P : ℝ) (N : ℕ) : ℕ :=
  ⌊(N : ℝ) ^ (pascadiWellExp (1 / 7) - ε_P)⌋₊

/-- **Concrete Retreated Pascadi Collar Interval Distribution Level**
`D_col(j) = ⌊N^{min(ϑ(t_j), ϑ(t_{j+1})) - ε_P}⌋₊`. -/
def pascadiCollarLevel (K_col : ℕ) (ε_P : ℝ) (N j : ℕ) : ℕ :=
  ⌊(N : ℝ) ^
    (min (pascadiWellExp (pascadiCollarExp K_col j))
      (pascadiWellExp (pascadiCollarExp K_col (j + 1))) - ε_P)⌋₊

/-- **Certification of Pascadi's Concrete Collar Partition and Variable `D_well` Levels**:
For every `1 ≤ K_col` and `0 < ε_P ≤ 1 / 100`, eventually for all `N`:
1. `pascadiCollarPartition K_col N` satisfies `3 ≤ P 0`, `P K_col = ⌊N^{27/100}⌋₊`, and monotonicity;
2. `1 ≤ pascadiBaseLevel ε_P N` and `(P 0)^2 ≤ pascadiBaseLevel ε_P N`;
3. For every `j ∈ range K_col` and every collar prime `p₁ ∈ [P j, P (j + 1)) ∩ ℙ`,
   `p₁ ^ 2 ≤ pascadiCollarLevel K_col ε_P N j` (so `1 ∈ pascadiQuotientSupport`) and
   `(pascadiCollarLevel K_col ε_P N j : ℝ) ≤ N^{ϑ(log p₁ / log N) - ε_P / 2}` (strictly inside
   Pascadi Theorem 5.4's admissible variable level at `p₁`'s own log-exponent `log p₁ / log N`). -/
theorem eventually_pascadiCollarPartition_and_levels_valid
    {K_col : ℕ} {ε_P : ℝ} (hK : 1 ≤ K_col) (hεP_pos : 0 < ε_P) (hεP_hi : ε_P ≤ 1 / 100) :
    ∀ᶠ N : ℕ in Filter.atTop,
      3 ≤ pascadiCollarPartition K_col N 0 ∧
      pascadiCollarPartition K_col N K_col = ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ ∧
      (∀ j < K_col, pascadiCollarPartition K_col N j ≤ pascadiCollarPartition K_col N (j + 1)) ∧
      1 ≤ pascadiBaseLevel ε_P N ∧
      (pascadiCollarPartition K_col N 0) ^ 2 ≤ pascadiBaseLevel ε_P N ∧
      ∀ j ∈ Finset.range K_col,
        1 ≤ pascadiCollarLevel K_col ε_P N j ∧
        ∀ p₁ ∈ (Finset.Ico (pascadiCollarPartition K_col N j)
            (pascadiCollarPartition K_col N (j + 1))).filter Nat.Prime,
          p₁ ^ 2 ≤ pascadiCollarLevel K_col ε_P N j ∧
          (pascadiCollarLevel K_col ε_P N j : ℝ) ≤
            (N : ℝ) ^ (pascadiWellExp (Real.log (p₁ : ℝ) / Real.log (N : ℝ)) - ε_P / 2) := by
  have hr17 : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 7 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 7)).comp tendsto_natCast_atTop_atTop
  have hr_gap : Tendsto (fun N : ℕ => (N : ℝ) ^ (3 / 140 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 140)).comp tendsto_natCast_atTop_atTop
  have hlog_top : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_ge_atTop 4,
    hr17.eventually_ge_atTop 4,
    hr_gap.eventually_ge_atTop 4,
    hlog_top.eventually_ge_atTop (1 / ε_P + 1)] with N hN4 hr17_ge hr_gap_ge hlog_ge
  have hN1_r : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hK_pos : (0 : ℝ) < (K_col : ℝ) := Nat.cast_pos.mpr hK
  have hexp0 : pascadiCollarExp K_col 0 = 1 / 7 := by
    unfold pascadiCollarExp; simp
  have hexpK : pascadiCollarExp K_col K_col = 27 / 100 := by
    unfold pascadiCollarExp
    rw [div_self hK_pos.ne']
    norm_num
  have hP0_ge3 : 3 ≤ pascadiCollarPartition K_col N 0 := by
    unfold pascadiCollarPartition
    rw [hexp0]
    have : 4 ≤ ⌊(N : ℝ) ^ (1 / 7 : ℝ)⌋₊ := Nat.le_floor hr17_ge
    omega
  have hPK_eq : pascadiCollarPartition K_col N K_col = ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ := by
    unfold pascadiCollarPartition; rw [hexpK]
  have hexp_mono : ∀ {a b : ℕ}, a ≤ b → pascadiCollarExp K_col a ≤ pascadiCollarExp K_col b := by
    intro a b hab
    unfold pascadiCollarExp
    have hab_r : (a : ℝ) / (K_col : ℝ) ≤ (b : ℝ) / (K_col : ℝ) :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hab) hK_pos.le
    linarith [mul_le_mul_of_nonneg_right hab_r (by norm_num : (0 : ℝ) ≤ 89 / 700)]
  have hP_mono : ∀ j < K_col,
      pascadiCollarPartition K_col N j ≤ pascadiCollarPartition K_col N (j + 1) := by
    intro j _
    exact Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hN1_r (hexp_mono (Nat.le_succ j)))
  have hw17 : pascadiWellExp (1 / 7) = 4 / 7 := by
    unfold pascadiWellExp; rw [min_eq_left (by norm_num)]; norm_num
  have hbase_exp_ge : (393 / 700 : ℝ) ≤ pascadiWellExp (1 / 7) - ε_P := by
    linarith only [hw17, hεP_hi]
  have h393_ge4 : (4 : ℝ) ≤ (N : ℝ) ^ (393 / 700 : ℝ) := by
    calc (4 : ℝ) ≤ (N : ℝ) ^ (1 / 7 : ℝ) := hr17_ge
      _ ≤ (N : ℝ) ^ (393 / 700 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1_r (by norm_num)
  have hbase_r_ge : (4 : ℝ) ≤ (N : ℝ) ^ (pascadiWellExp (1 / 7) - ε_P) :=
    h393_ge4.trans (Real.rpow_le_rpow_of_exponent_le hN1_r hbase_exp_ge)
  have hD0_ge1 : 1 ≤ pascadiBaseLevel ε_P N := by
    unfold pascadiBaseLevel
    have : 4 ≤ ⌊(N : ℝ) ^ (pascadiWellExp (1 / 7) - ε_P)⌋₊ := Nat.le_floor hbase_r_ge
    omega
  have hP0_sq_le : (pascadiCollarPartition K_col N 0) ^ 2 ≤ pascadiBaseLevel ε_P N := by
    have hP0_r : (pascadiCollarPartition K_col N 0 : ℝ) ≤ (N : ℝ) ^ (1 / 7 : ℝ) := by
      unfold pascadiCollarPartition; rw [hexp0]; exact Nat.floor_le (by positivity)
    have hsq_r : ((pascadiCollarPartition K_col N 0 ^ 2 : ℕ) : ℝ) ≤ (N : ℝ) ^ (2 / 7 : ℝ) := by
      push_cast
      calc (pascadiCollarPartition K_col N 0 : ℝ) ^ 2
          ≤ ((N : ℝ) ^ (1 / 7 : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hP0_r 2
        _ = (N : ℝ) ^ (2 / 7 : ℝ) := by
            rw [← Real.rpow_natCast ((N : ℝ) ^ (1 / 7 : ℝ)) 2, ← Real.rpow_mul hN_pos.le]
            congr 1; norm_num
    have h27_lt : (N : ℝ) ^ (2 / 7 : ℝ) ≤ (1 / 2 : ℝ) * (N : ℝ) ^ (393 / 700 : ℝ) := by
      have hsp : (N : ℝ) ^ (393 / 700 : ℝ) =
          (N : ℝ) ^ (2 / 7 : ℝ) * (N : ℝ) ^ (193 / 700 : ℝ) := by
        rw [← Real.rpow_add hN_pos]; congr 1; norm_num
      have h193 : (2 : ℝ) ≤ (N : ℝ) ^ (193 / 700 : ℝ) := by
        calc (2 : ℝ) ≤ 4 := by norm_num
          _ ≤ (N : ℝ) ^ (1 / 7 : ℝ) := hr17_ge
          _ ≤ (N : ℝ) ^ (193 / 700 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1_r (by norm_num)
      rw [hsp]
      nlinarith [Real.rpow_pos_of_pos hN_pos (2 / 7 : ℝ)]
    have hD0_r_lo : (1 / 2 : ℝ) * (N : ℝ) ^ (393 / 700 : ℝ) ≤ (pascadiBaseLevel ε_P N : ℝ) := by
      unfold pascadiBaseLevel
      have hfl := Nat.lt_floor_add_one ((N : ℝ) ^ (pascadiWellExp (1 / 7) - ε_P))
      have hle_exp := Real.rpow_le_rpow_of_exponent_le hN1_r hbase_exp_ge
      linarith only [hfl, hle_exp, h393_ge4]
    exact Nat.cast_le.mp (hsq_r.trans h27_lt |>.trans hD0_r_lo)
  refine ⟨hP0_ge3, hPK_eq, hP_mono, hD0_ge1, hP0_sq_le, ?_⟩
  intro j hj
  have hj_lt : j < K_col := Finset.mem_range.mp hj
  set t_lo := pascadiCollarExp K_col j
  set t_hi := pascadiCollarExp K_col (j + 1)
  have ht_lo_ge : (1 / 7 : ℝ) ≤ t_lo := by
    rw [← hexp0]; exact hexp_mono (Nat.zero_le j)
  have ht_lo_hi : t_lo ≤ t_hi := hexp_mono (Nat.le_succ j)
  have ht_hi_le : t_hi ≤ 27 / 100 := by
    rw [← hexpK]; exact hexp_mono (Nat.succ_le_of_lt hj_lt)
  set θ_j := min (pascadiWellExp t_lo) (pascadiWellExp t_hi) - ε_P
  have hmin_ge : (4 / 7 : ℝ) ≤ min (pascadiWellExp t_lo) (pascadiWellExp t_hi) :=
    le_min (four_div_seven_le_pascadiWellExp_of_mem ht_lo_ge (ht_lo_hi.trans ht_hi_le))
      (four_div_seven_le_pascadiWellExp_of_mem (ht_lo_ge.trans ht_lo_hi) ht_hi_le)
  have hθ_ge : (393 / 700 : ℝ) ≤ θ_j := by dsimp [θ_j]; linarith only [hmin_ge, hεP_hi]
  have hθ_r_ge4 : (4 : ℝ) ≤ (N : ℝ) ^ θ_j :=
    h393_ge4.trans (Real.rpow_le_rpow_of_exponent_le hN1_r hθ_ge)
  have hDj_ge1 : 1 ≤ pascadiCollarLevel K_col ε_P N j := by
    change 1 ≤ ⌊(N : ℝ) ^ θ_j⌋₊
    have : 4 ≤ ⌊(N : ℝ) ^ θ_j⌋₊ := Nat.le_floor hθ_r_ge4
    omega
  refine ⟨hDj_ge1, ?_⟩
  intro p₁ hp₁
  rcases Finset.mem_filter.mp hp₁ with ⟨hp₁_ico, hp₁_pr⟩
  rcases Finset.mem_Ico.mp hp₁_ico with ⟨hPlo_le, hp₁_lt_Phi⟩
  -- 1. Prove `p₁ ^ 2 ≤ pascadiCollarLevel K_col ε_P N j`:
  have hp₁_r_le_27 : (p₁ : ℝ) ≤ (N : ℝ) ^ (27 / 100 : ℝ) := by
    have hp₁_le_hi : (p₁ : ℝ) ≤ (pascadiCollarPartition K_col N (j + 1) : ℝ) :=
      Nat.cast_le.mpr (le_of_lt hp₁_lt_Phi)
    have hhi_le : (pascadiCollarPartition K_col N (j + 1) : ℝ) ≤ (N : ℝ) ^ t_hi :=
      Nat.floor_le (by positivity)
    exact hp₁_le_hi.trans (hhi_le.trans (Real.rpow_le_rpow_of_exponent_le hN1_r ht_hi_le))
  have hp₁_sq_le : p₁ ^ 2 ≤ pascadiCollarLevel K_col ε_P N j := by
    have hsq_r : ((p₁ ^ 2 : ℕ) : ℝ) ≤ (N : ℝ) ^ (54 / 100 : ℝ) := by
      push_cast
      calc (p₁ : ℝ) ^ 2 ≤ ((N : ℝ) ^ (27 / 100 : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hp₁_r_le_27 2
        _ = (N : ℝ) ^ (54 / 100 : ℝ) := by
            rw [← Real.rpow_natCast ((N : ℝ) ^ (27 / 100 : ℝ)) 2, ← Real.rpow_mul hN_pos.le]
            congr 1; norm_num
    have h54_lt : (N : ℝ) ^ (54 / 100 : ℝ) ≤ (1 / 2 : ℝ) * (N : ℝ) ^ (393 / 700 : ℝ) := by
      have hsp : (N : ℝ) ^ (393 / 700 : ℝ) =
          (N : ℝ) ^ (54 / 100 : ℝ) * (N : ℝ) ^ (3 / 140 : ℝ) := by
        rw [← Real.rpow_add hN_pos]; congr 1; norm_num
      rw [hsp]
      nlinarith [Real.rpow_pos_of_pos hN_pos (54 / 100 : ℝ), hr_gap_ge]
    have hDj_r_lo : (1 / 2 : ℝ) * (N : ℝ) ^ (393 / 700 : ℝ) ≤
        (pascadiCollarLevel K_col ε_P N j : ℝ) := by
      unfold pascadiCollarLevel
      have hfl := Nat.lt_floor_add_one ((N : ℝ) ^ θ_j)
      have hle_exp := Real.rpow_le_rpow_of_exponent_le hN1_r hθ_ge
      linarith only [hfl, hle_exp, h393_ge4]
    exact Nat.cast_le.mp (hsq_r.trans h54_lt |>.trans hDj_r_lo)
  -- 2. Prove `(pascadiCollarLevel : ℝ) ≤ N^{ϑ(log p₁ / log N) - ε_P / 2}`:
  set s := Real.log (p₁ : ℝ) / Real.log (N : ℝ)
  have hp₁_pos_r : (0 : ℝ) < (p₁ : ℝ) := Nat.cast_pos.mpr hp₁_pr.pos
  have hs_le_thi : s ≤ t_hi := by
    have hp₁_le_thi : (p₁ : ℝ) ≤ (N : ℝ) ^ t_hi := by
      have h1 : (p₁ : ℝ) ≤ (pascadiCollarPartition K_col N (j + 1) : ℝ) :=
        Nat.cast_le.mpr (le_of_lt hp₁_lt_Phi)
      exact h1.trans (Nat.floor_le (by positivity))
    rw [div_le_iff₀ hlogN_pos]
    have hlog_le := Real.log_le_log hp₁_pos_r hp₁_le_thi
    rwa [Real.log_rpow hN_pos] at hlog_le
  have hs_ge_tlo : t_lo - ε_P ≤ s := by
    have htlo_r_ge4 : (4 : ℝ) ≤ (N : ℝ) ^ t_lo :=
      hr17_ge.trans (Real.rpow_le_rpow_of_exponent_le hN1_r ht_lo_ge)
    have hp₁_ge_half : (1 / 2 : ℝ) * (N : ℝ) ^ t_lo ≤ (p₁ : ℝ) := by
      have hfl := Nat.lt_floor_add_one ((N : ℝ) ^ t_lo)
      have hPlo_r : (pascadiCollarPartition K_col N j : ℝ) ≤ (p₁ : ℝ) :=
        Nat.cast_le.mpr hPlo_le
      unfold pascadiCollarPartition at hPlo_r
      linarith only [hfl, hPlo_r, htlo_r_ge4]
    have hlog2_le1 : Real.log 2 ≤ 1 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      linarith [Real.add_one_le_exp (1 : ℝ)]
    have hlog_p₁_lo : t_lo * Real.log (N : ℝ) - 1 ≤ Real.log (p₁ : ℝ) := by
      have h1 := Real.log_le_log (by positivity) hp₁_ge_half
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hN_pos,
        one_div, Real.log_inv] at h1
      linarith only [h1, hlog2_le1]
    have h1_le_eps_log : 1 ≤ ε_P * Real.log (N : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hlog_ge hεP_pos.le
      rw [mul_add, mul_one_div_cancel hεP_pos.ne', mul_one] at hmul
      linarith only [hmul, hεP_pos]
    rw [le_div_iff₀ hlogN_pos]
    calc (t_lo - ε_P) * Real.log (N : ℝ)
        = t_lo * Real.log (N : ℝ) - ε_P * Real.log (N : ℝ) := by ring
      _ ≤ t_lo * Real.log (N : ℝ) - 1 := by linarith only [h1_le_eps_log]
      _ ≤ Real.log (p₁ : ℝ) := hlog_p₁_lo
  have hθ_le_s : θ_j ≤ pascadiWellExp s - ε_P / 2 := by
    have hbr1 : min (pascadiWellExp t_lo) (pascadiWellExp t_hi) - ε_P / 2 ≤ (1 + s) / 2 := by
      have h1 : min (pascadiWellExp t_lo) (pascadiWellExp t_hi) ≤ (1 + t_lo) / 2 :=
        (min_le_left _ _).trans (min_le_left _ _)
      linarith only [h1, hs_ge_tlo]
    have hbr2 : min (pascadiWellExp t_lo) (pascadiWellExp t_hi) - ε_P / 2 ≤ (2 - 3 * s) / 2 := by
      have h2 : min (pascadiWellExp t_lo) (pascadiWellExp t_hi) ≤ (2 - 3 * t_hi) / 2 :=
        (min_le_right _ _).trans (min_le_right _ _)
      linarith only [h2, hs_le_thi, hεP_pos]
    have hmin_s : min (pascadiWellExp t_lo) (pascadiWellExp t_hi) - ε_P / 2 ≤ pascadiWellExp s :=
      le_min hbr1 hbr2
    dsimp [θ_j]; linarith only [hmin_s]
  refine ⟨hp₁_sq_le, ?_⟩
  calc (pascadiCollarLevel K_col ε_P N j : ℝ)
      ≤ (N : ℝ) ^ θ_j := Nat.floor_le (by positivity)
    _ ≤ (N : ℝ) ^ (pascadiWellExp s - ε_P / 2) := Real.rpow_le_rpow_of_exponent_le hN1_r hθ_le_s

/-- Any `1`-bounded odd-supported weight vanishing on `{d : D < d ^ 2}` (`1 ≤ D`) is
`IsOddSplitWellFactorable 1 (D : ℝ)` (`J = 1`). -/
theorem isOddSplitWellFactorable_one_of_sq_le
    {D : ℕ} (hD : 1 ≤ D) {w : ℕ → ℝ}
    (habs : ∀ d : ℕ, |w d| ≤ 1)
    (hsupp : ∀ d : ℕ, (d = 0 ∨ Even d ∨ D < d ^ 2) → w d = 0) :
    IsOddSplitWellFactorable 1 (D : ℝ) w := by
  refine ⟨?_, ?_⟩
  · intro d hd
    rcases hd with hd0 | hgt | hev
    · exact hsupp d (Or.inl hd0)
    · have hlt_nat : D < d := Nat.cast_lt.mp hgt
      have hsq_gt : D < d ^ 2 := by
        calc D < d := hlt_nat
          _ = d * 1 := (mul_one d).symm
          _ ≤ d * d := Nat.mul_le_mul_left d (by omega)
          _ = d ^ 2 := (sq d).symm
      exact hsupp d (Or.inr (Or.inr hsq_gt))
    · exact hsupp d (Or.inr (Or.inl hev))
  · intro Q₁ Q₂ hQ₁ hQ₂ hD_eq
    let δ₁ : ℕ → ℝ := fun n => if n = 1 then 1 else 0
    have hδ₁_props : ∀ Q : ℝ, 1 ≤ Q →
        ∀ n : ℕ, |δ₁ n| ≤ 1 ∧ ((n = 0 ∨ Q < (n : ℝ) ∨ Even n) → δ₁ n = 0) := by
      intro Q hQ n
      refine ⟨?_, ?_⟩
      · dsimp [δ₁]; split_ifs <;> norm_num
      · rintro (hn0 | hgt | hev)
        · dsimp [δ₁]; rw [ite_false (by omega)]
        · have hn_ne1 : n ≠ 1 := by
            intro h1; subst h1; norm_num at hgt; linarith
          dsimp [δ₁]; rw [ite_false hn_ne1]
        · have hn_ne1 : n ≠ 1 := by
            intro h1; subst h1; exact absurd hev (by decide)
          dsimp [δ₁]; rw [ite_false hn_ne1]
    by_cases hQ₁_sq : (D : ℝ) ≤ Q₁ ^ 2
    · refine ⟨fun _ => w, fun _ => δ₁, ?_, ?_⟩
      · intro _
        refine ⟨fun m => ⟨habs m, ?_⟩, hδ₁_props Q₂ hQ₂⟩
        rintro (hm0 | hgt | hev)
        · exact hsupp m (Or.inl hm0)
        · have hsq_r : (D : ℝ) < ((m ^ 2 : ℕ) : ℝ) := by
            push_cast
            calc (D : ℝ) ≤ Q₁ ^ 2 := hQ₁_sq
              _ < (m : ℝ) ^ 2 := by nlinarith
          exact hsupp m (Or.inr (Or.inr (Nat.cast_lt.mp hsq_r)))
        · exact hsupp m (Or.inr (Or.inl hev))
      · intro d hd1
        rw [Fin.sum_univ_one]
        have hmem : ((d, 1) : ℕ × ℕ) ∈ d.divisorsAntidiagonal :=
          Nat.mem_divisorsAntidiagonal.mpr ⟨mul_one d, by omega⟩
        rw [Finset.sum_eq_single (d, 1)]
        · simp [δ₁]
        · intro mn hmn hne
          have h2_ne : mn.2 ≠ 1 := by
            intro h2
            rcases Nat.mem_divisorsAntidiagonal.mp hmn with ⟨hmul, _⟩
            rw [h2, mul_one] at hmul
            exact hne (Prod.ext hmul h2)
          simp [δ₁, h2_ne]
        · intro hnot; exact absurd hmem hnot
    · have hQ₂_sq : (D : ℝ) ≤ Q₂ ^ 2 := by
        have hlt : Q₁ ^ 2 < Q₁ * Q₂ := by linarith
        have hQ₁_pos : 0 < Q₁ := lt_of_lt_of_le zero_lt_one hQ₁
        have hQ12 : Q₁ < Q₂ := by nlinarith
        nlinarith
      refine ⟨fun _ => δ₁, fun _ => w, ?_, ?_⟩
      · intro _
        refine ⟨hδ₁_props Q₁ hQ₁, fun n => ⟨habs n, ?_⟩⟩
        rintro (hn0 | hgt | hev)
        · exact hsupp n (Or.inl hn0)
        · have hsq_r : (D : ℝ) < ((n ^ 2 : ℕ) : ℝ) := by
            push_cast
            calc (D : ℝ) ≤ Q₂ ^ 2 := hQ₂_sq
              _ < (n : ℝ) ^ 2 := by nlinarith
          exact hsupp n (Or.inr (Or.inr (Nat.cast_lt.mp hsq_r)))
        · exact hsupp n (Or.inr (Or.inl hev))
      · intro d hd1
        rw [Fin.sum_univ_one]
        have hmem : ((1, d) : ℕ × ℕ) ∈ d.divisorsAntidiagonal :=
          Nat.mem_divisorsAntidiagonal.mpr ⟨one_mul d, by omega⟩
        rw [Finset.sum_eq_single (1, d)]
        · simp [δ₁]
        · intro mn hmn hne
          have h1_ne : mn.1 ≠ 1 := by
            intro h1
            rcases Nat.mem_divisorsAntidiagonal.mp hmn with ⟨hmul, _⟩
            rw [h1, one_mul] at hmul
            exact hne (Prod.ext h1 hmul)
          simp [δ₁, h1_ne]
        · intro hnot; exact absurd hmem hnot

/-- Concrete nontrivial 1-step Brun lower-bound weight on `pascadiBaseSupport D₀` (`d = 1` gives
`+1`, odd primes `d < P₀` with `d ^ 2 ≤ D₀` give `-1`). -/
def pascadiOneStepLowerWeight (P₀ D₀ d : ℕ) : ℝ :=
  if d = 1 ∧ 1 ≤ D₀ then 1
  else if d % 2 = 1 ∧ Nat.Prime d ∧ d < P₀ ∧ d ^ 2 ≤ D₀ then -1
  else 0

/-- Concrete nontrivial 1-step upper-bound product weight on `InPascadiDWellNat D_j` (`d = 1` or
odd prime `d` with `d ^ 2 ≤ D_j` gives `+1`). -/
def pascadiOneStepCollarUpperWeight (D_j d : ℕ) : ℝ :=
  if d % 2 = 1 ∧ ((d = 1 ∧ 1 ≤ D_j) ∨ (Nat.Prime d ∧ d ^ 2 ≤ D_j)) then 1 else 0

/-- **Structural Non-Vacuity Witness for `siftedTwinCandidates_ge_of_pascadiProductWeights`**:
Certifies that on `pascadiCollarPartition K_col N`, `pascadiBaseLevel ε_P N`, and
`pascadiCollarLevel K_col ε_P N`, the nontrivial 1-step Brun weights `pascadiOneStepLowerWeight`
and `pascadiOneStepCollarUpperWeight` satisfy all pointwise divisibility and `D_well` support
hypotheses of `siftedTwinCandidates_ge_of_pascadiProductWeights`. (Note: 1-step Brun has negative
asymptotic main-term density `1 - ∑_{3 ≤ p < P₀} 1/(p-1) < 0` for `P₀ > 11`; achieving the positive
Buchstab density `0.6244 W` in the master theorem requires multi-step Rosser–Iwaniec linear-sieve
weights with `2 ≤ ε_P * K_col`.) -/
theorem eventually_pascadiProductWeights_concrete_witness_nonvacuous
    {K_col : ℕ} {ε_P : ℝ} (hK : 1 ≤ K_col) (hεP_pos : 0 < ε_P) (hεP_hi : ε_P ≤ 1 / 100) :
    ∀ᶠ N : ℕ in Filter.atTop,
      let P := pascadiCollarPartition K_col N
      let z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
      let D₀ := pascadiBaseLevel ε_P N
      let D_col := pascadiCollarLevel K_col ε_P N
      let lamMinus := pascadiOneStepLowerWeight (P 0) D₀
      let lamProd := fun j => pascadiOneStepCollarUpperWeight (D_col j)
      3 ≤ P 0 ∧ P K_col = z ∧ (∀ j < K_col, P j ≤ P (j + 1)) ∧
      lamMinus 1 = 1 ∧
      IsOddSplitWellFactorable 1 (D₀ : ℝ) lamMinus ∧
      (∀ d : ℕ, ¬ InPascadiDWellNat D₀ d → lamMinus d = 0) ∧
      (∀ j ∈ Finset.range K_col, IsOddSplitWellFactorable 1 (D_col j : ℝ) (lamProd j)) ∧
      (∀ j ∈ Finset.range K_col, ∀ d : ℕ, ¬ InPascadiDWellNat (D_col j) d → lamProd j d = 0) ∧
      (∀ p ∈ (Finset.Ioc z N).filter Nat.Prime,
        (∑ d ∈ pascadiBaseSupport D₀, if d ∣ (p + 2) then lamMinus d else 0) ≤
          if IsRough (P 0) (p + 2) then (1 : ℝ) else 0) ∧
      (∀ j ∈ Finset.range K_col,
        ∀ p₁ ∈ (Finset.Ico (P j) (P (j + 1))).filter Nat.Prime,
        ∀ p ∈ (Finset.Ioc z N).filter Nat.Prime,
          (0 : ℝ) ≤ ∑ c ∈ pascadiQuotientSupport (D_col j) p₁,
            if p₁ * c ∣ (p + 2) then lamProd j (p₁ * c) else 0) ∧
      (∀ j ∈ Finset.range K_col,
        ∀ p₁ ∈ (Finset.Ico (P j) (P (j + 1))).filter Nat.Prime,
        ∀ p ∈ siftedTwinPrimeCollarSlice p₁ z N,
          (1 : ℝ) ≤ ∑ c ∈ pascadiQuotientSupport (D_col j) p₁,
            if p₁ * c ∣ (p + 2) then lamProd j (p₁ * c) else 0) := by
  have hr27 : Tendsto (fun N : ℕ => (N : ℝ) ^ (27 / 100 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 27 / 100)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_pascadiCollarPartition_and_levels_valid hK hεP_pos hεP_hi,
    (hr27.eventually_ge_atTop (3 : ℕ)).mono fun _ h => Nat.le_floor h]
    with N ⟨hP0_3, hPK, hPmono, hD0_1, hP0_sq, hcol_all⟩ hz3
  dsimp only
  set P := pascadiCollarPartition K_col N
  set z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
  set D₀ := pascadiBaseLevel ε_P N
  set D_col := pascadiCollarLevel K_col ε_P N
  set lamMinus := pascadiOneStepLowerWeight (P 0) D₀
  set lamProd := fun j => pascadiOneStepCollarUpperWeight (D_col j)
  have hlamMinus_1 : lamMinus 1 = 1 := by
    dsimp [lamMinus, pascadiOneStepLowerWeight]; rw [ite_true ⟨rfl, hD0_1⟩]
  have hprime_in_well : ∀ {D q : ℕ}, Nat.Prime q → q ^ 2 ≤ D → InPascadiDWellNat D q := by
    intro D q hq hq_sq
    have hmul1 : InPascadiDWellNat D (q * 1) := by
      refine (inPascadiDWellNat_mul_prime_iff hq le_rfl ?_).mpr ⟨hq_sq, ?_⟩
      · intro r hr hd; exact absurd (Nat.dvd_one.mp hd) hr.ne_one
      · have hq_le_D : q ≤ D := by
          calc q = q * 1 := (mul_one q).symm
            _ ≤ q * q := Nat.mul_le_mul_left q hq.pos
            _ = q ^ 2 := (sq q).symm
            _ ≤ D := hq_sq
        exact inPascadiDWellNat_one (Nat.div_pos hq_le_D hq.pos)
    simpa using hmul1
  have hwf_base : IsOddSplitWellFactorable 1 (D₀ : ℝ) lamMinus := by
    refine isOddSplitWellFactorable_one_of_sq_le hD0_1 ?_ ?_
    · intro d; dsimp [lamMinus, pascadiOneStepLowerWeight]; split_ifs <;> norm_num
    · rintro d (rfl | hev | hsq_gt)
      · simp [lamMinus, pascadiOneStepLowerWeight]
      · have hne1 : d ≠ 1 := by intro h1; subst h1; exact absurd hev (by decide)
        have hmod0 : d % 2 = 0 := Nat.even_iff.mp hev
        dsimp [lamMinus, pascadiOneStepLowerWeight]
        rw [ite_false (fun h => hne1 h.1), ite_false (fun h => by omega)]
      · have hne1 : d ≠ 1 := by intro h1; subst h1; omega
        dsimp [lamMinus, pascadiOneStepLowerWeight]
        rw [ite_false (fun h => hne1 h.1), ite_false (fun h => by omega)]
  have hsupp_base : ∀ d : ℕ, ¬ InPascadiDWellNat D₀ d → lamMinus d = 0 := by
    intro d hnot
    dsimp [lamMinus, pascadiOneStepLowerWeight]
    rw [ite_false (fun ⟨hd1, _⟩ => hnot (hd1 ▸ inPascadiDWellNat_one hD0_1)),
      ite_false (fun ⟨_, hpr, _, hsq⟩ => hnot (hprime_in_well hpr hsq))]
  have hwf_col : ∀ j ∈ Finset.range K_col, IsOddSplitWellFactorable 1 (D_col j : ℝ) (lamProd j) := by
    intro j hj
    have hDj1 := (hcol_all j hj).1
    refine isOddSplitWellFactorable_one_of_sq_le hDj1 ?_ ?_
    · intro d; dsimp [lamProd, pascadiOneStepCollarUpperWeight]; split_ifs <;> norm_num
    · rintro d (rfl | hev | hsq_gt)
      · simp [lamProd, pascadiOneStepCollarUpperWeight]
      · have hmod0 : d % 2 = 0 := Nat.even_iff.mp hev
        dsimp [lamProd, pascadiOneStepCollarUpperWeight]
        rw [ite_false (fun h => by omega)]
      · dsimp [lamProd, pascadiOneStepCollarUpperWeight]
        apply ite_false
        rintro ⟨_, ⟨rfl, _⟩ | ⟨_, hsq⟩⟩ <;> omega
  have hsupp_col : ∀ j ∈ Finset.range K_col,
      ∀ d : ℕ, ¬ InPascadiDWellNat (D_col j) d → lamProd j d = 0 := by
    intro j hj d hnot
    dsimp [lamProd, pascadiOneStepCollarUpperWeight]
    apply ite_false
    rintro ⟨_, ⟨rfl, hDj1⟩ | ⟨hpr, hsq⟩⟩
    · exact hnot (inPascadiDWellNat_one hDj1)
    · exact hnot (hprime_in_well hpr hsq)
  have hlow : ∀ p ∈ (Finset.Ioc z N).filter Nat.Prime,
      (∑ d ∈ pascadiBaseSupport D₀, if d ∣ (p + 2) then lamMinus d else 0) ≤
        if IsRough (P 0) (p + 2) then (1 : ℝ) else 0 := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp_ioc, hp_pr⟩
    have hp_gt2 : 2 < p := lt_of_le_of_lt (by omega : 2 ≤ z) (Finset.mem_Ioc.mp hp_ioc).1
    have hp_odd : p % 2 = 1 := hp_pr.eq_two_or_odd.resolve_left (by omega)
    have hp2_odd : (p + 2) % 2 = 1 := by omega
    have h1_mem : 1 ∈ pascadiBaseSupport D₀ :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hD0_1⟩, by decide, inPascadiDWellNat_one hD0_1⟩
    rw [← Finset.add_sum_erase _ _ h1_mem]
    have h1_val : (if 1 ∣ (p + 2) then lamMinus 1 else 0) = 1 := by simp [hlamMinus_1]
    rw [h1_val]
    by_cases hR : IsRough (P 0) (p + 2)
    · rw [ite_true hR]
      have hrest_zero :
          (∑ d ∈ (pascadiBaseSupport D₀).erase 1, if d ∣ (p + 2) then lamMinus d else 0) = 0 := by
        refine Finset.sum_eq_zero fun d hd => ?_
        have hd_ne1 : d ≠ 1 := (Finset.mem_erase.mp hd).1
        by_cases hdvd : d ∣ (p + 2)
        · rw [ite_true hdvd]
          dsimp [lamMinus, pascadiOneStepLowerWeight]
          rw [ite_false (fun h => hd_ne1 h.1)]
          apply ite_false
          rintro ⟨_, hpr_d, hlt_P0, _⟩
          exact not_le_of_gt hlt_P0 (hR d hpr_d hdvd)
        · rw [ite_false hdvd]
      linarith only [hrest_zero]
    · rw [ite_false hR]
      unfold IsRough at hR
      push Not at hR
      rcases hR with ⟨q, hq_pr, hq_dvd, hq_lt⟩
      have hq_odd : q % 2 = 1 := by
        rcases hq_pr.eq_two_or_odd with rfl | hodd
        · rcases hq_dvd with ⟨k, hk⟩; omega
        · exact hodd
      have hq_sq_le : q ^ 2 ≤ D₀ := (Nat.pow_le_pow_left hq_lt.le 2).trans hP0_sq
      have hq_well : InPascadiDWellNat D₀ q := hprime_in_well hq_pr hq_sq_le
      have hq_mem_erase : q ∈ (pascadiBaseSupport D₀).erase 1 :=
        Finset.mem_erase.mpr ⟨hq_pr.ne_one,
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq_pr.pos, hq_well.le hD0_1⟩, hq_odd, hq_well⟩⟩
      have hrest_nonpos : ∀ d ∈ (pascadiBaseSupport D₀).erase 1,
          (if d ∣ (p + 2) then lamMinus d else 0) ≤ 0 := by
        intro d hd
        have hd_ne1 : d ≠ 1 := (Finset.mem_erase.mp hd).1
        dsimp [lamMinus, pascadiOneStepLowerWeight]
        split_ifs with h1 h2 h3
        · exact absurd h2.1 hd_ne1
        · norm_num
        · norm_num
        · norm_num
      have hq_val : (if q ∣ (p + 2) then lamMinus q else 0) = -1 := by
        rw [ite_true hq_dvd]
        dsimp [lamMinus, pascadiOneStepLowerWeight]
        rw [ite_false (fun h => hq_pr.ne_one h.1), ite_true ⟨hq_odd, hq_pr, hq_lt, hq_sq_le⟩]
      have hsum_le_q :
          (∑ d ∈ (pascadiBaseSupport D₀).erase 1, if d ∣ (p + 2) then lamMinus d else 0) ≤ -1 := by
        rw [← Finset.add_sum_erase _ _ hq_mem_erase, hq_val]
        have hrem_le :
            (∑ d ∈ ((pascadiBaseSupport D₀).erase 1).erase q,
              if d ∣ (p + 2) then lamMinus d else 0) ≤ 0 :=
          Finset.sum_nonpos fun d hd => hrest_nonpos d (Finset.mem_of_mem_erase hd)
        linarith only [hrem_le]
      linarith only [hsum_le_q]
  have hhigh_nn : ∀ j ∈ Finset.range K_col,
      ∀ p₁ ∈ (Finset.Ico (P j) (P (j + 1))).filter Nat.Prime,
      ∀ p ∈ (Finset.Ioc z N).filter Nat.Prime,
        (0 : ℝ) ≤ ∑ c ∈ pascadiQuotientSupport (D_col j) p₁,
          if p₁ * c ∣ (p + 2) then lamProd j (p₁ * c) else 0 := by
    intro j _ p₁ _ p _
    refine Finset.sum_nonneg fun c _ => ?_
    dsimp [lamProd, pascadiOneStepCollarUpperWeight]
    split_ifs <;> norm_num
  have hhigh_one : ∀ j ∈ Finset.range K_col,
      ∀ p₁ ∈ (Finset.Ico (P j) (P (j + 1))).filter Nat.Prime,
      ∀ p ∈ siftedTwinPrimeCollarSlice p₁ z N,
        (1 : ℝ) ≤ ∑ c ∈ pascadiQuotientSupport (D_col j) p₁,
          if p₁ * c ∣ (p + 2) then lamProd j (p₁ * c) else 0 := by
    intro j hj p₁ hp₁ p hp
    rcases (hcol_all j hj).2 p₁ hp₁ with ⟨hp₁_sq, _⟩
    rcases Finset.mem_filter.mp hp₁ with ⟨hp₁_ico, hp₁_pr⟩
    have hP0_le_Pj : P 0 ≤ P j := by
      have : ∀ m ≤ K_col, P 0 ≤ P m := by
        intro m hm
        induction m with
        | zero => exact le_rfl
        | succ k ih => exact (ih (Nat.le_of_succ_le hm)).trans (hPmono k (Nat.lt_of_succ_le hm))
      exact this j (le_of_lt (Finset.mem_range.mp hj))
    have hp₁_ge3 : 3 ≤ p₁ := hP0_3.trans (hP0_le_Pj.trans (Finset.mem_Ico.mp hp₁_ico).1)
    have hp₁_odd : p₁ % 2 = 1 := hp₁_pr.eq_two_or_odd.resolve_left (by omega)
    have hp₁_div_pos : 1 ≤ D_col j / p₁ := by
      rw [Nat.le_div_iff_mul_le hp₁_pr.pos]
      calc 1 * p₁ ≤ p₁ * p₁ := Nat.mul_le_mul_right p₁ hp₁_pr.pos
        _ = p₁ ^ 2 := (sq p₁).symm
        _ ≤ D_col j := hp₁_sq
    have h1_in_q : 1 ∈ pascadiQuotientSupport (D_col j) p₁ := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hp₁_div_pos⟩, by decide,
        squarefree_one, ?_, ?_⟩
      · intro q hq hd; exact absurd (Nat.dvd_one.mp hd) hq.ne_one
      · simpa using hprime_in_well hp₁_pr hp₁_sq
    have hp₁_dvd_p2 : p₁ ∣ (p + 2) := by
      have hmin_eq : (p + 2).minFac = p₁ := (Finset.mem_filter.mp hp).2.2
      rw [← hmin_eq]; exact Nat.minFac_dvd (p + 2)
    have hterm1 :
        (if p₁ * 1 ∣ (p + 2) then lamProd j (p₁ * 1) else 0) = 1 := by
      rw [mul_one, ite_true hp₁_dvd_p2]
      dsimp [lamProd, pascadiOneStepCollarUpperWeight]
      rw [ite_true ⟨hp₁_odd, Or.inr ⟨hp₁_pr, hp₁_sq⟩⟩]
    rw [← Finset.add_sum_erase _ _ h1_in_q, hterm1]
    have hrest_nn :
        0 ≤ ∑ c ∈ (pascadiQuotientSupport (D_col j) p₁).erase 1,
          if p₁ * c ∣ (p + 2) then lamProd j (p₁ * c) else 0 := by
      refine Finset.sum_nonneg fun c _ => ?_
      dsimp [lamProd, pascadiOneStepCollarUpperWeight]
      split_ifs <;> norm_num
    linarith only [hrest_nn]
  exact ⟨hP0_3, hPK, hPmono, hlamMinus_1, hwf_base, hsupp_base, hwf_col, hsupp_col,
    hlow, hhigh_nn, hhigh_one⟩

/-! #### Section 5B: Explicit One-Way vs. Converse Centered-Collar Transfer & Exact
Reverse-Engineered Centered-Collar Parity Equivalence -/

/-- **One-Way Sufficiency From Centered `Δ_collar` to Un-Centered `M₁ + ∑ R_k`**:
When `roughOneVarLiouvilleModel ≤ -c_hi * W` (e.g. `c_hi = 85 / 1000` unconditionally) and
`|regimeIOneVarLiouvilleModel| ≤ ε_I * W`, `Δ_collar ≤ κ_c * W` implies
`crossingCollarShiftedPrimeSum + M₁ ≤ (κ_c - c_hi + ε_I) * W`. -/
theorem crossingCollarPrimeSum_le_of_centeredDiscrepancy
    {C₂ W c_hi ε_I κ_c : ℝ} {z E₀ D N : ℕ}
    (hE₀ : 1 ≤ E₀) (hD : 2 ≤ D)
    (hrough_hi : roughOneVarLiouvilleModel C₂ z D N ≤ -c_hi * W)
    (hregI_abs : |regimeIOneVarLiouvilleModel C₂ z E₀ D N| ≤ ε_I * W)
    (hcent : centeredCrossingCollarPrimeDiscrepancy C₂ z E₀ D N ≤ κ_c * W) :
    crossingCollarShiftedPrimeSum z E₀ D N + crossingCollarMOnePrimeSum z E₀ D N ≤
      (κ_c - c_hi + ε_I) * W := by
  have hdecomp := crossingCollarPrimeSum_eq_roughModel_sub_regIModel_add_centeredDiscrepancy
    C₂ z N hE₀ hD
  have hregI_lo : -(ε_I * W) ≤ regimeIOneVarLiouvilleModel C₂ z E₀ D N :=
    (abs_le.mp hregI_abs).1
  have hrew : -c_hi * W - -(ε_I * W) + κ_c * W = (κ_c - c_hi + ε_I) * W := by ring
  linarith only [hdecomp, hrough_hi, hregI_lo, hcent, hrew]

/-- **Converse Direction From Un-Centered `M₁ + ∑ R_k` to Centered `Δ_collar` (Explicit Model
Lower-Bound Dependence)**:
Shows why `roughOneVarLiouvilleModel ≤ -0.085 * W` alone does **not** make `Δ_collar ≤ 0.086 * W`
and `M₁ + ∑ R_k ≤ 0.001 * W` equivalent at identical constants: passing from
`M₁ + ∑ R_k ≤ κ_u * W` back to `Δ_collar` requires a **lower bound**
`-c_lo * W ≤ roughOneVarLiouvilleModel` and yields the relaxed threshold
`Δ_collar ≤ (κ_u + c_lo + ε_I) * W` (incurring the gap `(c_lo - c_hi) * W`). -/
theorem centeredCrossingCollarPrimeDiscrepancy_le_of_crossingCollarPrimeSum
    {C₂ W c_lo ε_I κ_u : ℝ} {z E₀ D N : ℕ}
    (hE₀ : 1 ≤ E₀) (hD : 2 ≤ D)
    (hrough_lo : -c_lo * W ≤ roughOneVarLiouvilleModel C₂ z D N)
    (hregI_abs : |regimeIOneVarLiouvilleModel C₂ z E₀ D N| ≤ ε_I * W)
    (hunc : crossingCollarShiftedPrimeSum z E₀ D N + crossingCollarMOnePrimeSum z E₀ D N ≤
      κ_u * W) :
    centeredCrossingCollarPrimeDiscrepancy C₂ z E₀ D N ≤ (κ_u + c_lo + ε_I) * W := by
  have hdecomp := crossingCollarPrimeSum_eq_roughModel_sub_regIModel_add_centeredDiscrepancy
    C₂ z N hE₀ hD
  have hregI_hi : regimeIOneVarLiouvilleModel C₂ z E₀ D N ≤ ε_I * W :=
    (abs_le.mp hregI_abs).2
  have hrew : κ_u * W - (-c_lo * W) + ε_I * W = (κ_u + c_lo + ε_I) * W := by ring
  linarith only [hdecomp, hrough_lo, hregI_hi, hunc, hrew]

/-- **Exact Reverse-Engineered Quarter-Rough Identity for `centeredCrossingCollarPrimeDiscrepancy`**:
Connects `centeredCrossingCollarPrimeDiscrepancy` directly to
`two_mul_twinPrimes_eq_sieveSurplus_sub_roughPartSlices_sub_regI_sub_mOne`
(`SplitWellFactorableAndReverseTwinLowerBound.lean:69–82`): for `2 ≤ z`, `1 ≤ E₀`, `z ≤ D`,
and `N + 2 < z ^ 4`,
`2 * |T(D, N)| = (|S(z, D, N)| - 2 * |S_{Ω=3}(z, D, N)| - M_rough) - Δ_collar - (∑_{k=0}^3 RegI_k - M_RegI)`. -/
theorem two_mul_twinPrimes_eq_sieveSurplus_sub_roughModel_sub_centeredCollar_sub_regIDiscrepancy
    (C₂ : ℝ) {z E₀ D N : ℕ} (hz : 2 ≤ z) (hE₀ : 1 ≤ E₀) (hD : z ≤ D) (hN : N + 2 < z ^ 4) :
    2 * ((twinPrimesInWindow D N).card : ℝ) =
      (((siftedTwinCandidates z D N).card : ℝ) -
        2 * ((siftedTriprimeShifts z D N).card : ℝ) -
        roughOneVarLiouvilleModel C₂ z D N) -
      centeredCrossingCollarPrimeDiscrepancy C₂ z E₀ D N -
      ((regimeIShiftedPrimeSlice 0 z E₀ D N +
          regimeIShiftedPrimeSlice 1 z E₀ D N +
          regimeIShiftedPrimeSlice 2 z E₀ D N +
          regimeIShiftedPrimeSlice 3 z E₀ D N) -
        regimeIOneVarLiouvilleModel C₂ z E₀ D N) := by
  have hrev := two_mul_twinPrimes_eq_sieveSurplus_sub_roughPartSlices_sub_regI_sub_mOne
    hz hE₀ hD hN
  have h4 := crossingCollarShiftedPrimeSum_eq_sum_roughPartSlices
    (E₀ := E₀) (D := D) (by omega : 1 ≤ z) hN
  have hcent := crossingCollarPrimeSum_eq_roughModel_sub_regIModel_add_centeredDiscrepancy
    C₂ z N hE₀ (by omega : 2 ≤ D)
  linarith only [hrev, h4, hcent]

/-- **Reverse Parity Obstruction on `centeredCrossingCollarPrimeDiscrepancy`**:
Under sieve surplus `c_net * W - E_sieve ≤ |S| - 2 * |S_{Ω=3}|`, unconditional 1-variable baseline
`roughOneVarLiouvilleModel ≤ -c_rough * W` (`c_rough = 85 / 1000`), and Regime-I centered bound
`|∑ RegI_k - M_RegI| ≤ δ_I * W`, any twin-prime deficit `|twinPrimesInWindow D N| ≤ τ * W` forces
`centeredCrossingCollarPrimeDiscrepancy ≥ (c_net + c_rough - 2 * τ - δ_I) * W - E_sieve`
(e.g. `≥ (0.090 - δ_I) * W - E_sieve > 0.086 * W` when `τ = 0`). Thus `Δ_collar ≤ 0.086 * W`
cannot be established via the 4-term parity-slice identity without circularly lower-bounding `|T|`;
instead it must be bounded on the composite-only `(M, r)` domain formalized in Section 5C below. -/
theorem centeredCollar_lower_bound_of_twinPrimes_upper_bound
    (C₂ : ℝ) {z E₀ D N : ℕ} (hz : 2 ≤ z) (hE₀ : 1 ≤ E₀) (hD : z ≤ D) (hN : N + 2 < z ^ 4)
    {W c_net c_rough τ δ_I E_sieve : ℝ}
    (hsieve : c_net * W - E_sieve ≤
      ((siftedTwinCandidates z D N).card : ℝ) -
        2 * ((siftedTriprimeShifts z D N).card : ℝ))
    (hrough : roughOneVarLiouvilleModel C₂ z D N ≤ -c_rough * W)
    (hregI : |(regimeIShiftedPrimeSlice 0 z E₀ D N +
        regimeIShiftedPrimeSlice 1 z E₀ D N +
        regimeIShiftedPrimeSlice 2 z E₀ D N +
        regimeIShiftedPrimeSlice 3 z E₀ D N) -
      regimeIOneVarLiouvilleModel C₂ z E₀ D N| ≤ δ_I * W)
    (htwin_hi : ((twinPrimesInWindow D N).card : ℝ) ≤ τ * W) :
    (c_net + c_rough - 2 * τ - δ_I) * W - E_sieve ≤
      centeredCrossingCollarPrimeDiscrepancy C₂ z E₀ D N := by
  have hid :=
    two_mul_twinPrimes_eq_sieveSurplus_sub_roughModel_sub_centeredCollar_sub_regIDiscrepancy
      C₂ hz hE₀ hD hN
  have hregI_hi := (abs_le.mp hregI).2
  have hrew : c_net * W - E_sieve - (-c_rough * W) - 2 * (τ * W) - δ_I * W =
      (c_net + c_rough - 2 * τ - δ_I) * W - E_sieve := by ring
  linarith only [hid, hsieve, hrough, hregI_hi, htwin_hi, hrew]

/-! #### Section 5C: Twin-Prime-Free Composite `(M, r)` Decomposition of
`centeredCrossingCollarPrimeDiscrepancy` at `R₃ = 0` (`N + 2 ≤ E₀ * z ^ 3`) -/

/-- **1-Variable `< z`-Smooth (`roughOmega z n = 0`) Regime-I Zero-Slice Model**:
Sums `(hyperbolaRegimeI z E₀ n : ℝ) * localTwinWeight C₂ n` over odd `< z`-smooth integers
`n ∈ (D + 2, N + 2]` (`roughOmega z n = 0`). -/
def regimeIOneVarZeroSliceModel (C₂ : ℝ) (z E₀ D N : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Ioc (D + 2) (N + 2)).filter (fun n => n % 2 = 1 ∧ roughOmega z n = 0),
    (hyperbolaRegimeI z E₀ n : ℝ) * localTwinWeight C₂ n

/-- **Centered `< z`-Smooth (`roughOmega z n = 0`) Short-Modulus Regime-I Discrepancy**:
Measures `(1_{n - 2 ∈ ℙ} - localTwinWeight C₂ n)` weighted by `hyperbolaRegimeI z E₀ n` across odd
`< z`-smooth composite integers `n ∈ (D + 2, N + 2]`. -/
def centeredRegimeIZeroSliceDiscrepancy (C₂ : ℝ) (z E₀ D N : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Ioc (D + 2) (N + 2)).filter (fun n => n % 2 = 1 ∧ roughOmega z n = 0),
    (hyperbolaRegimeI z E₀ n : ℝ) *
      ((if Nat.Prime (n - 2) then (1 : ℝ) else 0) - localTwinWeight C₂ n)

/-- **1-Variable Repeated-Rough-Prime Diagonal Model `bilinearR2DiagOneVarModel`**:
Sums `(oddHyperbolaRegimeII z E₀ n : ℝ) * localTwinWeight C₂ n` over odd `n ∈ (D + 2, N + 2]` with
`roughOmega z n = 2` and `(maxPrimeFac n) ^ 2 ∣ n`. -/
def bilinearR2DiagOneVarModel (C₂ : ℝ) (z E₀ D N : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Ioc (D + 2) (N + 2)).filter
      (fun n => n % 2 = 1 ∧ roughOmega z n = 2 ∧ (maxPrimeFac n) ^ 2 ∣ n),
    (oddHyperbolaRegimeII z E₀ n : ℝ) * localTwinWeight C₂ n

/-- **Strict Compositeness on `regimeIShiftedPrimeSlice 0` / `centeredRegimeIZeroSliceDiscrepancy`**:
When `2 ≤ z` and `z ≤ D`, every `n > D + 2` with `roughOmega z n = 0` is `< z`-smooth while `n > z`,
so `¬ Nat.Prime n` (`n - 2` is **never** a twin prime). -/
theorem not_prime_of_mem_regimeIZeroSlice
    {z D n : ℕ} (_hz : 2 ≤ z) (hD : z ≤ D) (hn_gt : D + 2 < n) (hω0 : roughOmega z n = 0) :
    ¬ Nat.Prime n := by
  intro hpr
  have hzn : z ≤ n := by omega
  have hrough : IsRough z n := by
    intro q hq hdvd
    have hqn := ((Nat.dvd_prime hpr).mp hdvd).resolve_left hq.ne_one
    omega
  rw [roughOmega_eq_bigOmega_of_isRough hrough] at hω0
  unfold bigOmega at hω0
  rw [Nat.primeFactorsList_prime hpr] at hω0
  simp at hω0

/-- **Strict Compositeness on `crossingCollarR12BilinearSum` / `centeredBilinearR12Discrepancy`**:
Whenever `1 ≤ E₀`, `E₀ < M`, and `Nat.Prime r`, `M ≥ 2` and `r ≥ 2`, so `¬ Nat.Prime (M * r)`
(`M * r - 2` is **never** a twin prime). -/
theorem not_prime_mul_of_mem_bilinearR12Support
    {E₀ M r : ℕ} (hE₀ : 1 ≤ E₀) (hM : E₀ < M) (hr : Nat.Prime r) :
    ¬ Nat.Prime (M * r) := by
  have hM2 : 2 ≤ M := by omega
  exact Nat.not_prime_mul (by omega : M ≠ 1) hr.ne_one

/-- Exact centering decomposition of `regimeIShiftedPrimeSlice 0` (`2 ≤ D`). -/
theorem regimeIShiftedPrimeSlice_zero_eq_model_add_centeredDiscrepancy
    (C₂ : ℝ) {z E₀ D N : ℕ} (hD : 2 ≤ D) :
    regimeIShiftedPrimeSlice 0 z E₀ D N =
      regimeIOneVarZeroSliceModel C₂ z E₀ D N +
        centeredRegimeIZeroSliceDiscrepancy C₂ z E₀ D N := by
  let S₀ := (Finset.Ioc (D + 2) (N + 2)).filter (fun n => n % 2 = 1 ∧ roughOmega z n = 0)
  have hprime_bij :
      regimeIShiftedPrimeSlice 0 z E₀ D N =
        ∑ n ∈ S₀, (hyperbolaRegimeI z E₀ n : ℝ) * (if Nat.Prime (n - 2) then (1 : ℝ) else 0) := by
    unfold regimeIShiftedPrimeSlice
    have hfilt :
        (∑ n ∈ S₀, (hyperbolaRegimeI z E₀ n : ℝ) *
            (if Nat.Prime (n - 2) then (1 : ℝ) else 0)) =
          ∑ n ∈ S₀.filter (fun n => Nat.Prime (n - 2)), (hyperbolaRegimeI z E₀ n : ℝ) := by
      conv_rhs => rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases h : Nat.Prime (n - 2) <;> simp [h]
    rw [hfilt]
    refine Finset.sum_bij (fun p _ => p + 2) ?_ ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hp_ioc, hp_pr, hω0⟩
      rcases Finset.mem_Ioc.mp hp_ioc with ⟨hDp, hpN⟩
      have hp_odd : p % 2 = 1 := hp_pr.eq_two_or_odd.resolve_left (by omega)
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, ⟨by omega, hω0⟩⟩, ?_⟩
      simpa using hp_pr
    · intro p₁ _ p₂ _ heq; change p₁ + 2 = p₂ + 2 at heq; omega
    · intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hn_S, hn_pr⟩
      rcases Finset.mem_filter.mp hn_S with ⟨hn_ioc, _, hω0⟩
      rcases Finset.mem_Ioc.mp hn_ioc with ⟨hDn, hnN⟩
      have hsub_add : n - 2 + 2 = n := by omega
      refine ⟨n - 2, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, hn_pr, ?_⟩,
        hsub_add⟩
      rwa [hsub_add]
    · intro _ _; rfl
  rw [hprime_bij]
  unfold regimeIOneVarZeroSliceModel centeredRegimeIZeroSliceDiscrepancy
  dsimp [S₀] at *
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => by ring

private lemma roughOmega_prime_eq_one_of_ge {z r : ℕ} (hr : Nat.Prime r) (hzr : z ≤ r) :
    roughOmega z r = 1 := by
  have hrough : IsRough z r := by
    intro p hp hpr
    have heq := ((Nat.dvd_prime hr).mp hpr).resolve_left hp.ne_one
    omega
  rw [roughOmega_eq_bigOmega_of_isRough hrough]
  unfold bigOmega
  rw [Nat.primeFactorsList_prime hr]
  rfl

/-- **Exact Finite 1-Variable Bilinear Decomposition of `M_rough - M_RegI` at `R₃ = 0`
(`N + 2 ≤ E₀ * z ^ 3`)**:
Whenever `3 ≤ z`, `1 ≤ E₀`, `2 ≤ D`, and `N + 2 ≤ E₀ * z ^ 3` (not requiring `N + 2 < z ^ 4`),
`roughOneVarLiouvilleModel C₂ z D N - regimeIOneVarLiouvilleModel C₂ z E₀ D N =
  -regimeIOneVarZeroSliceModel C₂ z E₀ D N + bilinearR12OneVarModel C₂ z E₀ D N +
   bilinearR2DiagOneVarModel C₂ z E₀ D N` with zero approximation error. -/
theorem roughOneVarLiouvilleModel_sub_regIModel_eq_bilinearR12_at_R3Zero
    (C₂ : ℝ) {z E₀ D N : ℕ}
    (hz : 3 ≤ z) (hE₀ : 1 ≤ E₀) (hD : 2 ≤ D) (hR3 : N + 2 ≤ E₀ * z ^ 3) :
    roughOneVarLiouvilleModel C₂ z D N - regimeIOneVarLiouvilleModel C₂ z E₀ D N =
      -regimeIOneVarZeroSliceModel C₂ z E₀ D N +
        bilinearR12OneVarModel C₂ z E₀ D N +
        bilinearR2DiagOneVarModel C₂ z E₀ D N := by
  let OddWin := (Finset.Ioc (D + 2) (N + 2)).filter (fun n => n % 2 = 1)
  -- Step 1: Rewrite `M_rough - M_RegI` as `∑ n ∈ OddWin, oddHyperbolaRegimeII z E₀ n * localTwinWeight C₂ n`:
  have hregI_eq :
      regimeIOneVarLiouvilleModel C₂ z E₀ D N =
        ∑ n ∈ OddWin, (hyperbolaRegimeI z E₀ n : ℝ) * localTwinWeight C₂ n := by
    unfold regimeIOneVarLiouvilleModel
    have hper_e : ∀ e ∈ smoothShortOddModuli z E₀,
        (∑ m ∈ (Finset.Ioc ((D + 2) / e) ((N + 2) / e)).filter (fun m => m % 2 = 1),
          (liouvilleSign m : ℝ) * localTwinWeight C₂ (e * m)) =
        ∑ n ∈ OddWin,
          if e ∣ n then (liouvilleSign (n / e) : ℝ) * localTwinWeight C₂ n else 0 := by
      intro e he
      unfold smoothShortOddModuli at he
      rcases Finset.mem_filter.mp he with ⟨he_icc, he_odd, _⟩
      have he1 : 1 ≤ e := (Finset.mem_Icc.mp he_icc).1
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun m _ => e * m) ?_ ?_ ?_ ?_
      · intro m hm
        rcases Finset.mem_filter.mp hm with ⟨hm_ioc, hm_odd⟩
        rcases Finset.mem_Ioc.mp hm_ioc with ⟨hDm, hmN⟩
        have hem_gt : D + 2 < e * m := by
          have := (Nat.div_lt_iff_lt_mul he1).mp hDm; rwa [mul_comm] at this
        have hem_le : e * m ≤ N + 2 := by
          have := (Nat.le_div_iff_mul_le he1).mp hmN; rwa [mul_comm] at this
        have hem_odd : (e * m) % 2 = 1 := by rw [Nat.mul_mod, he_odd, hm_odd]
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hem_gt, hem_le⟩, hem_odd⟩,
            dvd_mul_right e m⟩
      · intro m₁ _ m₂ _ heq; exact Nat.eq_of_mul_eq_mul_left he1 heq
      · intro n hn
        rcases Finset.mem_filter.mp hn with ⟨hn_oddw, hen⟩
        rcases Finset.mem_filter.mp hn_oddw with ⟨hn_ioc, hn_odd⟩
        rcases Finset.mem_Ioc.mp hn_ioc with ⟨hDn, hnN⟩
        set m := n / e
        have hem : e * m = n := Nat.mul_div_cancel' hen
        have hm_odd : m % 2 = 1 := by
          by_contra hnot
          have hm_ev : m % 2 = 0 := by omega
          have : (e * m) % 2 = 0 := by rw [Nat.mul_mod, hm_ev, mul_zero, Nat.zero_mod]
          omega
        refine ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, hm_odd⟩, hem⟩
        · rw [Nat.div_lt_iff_lt_mul he1, mul_comm, hem]; exact hDn
        · rw [Nat.le_div_iff_mul_le he1, mul_comm, hem]; exact hnN
      · intro m _; rw [Nat.mul_div_right m he1]
    rw [Finset.sum_congr rfl hper_e, Finset.sum_comm]
    refine Finset.sum_congr rfl fun n hn => ?_
    rcases Finset.mem_filter.mp hn with ⟨hn_ioc, hn_odd⟩
    have hn0 : n ≠ 0 := by have := (Finset.mem_Ioc.mp hn_ioc).1; omega
    unfold hyperbolaRegimeI
    push_cast
    rw [Finset.sum_mul, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext e
    simp only [Finset.mem_filter, smoothSqfreeDivisors, smoothShortOddModuli,
      Nat.mem_divisors, Finset.mem_Icc]
    have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
    constructor
    · rintro ⟨⟨⟨_, he_E⟩, _, hsq, hsm⟩, he_dvd⟩
      exact ⟨⟨⟨he_dvd, hn0⟩, hsq, hsm⟩, he_E⟩
    · rintro ⟨⟨⟨he_dvd, _⟩, hsq, hsm⟩, he_E⟩
      have he_pos : 1 ≤ e := Nat.pos_of_dvd_of_pos he_dvd hn_pos
      have he_odd : e % 2 = 1 := by
        rcases he_dvd with ⟨k, hke⟩
        by_contra hnot
        have he_ev : e % 2 = 0 := by omega
        have : n % 2 = 0 := by rw [hke, Nat.mul_mod, he_ev, zero_mul, Nat.zero_mod]
        omega
      exact ⟨⟨⟨he_pos, he_E⟩, he_odd, hsq, hsm⟩, he_dvd⟩
  have hdiff_eq :
      roughOneVarLiouvilleModel C₂ z D N - regimeIOneVarLiouvilleModel C₂ z E₀ D N =
        ∑ n ∈ OddWin, (oddHyperbolaRegimeII z E₀ n : ℝ) * localTwinWeight C₂ n := by
    rw [hregI_eq]
    unfold roughOneVarLiouvilleModel
    have hrough_rew :
        (∑ n ∈ (Finset.Ioc (D + 2) (N + 2)).filter (fun n => n % 2 = 1 ∧ IsRough z n),
          (liouvilleSign n : ℝ) * localTwinWeight C₂ n) =
        ∑ n ∈ OddWin,
          (if IsRough z n then (liouvilleSign n : ℝ) else 0) * localTwinWeight C₂ n := by
      have hfilt :
          (Finset.Ioc (D + 2) (N + 2)).filter (fun n => n % 2 = 1 ∧ IsRough z n) =
            OddWin.filter (fun n => IsRough z n) := by
        ext n; simp only [OddWin, Finset.mem_filter]; tauto
      rw [hfilt, Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      split_ifs <;> ring
    rw [hrough_rew, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    rcases Finset.mem_filter.mp hn with ⟨hn_ioc, hn_odd⟩
    have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn_ioc).1; omega
    have h1 := rough_liouvilleSign_eq_hyperbolaRegimeI_add_regimeII z E₀ hn1
    have h2 := (oddSieveWeight_smoothShortOddModuli_eq_hyperbolaRegimeI_of_odd z E₀ hn1 hn_odd).2
    rw [← h2] at h1
    have hcast :
        (if IsRough z n then (liouvilleSign n : ℝ) else 0) =
          (hyperbolaRegimeI z E₀ n : ℝ) + (oddHyperbolaRegimeII z E₀ n : ℝ) := by
      have hc : ((if IsRough z n then liouvilleSign n else 0 : ℤ) : ℝ) =
          (hyperbolaRegimeI z E₀ n : ℝ) + (oddHyperbolaRegimeII z E₀ n : ℝ) := by
        exact_mod_cast h1
      by_cases hR : IsRough z n <;> simp [hR] at hc ⊢ <;> exact hc
    rw [hcast]; ring
  rw [hdiff_eq]
  -- Step 2: Annihilate `roughOmega z n ≥ 3` via `N + 2 ≤ E₀ * z ^ 3`:
  let term : ℕ → ℝ := fun n => (oddHyperbolaRegimeII z E₀ n : ℝ) * localTwinWeight C₂ n
  have hle2_eq :
      (∑ n ∈ OddWin, term n) =
        ∑ n ∈ OddWin.filter (fun n => roughOmega z n ≤ 2), term n := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun n hn hnot => ?_
    have hω3 : 3 ≤ roughOmega z n := by
      by_contra hlt; exact hnot (Finset.mem_filter.mpr ⟨hn, by omega⟩)
    rcases Finset.mem_filter.mp hn with ⟨hn_ioc, _⟩
    rcases Finset.mem_Ioc.mp hn_ioc with ⟨hDn, hnN⟩
    have hn0 : n ≠ 0 := by omega
    have hprod := smoothPart_mul_roughPart z hn0
    have hr_ge : z ^ 3 ≤ roughPart z n :=
      (Nat.pow_le_pow_right (by omega : 0 < z) hω3).trans (pow_roughOmega_le_roughPart z n)
    have hmul_le : smoothPart z n * z ^ 3 ≤ E₀ * z ^ 3 := by
      calc smoothPart z n * z ^ 3
          ≤ smoothPart z n * roughPart z n := Nat.mul_le_mul_left _ hr_ge
        _ = n := hprod
        _ ≤ N + 2 := hnN
        _ ≤ E₀ * z ^ 3 := hR3
    have hsm_le : smoothPart z n ≤ E₀ :=
      Nat.le_of_mul_le_mul_right hmul_le (Nat.pow_pos (by omega : 0 < z))
    dsimp [term]
    rw [oddHyperbolaRegimeII_eq_zero_of_smoothPart_le hn0 hsm_le, Int.cast_zero, zero_mul]
  rw [hle2_eq,
    ← Finset.sum_filter_add_sum_filter_not (OddWin.filter (fun n => roughOmega z n ≤ 2))
      (fun n => roughOmega z n = 0) term]
  -- Step 3: Evaluate `roughOmega z n = 0` piece as `-regimeIOneVarZeroSliceModel`:
  have hzero_set :
      (OddWin.filter (fun n => roughOmega z n ≤ 2)).filter (fun n => roughOmega z n = 0) =
        (Finset.Ioc (D + 2) (N + 2)).filter (fun n => n % 2 = 1 ∧ roughOmega z n = 0) := by
    ext n; simp only [OddWin, Finset.mem_filter]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, _⟩, h0⟩; exact ⟨h1, h2, h0⟩
    · rintro ⟨h1, h2, h0⟩; exact ⟨⟨⟨h1, h2⟩, by omega⟩, h0⟩
  have hzero_piece :
      (∑ n ∈ (OddWin.filter (fun n => roughOmega z n ≤ 2)).filter (fun n => roughOmega z n = 0),
        term n) = -regimeIOneVarZeroSliceModel C₂ z E₀ D N := by
    rw [hzero_set]
    unfold regimeIOneVarZeroSliceModel
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    rcases Finset.mem_filter.mp hn with ⟨hn_ioc, hn_odd, hω0⟩
    have hn_gt : D + 2 < n := (Finset.mem_Ioc.mp hn_ioc).1
    have hn_ne1 : n ≠ 1 := by omega
    have hsm : ∀ p : ℕ, Nat.Prime p → p ∣ n → p < z := by
      intro p hp hpn
      by_contra hge
      have hmem : p ∈ n.primeFactorsList.filter (fun q => decide (z ≤ q)) := by
        rw [List.mem_filter]
        exact ⟨(Nat.mem_primeFactorsList (by omega : n ≠ 0)).mpr ⟨hp, hpn⟩,
          decide_eq_true (not_lt.mp hge)⟩
      have hpos : 0 < roughOmega z n := List.length_pos_of_mem hmem
      omega
    have hsum_sm := hyperbolaRegimeI_add_oddRegimeII_of_odd_smooth z E₀ hn_odd hsm
    rw [ite_false hn_ne1] at hsum_sm
    have hneg : (oddHyperbolaRegimeII z E₀ n : ℝ) = -(hyperbolaRegimeI z E₀ n : ℝ) := by
      linarith only [hsum_sm]
    dsimp [term]; rw [hneg]; ring
  -- Step 4: Split `roughOmega z n ∈ {1, 2}` into `(maxPrimeFac n)^2 ∣ n` and squarefree-max-prime `(M, r)`:
  let N₁₂ := (OddWin.filter (fun n => roughOmega z n ≤ 2)).filter (fun n => ¬ (roughOmega z n = 0))
  change (∑ n ∈ (OddWin.filter (fun n => roughOmega z n ≤ 2)).filter (fun n => roughOmega z n = 0),
      term n) + (∑ n ∈ N₁₂, term n) = _
  rw [hzero_piece]
  let sqPred : ℕ → Prop := fun n => (maxPrimeFac n) ^ 2 ∣ n
  rw [← Finset.sum_filter_add_sum_filter_not N₁₂ sqPred term]
  have hr_ge_z_of_mem : ∀ n ∈ N₁₂, 2 ≤ n ∧ z ≤ maxPrimeFac n ∧
      (roughOmega z n = 1 ∨ roughOmega z n = 2) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hn_le2, hne0⟩
    rcases Finset.mem_filter.mp hn_le2 with ⟨hn_oddw, hle2⟩
    rcases Finset.mem_filter.mp hn_oddw with ⟨hn_ioc, _⟩
    have hn_gt : D + 2 < n := (Finset.mem_Ioc.mp hn_ioc).1
    have hω12 : roughOmega z n = 1 ∨ roughOmega z n = 2 := by omega
    have hex : ∃ q ∈ n.primeFactorsList, z ≤ q := by
      by_contra hno
      push Not at hno
      have h0 : roughOmega z n = 0 := by
        unfold roughOmega
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro q hq; simp [show ¬ (z ≤ q) from not_le.mpr (hno q hq)]
      omega
    rcases hex with ⟨q, hq_mem, hzq⟩
    exact ⟨by omega, hzq.trans (le_maxPrimeFac_of_prime_dvd (by omega)
      (Nat.prime_of_mem_primeFactorsList hq_mem)
      (Nat.dvd_of_mem_primeFactorsList hq_mem)), hω12⟩
  have hdiag_set :
      N₁₂.filter sqPred =
        (Finset.Ioc (D + 2) (N + 2)).filter
          (fun n => n % 2 = 1 ∧ roughOmega z n = 2 ∧ (maxPrimeFac n) ^ 2 ∣ n) := by
    ext n
    constructor
    · intro hn
      rcases Finset.mem_filter.mp hn with ⟨hn12, hsq⟩
      rcases hr_ge_z_of_mem n hn12 with ⟨hn2, hr_ge_z, hω1 | hω2⟩
      · exfalso
        rcases maxPrimeFac_prime_and_dvd hn2 with ⟨hr_pr, _⟩
        rcases hsq with ⟨c, hc⟩
        have hc_ne : c ≠ 0 := by intro h0; rw [h0, mul_zero] at hc; omega
        have hr_ne : maxPrimeFac n ≠ 0 := hr_pr.ne_zero
        have hω_ge2 : 2 ≤ roughOmega z n := by
          rw [hc, sq, mul_assoc,
            roughOmega_mul z hr_ne (Nat.mul_ne_zero hr_ne hc_ne),
            roughOmega_mul z hr_ne hc_ne,
            roughOmega_prime_eq_one_of_ge hr_pr hr_ge_z]
          omega
        omega
      · rcases Finset.mem_filter.mp (Finset.mem_filter.mp hn12).1 with ⟨hn_oddw, _⟩
        rcases Finset.mem_filter.mp hn_oddw with ⟨hn_ioc, hn_odd⟩
        exact Finset.mem_filter.mpr ⟨hn_ioc, hn_odd, hω2, hsq⟩
    · intro hn
      rcases Finset.mem_filter.mp hn with ⟨hn_ioc, hn_odd, hω2, hsq⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨hn_ioc, hn_odd⟩, by omega⟩, by omega⟩, hsq⟩
  have hdiag_eq :
      (∑ n ∈ N₁₂.filter sqPred, term n) = bilinearR2DiagOneVarModel C₂ z E₀ D N := by
    unfold bilinearR2DiagOneVarModel; rw [hdiag_set]
  let N_off := (N₁₂.filter (fun n => ¬ sqPred n)).filter (fun n => E₀ < n / maxPrimeFac n)
  have hoff_restrict :
      (∑ n ∈ N₁₂.filter (fun n => ¬ sqPred n), term n) = ∑ n ∈ N_off, term n := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun n hn hnot => ?_
    have hM_le : n / maxPrimeFac n ≤ E₀ := by
      by_contra hgt; exact hnot (Finset.mem_filter.mpr ⟨hn, not_le.mp hgt⟩)
    rcases Finset.mem_filter.mp hn with ⟨hn12, _⟩
    rcases hr_ge_z_of_mem n hn12 with ⟨hn2, hr_ge_z, _⟩
    rcases Finset.mem_filter.mp (Finset.mem_filter.mp hn12).1 with ⟨hn_oddw, _⟩
    have hn_odd : n % 2 = 1 := (Finset.mem_filter.mp hn_oddw).2
    rcases maxPrimeFac_prime_and_dvd hn2 with ⟨hr_pr, hr_dvd⟩
    have hr_odd : maxPrimeFac n % 2 = 1 := hr_pr.eq_two_or_odd.resolve_left (by omega)
    set M := n / maxPrimeFac n
    have hMr : M * maxPrimeFac n = n := by rw [mul_comm]; exact Nat.mul_div_cancel' hr_dvd
    have hM_ne : M ≠ 0 := by intro h0; rw [h0, zero_mul] at hMr; omega
    have hM_odd : M % 2 = 1 := by
      have hm := congrArg (· % 2) hMr
      rw [Nat.mul_mod, hr_odd, mul_one, Nat.mod_mod, hn_odd] at hm; exact hm
    have hsm_le : smoothPart z M ≤ E₀ := by
      have hsm_mul := smoothPart_mul_roughPart z hM_ne
      have hrp_pos : 1 ≤ roughPart z M :=
        Nat.pos_of_ne_zero (liouvilleSign_roughPart_eq_pow_roughOmega z M).1
      have h1 : smoothPart z M ≤ M := by
        calc smoothPart z M = smoothPart z M * 1 := (mul_one _).symm
          _ ≤ smoothPart z M * roughPart z M := Nat.mul_le_mul_left _ hrp_pos
          _ = M := hsm_mul
      exact h1.trans hM_le
    dsimp [term]
    rw [← hMr, (oddHyperbolaRegimeII_mul_rough_prime hE₀ hM_odd hr_pr hr_odd hr_ge_z).2,
      oddHyperbolaRegimeII_eq_zero_of_smoothPart_le hM_ne hsm_le, neg_zero, Int.cast_zero, zero_mul]
  have hoff_eq :
      (∑ n ∈ N_off, term n) = bilinearR12OneVarModel C₂ z E₀ D N := by
    unfold bilinearR12OneVarModel concreteBilinearR12PrimeModel
    let M_set := (Finset.Ioc E₀ ((N + 2) / z)).filter
      (fun M => M % 2 = 1 ∧ roughOmega z M ≤ 1)
    let R_set (M : ℕ) := (Finset.Ioc (max (z - 1) (maxPrimeFac M)) ((N + 2) / M)).filter
      (fun r => Nat.Prime r ∧ D < M * r - 2 ∧ M * r - 2 ≤ N)
    have hrhs_sigma :
        (-∑ M ∈ M_set, (oddHyperbolaRegimeII z E₀ M : ℝ) *
            ∑ r ∈ R_set M, localTwinWeight C₂ (M * r)) =
          ∑ mr ∈ M_set.sigma R_set,
            -(oddHyperbolaRegimeII z E₀ mr.1 : ℝ) * localTwinWeight C₂ (mr.1 * mr.2) := by
      rw [Finset.sum_sigma, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun M _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ => by ring
    change (∑ n ∈ N_off, term n) =
      -∑ M ∈ M_set, (oddHyperbolaRegimeII z E₀ M : ℝ) * ∑ r ∈ R_set M, localTwinWeight C₂ (M * r)
    rw [hrhs_sigma]
    refine Finset.sum_bij (fun n _ => ⟨n / maxPrimeFac n, maxPrimeFac n⟩)
      ?hmem ?hinj ?hsurj ?hval
    · intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hn_nsq, hE_lt_M⟩
      rcases Finset.mem_filter.mp hn_nsq with ⟨hn12, hnsq⟩
      rcases hr_ge_z_of_mem n hn12 with ⟨hn2, hr_ge_z, hω12⟩
      rcases Finset.mem_filter.mp (Finset.mem_filter.mp hn12).1 with ⟨hn_oddw, _⟩
      rcases Finset.mem_filter.mp hn_oddw with ⟨hn_ioc, hn_odd⟩
      rcases Finset.mem_Ioc.mp hn_ioc with ⟨hDn, hnN⟩
      set r := maxPrimeFac n
      set M := n / r
      rcases maxPrimeFac_prime_and_dvd hn2 with ⟨hr_pr, hr_dvd⟩
      have hMr : M * r = n := by rw [mul_comm]; exact Nat.mul_div_cancel' hr_dvd
      have hr_odd : r % 2 = 1 := hr_pr.eq_two_or_odd.resolve_left (by omega)
      have hM_ne : M ≠ 0 := by intro h0; rw [h0, zero_mul] at hMr; omega
      have hM_odd : M % 2 = 1 := by
        have hm := congrArg (· % 2) hMr
        rw [Nat.mul_mod, hr_odd, mul_one, Nat.mod_mod, hn_odd] at hm; exact hm
      have hM_hi : M ≤ (N + 2) / z := by
        rw [Nat.le_div_iff_mul_le (by omega : 0 < z)]
        calc M * z ≤ M * r := Nat.mul_le_mul_left M hr_ge_z
          _ = n := hMr
          _ ≤ N + 2 := hnN
      have hω_Mr : roughOmega z n = roughOmega z M + 1 := by
        rw [← hMr, roughOmega_mul z hM_ne hr_pr.ne_zero, roughOmega_prime_eq_one_of_ge hr_pr hr_ge_z]
      have hωM : roughOmega z M ≤ 1 := by rcases hω12 with h1 | h2 <;> omega
      have hmpM_lt_r : maxPrimeFac M < r := by
        rw [maxPrimeFac_lt_iff (by omega : 1 ≤ M) hr_pr.pos]
        intro q hq hqM
        have hq_le_r : q ≤ r :=
          le_maxPrimeFac_of_prime_dvd (by omega) hq (hMr ▸ dvd_mul_of_dvd_left hqM r)
        have hq_ne_r : q ≠ r := by
          intro hqr; subst hqr
          apply hnsq
          change r ^ 2 ∣ n
          rw [sq, ← hMr, mul_comm M r]
          exact Nat.mul_dvd_mul_left r hqM
        omega
      have hr_hi : r ≤ (N + 2) / M := by
        rw [Nat.le_div_iff_mul_le (by omega : 0 < M), mul_comm, hMr]; exact hnN
      refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_Ioc.mpr ⟨hE_lt_M, hM_hi⟩, hM_odd, hωM⟩, ?_⟩
      have hzr1 : z - 1 < r := lt_of_lt_of_le (by omega : z - 1 < z) hr_ge_z
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨max_lt hzr1 hmpM_lt_r, hr_hi⟩, ?_⟩
      rw [hMr]
      exact ⟨hr_pr, by omega, by omega⟩
    · intro n₁ hn₁ n₂ hn₂ heq
      rcases Sigma.mk.inj_iff.mp heq with ⟨hM_eq, hr_eq⟩
      have hr_eq' : maxPrimeFac n₁ = maxPrimeFac n₂ := eq_of_heq hr_eq
      have hn₁_2 : 2 ≤ n₁ :=
        (hr_ge_z_of_mem n₁ (Finset.mem_filter.mp (Finset.mem_filter.mp hn₁).1).1).1
      have hn₂_2 : 2 ≤ n₂ :=
        (hr_ge_z_of_mem n₂ (Finset.mem_filter.mp (Finset.mem_filter.mp hn₂).1).1).1
      have hm₁ := Nat.div_mul_cancel (maxPrimeFac_prime_and_dvd hn₁_2).2
      have hm₂ := Nat.div_mul_cancel (maxPrimeFac_prime_and_dvd hn₂_2).2
      rw [hM_eq, hr_eq'] at hm₁
      exact hm₁.symm.trans hm₂
    · rintro ⟨M, r⟩ hmr
      rcases Finset.mem_sigma.mp hmr with ⟨hM_mem, hr_mem⟩
      dsimp only at hM_mem hr_mem ⊢
      rcases Finset.mem_filter.mp hM_mem with ⟨hM_ioc, hM_odd, hωM⟩
      rcases Finset.mem_Ioc.mp hM_ioc with ⟨hE_lt_M, _⟩
      rcases Finset.mem_filter.mp hr_mem with ⟨hr_ioc, hr_pr, hDp, hpN⟩
      rcases Finset.mem_Ioc.mp hr_ioc with ⟨hmax_lt_r, _⟩
      have hz_le_r : z ≤ r := by have := (max_lt_iff.mp hmax_lt_r).1; omega
      have hmp_lt_r : maxPrimeFac M < r := (max_lt_iff.mp hmax_lt_r).2
      have hr_odd : r % 2 = 1 := hr_pr.eq_two_or_odd.resolve_left (by omega)
      have hMr_odd : (M * r) % 2 = 1 := by rw [Nat.mul_mod, hM_odd, hr_odd]
      have hMr_ge4 : 4 ≤ M * r := Nat.mul_le_mul (by omega : 2 ≤ M) (by omega : 2 ≤ r)
      rcases maxPrimeFac_mul_prime_eq_and_not_sq_dvd (by omega : 1 ≤ M) hr_pr hmp_lt_r with
        ⟨hmp_Mr, hnsq_Mr⟩
      have hdiv_Mr : (M * r) / maxPrimeFac (M * r) = M := by
        rw [hmp_Mr, Nat.mul_div_left M hr_pr.pos]
      have hω_Mr : roughOmega z (M * r) = roughOmega z M + 1 := by
        rw [roughOmega_mul z (by omega) hr_pr.ne_zero, roughOmega_prime_eq_one_of_ge hr_pr hz_le_r]
      refine ⟨M * r, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, hMr_odd⟩,
            by omega⟩, by omega⟩, ?_⟩, ?_⟩, ?_⟩
      · dsimp [sqPred]; rwa [hmp_Mr]
      · rwa [hdiv_Mr]
      · exact Sigma.ext hdiv_Mr (heq_of_eq hmp_Mr)
    · intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hn_nsq, _⟩
      rcases Finset.mem_filter.mp hn_nsq with ⟨hn12, _⟩
      rcases hr_ge_z_of_mem n hn12 with ⟨hn2, hr_ge_z, _⟩
      rcases Finset.mem_filter.mp (Finset.mem_filter.mp hn12).1 with ⟨hn_oddw, _⟩
      have hn_odd : n % 2 = 1 := (Finset.mem_filter.mp hn_oddw).2
      rcases maxPrimeFac_prime_and_dvd hn2 with ⟨hr_pr, hr_dvd⟩
      have hr_odd : maxPrimeFac n % 2 = 1 := hr_pr.eq_two_or_odd.resolve_left (by omega)
      set M := n / maxPrimeFac n
      have hMr : M * maxPrimeFac n = n := by rw [mul_comm]; exact Nat.mul_div_cancel' hr_dvd
      have hM_odd : M % 2 = 1 := by
        have hm := congrArg (· % 2) hMr
        rw [Nat.mul_mod, hr_odd, mul_one, Nat.mod_mod, hn_odd] at hm; exact hm
      dsimp [term]
      conv_lhs => rw [← hMr]
      rw [(oddHyperbolaRegimeII_mul_rough_prime hE₀ hM_odd hr_pr hr_odd hr_ge_z).2, Int.cast_neg]
  rw [hdiag_eq, hoff_restrict, hoff_eq]
  ring

/-- **Exact Twin-Prime-Free Composite `(M, r)` Decomposition of
`centeredCrossingCollarPrimeDiscrepancy` at `R₃ = 0` (`N + 2 ≤ E₀ * z ^ 3`)**:
For `3 ≤ z`, `1 ≤ E₀`, `2 ≤ D`, `N + 2 < z ^ 4`, and `N + 2 ≤ E₀ * z ^ 3`,
`centeredCrossingCollarPrimeDiscrepancy C₂ z E₀ D N =
  centeredBilinearR12Discrepancy C₂ z E₀ D N -
  centeredRegimeIZeroSliceDiscrepancy C₂ z E₀ D N +
  (crossingCollarR2DiagSum z E₀ D N - bilinearR2DiagOneVarModel C₂ z E₀ D N)`.
Every integer `n = p + 2` appearing on the right-hand side is strictly composite (`¬ Nat.Prime n`),
exhibiting the exact twin-prime-free bilinear dispersion representation of `Δ_collar`. -/
theorem centeredCrossingCollarPrimeDiscrepancy_eq_centeredBilinearR12_at_R3Zero
    (C₂ : ℝ) {z E₀ D N : ℕ}
    (hz : 3 ≤ z) (hE₀ : 1 ≤ E₀) (hD : 2 ≤ D)
    (hN : N + 2 < z ^ 4) (hR3 : N + 2 ≤ E₀ * z ^ 3) :
    centeredCrossingCollarPrimeDiscrepancy C₂ z E₀ D N =
      centeredBilinearR12Discrepancy C₂ z E₀ D N -
        centeredRegimeIZeroSliceDiscrepancy C₂ z E₀ D N +
        (crossingCollarR2DiagSum z E₀ D N - bilinearR2DiagOneVarModel C₂ z E₀ D N) := by
  have hcent := crossingCollarPrimeSum_eq_roughModel_sub_regIModel_add_centeredDiscrepancy
    C₂ z N hE₀ hD
  have h4 := crossingCollarShiftedPrimeSum_eq_sum_roughPartSlices
    (E₀ := E₀) (D := D) (by omega : 1 ≤ z) hN
  have hR3_zero := crossingCollarRoughPartSlice_three_eq_zero_of_le (D := D) (by omega : 2 ≤ z) hE₀ hR3
  have h0_dual := crossingCollarRoughPartSlice_zero_duality z hE₀ hD N
  have h12_col := crossingCollarR1AddR2_eq_bilinear_add_diag hz hE₀ hD N
  have h12_cent := crossingCollarR12BilinearSum_eq_model_add_centeredDiscrepancy C₂ z E₀ D N
  have h0_cent := regimeIShiftedPrimeSlice_zero_eq_model_add_centeredDiscrepancy
    C₂ (z := z) (E₀ := E₀) (N := N) hD
  have hmod_col := roughOneVarLiouvilleModel_sub_regIModel_eq_bilinearR12_at_R3Zero
    C₂ hz hE₀ hD hR3
  linarith only [hcent, h4, hR3_zero, h0_dual, h12_col, h12_cent, h0_cent, hmod_col]

/-- Pointwise `4 * (1 + log n)^4` bound on `oddSingularSeries n` (`1 ≤ n`). -/
theorem oddSingularSeries_le_four_mul_one_add_log_pow_four
    {n : ℕ} (hn : 1 ≤ n) :
    oddSingularSeries n ≤ 4 * (1 + Real.log (n : ℝ)) ^ 4 := by
  rw [oddSingularSeries_eq_sum_oddSqfreeDivisors hn]
  have hsub : oddSqfreeDivisors n ⊆ Finset.Icc 1 n := by
    intro a ha
    rcases Finset.mem_filter.mp ha with ⟨ha_div, _⟩
    have han : a ∣ n := (Nat.mem_divisors.mp ha_div).1
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos han hn, Nat.le_of_dvd hn han⟩
  calc
    (∑ a ∈ oddSqfreeDivisors n, (1 : ℝ) / (oddPhiTwo a : ℝ))
        ≤ ∑ a ∈ oddSqfreeDivisors n, ((a.divisors.card : ℝ) ^ 2) / (a : ℝ) := by
          refine Finset.sum_le_sum fun a ha => ?_
          rcases Finset.mem_filter.mp ha with ⟨ha_div, ha_odd, ha_sq⟩
          have ha1 : 1 ≤ a := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp ha_div).1 hn
          exact inv_oddPhiTwo_le_divisors_card_sq_div ha1 ha_odd ha_sq
    _ ≤ ∑ a ∈ Finset.Icc 1 n, ((a.divisors.card : ℝ) ^ 2) / (a : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ 4 * (1 + Real.log (n : ℝ)) ^ 4 := sum_Icc_divisors_card_sq_div_le hn

/-- **Unconditional `O(E₀ (N + 2) (1 + log(N + 2))^4 / ((z - 1) log D))` Bound on
`bilinearR2DiagOneVarModel`**:
Combines `abs_oddHyperbolaRegimeII_le_E₀`, `oddSingularSeries_le_four_mul_one_add_log_pow_four`,
and the `1 / r^2` telescoping bound across `r ∈ [z, N + 2]`. -/
theorem abs_bilinearR2DiagOneVarModel_le
    {C₂ : ℝ} (hC₂ : 0 < C₂) {z E₀ D N : ℕ}
    (hz : 2 ≤ z) (hE₀ : 1 ≤ E₀) (hD : 2 ≤ D) :
    |bilinearR2DiagOneVarModel C₂ z E₀ D N| ≤
      ((E₀ : ℝ) * ((N + 2 : ℕ) : ℝ) / ((z - 1 : ℕ) : ℝ)) *
        (8 * C₂ * (1 + Real.log ((N + 2 : ℕ) : ℝ)) ^ 4 / Real.log (D : ℝ)) := by
  unfold bilinearR2DiagOneVarModel
  let S_diag := (Finset.Ioc (D + 2) (N + 2)).filter
    (fun n => n % 2 = 1 ∧ roughOmega z n = 2 ∧ (maxPrimeFac n) ^ 2 ∣ n)
  let B_w : ℝ := 8 * C₂ * (1 + Real.log ((N + 2 : ℕ) : ℝ)) ^ 4 / Real.log (D : ℝ)
  have hlogD_pos : 0 < Real.log (D : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < D by omega))
  have hB_nn : 0 ≤ B_w := by
    have h1 : 0 ≤ 1 + Real.log ((N + 2 : ℕ) : ℝ) :=
      add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast (show 1 ≤ N + 2 by omega)))
    dsimp [B_w]; positivity
  have hpt : ∀ n ∈ S_diag,
      |(oddHyperbolaRegimeII z E₀ n : ℝ) * localTwinWeight C₂ n| ≤ (E₀ : ℝ) * B_w := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hn_ioc, hn_odd, _, _⟩
    rcases Finset.mem_Ioc.mp hn_ioc with ⟨hDn, hnN⟩
    have hreg_le := abs_oddHyperbolaRegimeII_le_E₀ z E₀ hn_odd hE₀
    have hw_nn : 0 ≤ localTwinWeight C₂ n := by
      unfold localTwinWeight
      rw [ite_false (by omega)]
      have hoss_nn : 0 ≤ oddSingularSeries n := by
        rw [oddSingularSeries_eq_sum_oddSqfreeDivisors (by omega)]
        exact Finset.sum_nonneg fun a _ => by
          have := oddPhiTwo_pos a; positivity
      have hlog_pos : 0 < Real.log ((n - 2 : ℕ) : ℝ) :=
        Real.log_pos (by exact_mod_cast (show 1 < n - 2 by omega))
      positivity
    have hw_le : localTwinWeight C₂ n ≤ B_w := by
      unfold localTwinWeight
      rw [ite_false (by omega)]
      have hoss_le : oddSingularSeries n ≤ 4 * (1 + Real.log ((N + 2 : ℕ) : ℝ)) ^ 4 := by
        calc oddSingularSeries n
            ≤ 4 * (1 + Real.log (n : ℝ)) ^ 4 :=
              oddSingularSeries_le_four_mul_one_add_log_pow_four (by omega)
          _ ≤ 4 * (1 + Real.log ((N + 2 : ℕ) : ℝ)) ^ 4 := by
              refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ ?_ 4) (by norm_num)
              · exact add_nonneg zero_le_one
                  (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega)))
              · exact add_le_add_right
                  (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hnN)) 1
      have hlog_ge : Real.log (D : ℝ) ≤ Real.log ((n - 2 : ℕ) : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr (by omega))
      dsimp [B_w]
      calc (2 * C₂ * oddSingularSeries n) / Real.log ((n - 2 : ℕ) : ℝ)
          ≤ (2 * C₂ * (4 * (1 + Real.log ((N + 2 : ℕ) : ℝ)) ^ 4)) / Real.log (D : ℝ) :=
            div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_left hoss_le (by positivity)) hlogD_pos hlog_ge
        _ = 8 * C₂ * (1 + Real.log ((N + 2 : ℕ) : ℝ)) ^ 4 / Real.log (D : ℝ) := by ring
    rw [abs_mul, abs_of_nonneg hw_nn]
    exact mul_le_mul hreg_le hw_le hw_nn (Nat.cast_nonneg _)
  have hsub_union :
      S_diag ⊆ (Finset.Icc z (N + 2)).biUnion
        (fun r => (Finset.Ioc (D + 2) (N + 2)).filter (fun n => r ^ 2 ∣ n)) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hn_ioc, _, hω2, hsq⟩
    rcases Finset.mem_Ioc.mp hn_ioc with ⟨hDn, hnN⟩
    have hex : ∃ q ∈ n.primeFactorsList, z ≤ q := by
      by_contra hno
      push Not at hno
      have h0 : roughOmega z n = 0 := by
        unfold roughOmega
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro q hq; simp [show ¬ (z ≤ q) from not_le.mpr (hno q hq)]
      omega
    rcases hex with ⟨q, hq_mem, hzq⟩
    have hr_ge_z : z ≤ maxPrimeFac n := hzq.trans (le_maxPrimeFac_of_prime_dvd (by omega)
      (Nat.prime_of_mem_primeFactorsList hq_mem)
      (Nat.dvd_of_mem_primeFactorsList hq_mem))
    have hr_le : maxPrimeFac n ≤ N + 2 :=
      (Nat.le_of_dvd (by omega) (maxPrimeFac_prime_and_dvd (by omega)).2).trans hnN
    exact Finset.mem_biUnion.mpr
      ⟨maxPrimeFac n, Finset.mem_Icc.mpr ⟨hr_ge_z, hr_le⟩,
        Finset.mem_filter.mpr ⟨hn_ioc, hsq⟩⟩
  have hslice_card : ∀ r ∈ Finset.Icc z (N + 2),
      (((Finset.Ioc (D + 2) (N + 2)).filter (fun n => r ^ 2 ∣ n)).card : ℝ) ≤
        ((N + 2 : ℕ) : ℝ) / (r : ℝ) ^ 2 := by
    intro r hr
    have hr_pos : 0 < r ^ 2 := Nat.pow_pos (lt_of_lt_of_le (by omega : 0 < z) (Finset.mem_Icc.mp hr).1)
    let f : ℕ → ℕ := fun n => n / (r ^ 2)
    have hinj : Set.InjOn f (((Finset.Ioc (D + 2) (N + 2)).filter (fun n => r ^ 2 ∣ n)) : Set ℕ) := by
      intro n₁ hn₁ n₂ hn₂ hfeq
      have hd₁ : r ^ 2 ∣ n₁ := (Finset.mem_filter.mp hn₁).2
      have hd₂ : r ^ 2 ∣ n₂ := (Finset.mem_filter.mp hn₂).2
      have hm₁ := Nat.mul_div_cancel' hd₁
      have hm₂ := Nat.mul_div_cancel' hd₂
      dsimp [f] at hfeq
      rw [hfeq] at hm₁
      exact hm₁.symm.trans hm₂
    have himg :
        ((Finset.Ioc (D + 2) (N + 2)).filter (fun n => r ^ 2 ∣ n)).image f ⊆
          Finset.Icc 1 ((N + 2) / (r ^ 2)) := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨n, hn, rfl⟩
      rcases Finset.mem_filter.mp hn with ⟨hn_ioc, hdvd⟩
      rcases Finset.mem_Ioc.mp hn_ioc with ⟨hDn, hnN⟩
      have hk_pos : 1 ≤ n / (r ^ 2) :=
        Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hr_pos
      exact Finset.mem_Icc.mpr ⟨hk_pos, Nat.div_le_div_right hnN⟩
    have hcard_nat :
        ((Finset.Ioc (D + 2) (N + 2)).filter (fun n => r ^ 2 ∣ n)).card ≤
          (N + 2) / (r ^ 2) := by
      calc ((Finset.Ioc (D + 2) (N + 2)).filter (fun n => r ^ 2 ∣ n)).card
          = (((Finset.Ioc (D + 2) (N + 2)).filter (fun n => r ^ 2 ∣ n)).image f).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.Icc 1 ((N + 2) / (r ^ 2))).card := Finset.card_le_card himg
        _ = (N + 2) / (r ^ 2) := by simp
    calc (((Finset.Ioc (D + 2) (N + 2)).filter (fun n => r ^ 2 ∣ n)).card : ℝ)
        ≤ (((N + 2) / (r ^ 2) : ℕ) : ℝ) := Nat.cast_le.mpr hcard_nat
      _ ≤ ((N + 2 : ℕ) : ℝ) / ((r ^ 2 : ℕ) : ℝ) := Nat.cast_div_le
      _ = ((N + 2 : ℕ) : ℝ) / (r : ℝ) ^ 2 := by push_cast; rfl
  have hinv_sq_sum :
      (∑ r ∈ Finset.Icc z (N + 2), (1 : ℝ) / (r : ℝ) ^ 2) ≤ 1 / ((z - 1 : ℕ) : ℝ) := by
    have hstep : ∀ r ∈ Finset.Icc z (N + 2),
        (1 : ℝ) / (r : ℝ) ^ 2 ≤ 1 / ((r - 1 : ℕ) : ℝ) - 1 / (r : ℝ) := by
      intro r hr
      have hzr : z ≤ r := (Finset.mem_Icc.mp hr).1
      have hr1_pos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
      have hsub_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
      have hdiff_eq : 1 / ((r - 1 : ℕ) : ℝ) - 1 / (r : ℝ) =
          1 / (((r - 1 : ℕ) : ℝ) * (r : ℝ)) := by
        rw [div_sub_div _ _ hr1_pos.ne' hr_pos.ne', one_mul, mul_one, hsub_cast]; ring
      rw [hdiff_eq]
      refine one_div_le_one_div_of_le (mul_pos hr1_pos hr_pos) ?_
      rw [hsub_cast]; nlinarith
    have htel : ∀ M : ℕ,
        (∑ r ∈ Finset.Icc z (z + M), (1 / ((r - 1 : ℕ) : ℝ) - 1 / (r : ℝ))) ≤
          1 / ((z - 1 : ℕ) : ℝ) := by
      intro M
      have hmap : Finset.Icc z (z + M) =
          (Finset.range (M + 1)).map ⟨(· + z), add_left_injective z⟩ := by
        ext r
        simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨h1, h2⟩; refine ⟨r - z, by omega, by omega⟩
        · rintro ⟨j, hj, rfl⟩; omega
      rw [hmap, Finset.sum_map]
      simp only [Function.Embedding.coeFn_mk]
      let g : ℕ → ℝ := fun j => -(1 / ((j + z - 1 : ℕ) : ℝ))
      have hg_step : ∀ j ∈ Finset.range (M + 1),
          1 / ((j + z - 1 : ℕ) : ℝ) - 1 / ((j + z : ℕ) : ℝ) = g (j + 1) - g j := by
        intro j _
        dsimp [g]
        have h1 : j + 1 + z - 1 = j + z := by omega
        rw [h1]; ring
      rw [Finset.sum_congr rfl hg_step, Finset.sum_range_sub g (M + 1)]
      dsimp [g]
      have h0 : 0 + z - 1 = z - 1 := by omega
      rw [h0]
      have hlast : (0 : ℝ) ≤ 1 / ((M + 1 + z - 1 : ℕ) : ℝ) := by positivity
      linarith
    by_cases hle : z ≤ N + 2
    · obtain ⟨M, hM⟩ := Nat.exists_eq_add_of_le hle
      refine (Finset.sum_le_sum hstep).trans ?_
      rw [hM]; exact htel M
    · rw [Finset.Icc_eq_empty hle, Finset.sum_empty]; positivity
  have hcard_le : (S_diag.card : ℝ) ≤ ((N + 2 : ℕ) : ℝ) / ((z - 1 : ℕ) : ℝ) := by
    have hc1 : S_diag.card ≤
        ∑ r ∈ Finset.Icc z (N + 2),
          ((Finset.Ioc (D + 2) (N + 2)).filter (fun n => r ^ 2 ∣ n)).card :=
      (Finset.card_le_card hsub_union).trans Finset.card_biUnion_le
    calc (S_diag.card : ℝ)
        ≤ ∑ r ∈ Finset.Icc z (N + 2),
            (((Finset.Ioc (D + 2) (N + 2)).filter (fun n => r ^ 2 ∣ n)).card : ℝ) := by
          exact_mod_cast hc1
      _ ≤ ∑ r ∈ Finset.Icc z (N + 2), ((N + 2 : ℕ) : ℝ) / (r : ℝ) ^ 2 :=
          Finset.sum_le_sum hslice_card
      _ = ((N + 2 : ℕ) : ℝ) * ∑ r ∈ Finset.Icc z (N + 2), (1 : ℝ) / (r : ℝ) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => div_eq_mul_one_div _ _
      _ ≤ ((N + 2 : ℕ) : ℝ) * (1 / ((z - 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hinv_sq_sum (Nat.cast_nonneg _)
      _ = ((N + 2 : ℕ) : ℝ) / ((z - 1 : ℕ) : ℝ) := mul_one_div _ _
  calc |∑ n ∈ S_diag, (oddHyperbolaRegimeII z E₀ n : ℝ) * localTwinWeight C₂ n|
      ≤ ∑ n ∈ S_diag, |(oddHyperbolaRegimeII z E₀ n : ℝ) * localTwinWeight C₂ n| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ S_diag, ((E₀ : ℝ) * B_w) := Finset.sum_le_sum hpt
    _ = (S_diag.card : ℝ) * ((E₀ : ℝ) * B_w) := by simp
    _ ≤ (((N + 2 : ℕ) : ℝ) / ((z - 1 : ℕ) : ℝ)) * ((E₀ : ℝ) * B_w) :=
        mul_le_mul_of_nonneg_right hcard_le (mul_nonneg (Nat.cast_nonneg _) hB_nn)
    _ = ((E₀ : ℝ) * ((N + 2 : ℕ) : ℝ) / ((z - 1 : ℕ) : ℝ)) * B_w := by ring

/-- **Unconditional `O(N^{37/40} (log N)^3) = o(W)` Vanishing of `bilinearR2DiagOneVarModel`
at `θ_E = 39/200, β = 27/100`**:
Discharges `bilinearR2DiagOneVarModel` with `N^{3/40}` polynomial power saving below `twinSieveScale`. -/
theorem eventually_abs_bilinearR2DiagOneVarModel_39_200_lt_twinSieveScale
    {C₂ ε₀ : ℝ} (hC₂ : 0 < C₂) (hε₀ : 0 < ε₀) :
    ∀ᶠ N : ℕ in Filter.atTop,
      |bilinearR2DiagOneVarModel C₂
        ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (39 / 200) N)
        ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N| < ε₀ * twinSieveScale C₂ N := by
  have hr27 : Tendsto (fun N : ℕ => (N : ℝ) ^ (27 / 100 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 27 / 100)).comp tendsto_natCast_atTop_atTop
  have hr39 : Tendsto (fun N : ℕ => (N : ℝ) ^ (39 / 200 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 39 / 200)).comp tendsto_natCast_atTop_atTop
  have hr_save : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 40 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 40)).comp tendsto_natCast_atTop_atTop
  have hlog_top : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_ge_atTop 4,
    hr27.eventually_ge_atTop 8,
    hr39.eventually_ge_atTop 2,
    hlog_top.eventually_ge_atTop 20,
    hr_save.eventually_ge_atTop ((1280 * (640 : ℝ) ^ 5) / ε₀ + 1)]
    with N hN4 hr27_8 hr39_2 hlog10 hsave
  set z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
  set E₀ := R_scale (39 / 200) N
  have hz4 : 4 ≤ z := by have : 8 ≤ z := Nat.le_floor hr27_8; omega
  have hE1 : 1 ≤ E₀ := one_le_R_scale (39 / 200) N
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith only [hlog10]
  have hmain := abs_bilinearR2DiagOneVarModel_le hC₂ (z := z) (E₀ := E₀) (D := z) (N := N)
    (by omega) hE1 (by omega)
  have hE_le : (E₀ : ℝ) ≤ (N : ℝ) ^ (39 / 200 : ℝ) := by
    have h1 : 1 ≤ ⌊(N : ℝ) ^ (39 / 200 : ℝ)⌋₊ := by
      have : 2 ≤ ⌊(N : ℝ) ^ (39 / 200 : ℝ)⌋₊ := Nat.le_floor hr39_2; omega
    dsimp [E₀, R_scale]
    rw [max_eq_right h1]
    exact Nat.floor_le (by positivity)
  have hz1_ge : (1 / 4 : ℝ) * (N : ℝ) ^ (27 / 100 : ℝ) ≤ ((z - 1 : ℕ) : ℝ) := by
    have hfl := Nat.lt_floor_add_one ((N : ℝ) ^ (27 / 100 : ℝ))
    have hsub : ((z - 1 : ℕ) : ℝ) = (z : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ z), Nat.cast_one]
    rw [hsub]; dsimp [z] at hfl ⊢; linarith only [hfl, hr27_8]
  have hlogz_ge : (1 / 5 : ℝ) * Real.log (N : ℝ) ≤ Real.log (z : ℝ) := by
    have hz_lo : (1 / 2 : ℝ) * (N : ℝ) ^ (27 / 100 : ℝ) ≤ (z : ℝ) := by
      have hfl := Nat.lt_floor_add_one ((N : ℝ) ^ (27 / 100 : ℝ))
      dsimp [z] at hfl ⊢; linarith only [hfl, hr27_8]
    have hlog2_le1 : Real.log 2 ≤ 1 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]; linarith [Real.add_one_le_exp (1 : ℝ)]
    have h1 := Real.log_le_log (by positivity) hz_lo
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hN_pos,
      one_div, Real.log_inv] at h1
    linarith only [h1, hlog2_le1, hlog10]
  have hN2_le : ((N + 2 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
    push_cast
    have : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
    linarith
  have h1logN2_le : 1 + Real.log ((N + 2 : ℕ) : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    have hlog2_le1 : Real.log 2 ≤ 1 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]; linarith [Real.add_one_le_exp (1 : ℝ)]
    have h1 := Real.log_le_log (Nat.cast_pos.mpr (by omega)) hN2_le
    rw [Real.log_mul (by norm_num) hN_pos.ne'] at h1
    linarith only [h1, hlog2_le1, hlog10]
  have hlogz_pos : 0 < Real.log (z : ℝ) := by linarith only [hlogz_ge, hlogN_pos]
  have hratio1 :
      (E₀ : ℝ) * ((N + 2 : ℕ) : ℝ) / ((z - 1 : ℕ) : ℝ) ≤
        8 * (N : ℝ) ^ (37 / 40 : ℝ) := by
    have hsp : (N : ℝ) ^ (39 / 200 : ℝ) * (N : ℝ) =
        (N : ℝ) ^ (27 / 100 : ℝ) * (N : ℝ) ^ (37 / 40 : ℝ) := by
      nth_rw 2 [← Real.rpow_one (N : ℝ)]
      rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]; congr 1; norm_num
    calc (E₀ : ℝ) * ((N + 2 : ℕ) : ℝ) / ((z - 1 : ℕ) : ℝ)
        ≤ ((N : ℝ) ^ (39 / 200 : ℝ) * (2 * (N : ℝ))) /
            ((1 / 4 : ℝ) * (N : ℝ) ^ (27 / 100 : ℝ)) :=
          div_le_div₀ (by positivity)
            (mul_le_mul hE_le hN2_le (Nat.cast_nonneg _) (by positivity))
            (by positivity) hz1_ge
      _ = (2 * ((N : ℝ) ^ (27 / 100 : ℝ) * (N : ℝ) ^ (37 / 40 : ℝ))) /
            ((1 / 4 : ℝ) * (N : ℝ) ^ (27 / 100 : ℝ)) := by rw [← hsp]; ring
      _ = 8 * (N : ℝ) ^ (37 / 40 : ℝ) := by
          field_simp [(Real.rpow_pos_of_pos hN_pos _).ne']; ring
  have hratio2 :
      8 * C₂ * (1 + Real.log ((N + 2 : ℕ) : ℝ)) ^ 4 / Real.log (z : ℝ) ≤
        640 * C₂ * (Real.log (N : ℝ)) ^ 3 := by
    have hp4 : (1 + Real.log ((N + 2 : ℕ) : ℝ)) ^ 4 ≤ 16 * (Real.log (N : ℝ)) ^ 4 := by
      calc (1 + Real.log ((N + 2 : ℕ) : ℝ)) ^ 4
          ≤ (2 * Real.log (N : ℝ)) ^ 4 :=
            pow_le_pow_left₀
              (add_nonneg zero_le_one
                (Real.log_nonneg (by exact_mod_cast (show 1 ≤ N + 2 by omega))))
              h1logN2_le 4
        _ = 16 * (Real.log (N : ℝ)) ^ 4 := by ring
    calc 8 * C₂ * (1 + Real.log ((N + 2 : ℕ) : ℝ)) ^ 4 / Real.log (z : ℝ)
        ≤ (8 * C₂ * (16 * (Real.log (N : ℝ)) ^ 4)) / ((1 / 5 : ℝ) * Real.log (N : ℝ)) :=
          div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left hp4 (by positivity)) (by positivity) hlogz_ge
      _ = 640 * C₂ * (Real.log (N : ℝ)) ^ 3 := by
          field_simp [hlogN_pos.ne']; ring
  have hlog5_bound : (Real.log (N : ℝ)) ^ 5 ≤ (500 : ℝ) ^ 5 * (N : ℝ) ^ (1 / 20 : ℝ) := by
    have hlr : Real.log (N : ℝ) ≤ 100 * (N : ℝ) ^ (1 / 100 : ℝ) := by
      have h := Real.log_le_rpow_div hN_pos.le (by norm_num : (0 : ℝ) < 1 / 100)
      linarith only [h]
    calc (Real.log (N : ℝ)) ^ 5
        ≤ (100 * (N : ℝ) ^ (1 / 100 : ℝ)) ^ 5 := pow_le_pow_left₀ hlogN_pos.le hlr 5
      _ ≤ (500 * (N : ℝ) ^ (1 / 100 : ℝ)) ^ 5 :=
          pow_le_pow_left₀ (by positivity)
            (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) 5
      _ = (500 : ℝ) ^ 5 * ((N : ℝ) ^ (1 / 100 : ℝ)) ^ 5 := mul_pow _ _ _
      _ = (500 : ℝ) ^ 5 * (N : ℝ) ^ (1 / 20 : ℝ) := by
          rw [← Real.rpow_natCast ((N : ℝ) ^ (1 / 100 : ℝ)) 5, ← Real.rpow_mul hN_pos.le]
          congr 2; norm_num
  have hprod_lt :
      (8 * (N : ℝ) ^ (37 / 40 : ℝ)) * (640 * C₂ * (Real.log (N : ℝ)) ^ 3) <
        ε₀ * twinSieveScale C₂ N := by
    unfold twinSieveScale
    rw [mul_div_assoc', lt_div_iff₀ (sq_pos_of_pos hlogN_pos)]
    have hspN : (N : ℝ) =
        (N : ℝ) ^ (37 / 40 : ℝ) * (N : ℝ) ^ (1 / 20 : ℝ) * (N : ℝ) ^ (1 / 40 : ℝ) := by
      conv_lhs => rw [← Real.rpow_one (N : ℝ)]
      rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]; congr 1; norm_num

    calc ((8 * (N : ℝ) ^ (37 / 40 : ℝ)) * (640 * C₂ * (Real.log (N : ℝ)) ^ 3)) *
          (Real.log (N : ℝ)) ^ 2
        = (2 * C₂ * (N : ℝ) ^ (37 / 40 : ℝ)) * (2560 * (Real.log (N : ℝ)) ^ 5) := by ring
      _ ≤ (2 * C₂ * (N : ℝ) ^ (37 / 40 : ℝ)) *
            (2560 * ((500 : ℝ) ^ 5 * (N : ℝ) ^ (1 / 20 : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hlog5_bound (by norm_num)) (by positivity)
      _ = (2 * C₂ * (N : ℝ) ^ (37 / 40 : ℝ) * (N : ℝ) ^ (1 / 20 : ℝ)) *
            (2560 * (500 : ℝ) ^ 5) := by ring
      _ < (2 * C₂ * (N : ℝ) ^ (37 / 40 : ℝ) * (N : ℝ) ^ (1 / 20 : ℝ)) *
            (ε₀ * (N : ℝ) ^ (1 / 40 : ℝ)) := by
          have hconst : 2560 * (500 : ℝ) ^ 5 ≤ 1280 * (640 : ℝ) ^ 5 := by norm_num
          have h1 : (1280 * (640 : ℝ) ^ 5) / ε₀ < (N : ℝ) ^ (1 / 40 : ℝ) := by linarith only [hsave]
          have hmul := (div_lt_iff₀ hε₀).mp h1
          have hlt2 : 2560 * (500 : ℝ) ^ 5 < ε₀ * (N : ℝ) ^ (1 / 40 : ℝ) := by
            linarith only [hconst, hmul]
          exact mul_lt_mul_of_pos_left hlt2 (by positivity)
      _ = ε₀ * (2 * C₂ * (N : ℝ)) := by
          conv_rhs => rw [hspN]
          ring
  refine lt_of_le_of_lt (hmain.trans ?_) hprod_lt
  exact mul_le_mul hratio1 hratio2 (by positivity) (by positivity)

/-! #### Section 5D: Culminating End-to-End `θ_E = 39/200` (`R₃ = 0`) Master Theorems Wiring
Both Pascadi Product Weights (`siftedTwinCandidates_ge_of_pascadiProductWeights`) and
Twin-Prime-Free Composite Centered Bilinear `R₁₂` (`centeredBilinearR12Discrepancy`) -/

/-- Eventual `N + 2 ≤ R_scale (39 / 200) N * ⌊N^{27/100}⌋₊ ^ 3` (`R₃ = 0` threshold). -/
theorem eventually_add_two_le_R_scale_39_200_mul_floor_27_100_cube :
    ∀ᶠ N : ℕ in Filter.atTop,
      N + 2 ≤ R_scale (39 / 200) N * ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ ^ 3 := by
  have hr27 : Tendsto (fun N : ℕ => (N : ℝ) ^ (27 / 100 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 27 / 100)).comp tendsto_natCast_atTop_atTop
  have hr39 : Tendsto (fun N : ℕ => (N : ℝ) ^ (39 / 200 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 39 / 200)).comp tendsto_natCast_atTop_atTop
  have hr005 : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 200 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 200)).comp tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_ge_atTop 4,
    hr27.eventually_ge_atTop 4, hr39.eventually_ge_atTop 4, hr005.eventually_ge_atTop 32]
    with N hN4 hz4 hE4 hgap
  set z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
  set E₀ := R_scale (39 / 200) N
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hz_lo : (1 / 2 : ℝ) * (N : ℝ) ^ (27 / 100 : ℝ) ≤ (z : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((N : ℝ) ^ (27 / 100 : ℝ))
    dsimp [z] at hlt ⊢; linarith
  have hE_lo : (1 / 2 : ℝ) * (N : ℝ) ^ (39 / 200 : ℝ) ≤ (E₀ : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((N : ℝ) ^ (39 / 200 : ℝ))
    have hfl_le : (⌊(N : ℝ) ^ (39 / 200 : ℝ)⌋₊ : ℝ) ≤ (E₀ : ℝ) := by
      exact_mod_cast (le_max_right 1 ⌊(N : ℝ) ^ (39 / 200 : ℝ)⌋₊)
    linarith
  have hz3 : ((1 / 2 : ℝ) * (N : ℝ) ^ (27 / 100 : ℝ)) ^ 3 ≤ (z : ℝ) ^ 3 :=
    pow_le_pow_left₀ (by positivity) hz_lo 3
  have hprod_lo : (2 : ℝ) * (N : ℝ) ≤ (E₀ : ℝ) * (z : ℝ) ^ 3 := by
    calc (2 : ℝ) * (N : ℝ)
        = (1 / 16 : ℝ) * ((32 : ℝ) * (N : ℝ)) := by ring
      _ ≤ (1 / 16 : ℝ) * ((N : ℝ) ^ (1 / 200 : ℝ) * (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hgap hN_pos.le) (by norm_num)
      _ = ((1 / 2 : ℝ) * (N : ℝ) ^ (39 / 200 : ℝ)) *
            (((1 / 2 : ℝ) * (N : ℝ) ^ (27 / 100 : ℝ)) ^ 3) := by
          rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (27 / 100 : ℝ)) 3,
            ← Real.rpow_mul hN_pos.le]
          have h1 : (N : ℝ) ^ (1 / 200 : ℝ) * (N : ℝ) = (N : ℝ) ^ (201 / 200 : ℝ) := by
            nth_rw 2 [← Real.rpow_one (N : ℝ)]
            rw [← Real.rpow_add hN_pos]; congr 1; norm_num
          have h2 : (N : ℝ) ^ (39 / 200 : ℝ) * (N : ℝ) ^ ((27 / 100 : ℝ) * (3 : ℕ)) =
              (N : ℝ) ^ (201 / 200 : ℝ) := by
            rw [← Real.rpow_add hN_pos]; congr 1; norm_num
          rw [h1]; linear_combination (1 / 16 : ℝ) * h2.symm
      _ ≤ (E₀ : ℝ) * (z : ℝ) ^ 3 :=
          mul_le_mul hE_lo hz3 (by positivity) (Nat.cast_nonneg _)
  have hcast : ((N + 2 : ℕ) : ℝ) ≤ ((E₀ * z ^ 3 : ℕ) : ℝ) := by
    have hN4_r : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
    push_cast; linarith
  exact Nat.cast_le.mp hcast

/-- **Unconditional 1-Variable Bilinear Baseline (`bilinearR12OneVarModel - regimeIOneVarZeroSliceModel
≤ -(84 / 1000) * twinSieveScale`)**:
Combines the unconditional PNT+Mertens proof of `roughOneVarLiouvilleModel ≤ -(85 / 1000) * W`,
the `d = 1` sub-BV discharge of `regimeIOneVarLiouvilleModel`, and the unconditional `o(W)`
discharge of `bilinearR2DiagOneVarModel` via `roughOneVarLiouvilleModel_sub_regIModel_eq_bilinearR12_at_R3Zero`. -/
theorem eventually_bilinearR12OneVarModel_sub_regIZeroModel_le_neg_84_div_1000
    {C₂ C_BV : ℝ} (hC₂ : 0 < C₂) (hCBV : 0 ≤ C_BV)
    (M_BV : ℕ → ℕ → ℝ)
    (hM_nn : ∀ X d : ℕ, 0 ≤ M_BV X d)
    (hM_ap : ∀ X A d r : ℕ, 1 ≤ d →
      ∀ K ∈ Finset.Ioc A X,
        |∑ k ∈ apIoc A K d r, (liouvilleSign k : ℝ)| ≤ M_BV X d)
    (hbv49 : ∀ᶠ X : ℕ in Filter.atTop,
      (∑ d ∈ (Finset.Icc 1 X).filter (fun d : ℕ => (d : ℝ) ≤ (X : ℝ) ^ (49 / 100 : ℝ)), M_BV X d) ≤
        C_BV * (X : ℝ) / (Real.log (X : ℝ)) ^ 4) :
    ∀ᶠ N : ℕ in Filter.atTop,
      bilinearR12OneVarModel C₂
        ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (39 / 200) N)
        ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N -
      regimeIOneVarZeroSliceModel C₂
        ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (39 / 200) N)
        ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N ≤
        -(84 / 1000 : ℝ) * twinSieveScale C₂ N := by
  have hr27 : Tendsto (fun N : ℕ => (N : ℝ) ^ (27 / 100 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 27 / 100)).comp tendsto_natCast_atTop_atTop
  filter_upwards [(hr27.eventually_ge_atTop (3 : ℕ)).mono fun _ h => Nat.le_floor h,
    eventually_add_two_le_R_scale_39_200_mul_floor_27_100_cube,
    eventually_roughOneVarLiouvilleModel_le_neg_85_div_1000 hC₂,
    eventually_abs_regimeIOneVarLiouvilleModel_39_200_lt_twinSieveScale
      (C₂ := C₂) (C_BV := C_BV) (ε₀ := (1 / 2000 : ℝ))
      hC₂ hCBV (by norm_num) M_BV hM_nn hM_ap hbv49,
    eventually_abs_bilinearR2DiagOneVarModel_39_200_lt_twinSieveScale
      (C₂ := C₂) (ε₀ := (1 / 2000 : ℝ)) hC₂ (by norm_num)]
    with N hz3 hR3 hrough hregI hdiag
  have hE1 : 1 ≤ R_scale (39 / 200) N := one_le_R_scale (39 / 200) N
  have hid := roughOneVarLiouvilleModel_sub_regIModel_eq_bilinearR12_at_R3Zero
    C₂ (D := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊) hz3 hE1 (by omega) hR3
  have hregI_lo := (abs_lt.mp hregI).1
  have hdiag_lo := (abs_lt.mp hdiag).1
  have hW_nn : 0 ≤ twinSieveScale C₂ N := by
    unfold twinSieveScale; exact div_nonneg (by positivity) (sq_nonneg _)
  linarith only [hid, hrough, hregI_lo, hdiag_lo, hW_nn]

/-- **Culminating Quantitative `∀ᶠ N` Twin-Prime Lower Bound at `θ_E = 39/200` (`R₃ = 0`)
Wiring Pascadi's Concrete Variable-Level Product Weights and Twin-Prime-Free Composite Centered
Bilinear `R₁₂`**:
Directly connects:
1. Pascadi's concrete collar partition `pascadiCollarPartition K_col N` and concave variable
   levels `pascadiBaseLevel ε_P N`, `pascadiCollarLevel K_col ε_P N` (`1 ≤ K_col`, `0 < ε_P ≤ 1/5000`)
   via `siftedTwinCandidates_ge_of_pascadiProductWeights` (`InPascadiDWellNat`,
   `pascadiTotientMainTerm`, `pascadiBaseSignedDiscrepancy`, `pascadiProductSignedIntervalDiscrepancy`),
   with **zero** direct assumption on `(siftedTwinCandidates ...).card`; and
2. The composite-only twin-prime-free centered bilinear `(M, r)` discrepancy
   `centeredBilinearR12Discrepancy - centeredRegimeIZeroSliceDiscrepancy` (with `R₃ = 0` identically
   and **zero `hrough_oneVar` hypothesis**),
to the quantitative asymptotic window lower bound
`(1 / 2000) * twinSieveScale C₂ N ≤ (twinPrimesInWindow ⌊N^{27/100}⌋₊ N).card` for **all
sufficiently large `N`** (`∀ᶠ N : ℕ in Filter.atTop`, matching the `∀ᶠ N` quantifier of Pintz
`arXiv:1004.1067`, Theorem 2). -/
theorem eventually_twinPrimesInWindow_ge_at_39_200_R3Zero_of_pascadiProductWeights_and_centeredBilinearR12
    {C₂ C_BV C_ms C_M2 θ_switch ε ε_P : ℝ} (J_base J_col K_col J_sw : ℕ)
    (hK : 1 ≤ K_col)
    (hC₂ : 0 < C₂) (hCBV : 0 ≤ C_BV) (hCms : 0 ≤ C_ms) (hCM2 : 0 ≤ C_M2)
    (hθ : 54 / 100 ≤ θ_switch - ε) (hθ_hi : θ_switch ≤ 545 / 1000)
    (hε_pos : 0 < ε) (hε_hi : ε ≤ 1 / 1000)
    (hεP_pos : 0 < ε_P) (hεP_hi : ε_P ≤ 1 / 5000)
    (M_BV : ℕ → ℕ → ℝ)
    (hM_nn : ∀ X d : ℕ, 0 ≤ M_BV X d)
    (hM_ap : ∀ X A d r : ℕ, 1 ≤ d →
      ∀ K ∈ Finset.Ioc A X,
        |∑ k ∈ apIoc A K d r, (liouvilleSign k : ℝ)| ≤ M_BV X d)
    (hbv49 : ∀ᶠ X : ℕ in Filter.atTop,
      (∑ d ∈ (Finset.Icc 1 X).filter (fun d : ℕ => (d : ℝ) ≤ (X : ℝ) ^ (49 / 100 : ℝ)), M_BV X d) ≤
        C_BV * (X : ℝ) / (Real.log (X : ℝ)) ^ 4)
    (lamMinus : ℕ → ℕ → ℝ) (lamProd : ℕ → ℕ → ℕ → ℝ) (E_pasc_main : ℕ → ℝ)
    (D_switch : ℕ → ℕ) (lamPlus : ℕ → ℕ → ℝ) (E_switch_main : ℕ → ℝ)
    (hev : ∀ᶠ N : ℕ in Filter.atTop,
      let z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
      let E₀ := R_scale (39 / 200) N
      let P := pascadiCollarPartition K_col N
      let D₀ := pascadiBaseLevel ε_P N
      let D_col := pascadiCollarLevel K_col ε_P N
      let E_pasc_disc :=
        |pascadiBaseSignedDiscrepancy D₀ z N (lamMinus N)| +
          ∑ j ∈ Finset.range K_col,
            |pascadiProductSignedIntervalDiscrepancy (D_col j) (P j) (P (j + 1)) z N
              (lamProd N j)|
      -- (1) Pascadi `InPascadiDWellNat`-supported product linear-sieve weights & main term:
      IsOddSplitWellFactorable J_base (D₀ : ℝ) (lamMinus N) ∧
      (∀ d : ℕ, ¬ InPascadiDWellNat D₀ d → lamMinus N d = 0) ∧
      (∀ j ∈ Finset.range K_col,
        IsOddSplitWellFactorable J_col (D_col j : ℝ) (lamProd N j)) ∧
      (∀ j ∈ Finset.range K_col,
        ∀ d : ℕ, ¬ InPascadiDWellNat (D_col j) d → lamProd N j d = 0) ∧
      (∀ p ∈ (Finset.Ioc z N).filter Nat.Prime,
        (∑ d ∈ pascadiBaseSupport D₀, if d ∣ (p + 2) then lamMinus N d else 0) ≤
          if IsRough (P 0) (p + 2) then (1 : ℝ) else 0) ∧
      (∀ j ∈ Finset.range K_col,
        ∀ p₁ ∈ (Finset.Ico (P j) (P (j + 1))).filter Nat.Prime,
        ∀ p ∈ (Finset.Ioc z N).filter Nat.Prime,
          (0 : ℝ) ≤ ∑ c ∈ pascadiQuotientSupport (D_col j) p₁,
            if p₁ * c ∣ (p + 2) then lamProd N j (p₁ * c) else 0) ∧
      (∀ j ∈ Finset.range K_col,
        ∀ p₁ ∈ (Finset.Ico (P j) (P (j + 1))).filter Nat.Prime,
        ∀ p ∈ siftedTwinPrimeCollarSlice p₁ z N,
          (1 : ℝ) ≤ ∑ c ∈ pascadiQuotientSupport (D_col j) p₁,
            if p₁ * c ∣ (p + 2) then lamProd N j (p₁ * c) else 0) ∧
      ((pascadiBuchstabDensity (27 / 100) - 18 * ε_P - 4 * ε) * twinSieveScale C₂ N -
          E_pasc_main N) ≤
        ((∑ d ∈ pascadiBaseSupport D₀, lamMinus N d * pascadiTotientMainTerm z N d) -
          ∑ j ∈ Finset.range K_col,
            ∑ p₁ ∈ (Finset.Ico (P j) (P (j + 1))).filter Nat.Prime,
              ∑ c ∈ pascadiQuotientSupport (D_col j) p₁,
                lamProd N j (p₁ * c) * pascadiTotientMainTerm z N (p₁ * c)) ∧
      -- (2) Maynard II Section 9 + Proposition 8.2 top-band switched triprime sieve:
      (N : ℝ) ^ (θ_switch - ε) ≤ (D_switch N : ℝ) ∧
      (D_switch N : ℝ) ≤ (N : ℝ) ^ θ_switch ∧
      IsOddSplitWellFactorable J_sw (D_switch N : ℝ) (lamPlus N) ∧
      (∀ n : ℕ, 1 ≤ n →
        0 ≤ ∑ d ∈ Finset.Icc 1 (D_switch N), if d ∣ n then lamPlus N d else 0) ∧
      (∀ p : ℕ, Nat.Prime p → z < p →
        1 ≤ ∑ d ∈ Finset.Icc 1 (D_switch N), if d ∣ p then lamPlus N d else 0) ∧
      (∑ d ∈ Finset.Icc 1 (D_switch N),
        lamPlus N d *
          ∑ b ∈ triprimeTopBandBoxes z z N, triprimeShortPrimeMainTerm z N b d) ≤
        (2 / (θ_switch - ε)) *
          (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) *
          twinSieveScale C₂ N + E_switch_main N ∧
      (∀ b ∈ triprimeTopBandBoxes z z N,
        ∀ α β : ℕ → ℝ,
          IsOddBoundedConvolution
            (topBandMaynardSplitQ₁ ε N b)
            (topBandMaynardSplitQ₂ θ_switch ε N b) α β →
          |∑ d ∈ Finset.Icc 1 ⌊(N : ℝ) ^ θ_switch⌋₊,
            (∑ mn ∈ d.divisorsAntidiagonal, α mn.1 * β mn.2) *
              triprimeShortPrimeDiscrepancy z N b d| ≤
            maynardIIBoxPolylogBound C_M2 41 N b) ∧
      -- (3) Sparse-progression 2-point mean square & twin-prime-free composite `(M, r)` discrepancy:
      weightedLongInnerTwoPointSqSum39_200 z E₀ N ≤
        C_ms * (N : ℝ) / (1 + Real.log (N : ℝ)) ^ 21 ∧
      (centeredBilinearR12Discrepancy C₂ z E₀ z N -
        centeredRegimeIZeroSliceDiscrepancy C₂ z E₀ z N +
        E_pasc_main N + E_pasc_disc + 2 * E_switch_main N) ≤
        (171 / 2000 : ℝ) * twinSieveScale C₂ N) :
    ∀ᶠ N : ℕ in Filter.atTop,
      (1 / 2000 : ℝ) * twinSieveScale C₂ N ≤
        ((twinPrimesInWindow ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N).card : ℝ) := by
  let E_disc_tot : ℕ → ℝ := fun N =>
    let z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
    let P := pascadiCollarPartition K_col N
    let D₀ := pascadiBaseLevel ε_P N
    let D_col := pascadiCollarLevel K_col ε_P N
    E_pasc_main N +
      (|pascadiBaseSignedDiscrepancy D₀ z N (lamMinus N)| +
        ∑ j ∈ Finset.range K_col,
          |pascadiProductSignedIntervalDiscrepancy (D_col j) (P j) (P (j + 1)) z N
            (lamProd N j)|)
  have hr27 : Tendsto (fun N : ℕ => (N : ℝ) ^ (27 / 100 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 27 / 100)).comp tendsto_natCast_atTop_atTop
  have hev_core := eventually_unified39_200_R3Zero_quarterRough_surplus_core
    J_sw hC₂ hCBV hCms hθ hθ_hi hε_pos hε_hi hεP_pos.le hεP_hi
    M_BV hM_nn hM_ap hbv49 D_switch lamPlus E_disc_tot E_switch_main
    (maynardIIBoxPolylogBound C_M2 41)
  filter_upwards [hev, hev_core,
    eventually_pascadiCollarPartition_and_levels_valid hK hεP_pos (hεP_hi.trans (by norm_num)),
    (hr27.eventually_ge_atTop (3 : ℕ)).mono fun _ h => Nat.le_floor h,
    eventually_add_two_lt_floor_rpow_27_100_pow_four,
    eventually_add_two_le_R_scale_39_200_mul_floor_27_100_cube,
    eventually_39_200_shiftedPrimeSum_eq_R0_add_R1_add_R2,
    eventually_crossingCollarMOnePrimeSum_39_200_lt
      (C₂ := C₂) (ε₀ := (1 / 4000 : ℝ)) hC₂ (by norm_num),
    eventually_abs_regimeIOneVarLiouvilleModel_39_200_lt_twinSieveScale
      (C₂ := C₂) (C_BV := C_BV) (ε₀ := (1 / 2000 : ℝ))
      hC₂ hCBV (by norm_num) M_BV hM_nn hM_ap hbv49,
    eventually_roughOneVarLiouvilleModel_le_neg_85_div_1000 hC₂,
    eventually_abs_crossingCollarR2DiagSum_39_200_lt_twinSieveScale
      (C₂ := C₂) (ε₀ := (1 / 4000 : ℝ)) hC₂ (by norm_num),
    eventually_abs_bilinearR2DiagOneVarModel_39_200_lt_twinSieveScale
      (C₂ := C₂) (ε₀ := (1 / 4000 : ℝ)) hC₂ (by norm_num),
    eventually_sum_triprimeTopBandBoxes_maynardIIPolylog_lt_twinSieveScale
      (C₂ := C₂) (C_M2 := C_M2) (ε₀ := (1 / 4000 : ℝ)) J_sw (le_refl 41) hC₂ hCM2 (by norm_num)]
    with N hN hcoreN ⟨hP0_3, hPK, hPmono, _⟩ hz3 hlt_z4 hR3 ⟨_, hslice_eq⟩ ⟨hm1_nn, _⟩
      hregI_lt hrough_le hdiag_p_lt hdiag_m_lt hm2_lt
  rcases hN with ⟨hwf_b, hsupp_b, hwf_c, hsupp_c, hlow, hhigh_nn, hhigh_one, hpasc_main,
    hDs_lo, hDs_hi, hwf_sw, hsw_nn, hsw_pr, hsw_main, hbfi, hw2sq, hbilin_bud⟩
  set z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
  set E₀ := R_scale (39 / 200) N
  have hE1 : 1 ≤ E₀ := one_le_R_scale (39 / 200) N
  -- Apply `siftedTwinCandidates_ge_of_pascadiProductWeights` directly:
  have hpasc_sieve := siftedTwinCandidates_ge_of_pascadiProductWeights
    (D := z) (N := N) (pascadiCollarPartition K_col N) hP0_3 hPK hPmono
    (lamMinus N) (pascadiCollarLevel K_col ε_P N) (lamProd N)
    hwf_b hsupp_b hwf_c hsupp_c hlow hhigh_nn hhigh_one
  have hcand_ge :
      ((pascadiBuchstabDensity (27 / 100) - 18 * ε_P - 4 * ε) * twinSieveScale C₂ N -
        E_disc_tot N) ≤
        ((siftedTwinCandidates z z N).card : ℝ) := by
    dsimp [E_disc_tot, z] at hpasc_main hpasc_sieve ⊢
    linarith only [hpasc_main, hpasc_sieve]
  -- Transfer composite-only `centeredBilinearR12Discrepancy - centeredRegimeIZeroSliceDiscrepancy`
  -- to `centeredCrossingCollarPrimeDiscrepancy` and then to `R₀ + R₁ + R₂`:
  have hcent_col := centeredCrossingCollarPrimeDiscrepancy_eq_centeredBilinearR12_at_R3Zero
    C₂ (D := z) hz3 hE1 (by omega) hlt_z4 hR3
  have hdiag_p_hi := (le_abs_self _).trans hdiag_p_lt.le
  have hdiag_m_lo := (abs_lt.mp hdiag_m_lt).1
  have hcent_le :
      centeredCrossingCollarPrimeDiscrepancy C₂ z E₀ z N +
        E_disc_tot N + 2 * E_switch_main N ≤
        (86 / 1000 : ℝ) * twinSieveScale C₂ N := by
    dsimp [E_disc_tot, z, E₀] at hbilin_bud hcent_col hdiag_p_hi hdiag_m_lo ⊢
    linarith only [hbilin_bud, hcent_col, hdiag_p_hi, hdiag_m_lo]
  have hdecomp := crossingCollarPrimeSum_eq_roughModel_sub_regIModel_add_centeredDiscrepancy
    C₂ z N hE1 (by omega : 2 ≤ z)
  have hregI_lo := (abs_lt.mp hregI_lt).1
  have hW_nn : 0 ≤ twinSieveScale C₂ N := by
    unfold twinSieveScale; exact div_nonneg (by positivity) (sq_nonneg _)
  have hR012_le :
      (crossingCollarRoughPartSlice 0 z E₀ z N +
        crossingCollarRoughPartSlice 1 z E₀ z N +
        crossingCollarRoughPartSlice 2 z E₀ z N +
        E_disc_tot N +
        2 * (E_switch_main N +
          (J_sw : ℝ) * ∑ b ∈ triprimeTopBandBoxes z z N, maynardIIBoxPolylogBound C_M2 41 N b)) ≤
        (1 / 500 : ℝ) * twinSieveScale C₂ N := by
    rw [← hslice_eq]
    dsimp [z, E₀] at hdecomp hm1_nn hrough_le hregI_lo hcent_le hm2_lt ⊢
    linarith only [hdecomp, hm1_nn, hrough_le, hregI_lo, hcent_le, hm2_lt.le, hW_nn]
  have hsurplus := hcoreN ⟨hDs_lo, hDs_hi, hwf_sw, hsw_nn, hsw_pr, hcand_ge, hsw_main, hbfi,
    hw2sq, hR012_le⟩
  have hqr_z := two_mul_twinPrimes_eq_sifted_sub_two_triprimes_sub_liouville
    (le_refl z) hlt_z4
  have hqr_r :
      2 * ((twinPrimesInWindow z N).card : ℝ) =
        ((siftedTwinCandidates z z N).card : ℝ) -
          2 * ((siftedTriprimeShifts z z N).card : ℝ) -
          ((∑ p ∈ siftedTwinCandidates z z N, liouvilleSign (p + 2) : ℤ) : ℝ) := by
    exact_mod_cast hqr_z
  dsimp [z] at hsurplus hqr_r ⊢
  linarith only [hsurplus, hqr_r]

/-- **Culminating End-to-End `θ_E = 39/200` (`R₃ = 0`) Master Theorem for `TwinPrimeConjecture`
Wiring Both Pascadi Product Weights (`InPascadiDWellNat`,
`siftedTwinCandidates_ge_of_pascadiProductWeights`) and Twin-Prime-Free Composite Centered
Bilinear `R₁₂` (`centeredBilinearR12Discrepancy`) on a Single `∃ᶠ N` Subsequence**:
Derives `TwinPrimeConjecture` directly from:
1. Sub-BV level-`X^{49/100}` 1-point `liouvilleSign` equidistribution (`hbv49`);
2. Pascadi's concrete collar partition `pascadiCollarPartition K_col N` and retreated variable
   `D_well` levels `pascadiBaseLevel ε_P N`, `pascadiCollarLevel K_col ε_P N` (`1 ≤ K_col`,
   `0 < ε_P ≤ 1/5000`) with `InPascadiDWellNat`-supported well-factorable product weights
   `(lamMinus N, lamProd N)` and signed product-weight interval discrepancies;
3. Maynard II Section 9 + Proposition 8.2 top-band switched triprime sieve `(D_switch N, lamPlus N)`;
4. Sparse-progression 2-point Liouville mean square `weightedLongInnerTwoPointSqSum39_200 ≤ C_ms N / (1 + log N)^21`; and
5. The strictly composite (`¬ Nat.Prime n`, twin-prime-free) centered bilinear `(M, r)` discrepancy
   `centeredBilinearR12Discrepancy - centeredRegimeIZeroSliceDiscrepancy` (`≤ (171 / 2000) * W`,
   with `R₃ = 0` identically and **zero `hrough_oneVar` hypothesis**). -/
theorem twinPrimeConjecture_at_39_200_R3Zero_of_pascadiProductWeights_and_centeredBilinearR12
    {C₂ C_BV C_ms C_M2 θ_switch ε ε_P : ℝ} (J_base J_col K_col J_sw : ℕ)
    (hK : 1 ≤ K_col)
    (hC₂ : 0 < C₂) (hCBV : 0 ≤ C_BV) (hCms : 0 ≤ C_ms) (hCM2 : 0 ≤ C_M2)
    (hθ : 54 / 100 ≤ θ_switch - ε) (hθ_hi : θ_switch ≤ 545 / 1000)
    (hε_pos : 0 < ε) (hε_hi : ε ≤ 1 / 1000)
    (hεP_pos : 0 < ε_P) (hεP_hi : ε_P ≤ 1 / 5000)
    (M_BV : ℕ → ℕ → ℝ)
    (hM_nn : ∀ X d : ℕ, 0 ≤ M_BV X d)
    (hM_ap : ∀ X A d r : ℕ, 1 ≤ d →
      ∀ K ∈ Finset.Ioc A X,
        |∑ k ∈ apIoc A K d r, (liouvilleSign k : ℝ)| ≤ M_BV X d)
    (hbv49 : ∀ᶠ X : ℕ in Filter.atTop,
      (∑ d ∈ (Finset.Icc 1 X).filter (fun d : ℕ => (d : ℝ) ≤ (X : ℝ) ^ (49 / 100 : ℝ)), M_BV X d) ≤
        C_BV * (X : ℝ) / (Real.log (X : ℝ)) ^ 4)
    (lamMinus : ℕ → ℕ → ℝ) (lamProd : ℕ → ℕ → ℕ → ℝ) (E_pasc_main : ℕ → ℝ)
    (D_switch : ℕ → ℕ) (lamPlus : ℕ → ℕ → ℝ) (E_switch_main : ℕ → ℝ)
    (hfreq : ∃ᶠ N : ℕ in Filter.atTop,
      let z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
      let E₀ := R_scale (39 / 200) N
      let P := pascadiCollarPartition K_col N
      let D₀ := pascadiBaseLevel ε_P N
      let D_col := pascadiCollarLevel K_col ε_P N
      let E_pasc_disc :=
        |pascadiBaseSignedDiscrepancy D₀ z N (lamMinus N)| +
          ∑ j ∈ Finset.range K_col,
            |pascadiProductSignedIntervalDiscrepancy (D_col j) (P j) (P (j + 1)) z N
              (lamProd N j)|
      IsOddSplitWellFactorable J_base (D₀ : ℝ) (lamMinus N) ∧
      (∀ d : ℕ, ¬ InPascadiDWellNat D₀ d → lamMinus N d = 0) ∧
      (∀ j ∈ Finset.range K_col,
        IsOddSplitWellFactorable J_col (D_col j : ℝ) (lamProd N j)) ∧
      (∀ j ∈ Finset.range K_col,
        ∀ d : ℕ, ¬ InPascadiDWellNat (D_col j) d → lamProd N j d = 0) ∧
      (∀ p ∈ (Finset.Ioc z N).filter Nat.Prime,
        (∑ d ∈ pascadiBaseSupport D₀, if d ∣ (p + 2) then lamMinus N d else 0) ≤
          if IsRough (P 0) (p + 2) then (1 : ℝ) else 0) ∧
      (∀ j ∈ Finset.range K_col,
        ∀ p₁ ∈ (Finset.Ico (P j) (P (j + 1))).filter Nat.Prime,
        ∀ p ∈ (Finset.Ioc z N).filter Nat.Prime,
          (0 : ℝ) ≤ ∑ c ∈ pascadiQuotientSupport (D_col j) p₁,
            if p₁ * c ∣ (p + 2) then lamProd N j (p₁ * c) else 0) ∧
      (∀ j ∈ Finset.range K_col,
        ∀ p₁ ∈ (Finset.Ico (P j) (P (j + 1))).filter Nat.Prime,
        ∀ p ∈ siftedTwinPrimeCollarSlice p₁ z N,
          (1 : ℝ) ≤ ∑ c ∈ pascadiQuotientSupport (D_col j) p₁,
            if p₁ * c ∣ (p + 2) then lamProd N j (p₁ * c) else 0) ∧
      ((pascadiBuchstabDensity (27 / 100) - 18 * ε_P - 4 * ε) * twinSieveScale C₂ N -
          E_pasc_main N) ≤
        ((∑ d ∈ pascadiBaseSupport D₀, lamMinus N d * pascadiTotientMainTerm z N d) -
          ∑ j ∈ Finset.range K_col,
            ∑ p₁ ∈ (Finset.Ico (P j) (P (j + 1))).filter Nat.Prime,
              ∑ c ∈ pascadiQuotientSupport (D_col j) p₁,
                lamProd N j (p₁ * c) * pascadiTotientMainTerm z N (p₁ * c)) ∧
      (N : ℝ) ^ (θ_switch - ε) ≤ (D_switch N : ℝ) ∧
      (D_switch N : ℝ) ≤ (N : ℝ) ^ θ_switch ∧
      IsOddSplitWellFactorable J_sw (D_switch N : ℝ) (lamPlus N) ∧
      (∀ n : ℕ, 1 ≤ n →
        0 ≤ ∑ d ∈ Finset.Icc 1 (D_switch N), if d ∣ n then lamPlus N d else 0) ∧
      (∀ p : ℕ, Nat.Prime p → z < p →
        1 ≤ ∑ d ∈ Finset.Icc 1 (D_switch N), if d ∣ p then lamPlus N d else 0) ∧
      (∑ d ∈ Finset.Icc 1 (D_switch N),
        lamPlus N d *
          ∑ b ∈ triprimeTopBandBoxes z z N, triprimeShortPrimeMainTerm z N b d) ≤
        (2 / (θ_switch - ε)) *
          (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) *
          twinSieveScale C₂ N + E_switch_main N ∧
      (∀ b ∈ triprimeTopBandBoxes z z N,
        ∀ α β : ℕ → ℝ,
          IsOddBoundedConvolution
            (topBandMaynardSplitQ₁ ε N b)
            (topBandMaynardSplitQ₂ θ_switch ε N b) α β →
          |∑ d ∈ Finset.Icc 1 ⌊(N : ℝ) ^ θ_switch⌋₊,
            (∑ mn ∈ d.divisorsAntidiagonal, α mn.1 * β mn.2) *
              triprimeShortPrimeDiscrepancy z N b d| ≤
            maynardIIBoxPolylogBound C_M2 41 N b) ∧
      weightedLongInnerTwoPointSqSum39_200 z E₀ N ≤
        C_ms * (N : ℝ) / (1 + Real.log (N : ℝ)) ^ 21 ∧
      (centeredBilinearR12Discrepancy C₂ z E₀ z N -
        centeredRegimeIZeroSliceDiscrepancy C₂ z E₀ z N +
        E_pasc_main N + E_pasc_disc + 2 * E_switch_main N) ≤
        (171 / 2000 : ℝ) * twinSieveScale C₂ N) :
    TwinPrimeConjecture := by
  let E_disc_tot : ℕ → ℝ := fun N =>
    let z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
    let P := pascadiCollarPartition K_col N
    let D₀ := pascadiBaseLevel ε_P N
    let D_col := pascadiCollarLevel K_col ε_P N
    E_pasc_main N +
      (|pascadiBaseSignedDiscrepancy D₀ z N (lamMinus N)| +
        ∑ j ∈ Finset.range K_col,
          |pascadiProductSignedIntervalDiscrepancy (D_col j) (P j) (P (j + 1)) z N
            (lamProd N j)|)
  have hr27 : Tendsto (fun N : ℕ => (N : ℝ) ^ (27 / 100 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 27 / 100)).comp tendsto_natCast_atTop_atTop
  refine twinPrimeConjecture_at_39_200_R3Zero_with_epsPRetreat_and_centeredCollar
    J_sw hC₂ hCBV hCms hCM2 hθ hθ_hi hε_pos hε_hi hεP_pos.le hεP_hi
    M_BV hM_nn hM_ap hbv49 D_switch lamPlus E_disc_tot E_switch_main ?_
  have hev_aux :=
    (eventually_pascadiCollarPartition_and_levels_valid hK hεP_pos (hεP_hi.trans (by norm_num))).and
    (((hr27.eventually_ge_atTop (3 : ℕ)).mono fun _ h => Nat.le_floor h).and
    (eventually_add_two_lt_floor_rpow_27_100_pow_four.and
    (eventually_add_two_le_R_scale_39_200_mul_floor_27_100_cube.and
    ((eventually_abs_crossingCollarR2DiagSum_39_200_lt_twinSieveScale
      (C₂ := C₂) (ε₀ := (1 / 4000 : ℝ)) hC₂ (by norm_num)).and
     (eventually_abs_bilinearR2DiagOneVarModel_39_200_lt_twinSieveScale
      (C₂ := C₂) (ε₀ := (1 / 4000 : ℝ)) hC₂ (by norm_num))))))
  refine (hfreq.and_eventually hev_aux).mono ?_
  rintro N ⟨⟨hwf_b, hsupp_b, hwf_c, hsupp_c, hlow, hhigh_nn, hhigh_one, hpasc_main,
    hDs_lo, hDs_hi, hwf_sw, hsw_nn, hsw_pr, hsw_main, hbfi, hw2sq, hbilin_bud⟩,
    ⟨⟨hP0_3, hPK, hPmono, _⟩, hz3, hlt_z4, hR3, hdiag_p_lt, hdiag_m_lt⟩⟩
  set z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
  set E₀ := R_scale (39 / 200) N
  have hE1 : 1 ≤ E₀ := one_le_R_scale (39 / 200) N
  have hpasc_sieve := siftedTwinCandidates_ge_of_pascadiProductWeights
    (D := z) (N := N) (pascadiCollarPartition K_col N) hP0_3 hPK hPmono
    (lamMinus N) (pascadiCollarLevel K_col ε_P N) (lamProd N)
    hwf_b hsupp_b hwf_c hsupp_c hlow hhigh_nn hhigh_one
  have hcand_ge :
      ((pascadiBuchstabDensity (27 / 100) - 18 * ε_P - 4 * ε) * twinSieveScale C₂ N -
        E_disc_tot N) ≤
        ((siftedTwinCandidates z z N).card : ℝ) := by
    dsimp [E_disc_tot, z] at hpasc_main hpasc_sieve ⊢
    linarith only [hpasc_main, hpasc_sieve]
  have hcent_col := centeredCrossingCollarPrimeDiscrepancy_eq_centeredBilinearR12_at_R3Zero
    C₂ (D := z) hz3 hE1 (by omega) hlt_z4 hR3
  have hdiag_p_hi := (le_abs_self _).trans hdiag_p_lt.le
  have hdiag_m_lo := (abs_lt.mp hdiag_m_lt).1
  have hcent_le :
      centeredCrossingCollarPrimeDiscrepancy C₂ z E₀ z N +
        E_disc_tot N + 2 * E_switch_main N ≤
        (86 / 1000 : ℝ) * twinSieveScale C₂ N := by
    dsimp [E_disc_tot, z, E₀] at hbilin_bud hcent_col hdiag_p_hi hdiag_m_lo ⊢
    linarith only [hbilin_bud, hcent_col, hdiag_p_hi, hdiag_m_lo]
  exact ⟨hDs_lo, hDs_hi, hwf_sw, hsw_nn, hsw_pr, hcand_ge, hsw_main, hbfi, hw2sq, hcent_le⟩

end TruthMines.TwinPrimeParityBarrier
