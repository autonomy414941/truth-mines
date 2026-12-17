module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Order.Real
public import Mathlib.Topology.Sequences
public import TruthMines.YangMills4DMassGap.MultiTimeOSHilbert

/-!
# Self-Adjoint Quotient Operator-Norm Spectral Gap, Full 48-Element Octahedral (`O_h`) Clover Scalar Plaquette, and Mesh-Independent Continuous-Time Continuum Limit

Extends the four-dimensional `SU(N)` (`N ≥ 2`) lattice-to-continuum infrastructure in
`MultiTimeOSHilbert`, `VolumeUniformClusterGap`, `LinkReflectionPositivity`, and
`SliceCorrelatorHankel` along three directions:

1. **Exact Self-Adjoint Quotient Operator-Norm Power Law and All-Sector Spectral Gap `Δ_OS(δ)` vs.
   Single-Channel Effective Mass `m_gap`** (`osQuotientShiftOpNorm`, `osQuotientShiftOpNorm_eq_pow`,
   `osQuotientSpectralGap`,
   `exists_subseq_nonTrivial_continuum_osQuotient_spectralGap_of_seqSlab_and_halfIntervalRatio`,
   `exists_subseq_nonTrivial_continuum_osQuotient_spectralGap_of_macroscopic4DSpacetimeSlab_and_halfIntervalRatio`):
   - Defines the operator norm `‖T_n‖_op := osQuotientShiftOpNorm hΓ hbd n` of the self-adjoint
     quotient time-shift semigroup `osQuotientShift hΓ hbd n` on `OSQuotientSpace hΓ`, proves
     `osQuotientNormSq hΓ (osQuotientShift hΓ hbd n Ψ) ≤ (osQuotientShiftOpNorm hΓ hbd n)² * osQuotientNormSq hΓ Ψ`
     across all `Ψ : OSQuotientSpace hΓ`, and combines submultiplicativity with self-adjoint
     Cauchy–Schwarz log-convexity `‖T_n Ψ‖² = ⟨T_{n-1} Ψ, T_{n+1} Ψ⟩ ≤ ‖T_{n-1} Ψ‖ ‖T_{n+1} Ψ‖` to
     prove the **exact power law** `osQuotientShiftOpNorm hΓ hbd n = (osQuotientShiftOpNorm hΓ hbd 1) ^ n`
     for every `n : ℕ` whenever `∃ Ψ₀ : OSQuotientSpace hΓ, Ψ₀ ≠ 0`.
   - Separates target-sequence slab contraction (`hseq_slab` on `(Lseq k, Mseq k)`) from uniform
     macroscopic-torus slab contraction (`hmacro_4d_slab`), establishing on the unified non-trivial
     continuum quotient space `OSQuotientSpace hΓ` (`Option ι`) both the **two-sided unit-step
     operator-norm sandwich**
     `0 < c_half ^ 2 ≤ osQuotientShiftOpNorm hΓ hbd 1 ≤ exp(-δ * ((-log q₀) / d_blk)) < 1`
     and the **four-term all-sector spectral-gap vs. single-channel effective-mass chain**
     `0 < (-log q₀) / d_blk ≤ osQuotientSpectralGap hΓ hbd δ ≤ m_gap ≤ (2 * (-log c_half)) / δ`.

2. **Full 48-Element Signed Octahedral (`O_h ≅ S₃ ⋊ (ℤ/2ℤ)³`) & Charge-Conjugation (`C = +1`,
   Lattice `A_1^{++}`) 12-Plaquette Clover Scalar Observable `zeroSliceOctahedralScalarPlaquette`**:
   - Proves that the 3-plaquette positive-quadrant observable `zeroSliceCubicScalarPlaquette 0` is
     **not** invariant under spatial axis reflections (`exists_zeroSliceCubicScalarPlaquette_spatialReflectConfig_ne`),
     and constructs the 12-plaquette vertex-sharing spatial clover `zeroSliceOctahedralScalarPlaquette x`
     invariant under all `3! = 6` spatial axis permutations (`pullSpatialPerm`), all `2³ = 8` spatial
     coordinate reflections (`spatialReflectConfig`), the full `48`-element semidirect-product signed
     octahedral group `OctahedralGroup48` (`instGroupOctahedralGroup48`, faithful homomorphism
     `octahedralToPermHom_injective` on `spIsoTorus L₀ L_s` for `3 ≤ L_s`, contravariant pullback
     `octahedralActConfig_mul`), and entrywise link complex conjugation `chargeConjConfig` (`C = +1`,
     `zeroSliceOctahedralScalarPlaquette_chargeConjConfig`, `osCrossCorrelator_eq_zero_of_chargeConj_even_odd`;
     certifying lattice `A_1^{++}` quantum numbers, distinct from continuum `SO(3)` spin `J = 0^{++}`
     since cubic `A_1` subduces `J = 0, 4, 6, ...`), while preserving
     the 4D-volume-uniform all-coupling (`β > 0`) unit-step lower bound, zero-time variance floor,
     all-time positivity, and unconditional UV contact-horizon discharge.

3. **Lattice-Spacing-Uniform Positive-Time Equicontinuity and Mesh-Independent Continuous-Time
   Continuum Limit `H_cont : ℝ → ℝ`** (`posTimeStepCorrelator`,
   `sliceConnectedCorrelator_posTime_uniform_step_and_equicontinuity`,
   `continuousTimeOSCorrelator_twoSided_and_meshIndependent_massGap`,
   `exists_subseq_continuousTime_positiveTimeOrigin_compactness_of_halfIntervalRatio`,
   `exists_subseq_continuousTime_positiveTimeOrigin_massGap_of_seqSlab_and_uvHorizon`,
   `exists_subseq_continuousTime_cubicPlaquette_massGap_of_seqSlab_and_halfIntervalRatio`,
   `exists_subseq_continuousTime_octahedralPlaquette_massGap_of_seqSlab_and_halfIntervalRatio`):
   - Upgrades the discrete half-interval bound `c_half * C_k(m_k / 2) ≤ C_k(m_k)` to an `O(1 / m_k)`
     single-step ratio floor and lattice-spacing-uniform positive-time variation estimate across all
     physical times `0 ≤ s ≤ t`, extracting a single subsequence `φ` along which
     `posTimeStepCorrelator` (`C_{φ(j)}(m_{φ(j)} + ⌊t / a_{φ(j)}⌋) / C_{φ(j)}(m_{φ(j)})` for `t ≥ 0`)
     converges uniformly on every compact interval `[0, T]` to a continuous, monotone, Lipschitz
     correlator `H_cont : ℝ → ℝ` (`H_cont 0 = 1`) obeying fixed-step consistency
     `C((n + 1) m) / C(m) → H_cont(n δ)`, simultaneous `IsStieltjesHankelPositiveCorrelator` and
     `IsContinuumOSCorrelator` across every real mesh `Δt > 0`, a unit-prefactor two-sided
     continuous-time exponential sandwich across all `t ≥ 0`, and complete mesh independence
     `(-log H_cont(t)) / t → m_gap` as `t → ∞` together with
     `continuumEffectiveMass Δt (fun n => H_cont(n Δt)) → m_gap` for every `Δt > 0`.
-/

@[expose] public section

namespace TruthMines.YangMills4DMassGap

open MeasureTheory Filter Topology
open scoped BigOperators Matrix

/-! ## Section 1: Self-Adjoint Operator-Norm Power Law and All-Sector Spectral Gap on `OSQuotientSpace` -/

/-- Squared operator norm of the `n`-step quotient time-shift operator `osQuotientShift hΓ hbd n`
on `OSQuotientSpace hΓ`, defined as the supremum of `{0} ∪ { ‖T_n Ψ‖² / ‖Ψ‖² | Ψ ≠ 0 }`. -/
noncomputable def osQuotientShiftOpNormSq {ι : Type*} [Fintype ι]
    {Γ : ι → ι → ℕ → ℝ} (hΓ : IsJointMultiChannelOSGramFamily Γ)
    (hbd : ∀ α γ : ι, ∃ B : ℝ, ∀ n : ℕ, |Γ α γ n| ≤ B) (n : ℕ) : ℝ :=
  sSup ({0} ∪ { r : ℝ | ∃ Ψ : OSQuotientSpace hΓ, Ψ ≠ 0 ∧
    r = osQuotientNormSq hΓ (osQuotientShift hΓ hbd n Ψ) / osQuotientNormSq hΓ Ψ })

/-- Operator norm `‖T_n‖_op = √(osQuotientShiftOpNormSq hΓ hbd n)` of the `n`-step quotient
time-shift operator `osQuotientShift hΓ hbd n` on `OSQuotientSpace hΓ`. -/
noncomputable def osQuotientShiftOpNorm {ι : Type*} [Fintype ι]
    {Γ : ι → ι → ℕ → ℝ} (hΓ : IsJointMultiChannelOSGramFamily Γ)
    (hbd : ∀ α γ : ι, ∃ B : ℝ, ∀ n : ℕ, |Γ α γ n| ≤ B) (n : ℕ) : ℝ :=
  Real.sqrt (osQuotientShiftOpNormSq hΓ hbd n)

/-- **All-Sector Continuum OS Quotient Spectral Gap** `Δ_OS(δ) = (-log ‖T_1‖_op) / δ` at physical
time step `δ > 0`. Unlike a single-channel effective mass `lim_{n → ∞} -(1/δ) log(Γ α α (n+1) / Γ α α n)`,
`osQuotientSpectralGap hΓ hbd δ` governs the uniform exponential decay rate of **every** complex
multi-time/multi-channel state `Ψ ∈ OSQuotientSpace hΓ`. -/
noncomputable def osQuotientSpectralGap {ι : Type*} [Fintype ι]
    {Γ : ι → ι → ℕ → ℝ} (hΓ : IsJointMultiChannelOSGramFamily Γ)
    (hbd : ∀ α γ : ι, ∃ B : ℝ, ∀ n : ℕ, |Γ α γ n| ≤ B) (δ : ℝ) : ℝ :=
  (-Real.log (osQuotientShiftOpNorm hΓ hbd 1)) / δ

private theorem osQuotientShift_zeroRate_props {ι : Type*} [Fintype ι]
    {Γ : ι → ι → ℕ → ℝ} (hΓ : IsJointMultiChannelOSGramFamily Γ)
    (hbd : ∀ α γ : ι, ∃ B : ℝ, ∀ n : ℕ, |Γ α γ n| ≤ B) :
    (∀ Ψ : OSQuotientSpace hΓ, osQuotientShift hΓ hbd 0 Ψ = Ψ) ∧
    (∀ (τ₁ τ₂ : ℕ) (Ψ : OSQuotientSpace hΓ),
      osQuotientShift hΓ hbd τ₁ (osQuotientShift hΓ hbd τ₂ Ψ) =
        osQuotientShift hΓ hbd (τ₁ + τ₂) Ψ) ∧
    (∀ (τ : ℕ) (Ψ Φ : OSQuotientSpace hΓ),
      osQuotientInner hΓ (osQuotientShift hΓ hbd τ Ψ) Φ =
        osQuotientInner hΓ Ψ (osQuotientShift hΓ hbd τ Φ)) ∧
    (∀ (Ψ Φ : OSQuotientSpace hΓ),
      ‖osQuotientInner hΓ Ψ Φ‖ ≤
        Real.sqrt (osQuotientNormSq hΓ Ψ * osQuotientNormSq hΓ Φ)) ∧
    (∀ (n : ℕ) (Ψ : OSQuotientSpace hΓ),
      osQuotientNormSq hΓ (osQuotientShift hΓ hbd n Ψ) ≤ osQuotientNormSq hΓ Ψ) := by
  have hdec0 : ∀ α γ_ch : ι, ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ n : ℕ,
      |Γ α γ_ch n| ≤ C₀ * Real.exp (-0 * (n : ℝ)) := by
    intro α γ_ch
    rcases hbd α γ_ch with ⟨B, hB⟩
    refine ⟨max B 0, le_max_right B 0, fun n => ?_⟩
    simpa using le_trans (hB n) (le_max_left B 0)
  rcases osQuotientShift_semigroup_and_contraction hΓ hbd (le_rfl : (0 : ℝ) ≤ 0) hdec0 with
    ⟨h0, hcomp, hsa, _, hcs, hnorm⟩
  refine ⟨h0, hcomp, hsa, ?_, ?_⟩
  · intro Ψ Φ
    have h := hcs 0 Ψ Φ
    rw [h0 Φ] at h
    simpa using h
  · intro n Ψ
    have h := hnorm n Ψ
    simpa using h

private theorem osQuotientShiftOpNormSq_bddAbove {ι : Type*} [Fintype ι]
    {Γ : ι → ι → ℕ → ℝ} (hΓ : IsJointMultiChannelOSGramFamily Γ)
    (hbd : ∀ α γ : ι, ∃ B : ℝ, ∀ n : ℕ, |Γ α γ n| ≤ B) (n : ℕ) :
    BddAbove ({0} ∪ { r : ℝ | ∃ Ψ : OSQuotientSpace hΓ, Ψ ≠ 0 ∧
      r = osQuotientNormSq hΓ (osQuotientShift hΓ hbd n Ψ) / osQuotientNormSq hΓ Ψ }) := by
  rcases osQuotientShift_zeroRate_props hΓ hbd with ⟨_, _, _, _, hnorm0⟩
  refine ⟨1, ?_⟩
  rintro r (hr0 | ⟨Ψ, hΨ_ne, rfl⟩)
  · rw [Set.mem_singleton_iff.mp hr0]; exact zero_le_one
  · have hpos : 0 < osQuotientNormSq hΓ Ψ := by
      rcases osQuotientNormSq_nonneg_and_eq_zero_iff hΓ Ψ with ⟨_, hnn, hiff⟩
      exact lt_of_le_of_ne hnn fun heq => hΨ_ne (hiff.mp heq.symm)
    exact (div_le_one hpos).mpr (hnorm0 n Ψ)

/-- Fundamental operator-norm bounds on `OSQuotientSpace hΓ`:
`0 ≤ ‖T_n‖_op ≤ 1`, `‖T_n Ψ‖² ≤ ‖T_n‖_op² * ‖Ψ‖²` for every state `Ψ`, and for every `c ≥ 0`,
`‖T_n‖_op ≤ c ↔ ∀ Ψ, ‖T_n Ψ‖² ≤ c² * ‖Ψ‖²`. -/
theorem osQuotientShiftOpNorm_bounds_and_le_iff {ι : Type*} [Fintype ι]
    {Γ : ι → ι → ℕ → ℝ} (hΓ : IsJointMultiChannelOSGramFamily Γ)
    (hbd : ∀ α γ : ι, ∃ B : ℝ, ∀ n : ℕ, |Γ α γ n| ≤ B) (n : ℕ) :
    0 ≤ osQuotientShiftOpNorm hΓ hbd n ∧
      osQuotientShiftOpNorm hΓ hbd n ≤ 1 ∧
      (∀ Ψ : OSQuotientSpace hΓ,
        osQuotientNormSq hΓ (osQuotientShift hΓ hbd n Ψ) ≤
          (osQuotientShiftOpNorm hΓ hbd n) ^ 2 * osQuotientNormSq hΓ Ψ) ∧
      (∀ {c : ℝ}, 0 ≤ c →
        (osQuotientShiftOpNorm hΓ hbd n ≤ c ↔
          ∀ Ψ : OSQuotientSpace hΓ,
            osQuotientNormSq hΓ (osQuotientShift hΓ hbd n Ψ) ≤
              c ^ 2 * osQuotientNormSq hΓ Ψ)) := by
  let S : Set ℝ := {0} ∪ { r : ℝ | ∃ Ψ : OSQuotientSpace hΓ, Ψ ≠ 0 ∧
    r = osQuotientNormSq hΓ (osQuotientShift hΓ hbd n Ψ) / osQuotientNormSq hΓ Ψ }
  have hS_ne : S.Nonempty := ⟨0, Or.inl rfl⟩
  have hS_bdd : BddAbove S := osQuotientShiftOpNormSq_bddAbove hΓ hbd n
  have hsq_nn : 0 ≤ osQuotientShiftOpNormSq hΓ hbd n :=
    le_csSup hS_bdd (Or.inl rfl)
  have hsq_le1 : osQuotientShiftOpNormSq hΓ hbd n ≤ 1 := by
    rcases osQuotientShift_zeroRate_props hΓ hbd with ⟨_, _, _, _, hnorm0⟩
    refine csSup_le hS_ne ?_
    rintro r (hr0 | ⟨Ψ, hΨ_ne, rfl⟩)
    · rw [Set.mem_singleton_iff.mp hr0]; exact zero_le_one
    · have hpos : 0 < osQuotientNormSq hΓ Ψ := by
        rcases osQuotientNormSq_nonneg_and_eq_zero_iff hΓ Ψ with ⟨_, hnn, hiff⟩
        exact lt_of_le_of_ne hnn fun heq => hΨ_ne (hiff.mp heq.symm)
      exact (div_le_one hpos).mpr (hnorm0 n Ψ)
  have hnorm_sq : (osQuotientShiftOpNorm hΓ hbd n) ^ 2 = osQuotientShiftOpNormSq hΓ hbd n :=
    Real.sq_sqrt hsq_nn
  have hpt : ∀ Ψ : OSQuotientSpace hΓ,
      osQuotientNormSq hΓ (osQuotientShift hΓ hbd n Ψ) ≤
        (osQuotientShiftOpNorm hΓ hbd n) ^ 2 * osQuotientNormSq hΓ Ψ := by
    intro Ψ
    rw [hnorm_sq]
    by_cases hΨ : Ψ = 0
    · subst hΨ
      rw [LinearMap.map_zero,
        (osQuotientNormSq_nonneg_and_eq_zero_iff hΓ 0).2.2.mpr rfl, mul_zero]
    · have hpos : 0 < osQuotientNormSq hΓ Ψ := by
        rcases osQuotientNormSq_nonneg_and_eq_zero_iff hΓ Ψ with ⟨_, hnn, hiff⟩
        exact lt_of_le_of_ne hnn fun heq => hΨ (hiff.mp heq.symm)
      have hmem : osQuotientNormSq hΓ (osQuotientShift hΓ hbd n Ψ) / osQuotientNormSq hΓ Ψ ∈ S :=
        Or.inr ⟨Ψ, hΨ, rfl⟩
      exact (div_le_iff₀ hpos).mp (le_csSup hS_bdd hmem)
  refine ⟨Real.sqrt_nonneg _, ?_, hpt, ?_⟩
  · calc
      osQuotientShiftOpNorm hΓ hbd n ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hsq_le1
      _ = 1 := Real.sqrt_one
  · intro c hc
    constructor
    · intro hle Ψ
      have hsq_c : (osQuotientShiftOpNorm hΓ hbd n) ^ 2 ≤ c ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
      exact le_trans (hpt Ψ)
        (mul_le_mul_of_nonneg_right hsq_c (osQuotientNormSq_nonneg_and_eq_zero_iff hΓ Ψ).2.1)
    · intro hall
      have hsq_le_c2 : osQuotientShiftOpNormSq hΓ hbd n ≤ c ^ 2 := by
        refine csSup_le hS_ne ?_
        rintro r (hr0 | ⟨Ψ, hΨ_ne, rfl⟩)
        · rw [Set.mem_singleton_iff.mp hr0]; exact sq_nonneg c
        · have hpos : 0 < osQuotientNormSq hΓ Ψ := by
            rcases osQuotientNormSq_nonneg_and_eq_zero_iff hΓ Ψ with ⟨_, hnn, hiff⟩
            exact lt_of_le_of_ne hnn fun heq => hΨ_ne (hiff.mp heq.symm)
          exact (div_le_iff₀ hpos).mpr (hall Ψ)
      calc
        osQuotientShiftOpNorm hΓ hbd n ≤ Real.sqrt (c ^ 2) := Real.sqrt_le_sqrt hsq_le_c2
        _ = c := Real.sqrt_sq hc

/-- **Exact Self-Adjoint Operator-Norm Power Identity on `OSQuotientSpace hΓ`**:
Whenever `OSQuotientSpace hΓ` contains at least one non-zero vector `Ψ₀ ≠ 0`, the self-adjoint
time-shift semigroup `T_n = osQuotientShift hΓ hbd n` satisfies
`osQuotientShiftOpNorm hΓ hbd n = (osQuotientShiftOpNorm hΓ hbd 1) ^ n`
identically for every `n : ℕ`. -/
theorem osQuotientShiftOpNorm_eq_pow {ι : Type*} [Fintype ι]
    {Γ : ι → ι → ℕ → ℝ} (hΓ : IsJointMultiChannelOSGramFamily Γ)
    (hbd : ∀ α γ : ι, ∃ B : ℝ, ∀ n : ℕ, |Γ α γ n| ≤ B)
    (hnondeg : ∃ Ψ₀ : OSQuotientSpace hΓ, Ψ₀ ≠ 0) (n : ℕ) :
    osQuotientShiftOpNorm hΓ hbd n = (osQuotientShiftOpNorm hΓ hbd 1) ^ n := by
  rcases osQuotientShift_zeroRate_props hΓ hbd with ⟨hT0, hTcomp, hTsa, hTcs0, _⟩
  set Nop : ℕ → ℝ := osQuotientShiftOpNorm hΓ hbd
  have hN_nn : ∀ k, 0 ≤ Nop k := fun k => (osQuotientShiftOpNorm_bounds_and_le_iff hΓ hbd k).1
  have hN_pt : ∀ k Ψ,
      osQuotientNormSq hΓ (osQuotientShift hΓ hbd k Ψ) ≤
        (Nop k) ^ 2 * osQuotientNormSq hΓ Ψ :=
    fun k => (osQuotientShiftOpNorm_bounds_and_le_iff hΓ hbd k).2.2.1
  have hN_le_iff : ∀ k {c : ℝ}, 0 ≤ c →
      (Nop k ≤ c ↔ ∀ Ψ,
        osQuotientNormSq hΓ (osQuotientShift hΓ hbd k Ψ) ≤
          c ^ 2 * osQuotientNormSq hΓ Ψ) :=
    fun k {c} hc => (osQuotientShiftOpNorm_bounds_and_le_iff hΓ hbd k).2.2.2 hc
  have hN0 : Nop 0 = 1 := by
    refine le_antisymm (osQuotientShiftOpNorm_bounds_and_le_iff hΓ hbd 0).2.1 ?_
    rcases hnondeg with ⟨Ψ₀, hΨ₀⟩
    have hpos : 0 < osQuotientNormSq hΓ Ψ₀ := by
      rcases osQuotientNormSq_nonneg_and_eq_zero_iff hΓ Ψ₀ with ⟨_, hnn, hiff⟩
      exact lt_of_le_of_ne hnn fun heq => hΨ₀ (hiff.mp heq.symm)
    have hpt0 := hN_pt 0 Ψ₀
    rw [hT0 Ψ₀] at hpt0
    have h1_le_sq : 1 ≤ (Nop 0) ^ 2 := by
      have hm : 1 * osQuotientNormSq hΓ Ψ₀ ≤ (Nop 0) ^ 2 * osQuotientNormSq hΓ Ψ₀ := by
        simpa using hpt0
      exact le_of_mul_le_mul_right hm hpos
    nlinarith [hN_nn 0]
  have hsubmult : ∀ a b : ℕ, Nop (a + b) ≤ Nop a * Nop b := by
    intro a b
    refine (hN_le_iff (a + b) (mul_nonneg (hN_nn a) (hN_nn b))).mpr fun Ψ => ?_
    rw [← hTcomp a b Ψ]
    calc
      osQuotientNormSq hΓ (osQuotientShift hΓ hbd a (osQuotientShift hΓ hbd b Ψ))
          ≤ (Nop a) ^ 2 * osQuotientNormSq hΓ (osQuotientShift hΓ hbd b Ψ) := hN_pt a _
      _ ≤ (Nop a) ^ 2 * ((Nop b) ^ 2 * osQuotientNormSq hΓ Ψ) :=
            mul_le_mul_of_nonneg_left (hN_pt b Ψ) (sq_nonneg _)
      _ = (Nop a * Nop b) ^ 2 * osQuotientNormSq hΓ Ψ := by ring
  have hlogconv : ∀ k : ℕ, 1 ≤ k → (Nop k) ^ 2 ≤ Nop (k - 1) * Nop (k + 1) := by
    intro k hk
    have hle_sqrt : Nop k ≤ Real.sqrt (Nop (k - 1) * Nop (k + 1)) := by
      refine (hN_le_iff k (Real.sqrt_nonneg _)).mpr fun Ψ => ?_
      have hrew : osQuotientNormSq hΓ (osQuotientShift hΓ hbd k Ψ) =
          (osQuotientInner hΓ (osQuotientShift hΓ hbd (k - 1) Ψ)
            (osQuotientShift hΓ hbd (k + 1) Ψ)).re := by
        have hk_eq : 1 + (k - 1) = k := by omega
        have hk1_eq : 1 + k = k + 1 := by omega
        have hlhs : osQuotientShift hΓ hbd k Ψ =
            osQuotientShift hΓ hbd 1 (osQuotientShift hΓ hbd (k - 1) Ψ) := by
          rw [hTcomp 1 (k - 1) Ψ, hk_eq]
        unfold osQuotientNormSq
        conv_lhs => rw [hlhs]
        rw [hTsa 1 (osQuotientShift hΓ hbd (k - 1) Ψ)
            (osQuotientShift hΓ hbd 1 (osQuotientShift hΓ hbd (k - 1) Ψ)),
          ← hlhs, hTcomp 1 k Ψ, hk1_eq]
      rw [Real.sq_sqrt (mul_nonneg (hN_nn _) (hN_nn _)), hrew]
      calc
        (osQuotientInner hΓ (osQuotientShift hΓ hbd (k - 1) Ψ)
            (osQuotientShift hΓ hbd (k + 1) Ψ)).re
            ≤ ‖osQuotientInner hΓ (osQuotientShift hΓ hbd (k - 1) Ψ)
                (osQuotientShift hΓ hbd (k + 1) Ψ)‖ := Complex.re_le_norm _
        _ ≤ Real.sqrt (osQuotientNormSq hΓ (osQuotientShift hΓ hbd (k - 1) Ψ) *
              osQuotientNormSq hΓ (osQuotientShift hΓ hbd (k + 1) Ψ)) := hTcs0 _ _
        _ ≤ Real.sqrt (((Nop (k - 1)) ^ 2 * osQuotientNormSq hΓ Ψ) *
              ((Nop (k + 1)) ^ 2 * osQuotientNormSq hΓ Ψ)) := by
              apply Real.sqrt_le_sqrt
              exact mul_le_mul (hN_pt (k - 1) Ψ) (hN_pt (k + 1) Ψ)
                (osQuotientNormSq_nonneg_and_eq_zero_iff hΓ _).2.1
                (mul_nonneg (sq_nonneg _)
                  (osQuotientNormSq_nonneg_and_eq_zero_iff hΓ Ψ).2.1)
        _ = (Nop (k - 1) * Nop (k + 1)) * osQuotientNormSq hΓ Ψ := by
              have hprod :
                  ((Nop (k - 1)) ^ 2 * osQuotientNormSq hΓ Ψ) *
                    ((Nop (k + 1)) ^ 2 * osQuotientNormSq hΓ Ψ) =
                  ((Nop (k - 1) * Nop (k + 1)) * osQuotientNormSq hΓ Ψ) ^ 2 := by ring
              rw [hprod]
              exact Real.sqrt_sq (mul_nonneg (mul_nonneg (hN_nn _) (hN_nn _))
                (osQuotientNormSq_nonneg_and_eq_zero_iff hΓ Ψ).2.1)
    have hsq := pow_le_pow_left₀ (hN_nn k) hle_sqrt 2
    rwa [Real.sq_sqrt (mul_nonneg (hN_nn _) (hN_nn _))] at hsq
  have hupper_pow : ∀ m : ℕ, Nop m ≤ (Nop 1) ^ m := by
    intro m
    induction m with
    | zero => rw [hN0, pow_zero]
    | succ m ih =>
        calc
          Nop (m + 1) = Nop (1 + m) := by rw [Nat.add_comm]
          _ ≤ Nop 1 * Nop m := hsubmult 1 m
          _ ≤ Nop 1 * (Nop 1) ^ m := mul_le_mul_of_nonneg_left ih (hN_nn 1)
          _ = (Nop 1) ^ (m + 1) := by rw [pow_succ']
  by_cases h1_zero : Nop 1 = 0
  · cases n with
    | zero => rw [hN0, pow_zero]
    | succ m =>
        have hub := hupper_pow (m + 1)
        rw [h1_zero, zero_pow (Nat.succ_ne_zero m)] at hub ⊢
        exact le_antisymm hub (hN_nn (m + 1))
  · have h1_pos : 0 < Nop 1 := lt_of_le_of_ne (hN_nn 1) (Ne.symm h1_zero)
    have hpair : ∀ m : ℕ, Nop m = (Nop 1) ^ m ∧ Nop (m + 1) = (Nop 1) ^ (m + 1) := by
      intro m
      induction m with
      | zero => exact ⟨hN0, by simp⟩
      | succ m ih =>
          refine ⟨ih.2, le_antisymm (hupper_pow (m + 2)) ?_⟩
          have hlc := hlogconv (m + 1) (by omega)
          simp only [Nat.add_sub_cancel] at hlc
          rw [ih.1, ih.2] at hlc
          have hpow_eq : ((Nop 1) ^ (m + 1)) ^ 2 = (Nop 1) ^ m * (Nop 1) ^ (m + 2) := by
            rw [← pow_mul, ← pow_add]
            congr 1
            omega
          rw [hpow_eq] at hlc
          exact le_of_mul_le_mul_left hlc (pow_pos h1_pos m)
    exact (hpair n).1

/-- **Algebraic Quotient Spectral-Gap vs. Anchor-Channel Effective-Mass Sandwich on `OSQuotientSpace hΓ`**:
Given any joint multi-channel OS Gram family `hΓ : IsJointMultiChannelOSGramFamily Γ` with bounded
entries `hbd`, uniform semigroup contraction at rate `m_phys > 0` (`δ > 0`), and a unit-normalized
anchor channel `α₀ : ι` (`Γ α₀ α₀ 0 = 1`) obeying a positive-time step floor `0 < c_lb ≤ Γ α₀ α₀ 1`,
the unit-step transfer operator norm `osQuotientShiftOpNorm hΓ hbd 1` and all-sector spectral gap
`osQuotientSpectralGap hΓ hbd δ` satisfy:
1. `c_lb ≤ osQuotientShiftOpNorm hΓ hbd 1 ≤ exp(-δ * m_phys) < 1` and
   `∀ n, osQuotientShiftOpNorm hΓ hbd n = (osQuotientShiftOpNorm hΓ hbd 1) ^ n`;
2. `∀ n Ψ, osQuotientNormSq hΓ (osQuotientShift hΓ hbd n Ψ) ≤ exp(-2 * osQuotientSpectralGap hΓ hbd δ * (n * δ)) * osQuotientNormSq hΓ Ψ`;
3. `m_phys ≤ osQuotientSpectralGap hΓ hbd δ ≤ m_gap ≤ (-log c_lb) / δ`, where `m_gap` is the
   asymptotic effective mass of `Γ α₀ α₀`. -/
theorem osQuotientSpectralGap_sandwich_of_anchorChannel {ι : Type*} [Fintype ι]
    {Γ : ι → ι → ℕ → ℝ} (hΓ : IsJointMultiChannelOSGramFamily Γ)
    (hbd : ∀ α γ : ι, ∃ B : ℝ, ∀ n : ℕ, |Γ α γ n| ≤ B)
    {δ m_phys c_lb : ℝ} (hδ : 0 < δ) (hm_pos : 0 < m_phys) (hc_pos : 0 < c_lb)
    (α₀ : ι)
    (hOS_α : IsContinuumOSCorrelator (Γ α₀ α₀))
    (hΓ0_eq1 : Γ α₀ α₀ 0 = 1)
    (hc_le_Γ1 : c_lb ≤ Γ α₀ α₀ 1)
    (hTnorm_dec : ∀ (n : ℕ) (Ψ : OSQuotientSpace hΓ),
      osQuotientNormSq hΓ (osQuotientShift hΓ hbd n Ψ) ≤
        osQuotientNormSq hΓ Ψ * Real.exp (-2 * (m_phys * δ) * (n : ℝ))) :
    osChannelClass hΓ α₀ ≠ 0 ∧
      osQuotientNormSq hΓ (osChannelClass hΓ α₀) = 1 ∧
      c_lb ≤ osQuotientShiftOpNorm hΓ hbd 1 ∧
      osQuotientShiftOpNorm hΓ hbd 1 ≤ Real.exp (-δ * m_phys) ∧
      Real.exp (-δ * m_phys) < 1 ∧
      (∀ n : ℕ, osQuotientShiftOpNorm hΓ hbd n = (osQuotientShiftOpNorm hΓ hbd 1) ^ n) ∧
      (∀ (n : ℕ) (Ψ : OSQuotientSpace hΓ),
        osQuotientNormSq hΓ (osQuotientShift hΓ hbd n Ψ) ≤
          Real.exp (-2 * osQuotientSpectralGap hΓ hbd δ * ((n : ℝ) * δ)) *
            osQuotientNormSq hΓ Ψ) ∧
      (∃ m_gap : ℝ,
        m_phys ≤ osQuotientSpectralGap hΓ hbd δ ∧
        osQuotientSpectralGap hΓ hbd δ ≤ m_gap ∧
        m_gap ≤ (-Real.log c_lb) / δ ∧
        Tendsto (continuumEffectiveMass δ (Γ α₀ α₀)) atTop (nhds m_gap)) := by
  have hdec0 : ∀ α γ_ch : ι, ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ n : ℕ,
      |Γ α γ_ch n| ≤ C₀ * Real.exp (-0 * (n : ℝ)) := by
    intro α γ_ch
    rcases hbd α γ_ch with ⟨B, hB⟩
    refine ⟨max B 0, le_max_right B 0, fun n => ?_⟩
    simpa using le_trans (hB n) (le_max_left B 0)
  rcases osQuotientShift_semigroup_and_contraction hΓ hbd (le_rfl : (0 : ℝ) ≤ 0) hdec0 with
    ⟨hT0, hTcomp, hTsa, hTch, _, _⟩
  have hnorm_α : osQuotientNormSq hΓ (osChannelClass hΓ α₀) = 1 := by
    unfold osQuotientNormSq
    have h := hTch α₀ α₀ 0
    rw [hT0] at h
    rw [h, hΓ0_eq1, Complex.ofReal_one, Complex.one_re]
  have hα_ne0 : osChannelClass hΓ α₀ ≠ 0 := by
    intro h0
    have h := (osQuotientNormSq_nonneg_and_eq_zero_iff hΓ (osChannelClass hΓ α₀)).2.2.mpr h0
    linarith
  have hnorm_n : ∀ n : ℕ,
      osQuotientNormSq hΓ (osQuotientShift hΓ hbd n (osChannelClass hΓ α₀)) = Γ α₀ α₀ (2 * n) := by
    intro n
    unfold osQuotientNormSq
    rw [hTsa n, hTcomp n n, show n + n = 2 * n by omega, hTch α₀ α₀ (2 * n), Complex.ofReal_re]
  have hupper_α : ∀ n : ℕ,
      Γ α₀ α₀ n ≤ Γ α₀ α₀ 0 * Real.exp (-m_phys * ((n : ℝ) * δ)) := by
    intro n
    have h2 : ∀ K : ℕ, Γ α₀ α₀ (2 * K) ≤ 1 * Real.exp (-m_phys * (((2 * K : ℕ) : ℝ) * δ)) := by
      intro K
      have h := hTnorm_dec K (osChannelClass hΓ α₀)
      rw [hnorm_n K, hnorm_α] at h
      refine le_trans h (le_of_eq ?_)
      congr 2; push_cast; ring
    have hev : ∀ᶠ m in atTop, Γ α₀ α₀ m ≤ (Real.exp (m_phys * δ)) *
        Real.exp (-(m_phys * δ) * (m : ℝ)) := by
      refine Filter.Eventually.of_forall fun m => ?_
      have hm_anti : Γ α₀ α₀ m ≤ Γ α₀ α₀ (2 * (m / 2)) := by
        exact (continuumOSCorrelator_antitone hOS_α) (Nat.mul_div_le m 2)
      refine le_trans hm_anti (le_trans (h2 (m / 2)) ?_)
      rw [one_mul, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hnat : m ≤ 2 * (m / 2) + 1 := by omega
      have hreal : (m : ℝ) ≤ ((2 * (m / 2) : ℕ) : ℝ) + 1 := by exact_mod_cast hnat
      have hmul := mul_le_mul_of_nonneg_left hreal (mul_nonneg (le_of_lt hm_pos) (le_of_lt hδ))
      linarith
    have hself := hOS_α.le_mul_exp_of_eventually_le hev n
    simpa [mul_assoc, mul_comm (n : ℝ) δ] using hself
  have hΓ1_pos : 0 < Γ α₀ α₀ 1 := lt_of_lt_of_le hc_pos hc_le_Γ1
  rcases continuumOSCorrelator_pos_and_twoSided_of_pos_one hOS_α hδ hupper_α hΓ1_pos with
    ⟨hpos_all, _, _, ⟨m_gap, _, hm_ub0, hm_lim⟩⟩
  have hmeff0_le : continuumEffectiveMass δ (Γ α₀ α₀) 0 ≤ (-Real.log c_lb) / δ := by
    unfold continuumEffectiveMass
    rw [Nat.zero_add, hΓ0_eq1, div_one]
    have hlog_le : Real.log c_lb ≤ Real.log (Γ α₀ α₀ 1) := Real.log_le_log hc_pos hc_le_Γ1
    exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hδ)
  have hΓ2_ge : c_lb ^ 2 ≤ Γ α₀ α₀ 2 := by
    have hlc1 := hOS_α.logConvex 1 le_rfl
    simp only [Nat.sub_self, Nat.reduceAdd] at hlc1
    rw [hΓ0_eq1, one_mul] at hlc1
    exact le_trans (pow_le_pow_left₀ (le_of_lt hc_pos) hc_le_Γ1 2) hlc1
  have hc_le_op1 : c_lb ≤ osQuotientShiftOpNorm hΓ hbd 1 := by
    have hpt := (osQuotientShiftOpNorm_bounds_and_le_iff hΓ hbd 1).2.2.1 (osChannelClass hΓ α₀)
    rw [hnorm_n 1, show 2 * 1 = 2 by omega, hnorm_α, mul_one] at hpt
    have hsq := le_trans hΓ2_ge hpt
    have h1_nn := (osQuotientShiftOpNorm_bounds_and_le_iff hΓ hbd 1).1
    calc
      c_lb = Real.sqrt (c_lb ^ 2) := (Real.sqrt_sq (le_of_lt hc_pos)).symm
      _ ≤ Real.sqrt ((osQuotientShiftOpNorm hΓ hbd 1) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = osQuotientShiftOpNorm hΓ hbd 1 := Real.sqrt_sq h1_nn
  have hop1_le_exp : osQuotientShiftOpNorm hΓ hbd 1 ≤ Real.exp (-δ * m_phys) := by
    refine ((osQuotientShiftOpNorm_bounds_and_le_iff hΓ hbd 1).2.2.2
      (le_of_lt (Real.exp_pos _))).mpr fun Ψ => ?_
    have h := hTnorm_dec 1 Ψ
    have hexp_eq :
        Real.exp (-2 * (m_phys * δ) * ((1 : ℕ) : ℝ)) = (Real.exp (-δ * m_phys)) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [hexp_eq, mul_comm (osQuotientNormSq hΓ Ψ)] at h
    exact h
  have hexp_lt1 : Real.exp (-δ * m_phys) < 1 :=
    Real.exp_lt_one_iff.mpr (by nlinarith)
  have hop1_pos : 0 < osQuotientShiftOpNorm hΓ hbd 1 := lt_of_lt_of_le hc_pos hc_le_op1
  have hop_pow : ∀ n : ℕ,
      osQuotientShiftOpNorm hΓ hbd n = (osQuotientShiftOpNorm hΓ hbd 1) ^ n :=
    osQuotientShiftOpNorm_eq_pow hΓ hbd ⟨osChannelClass hΓ α₀, hα_ne0⟩
  have hspec_lb : m_phys ≤ osQuotientSpectralGap hΓ hbd δ := by
    unfold osQuotientSpectralGap
    have hlog := Real.log_le_log hop1_pos hop1_le_exp
    rw [Real.log_exp] at hlog
    rw [le_div_iff₀ hδ]
    linarith
  have hspec_decay : ∀ (n : ℕ) (Ψ : OSQuotientSpace hΓ),
      osQuotientNormSq hΓ (osQuotientShift hΓ hbd n Ψ) ≤
        Real.exp (-2 * osQuotientSpectralGap hΓ hbd δ * ((n : ℝ) * δ)) *
          osQuotientNormSq hΓ Ψ := by
    intro n Ψ
    have hpt := (osQuotientShiftOpNorm_bounds_and_le_iff hΓ hbd n).2.2.1 Ψ
    rw [hop_pow n] at hpt
    have hpow_eq :
        ((osQuotientShiftOpNorm hΓ hbd 1) ^ n) ^ 2 =
          Real.exp (-2 * osQuotientSpectralGap hΓ hbd δ * ((n : ℝ) * δ)) := by
      conv_lhs => rw [← Real.exp_log hop1_pos]
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      unfold osQuotientSpectralGap
      congr 1; push_cast; field_simp [ne_of_gt hδ]
    rwa [hpow_eq] at hpt
  have hspec_le_mgap : osQuotientSpectralGap hΓ hbd δ ≤ m_gap := by
    by_contra hlt
    push Not at hlt
    set ε : ℝ := (osQuotientSpectralGap hΓ hbd δ - m_gap) / 2
    have hε_pos : 0 < ε := by dsimp only [ε]; linarith
    obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp
      (hm_lim.eventually (gt_mem_nhds (by linarith : m_gap < m_gap + ε)))
    have hstep_lb : ∀ k : ℕ, K₀ ≤ k →
        Real.exp (-(m_gap + ε) * δ) * Γ α₀ α₀ k ≤ Γ α₀ α₀ (k + 1) := by
      intro k hk
      have heff := hK₀ k hk
      unfold continuumEffectiveMass at heff
      have hGk_pos : 0 < Γ α₀ α₀ k := hpos_all k
      have hGk1_pos : 0 < Γ α₀ α₀ (k + 1) := hpos_all (k + 1)
      have hlog : -(m_gap + ε) * δ ≤ Real.log (Γ α₀ α₀ (k + 1) / Γ α₀ α₀ k) := by
        have hm := (div_lt_iff₀ hδ).mp heff; linarith
      have hexp := Real.exp_le_exp.mpr hlog
      rw [Real.exp_log (div_pos hGk1_pos hGk_pos)] at hexp
      exact (le_div_iff₀ hGk_pos).mp hexp
    have htele : ∀ d : ℕ,
        Real.exp (-(m_gap + ε) * ((d : ℝ) * δ)) * Γ α₀ α₀ K₀ ≤ Γ α₀ α₀ (K₀ + d) := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
          have hs := hstep_lb (K₀ + d) (Nat.le_add_right K₀ d)
          calc
            Real.exp (-(m_gap + ε) * (((d + 1 : ℕ) : ℝ) * δ)) * Γ α₀ α₀ K₀
                = Real.exp (-(m_gap + ε) * δ) *
                    (Real.exp (-(m_gap + ε) * ((d : ℝ) * δ)) * Γ α₀ α₀ K₀) := by
                  rw [← mul_assoc (Real.exp _) (Real.exp _) (Γ α₀ α₀ K₀), ← Real.exp_add]
                  congr 2; push_cast; ring
            _ ≤ Real.exp (-(m_gap + ε) * δ) * Γ α₀ α₀ (K₀ + d) :=
                  mul_le_mul_of_nonneg_left ih (le_of_lt (Real.exp_pos _))
            _ ≤ Γ α₀ α₀ (K₀ + d + 1) := hs
    have hnorm_2n : ∀ n : ℕ,
        Γ α₀ α₀ (2 * n) ≤
          Real.exp (-2 * osQuotientSpectralGap hΓ hbd δ * ((n : ℝ) * δ)) := by
      intro n
      have h := hspec_decay n (osChannelClass hΓ α₀)
      rwa [hnorm_n n, hnorm_α, mul_one] at h
    have hGK₀_pos : 0 < Γ α₀ α₀ K₀ := hpos_all K₀
    let B_shift : ℝ := -Real.log (Γ α₀ α₀ K₀) + (|m_gap + ε| * (K₀ : ℝ) * δ) + 1
    let N_big : ℕ := max K₀ (Nat.ceil (B_shift / (2 * ε * δ)) + 1)
    have h2N_ge : K₀ ≤ 2 * N_big := by
      dsimp only [N_big]
      have := le_max_left K₀ (Nat.ceil (B_shift / (2 * ε * δ)) + 1); omega
    have hcomb :
        Real.exp (-(m_gap + ε) * (((2 * N_big - K₀ : ℕ) : ℝ) * δ)) * Γ α₀ α₀ K₀ ≤
          Real.exp (-2 * osQuotientSpectralGap hΓ hbd δ * ((N_big : ℝ) * δ)) := by
      refine le_trans (htele (2 * N_big - K₀)) ?_
      rw [show K₀ + (2 * N_big - K₀) = 2 * N_big by omega]
      exact hnorm_2n N_big
    have hpos_lhs :
        0 < Real.exp (-(m_gap + ε) * (((2 * N_big - K₀ : ℕ) : ℝ) * δ)) * Γ α₀ α₀ K₀ :=
      mul_pos (Real.exp_pos _) hGK₀_pos
    have hlog_ineq := Real.log_le_log hpos_lhs hcomb
    rw [Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt hGK₀_pos),
      Real.log_exp, Real.log_exp, Nat.cast_sub h2N_ge] at hlog_ineq
    push_cast at hlog_ineq
    have h2ε_gt : B_shift < (2 * ε * δ) * (N_big : ℝ) := by
      have h2ε_pos : 0 < 2 * ε * δ := by positivity
      have hceil_lt : B_shift / (2 * ε * δ) < (N_big : ℝ) := by
        have h1 : B_shift / (2 * ε * δ) ≤ (Nat.ceil (B_shift / (2 * ε * δ)) : ℝ) :=
          Nat.le_ceil _
        have h2 : (Nat.ceil (B_shift / (2 * ε * δ)) + 1 : ℕ) ≤ N_big := le_max_right _ _
        have h2r : (Nat.ceil (B_shift / (2 * ε * δ)) : ℝ) + 1 ≤ (N_big : ℝ) := by
          exact_mod_cast h2
        linarith
      rw [mul_comm]
      exact (div_lt_iff₀ h2ε_pos).mp hceil_lt
    have hlin :
        (2 * ε * δ) * (N_big : ℝ) ≤
          -Real.log (Γ α₀ α₀ K₀) - (m_gap + ε) * ((K₀ : ℝ) * δ) := by
      have hrew :
          -(m_gap + ε) * ((2 * (N_big : ℝ) - (K₀ : ℝ)) * δ) + Real.log (Γ α₀ α₀ K₀) =
            -2 * osQuotientSpectralGap hΓ hbd δ * ((N_big : ℝ) * δ) +
              ((2 * ε * δ) * (N_big : ℝ) -
                (-Real.log (Γ α₀ α₀ K₀) - (m_gap + ε) * ((K₀ : ℝ) * δ))) := by
        dsimp only [ε]; ring
      rw [hrew] at hlog_ineq
      exact sub_nonpos.mp (by
        have hadd := add_le_add_left hlog_ineq
          (2 * osQuotientSpectralGap hΓ hbd δ * ((N_big : ℝ) * δ))
        simpa [add_assoc] using hadd)
    have hmk_le : -(m_gap + ε) * ((K₀ : ℝ) * δ) ≤ |m_gap + ε| * (K₀ : ℝ) * δ := by
      have h1 : -(m_gap + ε) ≤ |m_gap + ε| := neg_le_abs _
      have hKδ_nn : 0 ≤ (K₀ : ℝ) * δ := by positivity
      calc
        -(m_gap + ε) * ((K₀ : ℝ) * δ) ≤ |m_gap + ε| * ((K₀ : ℝ) * δ) :=
          mul_le_mul_of_nonneg_right h1 hKδ_nn
        _ = |m_gap + ε| * (K₀ : ℝ) * δ := by ring
    have hB_ge : (2 * ε * δ) * (N_big : ℝ) + 1 ≤ B_shift := by
      dsimp only [B_shift]
      linarith [hlin, hmk_le]
    exact absurd (lt_of_le_of_lt (by linarith : (2 * ε * δ) * (N_big : ℝ) ≤ B_shift) h2ε_gt)
      (lt_irrefl _)
  exact ⟨hα_ne0, hnorm_α, hc_le_op1, hop1_le_exp, hexp_lt1, hop_pow, hspec_decay,
    ⟨m_gap, hspec_lb, hspec_le_mgap, le_trans hm_ub0 hmeff0_le, hm_lim⟩⟩

/-- **Sequence-Specific Stage 2 Contraction Upgrade on `OSQuotientSpace hΓ`**:
Upgrades Stage 1 OS-norm subsequential compactness
(`exists_subseq_continuum_jointMultiChannel_osQuotient_of_osNormBound`) to unit-prefactor
exponential contraction at physical rate `(-log q₀) / d_blk > 0` assuming
`HasCenteredGaugeInvariantSlabCovarianceDecay` **only along the target scaling sequence
`(Lseq k, Mseq k)` itself** (`hseq_slab`), without requiring uniform bounds across extraneous
tori `L'`. -/
theorem exists_subseq_continuum_jointMultiChannel_osQuotient_contraction_of_seqSlab_and_osNormBound
    {N : ℕ} (hN : 1 ≤ N) {Λ_L δ d_blk q₀ : ℝ}
    (hΛ : 0 < Λ_L) (hδ : 0 < δ) (hd : 0 < d_blk)
    (hq_pos : 0 < q₀) (hq_lt1 : q₀ < 1)
    {ι : Type*} [Fintype ι]
    (Lseq : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (Lseq k μ)]
    (Mseq : ℕ → ℕ) (heven : ∀ k, Lseq k 0 = 2 * Mseq k)
    (βseq : ℕ → ℝ) (hβ_top : Tendsto βseq atTop atTop)
    (hphys_vol : ∀ μ : Fin 4,
      Tendsto (fun k => (Lseq k μ : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) atTop atTop)
    (mseq : ℕ → ℕ)
    (hmesh : Tendsto (fun k => (mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k))
      atTop (nhds δ))
    (hseq_slab : ∀ᶠ k in atTop,
      HasCenteredGaugeInvariantSlabCovarianceDecay N (Lseq k) (Mseq k)
        (Nat.ceil (d_blk / twoLoopLatticeSpacing N Λ_L (βseq k))) (βseq k) q₀)
    (rseq : ℕ → ι → ℕ)
    (hR_phys : ∃ R_phys : ℝ, 0 ≤ R_phys ∧ ∀ᶠ k in atTop, ∀ α : ι,
      (rseq k α : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) ≤ R_phys)
    (Fseq : ∀ k, ι → GaugeConfig N (Lseq k) → ℝ)
    (hF : ∀ k α, IsMultiTimePosWindowObservable (rseq k α) (Fseq k α))
    (Zseq : ℕ → ι → ℝ)
    (hos_bd : ∃ B_os : ℝ, 0 ≤ B_os ∧ ∀ᶠ k in atTop, ∀ α : ι,
      (Zseq k α) ^ 2 * osCorrelator N (Lseq k) (βseq k) (Fseq k α) 0 ≤ B_os)
    (huv_os : ∀ α : ι,
      Tendsto
        (fun k =>
          ((mseq k : ℝ) *
            Real.log (max 1 ((Zseq k α) ^ 2 *
              wilsonVariance N (Lseq k) (βseq k) (Fseq k α)))) /
          (Mseq k : ℝ))
        atTop (nhds 0)) :
    ∃ (φ : ℕ → ℕ) (Γ : ι → ι → ℕ → ℝ)
      (hΓ : IsJointMultiChannelOSGramFamily Γ)
      (hbd : ∀ α γ : ι, ∃ B : ℝ, ∀ n : ℕ, |Γ α γ n| ≤ B),
      StrictMono φ ∧
      0 < (-Real.log q₀) / d_blk ∧
      (∀ (α γ : ι) (n : ℕ),
        Tendsto
          (fun j =>
            (Zseq (φ j) α * Zseq (φ j) γ) *
              osCrossCorrelator N (Lseq (φ j)) (βseq (φ j))
                (Fseq (φ j) α) (Fseq (φ j) γ) (n * mseq (φ j)))
          atTop (nhds (Γ α γ n))) ∧
      (∀ α : ι,
        IsStieltjesHankelPositiveCorrelator (Γ α α) ∧
          IsContinuumOSCorrelator (Γ α α) ∧
          Antitone (Γ α α)) ∧
      (∀ (n : ℕ) (Ψ Φ : OSQuotientSpace hΓ),
        ‖osQuotientInner hΓ Ψ (osQuotientShift hΓ hbd n Φ)‖ ≤
          Real.sqrt (osQuotientNormSq hΓ Ψ * osQuotientNormSq hΓ Φ) *
            Real.exp (-((-Real.log q₀) / d_blk) * ((n : ℝ) * δ))) ∧
      (∀ (n : ℕ) (Ψ : OSQuotientSpace hΓ),
        osQuotientNormSq hΓ (osQuotientShift hΓ hbd n Ψ) ≤
          osQuotientNormSq hΓ Ψ *
            Real.exp (-2 * ((-Real.log q₀) / d_blk) * ((n : ℝ) * δ))) := by
  rcases exists_subseq_continuum_jointMultiChannel_osQuotient_of_osNormBound
    hN hΛ hδ Lseq Mseq heven βseq hβ_top hphys_vol mseq hmesh
    rseq hR_phys Fseq hF Zseq hos_bd huv_os with
    ⟨φ, Γ, hΓ, hbd, hφ_mono, hlim, hdiag_props, _, _, _, _, _, _, _, _⟩
  rcases hos_bd with ⟨B_os, hBos_nn, hos_ev⟩
  rcases hR_phys with ⟨R_phys, _, hR_ev⟩
  let B₁ : ℝ := max B_os 1
  have hB₁_nn : 0 ≤ B₁ := le_trans hBos_nn (le_max_left _ _)
  let ℓseq : ℕ → ℕ := fun k => Nat.ceil (d_blk / twoLoopLatticeSpacing N Λ_L (βseq k))
  rcases tendsto_ceil_div_twoLoopLatticeSpacing_mul hN hΛ hd βseq hβ_top with ⟨hℓ2_ev, hℓ_phys⟩
  set m_phys : ℝ := (-Real.log q₀) / d_blk
  have hm_pos : 0 < m_phys := div_pos (neg_pos.mpr (Real.log_neg hq_pos hq_lt1)) hd
  have hblk_ev : ∀ᶠ k in atTop,
      HasBlockTransferContraction N (Lseq k) (Mseq k) (ℓseq k) (βseq k) q₀ := by
    filter_upwards [hseq_slab, hℓ2_ev] with k hk_s hk_ℓ2
    exact (hasBlockTransferContraction_iff_centeredGaugeInvariantSlabCovariance
      (heven k) hk_ℓ2 (βseq k) q₀).mpr hk_s
  let S_R : ℕ := Nat.ceil (R_phys / (d_blk / 2)) + 2
  have hSR1 : 1 ≤ S_R := by dsimp only [S_R]; omega
  have hs₀_ev : ∀ᶠ k in atTop, ∀ α : ι, (rseq k α + ℓseq k - 1) / ℓseq k ≤ S_R - 1 := by
    filter_upwards [hR_ev,
      hℓ_phys.eventually (lt_mem_nhds (by linarith : d_blk / 2 < d_blk)),
      hβ_top.eventually_gt_atTop 0, hℓ2_ev] with k hkR hkℓ hβk hkℓ2 α
    have hkℓ2' : 2 ≤ ℓseq k := hkℓ2
    have ha_pos : 0 < twoLoopLatticeSpacing N Λ_L (βseq k) :=
      twoLoopLatticeSpacing_pos hN hΛ hβk
    have hceil_le : R_phys ≤ (Nat.ceil (R_phys / (d_blk / 2)) : ℝ) * (d_blk / 2) :=
      (div_le_iff₀ (half_pos hd)).mp (Nat.le_ceil _)
    have hr_le : (rseq k α : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) ≤
        ((Nat.ceil (R_phys / (d_blk / 2)) : ℕ) : ℝ) *
          ((ℓseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) := by
      calc
        (rseq k α : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) ≤ R_phys := hkR α
        _ ≤ (Nat.ceil (R_phys / (d_blk / 2)) : ℝ) * (d_blk / 2) := hceil_le
        _ ≤ (Nat.ceil (R_phys / (d_blk / 2)) : ℝ) *
              ((ℓseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) :=
            mul_le_mul_of_nonneg_left (le_of_lt hkℓ) (Nat.cast_nonneg _)
    have hr_nat : rseq k α ≤ Nat.ceil (R_phys / (d_blk / 2)) * ℓseq k := by
      have hmul : (rseq k α : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) ≤
          ((Nat.ceil (R_phys / (d_blk / 2)) * ℓseq k : ℕ) : ℝ) *
            twoLoopLatticeSpacing N Λ_L (βseq k) := by
        simpa only [Nat.cast_mul, mul_assoc] using hr_le
      exact_mod_cast le_of_mul_le_mul_right hmul ha_pos
    have hnum_lt : rseq k α + ℓseq k - 1 < (Nat.ceil (R_phys / (d_blk / 2)) + 1) * ℓseq k := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hdiv_lt : (rseq k α + ℓseq k - 1) / ℓseq k < Nat.ceil (R_phys / (d_blk / 2)) + 1 :=
      (Nat.div_lt_iff_lt_mul (by omega : 0 < ℓseq k)).mpr hnum_lt
    dsimp only [S_R]; omega
  have ha0 : Tendsto (fun k => twoLoopLatticeSpacing N Λ_L (βseq k)) atTop (nhds 0) :=
    (tendsto_twoLoopLatticeSpacing_zero hN hΛ).comp hβ_top
  have hM2_ev : ∀ᶠ k in atTop, 2 ≤ Mseq k := by
    filter_upwards [(hphys_vol 0).eventually_ge_atTop 4,
      ha0.eventually (gt_mem_nhds zero_lt_one)] with k hk0 hka1
    have hle : (4 : ℝ) ≤ (Lseq k 0 : ℝ) * 1 :=
      le_trans hk0 (mul_le_mul_of_nonneg_left (le_of_lt hka1) (Nat.cast_nonneg _))
    have hL4 : 4 ≤ Lseq k 0 := by exact_mod_cast (show (4 : ℝ) ≤ (Lseq k 0 : ℝ) by linarith)
    have he := heven k; omega
  have hr_half_ev : ∀ᶠ k in atTop, ∀ α : ι, 2 * rseq k α ≤ Mseq k := by
    filter_upwards [hR_ev,
      (hphys_vol 0).eventually_ge_atTop (4 * (R_phys + 1)),
      hβ_top.eventually_gt_atTop 0] with k hkR hk0 hβk α
    have ha_pos : 0 < twoLoopLatticeSpacing N Λ_L (βseq k) :=
      twoLoopLatticeSpacing_pos hN hΛ hβk
    have hL0 : (Lseq k 0 : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) =
        2 * ((Mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) := by
      rw [heven k]; push_cast; ring
    have hprod_le : ((2 * rseq k α : ℕ) : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) ≤
        (Mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) := by
      push_cast; have hRa := hkR α; linarith
    exact_mod_cast le_of_mul_le_mul_right hprod_le ha_pos
  have hhor_ev : ∀ B : ℕ, ∀ᶠ k in atTop, ∀ α : ι, B * mseq k + rseq k α ≤ Mseq k := by
    intro B
    filter_upwards [hmesh.eventually (gt_mem_nhds (by linarith : δ < δ + 1)),
      hR_ev,
      (hphys_vol 0).eventually_ge_atTop (2 * ((B : ℝ) * (δ + 1) + R_phys + 1)),
      hβ_top.eventually_gt_atTop 0] with k hkm hkR hk0 hβk α
    have ha_pos : 0 < twoLoopLatticeSpacing N Λ_L (βseq k) :=
      twoLoopLatticeSpacing_pos hN hΛ hβk
    have hL0 : (Lseq k 0 : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) =
        2 * ((Mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) := by
      rw [heven k]; push_cast; ring
    have hprod_le : ((B * mseq k + rseq k α : ℕ) : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) ≤
        (Mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) := by
      push_cast
      have hBm : (B : ℝ) * ((mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) ≤
          (B : ℝ) * (δ + 1) :=
        mul_le_mul_of_nonneg_left (le_of_lt hkm) (Nat.cast_nonneg B)
      have hRa := hkR α; linarith
    exact_mod_cast le_of_mul_le_mul_right hprod_le ha_pos
  have hm_over_M : Tendsto (fun k => (mseq k : ℝ) / (Mseq k : ℝ)) atTop (nhds 0) := by
    have hMa_top : Tendsto (fun k => (Mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k))
        atTop atTop := by
      rw [Filter.tendsto_atTop]
      intro B
      filter_upwards [(hphys_vol 0).eventually_ge_atTop (2 * B)] with k hk
      have hL0 : (Lseq k 0 : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) =
          2 * ((Mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) := by
        rw [heven k]; push_cast; ring
      linarith
    have hinv0 : Tendsto (fun k => ((Mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k))⁻¹)
        atTop (nhds 0) := tendsto_inv_atTop_zero.comp hMa_top
    have hprod : Tendsto
        (fun k => ((mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) *
          ((Mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k))⁻¹)
        atTop (nhds 0) := by simpa only [mul_zero] using hmesh.mul hinv0
    refine hprod.congr' ?_
    filter_upwards [hβ_top.eventually_gt_atTop 0] with k hβk
    have ha_ne : twoLoopLatticeSpacing N Λ_L (βseq k) ≠ 0 :=
      ne_of_gt (twoLoopLatticeSpacing_pos hN hΛ hβk)
    field_simp [ha_ne]
  have hrate_lim : ∀ n : ℕ,
      Tendsto
        (fun k => -((-Real.log q₀) / (ℓseq k : ℝ)) * ((n * mseq k : ℕ) : ℝ))
        atTop (nhds (-m_phys * ((n : ℝ) * δ))) := by
    intro n
    have hquot :
        Tendsto
          (fun k =>
            -(-Real.log q₀) *
              (((mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) /
                ((ℓseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k))) * (n : ℝ))
          atTop (nhds (-(-Real.log q₀) * (δ / d_blk) * (n : ℝ))) :=
      ((hmesh.div hℓ_phys (ne_of_gt hd)).const_mul (-(-Real.log q₀))).mul_const (n : ℝ)
    have harg_eq : -(-Real.log q₀) * (δ / d_blk) * (n : ℝ) = -m_phys * ((n : ℝ) * δ) := by
      dsimp only [m_phys]; ring
    rw [harg_eq] at hquot
    refine hquot.congr' ?_
    filter_upwards [hβ_top.eventually_gt_atTop 0, hℓ2_ev] with k hβk hkℓ2
    have hkℓ2' : 2 ≤ ℓseq k := hkℓ2
    have ha_ne : twoLoopLatticeSpacing N Λ_L (βseq k) ≠ 0 :=
      ne_of_gt (twoLoopLatticeSpacing_pos hN hΛ hβk)
    have hℓ_ne : (ℓseq k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast; field_simp [ha_ne, hℓ_ne]
  have hdiag_dec : ∀ (α : ι) (n : ℕ),
      Γ α α n ≤ B₁ * Real.exp (-m_phys * ((n : ℝ) * δ)) := by
    intro α n
    have hinv_ge1 : 1 ≤ (q₀⁻¹) ^ S_R :=
      one_le_pow₀ (one_le_inv₀ hq_pos |>.mpr (le_of_lt hq_lt1))
    let qv : ℕ → ℝ := fun k =>
      ((mseq k : ℝ) *
        Real.log (max 1 ((Zseq k α) ^ 2 * wilsonVariance N (Lseq k) (βseq k) (Fseq k α)))) /
        (Mseq k : ℝ)
    let rem : ℕ → ℝ := fun k =>
      (2 * (n : ℝ)) * qv k +
        (2 * (n : ℝ) * Real.log ((q₀⁻¹) ^ S_R)) * ((mseq k : ℝ) / (Mseq k : ℝ))
    let u : ℕ → ℝ := fun k =>
      B₁ * Real.exp (rem k + (-((-Real.log q₀) / (ℓseq k : ℝ)) * ((n * mseq k : ℕ) : ℝ)))
    have hrem0 : Tendsto rem atTop (nhds 0) := by
      have h1 : Tendsto (fun k => (2 * (n : ℝ)) * qv k) atTop (nhds 0) := by
        simpa only [mul_zero] using (huv_os α).const_mul (2 * (n : ℝ))
      have h2 : Tendsto
          (fun k => (2 * (n : ℝ) * Real.log ((q₀⁻¹) ^ S_R)) * ((mseq k : ℝ) / (Mseq k : ℝ)))
          atTop (nhds 0) := by
        simpa only [mul_zero] using hm_over_M.const_mul (2 * (n : ℝ) * Real.log ((q₀⁻¹) ^ S_R))
      simpa only [add_zero] using h1.add h2
    have hu_lim : Tendsto u atTop (nhds (B₁ * Real.exp (-m_phys * ((n : ℝ) * δ)))) := by
      have hsum := hrem0.add (hrate_lim n)
      rw [zero_add] at hsum
      exact (Real.continuous_exp.continuousAt.tendsto.comp hsum).const_mul B₁
    refine le_of_tendsto_of_tendsto (hlim α α n) (hu_lim.comp hφ_mono.tendsto_atTop) ?_
    have hev : ∀ᶠ k in atTop,
        (Zseq k α * Zseq k α) * osCrossCorrelator N (Lseq k) (βseq k) (Fseq k α) (Fseq k α)
          (n * mseq k) ≤ u k := by
      filter_upwards [hos_ev, hM2_ev, hr_half_ev, hhor_ev n, hblk_ev, hℓ2_ev, hs₀_ev,
        hβ_top.eventually_gt_atTop 0]
        with k hosk hM2k hr2k hhorn hblkk hkℓ2 hsk hβk
      have hkℓ2' : 2 ≤ ℓseq k := hkℓ2
      have hr_lt_M : rseq k α < Mseq k := by have := hr2k α; omega
      have hτ_le : n * mseq k ≤ Mseq k - rseq k α := by have := hhorn α; omega
      have hbd_k := osCorrelator_rescaled_le_of_osNormBound_and_blockTransfer
        (heven k) hM2k (by omega : 1 ≤ ℓseq k) hSR1 (le_of_lt hβk) hq_pos hq_lt1
        hblkk (hF k α) hr_lt_M (hsk α) (hosk α) hτ_le
      simpa only [osCorrelator, ← sq] using
        le_trans hbd_k (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
          set Mv : ℝ := max 1 ((Zseq k α) ^ 2 * wilsonVariance N (Lseq k) (βseq k) (Fseq k α))
          have hMv_pos : 0 < Mv := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
          have hinv_pos : 0 < (q₀⁻¹) ^ S_R := lt_of_lt_of_le zero_lt_one hinv_ge1
          have hlog_prod_nn : 0 ≤ Real.log (Mv * (q₀⁻¹) ^ S_R) :=
            Real.log_nonneg (one_le_mul_of_one_le_of_one_le (le_max_left _ _) hinv_ge1)
          have hM_pos : (0 : ℝ) < (Mseq k : ℝ) := Nat.cast_pos.mpr (by omega)
          have hsub_ge : (Mseq k : ℝ) / 2 ≤ ((Mseq k - rseq k α : ℕ) : ℝ) := by
            have hnat : Mseq k ≤ 2 * (Mseq k - rseq k α) := by have := hr2k α; omega
            have hreal : (Mseq k : ℝ) ≤ 2 * ((Mseq k - rseq k α : ℕ) : ℝ) := by exact_mod_cast hnat
            linarith
          have hdiv_le :
              (((n * mseq k : ℕ) : ℝ) / ((Mseq k - rseq k α : ℕ) : ℝ)) ≤
                (((n * mseq k : ℕ) : ℝ) / ((Mseq k : ℝ) / 2)) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) (half_pos hM_pos) hsub_ge
          have hmul := mul_le_mul_of_nonneg_right hdiv_le hlog_prod_nn
          have hrew :
              (((n * mseq k : ℕ) : ℝ) / ((Mseq k : ℝ) / 2)) * Real.log (Mv * (q₀⁻¹) ^ S_R) =
                rem k := by
            rw [Real.log_mul (ne_of_gt hMv_pos) (ne_of_gt hinv_pos)]
            dsimp only [rem, qv, Mv]; push_cast; field_simp [ne_of_gt hM_pos]
          linarith)) hB₁_nn)
    exact hφ_mono.tendsto_atTop.eventually hev
  have hdiag_sharp : ∀ (α : ι) (n : ℕ),
      0 ≤ Γ α α n ∧ Γ α α n ≤ Γ α α 0 * Real.exp (-(m_phys * δ) * (n : ℝ)) := by
    intro α n
    have hOS_a := (hdiag_props α).2.1
    refine ⟨hOS_a.nonneg n, hOS_a.le_mul_exp_of_eventually_le
      (Filter.Eventually.of_forall fun K => by
        simpa [mul_assoc, mul_comm (K : ℝ) δ] using hdiag_dec α K) n⟩
  have hdec_all : ∀ α γ : ι, ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ n : ℕ,
      |Γ α γ n| ≤ C₀ * Real.exp (-(m_phys * δ) * (n : ℝ)) := by
    intro α γ
    refine ⟨Real.sqrt (Γ α α 0 * Γ γ γ 0), Real.sqrt_nonneg _, fun n => ?_⟩
    have hcs_k : ∀ᶠ k in atTop,
        |Zseq k α * Zseq k γ *
            osCrossCorrelator N (Lseq k) (βseq k) (Fseq k α) (Fseq k γ) (n * mseq k)| ≤
          Real.sqrt (((Zseq k α) ^ 2 * osCorrelator N (Lseq k) (βseq k) (Fseq k α) (n * mseq k)) *
            ((Zseq k γ) ^ 2 * osCorrelator N (Lseq k) (βseq k) (Fseq k γ) (n * mseq k))) := by
      filter_upwards [hM2_ev, hhor_ev (n + 1),
        (hphys_vol 0).eventually_ge_atTop (2 * (((n + 1 : ℕ) : ℝ) * (δ + 1) + 1)),
        hmesh.eventually (lt_mem_nhds (half_lt_self hδ)),
        ha0.eventually (gt_mem_nhds (half_pos hδ)),
        hβ_top.eventually_gt_atTop 0] with k hM2k hhorn _ hkm hka hβk
      have ha_pos : 0 < twoLoopLatticeSpacing N Λ_L (βseq k) :=
        twoLoopLatticeSpacing_pos hN hΛ hβk
      have hm_ge1 : 1 ≤ mseq k := by
        by_contra h0
        have hm0 : mseq k = 0 := by omega
        rw [hm0, Nat.cast_zero, zero_mul] at hkm
        linarith
      have h1 := hhorn α
      have h2 := hhorn γ
      have hcs := osCrossCorrelator_sq_le_mul (heven k) hM2k (le_of_lt hβk)
        (hF k α) (hF k γ) (τ := n * mseq k) (by
          have hmax : max (rseq k α) (rseq k γ) ≤ Mseq k - (n + 1) * mseq k :=
            max_le (by omega) (by omega)
          have hhalf_n : (n * mseq k + 1) / 2 ≤ (n + 1) * mseq k := by
            rw [Nat.add_mul, Nat.one_mul]; omega
          omega)
      have hsq :
          (Zseq k α * Zseq k γ *
            osCrossCorrelator N (Lseq k) (βseq k) (Fseq k α) (Fseq k γ) (n * mseq k)) ^ 2 ≤
          ((Zseq k α) ^ 2 * osCorrelator N (Lseq k) (βseq k) (Fseq k α) (n * mseq k)) *
            ((Zseq k γ) ^ 2 * osCorrelator N (Lseq k) (βseq k) (Fseq k γ) (n * mseq k)) := by
        calc
          (Zseq k α * Zseq k γ *
              osCrossCorrelator N (Lseq k) (βseq k) (Fseq k α) (Fseq k γ) (n * mseq k)) ^ 2
              = ((Zseq k α) ^ 2 * (Zseq k γ) ^ 2) *
                  (osCrossCorrelator N (Lseq k) (βseq k) (Fseq k α) (Fseq k γ) (n * mseq k)) ^ 2 := by
                ring
          _ ≤ ((Zseq k α) ^ 2 * (Zseq k γ) ^ 2) *
                (osCorrelator N (Lseq k) (βseq k) (Fseq k α) (n * mseq k) *
                  osCorrelator N (Lseq k) (βseq k) (Fseq k γ) (n * mseq k)) :=
                mul_le_mul_of_nonneg_left hcs (mul_nonneg (sq_nonneg _) (sq_nonneg _))
          _ = _ := by ring
      have h := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq_eq_abs] at h
    have habs_lim := (hlim α γ n).abs
    have hrhs_lim :
        Tendsto
          (fun j =>
            Real.sqrt (((Zseq (φ j) α) ^ 2 *
                osCorrelator N (Lseq (φ j)) (βseq (φ j)) (Fseq (φ j) α) (n * mseq (φ j))) *
              ((Zseq (φ j) γ) ^ 2 *
                osCorrelator N (Lseq (φ j)) (βseq (φ j)) (Fseq (φ j) γ) (n * mseq (φ j)))))
          atTop (nhds (Real.sqrt (Γ α α n * Γ γ γ n))) := by
      have hp := (hlim α α n).mul (hlim γ γ n)
      have hcongr :
          (fun j =>
            ((Zseq (φ j) α * Zseq (φ j) α) *
              osCrossCorrelator N (Lseq (φ j)) (βseq (φ j)) (Fseq (φ j) α) (Fseq (φ j) α)
                (n * mseq (φ j))) *
            ((Zseq (φ j) γ * Zseq (φ j) γ) *
              osCrossCorrelator N (Lseq (φ j)) (βseq (φ j)) (Fseq (φ j) γ) (Fseq (φ j) γ)
                (n * mseq (φ j)))) =
          (fun j =>
            ((Zseq (φ j) α) ^ 2 *
              osCorrelator N (Lseq (φ j)) (βseq (φ j)) (Fseq (φ j) α) (n * mseq (φ j))) *
            ((Zseq (φ j) γ) ^ 2 *
              osCorrelator N (Lseq (φ j)) (βseq (φ j)) (Fseq (φ j) γ) (n * mseq (φ j)))) := by
        funext j; simp only [osCorrelator, sq]
      rw [hcongr] at hp
      exact Real.continuous_sqrt.continuousAt.tendsto.comp hp
    have hcs_lim : |Γ α γ n| ≤ Real.sqrt (Γ α α n * Γ γ γ n) :=
      le_of_tendsto_of_tendsto habs_lim hrhs_lim (by
        filter_upwards [hφ_mono.tendsto_atTop.eventually hcs_k] with j hj
        simpa only [mul_assoc] using hj)
    calc
      |Γ α γ n| ≤ Real.sqrt (Γ α α n * Γ γ γ n) := hcs_lim
      _ ≤ Real.sqrt ((Γ α α 0 * Real.exp (-(m_phys * δ) * (n : ℝ))) *
            (Γ γ γ 0 * Real.exp (-(m_phys * δ) * (n : ℝ)))) :=
            Real.sqrt_le_sqrt (mul_le_mul (hdiag_sharp α n).2 (hdiag_sharp γ n).2
              (hdiag_sharp γ n).1
              (mul_nonneg (hdiag_sharp α 0).1 (le_of_lt (Real.exp_pos _))))
      _ = Real.sqrt ((Γ α α 0 * Γ γ γ 0) *
            (Real.exp (-(m_phys * δ) * (n : ℝ))) ^ 2) := by congr 1; ring
      _ = Real.sqrt (Γ α α 0 * Γ γ γ 0) * Real.exp (-(m_phys * δ) * (n : ℝ)) := by
            rw [Real.sqrt_mul (mul_nonneg (hdiag_sharp α 0).1 (hdiag_sharp γ 0).1),
              Real.sqrt_sq (le_of_lt (Real.exp_pos _))]
  rcases osQuotientShift_semigroup_and_contraction hΓ hbd
    (mul_nonneg (le_of_lt hm_pos) (le_of_lt hδ)) hdec_all with
    ⟨_, _, _, _, hTcs_dec, hTnorm_dec⟩
  refine ⟨φ, Γ, hΓ, hbd, hφ_mono, hm_pos, hlim, hdiag_props, ?_, ?_⟩
  · intro n Ψ Φ
    refine le_trans (hTcs_dec n Ψ Φ) (le_of_eq ?_)
    congr 2; ring
  · intro n Ψ
    refine le_trans (hTnorm_dec n Ψ) (le_of_eq ?_)
    congr 2; ring

/-- **Sequence-Specific Non-Trivial Continuum `OSQuotientSpace` All-Sector Spectral-Gap and
Single-Channel Effective-Mass Sandwich**:
Assuming `HasCenteredGaugeInvariantSlabCovarianceDecay` only along the target scaling sequence
`(Lseq k, Mseq k)` itself (`hseq_slab`), together with `htemp_sched : (m_k² β_k) / M_k → 0` and
`hhalf_ratio : c_half * C_k(m_k / 2) ≤ C_k(m_k)`, the extracted common subsequence `φ` on the
unified quotient space `OSQuotientSpace hΓ` (`Option ι`) satisfies:
1. Non-triviality `osQuotientNormSq hΓ (osChannelClass hΓ none) = 1` (`osChannelClass hΓ none ≠ 0`);
2. Exact unit-step operator-norm sandwich and power law for all `n : ℕ`:
   `0 < c_half ^ 2 ≤ osQuotientShiftOpNorm hΓ hbd 1 ≤ exp(-δ * ((-log q₀) / d_blk)) < 1` and
   `osQuotientShiftOpNorm hΓ hbd n = (osQuotientShiftOpNorm hΓ hbd 1) ^ n`;
3. Sharp four-term separation and ordering between the **all-sector quotient spectral gap**
   `Δ_OS(δ) = osQuotientSpectralGap hΓ hbd δ` and the **anchor-channel effective mass** `m_gap`:
   `0 < (-log q₀) / d_blk ≤ osQuotientSpectralGap hΓ hbd δ ≤ m_gap ≤ (2 * (-log c_half)) / δ`,
   with `osQuotientNormSq hΓ (osQuotientShift hΓ hbd n Ψ) ≤ exp(-2 * osQuotientSpectralGap hΓ hbd δ * (n * δ)) * osQuotientNormSq hΓ Ψ`
   across **every** state `Ψ ∈ OSQuotientSpace hΓ`. -/
theorem exists_subseq_nonTrivial_continuum_osQuotient_spectralGap_of_seqSlab_and_halfIntervalRatio
    {N : ℕ} (hN : 2 ≤ N) {Λ_L δ d_blk q₀ c_half : ℝ}
    (hΛ : 0 < Λ_L) (hδ : 0 < δ) (hd : 0 < d_blk)
    (hq_pos : 0 < q₀) (hq_lt1 : q₀ < 1) (hc_pos : 0 < c_half)
    {ι : Type*} [Fintype ι]
    (Lseq : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (Lseq k μ)]
    (Mseq : ℕ → ℕ) (heven : ∀ k, Lseq k 0 = 2 * Mseq k)
    (βseq : ℕ → ℝ) (hβ_top : Tendsto βseq atTop atTop)
    (hphys_vol : ∀ μ : Fin 4,
      Tendsto (fun k => (Lseq k μ : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) atTop atTop)
    (xseq : ∀ k, Site4D (Lseq k))
    (mseq : ℕ → ℕ)
    (hmesh : Tendsto (fun k => (mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k))
      atTop (nhds δ))
    (htemp_sched : Tendsto
      (fun k => ((mseq k : ℝ) ^ 2 * βseq k) / (Mseq k : ℝ))
      atTop (nhds 0))
    (hseq_slab : ∀ᶠ k in atTop,
      HasCenteredGaugeInvariantSlabCovarianceDecay N (Lseq k) (Mseq k)
        (Nat.ceil (d_blk / twoLoopLatticeSpacing N Λ_L (βseq k))) (βseq k) q₀)
    (hhalf_ratio : ∀ᶠ k in atTop,
      c_half *
        sliceConnectedCorrelator N (Lseq k) (βseq k)
          (zeroSliceCubicScalarPlaquette (xseq k)) (mseq k / 2) ≤
      sliceConnectedCorrelator N (Lseq k) (βseq k)
        (zeroSliceCubicScalarPlaquette (xseq k)) (mseq k))
    (rseq : ℕ → ι → ℕ)
    (hR_phys : ∃ R_phys : ℝ, 0 ≤ R_phys ∧ ∀ᶠ k in atTop, ∀ α : ι,
      (rseq k α : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) ≤ R_phys)
    (Fseq : ∀ k, ι → GaugeConfig N (Lseq k) → ℝ)
    (hF : ∀ k α, IsMultiTimePosWindowObservable (rseq k α) (Fseq k α))
    (Zseq : ℕ → ι → ℝ)
    (hos_bd : ∃ B_os : ℝ, 0 ≤ B_os ∧ ∀ᶠ k in atTop, ∀ α : ι,
      (Zseq k α) ^ 2 * osCorrelator N (Lseq k) (βseq k) (Fseq k α) 0 ≤ B_os)
    (huv_os : ∀ α : ι,
      Tendsto
        (fun k =>
          ((mseq k : ℝ) *
            Real.log (max 1 ((Zseq k α) ^ 2 *
              wilsonVariance N (Lseq k) (βseq k) (Fseq k α)))) /
          (Mseq k : ℝ))
        atTop (nhds 0)) :
    let aseq : ℕ → ℕ := fun k => min ((mseq k + 1) / 2) (Lseq k 0 - 1)
    let Fext : ∀ k, Option ι → GaugeConfig N (Lseq k) → ℝ := fun k o =>
      match o with
      | none => fun U => zeroSliceCubicScalarPlaquette (xseq k)
          (timeShiftConfig ((aseq k : ℕ) : ZMod (Lseq k 0)) U)
      | some α => Fseq k α
    let Zext : ℕ → Option ι → ℝ := fun k o =>
      match o with
      | none => (Real.sqrt (osCorrelator N (Lseq k) (βseq k) (Fext k none) 0))⁻¹
      | some α => Zseq k α
    c_half ≤ 1 ∧
      ∃ (φ : ℕ → ℕ) (Γ : Option ι → Option ι → ℕ → ℝ)
        (hΓ : IsJointMultiChannelOSGramFamily Γ)
        (hbd : ∀ o₁ o₂ : Option ι, ∃ B : ℝ, ∀ n : ℕ, |Γ o₁ o₂ n| ≤ B),
        StrictMono φ ∧
        (∀ (o₁ o₂ : Option ι) (n : ℕ),
          Tendsto
            (fun j =>
              (Zext (φ j) o₁ * Zext (φ j) o₂) *
                osCrossCorrelator N (Lseq (φ j)) (βseq (φ j))
                  (Fext (φ j) o₁) (Fext (φ j) o₂) (n * mseq (φ j)))
            atTop (nhds (Γ o₁ o₂ n))) ∧
        Γ none none 0 = 1 ∧
        osChannelClass hΓ none ≠ 0 ∧
        osQuotientNormSq hΓ (osChannelClass hΓ none) = 1 ∧
        0 < c_half ^ 2 ∧
        c_half ^ 2 ≤ osQuotientShiftOpNorm hΓ hbd 1 ∧
        osQuotientShiftOpNorm hΓ hbd 1 ≤ Real.exp (-δ * ((-Real.log q₀) / d_blk)) ∧
        Real.exp (-δ * ((-Real.log q₀) / d_blk)) < 1 ∧
        (∀ n : ℕ, osQuotientShiftOpNorm hΓ hbd n = (osQuotientShiftOpNorm hΓ hbd 1) ^ n) ∧
        (∀ (n : ℕ) (Ψ : OSQuotientSpace hΓ),
          osQuotientNormSq hΓ (osQuotientShift hΓ hbd n Ψ) ≤
            Real.exp (-2 * osQuotientSpectralGap hΓ hbd δ * ((n : ℝ) * δ)) *
              osQuotientNormSq hΓ Ψ) ∧
        (∃ m_gap : ℝ,
          0 < (-Real.log q₀) / d_blk ∧
          (-Real.log q₀) / d_blk ≤ osQuotientSpectralGap hΓ hbd δ ∧
          osQuotientSpectralGap hΓ hbd δ ≤ m_gap ∧
          m_gap ≤ (2 * (-Real.log c_half)) / δ ∧
          Tendsto (continuumEffectiveMass δ (Γ none none)) atTop (nhds m_gap)) := by
  intro aseq Fext Zext
  have hN1 : 1 ≤ N := by omega
  let rext : ℕ → Option ι → ℕ := fun k o =>
    match o with
    | none => aseq k
    | some α => rseq k α
  have ha0 : Tendsto (fun k => twoLoopLatticeSpacing N Λ_L (βseq k)) atTop (nhds 0) :=
    (tendsto_twoLoopLatticeSpacing_zero hN1 hΛ).comp hβ_top
  have hm2 : ∀ᶠ k in atTop, 2 ≤ mseq k := by
    filter_upwards [hmesh.eventually (lt_mem_nhds (half_lt_self hδ)),
      ha0.eventually (gt_mem_nhds (half_pos (half_pos hδ))),
      hβ_top.eventually_gt_atTop 0] with k hkm hka hβk
    have ha_pos : 0 < twoLoopLatticeSpacing N Λ_L (βseq k) :=
      twoLoopLatticeSpacing_pos hN1 hΛ hβk
    by_contra hlt
    have hm_le1 : (mseq k : ℝ) ≤ 1 := by exact_mod_cast (show mseq k ≤ 1 by omega)
    have hprod : (mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) ≤ (δ / 2) / 2 := by
      calc (mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)
          ≤ 1 * twoLoopLatticeSpacing N Λ_L (βseq k) :=
            mul_le_mul_of_nonneg_right hm_le1 (le_of_lt ha_pos)
        _ ≤ (δ / 2) / 2 := by linarith
    linarith
  have hL_ge2 : ∀ᶠ k in atTop, ∀ μ : Fin 4, 2 ≤ Lseq k μ := by
    have heach : ∀ μ : Fin 4, ∀ᶠ k in atTop, 2 ≤ Lseq k μ := fun μ => by
      filter_upwards [(hphys_vol μ).eventually_ge_atTop 2,
        ha0.eventually (gt_mem_nhds zero_lt_one)] with k hkvol hka1
      have hle : (2 : ℝ) ≤ (Lseq k μ : ℝ) * 1 :=
        le_trans hkvol (mul_le_mul_of_nonneg_left (le_of_lt hka1) (Nat.cast_nonneg _))
      exact_mod_cast (show (2 : ℝ) ≤ (Lseq k μ : ℝ) by linarith)
    filter_upwards [heach 0, heach 1, heach 2, heach 3] with k h0 h1 h2 h3 μ
    fin_cases μ <;> assumption
  have h3m_M : ∀ᶠ k in atTop, 3 * mseq k + 2 ≤ Mseq k := by
    filter_upwards [hmesh.eventually (gt_mem_nhds (by linarith : δ < δ + 1)),
      (hphys_vol 0).eventually_ge_atTop (2 * (3 * (δ + 1) + 3)),
      ha0.eventually (gt_mem_nhds zero_lt_one),
      hβ_top.eventually_gt_atTop 0] with k hkm hk0 hka1 hβk
    have ha_pos : 0 < twoLoopLatticeSpacing N Λ_L (βseq k) :=
      twoLoopLatticeSpacing_pos hN1 hΛ hβk
    have hL0 : (Lseq k 0 : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) =
        2 * ((Mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) := by
      rw [heven k]; push_cast; ring
    have hprod :
        ((3 * mseq k + 2 : ℕ) : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) ≤
          (Mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) := by
      have hrew : ((3 * mseq k + 2 : ℕ) : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) =
          3 * ((mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) +
            2 * twoLoopLatticeSpacing N Λ_L (βseq k) := by push_cast; ring
      linarith
    exact_mod_cast le_of_mul_le_mul_right hprod ha_pos
  have hnone_ev : ∀ᶠ k in atTop,
      c_half ≤ 1 ∧
      (Zext k none) ^ 2 * osCorrelator N (Lseq k) (βseq k) (Fext k none) 0 = 1 ∧
      c_half ^ 2 ≤ (Zext k none) ^ 2 * osCorrelator N (Lseq k) (βseq k) (Fext k none) (mseq k) ∧
      (Zext k none) ^ 2 * wilsonVariance N (Lseq k) (βseq k) (Fext k none) ≤
        (c_half ^ 2)⁻¹ *
          (sliceConnectedCorrelator N (Lseq k) (βseq k)
              (zeroSliceCubicScalarPlaquette (xseq k)) 0 /
            sliceConnectedCorrelator N (Lseq k) (βseq k)
              (zeroSliceCubicScalarPlaquette (xseq k)) (mseq k)) := by
    filter_upwards [hL_ge2, hm2, h3m_M, hβ_top.eventually_gt_atTop 0, hhalf_ratio]
      with k hkL2 hmk2 h3mk hβk hhalfk
    have hM2k : 2 ≤ Mseq k := by omega
    have ha_eq : aseq k = (mseq k + 1) / 2 := by
      dsimp only [aseq]; apply min_eq_left; have he := heven k; omega
    let P₀ : GaugeConfig N (Lseq k) → ℝ := zeroSliceCubicScalarPlaquette (xseq k)
    let Ck : ℕ → ℝ := sliceConnectedCorrelator N (Lseq k) (βseq k) P₀
    have hChalf_pos : 0 < Ck (mseq k / 2) :=
      zeroSliceCubicScalarPlaquette_correlator_pos hN (heven k) hM2k hkL2 hβk (xseq k) (mseq k / 2)
    have hC2a_pos : 0 < Ck (2 * aseq k) :=
      zeroSliceCubicScalarPlaquette_correlator_pos hN (heven k) hM2k hkL2 hβk (xseq k) (2 * aseq k)
    rcases sliceConnectedCorrelator_posTime_step_and_doubling_of_halfInterval_ratio
      (heven k) hM2k (le_of_lt hβk)
      (isZeroSliceSpatialObservable_zeroSliceCubicScalarPlaquette (xseq k))
      (zeroSliceCubicScalarPlaquette_gaugeTransform (xseq k))
      (continuous_zeroSliceCubicScalarPlaquette (xseq k))
      hmk2 (by omega : 2 * mseq k ≤ Mseq k) hc_pos hChalf_pos hhalfk with
      ⟨hc_le1, hCm_pos, hstep_m, _⟩
    have hos_eq : ∀ τ : ℕ,
        osCorrelator N (Lseq k) (βseq k) (Fext k none) τ = Ck (2 * aseq k + τ) := by
      intro τ; dsimp only [Fext, osCorrelator]
      rw [osCrossCorrelator_timeShift, show aseq k + aseq k + τ = 2 * aseq k + τ by omega]
      exact osCorrelator_eq_sliceConnectedCorrelator (heven k) (βseq k)
        (isZeroSliceSpatialObservable_zeroSliceCubicScalarPlaquette (xseq k))
        (continuous_zeroSliceCubicScalarPlaquette (xseq k)) _
    have hnorm1 : (Zext k none) ^ 2 * osCorrelator N (Lseq k) (βseq k) (Fext k none) 0 = 1 := by
      dsimp only [Zext]
      rw [hos_eq 0, Nat.add_zero, inv_pow, Real.sq_sqrt (le_of_lt hC2a_pos),
        inv_mul_cancel₀ (ne_of_gt hC2a_pos)]
    set d : ℕ := mseq k - mseq k / 2
    set r_st : ℝ := Real.exp (-((-Real.log c_half) / (d : ℝ)))
    have hr_pos : 0 < r_st := Real.exp_pos _
    have h2a_le_m1 : 2 * aseq k ≤ mseq k + 1 := by rw [ha_eq]; omega
    have hstep_2a : r_st * Ck (2 * aseq k) ≤ Ck (2 * aseq k + 1) := by
      have hprop := sliceConnectedCorrelator_ge_pow_posTime_unit_ratio
        (heven k) hM2k (le_of_lt hβk)
        (isZeroSliceSpatialObservable_zeroSliceCubicScalarPlaquette (xseq k))
        (zeroSliceCubicScalarPlaquette_gaugeTransform (xseq k))
        (continuous_zeroSliceCubicScalarPlaquette (xseq k))
        hr_pos hCm_pos hstep_m (2 * aseq k - mseq k) (by omega)
      have hidx : mseq k + (2 * aseq k - mseq k) = 2 * aseq k := by omega
      have hs := hprop.2.1 (by omega); rwa [hidx] at hs
    have hpow_2a : r_st ^ (mseq k) * Ck (2 * aseq k) ≤ Ck (2 * aseq k + mseq k) :=
      (sliceConnectedCorrelator_ge_pow_posTime_unit_ratio
        (heven k) hM2k (le_of_lt hβk)
        (isZeroSliceSpatialObservable_zeroSliceCubicScalarPlaquette (xseq k))
        (zeroSliceCubicScalarPlaquette_gaugeTransform (xseq k))
        (continuous_zeroSliceCubicScalarPlaquette (xseq k))
        hr_pos hC2a_pos hstep_2a (mseq k) (by omega)).2.2
    have hdr_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by dsimp only [d]; omega)
    have hr_d : r_st ^ d = c_half := by
      dsimp only [r_st]; rw [← Real.exp_nat_mul]
      have harg : (d : ℝ) * (-((-Real.log c_half) / (d : ℝ))) = Real.log c_half := by
        field_simp [hdr_ne]
      rw [harg, Real.exp_log hc_pos]
    have hr_le1 : r_st ≤ 1 := by
      by_contra hgt; push Not at hgt
      have h1 : 1 < r_st ^ d := one_lt_pow₀ hgt (by dsimp only [d]; omega)
      linarith
    have hc2_le_rm : c_half ^ 2 ≤ r_st ^ (mseq k) := by
      have hm_le_2d : mseq k ≤ 2 * d := by dsimp only [d]; omega
      calc
        c_half ^ 2 = (r_st ^ d) ^ 2 := by rw [hr_d]
        _ = r_st ^ (2 * d) := by rw [← pow_mul, Nat.mul_comm]
        _ ≤ r_st ^ (mseq k) := pow_le_pow_of_le_one (le_of_lt hr_pos) hr_le1 hm_le_2d
    have hrat_1 :
        c_half ^ 2 ≤ (Zext k none) ^ 2 * osCorrelator N (Lseq k) (βseq k) (Fext k none) (mseq k) := by
      dsimp only [Zext]
      rw [hos_eq 0, hos_eq (mseq k), Nat.add_zero, inv_pow, Real.sq_sqrt (le_of_lt hC2a_pos),
        inv_mul_eq_div, le_div_iff₀ hC2a_pos]
      exact le_trans (mul_le_mul_of_nonneg_right hc2_le_rm (le_of_lt hC2a_pos)) hpow_2a
    have hC2a_ge : c_half ^ 2 * Ck (mseq k) ≤ Ck (2 * aseq k) := by
      have hanti_2a : Ck (mseq k + 1) ≤ Ck (2 * aseq k) :=
        sliceConnectedCorrelator_unit_antitone (heven k) hM2k (le_of_lt hβk)
          (isZeroSliceSpatialObservable_zeroSliceCubicScalarPlaquette (xseq k))
          (zeroSliceCubicScalarPlaquette_gaugeTransform (xseq k))
          (continuous_zeroSliceCubicScalarPlaquette (xseq k)) h2a_le_m1 (by omega)
      have hc2_le_r : c_half ^ 2 ≤ r_st := by
        have h2d : 1 ≤ 2 * d := by dsimp only [d]; omega
        calc
          c_half ^ 2 = r_st ^ (2 * d) := by rw [← hr_d, ← pow_mul, Nat.mul_comm]
          _ ≤ r_st ^ 1 := pow_le_pow_of_le_one (le_of_lt hr_pos) hr_le1 h2d
          _ = r_st := pow_one r_st
      exact le_trans (mul_le_mul_of_nonneg_right hc2_le_r (le_of_lt hCm_pos))
        (le_trans hstep_m hanti_2a)
    have hvar_eq : wilsonVariance N (Lseq k) (βseq k) (Fext k none) = Ck 0 := by
      dsimp only [Fext, Ck, P₀]; rw [wilsonVariance_timeShiftConfig]
      unfold wilsonVariance sliceConnectedCorrelator; congr 1; funext U
      have h0 : timeShiftConfig ((0 : ℕ) : ZMod (Lseq k 0)) U = U := by
        rw [Nat.cast_zero, timeShiftConfig_zero]
      rw [h0, sq]
    have hC0_nn : 0 ≤ Ck 0 :=
      sliceConnectedCorrelator_nonneg_all_times (heven k) hM2k (le_of_lt hβk)
        (isZeroSliceSpatialObservable_zeroSliceCubicScalarPlaquette (xseq k))
        (zeroSliceCubicScalarPlaquette_gaugeTransform (xseq k))
        (continuous_zeroSliceCubicScalarPlaquette (xseq k)) 0
    have hvar_rat :
        (Zext k none) ^ 2 * wilsonVariance N (Lseq k) (βseq k) (Fext k none) ≤
          (c_half ^ 2)⁻¹ * (Ck 0 / Ck (mseq k)) := by
      dsimp only [Zext]
      rw [hos_eq 0, Nat.add_zero, hvar_eq, inv_pow, Real.sq_sqrt (le_of_lt hC2a_pos),
        inv_mul_eq_div]
      have hpos_prod : 0 < c_half ^ 2 * Ck (mseq k) := mul_pos (sq_pos_of_pos hc_pos) hCm_pos
      calc
        Ck 0 / Ck (2 * aseq k)
            ≤ Ck 0 / (c_half ^ 2 * Ck (mseq k)) :=
              div_le_div_of_nonneg_left hC0_nn hpos_prod hC2a_ge
        _ = (c_half ^ 2)⁻¹ * (Ck 0 / Ck (mseq k)) := by ring
    exact ⟨hc_le1, hnorm1, hrat_1, hvar_rat⟩
  obtain ⟨k₀, hk₀⟩ := hnone_ev.exists
  have hc_le1 : c_half ≤ 1 := hk₀.1
  have hFext : ∀ k (o : Option ι), IsMultiTimePosWindowObservable (rext k o) (Fext k o) := by
    intro k o
    cases o with
    | some α => exact hF k α
    | none =>
        dsimp only [rext, Fext]
        have ha_lt : aseq k + 0 < Lseq k 0 := by
          dsimp only [aseq]; have := NeZero.pos (Lseq k 0); omega
        simpa only [Nat.add_zero] using
          (isMultiTimePosWindowObservable_of_zeroSlice
            (isZeroSliceSpatialObservable_zeroSliceCubicScalarPlaquette (xseq k))
            (continuous_zeroSliceCubicScalarPlaquette (xseq k))
            (zeroSliceCubicScalarPlaquette_gaugeTransform (xseq k))).timeShift (aseq k) ha_lt
  have hRext : ∃ R_ext : ℝ, 0 ≤ R_ext ∧ ∀ᶠ k in atTop, ∀ o : Option ι,
      (rext k o : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) ≤ R_ext := by
    rcases hR_phys with ⟨R_phys, hR_nn, hR_ev⟩
    refine ⟨max R_phys (δ + 1), le_trans hR_nn (le_max_left _ _), ?_⟩
    filter_upwards [hR_ev, hmesh.eventually (gt_mem_nhds (by linarith : δ < δ + 1)),
      hm2, hβ_top.eventually_gt_atTop 0] with k hkR hkm hmk2 hβk o
    cases o with
    | none =>
        have ha_nn : 0 ≤ twoLoopLatticeSpacing N Λ_L (βseq k) :=
          le_of_lt (twoLoopLatticeSpacing_pos hN1 hΛ hβk)
        have hle_m : aseq k ≤ mseq k := le_trans (min_le_left _ _) (by omega)
        have h1 : (aseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) ≤
            (mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hle_m) ha_nn
        exact le_trans h1 (le_trans (le_of_lt hkm) (le_max_right _ _))
    | some α => exact le_trans (hkR α) (le_max_left _ _)
  have hos_ext : ∃ B' : ℝ, 0 ≤ B' ∧ ∀ᶠ k in atTop, ∀ o : Option ι,
      (Zext k o) ^ 2 * osCorrelator N (Lseq k) (βseq k) (Fext k o) 0 ≤ B' := by
    rcases hos_bd with ⟨B_os, hBos_nn, hos_ev⟩
    refine ⟨max B_os 1, le_trans hBos_nn (le_max_left _ _), ?_⟩
    filter_upwards [hos_ev, hnone_ev] with k hko hkn o
    cases o with
    | some α => exact le_trans (hko α) (le_max_left _ _)
    | none => rw [hkn.2.1]; exact le_max_right _ _
  have hm_over_M : Tendsto (fun k => (mseq k : ℝ) / (Mseq k : ℝ)) atTop (nhds 0) := by
    have hMa_top : Tendsto (fun k => (Mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k))
        atTop atTop := by
      rw [Filter.tendsto_atTop]
      intro B
      filter_upwards [(hphys_vol 0).eventually_ge_atTop (2 * B)] with k hk
      have hL0 : (Lseq k 0 : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) =
          2 * ((Mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) := by
        rw [heven k]; push_cast; ring
      linarith
    have hinv0 : Tendsto (fun k => ((Mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k))⁻¹)
        atTop (nhds 0) := tendsto_inv_atTop_zero.comp hMa_top
    have hprod : Tendsto
        (fun k => ((mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) *
          ((Mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k))⁻¹)
        atTop (nhds 0) := by simpa only [mul_zero] using hmesh.mul hinv0
    refine hprod.congr' ?_
    filter_upwards [hβ_top.eventually_gt_atTop 0] with k hβk
    have ha_ne : twoLoopLatticeSpacing N Λ_L (βseq k) ≠ 0 :=
      ne_of_gt (twoLoopLatticeSpacing_pos hN1 hΛ hβk)
    field_simp [ha_ne]
  have huv_none := tendsto_cubicPlaquette_uvContactHorizon_zero hN hΛ hδ Lseq Mseq heven βseq
    hβ_top hphys_vol xseq mseq hmesh htemp_sched
  have huv_ext : ∀ o : Option ι,
      Tendsto
        (fun k =>
          ((mseq k : ℝ) *
            Real.log (max 1 ((Zext k o) ^ 2 *
              wilsonVariance N (Lseq k) (βseq k) (Fext k o)))) /
          (Mseq k : ℝ))
        atTop (nhds 0) := by
    intro o
    cases o with
    | some α => exact huv_os α
    | none =>
        have hup : Tendsto
            (fun k =>
              Real.log ((c_half ^ 2)⁻¹) * ((mseq k : ℝ) / (Mseq k : ℝ)) +
                ((mseq k : ℝ) * Real.log
                  (sliceConnectedCorrelator N (Lseq k) (βseq k)
                      (zeroSliceCubicScalarPlaquette (xseq k)) 0 /
                    sliceConnectedCorrelator N (Lseq k) (βseq k)
                      (zeroSliceCubicScalarPlaquette (xseq k)) (mseq k))) /
                  (Mseq k : ℝ))
            atTop (nhds 0) := by
          have h1 : Tendsto (fun k => Real.log ((c_half ^ 2)⁻¹) * ((mseq k : ℝ) / (Mseq k : ℝ)))
              atTop (nhds 0) := by
            simpa only [mul_zero] using hm_over_M.const_mul (Real.log ((c_half ^ 2)⁻¹))
          simpa only [add_zero] using h1.add huv_none
        refine squeeze_zero' ?_ ?_ hup
        · refine Filter.Eventually.of_forall fun k => ?_
          exact div_nonneg (mul_nonneg (Nat.cast_nonneg _)
            (Real.log_nonneg (le_max_left 1 _))) (Nat.cast_nonneg _)
        · filter_upwards [hnone_ev, h3m_M, hm2, hL_ge2,
            hβ_top.eventually_gt_atTop 0] with k hkn h3mk hm2k hLk hβk
          have hM2 : 2 ≤ Mseq k := by omega
          let Ck := sliceConnectedCorrelator N (Lseq k) (βseq k)
            (zeroSliceCubicScalarPlaquette (xseq k))
          have hCm_pos : 0 < Ck (mseq k) :=
            zeroSliceCubicScalarPlaquette_correlator_pos hN (heven k) hM2 hLk hβk (xseq k) (mseq k)
          have hCm_le_C0 : Ck (mseq k) ≤ Ck 0 :=
            sliceConnectedCorrelator_unit_antitone (heven k) hM2 (le_of_lt hβk)
              (isZeroSliceSpatialObservable_zeroSliceCubicScalarPlaquette (xseq k))
              (zeroSliceCubicScalarPlaquette_gaugeTransform (xseq k))
              (continuous_zeroSliceCubicScalarPlaquette (xseq k))
              (Nat.zero_le _) (by omega)
          have hrat_ge1 : 1 ≤ Ck 0 / Ck (mseq k) := (one_le_div hCm_pos).mpr hCm_le_C0
          have hc2_pos : 0 < c_half ^ 2 := sq_pos_of_pos hc_pos
          have hc2_le1 : c_half ^ 2 ≤ 1 := by nlinarith [hc_le1]
          have hinv_ge1 : 1 ≤ (c_half ^ 2)⁻¹ := (one_le_inv₀ hc2_pos).mpr hc2_le1
          have hprod_ge1 : 1 ≤ (c_half ^ 2)⁻¹ * (Ck 0 / Ck (mseq k)) :=
            one_le_mul_of_one_le_of_one_le hinv_ge1 hrat_ge1
          have hmax_le :
              max 1 ((Zext k none) ^ 2 * wilsonVariance N (Lseq k) (βseq k) (Fext k none)) ≤
                (c_half ^ 2)⁻¹ * (Ck 0 / Ck (mseq k)) :=
            max_le hprod_ge1 hkn.2.2.2
          have hlog_le :
              Real.log (max 1 ((Zext k none) ^ 2 *
                  wilsonVariance N (Lseq k) (βseq k) (Fext k none))) ≤
                Real.log ((c_half ^ 2)⁻¹) + Real.log (Ck 0 / Ck (mseq k)) := by
            have h := Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left 1 _)) hmax_le
            rwa [Real.log_mul (ne_of_gt (lt_of_lt_of_le zero_lt_one hinv_ge1))
              (ne_of_gt (lt_of_lt_of_le zero_lt_one hrat_ge1))] at h
          have hmul := mul_le_mul_of_nonneg_left hlog_le (Nat.cast_nonneg (mseq k))
          have hdiv := div_le_div_of_nonneg_right hmul (Nat.cast_nonneg (Mseq k))
          linarith [show ((mseq k : ℝ) * (Real.log ((c_half ^ 2)⁻¹) + Real.log (Ck 0 / Ck (mseq k)))) /
              (Mseq k : ℝ) =
            Real.log ((c_half ^ 2)⁻¹) * ((mseq k : ℝ) / (Mseq k : ℝ)) +
              ((mseq k : ℝ) * Real.log (Ck 0 / Ck (mseq k))) / (Mseq k : ℝ) by
            rw [mul_add, add_div, mul_comm (mseq k : ℝ) (Real.log ((c_half ^ 2)⁻¹)),
              mul_div_assoc]]
  rcases exists_subseq_continuum_jointMultiChannel_osQuotient_contraction_of_seqSlab_and_osNormBound
    hN1 hΛ hδ hd hq_pos hq_lt1 Lseq Mseq heven βseq hβ_top hphys_vol mseq hmesh
    hseq_slab rext hRext Fext hFext Zext hos_ext huv_ext with
    ⟨φ, Γ, hΓ, hbd, hφ_mono, hm_pos, hlim, hdiag_props, _, hTnorm_dec⟩
  have hΓ0_eq1 : Γ none none 0 = 1 := by
    refine tendsto_nhds_unique (hlim none none 0) ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hφ_mono.tendsto_atTop.eventually hnone_ev] with j hj
    simpa only [osCorrelator, Nat.zero_mul, ← sq] using hj.2.1.symm
  have hc2_pos : 0 < c_half ^ 2 := sq_pos_of_pos hc_pos
  have hc2_le_Γ1 : c_half ^ 2 ≤ Γ none none 1 := by
    refine ge_of_tendsto (hlim none none 1) ?_
    filter_upwards [hφ_mono.tendsto_atTop.eventually hnone_ev] with j hj
    simpa only [osCorrelator, Nat.one_mul, ← sq] using hj.2.2.1
  rcases osQuotientSpectralGap_sandwich_of_anchorChannel hΓ hbd hδ hm_pos hc2_pos
    (none : Option ι) (hdiag_props none).2.1 hΓ0_eq1 hc2_le_Γ1
    (fun n Ψ => by simpa [mul_assoc, mul_comm (n : ℝ) δ] using hTnorm_dec n Ψ) with
    ⟨hnone_ne0, hnorm_none, hc2_le_op1, hop1_le_exp, hexp_lt1, hop_pow, hspec_decay,
      ⟨m_gap, hspec_lb, hspec_le_mgap, hmgap_ub, hm_lim⟩⟩
  have hub_rew : (-Real.log (c_half ^ 2)) / δ = (2 * (-Real.log c_half)) / δ := by
    rw [Real.log_pow]; push_cast; ring
  rw [hub_rew] at hmgap_ub
  exact ⟨hc_le1, φ, Γ, hΓ, hbd, hφ_mono, hlim, hΓ0_eq1, hnone_ne0, hnorm_none,
    hc2_pos, hc2_le_op1, hop1_le_exp, hexp_lt1, hop_pow, hspec_decay,
    ⟨m_gap, hm_pos, hspec_lb, hspec_le_mgap, hmgap_ub, hm_lim⟩⟩

/-- **Macroscopic-4D-Spacetime Non-Trivial Continuum `OSQuotientSpace` All-Sector Spectral-Gap and
Single-Channel Effective-Mass Sandwich**:
Immediate specialization of
`exists_subseq_nonTrivial_continuum_osQuotient_spectralGap_of_seqSlab_and_halfIntervalRatio` when
`HasCenteredGaugeInvariantSlabCovarianceDecay` holds uniformly across 4D periodic tori `L'` of
macroscopic physical temporal half-period `M' * a(β_k) ≥ D_time` and macroscopic spatial width
`L'_i * a(β_k) ≥ D_phys`. -/
theorem exists_subseq_nonTrivial_continuum_osQuotient_spectralGap_of_macroscopic4DSpacetimeSlab_and_halfIntervalRatio
    {N : ℕ} (hN : 2 ≤ N) {Λ_L δ d_blk q₀ c_half : ℝ}
    (hΛ : 0 < Λ_L) (hδ : 0 < δ) (hd : 0 < d_blk)
    (hq_pos : 0 < q₀) (hq_lt1 : q₀ < 1) (hc_pos : 0 < c_half)
    {ι : Type*} [Fintype ι]
    (Lseq : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (Lseq k μ)]
    (Mseq : ℕ → ℕ) (heven : ∀ k, Lseq k 0 = 2 * Mseq k)
    (βseq : ℕ → ℝ) (hβ_top : Tendsto βseq atTop atTop)
    (hphys_vol : ∀ μ : Fin 4,
      Tendsto (fun k => (Lseq k μ : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) atTop atTop)
    (xseq : ∀ k, Site4D (Lseq k))
    (mseq : ℕ → ℕ)
    (hmesh : Tendsto (fun k => (mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k))
      atTop (nhds δ))
    (htemp_sched : Tendsto
      (fun k => ((mseq k : ℝ) ^ 2 * βseq k) / (Mseq k : ℝ))
      atTop (nhds 0))
    (hmacro_4d_slab : ∃ D_phys D_time : ℝ, 0 < D_phys ∧ 0 < D_time ∧ ∀ᶠ k in atTop,
      ∀ (L' : Fin 4 → ℕ) [∀ μ, NeZero (L' μ)] (M' : ℕ),
        L' 0 = 2 * M' →
        D_time ≤ (M' : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) →
        (∀ i : Fin 3, D_phys ≤ (L' i.succ : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) →
        HasCenteredGaugeInvariantSlabCovarianceDecay N L' M'
          (Nat.ceil (d_blk / twoLoopLatticeSpacing N Λ_L (βseq k))) (βseq k) q₀)
    (hhalf_ratio : ∀ᶠ k in atTop,
      c_half *
        sliceConnectedCorrelator N (Lseq k) (βseq k)
          (zeroSliceCubicScalarPlaquette (xseq k)) (mseq k / 2) ≤
      sliceConnectedCorrelator N (Lseq k) (βseq k)
        (zeroSliceCubicScalarPlaquette (xseq k)) (mseq k))
    (rseq : ℕ → ι → ℕ)
    (hR_phys : ∃ R_phys : ℝ, 0 ≤ R_phys ∧ ∀ᶠ k in atTop, ∀ α : ι,
      (rseq k α : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) ≤ R_phys)
    (Fseq : ∀ k, ι → GaugeConfig N (Lseq k) → ℝ)
    (hF : ∀ k α, IsMultiTimePosWindowObservable (rseq k α) (Fseq k α))
    (Zseq : ℕ → ι → ℝ)
    (hos_bd : ∃ B_os : ℝ, 0 ≤ B_os ∧ ∀ᶠ k in atTop, ∀ α : ι,
      (Zseq k α) ^ 2 * osCorrelator N (Lseq k) (βseq k) (Fseq k α) 0 ≤ B_os)
    (huv_os : ∀ α : ι,
      Tendsto
        (fun k =>
          ((mseq k : ℝ) *
            Real.log (max 1 ((Zseq k α) ^ 2 *
              wilsonVariance N (Lseq k) (βseq k) (Fseq k α)))) /
          (Mseq k : ℝ))
        atTop (nhds 0)) :
    let aseq : ℕ → ℕ := fun k => min ((mseq k + 1) / 2) (Lseq k 0 - 1)
    let Fext : ∀ k, Option ι → GaugeConfig N (Lseq k) → ℝ := fun k o =>
      match o with
      | none => fun U => zeroSliceCubicScalarPlaquette (xseq k)
          (timeShiftConfig ((aseq k : ℕ) : ZMod (Lseq k 0)) U)
      | some α => Fseq k α
    let Zext : ℕ → Option ι → ℝ := fun k o =>
      match o with
      | none => (Real.sqrt (osCorrelator N (Lseq k) (βseq k) (Fext k none) 0))⁻¹
      | some α => Zseq k α
    c_half ≤ 1 ∧
      ∃ (φ : ℕ → ℕ) (Γ : Option ι → Option ι → ℕ → ℝ)
        (hΓ : IsJointMultiChannelOSGramFamily Γ)
        (hbd : ∀ o₁ o₂ : Option ι, ∃ B : ℝ, ∀ n : ℕ, |Γ o₁ o₂ n| ≤ B),
        StrictMono φ ∧
        (∀ (o₁ o₂ : Option ι) (n : ℕ),
          Tendsto
            (fun j =>
              (Zext (φ j) o₁ * Zext (φ j) o₂) *
                osCrossCorrelator N (Lseq (φ j)) (βseq (φ j))
                  (Fext (φ j) o₁) (Fext (φ j) o₂) (n * mseq (φ j)))
            atTop (nhds (Γ o₁ o₂ n))) ∧
        Γ none none 0 = 1 ∧
        osChannelClass hΓ none ≠ 0 ∧
        osQuotientNormSq hΓ (osChannelClass hΓ none) = 1 ∧
        0 < c_half ^ 2 ∧
        c_half ^ 2 ≤ osQuotientShiftOpNorm hΓ hbd 1 ∧
        osQuotientShiftOpNorm hΓ hbd 1 ≤ Real.exp (-δ * ((-Real.log q₀) / d_blk)) ∧
        Real.exp (-δ * ((-Real.log q₀) / d_blk)) < 1 ∧
        (∀ n : ℕ, osQuotientShiftOpNorm hΓ hbd n = (osQuotientShiftOpNorm hΓ hbd 1) ^ n) ∧
        (∀ (n : ℕ) (Ψ : OSQuotientSpace hΓ),
          osQuotientNormSq hΓ (osQuotientShift hΓ hbd n Ψ) ≤
            Real.exp (-2 * osQuotientSpectralGap hΓ hbd δ * ((n : ℝ) * δ)) *
              osQuotientNormSq hΓ Ψ) ∧
        (∃ m_gap : ℝ,
          0 < (-Real.log q₀) / d_blk ∧
          (-Real.log q₀) / d_blk ≤ osQuotientSpectralGap hΓ hbd δ ∧
          osQuotientSpectralGap hΓ hbd δ ≤ m_gap ∧
          m_gap ≤ (2 * (-Real.log c_half)) / δ ∧
          Tendsto (continuumEffectiveMass δ (Γ none none)) atTop (nhds m_gap)) := by
  rcases hmacro_4d_slab with ⟨D_phys, D_time, _, _, hmacro_ev⟩
  have hDt_ev : ∀ᶠ k in atTop,
      D_time ≤ (Mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) := by
    filter_upwards [(hphys_vol 0).eventually_ge_atTop (2 * D_time)] with k hk0
    have hL0 : (Lseq k 0 : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) =
        2 * ((Mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) := by
      rw [heven k]; push_cast; ring
    linarith
  have hDp_ev : ∀ᶠ k in atTop,
      ∀ i : Fin 3, D_phys ≤ (Lseq k i.succ : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) := by
    filter_upwards [(hphys_vol 1).eventually_ge_atTop D_phys,
      (hphys_vol 2).eventually_ge_atTop D_phys,
      (hphys_vol 3).eventually_ge_atTop D_phys] with k hk1 hk2 hk3 i
    fin_cases i <;> assumption
  have hseq_slab : ∀ᶠ k in atTop,
      HasCenteredGaugeInvariantSlabCovarianceDecay N (Lseq k) (Mseq k)
        (Nat.ceil (d_blk / twoLoopLatticeSpacing N Λ_L (βseq k))) (βseq k) q₀ := by
    filter_upwards [hmacro_ev, hDt_ev, hDp_ev] with k hkm hkDt hkDp
    exact hkm (Lseq k) (Mseq k) (heven k) hkDt hkDp
  exact exists_subseq_nonTrivial_continuum_osQuotient_spectralGap_of_seqSlab_and_halfIntervalRatio
    hN hΛ hδ hd hq_pos hq_lt1 hc_pos Lseq Mseq heven βseq hβ_top hphys_vol xseq mseq hmesh
    htemp_sched hseq_slab hhalf_ratio rseq hR_phys Fseq hF Zseq hos_bd huv_os


/-! ## Section 2: Full 48-Element Signed Octahedral (`O_h`) 12-Plaquette Clover Scalar Observable -/

/-- Spatial site-hyperplane coordinate reflection along spatial axis `k.succ ∈ {1, 2, 3}`:
maps `x ↦ Function.update x k.succ (-x k.succ)` on any 4D periodic torus `L`. -/
def spatialReflectSite {L : Fin 4 → ℕ} (k : Fin 3) (x : Site4D L) : Site4D L :=
  Function.update x k.succ (-x k.succ)

/-- Shifted spatial coordinate reflection `x ↦ Function.update x k.succ (-x k.succ - 1)` indexing
links oriented along the reflected spatial axis `k.succ`. -/
def spatialReflectShift {L : Fin 4 → ℕ} (k : Fin 3) (x : Site4D L) : Site4D L :=
  Function.update x k.succ (-x k.succ - 1)

theorem spatialReflectSite_involutive {L : Fin 4 → ℕ} (k : Fin 3) (x : Site4D L) :
    spatialReflectSite k (spatialReflectSite k x) = x := by
  ext μ
  by_cases h : μ = k.succ
  · subst h; simp [spatialReflectSite]
  · simp [spatialReflectSite, Function.update_of_ne h]

theorem spatialReflectShift_involutive {L : Fin 4 → ℕ} (k : Fin 3) (x : Site4D L) :
    spatialReflectShift k (spatialReflectShift k x) = x := by
  ext μ
  by_cases h : μ = k.succ
  · subst h
    simp only [spatialReflectShift, Function.update_self]
    ring
  · simp [spatialReflectShift, Function.update_of_ne h]

/-- Partner link of `e : Link4D L` under spatial coordinate reflection along axis `k.succ`. -/
def spatialReflectPartnerLink {L : Fin 4 → ℕ} (k : Fin 3) (e : Link4D L) : Link4D L :=
  if e.2 = k.succ then (spatialReflectShift k e.1, k.succ) else (spatialReflectSite k e.1, e.2)

theorem spatialReflectPartnerLink_snd {L : Fin 4 → ℕ} (k : Fin 3) (e : Link4D L) :
    (spatialReflectPartnerLink k e).2 = e.2 := by
  unfold spatialReflectPartnerLink
  split_ifs with h <;> simp [h]

theorem spatialReflectPartnerLink_involutive {L : Fin 4 → ℕ} (k : Fin 3) (e : Link4D L) :
    spatialReflectPartnerLink k (spatialReflectPartnerLink k e) = e := by
  rcases e with ⟨x, μ⟩
  by_cases h : μ = k.succ
  · subst h; simp [spatialReflectPartnerLink, spatialReflectShift_involutive]
  · simp [spatialReflectPartnerLink, h, spatialReflectSite_involutive]

/-- Spatial coordinate reflection along axis `k.succ ∈ {1, 2, 3}` on 4D `SU(N)` gauge
configurations: reverses and inverts links along `k.succ` (`(x, k.succ) ↦ U(-x_k - 1, k.succ)⁻¹`)
and reflects transverse links (`(x, μ) ↦ U(-x_k, μ)` for `μ ≠ k.succ`). -/
def spatialReflectConfig {N : ℕ} {L : Fin 4 → ℕ} (k : Fin 3)
    (U : GaugeConfig N L) : GaugeConfig N L :=
  fun e =>
    if e.2 = k.succ then
      (U (spatialReflectPartnerLink k e))⁻¹
    else
      U (spatialReflectPartnerLink k e)

theorem spatialReflectConfig_involutive {N : ℕ} {L : Fin 4 → ℕ} (k : Fin 3)
    (U : GaugeConfig N L) :
    spatialReflectConfig k (spatialReflectConfig k U) = U := by
  funext e
  unfold spatialReflectConfig
  by_cases h : e.2 = k.succ
  · have hp : (spatialReflectPartnerLink k e).2 = k.succ := by
      rw [spatialReflectPartnerLink_snd, h]
    simp only [h, hp, ↓reduceIte, spatialReflectPartnerLink_involutive, inv_inv]
  · have hp : (spatialReflectPartnerLink k e).2 ≠ k.succ := by
      rw [spatialReflectPartnerLink_snd]; exact h
    simp only [h, hp, ↓reduceIte, spatialReflectPartnerLink_involutive]

theorem measurable_spatialReflectConfig {N : ℕ} {L : Fin 4 → ℕ} (k : Fin 3) :
    Measurable (spatialReflectConfig (N := N) (L := L) k) := by
  refine Measurable.of_eval fun e => ?_
  unfold spatialReflectConfig
  by_cases h : e.2 = k.succ
  · simp only [h, ↓reduceIte]
    exact (measurable_pi_apply (spatialReflectPartnerLink k e)).inv
  · simp only [h, ↓reduceIte]
    exact measurable_pi_apply (spatialReflectPartnerLink k e)

noncomputable def spatialReflectMeasurableEquiv (N : ℕ) (L : Fin 4 → ℕ) (k : Fin 3) :
    GaugeConfig N L ≃ᵐ GaugeConfig N L where
  toFun := spatialReflectConfig k
  invFun := spatialReflectConfig k
  left_inv := spatialReflectConfig_involutive k
  right_inv := spatialReflectConfig_involutive k
  measurable_toFun := measurable_spatialReflectConfig k
  measurable_invFun := measurable_spatialReflectConfig k

theorem measurePreserving_spatialReflectConfig (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (k : Fin 3) :
    MeasurePreserving (spatialReflectMeasurableEquiv N L k)
      (configHaar N L) (configHaar N L) := by
  let permEquiv : Link4D L ≃ Link4D L :=
    { toFun := spatialReflectPartnerLink k
      invFun := spatialReflectPartnerLink k
      left_inv := spatialReflectPartnerLink_involutive k
      right_inv := spatialReflectPartnerLink_involutive k }
  have hmp_perm : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : Link4D L => SUN N) permEquiv)
      (configHaar N L) (configHaar N L) :=
    measurePreserving_piCongrLeft (fun _ : Link4D L => sunHaar N) permEquiv
  have hmp_inv : MeasurePreserving
      (fun (U : GaugeConfig N L) (e : Link4D L) => if e.2 = k.succ then (U e)⁻¹ else U e)
      (configHaar N L) (configHaar N L) := by
    unfold configHaar
    refine measurePreserving_pi
      (μ := fun _ : Link4D L => sunHaar N)
      (ν := fun _ : Link4D L => sunHaar N)
      (f := fun (e : Link4D L) (g : SUN N) => if e.2 = k.succ then g⁻¹ else g) fun e => ?_
    by_cases h : e.2 = k.succ
    · simp only [h, ↓reduceIte]; exact Measure.measurePreserving_inv (sunHaar N)
    · simp only [h, ↓reduceIte]; exact MeasurePreserving.id (sunHaar N)
  have hcomp : (spatialReflectMeasurableEquiv N L k : GaugeConfig N L → GaugeConfig N L) =
      (fun (U : GaugeConfig N L) (e : Link4D L) => if e.2 = k.succ then (U e)⁻¹ else U e) ∘
        (MeasurableEquiv.piCongrLeft (fun _ : Link4D L => SUN N) permEquiv) := by
    funext U e
    simp [spatialReflectMeasurableEquiv, spatialReflectConfig, MeasurableEquiv.coe_piCongrLeft,
      Equiv.piCongrLeft_apply, permEquiv]
  simpa only [hcomp] using hmp_inv.comp hmp_perm

/-- Partner oriented plaquette under spatial coordinate reflection along axis `k.succ`. -/
def spatialReflectPlaquette {L : Fin 4 → ℕ} (k : Fin 3) (p : Plaquette4D L) : Plaquette4D L :=
  if p.1.2.1 = k.succ ∨ p.1.2.2 = k.succ then
    ⟨(spatialReflectShift k p.1.1, p.1.2.1, p.1.2.2), p.2⟩
  else
    ⟨(spatialReflectSite k p.1.1, p.1.2.1, p.1.2.2), p.2⟩

theorem spatialReflectPlaquette_involutive {L : Fin 4 → ℕ} (k : Fin 3) (p : Plaquette4D L) :
    spatialReflectPlaquette k (spatialReflectPlaquette k p) = p := by
  rcases p with ⟨⟨x, μ, ν⟩, hlt⟩
  by_cases h : μ = k.succ ∨ ν = k.succ
  · simp [spatialReflectPlaquette, h, spatialReflectShift_involutive]
  · simp [spatialReflectPlaquette, h, spatialReflectSite_involutive]

theorem plaquetteHolonomy_spatialReflectConfig_re_trace {N : ℕ} {L : Fin 4 → ℕ}
    (k : Fin 3) (U : GaugeConfig N L) (p : Plaquette4D L) :
    ((plaquetteHolonomy (spatialReflectConfig k U) p).1.trace).re =
      ((plaquetteHolonomy U (spatialReflectPlaquette k p)).1.trace).re := by
  have hconj_inv : ∀ (g W : SUN N), (((g⁻¹ * W⁻¹ * g).1).trace).re = (W.1.trace).re := by
    intro g W
    have htr : ((g⁻¹ * W⁻¹ * g).1).trace = (W⁻¹).1.trace := by
      change ((g⁻¹).1 * (W⁻¹).1 * g.1).trace = _
      rw [Matrix.trace_mul_cycle]
      have h1 : g.1 * (g⁻¹).1 = 1 := by change (g * g⁻¹).1 = 1; rw [mul_inv_cancel]; rfl
      rw [h1, Matrix.one_mul]
    rw [htr, coe_inv_sun, Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]
  rcases p with ⟨⟨x, μ, ν⟩, hlt⟩
  by_cases hμ : μ = k.succ
  · subst hμ
    have hν : ν ≠ k.succ := ne_of_gt hlt
    let y : Site4D L := spatialReflectShift k x
    have hy1 : spatialReflectSite k (shiftSite x k.succ) = y := by
      ext τ
      by_cases hτ : τ = k.succ
      · subst hτ
        simp only [spatialReflectSite, shiftSite, spatialReflectShift, Function.update_self, y]
        ring
      · simp [spatialReflectSite, shiftSite, spatialReflectShift, Function.update_of_ne hτ, y]
    have hy2 : spatialReflectShift k (shiftSite x ν) = shiftSite y ν := by
      ext τ
      by_cases hτk : τ = k.succ
      · subst hτk
        simp [spatialReflectShift, shiftSite, Function.update_of_ne (Ne.symm hν), y]
      · by_cases hτν : τ = ν
        · subst hτν
          simp [spatialReflectShift, shiftSite, Function.update_of_ne hν, y]
        · simp [spatialReflectShift, shiftSite, Function.update_of_ne hτk,
            Function.update_of_ne hτν, y]
    have hy3 : spatialReflectSite k x = shiftSite y k.succ := by
      ext τ
      by_cases hτ : τ = k.succ
      · subst hτ
        simp only [spatialReflectSite, shiftSite, spatialReflectShift, Function.update_self, y]
        ring
      · simp [spatialReflectSite, shiftSite, spatialReflectShift, Function.update_of_ne hτ, y]
    have hhol : plaquetteHolonomy (spatialReflectConfig k U) ⟨(x, k.succ, ν), hlt⟩ =
        (U (y, k.succ))⁻¹ * (plaquetteHolonomy U ⟨(y, k.succ, ν), hlt⟩)⁻¹ * U (y, k.succ) := by
      unfold plaquetteHolonomy spatialReflectConfig spatialReflectPartnerLink
      dsimp only
      simp only [↓reduceIte, hν, hy1, hy2, hy3]
      dsimp only [y]
      group
    have href : spatialReflectPlaquette k ⟨(x, k.succ, ν), hlt⟩ = ⟨(y, k.succ, ν), hlt⟩ := by
      simp [spatialReflectPlaquette, y]
    rw [hhol, href, hconj_inv]
  · by_cases hν : ν = k.succ
    · subst hν
      have hμ' : μ ≠ k.succ := ne_of_lt hlt
      let y : Site4D L := spatialReflectShift k x
      have hy1 : spatialReflectSite k (shiftSite x k.succ) = y := by
        ext τ
        by_cases hτ : τ = k.succ
        · subst hτ
          simp only [spatialReflectSite, shiftSite, spatialReflectShift, Function.update_self, y]
          ring
        · simp [spatialReflectSite, shiftSite, spatialReflectShift, Function.update_of_ne hτ, y]
      have hy2 : spatialReflectShift k (shiftSite x μ) = shiftSite y μ := by
        ext τ
        by_cases hτk : τ = k.succ
        · subst hτk
          simp [spatialReflectShift, shiftSite, Function.update_of_ne (Ne.symm hμ'), y]
        · by_cases hτμ : τ = μ
          · subst hτμ
            simp [spatialReflectShift, shiftSite, Function.update_of_ne hμ', y]
          · simp [spatialReflectShift, shiftSite, Function.update_of_ne hτk,
              Function.update_of_ne hτμ, y]
      have hy3 : spatialReflectSite k x = shiftSite y k.succ := by
        ext τ
        by_cases hτ : τ = k.succ
        · subst hτ
          simp only [spatialReflectSite, shiftSite, spatialReflectShift, Function.update_self, y]
          ring
        · simp [spatialReflectSite, shiftSite, spatialReflectShift, Function.update_of_ne hτ, y]
      have hhol : plaquetteHolonomy (spatialReflectConfig k U) ⟨(x, μ, k.succ), hlt⟩ =
          (U (y, k.succ))⁻¹ * (plaquetteHolonomy U ⟨(y, μ, k.succ), hlt⟩)⁻¹ * U (y, k.succ) := by
        unfold plaquetteHolonomy spatialReflectConfig spatialReflectPartnerLink
        dsimp only
        simp only [hμ', ↓reduceIte, hy1, hy2, hy3, inv_inv]
        dsimp only [y]
        group
      have href : spatialReflectPlaquette k ⟨(x, μ, k.succ), hlt⟩ = ⟨(y, μ, k.succ), hlt⟩ := by
        simp [spatialReflectPlaquette, y]
      rw [hhol, href, hconj_inv]
    · have hsμ : spatialReflectSite k (shiftSite x μ) = shiftSite (spatialReflectSite k x) μ := by
        ext τ
        by_cases hτk : τ = k.succ
        · subst hτk; simp [spatialReflectSite, shiftSite, Function.update_of_ne (Ne.symm hμ)]
        · by_cases hτμ : τ = μ
          · subst hτμ; simp [spatialReflectSite, shiftSite, Function.update_of_ne hμ]
          · simp [spatialReflectSite, shiftSite, Function.update_of_ne hτk,
              Function.update_of_ne hτμ]
      have hsν : spatialReflectSite k (shiftSite x ν) = shiftSite (spatialReflectSite k x) ν := by
        ext τ
        by_cases hτk : τ = k.succ
        · subst hτk; simp [spatialReflectSite, shiftSite, Function.update_of_ne (Ne.symm hν)]
        · by_cases hτν : τ = ν
          · subst hτν; simp [spatialReflectSite, shiftSite, Function.update_of_ne hν]
          · simp [spatialReflectSite, shiftSite, Function.update_of_ne hτk,
              Function.update_of_ne hτν]
      have hhol : plaquetteHolonomy (spatialReflectConfig k U) ⟨(x, μ, ν), hlt⟩ =
          plaquetteHolonomy U (spatialReflectPlaquette k ⟨(x, μ, ν), hlt⟩) := by
        unfold plaquetteHolonomy spatialReflectConfig spatialReflectPartnerLink
          spatialReflectPlaquette
        dsimp only
        simp only [hμ, hν, or_self, ↓reduceIte, hsμ, hsν]
      rw [hhol]

theorem wilsonAction_spatialReflectConfig {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (k : Fin 3) (β : ℝ) (U : GaugeConfig N L) :
    wilsonAction β (spatialReflectConfig k U) = wilsonAction β U := by
  unfold wilsonAction
  apply congrArg (β * ·)
  simp_rw [plaquetteHolonomy_spatialReflectConfig_re_trace]
  let ePlaq : Plaquette4D L ≃ Plaquette4D L :=
    { toFun := spatialReflectPlaquette k
      invFun := spatialReflectPlaquette k
      left_inv := spatialReflectPlaquette_involutive k
      right_inv := spatialReflectPlaquette_involutive k }
  exact Fintype.sum_equiv ePlaq _ _ (fun _ => rfl)

theorem wilsonExpectation_spatialReflectConfig {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (k : Fin 3) (β : ℝ) (f : GaugeConfig N L → ℝ) :
    wilsonExpectation N L β (fun U => f (spatialReflectConfig k U)) =
      wilsonExpectation N L β f := by
  have hmp := measurePreserving_spatialReflectConfig N L k
  unfold wilsonExpectation
  congr 1
  calc
    ∫ U, f (spatialReflectConfig k U) * boltzmannWeight β U ∂(configHaar N L)
        = ∫ U, f (spatialReflectConfig k U) *
            boltzmannWeight β (spatialReflectConfig k U) ∂(configHaar N L) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
          dsimp only; unfold boltzmannWeight; rw [wilsonAction_spatialReflectConfig]
    _ = ∫ U, f (spatialReflectMeasurableEquiv N L k U) *
            boltzmannWeight β (spatialReflectMeasurableEquiv N L k U) ∂(configHaar N L) := rfl
    _ = ∫ U, f U * boltzmannWeight β U ∂(configHaar N L) :=
          hmp.integral_comp' (fun U => f U * boltzmannWeight β U)

theorem timeShiftConfig_spatialReflectConfig {N : ℕ} {L : Fin 4 → ℕ}
    (k : Fin 3) (τ : ZMod (L 0)) (U : GaugeConfig N L) :
    timeShiftConfig τ (spatialReflectConfig k U) =
      spatialReflectConfig k (timeShiftConfig τ U) := by
  have hk0 : k.succ ≠ (0 : Fin 4) := Fin.succ_ne_zero k
  funext ⟨x, μ⟩
  rw [timeShiftConfig_apply]
  unfold spatialReflectConfig spatialReflectPartnerLink
  by_cases hμ : μ = k.succ
  · simp only [hμ, ↓reduceIte, timeShiftConfig_apply]
    apply congrArg (fun z => (U (z, k.succ))⁻¹)
    ext ρ
    unfold spatialReflectShift timeShiftSite
    by_cases hρ0 : ρ = 0
    · subst hρ0; simp [Function.update_of_ne hk0.symm]
    · by_cases hρk : ρ = k.succ
      · subst hρk; simp [hk0]
      · simp [Function.update_of_ne hρ0, Function.update_of_ne hρk]
  · simp only [hμ, ↓reduceIte, timeShiftConfig_apply]
    apply congrArg (fun z => U (z, μ))
    ext ρ
    unfold spatialReflectSite timeShiftSite
    by_cases hρ0 : ρ = 0
    · subst hρ0; simp [Function.update_of_ne hk0.symm]
    · by_cases hρk : ρ = k.succ
      · subst hρk; simp [hk0]
      · simp [Function.update_of_ne hρ0, Function.update_of_ne hρk]

/-- **Explicit Counterexample Showing `zeroSliceCubicScalarPlaquette` Breaks Spatial Coordinate
Reflection (`O_h \ S₃`)**:
Because `zeroSliceCubicScalarPlaquette x` averages only the `3` positive-quadrant plaquettes rooted
at `x`, reflecting spatial axis `1` (`k = 0`) shifts the reflected `(1, 2)` plaquette base vertex
to `(-x_1 - 1, x_2, x_3)`. Consequently, at the reflection-fixed origin `0 : Site4D L`
(`spatialReflectSite 0 0 = 0`), there exists an explicit `SU(N)` configuration `U` (`N ≥ 2`,
`3 ≤ L 1`, `2 ≤ L 2`) on which
`zeroSliceCubicScalarPlaquette 0 (spatialReflectConfig 0 U) ≠
  zeroSliceCubicScalarPlaquette (spatialReflectSite 0 0) U`. -/
theorem exists_zeroSliceCubicScalarPlaquette_spatialReflectConfig_ne
    {N : ℕ} (hN : 2 ≤ N) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hL1 : 3 ≤ L 1) :
    spatialReflectSite 0 (0 : Site4D L) = 0 ∧
      ∃ U : GaugeConfig N L,
        zeroSliceCubicScalarPlaquette 0 (spatialReflectConfig 0 U) ≠
          zeroSliceCubicScalarPlaquette (spatialReflectSite 0 0) U := by
  have : NeZero N := ⟨by omega⟩
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNr : (N : ℝ) ≠ 0 := ne_of_gt hNr_pos
  have horig : spatialReflectSite 0 (0 : Site4D L) = 0 := by
    ext ρ
    by_cases h : ρ = (0 : Fin 3).succ
    · subst h; simp [spatialReflectSite]
    · simp [spatialReflectSite]
  refine ⟨horig, ?_⟩
  let z0 : Site4D L := 0
  let e₀ : Link4D L := (shiftSite z0 1, 2)
  let U : GaugeConfig N L := fun e => if e = e₀ then centerPhase N 1 else 1
  use U
  rw [horig]
  have hupd0 : Function.update (0 : Site4D L) 0 0 = z0 := by
    ext ρ; by_cases h : ρ = 0 <;> simp [h, z0]
  have h1_ne_0 : (1 : ZMod (L 1)) ≠ 0 := by
    intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hv
    omega
  have hneg1_ne_1 : (-1 : ZMod (L 1)) ≠ 1 := by
    intro h
    have h2 : (2 : ZMod (L 1)) = 0 := by
      have := congrArg (· + (1 : ZMod (L 1))) h
      have h11 : (1 : ZMod (L 1)) + 1 = 2 := by ring
      have hn1 : (-1 : ZMod (L 1)) + 1 = 0 := by ring
      rw [hn1, h11] at this
      exact this.symm
    have hv := congrArg ZMod.val h2
    have hv2 : ((2 : ℕ) : ZMod (L 1)).val = 2 := ZMod.val_natCast_of_lt (by omega)
    rw [ZMod.val_zero] at hv
    exact absurd (hv2.symm.trans hv) (by omega)
  -- On `spatialReflectConfig 0 U`, every link of all 3 positive-quadrant plaquettes at `0` is `1`
  have hrefl_link_one : ∀ (y : Site4D L) (ρ : Fin 4),
      (y 1 = 0 ∨ y 1 = 1) → spatialReflectConfig 0 U (y, ρ) = 1 := by
    intro y ρ hy1
    unfold spatialReflectConfig spatialReflectPartnerLink
    have hk_eq : (0 : Fin 3).succ = (1 : Fin 4) := rfl
    rw [hk_eq]
    by_cases hρ : ρ = 1
    · simp only [hρ, ↓reduceIte]
      have hne : (spatialReflectShift 0 y, (1 : Fin 4)) ≠ e₀ := by
        intro hc
        exact absurd (congrArg Prod.snd hc) (by decide : (1 : Fin 4) ≠ 2)
      simp [U, hne]
    · simp only [hρ, ↓reduceIte]
      have hne : (spatialReflectSite 0 y, ρ) ≠ e₀ := by
        intro hc
        have hc1 := congrArg (fun e : Link4D L => e.1 1) hc
        dsimp [spatialReflectSite, e₀, shiftSite, z0] at hc1
        simp only [Function.update_self, zero_add] at hc1
        rcases hy1 with h0 | h1
        · rw [h0, neg_zero] at hc1; exact h1_ne_0 hc1.symm
        · rw [h1] at hc1; exact hneg1_ne_1 hc1
      simp [U, hne]
  have hLHS : zeroSliceCubicScalarPlaquette 0 (spatialReflectConfig 0 U) = 1 := by
    unfold zeroSliceCubicScalarPlaquette
    have hq1 : ∀ q : { q : Fin 3 × Fin 3 // q.1 < q.2 },
        (plaquetteHolonomy (spatialReflectConfig 0 U)
          (zeroSliceSpatialPlanePlaquette 0 q)).1.trace.re = (N : ℝ) := by
      rintro ⟨⟨a, b⟩, hab⟩
      have hhol : plaquetteHolonomy (spatialReflectConfig 0 U)
          (zeroSliceSpatialPlanePlaquette 0 ⟨(a, b), hab⟩) = 1 := by
        unfold zeroSliceSpatialPlanePlaquette plaquetteHolonomy
        dsimp only
        rw [hupd0]
        have hz0_1 : z0 1 = 0 ∨ z0 1 = 1 := Or.inl rfl
        have hsh_1 : ∀ μ : Fin 4, (shiftSite z0 μ) 1 = 0 ∨ (shiftSite z0 μ) 1 = 1 := by
          intro μ
          by_cases hμ : μ = 1
          · subst hμ; right; simp [shiftSite, z0]
          · left; simp [shiftSite, Function.update_of_ne (Ne.symm hμ), z0]
        rw [hrefl_link_one z0 a.succ hz0_1,
          hrefl_link_one (shiftSite z0 a.succ) b.succ (hsh_1 a.succ),
          hrefl_link_one (shiftSite z0 b.succ) a.succ (hsh_1 b.succ),
          hrefl_link_one z0 b.succ hz0_1]
        group
      rw [hhol]
      change ((1 : Matrix (Fin N) (Fin N) ℂ).trace).re = (N : ℝ)
      simp [Matrix.trace_one]
    simp_rw [hq1]
    have hcard : Fintype.card { q : Fin 3 × Fin 3 // q.1 < q.2 } = 3 := by decide
    simp [Finset.sum_const, Finset.card_univ, hcard, hNr]
  -- On `U`, `P_{12}(0)` picks up `centerPhase N 1` while `P_{13}(0)` and `P_{23}(0)` equal `1`
  have hre_lt1 : (centerScalar N 1).re < 1 := by
    by_contra hge
    have hnorm := norm_centerScalar N 1
    have hle1 : (centerScalar N 1).re ≤ 1 :=
      le_trans (Complex.re_le_norm _) (le_of_eq hnorm)
    have heq1 : (centerScalar N 1).re = 1 := le_antisymm hle1 (not_lt.mp hge)
    have hsq : (centerScalar N 1).re ^ 2 + (centerScalar N 1).im ^ 2 = 1 := by
      have hns : Complex.normSq (centerScalar N 1) = 1 := by
        rw [Complex.normSq_eq_norm_sq, hnorm, one_pow]
      rwa [Complex.normSq_apply, ← sq, ← sq] at hns
    have him : (centerScalar N 1).im = 0 :=
      sq_eq_zero_iff.mp (by rw [heq1] at hsq; linarith)
    have hc1 : centerScalar N 1 = 1 := Complex.ext heq1 (by simp [him])
    unfold centerScalar at hc1
    rw [Complex.exp_eq_one_iff] at hc1
    rcases hc1 with ⟨m, hm⟩
    have hval : ((1 : ZMod N).val : ℂ) = (1 : ℂ) := by
      have hv : ((1 : ℕ) : ZMod N).val = 1 := ZMod.val_natCast_of_lt (by omega : 1 < N)
      simpa using congrArg (Nat.cast (R := ℂ)) hv
    rw [hval] at hm
    have hN_neC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2piI_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have hmul : (2 * (Real.pi : ℂ) * Complex.I) =
        (m : ℂ) * (N : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      have h1 : (2 * (Real.pi : ℂ) * Complex.I * 1 / (N : ℂ)) * (N : ℂ) =
          ((m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) * (N : ℂ) :=
        congrArg (· * (N : ℂ)) hm
      rw [div_mul_cancel₀ _ hN_neC] at h1
      linear_combination h1
    have h1_eq : (1 : ℂ) = (m : ℂ) * (N : ℂ) :=
      mul_right_cancel₀ h2piI_ne (by simpa using hmul)
    have h1_int : (1 : ℤ) = m * (N : ℤ) := by exact_mod_cast h1_eq
    have hle : (N : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one ⟨m, by linarith⟩
    omega
  have hRHS_lt1 : zeroSliceCubicScalarPlaquette 0 U < 1 := by
    unfold zeroSliceCubicScalarPlaquette
    rw [div_lt_one (by positivity : (0 : ℝ) < 3 * (N : ℝ))]
    let q12 : { q : Fin 3 × Fin 3 // q.1 < q.2 } := ⟨(0, 1), by decide⟩
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ q12)]
    have hq12 : (plaquetteHolonomy U (zeroSliceSpatialPlanePlaquette 0 q12)).1.trace.re < (N : ℝ) := by
      unfold zeroSliceSpatialPlanePlaquette plaquetteHolonomy
      dsimp only [q12]
      rw [hupd0]
      have hne0 : (z0, (1 : Fin 4)) ≠ e₀ := by
        intro hc; have hd := congrArg Prod.snd hc; exact absurd hd (by decide : (1 : Fin 4) ≠ 2)
      have hne2 : (shiftSite z0 2, (1 : Fin 4)) ≠ e₀ := by
        intro hc; have hd := congrArg Prod.snd hc; exact absurd hd (by decide : (1 : Fin 4) ≠ 2)
      have hne3 : (z0, (2 : Fin 4)) ≠ e₀ := by
        intro hc
        have hc1 := congrArg (fun e : Link4D L => e.1 1) hc
        dsimp [e₀, shiftSite, z0] at hc1
        simp only [Function.update_self, zero_add] at hc1
        exact h1_ne_0 hc1.symm
      have heq1 : (shiftSite z0 1, (2 : Fin 4)) = e₀ := rfl
      change (U (z0, 1) * U (shiftSite z0 1, 2) * (U (shiftSite z0 2, 1))⁻¹ *
        (U (z0, 2))⁻¹).1.trace.re < (N : ℝ)
      simp only [U, hne0, heq1, hne2, hne3, ↓reduceIte, one_mul, inv_one, mul_one]
      unfold centerPhase
      change ((centerScalar N 1 • (1 : Matrix (Fin N) (Fin N) ℂ)).trace).re < (N : ℝ)
      rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, Complex.mul_re]
      have himN : ((N : ℂ)).im = 0 := Complex.natCast_im N
      have hreN : ((N : ℂ)).re = (N : ℝ) := Complex.natCast_re N
      rw [himN, hreN, mul_zero, sub_zero]
      nlinarith
    have hrest : ∑ q ∈ (Finset.univ : Finset { q : Fin 3 × Fin 3 // q.1 < q.2 }).erase q12,
        (plaquetteHolonomy U (zeroSliceSpatialPlanePlaquette 0 q)).1.trace.re ≤ 2 * (N : ℝ) := by
      calc
        ∑ q ∈ (Finset.univ : Finset { q : Fin 3 × Fin 3 // q.1 < q.2 }).erase q12,
            (plaquetteHolonomy U (zeroSliceSpatialPlanePlaquette 0 q)).1.trace.re
            ≤ ∑ _q ∈ (Finset.univ : Finset { q : Fin 3 × Fin 3 // q.1 < q.2 }).erase q12,
                (N : ℝ) := by
              refine Finset.sum_le_sum fun q _ => ?_
              have habs := abs_re_trace_le_dim_of_mem_unitaryGroup
                ((Matrix.mem_specialUnitaryGroup_iff.mp
                  (plaquetteHolonomy U (zeroSliceSpatialPlanePlaquette 0 q)).2).1)
              exact (abs_le.mp habs).2
        _ = (((Finset.univ : Finset { q : Fin 3 × Fin 3 // q.1 < q.2 }).erase q12).card : ℝ) *
              (N : ℝ) := by simp
        _ = 2 * (N : ℝ) := by
              have hc : ((Finset.univ : Finset { q : Fin 3 × Fin 3 // q.1 < q.2 }).erase q12).card =
                  2 := by decide
              rw [hc]; norm_num
    linarith
  rw [hLHS]
  exact ne_of_gt hRHS_lt1

/-- Index type of the `3 × 2 × 2 = 12` spatial clover plaquettes sharing vertex `(0, x_1, x_2, x_3)`
across all three spatial coordinate planes `{(1, 2), (1, 3), (2, 3)}` and all four planar quadrants. -/
abbrev CloverIdx : Type := { q : Fin 3 × Fin 3 // q.1 < q.2 } × Bool × Bool

theorem card_cloverIdx : Fintype.card CloverIdx = 12 := by decide

/-- Shifts site `y : Site4D L` backward by `-1` along coordinate `μ` when `b = true`. -/
def unshiftSiteIf {L : Fin 4 → ℕ} (y : Site4D L) (μ : Fin 4) (b : Bool) : Site4D L :=
  if b then Function.update y μ (y μ - 1) else y

/-- Oriented spatial clover plaquette indexed by `c = (q, b₁, b₂) : CloverIdx` sharing vertex
`(0, x_1, x_2, x_3)` in the `x_0 = 0` Euclidean time slice. -/
def zeroSliceCloverPlaquette {L : Fin 4 → ℕ} (x : Site4D L) (c : CloverIdx) : Plaquette4D L :=
  let μ := c.1.1.1.succ
  let ν := c.1.1.2.succ
  let base := unshiftSiteIf (unshiftSiteIf (Function.update x 0 0) μ c.2.1) ν c.2.2
  ⟨(base, (μ, ν)), Fin.succ_lt_succ_iff.mpr c.1.2⟩

/-- **Full Signed-Octahedral (`O_h`) Zero-Slice 12-Plaquette Spatial Clover Scalar Observable**:
Normalized real trace averaged equally across all `3 × 4 = 12` spatial plaquettes sharing vertex
`(0, x_1, x_2, x_3)` (four quadrant plaquettes in each of the three spatial planes
`{(1, 2), (1, 3), (2, 3)}`). Invariant under local `SU(N)` gauge transformations, OS temporal
reflection, all `3! = 6` spatial axis permutations `S₃`, all `2³ = 8` spatial coordinate
reflections `(ℤ/2ℤ)³`, and hence all `6 × 8 = 48` elements of the full signed cubic/octahedral
point group `O_h` on spatially isotropic 4D tori. -/
noncomputable def zeroSliceOctahedralScalarPlaquette {N : ℕ} {L : Fin 4 → ℕ}
    (x : Site4D L) (U : GaugeConfig N L) : ℝ :=
  (∑ c : CloverIdx,
    (plaquetteHolonomy U (zeroSliceCloverPlaquette x c)).1.trace.re) / (12 * (N : ℝ))

theorem continuous_zeroSliceOctahedralScalarPlaquette {N : ℕ} {L : Fin 4 → ℕ} (x : Site4D L) :
    Continuous (zeroSliceOctahedralScalarPlaquette (N := N) x) := by
  unfold zeroSliceOctahedralScalarPlaquette
  refine (continuous_finsetSum _ fun c _ => ?_).div_const _
  exact Complex.continuous_re.comp
    ((continuous_plaquetteHolonomy _).subtype_val.matrix_trace)

theorem zeroSliceOctahedralScalarPlaquette_gaugeTransform {N : ℕ} {L : Fin 4 → ℕ}
    (x : Site4D L) (g : Site4D L → SUN N) (U : GaugeConfig N L) :
    zeroSliceOctahedralScalarPlaquette x (gaugeTransform g U) =
      zeroSliceOctahedralScalarPlaquette x U := by
  unfold zeroSliceOctahedralScalarPlaquette
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [trace_plaquetteHolonomy_gaugeTransform]

theorem isZeroSliceSpatialObservable_zeroSliceOctahedralScalarPlaquette {N : ℕ} {L : Fin 4 → ℕ}
    (x : Site4D L) :
    IsZeroSliceSpatialObservable (zeroSliceOctahedralScalarPlaquette (N := N) x) := by
  intro U₁ U₂ heq
  unfold zeroSliceOctahedralScalarPlaquette
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  unfold zeroSliceCloverPlaquette plaquetteHolonomy
  dsimp only
  have hμ : c.1.1.1.succ ≠ (0 : Fin 4) := Fin.succ_ne_zero _
  have hν : c.1.1.2.succ ≠ (0 : Fin 4) := Fin.succ_ne_zero _
  let base := unshiftSiteIf (unshiftSiteIf (Function.update x 0 0) c.1.1.1.succ c.2.1)
    c.1.1.2.succ c.2.2
  have hbase0 : base 0 = 0 := by
    dsimp only [base, unshiftSiteIf]
    cases c.2.2 <;> cases c.2.1 <;>
      simp [Function.update_of_ne hμ.symm, Function.update_of_ne hν.symm]
  have h1 : U₁ (base, c.1.1.1.succ) = U₂ (base, c.1.1.1.succ) := heq _ hμ hbase0
  have h2 : U₁ (shiftSite base c.1.1.1.succ, c.1.1.2.succ) =
      U₂ (shiftSite base c.1.1.1.succ, c.1.1.2.succ) :=
    heq _ hν (by simp [shiftSite, Function.update_of_ne hμ.symm, hbase0])
  have h3 : U₁ (shiftSite base c.1.1.2.succ, c.1.1.1.succ) =
      U₂ (shiftSite base c.1.1.2.succ, c.1.1.1.succ) :=
    heq _ hμ (by simp [shiftSite, Function.update_of_ne hν.symm, hbase0])
  have h4 : U₁ (base, c.1.1.2.succ) = U₂ (base, c.1.1.2.succ) := heq _ hν hbase0
  change (U₁ (base, c.1.1.1.succ) * U₁ (shiftSite base c.1.1.1.succ, c.1.1.2.succ) *
      (U₁ (shiftSite base c.1.1.2.succ, c.1.1.1.succ))⁻¹ *
      (U₁ (base, c.1.1.2.succ))⁻¹).1.trace.re = _
  rw [h1, h2, h3, h4]

/-- Involution on `CloverIdx` induced by reflecting spatial axis `k.succ ∈ {1, 2, 3}`: flips the
quadrant bit along `k` whenever `k` is one of the two spanning axes of the clover plane. -/
def reflectCloverIdx (k : Fin 3) (c : CloverIdx) : CloverIdx :=
  (c.1,
    if c.1.1.1 = k then !c.2.1 else c.2.1,
    if c.1.1.2 = k then !c.2.2 else c.2.2)

theorem reflectCloverIdx_involutive (k : Fin 3) (c : CloverIdx) :
    reflectCloverIdx k (reflectCloverIdx k c) = c := by
  rcases c with ⟨q, b₁, b₂⟩
  unfold reflectCloverIdx
  dsimp only
  ext1
  · rfl
  · ext1
    · by_cases h1 : q.1.1 = k <;> simp [h1]
    · by_cases h2 : q.1.2 = k <;> simp [h2]

/-- **Exact `(ℤ/2ℤ)³` Spatial Coordinate-Reflection Covariance of
`zeroSliceOctahedralScalarPlaquette`**:
On **every** 4D periodic torus `L` (including spatially anisotropic tori), reflecting any spatial
coordinate `k.succ ∈ {1, 2, 3}` via `spatialReflectConfig k` maps
`zeroSliceOctahedralScalarPlaquette x` identically to
`zeroSliceOctahedralScalarPlaquette (spatialReflectSite k x)`. -/
theorem zeroSliceOctahedralScalarPlaquette_spatialReflectConfig {N : ℕ} {L : Fin 4 → ℕ}
    (k : Fin 3) (x : Site4D L) (U : GaugeConfig N L) :
    zeroSliceOctahedralScalarPlaquette x (spatialReflectConfig k U) =
      zeroSliceOctahedralScalarPlaquette (spatialReflectSite k x) U := by
  unfold zeroSliceOctahedralScalarPlaquette
  apply congrArg (· / (12 * (N : ℝ)))
  have hplaq : ∀ c : CloverIdx,
      spatialReflectPlaquette k (zeroSliceCloverPlaquette x c) =
        zeroSliceCloverPlaquette (spatialReflectSite k x) (reflectCloverIdx k c) := by
    rintro ⟨⟨⟨i, j⟩, hij⟩, b₁, b₂⟩
    have hij_ne : i.succ ≠ j.succ := ne_of_lt (Fin.succ_lt_succ_iff.mpr hij)
    have hk0 : k.succ ≠ (0 : Fin 4) := Fin.succ_ne_zero k
    by_cases hki : i = k
    · subst hki
      have hkj : j ≠ i := ne_of_gt hij
      unfold spatialReflectPlaquette zeroSliceCloverPlaquette reflectCloverIdx
      simp only [true_or, ↓reduceIte, hkj]
      ext1
      refine Prod.ext ?_ rfl
      ext ρ
      unfold spatialReflectShift spatialReflectSite unshiftSiteIf
      by_cases hρ0 : ρ = 0
      · subst hρ0
        cases b₂ <;> cases b₁ <;>
          simp [Function.update_of_ne hk0.symm,
            Function.update_of_ne (Fin.succ_ne_zero j).symm]
      · by_cases hρi : ρ = i.succ
        · subst hρi
          cases b₂ <;> cases b₁ <;> simp [Function.update_of_ne hij_ne]
        · by_cases hρj : ρ = j.succ
          · subst hρj
            cases b₂ <;> cases b₁ <;> simp [Function.update_of_ne hij_ne.symm]
          · cases b₂ <;> cases b₁ <;>
              simp [Function.update_of_ne hρi, Function.update_of_ne hρj,
                Function.update_of_ne hρ0]
    · by_cases hkj : j = k
      · subst hkj
        unfold spatialReflectPlaquette zeroSliceCloverPlaquette reflectCloverIdx
        simp only [or_true, ↓reduceIte, hki]
        ext1
        refine Prod.ext ?_ rfl
        ext ρ
        unfold spatialReflectShift spatialReflectSite unshiftSiteIf
        by_cases hρ0 : ρ = 0
        · subst hρ0
          cases b₂ <;> cases b₁ <;>
            simp [Function.update_of_ne (Fin.succ_ne_zero i).symm,
              Function.update_of_ne hk0.symm]
        · by_cases hρj : ρ = j.succ
          · subst hρj
            cases b₂ <;> cases b₁ <;> simp [Function.update_of_ne hij_ne.symm]
          · by_cases hρi : ρ = i.succ
            · subst hρi
              cases b₂ <;> cases b₁ <;> simp [Function.update_of_ne hij_ne]
            · cases b₂ <;> cases b₁ <;>
                simp [Function.update_of_ne hρi, Function.update_of_ne hρj,
                  Function.update_of_ne hρ0]
      · have hki_s : i.succ ≠ k.succ := fun h => hki (Fin.succ_inj.mp h)
        have hkj_s : j.succ ≠ k.succ := fun h => hkj (Fin.succ_inj.mp h)
        unfold spatialReflectPlaquette zeroSliceCloverPlaquette reflectCloverIdx
        simp only [hki_s, hkj_s, or_self, ↓reduceIte, hki, hkj]
        ext1
        refine Prod.ext ?_ rfl
        ext ρ
        unfold spatialReflectSite unshiftSiteIf
        by_cases hρ0 : ρ = 0
        · subst hρ0
          cases b₂ <;> cases b₁ <;>
            simp [Function.update_of_ne (Fin.succ_ne_zero i).symm,
              Function.update_of_ne (Fin.succ_ne_zero j).symm,
              Function.update_of_ne hk0.symm]
        · by_cases hρk : ρ = k.succ
          · subst hρk
            cases b₂ <;> cases b₁ <;>
              simp [Function.update_of_ne hki_s.symm, Function.update_of_ne hkj_s.symm]
          · by_cases hρi : ρ = i.succ
            · subst hρi
              cases b₂ <;> cases b₁ <;>
                simp [Function.update_of_ne hij_ne, Function.update_of_ne hρk]
            · by_cases hρj : ρ = j.succ
              · subst hρj
                cases b₂ <;> cases b₁ <;>
                  simp [Function.update_of_ne hρk, Function.update_of_ne hρi]
              · cases b₂ <;> cases b₁ <;>
                  simp [Function.update_of_ne hρk, Function.update_of_ne hρi,
                    Function.update_of_ne hρj, Function.update_of_ne hρ0]
  have hterm : ∀ c : CloverIdx,
      (plaquetteHolonomy (spatialReflectConfig k U) (zeroSliceCloverPlaquette x c)).1.trace.re =
        (plaquetteHolonomy U
          (zeroSliceCloverPlaquette (spatialReflectSite k x)
            (reflectCloverIdx k c))).1.trace.re := by
    intro c
    rw [plaquetteHolonomy_spatialReflectConfig_re_trace, hplaq c]
  simp_rw [hterm]
  let eClover : CloverIdx ≃ CloverIdx :=
    { toFun := reflectCloverIdx k
      invFun := reflectCloverIdx k
      left_inv := reflectCloverIdx_involutive k
      right_inv := reflectCloverIdx_involutive k }
  exact Fintype.sum_equiv eClover _ _ (fun _ => rfl)

/-- **Spatial Coordinate-Reflection Invariance of the Connected Correlator of
`zeroSliceOctahedralScalarPlaquette`**:
On every 4D periodic torus `L`, reflecting any spatial axis `k.succ ∈ {1, 2, 3}` preserves the
connected two-point correlator at every coupling `β ∈ ℝ` and Euclidean time lag `τ : ℕ`. -/
theorem sliceConnectedCorrelator_zeroSliceOctahedralScalarPlaquette_spatialReflect {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (k : Fin 3) (β : ℝ) (x : Site4D L) (τ : ℕ) :
    sliceConnectedCorrelator N L β
        (zeroSliceOctahedralScalarPlaquette (spatialReflectSite k x)) τ =
      sliceConnectedCorrelator N L β (zeroSliceOctahedralScalarPlaquette x) τ := by
  have hmean :
      wilsonExpectation N L β (zeroSliceOctahedralScalarPlaquette (spatialReflectSite k x)) =
        wilsonExpectation N L β (zeroSliceOctahedralScalarPlaquette x) := by
    have hfn : zeroSliceOctahedralScalarPlaquette (N := N) (spatialReflectSite k x) =
        fun U => zeroSliceOctahedralScalarPlaquette x (spatialReflectConfig k U) := by
      funext U; exact (zeroSliceOctahedralScalarPlaquette_spatialReflectConfig k x U).symm
    rw [hfn, wilsonExpectation_spatialReflectConfig]
  unfold sliceConnectedCorrelator
  rw [hmean, ← wilsonExpectation_spatialReflectConfig k β]
  apply congrArg (wilsonExpectation N L β)
  funext U
  rw [timeShiftConfig_spatialReflectConfig k (τ : ZMod (L 0)) U,
    zeroSliceOctahedralScalarPlaquette_spatialReflectConfig,
    zeroSliceOctahedralScalarPlaquette_spatialReflectConfig,
    spatialReflectSite_involutive]

/-- Equivalence on oriented coordinate pairs `{ q : Fin k × Fin k // q.1 < q.2 }` induced by a
coordinate permutation `σ : Equiv.Perm (Fin k)`. -/
def permOrientedAxes {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    { q : Fin k × Fin k // q.1 < q.2 } ≃ { q : Fin k × Fin k // q.1 < q.2 } where
  toFun q :=
    ⟨(min (σ q.1.1) (σ q.1.2), max (σ q.1.1) (σ q.1.2)),
      min_lt_max.mpr (σ.injective.ne (ne_of_lt q.2))⟩
  invFun q' :=
    ⟨(min (σ.symm q'.1.1) (σ.symm q'.1.2), max (σ.symm q'.1.1) (σ.symm q'.1.2)),
      min_lt_max.mpr (σ.symm.injective.ne (ne_of_lt q'.2))⟩
  left_inv q := by
    rcases q with ⟨⟨a, b⟩, hab⟩
    ext1
    dsimp only
    rcases lt_trichotomy (σ a) (σ b) with hlt | heq | hgt
    · rw [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt),
        σ.symm_apply_apply, σ.symm_apply_apply,
        min_eq_left (le_of_lt hab), max_eq_right (le_of_lt hab)]
    · exact absurd (σ.injective heq) (ne_of_lt hab)
    · rw [min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt),
        σ.symm_apply_apply, σ.symm_apply_apply,
        min_eq_right (le_of_lt hab), max_eq_left (le_of_lt hab)]
  right_inv q' := by
    rcases q' with ⟨⟨a, b⟩, hab⟩
    ext1
    dsimp only
    rcases lt_trichotomy (σ.symm a) (σ.symm b) with hlt | heq | hgt
    · rw [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt),
        σ.apply_symm_apply, σ.apply_symm_apply,
        min_eq_left (le_of_lt hab), max_eq_right (le_of_lt hab)]
    · exact absurd (σ.symm.injective heq) (ne_of_lt hab)
    · rw [min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt),
        σ.apply_symm_apply, σ.apply_symm_apply,
        min_eq_right (le_of_lt hab), max_eq_left (le_of_lt hab)]

/-- Permutation action on `CloverIdx` induced by `π : Equiv.Perm (Fin 3)`, swapping the two planar
quadrant bits `(b₁, b₂)` whenever `π` reverses the relative order of the two spanning spatial axes. -/
def permCloverIdx (π : Equiv.Perm (Fin 3)) : CloverIdx ≃ CloverIdx where
  toFun c :=
    if π c.1.1.1 < π c.1.1.2 then
      (permOrientedAxes π c.1, c.2.1, c.2.2)
    else
      (permOrientedAxes π c.1, c.2.2, c.2.1)
  invFun c' :=
    if π.symm c'.1.1.1 < π.symm c'.1.1.2 then
      ((permOrientedAxes π).symm c'.1, c'.2.1, c'.2.2)
    else
      ((permOrientedAxes π).symm c'.1, c'.2.2, c'.2.1)
  left_inv c := by
    rcases c with ⟨⟨⟨a, b⟩, hab⟩, b₁, b₂⟩
    dsimp only
    rcases lt_trichotomy (π a) (π b) with hlt | heq | hgt
    · simp only [hlt, ↓reduceIte]
      have h1 : (permOrientedAxes π ⟨(a, b), hab⟩).1.1 = π a := by
        dsimp [permOrientedAxes]; exact min_eq_left (le_of_lt hlt)
      have h2 : (permOrientedAxes π ⟨(a, b), hab⟩).1.2 = π b := by
        dsimp [permOrientedAxes]; exact max_eq_right (le_of_lt hlt)
      rw [h1, h2, π.symm_apply_apply, π.symm_apply_apply]
      simp only [hab, ↓reduceIte]
      refine Prod.ext ?_ rfl
      ext1
      dsimp [permOrientedAxes]
      rw [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt),
        π.symm_apply_apply, π.symm_apply_apply,
        min_eq_left (le_of_lt hab), max_eq_right (le_of_lt hab)]
    · exact absurd (π.injective heq) (ne_of_lt hab)
    · have hnot : ¬ (π a < π b) := not_lt.mpr (le_of_lt hgt)
      simp only [hnot, ↓reduceIte]
      have h1 : (permOrientedAxes π ⟨(a, b), hab⟩).1.1 = π b := by
        dsimp [permOrientedAxes]; exact min_eq_right (le_of_lt hgt)
      have h2 : (permOrientedAxes π ⟨(a, b), hab⟩).1.2 = π a := by
        dsimp [permOrientedAxes]; exact max_eq_left (le_of_lt hgt)
      rw [h1, h2, π.symm_apply_apply, π.symm_apply_apply]
      have hnotba : ¬ (b < a) := not_lt.mpr (le_of_lt hab)
      simp only [hnotba, ↓reduceIte]
      refine Prod.ext ?_ rfl
      ext1
      dsimp [permOrientedAxes]
      rw [min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt),
        π.symm_apply_apply, π.symm_apply_apply,
        min_eq_right (le_of_lt hab), max_eq_left (le_of_lt hab)]
  right_inv c' := by
    rcases c' with ⟨⟨⟨a, b⟩, hab⟩, b₁, b₂⟩
    dsimp only
    rcases lt_trichotomy (π.symm a) (π.symm b) with hlt | heq | hgt
    · simp only [hlt, ↓reduceIte]
      have h1 : ((permOrientedAxes π).symm ⟨(a, b), hab⟩).1.1 = π.symm a := by
        dsimp [permOrientedAxes]; exact min_eq_left (le_of_lt hlt)
      have h2 : ((permOrientedAxes π).symm ⟨(a, b), hab⟩).1.2 = π.symm b := by
        dsimp [permOrientedAxes]; exact max_eq_right (le_of_lt hlt)
      rw [h1, h2, π.apply_symm_apply, π.apply_symm_apply]
      simp only [hab, ↓reduceIte]
      refine Prod.ext ?_ rfl
      ext1
      dsimp [permOrientedAxes]
      rw [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt),
        π.apply_symm_apply, π.apply_symm_apply,
        min_eq_left (le_of_lt hab), max_eq_right (le_of_lt hab)]
    · exact absurd (π.symm.injective heq) (ne_of_lt hab)
    · have hnot : ¬ (π.symm a < π.symm b) := not_lt.mpr (le_of_lt hgt)
      simp only [hnot, ↓reduceIte]
      have h1 : ((permOrientedAxes π).symm ⟨(a, b), hab⟩).1.1 = π.symm b := by
        dsimp [permOrientedAxes]; exact min_eq_right (le_of_lt hgt)
      have h2 : ((permOrientedAxes π).symm ⟨(a, b), hab⟩).1.2 = π.symm a := by
        dsimp [permOrientedAxes]; exact max_eq_left (le_of_lt hgt)
      rw [h1, h2, π.apply_symm_apply, π.apply_symm_apply]
      have hnotba : ¬ (b < a) := not_lt.mpr (le_of_lt hab)
      simp only [hnotba, ↓reduceIte]
      refine Prod.ext ?_ rfl
      ext1
      dsimp [permOrientedAxes]
      rw [min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt),
        π.apply_symm_apply, π.apply_symm_apply,
        min_eq_right (le_of_lt hab), max_eq_left (le_of_lt hab)]

theorem unshiftSiteIf_comm {L : Fin 4 → ℕ} (y : Site4D L) {μ ν : Fin 4} (hμν : μ ≠ ν)
    (b₁ b₂ : Bool) :
    unshiftSiteIf (unshiftSiteIf y μ b₁) ν b₂ =
      unshiftSiteIf (unshiftSiteIf y ν b₂) μ b₁ := by
  ext ρ
  unfold unshiftSiteIf
  by_cases hρμ : ρ = μ
  · subst hρμ
    cases b₁ <;> cases b₂ <;> simp [Function.update_of_ne hμν]
  · by_cases hρν : ρ = ν
    · subst hρν
      cases b₁ <;> cases b₂ <;> simp [Function.update_of_ne hμν.symm]
    · cases b₁ <;> cases b₂ <;> simp [Function.update_of_ne hρμ, Function.update_of_ne hρν]

/-- **Exact 3D Spatial Axis-Permutation Covariance (`S₃`) of
`zeroSliceOctahedralScalarPlaquette`**:
For every `π : Equiv.Perm (Fin 3)`, pulling back a configuration by `pullSpatialPerm N π L` maps
`zeroSliceOctahedralScalarPlaquette x` identically to
`zeroSliceOctahedralScalarPlaquette (spatialPermSiteEquiv π L x)`. -/
theorem zeroSliceOctahedralScalarPlaquette_pullSpatialPerm {N : ℕ}
    (π : Equiv.Perm (Fin 3)) {L : Fin 4 → ℕ} (x : Site4D L)
    (U' : GaugeConfig N (spatialPermDim π L)) :
    zeroSliceOctahedralScalarPlaquette x (pullSpatialPerm N π L U') =
      zeroSliceOctahedralScalarPlaquette (spatialPermSiteEquiv π L x) U' := by
  have hp_apply : ∀ (z : Site4D L) (μ : Fin 4),
      pullSpatialPerm N π L U' (z, μ) =
        U' (spatialPermSiteEquiv π L z, spatialAxisPerm π μ) := by
    intro z μ
    simp only [pullSpatialPerm, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply,
      Equiv.symm_symm, spatialPermLinkEquiv, Equiv.prodCongr_apply, Prod.map_apply, eqRec_eq_cast,
      cast_eq]
  have hs_shift : ∀ (z : Site4D L) (μ : Fin 4),
      spatialPermSiteEquiv π L (shiftSite z μ) =
        shiftSite (spatialPermSiteEquiv π L z) (spatialAxisPerm π μ) := by
    intro z μ
    ext ρ
    change (shiftSite z μ) ((spatialAxisPerm π).symm ρ) = _
    unfold shiftSite
    by_cases h : (spatialAxisPerm π).symm ρ = μ
    · subst h
      rw [Equiv.apply_symm_apply, Function.update_self, Function.update_self]
      rfl
    · have h' : ρ ≠ spatialAxisPerm π μ := fun heq =>
        h ((Equiv.symm_apply_eq (spatialAxisPerm π)).mpr heq)
      rw [Function.update_of_ne h, Function.update_of_ne h']
      rfl
  have hs_unshift : ∀ (z : Site4D L) (μ : Fin 4) (b : Bool),
      spatialPermSiteEquiv π L (unshiftSiteIf z μ b) =
        unshiftSiteIf (spatialPermSiteEquiv π L z) (spatialAxisPerm π μ) b := by
    intro z μ b
    cases b
    · rfl
    · ext ρ
      change (Function.update z μ (z μ - 1)) ((spatialAxisPerm π).symm ρ) = _
      unfold unshiftSiteIf
      simp only [↓reduceIte]
      by_cases h : (spatialAxisPerm π).symm ρ = μ
      · subst h
        rw [Equiv.apply_symm_apply, Function.update_self, Function.update_self]
        rfl
      · have h' : ρ ≠ spatialAxisPerm π μ := fun heq =>
          h ((Equiv.symm_apply_eq (spatialAxisPerm π)).mpr heq)
        rw [Function.update_of_ne h, Function.update_of_ne h']
        rfl
  have hs_upd0 : spatialPermSiteEquiv π L (Function.update x 0 0) =
      Function.update (spatialPermSiteEquiv π L x) 0 0 := by
    ext ρ
    change (Function.update x 0 0) ((spatialAxisPerm π).symm ρ) = _
    refine Fin.cases ?_ (fun i => ?_) ρ
    · rw [Function.update_self]
      exact Function.update_self 0 0 x
    · have hne : (spatialAxisPerm π).symm i.succ ≠ 0 := Fin.succ_ne_zero (π.symm i)
      rw [Function.update_of_ne hne, Function.update_of_ne (Fin.succ_ne_zero _)]
      rfl
  have hinv_re : ∀ W : SUN N, (W⁻¹).1.trace.re = W.1.trace.re := fun W => by
    rw [coe_inv_sun, Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]
  unfold zeroSliceOctahedralScalarPlaquette
  apply congrArg (· / (12 * (N : ℝ)))
  have hterm : ∀ c : CloverIdx,
      (plaquetteHolonomy (pullSpatialPerm N π L U') (zeroSliceCloverPlaquette x c)).1.trace.re =
        (plaquetteHolonomy U'
          (zeroSliceCloverPlaquette (spatialPermSiteEquiv π L x)
            (permCloverIdx π c))).1.trace.re := by
    rintro ⟨⟨⟨i, j⟩, hij⟩, b₁, b₂⟩
    rcases lt_trichotomy (π i) (π j) with hlt | heq | hgt
    · have hhol :
          plaquetteHolonomy (pullSpatialPerm N π L U')
              (zeroSliceCloverPlaquette x (⟨(i, j), hij⟩, b₁, b₂)) =
            plaquetteHolonomy U'
              (zeroSliceCloverPlaquette (spatialPermSiteEquiv π L x)
                (permCloverIdx π (⟨(i, j), hij⟩, b₁, b₂))) := by
        unfold zeroSliceCloverPlaquette plaquetteHolonomy
        simp only [permCloverIdx, Equiv.coe_fn_mk, hlt, ↓reduceIte]
        rw [hp_apply, hp_apply, hp_apply, hp_apply, hs_shift, hs_shift,
          hs_unshift, hs_unshift, hs_upd0]
        have h1 : ((permOrientedAxes π ⟨(i, j), hij⟩).1.1).succ = (π i).succ :=
          congrArg Fin.succ (min_eq_left (le_of_lt hlt))
        have h2 : ((permOrientedAxes π ⟨(i, j), hij⟩).1.2).succ = (π j).succ :=
          congrArg Fin.succ (max_eq_right (le_of_lt hlt))
        change U' (unshiftSiteIf (unshiftSiteIf (Function.update (spatialPermSiteEquiv π L x) 0 0)
            (π i).succ b₁) (π j).succ b₂, (π i).succ) * _ * _ * _ = _
        rw [h1, h2]
        rfl
      rw [hhol]
    · exact absurd (π.injective heq) (ne_of_lt hij)
    · have hnot : ¬ (π i < π j) := not_lt.mpr (le_of_lt hgt)
      have hhol :
          plaquetteHolonomy (pullSpatialPerm N π L U')
              (zeroSliceCloverPlaquette x (⟨(i, j), hij⟩, b₁, b₂)) =
            (plaquetteHolonomy U'
              (zeroSliceCloverPlaquette (spatialPermSiteEquiv π L x)
                (permCloverIdx π (⟨(i, j), hij⟩, b₁, b₂))))⁻¹ := by
        unfold zeroSliceCloverPlaquette plaquetteHolonomy
        simp only [permCloverIdx, Equiv.coe_fn_mk, hnot, ↓reduceIte]
        rw [hp_apply, hp_apply, hp_apply, hp_apply, hs_shift, hs_shift,
          hs_unshift, hs_unshift, hs_upd0]
        have h1 : ((permOrientedAxes π ⟨(i, j), hij⟩).1.1).succ = (π j).succ :=
          congrArg Fin.succ (min_eq_right (le_of_lt hgt))
        have h2 : ((permOrientedAxes π ⟨(i, j), hij⟩).1.2).succ = (π i).succ :=
          congrArg Fin.succ (max_eq_left (le_of_lt hgt))
        have hne_pij : (π i).succ ≠ (π j).succ :=
          fun h => ne_of_gt hgt (Fin.succ_inj.mp h)
        have hcomm := unshiftSiteIf_comm
          (Function.update (spatialPermSiteEquiv π L x) 0 0) hne_pij b₁ b₂
        change U' (unshiftSiteIf (unshiftSiteIf (Function.update (spatialPermSiteEquiv π L x) 0 0)
            (π i).succ b₁) (π j).succ b₂, (π i).succ) *
          U' (shiftSite (unshiftSiteIf (unshiftSiteIf
            (Function.update (spatialPermSiteEquiv π L x) 0 0) (π i).succ b₁) (π j).succ b₂)
            (π i).succ, (π j).succ) *
          (U' (shiftSite (unshiftSiteIf (unshiftSiteIf
            (Function.update (spatialPermSiteEquiv π L x) 0 0) (π i).succ b₁) (π j).succ b₂)
            (π j).succ, (π i).succ))⁻¹ *
          (U' (unshiftSiteIf (unshiftSiteIf (Function.update (spatialPermSiteEquiv π L x) 0 0)
            (π i).succ b₁) (π j).succ b₂, (π j).succ))⁻¹ = _
        rw [hcomm, h1, h2]
        group
      rw [hhol, hinv_re]
  simp_rw [hterm]
  exact Fintype.sum_equiv (permCloverIdx π) _ _ (fun _ => rfl)

/-- **3D Spatial Axis-Permutation Invariance (`S₃`) of the Connected Correlator of
`zeroSliceOctahedralScalarPlaquette`**:
At every coupling `β ∈ ℝ` and Euclidean time lag `τ : ℕ`, permuting the spatial axes `{1, 2, 3}`
by any `π : Equiv.Perm (Fin 3)` preserves the connected two-point correlator of
`zeroSliceOctahedralScalarPlaquette`. -/
theorem sliceConnectedCorrelator_zeroSliceOctahedralScalarPlaquette_spatialPerm {N : ℕ}
    (π : Equiv.Perm (Fin 3)) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (x : Site4D L) (τ : ℕ) :
    sliceConnectedCorrelator N L β (zeroSliceOctahedralScalarPlaquette x) τ =
      sliceConnectedCorrelator N (spatialPermDim π L) β
        (zeroSliceOctahedralScalarPlaquette (spatialPermSiteEquiv π L x)) τ := by
  have hp_apply : ∀ (U' : GaugeConfig N (spatialPermDim π L)) (z : Site4D L) (μ : Fin 4),
      pullSpatialPerm N π L U' (z, μ) =
        U' (spatialPermSiteEquiv π L z, spatialAxisPerm π μ) := by
    intro U' z μ
    simp only [pullSpatialPerm, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply,
      Equiv.symm_symm, spatialPermLinkEquiv, Equiv.prodCongr_apply, Prod.map_apply, eqRec_eq_cast,
      cast_eq]
  have hs_shift : ∀ (z : Site4D L) (μ : Fin 4),
      spatialPermSiteEquiv π L (shiftSite z μ) =
        shiftSite (spatialPermSiteEquiv π L z) (spatialAxisPerm π μ) := by
    intro z μ
    ext ρ
    change (shiftSite z μ) ((spatialAxisPerm π).symm ρ) = _
    unfold shiftSite
    by_cases h : (spatialAxisPerm π).symm ρ = μ
    · subst h; rw [Equiv.apply_symm_apply, Function.update_self, Function.update_self]; rfl
    · have h' : ρ ≠ spatialAxisPerm π μ := fun heq =>
        h ((Equiv.symm_apply_eq (spatialAxisPerm π)).mpr heq)
      rw [Function.update_of_ne h, Function.update_of_ne h']; rfl
  let ePlaq : Plaquette4D L ≃ Plaquette4D (spatialPermDim π L) :=
    { toFun := fun p =>
        let q' := permOrientedAxes (spatialAxisPerm π) ⟨p.1.2, p.2⟩
        ⟨(spatialPermSiteEquiv π L p.1.1, q'.1), q'.2⟩
      invFun := fun p' =>
        let q := (permOrientedAxes (spatialAxisPerm π)).symm ⟨p'.1.2, p'.2⟩
        ⟨((spatialPermSiteEquiv π L).symm p'.1.1, q.1), q.2⟩
      left_inv := fun p => by
        rcases p with ⟨⟨z, pair⟩, h⟩
        ext1
        simp only [Prod.mk.injEq, Equiv.symm_apply_apply, true_and]
        exact congrArg Subtype.val ((permOrientedAxes (spatialAxisPerm π)).left_inv ⟨pair, h⟩)
      right_inv := fun p' => by
        rcases p' with ⟨⟨z', pair'⟩, h'⟩
        ext1
        simp only [Prod.mk.injEq, Equiv.apply_symm_apply, true_and]
        exact congrArg Subtype.val ((permOrientedAxes (spatialAxisPerm π)).right_inv ⟨pair', h'⟩) }
  have hact : ∀ U' : GaugeConfig N (spatialPermDim π L),
      wilsonAction β (pullSpatialPerm N π L U') = wilsonAction β U' := by
    intro U'
    have hinv_re : ∀ W : SUN N, (W⁻¹).1.trace.re = W.1.trace.re := fun W => by
      rw [coe_inv_sun, Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]
    unfold wilsonAction
    apply congrArg (β * ·)
    have htr : ∀ p : Plaquette4D L,
        (plaquetteHolonomy (pullSpatialPerm N π L U') p).1.trace.re =
          (plaquetteHolonomy U' (ePlaq p)).1.trace.re := by
      rintro ⟨⟨z, ⟨μ, ν⟩⟩, hμν⟩
      rcases lt_trichotomy (spatialAxisPerm π μ) (spatialAxisPerm π ν) with hlt | heq | hgt
      · have hhol : plaquetteHolonomy (pullSpatialPerm N π L U') ⟨(z, (μ, ν)), hμν⟩ =
            plaquetteHolonomy U' (ePlaq ⟨(z, (μ, ν)), hμν⟩) := by
          unfold plaquetteHolonomy
          rw [hp_apply, hp_apply, hp_apply, hp_apply, hs_shift, hs_shift]
          have hp1 : (ePlaq ⟨(z, (μ, ν)), hμν⟩).1.1 = spatialPermSiteEquiv π L z := rfl
          have hp2 : (ePlaq ⟨(z, (μ, ν)), hμν⟩).1.2.1 = spatialAxisPerm π μ :=
            min_eq_left (le_of_lt hlt)
          have hp3 : (ePlaq ⟨(z, (μ, ν)), hμν⟩).1.2.2 = spatialAxisPerm π ν :=
            max_eq_right (le_of_lt hlt)
          rw [hp1, hp2, hp3]
        rw [hhol]
      · exact absurd ((spatialAxisPerm π).injective heq) (ne_of_lt hμν)
      · have hhol : plaquetteHolonomy (pullSpatialPerm N π L U') ⟨(z, (μ, ν)), hμν⟩ =
            (plaquetteHolonomy U' (ePlaq ⟨(z, (μ, ν)), hμν⟩))⁻¹ := by
          unfold plaquetteHolonomy
          rw [hp_apply, hp_apply, hp_apply, hp_apply, hs_shift, hs_shift]
          have hp1 : (ePlaq ⟨(z, (μ, ν)), hμν⟩).1.1 = spatialPermSiteEquiv π L z := rfl
          have hp2 : (ePlaq ⟨(z, (μ, ν)), hμν⟩).1.2.1 = spatialAxisPerm π ν :=
            min_eq_right (le_of_lt hgt)
          have hp3 : (ePlaq ⟨(z, (μ, ν)), hμν⟩).1.2.2 = spatialAxisPerm π μ :=
            max_eq_left (le_of_lt hgt)
          rw [hp1, hp2, hp3]
          group
        rw [hhol, hinv_re]
    simp_rw [htr]
    exact Fintype.sum_equiv ePlaq _ _ (fun _ => rfl)
  have hexp_perm : ∀ f : GaugeConfig N L → ℝ,
      wilsonExpectation N L β f =
        wilsonExpectation N (spatialPermDim π L) β (fun U' => f (pullSpatialPerm N π L U')) := by
    intro f
    have hmp : MeasurePreserving (pullSpatialPerm N π L)
        (configHaar N (spatialPermDim π L)) (configHaar N L) :=
      measurePreserving_piCongrLeft (fun _ : Link4D L => sunHaar N)
        (spatialPermLinkEquiv π L).symm
    have hZ : partitionFunction N L β = partitionFunction N (spatialPermDim π L) β := by
      unfold partitionFunction
      rw [← hmp.integral_comp' (boltzmannWeight β)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun U' => ?_)
      dsimp only; unfold boltzmannWeight; rw [hact U']
    unfold wilsonExpectation
    rw [hZ, ← hmp.integral_comp' (fun U => f U * boltzmannWeight β U)]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun U' => ?_)
    dsimp only; unfold boltzmannWeight; rw [hact U']
  have hshift : ∀ U' : GaugeConfig N (spatialPermDim π L),
      timeShiftConfig (τ : ZMod (L 0)) (pullSpatialPerm N π L U') =
        pullSpatialPerm N π L (timeShiftConfig (τ : ZMod (spatialPermDim π L 0)) U') := by
    intro U'
    funext ⟨y, μ⟩
    rw [timeShiftConfig_apply, hp_apply, hp_apply, timeShiftConfig_apply]
    apply congrArg (fun z => U' (z, spatialAxisPerm π μ))
    ext ρ
    change (timeShiftSite (τ : ZMod (L 0)) y) ((spatialAxisPerm π).symm ρ) = _
    unfold timeShiftSite
    refine Fin.cases ?_ (fun i => ?_) ρ
    · rw [Function.update_self]
      exact Function.update_self 0 (y 0 + (τ : ZMod (L 0))) y
    · have hne : (spatialAxisPerm π).symm i.succ ≠ 0 := Fin.succ_ne_zero (π.symm i)
      rw [Function.update_of_ne hne, Function.update_of_ne (Fin.succ_ne_zero _)]
      rfl
  have hmean :
      wilsonExpectation N L β (zeroSliceOctahedralScalarPlaquette x) =
        wilsonExpectation N (spatialPermDim π L) β
          (zeroSliceOctahedralScalarPlaquette (spatialPermSiteEquiv π L x)) := by
    rw [hexp_perm]
    have hfn : (fun U' => zeroSliceOctahedralScalarPlaquette x (pullSpatialPerm N π L U')) =
        zeroSliceOctahedralScalarPlaquette (spatialPermSiteEquiv π L x) := by
      funext U'; exact zeroSliceOctahedralScalarPlaquette_pullSpatialPerm π x U'
    rw [hfn]
  unfold sliceConnectedCorrelator
  rw [hexp_perm, hmean]
  apply congrArg (wilsonExpectation N (spatialPermDim π L) β)
  funext U'
  rw [hshift U', zeroSliceOctahedralScalarPlaquette_pullSpatialPerm π x U',
    zeroSliceOctahedralScalarPlaquette_pullSpatialPerm π x _]

/-- Spatially isotropic 4D torus tuple `(L₀, L_s, L_s, L_s)`, reducing definitionally on `0` and
`i.succ`. -/
abbrev spIsoTorus (L₀ L_s : ℕ) : Fin 4 → ℕ
  | ⟨0, _⟩ => L₀
  | ⟨_ + 1, _⟩ => L_s

instance instNeZeroSpIsoTorus {L₀ L_s : ℕ} [h0 : NeZero L₀] [hs : NeZero L_s] (μ : Fin 4) :
    NeZero (spIsoTorus L₀ L_s μ) := by
  rcases μ with ⟨m, hm⟩
  cases m with
  | zero => exact h0
  | succ k => exact hs

/-- The full 48-element 3D signed cubic/octahedral point group `O_h ≅ S₃ ⋊ (ℤ/2ℤ)³`, represented
as pairs `(perm, sign)` equipped with the semidirect-product group law
`(π₁, ε₁) * (π₂, ε₂) = (π₁ * π₂, fun k => bne (ε₁ (π₂ k)) (ε₂ k))`. -/
@[ext]
structure OctahedralGroup48 where
  perm : Equiv.Perm (Fin 3)
  sign : Fin 3 → Bool
  deriving DecidableEq

/-- Canonical bijection with `Equiv.Perm (Fin 3) × (Fin 3 → Bool)` (`6 × 8 = 48` elements). -/
def octahedralGroup48EquivProd : OctahedralGroup48 ≃ Equiv.Perm (Fin 3) × (Fin 3 → Bool) where
  toFun g := (g.perm, g.sign)
  invFun p := ⟨p.1, p.2⟩
  left_inv g := by cases g; rfl
  right_inv p := by cases p; rfl

instance instFintypeOctahedralGroup48 : Fintype OctahedralGroup48 :=
  Fintype.ofEquiv (Equiv.Perm (Fin 3) × (Fin 3 → Bool)) octahedralGroup48EquivProd.symm

theorem card_octahedralGroup48 : Fintype.card OctahedralGroup48 = 48 := by
  rw [Fintype.card_congr octahedralGroup48EquivProd]
  decide

/-- Exact semidirect-product group structure `O_h ≅ S₃ ⋊ (ℤ/2ℤ)³` on `OctahedralGroup48`. -/
instance instGroupOctahedralGroup48 : Group OctahedralGroup48 where
  mul g h := ⟨g.perm * h.perm, fun k => bne (g.sign (h.perm k)) (h.sign k)⟩
  one := ⟨1, fun _ => false⟩
  inv g := ⟨g.perm⁻¹, fun k => g.sign (g.perm.symm k)⟩
  mul_assoc a b c := by
    refine OctahedralGroup48.ext (mul_assoc a.perm b.perm c.perm) (funext fun k => ?_)
    change bne (bne (a.sign (b.perm (c.perm k))) (b.sign (c.perm k))) (c.sign k) =
      bne (a.sign (b.perm (c.perm k))) (bne (b.sign (c.perm k)) (c.sign k))
    cases a.sign (b.perm (c.perm k)) <;> cases b.sign (c.perm k) <;> cases c.sign k <;> rfl
  one_mul a := by
    refine OctahedralGroup48.ext (one_mul a.perm) (funext fun k => ?_)
    change bne false (a.sign k) = a.sign k
    cases a.sign k <;> rfl
  mul_one a := by
    refine OctahedralGroup48.ext (mul_one a.perm) (funext fun k => ?_)
    change bne (a.sign k) false = a.sign k
    cases a.sign k <;> rfl
  inv_mul_cancel a := by
    refine OctahedralGroup48.ext (inv_mul_cancel a.perm) (funext fun k => ?_)
    change bne (a.sign (a.perm.symm (a.perm k))) (a.sign k) = false
    rw [a.perm.symm_apply_apply]
    cases a.sign k <;> rfl

/-- Spatial axis permutation action on `Site4D (spIsoTorus L₀ L_s)` (cast-free, reducing by `rfl`
on `0` and `i.succ`). -/
def spIsoPermSite {L₀ L_s : ℕ} (π : Equiv.Perm (Fin 3))
    (x : Site4D (spIsoTorus L₀ L_s)) : Site4D (spIsoTorus L₀ L_s)
  | ⟨0, _⟩ => x 0
  | ⟨k + 1, hk⟩ => x (π.symm ⟨k, Nat.lt_of_succ_lt_succ hk⟩).succ

@[simp]
theorem spIsoPermSite_zero {L₀ L_s : ℕ} (π : Equiv.Perm (Fin 3))
    (x : Site4D (spIsoTorus L₀ L_s)) :
    spIsoPermSite π x 0 = x 0 := rfl

@[simp]
theorem spIsoPermSite_succ {L₀ L_s : ℕ} (π : Equiv.Perm (Fin 3))
    (x : Site4D (spIsoTorus L₀ L_s)) (i : Fin 3) :
    spIsoPermSite π x i.succ = x (π.symm i).succ := rfl

/-- Spatial axis permutation action on `GaugeConfig N (spIsoTorus L₀ L_s)` (cast-free). -/
def spIsoPullPerm (N : ℕ) {L₀ L_s : ℕ} (π : Equiv.Perm (Fin 3))
    (U : GaugeConfig N (spIsoTorus L₀ L_s)) : GaugeConfig N (spIsoTorus L₀ L_s) :=
  fun e => U (spIsoPermSite π e.1, spatialAxisPerm π e.2)

/-- Iterated `(ℤ/2ℤ)³` coordinate reflection on `Site4D L` for sign vector `ε : Fin 3 → Bool`. -/
def spatialSignReflectSite {L : Fin 4 → ℕ} (ε : Fin 3 → Bool) (x : Site4D L) : Site4D L :=
  (if ε 2 then spatialReflectSite 2 else id)
    ((if ε 1 then spatialReflectSite 1 else id)
      ((if ε 0 then spatialReflectSite 0 else id) x))

/-- Iterated `(ℤ/2ℤ)³` coordinate reflection on `GaugeConfig N L` for sign vector `ε : Fin 3 → Bool`. -/
def spatialSignReflectConfig {N : ℕ} {L : Fin 4 → ℕ} (ε : Fin 3 → Bool)
    (U : GaugeConfig N L) : GaugeConfig N L :=
  (if ε 0 then spatialReflectConfig 0 else id)
    ((if ε 1 then spatialReflectConfig 1 else id)
      ((if ε 2 then spatialReflectConfig 2 else id) U))

/-- Full 48-element signed octahedral `O_h` site action on `Site4D (spIsoTorus L₀ L_s)`. -/
def octahedralActSite {L₀ L_s : ℕ} (g : OctahedralGroup48)
    (x : Site4D (spIsoTorus L₀ L_s)) : Site4D (spIsoTorus L₀ L_s) :=
  spIsoPermSite g.perm (spatialSignReflectSite g.sign x)

/-- Full 48-element signed octahedral `O_h` configuration action on
`GaugeConfig N (spIsoTorus L₀ L_s)`. -/
def octahedralActConfig {N L₀ L_s : ℕ} (g : OctahedralGroup48)
    (U : GaugeConfig N (spIsoTorus L₀ L_s)) : GaugeConfig N (spIsoTorus L₀ L_s) :=
  spatialSignReflectConfig g.sign (spIsoPullPerm N g.perm U)

theorem spatialSignReflectSite_apply {L : Fin 4 → ℕ} (ε : Fin 3 → Bool) (x : Site4D L) :
    spatialSignReflectSite ε x 0 = x 0 ∧
      ∀ i : Fin 3, spatialSignReflectSite ε x i.succ =
        if ε i then -x i.succ else x i.succ := by
  refine ⟨?_, fun i => ?_⟩
  · unfold spatialSignReflectSite
    cases ε 2 <;> cases ε 1 <;> cases ε 0 <;> simp [spatialReflectSite]
  · unfold spatialSignReflectSite
    fin_cases i
    · cases h0 : ε 0 <;> cases ε 1 <;> cases ε 2 <;> simp [h0, spatialReflectSite]
    · cases ε 0 <;> cases h1 : ε 1 <;> cases ε 2 <;> simp [h1, spatialReflectSite]
    · cases ε 0 <;> cases ε 1 <;> cases h2 : ε 2 <;> simp [h2, spatialReflectSite]

theorem octahedralActSite_zero {L₀ L_s : ℕ} (g : OctahedralGroup48) :
    octahedralActSite g (0 : Site4D (spIsoTorus L₀ L_s)) = 0 := by
  ext ρ
  refine Fin.cases ?_ (fun i => ?_) ρ
  · unfold octahedralActSite
    exact (spatialSignReflectSite_apply g.sign _).1
  · unfold octahedralActSite
    rw [spIsoPermSite_succ, (spatialSignReflectSite_apply g.sign _).2 (g.perm.symm i)]
    cases g.sign (g.perm.symm i) <;> simp

/-- **Faithfulness of the 48-Element Signed Octahedral `O_h` Action on Spatially Isotropic 4D Tori**:
Whenever `3 ≤ L_s` (`[NeZero L₀]`, `[NeZero L_s]`), distinct elements `g₁ ≠ g₂` of
`OctahedralGroup48` (`|OctahedralGroup48| = 48`) induce distinct site permutations on
`Site4D (spIsoTorus L₀ L_s)`. -/
theorem octahedralActSite_injective {L₀ L_s : ℕ} [NeZero L₀] [NeZero L_s] (hLs : 3 ≤ L_s) :
    Function.Injective (octahedralActSite (L₀ := L₀) (L_s := L_s)) := by
  rintro ⟨π₁, ε₁⟩ ⟨π₂, ε₂⟩ heq
  have h1_ne_0 : (1 : ZMod L_s) ≠ 0 := by
    intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hv
    omega

  have hneg1_ne_1 : (-1 : ZMod L_s) ≠ 1 := by
    intro h
    have h2 : (2 : ZMod L_s) = 0 := by
      have := congrArg (· + (1 : ZMod L_s)) h
      have h11 : (1 : ZMod L_s) + 1 = 2 := by ring
      have hn1 : (-1 : ZMod L_s) + 1 = 0 := by ring
      rw [hn1, h11] at this
      exact this.symm
    have hv := congrArg ZMod.val h2
    have hv2 : ((2 : ℕ) : ZMod L_s).val = 2 := ZMod.val_natCast_of_lt (by omega)
    rw [ZMod.val_zero] at hv
    exact absurd (hv2.symm.trans hv) (by omega)
  let mkBasis : Fin 3 → Site4D (spIsoTorus L₀ L_s)
    | _, ⟨0, _⟩ => (0 : ZMod L₀)
    | a, ⟨k + 1, hk⟩ =>
        if (⟨k, Nat.lt_of_succ_lt_succ hk⟩ : Fin 3) = a then (1 : ZMod L_s) else 0
  have hmk_succ : ∀ (a j : Fin 3), mkBasis a j.succ = if j = a then (1 : ZMod L_s) else 0 :=
    fun _ _ => rfl
  have hπ_eq : π₁ = π₂ := by
    ext a
    let ea := mkBasis a
    have hpt := congrArg (fun f => f ea (π₁ a).succ) heq
    unfold octahedralActSite at hpt
    rw [spIsoPermSite_succ, spIsoPermSite_succ,
      (spatialSignReflectSite_apply ε₁ ea).2, (spatialSignReflectSite_apply ε₂ ea).2,
      π₁.symm_apply_apply] at hpt
    have hea_a : ea a.succ = (1 : ZMod L_s) := by simp [ea, hmk_succ]
    rw [hea_a] at hpt
    by_contra hne
    have hsym_ne : π₂.symm (π₁ a) ≠ a := fun hc => by
      have h12 := congrArg π₂ hc
      rw [π₂.apply_symm_apply] at h12
      exact hne (congrArg Fin.val h12)
    have hea_other : ea (π₂.symm (π₁ a)).succ = (0 : ZMod L_s) := by
      simp [ea, hmk_succ, hsym_ne]
    rw [hea_other] at hpt
    cases hε1 : ε₁ a <;> cases hε2 : ε₂ (π₂.symm (π₁ a)) <;>
      { simp [hε1, hε2] at hpt; exact h1_ne_0 hpt }
  subst hπ_eq
  refine OctahedralGroup48.ext rfl (funext fun a => ?_)
  let ea := mkBasis a
  have hpt := congrArg (fun f => f ea (π₁ a).succ) heq
  unfold octahedralActSite at hpt
  rw [spIsoPermSite_succ, spIsoPermSite_succ,
    (spatialSignReflectSite_apply ε₁ ea).2, (spatialSignReflectSite_apply ε₂ ea).2,
    π₁.symm_apply_apply] at hpt
  have hea_a : ea a.succ = (1 : ZMod L_s) := by simp [ea, hmk_succ]
  rw [hea_a] at hpt
  dsimp only
  cases h1 : ε₁ a <;> cases h2 : ε₂ a
  · rfl
  · simp [h1, h2] at hpt; exact absurd hpt.symm hneg1_ne_1
  · simp [h1, h2] at hpt; exact absurd hpt hneg1_ne_1
  · rfl

theorem octahedralActSite_one {L₀ L_s : ℕ} (x : Site4D (spIsoTorus L₀ L_s)) :
    octahedralActSite (1 : OctahedralGroup48) x = x := by
  have h1 : (1 : OctahedralGroup48) = ⟨1, fun _ => false⟩ := rfl
  rw [h1]
  ext ρ
  refine Fin.cases ?_ (fun i => ?_) ρ
  · unfold octahedralActSite
    rw [spIsoPermSite_zero]
    exact (spatialSignReflectSite_apply (fun _ => false) x).1
  · unfold octahedralActSite
    rw [spIsoPermSite_succ, (spatialSignReflectSite_apply (fun _ => false) x).2]
    rfl

/-- **Semidirect-Product `O_h` Site Action Composition Law**:
`octahedralActSite (g * h) x = octahedralActSite g (octahedralActSite h x)` for all
`g, h : OctahedralGroup48`. -/
theorem octahedralActSite_mul {L₀ L_s : ℕ} (g h : OctahedralGroup48)
    (x : Site4D (spIsoTorus L₀ L_s)) :
    octahedralActSite (g * h) x = octahedralActSite g (octahedralActSite h x) := by
  ext ρ
  refine Fin.cases ?_ (fun i => ?_) ρ
  · unfold octahedralActSite
    rw [spIsoPermSite_zero, (spatialSignReflectSite_apply (g * h).sign x).1,
      spIsoPermSite_zero, (spatialSignReflectSite_apply g.sign _).1,
      spIsoPermSite_zero, (spatialSignReflectSite_apply h.sign x).1]
  · unfold octahedralActSite
    rw [spIsoPermSite_succ, (spatialSignReflectSite_apply (g * h).sign x).2,
      spIsoPermSite_succ, (spatialSignReflectSite_apply g.sign _).2,
      spIsoPermSite_succ, (spatialSignReflectSite_apply h.sign x).2]
    have hsymm : (g * h).perm.symm i = h.perm.symm (g.perm.symm i) := rfl
    rw [hsymm]
    set k : Fin 3 := h.perm.symm (g.perm.symm i)
    have hmul_sign : (g * h).sign k = bne (g.sign (g.perm.symm i)) (h.sign k) := by
      change bne (g.sign (h.perm k)) (h.sign k) = _
      rw [h.perm.apply_symm_apply]
    rw [hmul_sign]
    cases g.sign (g.perm.symm i) <;> cases h.sign k <;> simp

instance instMulActionOctahedralGroup48Site {L₀ L_s : ℕ} :
    MulAction OctahedralGroup48 (Site4D (spIsoTorus L₀ L_s)) where
  smul := octahedralActSite
  one_smul := octahedralActSite_one
  mul_smul := octahedralActSite_mul

/-- **Genuine Faithful 48-Element `O_h` Group Action Homomorphism (`3 ≤ L_s`)**:
The induced group homomorphism
`MulAction.toPermHom OctahedralGroup48 (Site4D (spIsoTorus L₀ L_s)) : OctahedralGroup48 →* Equiv.Perm (Site4D (spIsoTorus L₀ L_s))`
is injective whenever `3 ≤ L_s`. -/
theorem octahedralToPermHom_injective {L₀ L_s : ℕ} [NeZero L₀] [NeZero L_s] (hLs : 3 ≤ L_s) :
    Function.Injective
      (MulAction.toPermHom OctahedralGroup48 (Site4D (spIsoTorus L₀ L_s))) := by
  intro g₁ g₂ hperm
  refine octahedralActSite_injective (L₀ := L₀) hLs (funext fun x => ?_)
  exact Equiv.congr_fun hperm x

/-- Reflected link base site for `(x, j.succ)` under `spatialSignReflectConfig ε` on
`spIsoTorus L₀ L_s`. -/
def spatialSignReflectLinkSite {L₀ L_s : ℕ} (ε : Fin 3 → Bool) (j : Fin 3)
    (x : Site4D (spIsoTorus L₀ L_s)) : Site4D (spIsoTorus L₀ L_s)
  | ⟨0, _⟩ => x 0
  | ⟨k + 1, hk⟩ =>
      let i : Fin 3 := ⟨k, Nat.lt_of_succ_lt_succ hk⟩
      let v : ZMod L_s := x ⟨k + 1, hk⟩
      if i = j then (if ε i then -v - 1 else v)
      else (if ε i then -v else v)

private theorem spatialSignReflectLinkSite_apply {L₀ L_s : ℕ} (ε : Fin 3 → Bool)
    (j : Fin 3) (x : Site4D (spIsoTorus L₀ L_s)) :
    spatialSignReflectLinkSite ε j x 0 = x 0 ∧
      ∀ i : Fin 3, spatialSignReflectLinkSite ε j x i.succ =
        if i = j then (if ε j then -x i.succ - 1 else x i.succ)
        else (if ε i then -x i.succ else x i.succ) := by
  refine ⟨rfl, fun i => ?_⟩
  change (if i = j then (if ε i then -x i.succ - 1 else x i.succ)
      else (if ε i then -x i.succ else x i.succ)) = _
  by_cases h : i = j
  · subst h; rfl
  · simp [h]

private theorem spatialReflectStep_zero {N L₀ L_s : ℕ} (b : Bool) (k : Fin 3)
    (V : GaugeConfig N (spIsoTorus L₀ L_s)) (y : Site4D (spIsoTorus L₀ L_s)) :
    (if b then spatialReflectConfig k else id) V (y, 0) =
      V ((if b then spatialReflectSite k else id) y, 0) := by
  cases b
  · rfl
  · have hne : (0 : Fin 4) ≠ k.succ := (Fin.succ_ne_zero k).symm
    simp [spatialReflectConfig, spatialReflectPartnerLink, hne]

private theorem spatialReflectStep_ne {N L₀ L_s : ℕ} (b : Bool) {k j : Fin 3} (hne : j ≠ k)
    (V : GaugeConfig N (spIsoTorus L₀ L_s)) (y : Site4D (spIsoTorus L₀ L_s)) :
    (if b then spatialReflectConfig k else id) V (y, j.succ) =
      V ((if b then spatialReflectSite k else id) y, j.succ) := by
  cases b
  · rfl
  · have hne4 : j.succ ≠ k.succ := fun h => hne (Fin.succ_inj.mp h)
    simp [spatialReflectConfig, spatialReflectPartnerLink, hne4]

private theorem spatialReflectStep_self {N L₀ L_s : ℕ} (b : Bool) (k : Fin 3)
    (V : GaugeConfig N (spIsoTorus L₀ L_s)) (y : Site4D (spIsoTorus L₀ L_s)) :
    (if b then spatialReflectConfig k else id) V (y, k.succ) =
      if b then (V (spatialReflectShift k y, k.succ))⁻¹ else V (y, k.succ) := by
  cases b
  · rfl
  · simp [spatialReflectConfig, spatialReflectPartnerLink]

theorem spatialSignReflectConfig_apply {N L₀ L_s : ℕ} (ε : Fin 3 → Bool)
    (V : GaugeConfig N (spIsoTorus L₀ L_s)) (x : Site4D (spIsoTorus L₀ L_s)) :
    spatialSignReflectConfig ε V (x, 0) = V (spatialSignReflectSite ε x, 0) ∧
      ∀ j : Fin 3, spatialSignReflectConfig ε V (x, j.succ) =
        if ε j then (V (spatialSignReflectLinkSite ε j x, j.succ))⁻¹
        else V (spatialSignReflectSite ε x, j.succ) := by
  refine ⟨?_, fun j => ?_⟩
  · unfold spatialSignReflectConfig spatialSignReflectSite
    rw [spatialReflectStep_zero, spatialReflectStep_zero, spatialReflectStep_zero]
  · have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
    rcases hj_cases with rfl | rfl | rfl
    · unfold spatialSignReflectConfig
      rw [spatialReflectStep_self (ε 0) 0]
      cases h0 : ε 0
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [spatialReflectStep_ne (ε 1) (by decide : (0 : Fin 3) ≠ 1),
          spatialReflectStep_ne (ε 2) (by decide : (0 : Fin 3) ≠ 2)]
        apply congrArg (fun z => V (z, (0 : Fin 3).succ))
        unfold spatialSignReflectSite; rw [h0]; rfl
      · simp only [↓reduceIte]
        rw [spatialReflectStep_ne (ε 1) (by decide : (0 : Fin 3) ≠ 1),
          spatialReflectStep_ne (ε 2) (by decide : (0 : Fin 3) ≠ 2)]
        apply congrArg (fun z => (V (z, (0 : Fin 3).succ))⁻¹)
        ext ρ; refine Fin.cases ?_ (fun i => ?_) ρ
        · cases ε 2 <;> cases ε 1 <;> simp [spatialReflectSite, spatialReflectShift,
            (spatialSignReflectLinkSite_apply ε 0 x).1]
        · rw [(spatialSignReflectLinkSite_apply ε 0 x).2 i]
          have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
          rcases hi with rfl | rfl | rfl <;>
            { cases ε 2 <;> cases ε 1 <;> simp [h0, spatialReflectSite, spatialReflectShift] }
    · unfold spatialSignReflectConfig
      rw [spatialReflectStep_ne (ε 0) (by decide : (1 : Fin 3) ≠ 0),
        spatialReflectStep_self (ε 1) 1]
      cases h1 : ε 1
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [spatialReflectStep_ne (ε 2) (by decide : (1 : Fin 3) ≠ 2)]
        apply congrArg (fun z => V (z, (1 : Fin 3).succ))
        unfold spatialSignReflectSite; rw [h1]; rfl
      · simp only [↓reduceIte]
        rw [spatialReflectStep_ne (ε 2) (by decide : (1 : Fin 3) ≠ 2)]
        apply congrArg (fun z => (V (z, (1 : Fin 3).succ))⁻¹)
        ext ρ; refine Fin.cases ?_ (fun i => ?_) ρ
        · cases ε 2 <;> cases ε 0 <;> simp [spatialReflectSite, spatialReflectShift,
            (spatialSignReflectLinkSite_apply ε 1 x).1]
        · rw [(spatialSignReflectLinkSite_apply ε 1 x).2 i]
          have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
          rcases hi with rfl | rfl | rfl <;>
            { cases ε 2 <;> cases ε 0 <;> simp [h1, spatialReflectSite, spatialReflectShift] }
    · unfold spatialSignReflectConfig
      rw [spatialReflectStep_ne (ε 0) (by decide : (2 : Fin 3) ≠ 0),
        spatialReflectStep_ne (ε 1) (by decide : (2 : Fin 3) ≠ 1),
        spatialReflectStep_self (ε 2) 2]
      cases h2 : ε 2
      · simp only [Bool.false_eq_true, ↓reduceIte]
        apply congrArg (fun z => V (z, (2 : Fin 3).succ))
        unfold spatialSignReflectSite; rw [h2]; rfl
      · simp only [↓reduceIte]
        apply congrArg (fun z => (V (z, (2 : Fin 3).succ))⁻¹)
        ext ρ; refine Fin.cases ?_ (fun i => ?_) ρ
        · cases ε 1 <;> cases ε 0 <;> simp [spatialReflectSite, spatialReflectShift,
            (spatialSignReflectLinkSite_apply ε 2 x).1]
        · rw [(spatialSignReflectLinkSite_apply ε 2 x).2 i]
          have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
          rcases hi with rfl | rfl | rfl <;>
            { cases ε 1 <;> cases ε 0 <;> simp [h2, spatialReflectSite, spatialReflectShift] }

theorem octahedralActConfig_one {N L₀ L_s : ℕ}
    (U : GaugeConfig N (spIsoTorus L₀ L_s)) :
    octahedralActConfig (1 : OctahedralGroup48) U = U := by
  funext ⟨x, μ⟩
  have h1 : (1 : OctahedralGroup48) = ⟨1, fun _ => false⟩ := rfl
  rw [h1]
  unfold octahedralActConfig spatialSignReflectConfig spIsoPullPerm
  dsimp only [Bool.false_eq_true, ↓reduceIte, id_eq]
  apply congrArg U
  refine Prod.ext ?_ ?_
  · exact octahedralActSite_one x
  · cases μ using Fin.cases <;> rfl

/-- **Contravariant Configuration Pullback Composition Law for `OctahedralGroup48`**:
Because `octahedralActConfig g` pulls link fields back along `octahedralActSite g`, group
multiplication reverses composition order on configurations:
`octahedralActConfig (g * h) U = octahedralActConfig h (octahedralActConfig g U)`. -/
theorem octahedralActConfig_mul {N L₀ L_s : ℕ} (g h : OctahedralGroup48)
    (U : GaugeConfig N (spIsoTorus L₀ L_s)) :
    octahedralActConfig (g * h) U = octahedralActConfig h (octahedralActConfig g U) := by
  funext ⟨x, μ⟩
  refine Fin.cases ?_ (fun j => ?_) μ
  · unfold octahedralActConfig
    rw [(spatialSignReflectConfig_apply (g * h).sign _ x).1,
      (spatialSignReflectConfig_apply h.sign _ x).1]
    unfold spIsoPullPerm
    change U (octahedralActSite (g * h) x, 0) =
      spatialSignReflectConfig g.sign (spIsoPullPerm N g.perm U) (octahedralActSite h x, 0)
    rw [(spatialSignReflectConfig_apply g.sign _ (octahedralActSite h x)).1]
    unfold spIsoPullPerm
    change U (octahedralActSite (g * h) x, 0) =
      U (octahedralActSite g (octahedralActSite h x), 0)
    rw [octahedralActSite_mul]
  · unfold octahedralActConfig
    rw [(spatialSignReflectConfig_apply (g * h).sign _ x).2 j,
      (spatialSignReflectConfig_apply h.sign _ x).2 j]
    have hmul_j : (g * h).sign j = bne (g.sign (h.perm j)) (h.sign j) := rfl
    rw [hmul_j]
    have hax_h : spatialAxisPerm h.perm j.succ = (h.perm j).succ := rfl
    have hax_g : spatialAxisPerm g.perm (h.perm j).succ = ((g.perm * h.perm) j).succ := rfl
    have hax_gh : spatialAxisPerm (g * h).perm j.succ = ((g.perm * h.perm) j).succ := rfl
    cases hb1 : g.sign (h.perm j) <;> cases hb2 : h.sign j
    · have hb : bne false false = false := rfl
      rw [hb]
      simp only [Bool.false_eq_true, ↓reduceIte, spIsoPullPerm, hax_h, hax_gh]
      rw [(spatialSignReflectConfig_apply g.sign _ _).2 (h.perm j)]
      simp only [hb1, Bool.false_eq_true, ↓reduceIte, spIsoPullPerm, hax_g]
      change U (octahedralActSite (g * h) x, _) = U (octahedralActSite g (octahedralActSite h x), _)
      rw [octahedralActSite_mul]
    · have hb : bne false true = true := rfl
      rw [hb]
      simp only [↓reduceIte, spIsoPullPerm, hax_h, hax_gh]
      rw [(spatialSignReflectConfig_apply g.sign _ _).2 (h.perm j)]
      simp only [hb1, Bool.false_eq_true, ↓reduceIte, spIsoPullPerm, hax_g]
      apply congrArg (fun z => (U (z, ((g.perm * h.perm) j).succ))⁻¹)
      ext ρ; refine Fin.cases ?_ (fun i => ?_) ρ
      · rw [spIsoPermSite_zero, (spatialSignReflectLinkSite_apply (g * h).sign j x).1,
          spIsoPermSite_zero, (spatialSignReflectSite_apply g.sign _).1,
          spIsoPermSite_zero, (spatialSignReflectLinkSite_apply h.sign j x).1]
      · rw [spIsoPermSite_succ, (spatialSignReflectLinkSite_apply (g * h).sign j x).2,
          spIsoPermSite_succ, (spatialSignReflectSite_apply g.sign _).2,
          spIsoPermSite_succ, (spatialSignReflectLinkSite_apply h.sign j x).2]
        have hsymm : (g * h).perm.symm i = h.perm.symm (g.perm.symm i) := rfl
        rw [hsymm]
        set k : Fin 3 := h.perm.symm (g.perm.symm i)
        by_cases hkj : k = j
        · subst hkj
          have hgk : g.perm.symm i = h.perm k := by
            dsimp [k]; rw [h.perm.apply_symm_apply]
          rw [hgk, hb1, hmul_j, hb1, hb2]
          simp
        · have hmul_k : (g * h).sign k = bne (g.sign (g.perm.symm i)) (h.sign k) := by
            change bne (g.sign (h.perm k)) (h.sign k) = _
            rw [h.perm.apply_symm_apply]
          rw [hmul_k]
          simp only [hkj, ↓reduceIte]
          cases g.sign (g.perm.symm i) <;> cases h.sign k <;> simp
    · have hb : bne true false = true := rfl
      rw [hb]
      simp only [Bool.false_eq_true, ↓reduceIte, spIsoPullPerm, hax_h, hax_gh]
      rw [(spatialSignReflectConfig_apply g.sign _ _).2 (h.perm j)]
      simp only [hb1, ↓reduceIte, spIsoPullPerm, hax_g]
      apply congrArg (fun z => (U (z, ((g.perm * h.perm) j).succ))⁻¹)
      ext ρ; refine Fin.cases ?_ (fun i => ?_) ρ
      · rw [spIsoPermSite_zero, (spatialSignReflectLinkSite_apply (g * h).sign j x).1,
          spIsoPermSite_zero, (spatialSignReflectLinkSite_apply g.sign (h.perm j) _).1,
          spIsoPermSite_zero, (spatialSignReflectSite_apply h.sign x).1]
      · rw [spIsoPermSite_succ, (spatialSignReflectLinkSite_apply (g * h).sign j x).2,
          spIsoPermSite_succ, (spatialSignReflectLinkSite_apply g.sign (h.perm j) _).2,
          spIsoPermSite_succ, (spatialSignReflectSite_apply h.sign x).2]
        have hsymm : (g * h).perm.symm i = h.perm.symm (g.perm.symm i) := rfl
        rw [hsymm]
        set k : Fin 3 := h.perm.symm (g.perm.symm i)
        by_cases hkj : k = j
        · subst hkj
          have hgk : g.perm.symm i = h.perm k := by
            dsimp [k]; rw [h.perm.apply_symm_apply]
          rw [hgk, hmul_j, hb1, hb2]
          simp
        · have hg_ne : g.perm.symm i ≠ h.perm j := fun hc => hkj (by
            dsimp [k]; rw [hc, h.perm.symm_apply_apply])
          have hmul_k : (g * h).sign k = bne (g.sign (g.perm.symm i)) (h.sign k) := by
            change bne (g.sign (h.perm k)) (h.sign k) = _
            rw [h.perm.apply_symm_apply]
          rw [hmul_k]
          simp only [hkj, hg_ne, ↓reduceIte]
          cases g.sign (g.perm.symm i) <;> cases h.sign k <;> simp
    · have hb : bne true true = false := rfl
      rw [hb]
      simp only [Bool.false_eq_true, ↓reduceIte, spIsoPullPerm, hax_h, hax_gh]
      rw [(spatialSignReflectConfig_apply g.sign _ _).2 (h.perm j)]
      simp only [hb1, ↓reduceIte, inv_inv, spIsoPullPerm, hax_g]
      apply congrArg (fun z => U (z, ((g.perm * h.perm) j).succ))
      ext ρ; refine Fin.cases ?_ (fun i => ?_) ρ
      · rw [spIsoPermSite_zero, (spatialSignReflectSite_apply (g * h).sign x).1,
          spIsoPermSite_zero, (spatialSignReflectLinkSite_apply g.sign (h.perm j) _).1,
          spIsoPermSite_zero, (spatialSignReflectLinkSite_apply h.sign j x).1]
      · rw [spIsoPermSite_succ, (spatialSignReflectSite_apply (g * h).sign x).2,
          spIsoPermSite_succ, (spatialSignReflectLinkSite_apply g.sign (h.perm j) _).2,
          spIsoPermSite_succ, (spatialSignReflectLinkSite_apply h.sign j x).2]
        have hsymm : (g * h).perm.symm i = h.perm.symm (g.perm.symm i) := rfl
        rw [hsymm]
        set k : Fin 3 := h.perm.symm (g.perm.symm i)
        by_cases hkj : k = j
        · subst hkj
          have hgk : g.perm.symm i = h.perm k := by
            dsimp [k]; rw [h.perm.apply_symm_apply]
          rw [hgk, hmul_j, hb1, hb2]
          simp only [↓reduceIte]
          have hb_tt : (true != true) = false := rfl
          rw [hb_tt]
          simp only [Bool.false_eq_true, ↓reduceIte]
          ring
        · have hg_ne : g.perm.symm i ≠ h.perm j := fun hc => hkj (by
            dsimp [k]; rw [hc, h.perm.symm_apply_apply])
          have hmul_k : (g * h).sign k = bne (g.sign (g.perm.symm i)) (h.sign k) := by
            change bne (g.sign (h.perm k)) (h.sign k) = _
            rw [h.perm.apply_symm_apply]
          rw [hmul_k]
          simp only [hkj, hg_ne, ↓reduceIte]
          cases g.sign (g.perm.symm i) <;> cases h.sign k <;> simp

/-! ### Exact `SU(N)` Charge Conjugation (`C = +1`) Involution (`W ↦ W^*`) -/

def matrixEntryConj {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  A.map star

theorem matrixEntryConj_involutive {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    matrixEntryConj (matrixEntryConj A) = A := by
  ext i j; simp [matrixEntryConj]

theorem matrixEntryConj_one (N : ℕ) :
    matrixEntryConj (1 : Matrix (Fin N) (Fin N) ℂ) = 1 := by
  ext i j; by_cases h : i = j <;> simp [matrixEntryConj, Matrix.one_apply, h]

theorem matrixEntryConj_mul {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    matrixEntryConj (A * B) = matrixEntryConj A * matrixEntryConj B := by
  ext i j
  simp only [matrixEntryConj, Matrix.map_apply, Matrix.mul_apply, star_sum, star_mul']

theorem conjTranspose_matrixEntryConj {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    (matrixEntryConj A)ᴴ = matrixEntryConj (Aᴴ) := by
  ext i j; rfl

theorem det_matrixEntryConj {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    (matrixEntryConj A).det = star A.det := by
  have h : matrixEntryConj A = (starRingEnd ℂ).mapMatrix A := by ext i j; rfl
  rw [h, ← RingHom.map_det]
  rfl

theorem continuous_matrixEntryConj (N : ℕ) :
    Continuous (matrixEntryConj (N := N)) :=
  continuous_pi fun i => continuous_pi fun j =>
    continuous_star.comp ((continuous_apply j).comp (continuous_apply i))

theorem matrixEntryConj_mem_sun {N : ℕ} (W : SUN N) :
    matrixEntryConj W.1 ∈ SUN N := by
  rcases Matrix.mem_specialUnitaryGroup_iff.mp W.2 with ⟨hU, hdet⟩
  rw [Matrix.mem_specialUnitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff'] at hU ⊢
    rw [Matrix.star_eq_conjTranspose, conjTranspose_matrixEntryConj, ← matrixEntryConj_mul,
      ← Matrix.star_eq_conjTranspose, hU, matrixEntryConj_one]
  · rw [det_matrixEntryConj, hdet, star_one]

/-- Exact `SU(N)` charge conjugation `W ↦ W^*` (entrywise complex conjugation) as an involutive
continuous group automorphism `SUN N ≃ₜ* SUN N`. -/
noncomputable def sunChargeConj (N : ℕ) : SUN N ≃ₜ* SUN N where
  toFun W := ⟨matrixEntryConj W.1, matrixEntryConj_mem_sun W⟩
  invFun W := ⟨matrixEntryConj W.1, matrixEntryConj_mem_sun W⟩
  left_inv W := Subtype.ext (matrixEntryConj_involutive W.1)
  right_inv W := Subtype.ext (matrixEntryConj_involutive W.1)
  map_mul' W₁ W₂ := Subtype.ext (matrixEntryConj_mul W₁.1 W₂.1)
  continuous_toFun :=
    Continuous.subtype_mk ((continuous_matrixEntryConj N).comp continuous_subtype_val) _
  continuous_invFun :=
    Continuous.subtype_mk ((continuous_matrixEntryConj N).comp continuous_subtype_val) _

@[simp]
theorem coe_sunChargeConj {N : ℕ} (W : SUN N) :
    (sunChargeConj N W).1 = matrixEntryConj W.1 := rfl

/-- Charge conjugation `U^C(e) = (U(e))^*` on 4D `SU(N)` lattice gauge configurations. -/
noncomputable def chargeConjConfig {N : ℕ} {L : Fin 4 → ℕ}
    (U : GaugeConfig N L) : GaugeConfig N L :=
  fun e => sunChargeConj N (U e)

/-- `chargeConjConfig` as a `MeasurableEquiv` on `GaugeConfig N L`. -/
noncomputable def chargeConjMeasurableEquiv (N : ℕ) (L : Fin 4 → ℕ) :
    GaugeConfig N L ≃ᵐ GaugeConfig N L :=
  MeasurableEquiv.piCongrRight fun _ => (sunChargeConj N).toHomeomorph.toMeasurableEquiv

theorem chargeConjConfig_involutive {N : ℕ} {L : Fin 4 → ℕ}
    (U : GaugeConfig N L) :
    chargeConjConfig (chargeConjConfig U) = U := by
  funext e
  exact (sunChargeConj N).left_inv (U e)

theorem plaquetteHolonomy_chargeConjConfig_re_trace {N : ℕ} {L : Fin 4 → ℕ}
    (U : GaugeConfig N L) (p : Plaquette4D L) :
    (plaquetteHolonomy (chargeConjConfig U) p).1.trace.re =
      (plaquetteHolonomy U p).1.trace.re := by
  have hhol : plaquetteHolonomy (chargeConjConfig U) p =
      sunChargeConj N (plaquetteHolonomy U p) := by
    unfold plaquetteHolonomy chargeConjConfig
    simp only [map_mul, map_inv]
  rw [hhol, coe_sunChargeConj]
  unfold Matrix.trace Matrix.diag
  simp [matrixEntryConj]

theorem wilsonAction_chargeConjConfig {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (U : GaugeConfig N L) :
    wilsonAction β (chargeConjConfig U) = wilsonAction β U := by
  unfold wilsonAction
  apply congrArg (β * ·)
  simp_rw [plaquetteHolonomy_chargeConjConfig_re_trace]

/-- **Exact `C = +1` Charge-Conjugation Invariance of `zeroSliceOctahedralScalarPlaquette`**:
Entrywise link complex conjugation `chargeConjConfig` preserves the real trace of every spatial
plaquette in the 12-plaquette clover, certifying positive charge-conjugation parity `C = +1`
(lattice quantum numbers `A_1^{++}` alongside `O_h` invariance; distinct from continuum `SO(3)` spin
`J = 0^{++}`, as the trivial cubic irrep `A_1` subduces continuum `J = 0, 4, 6, ...`). -/
theorem zeroSliceOctahedralScalarPlaquette_chargeConjConfig {N : ℕ} {L : Fin 4 → ℕ}
    (x : Site4D L) (U : GaugeConfig N L) :
    zeroSliceOctahedralScalarPlaquette x (chargeConjConfig U) =
      zeroSliceOctahedralScalarPlaquette x U := by
  unfold zeroSliceOctahedralScalarPlaquette
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  exact plaquetteHolonomy_chargeConjConfig_re_trace U _

/-- Charge conjugation commutes with every element of `OctahedralGroup48` (`O_h × ℤ_2^{(C)}`). -/
theorem chargeConjConfig_octahedralActConfig {N L₀ L_s : ℕ}
    (g : OctahedralGroup48) (U : GaugeConfig N (spIsoTorus L₀ L_s)) :
    chargeConjConfig (octahedralActConfig g U) =
      octahedralActConfig g (chargeConjConfig U) := by
  funext ⟨x, μ⟩
  refine Fin.cases ?_ (fun j => ?_) μ
  · unfold octahedralActConfig
    change sunChargeConj N
        (spatialSignReflectConfig g.sign (spIsoPullPerm N g.perm U) (x, 0)) =
      spatialSignReflectConfig g.sign (spIsoPullPerm N g.perm (chargeConjConfig U)) (x, 0)
    rw [(spatialSignReflectConfig_apply g.sign _ x).1,
      (spatialSignReflectConfig_apply g.sign _ x).1]
    rfl
  · unfold octahedralActConfig
    change sunChargeConj N
        (spatialSignReflectConfig g.sign (spIsoPullPerm N g.perm U) (x, j.succ)) =
      spatialSignReflectConfig g.sign (spIsoPullPerm N g.perm (chargeConjConfig U)) (x, j.succ)
    rw [(spatialSignReflectConfig_apply g.sign _ x).2 j,
      (spatialSignReflectConfig_apply g.sign _ x).2 j]
    by_cases hgj : g.sign j
    · simp only [hgj, ↓reduceIte, spIsoPullPerm]
      exact map_inv (sunChargeConj N) _
    · simp only [hgj, Bool.false_eq_true, ↓reduceIte, spIsoPullPerm]
      rfl

theorem measurePreserving_chargeConjConfig (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    MeasurePreserving (chargeConjMeasurableEquiv N L) (configHaar N L) (configHaar N L) := by
  have hmp_link : MeasurePreserving (sunChargeConj N) (sunHaar N) (sunHaar N) := by
    refine ⟨(map_continuous (sunChargeConj N)).measurable, ?_⟩
    have h1 := MeasureTheory.mulEquivHaarChar_smul_map (sunHaar N) (sunChargeConj N)
    rw [MeasureTheory.mulEquivHaarChar_eq_one_of_compactSpace (sunChargeConj N), one_smul] at h1
    exact h1
  unfold configHaar chargeConjMeasurableEquiv
  exact measurePreserving_pi
    (μ := fun _ : Link4D L => sunHaar N)
    (ν := fun _ : Link4D L => sunHaar N)
    (f := fun (_ : Link4D L) (g : SUN N) => (sunChargeConj N).toHomeomorph.toMeasurableEquiv g)
    (fun _ => hmp_link)

theorem wilsonExpectation_chargeConjConfig {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (f : GaugeConfig N L → ℝ) :
    wilsonExpectation N L β (fun U => f (chargeConjConfig U)) =
      wilsonExpectation N L β f := by
  have hmp := measurePreserving_chargeConjConfig N L
  unfold wilsonExpectation
  congr 1
  calc
    ∫ U, f (chargeConjConfig U) * boltzmannWeight β U ∂(configHaar N L)
        = ∫ U, f (chargeConjConfig U) *
            boltzmannWeight β (chargeConjConfig U) ∂(configHaar N L) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
          dsimp only; unfold boltzmannWeight; rw [wilsonAction_chargeConjConfig]
    _ = ∫ U, f (chargeConjMeasurableEquiv N L U) *
            boltzmannWeight β (chargeConjMeasurableEquiv N L U) ∂(configHaar N L) := rfl
    _ = ∫ U, f U * boltzmannWeight β U ∂(configHaar N L) :=
          hmp.integral_comp' (fun U => f U * boltzmannWeight β U)

theorem siteReflectConfig_chargeConjConfig {N : ℕ} {L : Fin 4 → ℕ}
    (U : GaugeConfig N L) :
    siteReflectConfig (chargeConjConfig U) = chargeConjConfig (siteReflectConfig U) := by
  funext e
  dsimp only [siteReflectConfig, chargeConjConfig]
  by_cases h : e.2 = 0 <;> simp [h, map_inv]

theorem timeShiftConfig_chargeConjConfig {N : ℕ} {L : Fin 4 → ℕ}
    (τ : ZMod (L 0)) (U : GaugeConfig N L) :
    timeShiftConfig τ (chargeConjConfig U) = chargeConjConfig (timeShiftConfig τ U) := by
  funext ⟨x, μ⟩
  rw [timeShiftConfig_apply]
  dsimp only [chargeConjConfig]
  rw [timeShiftConfig_apply]

/-- **Exact `ℋ_OS` Orthogonality Between `C = +1` (`A_1^{++}`) and `C = -1` (`A_1^{+-}`) Sectors**:
At every coupling `β ∈ ℝ`, on every 4D periodic torus `L`, and at every Euclidean time lag `τ : ℕ`,
every `C = +1` observable `F` (`F(U^C) = F(U)`, such as `zeroSliceOctahedralScalarPlaquette x`)
is strictly orthogonal in `osCrossCorrelator` to every `C = -1` observable `G` (`G(U^C) = -G(U)`),
and `⟨G⟩_β = 0`. -/
theorem osCrossCorrelator_eq_zero_of_chargeConj_even_odd {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (β : ℝ)
    {F G : GaugeConfig N L → ℝ}
    (hFC : ∀ U : GaugeConfig N L, F (chargeConjConfig U) = F U)
    (hGC : ∀ U : GaugeConfig N L, G (chargeConjConfig U) = -G U)
    (τ : ℕ) :
    wilsonExpectation N L β G = 0 ∧ osCrossCorrelator N L β F G τ = 0 := by
  have hG_mean : wilsonExpectation N L β G = 0 := by
    have h1 := wilsonExpectation_chargeConjConfig β G
    have h2 : (fun U : GaugeConfig N L => G (chargeConjConfig U)) = fun U => (-1 : ℝ) * G U := by
      funext U; rw [hGC U]; ring
    rw [h2, wilsonExpectation_const_mul] at h1
    linarith
  refine ⟨hG_mean, ?_⟩
  let A : GaugeConfig N L → ℝ := fun U => F (siteReflectConfig U) -
    wilsonExpectation N L β (fun V => F (siteReflectConfig V))
  let B : GaugeConfig N L → ℝ := fun U => G (timeShiftConfig (τ : ZMod (L 0)) U) -
    wilsonExpectation N L β (fun V => G (timeShiftConfig (τ : ZMod (L 0)) V))
  have hB_mean : wilsonExpectation N L β (fun V => G (timeShiftConfig (τ : ZMod (L 0)) V)) = 0 := by
    have h1 := wilsonExpectation_chargeConjConfig β
      (fun V => G (timeShiftConfig (τ : ZMod (L 0)) V))
    have h2 : (fun U : GaugeConfig N L =>
        G (timeShiftConfig (τ : ZMod (L 0)) (chargeConjConfig U))) =
        fun U => (-1 : ℝ) * G (timeShiftConfig (τ : ZMod (L 0)) U) := by
      funext U; rw [timeShiftConfig_chargeConjConfig, hGC]; ring
    rw [h2, wilsonExpectation_const_mul] at h1
    linarith
  have hAB_odd : (fun U : GaugeConfig N L => A (chargeConjConfig U) * B (chargeConjConfig U)) =
      fun U => (-1 : ℝ) * (A U * B U) := by
    funext U
    dsimp only [A, B]
    rw [siteReflectConfig_chargeConjConfig, hFC, timeShiftConfig_chargeConjConfig, hGC, hB_mean]
    ring
  change wilsonExpectation N L β (fun U => A U * B U) = 0
  have h1 := wilsonExpectation_chargeConjConfig β (fun U => A U * B U)
  rw [hAB_odd, wilsonExpectation_const_mul] at h1
  linarith

/-- **Exact Full 48-Element Signed Octahedral (`O_h`) Covariance and Origin Invariance of
`zeroSliceOctahedralScalarPlaquette`**:
On every spatially isotropic 4D periodic torus `spIsoTorus L₀ L_s` and for all `48` signed
cubic/octahedral symmetries `g : OctahedralGroup48`:
1. `zeroSliceOctahedralScalarPlaquette x (octahedralActConfig g U) =
     zeroSliceOctahedralScalarPlaquette (octahedralActSite g x) U`;
2. At the spatial origin `0`, `zeroSliceOctahedralScalarPlaquette 0 (octahedralActConfig g U) =
     zeroSliceOctahedralScalarPlaquette 0 U`;
3. For every `β ∈ ℝ` and Euclidean time lag `τ : ℕ` (`[NeZero L₀]`, `[NeZero L_s]`),
   `sliceConnectedCorrelator N (spIsoTorus L₀ L_s) β
      (zeroSliceOctahedralScalarPlaquette (octahedralActSite g x)) τ =
    sliceConnectedCorrelator N (spIsoTorus L₀ L_s) β
      (zeroSliceOctahedralScalarPlaquette x) τ`. -/
theorem zeroSliceOctahedralScalarPlaquette_octahedralAct {N L₀ L_s : ℕ}
    [NeZero L₀] [NeZero L_s] (g : OctahedralGroup48)
    (x : Site4D (spIsoTorus L₀ L_s)) (U : GaugeConfig N (spIsoTorus L₀ L_s))
    (β : ℝ) (τ : ℕ) :
    zeroSliceOctahedralScalarPlaquette x (octahedralActConfig g U) =
        zeroSliceOctahedralScalarPlaquette (octahedralActSite g x) U ∧
      zeroSliceOctahedralScalarPlaquette 0 (octahedralActConfig g U) =
        zeroSliceOctahedralScalarPlaquette 0 U ∧
      sliceConnectedCorrelator N (spIsoTorus L₀ L_s) β
          (zeroSliceOctahedralScalarPlaquette (octahedralActSite g x)) τ =
        sliceConnectedCorrelator N (spIsoTorus L₀ L_s) β
          (zeroSliceOctahedralScalarPlaquette x) τ := by
  rcases g with ⟨π, ε⟩
  have hsign_obs : ∀ (z : Site4D (spIsoTorus L₀ L_s)) (V : GaugeConfig N (spIsoTorus L₀ L_s)),
      zeroSliceOctahedralScalarPlaquette z (spatialSignReflectConfig ε V) =
        zeroSliceOctahedralScalarPlaquette (spatialSignReflectSite ε z) V := by
    intro z V
    unfold spatialSignReflectConfig spatialSignReflectSite
    cases ε 0 <;> cases ε 1 <;> cases ε 2 <;>
      simp [zeroSliceOctahedralScalarPlaquette_spatialReflectConfig]
  have hax0 : spatialAxisPerm π 0 = 0 := rfl
  have haxs : ∀ j : Fin 3, spatialAxisPerm π j.succ = (π j).succ := fun _ => rfl
  have hs_shift : ∀ (w : Site4D (spIsoTorus L₀ L_s)) (μ : Fin 4),
      spIsoPermSite π (shiftSite w μ) =
        shiftSite (spIsoPermSite π w) (spatialAxisPerm π μ) := by
    intro w μ; ext ρ
    refine Fin.cases ?_ (fun i => ?_) ρ
    · refine Fin.cases ?_ (fun j => ?_) μ
      · rw [hax0, spIsoPermSite_zero]; simp [shiftSite]
      · rw [haxs j, spIsoPermSite_zero]
        simp [shiftSite, Function.update_of_ne (Fin.succ_ne_zero j).symm,
          Function.update_of_ne (Fin.succ_ne_zero (π j)).symm]
    · refine Fin.cases ?_ (fun j => ?_) μ
      · rw [hax0, spIsoPermSite_succ]
        unfold shiftSite
        rw [Function.update_of_ne (Fin.succ_ne_zero _),
          Function.update_of_ne (Fin.succ_ne_zero _), spIsoPermSite_succ]
      · rw [haxs j, spIsoPermSite_succ]
        by_cases hij : π.symm i = j
        · subst hij
          have h1 : i.succ = (π (π.symm i)).succ := by rw [π.apply_symm_apply]
          unfold shiftSite
          rw [Function.update_self, ← h1, Function.update_self, spIsoPermSite_succ]
        · have hij1 : (π.symm i).succ ≠ j.succ := fun h => hij (Fin.succ_inj.mp h)
          have hij2 : i.succ ≠ (π j).succ := fun h =>
            hij ((Equiv.symm_apply_eq π).mpr (Fin.succ_inj.mp h))
          unfold shiftSite
          rw [Function.update_of_ne hij1, Function.update_of_ne hij2, spIsoPermSite_succ]
  have hs_unshift : ∀ (w : Site4D (spIsoTorus L₀ L_s)) (μ : Fin 4) (b : Bool),
      spIsoPermSite π (unshiftSiteIf w μ b) =
        unshiftSiteIf (spIsoPermSite π w) (spatialAxisPerm π μ) b := by
    intro w μ b
    cases b
    · rfl
    · ext ρ
      refine Fin.cases ?_ (fun i => ?_) ρ
      · refine Fin.cases ?_ (fun j => ?_) μ
        · rw [hax0, spIsoPermSite_zero]; simp [unshiftSiteIf]
        · rw [haxs j, spIsoPermSite_zero]
          simp [unshiftSiteIf, Function.update_of_ne (Fin.succ_ne_zero j).symm,
            Function.update_of_ne (Fin.succ_ne_zero (π j)).symm]
      · refine Fin.cases ?_ (fun j => ?_) μ
        · rw [hax0, spIsoPermSite_succ]
          unfold unshiftSiteIf
          simp only [↓reduceIte]
          rw [Function.update_of_ne (Fin.succ_ne_zero _),
            Function.update_of_ne (Fin.succ_ne_zero _), spIsoPermSite_succ]
        · rw [haxs j, spIsoPermSite_succ]
          by_cases hij : π.symm i = j
          · subst hij
            have h1 : i.succ = (π (π.symm i)).succ := by rw [π.apply_symm_apply]
            unfold unshiftSiteIf
            simp only [↓reduceIte]
            rw [Function.update_self, ← h1, Function.update_self, spIsoPermSite_succ]
          · have hij1 : (π.symm i).succ ≠ j.succ := fun h => hij (Fin.succ_inj.mp h)
            have hij2 : i.succ ≠ (π j).succ := fun h =>
              hij ((Equiv.symm_apply_eq π).mpr (Fin.succ_inj.mp h))
            unfold unshiftSiteIf
            simp only [↓reduceIte]
            rw [Function.update_of_ne hij1, Function.update_of_ne hij2, spIsoPermSite_succ]
  have hperm_obs : ∀ (z : Site4D (spIsoTorus L₀ L_s)) (V : GaugeConfig N (spIsoTorus L₀ L_s)),
      zeroSliceOctahedralScalarPlaquette z (spIsoPullPerm N π V) =
        zeroSliceOctahedralScalarPlaquette (spIsoPermSite π z) V := by
    intro z V
    have hs_upd0 : spIsoPermSite π (Function.update z 0 0) =
        Function.update (spIsoPermSite π z) 0 0 := by
      ext ρ
      refine Fin.cases ?_ (fun i => ?_) ρ
      · simp
      · rw [spIsoPermSite_succ, Function.update_of_ne (Fin.succ_ne_zero _),
          Function.update_of_ne (Fin.succ_ne_zero _), spIsoPermSite_succ]
    have hinv_re : ∀ W : SUN N, (W⁻¹).1.trace.re = W.1.trace.re := fun W => by
      rw [coe_inv_sun, Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]
    unfold zeroSliceOctahedralScalarPlaquette
    apply congrArg (· / (12 * (N : ℝ)))
    have hterm : ∀ c : CloverIdx,
        (plaquetteHolonomy (spIsoPullPerm N π V) (zeroSliceCloverPlaquette z c)).1.trace.re =
          (plaquetteHolonomy V
            (zeroSliceCloverPlaquette (spIsoPermSite π z) (permCloverIdx π c))).1.trace.re := by
      rintro ⟨⟨⟨i, j⟩, hij⟩, b₁, b₂⟩
      rcases lt_trichotomy (π i) (π j) with hlt | heq | hgt
      · have hhol :
            plaquetteHolonomy (spIsoPullPerm N π V)
                (zeroSliceCloverPlaquette z (⟨(i, j), hij⟩, b₁, b₂)) =
              plaquetteHolonomy V
                (zeroSliceCloverPlaquette (spIsoPermSite π z)
                  (permCloverIdx π (⟨(i, j), hij⟩, b₁, b₂))) := by
          unfold zeroSliceCloverPlaquette plaquetteHolonomy spIsoPullPerm
          simp only [permCloverIdx, Equiv.coe_fn_mk, hlt, ↓reduceIte]
          rw [hs_shift, hs_shift, hs_unshift, hs_unshift, hs_upd0]
          have h1 : ((permOrientedAxes π ⟨(i, j), hij⟩).1.1).succ = (π i).succ :=
            congrArg Fin.succ (min_eq_left (le_of_lt hlt))
          have h2 : ((permOrientedAxes π ⟨(i, j), hij⟩).1.2).succ = (π j).succ :=
            congrArg Fin.succ (max_eq_right (le_of_lt hlt))
          change V (unshiftSiteIf (unshiftSiteIf (Function.update (spIsoPermSite π z) 0 0)
              (π i).succ b₁) (π j).succ b₂, (π i).succ) * _ * _ * _ = _
          rw [h1, h2]; rfl
        rw [hhol]
      · exact absurd (π.injective heq) (ne_of_lt hij)
      · have hnot : ¬ (π i < π j) := not_lt.mpr (le_of_lt hgt)
        have hhol :
            plaquetteHolonomy (spIsoPullPerm N π V)
                (zeroSliceCloverPlaquette z (⟨(i, j), hij⟩, b₁, b₂)) =
              (plaquetteHolonomy V
                (zeroSliceCloverPlaquette (spIsoPermSite π z)
                  (permCloverIdx π (⟨(i, j), hij⟩, b₁, b₂))))⁻¹ := by
          unfold zeroSliceCloverPlaquette plaquetteHolonomy spIsoPullPerm
          simp only [permCloverIdx, Equiv.coe_fn_mk, hnot, ↓reduceIte]
          rw [hs_shift, hs_shift, hs_unshift, hs_unshift, hs_upd0]
          have h1 : ((permOrientedAxes π ⟨(i, j), hij⟩).1.1).succ = (π j).succ :=
            congrArg Fin.succ (min_eq_right (le_of_lt hgt))
          have h2 : ((permOrientedAxes π ⟨(i, j), hij⟩).1.2).succ = (π i).succ :=
            congrArg Fin.succ (max_eq_left (le_of_lt hgt))
          have hne_pij : (π i).succ ≠ (π j).succ :=
            fun h => ne_of_gt hgt (Fin.succ_inj.mp h)
          have hcomm := unshiftSiteIf_comm
            (Function.update (spIsoPermSite π z) 0 0) hne_pij b₁ b₂
          change V (unshiftSiteIf (unshiftSiteIf (Function.update (spIsoPermSite π z) 0 0)
              (π i).succ b₁) (π j).succ b₂, (π i).succ) *
            V (shiftSite (unshiftSiteIf (unshiftSiteIf
              (Function.update (spIsoPermSite π z) 0 0) (π i).succ b₁) (π j).succ b₂)
              (π i).succ, (π j).succ) *
            (V (shiftSite (unshiftSiteIf (unshiftSiteIf
              (Function.update (spIsoPermSite π z) 0 0) (π i).succ b₁) (π j).succ b₂)
              (π j).succ, (π i).succ))⁻¹ *
            (V (unshiftSiteIf (unshiftSiteIf (Function.update (spIsoPermSite π z) 0 0)
              (π i).succ b₁) (π j).succ b₂, (π j).succ))⁻¹ = _
          rw [hcomm, h1, h2]; group
        rw [hhol, hinv_re]
    simp_rw [hterm]
    exact Fintype.sum_equiv (permCloverIdx π) _ _ (fun _ => rfl)
  have hcov : ∀ (z : Site4D (spIsoTorus L₀ L_s)),
      zeroSliceOctahedralScalarPlaquette z (octahedralActConfig ⟨π, ε⟩ U) =
        zeroSliceOctahedralScalarPlaquette (octahedralActSite ⟨π, ε⟩ z) U := by
    intro z
    unfold octahedralActConfig octahedralActSite
    rw [hsign_obs, hperm_obs]
  refine ⟨hcov x, ?_, ?_⟩
  · rw [hcov 0, octahedralActSite_zero]
  · have hsign_corr :
        sliceConnectedCorrelator N (spIsoTorus L₀ L_s) β
            (zeroSliceOctahedralScalarPlaquette (spatialSignReflectSite ε x)) τ =
          sliceConnectedCorrelator N (spIsoTorus L₀ L_s) β
            (zeroSliceOctahedralScalarPlaquette x) τ := by
      unfold spatialSignReflectSite
      cases ε 2 <;> cases ε 1 <;> cases ε 0 <;>
        simp [sliceConnectedCorrelator_zeroSliceOctahedralScalarPlaquette_spatialReflect]
    let y := spatialSignReflectSite ε x
    have hperm_corr :
        sliceConnectedCorrelator N (spIsoTorus L₀ L_s) β
            (zeroSliceOctahedralScalarPlaquette (spIsoPermSite π y)) τ =
          sliceConnectedCorrelator N (spIsoTorus L₀ L_s) β
            (zeroSliceOctahedralScalarPlaquette y) τ := by
      let siteEq : Site4D (spIsoTorus L₀ L_s) ≃ Site4D (spIsoTorus L₀ L_s) :=
        { toFun := spIsoPermSite π
          invFun := spIsoPermSite π.symm
          left_inv := fun w => by
            ext ρ; refine Fin.cases (by simp) (fun i => ?_) ρ
            rw [spIsoPermSite_succ, Equiv.symm_symm, spIsoPermSite_succ, π.symm_apply_apply]
          right_inv := fun w => by
            ext ρ; refine Fin.cases (by simp) (fun i => ?_) ρ
            rw [spIsoPermSite_succ, spIsoPermSite_succ, Equiv.symm_symm, π.apply_symm_apply] }
      let linkEq : Link4D (spIsoTorus L₀ L_s) ≃ Link4D (spIsoTorus L₀ L_s) :=
        Equiv.prodCongr siteEq (spatialAxisPerm π)
      let pullEq : GaugeConfig N (spIsoTorus L₀ L_s) ≃ᵐ GaugeConfig N (spIsoTorus L₀ L_s) :=
        MeasurableEquiv.piCongrLeft (fun _ : Link4D (spIsoTorus L₀ L_s) => SUN N) linkEq.symm
      have hpull_eq : ∀ V : GaugeConfig N (spIsoTorus L₀ L_s),
          pullEq V = spIsoPullPerm N π V := by
        intro V; funext ⟨w, μ⟩
        simp only [pullEq, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply,
          Equiv.symm_symm, linkEq, Equiv.prodCongr_apply, Prod.map_apply, siteEq,
          spIsoPullPerm, eqRec_eq_cast, cast_eq]
        rfl
      let ePlaq : Plaquette4D (spIsoTorus L₀ L_s) ≃ Plaquette4D (spIsoTorus L₀ L_s) :=
        { toFun := fun p =>
            let q' := permOrientedAxes (spatialAxisPerm π) ⟨p.1.2, p.2⟩
            ⟨(siteEq p.1.1, q'.1), q'.2⟩
          invFun := fun p' =>
            let q := (permOrientedAxes (spatialAxisPerm π)).symm ⟨p'.1.2, p'.2⟩
            ⟨(siteEq.symm p'.1.1, q.1), q.2⟩
          left_inv := fun p => by
            rcases p with ⟨⟨w, pair⟩, h⟩; ext1
            simp only [Prod.mk.injEq, Equiv.symm_apply_apply, true_and]
            exact congrArg Subtype.val ((permOrientedAxes (spatialAxisPerm π)).left_inv ⟨pair, h⟩)
          right_inv := fun p' => by
            rcases p' with ⟨⟨w', pair'⟩, h'⟩; ext1
            simp only [Prod.mk.injEq, Equiv.apply_symm_apply, true_and]
            exact congrArg Subtype.val ((permOrientedAxes (spatialAxisPerm π)).right_inv ⟨pair', h'⟩) }
      have hact : ∀ V : GaugeConfig N (spIsoTorus L₀ L_s),
          wilsonAction β (pullEq V) = wilsonAction β V := by
        intro V
        rw [hpull_eq V]
        have hinv_re : ∀ W : SUN N, (W⁻¹).1.trace.re = W.1.trace.re := fun W => by
          rw [coe_inv_sun, Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]
        unfold wilsonAction
        apply congrArg (β * ·)
        have htr : ∀ p : Plaquette4D (spIsoTorus L₀ L_s),
            (plaquetteHolonomy (spIsoPullPerm N π V) p).1.trace.re =
              (plaquetteHolonomy V (ePlaq p)).1.trace.re := by
          rintro ⟨⟨w, ⟨μ, ν⟩⟩, hμν⟩
          rcases lt_trichotomy (spatialAxisPerm π μ) (spatialAxisPerm π ν) with hlt | heq | hgt
          · have hhol : plaquetteHolonomy (spIsoPullPerm N π V) ⟨(w, (μ, ν)), hμν⟩ =
                plaquetteHolonomy V (ePlaq ⟨(w, (μ, ν)), hμν⟩) := by
              unfold plaquetteHolonomy spIsoPullPerm
              dsimp only
              rw [hs_shift, hs_shift]
              have hp1 : (ePlaq ⟨(w, (μ, ν)), hμν⟩).1.1 = spIsoPermSite π w := rfl
              have hp2 : (ePlaq ⟨(w, (μ, ν)), hμν⟩).1.2.1 = spatialAxisPerm π μ :=
                min_eq_left (le_of_lt hlt)
              have hp3 : (ePlaq ⟨(w, (μ, ν)), hμν⟩).1.2.2 = spatialAxisPerm π ν :=
                max_eq_right (le_of_lt hlt)
              rw [hp1, hp2, hp3]
            rw [hhol]
          · exact absurd ((spatialAxisPerm π).injective heq) (ne_of_lt hμν)
          · have hhol : plaquetteHolonomy (spIsoPullPerm N π V) ⟨(w, (μ, ν)), hμν⟩ =
                (plaquetteHolonomy V (ePlaq ⟨(w, (μ, ν)), hμν⟩))⁻¹ := by
              unfold plaquetteHolonomy spIsoPullPerm
              dsimp only
              rw [hs_shift, hs_shift]
              have hp1 : (ePlaq ⟨(w, (μ, ν)), hμν⟩).1.1 = spIsoPermSite π w := rfl
              have hp2 : (ePlaq ⟨(w, (μ, ν)), hμν⟩).1.2.1 = spatialAxisPerm π ν :=
                min_eq_right (le_of_lt hgt)
              have hp3 : (ePlaq ⟨(w, (μ, ν)), hμν⟩).1.2.2 = spatialAxisPerm π μ :=
                max_eq_left (le_of_lt hgt)
              rw [hp1, hp2, hp3]; group
            rw [hhol, hinv_re]
        simp_rw [htr]
        exact Fintype.sum_equiv ePlaq _ _ (fun _ => rfl)
      have hexp_perm : ∀ f : GaugeConfig N (spIsoTorus L₀ L_s) → ℝ,
          wilsonExpectation N (spIsoTorus L₀ L_s) β f =
            wilsonExpectation N (spIsoTorus L₀ L_s) β (fun V => f (spIsoPullPerm N π V)) := by
        intro f
        have hmp : MeasurePreserving pullEq
            (configHaar N (spIsoTorus L₀ L_s)) (configHaar N (spIsoTorus L₀ L_s)) :=
          measurePreserving_piCongrLeft (fun _ : Link4D (spIsoTorus L₀ L_s) => sunHaar N) linkEq.symm
        unfold wilsonExpectation
        congr 1
        rw [← hmp.integral_comp' (fun V => f V * boltzmannWeight β V)]
        refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
        dsimp only; unfold boltzmannWeight; rw [hact V, hpull_eq V]
      have hshift : ∀ V : GaugeConfig N (spIsoTorus L₀ L_s),
          timeShiftConfig (τ : ZMod (spIsoTorus L₀ L_s 0)) (spIsoPullPerm N π V) =
            spIsoPullPerm N π (timeShiftConfig (τ : ZMod (spIsoTorus L₀ L_s 0)) V) := by
        intro V; funext ⟨w, μ⟩
        unfold spIsoPullPerm
        rw [timeShiftConfig_apply, timeShiftConfig_apply]
        apply congrArg (fun z => V (z, spatialAxisPerm π μ))
        ext ρ
        refine Fin.cases ?_ (fun i => ?_) ρ
        · simp [timeShiftSite]
        · dsimp only
          rw [spIsoPermSite_succ]
          unfold timeShiftSite
          rw [Function.update_of_ne (Fin.succ_ne_zero _),
            Function.update_of_ne (Fin.succ_ne_zero _), spIsoPermSite_succ]
      have hmean :
          wilsonExpectation N (spIsoTorus L₀ L_s) β (zeroSliceOctahedralScalarPlaquette y) =
            wilsonExpectation N (spIsoTorus L₀ L_s) β
              (zeroSliceOctahedralScalarPlaquette (spIsoPermSite π y)) := by
        rw [hexp_perm]
        congr 1; funext V; exact hperm_obs y V
      symm
      unfold sliceConnectedCorrelator
      rw [hexp_perm, hmean]
      apply congrArg (wilsonExpectation N (spIsoTorus L₀ L_s) β)
      funext V
      rw [hshift V, hperm_obs y V, hperm_obs y _]
    unfold octahedralActSite
    exact hperm_corr.trans hsign_corr

/-- **4D-Volume-Uniform All-Coupling (`β > 0`) Unit-Step Positive-Time Lower Bound for
`zeroSliceOctahedralScalarPlaquette`**:
On **every** even-time 4D periodic torus `L` (`L 0 = 2 * M`, `2 ≤ M`) at **every** coupling `0 < β`
and `1 ≤ N`, the 12-plaquette `O_h`-symmetric clover observable satisfies
`(C_{\mathrm{oct}}(0))² ≤ e^{144 β} (2 + 768 N⁶ / β⁴) C_{\mathrm{oct}}(1)`
with constants **completely independent of the 4D torus dimensions `L 0, L 1, L 2, L 3`**. -/
theorem zeroSliceOctahedralScalarPlaquette_correlator_zero_sq_le_one {N : ℕ} (hN : 1 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    {β : ℝ} (hβ : 0 < β) (x : Site4D L) :
    (sliceConnectedCorrelator N L β (zeroSliceOctahedralScalarPlaquette x) 0) ^ 2 ≤
      Real.exp (144 * β) * (2 + 768 * (N : ℝ) ^ 6 / β ^ 4) *
        sliceConnectedCorrelator N L β (zeroSliceOctahedralScalarPlaquette x) 1 := by
  have : Nonempty CloverIdx := ⟨(⟨(0, 1), by decide⟩, false, false)⟩
  have h := plaquetteAvg_correlator_zero_sq_le_one (N := N) hN heven hM2 hβ
    (ι := CloverIdx)
    (fun c => zeroSliceCloverPlaquette x c)
    (fun c => by
      dsimp only [zeroSliceCloverPlaquette, unshiftSiteIf]
      have hμ : c.1.1.1.succ ≠ (0 : Fin 4) := Fin.succ_ne_zero _
      have hν : c.1.1.2.succ ≠ (0 : Fin 4) := Fin.succ_ne_zero _
      cases c.2.2 <;> cases c.2.1 <;>
        simp [Function.update_of_ne hμ.symm, Function.update_of_ne hν.symm])
    (fun c => Fin.succ_ne_zero c.1.1.1)
  dsimp only at h
  have hcard12 : (Fintype.card CloverIdx : ℝ) = 12 := by
    exact_mod_cast card_cloverIdx
  have hO_eq :
      (fun U : GaugeConfig N L =>
        (∑ c : CloverIdx,
          (plaquetteHolonomy U (zeroSliceCloverPlaquette x c)).1.trace.re) /
          ((Fintype.card CloverIdx : ℝ) * (N : ℝ))) =
      zeroSliceOctahedralScalarPlaquette x := by
    funext U
    unfold zeroSliceOctahedralScalarPlaquette
    rw [hcard12]
  have h144 : 12 * (12 : ℝ) * β = 144 * β := by ring
  rwa [hO_eq, hcard12, h144] at h

/-- **4D-Volume-Uniform Zero-Time Variance Lower Bound for `zeroSliceOctahedralScalarPlaquette`**:
Conditioning on all links outside the single outer-rim spatial link
`e₁ = (shiftSite (update x 0 0) 1, 2)` (which belongs to `c₀ = ((0, 1), false, false)` and is
disjoint from all 11 other clover plaquettes whenever `∀ i : Fin 3, 3 ≤ L i.succ`) proves
`(1 / 144 : ℝ) * Real.exp (-12 * β) * haarTraceVariance N ≤
  sliceConnectedCorrelator N L β (zeroSliceOctahedralScalarPlaquette x) 0 ≤ 1`
uniformly across all 4D periodic tori `L` (`2 ≤ L 0`, `∀ i : Fin 3, 3 ≤ L i.succ`), `N ≥ 2`, and
`0 ≤ β`. -/
private theorem haarTraceVariance_le_mul_right_sq_oct {N : ℕ} (W : SUN N) (c : ℝ) :
    haarTraceVariance N ≤
      ∫ V : SUN N, ((V * W).1.trace.re / (N : ℝ) - c) ^ 2 ∂(sunHaar N) := by
  let f : SUN N → ℝ := fun M => M.1.trace.re / (N : ℝ)
  have hf_cont : Continuous f :=
    (Complex.continuous_re.comp (continuous_subtype_val.matrix_trace)).div_const _
  have hshift :=
    MeasureTheory.integral_mul_right_eq_self (μ := sunHaar N) (fun M : SUN N => (f M - c) ^ 2) W
  dsimp only [f] at hshift
  rw [hshift]
  set m₀ : ℝ := ∫ M' : SUN N, f M' ∂(sunHaar N)
  have hf_int : MeasureTheory.Integrable f (sunHaar N) :=
    hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmean_zero : ∫ M : SUN N, (f M - m₀) ∂(sunHaar N) = 0 := by
    rw [MeasureTheory.integral_sub hf_int (MeasureTheory.integrable_const m₀),
      MeasureTheory.integral_const]
    simp [MeasureTheory.Measure.real, m₀, f]
  let g₁ : SUN N → ℝ := fun M => (f M - m₀) ^ 2
  let g₂ : SUN N → ℝ := fun _ => (m₀ - c) ^ 2
  let g₃ : SUN N → ℝ := fun M => (2 * (m₀ - c)) * (f M - m₀)
  have hg₁_int : MeasureTheory.Integrable g₁ (sunHaar N) :=
    ((hf_cont.sub continuous_const).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hg₂_int : MeasureTheory.Integrable g₂ (sunHaar N) :=
    MeasureTheory.integrable_const _
  have hg₃_int : MeasureTheory.Integrable g₃ (sunHaar N) :=
    (continuous_const.mul (hf_cont.sub continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let g₁₂ : SUN N → ℝ := fun M => g₁ M + g₂ M
  have hg₁₂_int : MeasureTheory.Integrable g₁₂ (sunHaar N) := hg₁_int.add hg₂_int
  have hdecomp : (fun M : SUN N => (f M - c) ^ 2) = fun M => g₁₂ M + g₃ M := by
    funext M; dsimp only [g₁₂, g₁, g₂, g₃]; ring
  have hint_eq :
      ∫ M : SUN N, (f M - c) ^ 2 ∂(sunHaar N) =
        haarTraceVariance N + (sunHaar N).real Set.univ • (m₀ - c) ^ 2 := by
    rw [hdecomp, MeasureTheory.integral_add hg₁₂_int hg₃_int]
    dsimp only [g₁₂]
    rw [MeasureTheory.integral_add hg₁_int hg₂_int]
    have hg₃_zero : ∫ M : SUN N, g₃ M ∂(sunHaar N) = 0 := by
      dsimp only [g₃]
      rw [MeasureTheory.integral_const_mul, hmean_zero, mul_zero]
    rw [hg₃_zero, add_zero]
    dsimp only [g₂]
    rw [MeasureTheory.integral_const]
    rfl
  change haarTraceVariance N ≤ ∫ M : SUN N, (f M - c) ^ 2 ∂(sunHaar N)
  rw [hint_eq]
  have hconst_nn : 0 ≤ (sunHaar N).real Set.univ • (m₀ - c) ^ 2 := by
    simp [MeasureTheory.Measure.real, sq_nonneg]
  linarith

theorem zeroSliceOctahedralScalarPlaquette_correlator_zero_ge_volumeUniform
    {N : ℕ} (hN : 2 ≤ N) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hL0 : 2 ≤ L 0) (hLs : ∀ i : Fin 3, 3 ≤ L i.succ)
    {β : ℝ} (hβ : 0 ≤ β) (x : Site4D L) :
    (1 / 144 : ℝ) * Real.exp (-12 * β) * haarTraceVariance N ≤
        sliceConnectedCorrelator N L β (zeroSliceOctahedralScalarPlaquette x) 0 ∧
      sliceConnectedCorrelator N L β (zeroSliceOctahedralScalarPlaquette x) 0 ≤ 1 := by
  have hL : ∀ μ : Fin 4, 2 ≤ L μ := by
    intro μ; refine Fin.cases hL0 (fun i => le_trans (by decide : 2 ≤ 3) (hLs i)) μ
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let P : GaugeConfig N L → ℝ := zeroSliceOctahedralScalarPlaquette x
  have hP_cont : Continuous P := continuous_zeroSliceOctahedralScalarPlaquette x
  set μP : ℝ := wilsonExpectation N L β P
  have hexp_mono : ∀ {f g : GaugeConfig N L → ℝ}, Continuous f → Continuous g →
      (∀ U, f U ≤ g U) → wilsonExpectation N L β f ≤ wilsonExpectation N L β g := by
    intro f g hf hg hle
    unfold wilsonExpectation
    refine div_le_div_of_nonneg_right ?_ (le_of_lt (partitionFunction_pos N L β))
    exact integral_mono
      ((hf.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      ((hg.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      fun U => mul_le_mul_of_nonneg_right (hle U) (le_of_lt (boltzmannWeight_pos β U))
  have hhaar_shift := fun (W : SUN N) (c : ℝ) => haarTraceVariance_le_mul_right_sq_oct W c
  have hcorr0 :
      sliceConnectedCorrelator N L β P 0 =
        wilsonExpectation N L β (fun U => (P U - μP) ^ 2) := by
    unfold sliceConnectedCorrelator
    have hcast : ((0 : ℕ) : ZMod (L 0)) = 0 := Nat.cast_zero
    simp_rw [hcast, timeShiftConfig_zero, sq]
    rfl
  have habs_P_le1 : ∀ U : GaugeConfig N L, |P U| ≤ 1 := by
    intro U
    dsimp only [P, zeroSliceOctahedralScalarPlaquette]
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 12 * (N : ℝ)),
      div_le_one (by positivity : (0 : ℝ) < 12 * (N : ℝ))]
    calc
      |∑ c : CloverIdx,
          (plaquetteHolonomy U (zeroSliceCloverPlaquette x c)).1.trace.re|
          ≤ ∑ c : CloverIdx,
              |(plaquetteHolonomy U (zeroSliceCloverPlaquette x c)).1.trace.re| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _c : CloverIdx, (N : ℝ) :=
            Finset.sum_le_sum fun c _ =>
              abs_re_trace_le_dim_of_mem_unitaryGroup
                ((Matrix.mem_specialUnitaryGroup_iff.mp
                  (plaquetteHolonomy U (zeroSliceCloverPlaquette x c)).2).1)
      _ = (Fintype.card CloverIdx : ℝ) * (N : ℝ) := by simp
      _ = 12 * (N : ℝ) := by rw [card_cloverIdx]; norm_num
  refine ⟨?_, ?_⟩
  · let c0 : CloverIdx := (⟨(0, 1), by decide⟩, false, false)
    let p₀ : Plaquette4D L := zeroSliceCloverPlaquette x c0
    let e₁ : Link4D L := plaquetteBoundaryLinks p₀ 1
    let Q : GaugeConfig N L → ℝ := linkGibbsUpdate e₁ β P
    have hQ_cont : Continuous Q := continuous_linkGibbsUpdate e₁ β hP_cont
    let H : GaugeConfig N L → ℝ := fun U => (P U - Q U) ^ 2
    have hH_cont : Continuous H := (hP_cont.sub hQ_cont).pow 2
    have hcross_eq :
        wilsonExpectation N L β (fun U => Q U * (Q U - μP)) =
          wilsonExpectation N L β (fun U => P U * (Q U - μP)) :=
      wilsonExpectation_linkGibbsUpdate_mul e₁ β hP_cont (hQ_cont.sub continuous_const)
        fun U V => congrArg (· - μP) (linkGibbsUpdate_update_self e₁ β P U V)
    have htot_var :
        wilsonExpectation N L β H ≤ sliceConnectedCorrelator N L β P 0 := by
      rw [hcorr0]
      have hdecomp :
          (fun U => (P U - μP) ^ 2) =
            fun U =>
              (H U + (Q U - μP) ^ 2) +
                (2 * (P U * (Q U - μP)) + (-2) * (Q U * (Q U - μP))) := by
        funext U; dsimp only [H]; ring
      rw [hdecomp,
        wilsonExpectation_add β
          (f := fun U => H U + (Q U - μP) ^ 2)
          (g := fun U => 2 * (P U * (Q U - μP)) + -2 * (Q U * (Q U - μP)))
          (hH_cont.add ((hQ_cont.sub continuous_const).pow 2))
          ((continuous_const.mul (hP_cont.mul (hQ_cont.sub continuous_const))).add
            (continuous_const.mul (hQ_cont.mul (hQ_cont.sub continuous_const)))),
        wilsonExpectation_add β
          (f := H) (g := fun U => (Q U - μP) ^ 2)
          hH_cont ((hQ_cont.sub continuous_const).pow 2),
        wilsonExpectation_add β
          (f := fun U => 2 * (P U * (Q U - μP)))
          (g := fun U => -2 * (Q U * (Q U - μP)))
          (continuous_const.mul (hP_cont.mul (hQ_cont.sub continuous_const)))
          (continuous_const.mul (hQ_cont.mul (hQ_cont.sub continuous_const))),
        wilsonExpectation_const_mul, wilsonExpectation_const_mul, hcross_eq]
      have hQsq_nn : 0 ≤ wilsonExpectation N L β (fun U => (Q U - μP) ^ 2) := by
        have h0 : (0 : ℝ) = wilsonExpectation N L β (fun _ => (0 : ℝ)) :=
          (wilsonExpectation_const β 0).symm
        rw [h0]
        exact hexp_mono continuous_const ((hQ_cont.sub continuous_const).pow 2) fun _ => sq_nonneg _
      linarith
    have htower : wilsonExpectation N L β H =
        wilsonExpectation N L β (linkGibbsUpdate e₁ β H) :=
      (wilsonExpectation_linkGibbsUpdate e₁ β hH_cont).symm
    have hz_add1_ne : ∀ (i : Fin 3) (z : ZMod (L i.succ)), z + 1 ≠ z := by
      intro i z hc
      have h10 : (1 : ZMod (L i.succ)) = 0 := by
        have := congrArg (· - z) hc; ring_nf at this; exact this
      have hv := congrArg ZMod.val h10
      have hLi := hLs i
      rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hv
      omega
    have hz_sub1_ne_add1 : ∀ (i : Fin 3) (z : ZMod (L i.succ)), z - 1 ≠ z + 1 := by
      intro i z hc
      have h20 : (2 : ZMod (L i.succ)) = 0 := by
        have := congrArg (fun w => (z + 1) - w) hc
        have h1 : (z + 1) - (z - 1) = (2 : ZMod (L i.succ)) := by ring
        have h2 : (z + 1) - (z + 1) = (0 : ZMod (L i.succ)) := by ring
        rw [h1, h2] at this
        exact this
      have hv := congrArg ZMod.val h20
      have hLi := hLs i
      have hv2 : ((2 : ℕ) : ZMod (L i.succ)).val = 2 := ZMod.val_natCast_of_lt (by omega)
      rw [ZMod.val_zero] at hv
      exact absurd (hv2.symm.trans hv) (by omega)
    have hnot_mem_other : ∀ c : CloverIdx, c ≠ c0 →
        e₁ ∉ boundaryFinset (zeroSliceCloverPlaquette x c) := by
      rintro ⟨⟨⟨a, b⟩, hab⟩, b₁, b₂⟩ hne hmem
      rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
      have he₁_def : e₁ = (shiftSite (Function.update x 0 0) 1, (2 : Fin 4)) := rfl
      rw [he₁_def] at hj
      fin_cases a <;> fin_cases b
      · exact absurd hab (by decide)
      · -- `(a, b) = (0, 1)` (`(μ, ν) = (1, 2)`): check `j : Fin 4`
        fin_cases j
        · have hd := congrArg Prod.snd hj
          dsimp [plaquetteBoundaryLinks, zeroSliceCloverPlaquette] at hd
          exact absurd hd (by decide)
        · -- `j = 1`: `(shiftSite base 1, 2) = (shiftSite y₀ 1, 2)` forces `b₁ = false, b₂ = false`
          have hs1 := congrArg (fun e : Link4D L => e.1 ((0 : Fin 3).succ)) hj
          have hs2 := congrArg (fun e : Link4D L => e.1 ((1 : Fin 3).succ)) hj
          dsimp [plaquetteBoundaryLinks, zeroSliceCloverPlaquette, shiftSite, unshiftSiteIf] at hs1 hs2
          cases hb1 : b₁
          · cases hb2 : b₂
            · exact hne (by subst hb1 hb2; rfl)
            · subst hb1 hb2
              simp only [↓reduceIte, Bool.false_eq_true, Function.update_self,
                Function.update_of_ne (by decide : (2 : Fin 4) ≠ 1)] at hs2
              have hs2' : (Function.update x 0 0) ((1 : Fin 3).succ) - 1 =
                  (Function.update x 0 0) ((1 : Fin 3).succ) := hs2
              exact hz_add1_ne 1 ((Function.update x 0 0) ((1 : Fin 3).succ) - 1) (by
                calc ((Function.update x 0 0) ((1 : Fin 3).succ) - 1) + 1
                    = (Function.update x 0 0) ((1 : Fin 3).succ) := by ring
                  _ = (Function.update x 0 0) ((1 : Fin 3).succ) - 1 := hs2'.symm)
          · subst hb1
            cases hb2 : b₂ <;>
              { subst hb2
                simp only [↓reduceIte, Bool.false_eq_true, Function.update_self,
                  Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2)] at hs1
                have hsub : ((Function.update x 0 0) 1 - 1) + 1 = (Function.update x 0 0) 1 := by ring
                rw [hsub] at hs1
                exact hz_add1_ne 0 ((Function.update x 0 0) 1) hs1.symm }
        · have hd := congrArg Prod.snd hj
          dsimp [plaquetteBoundaryLinks, zeroSliceCloverPlaquette] at hd
          exact absurd hd (by decide)
        · -- `j = 3`: `(base, 2)` has coord `1` equal to `y₀ 1` or `y₀ 1 - 1`, never `y₀ 1 + 1`
          have hs1 := congrArg (fun e : Link4D L => e.1 ((0 : Fin 3).succ)) hj
          dsimp [plaquetteBoundaryLinks, zeroSliceCloverPlaquette, shiftSite, unshiftSiteIf] at hs1
          cases hb1 : b₁ <;> cases hb2 : b₂ <;>
            { subst hb1 hb2
              simp only [↓reduceIte, Bool.false_eq_true, Function.update_self,
                Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2)] at hs1
              first
              | exact hz_add1_ne 0 ((Function.update x 0 0) 1) hs1.symm
              | exact hz_sub1_ne_add1 0 ((Function.update x 0 0) 1) hs1 }
      · -- `(a, b) = (0, 2)`: directions `1` and `3`, neither is `2`
        fin_cases j <;>
          { have hd := congrArg Prod.snd hj
            dsimp [plaquetteBoundaryLinks, zeroSliceCloverPlaquette] at hd
            exact absurd hd (by decide) }
      · exact absurd hab (by decide)
      · exact absurd hab (by decide)
      · -- `(a, b) = (1, 2)`: directions `2` and `3`, coord `1` is always `(update x 0 0) 1`
        fin_cases j <;>
          { have hs1 := congrArg (fun e : Link4D L => e.1 ((0 : Fin 3).succ)) hj
            dsimp [plaquetteBoundaryLinks, zeroSliceCloverPlaquette, shiftSite, unshiftSiteIf] at hs1
            cases hb1 : b₁ <;> cases hb2 : b₂ <;>
              { subst hb1 hb2
                simp only [↓reduceIte, Bool.false_eq_true, Function.update_self,
                  Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2),
                  Function.update_of_ne (by decide : (1 : Fin 4) ≠ 3)] at hs1
                exact hz_add1_ne 0 ((Function.update x 0 0) 1) hs1.symm } }
      · exact absurd hab (by decide)
      · exact absurd hab (by decide)
      · exact absurd hab (by decide)
    have hpt_lb : ∀ U : GaugeConfig N L,
        (1 / 144 : ℝ) * Real.exp (-12 * β) * haarTraceVariance N ≤ linkGibbsUpdate e₁ β H U := by
      intro U
      have hker_bounds : ∀ V : SUN N,
          Real.exp (-12 * β) ≤ linkLocalKernel e₁ β U V ∧
            linkLocalKernel e₁ β U V ≤ 1 := by
        intro V
        have hsum_bounds :
            0 ≤ ∑ p ∈ incidentPlaquettes e₁,
                (1 - ((plaquetteHolonomy (Function.update U e₁ V) p).1.trace.re) / (N : ℝ)) ∧
              ∑ p ∈ incidentPlaquettes e₁,
                (1 - ((plaquetteHolonomy (Function.update U e₁ V) p).1.trace.re) / (N : ℝ)) ≤
                12 := by
          refine ⟨Finset.sum_nonneg fun p _ => ?_, ?_⟩
          · have habs := abs_re_trace_le_dim_of_mem_unitaryGroup
              ((Matrix.mem_specialUnitaryGroup_iff.mp
                (plaquetteHolonomy (Function.update U e₁ V) p).2).1)
            have hle : ((plaquetteHolonomy (Function.update U e₁ V) p).1.trace.re) / (N : ℝ) ≤ 1 :=
              (div_le_one hNr_pos).mpr (abs_le.mp habs).2
            linarith
          · calc
              ∑ p ∈ incidentPlaquettes e₁,
                  (1 - ((plaquetteHolonomy (Function.update U e₁ V) p).1.trace.re) / (N : ℝ))
                  ≤ ∑ _p ∈ incidentPlaquettes e₁, (2 : ℝ) := by
                    refine Finset.sum_le_sum fun p _ => ?_
                    have habs := abs_re_trace_le_dim_of_mem_unitaryGroup
                      ((Matrix.mem_specialUnitaryGroup_iff.mp
                        (plaquetteHolonomy (Function.update U e₁ V) p).2).1)
                    have hge : (-1 : ℝ) ≤
                        ((plaquetteHolonomy (Function.update U e₁ V) p).1.trace.re) / (N : ℝ) := by
                      rw [le_div_iff₀ hNr_pos]
                      linarith [(abs_le.mp habs).1]
                    linarith
              _ = ((incidentPlaquettes e₁).card : ℝ) * 2 := by simp
              _ ≤ 6 * 2 := by
                  have h6 : ((incidentPlaquettes e₁).card : ℝ) ≤ 6 := by
                    exact_mod_cast card_incidentPlaquettes_le_six e₁
                  linarith
              _ = 12 := by norm_num
        unfold linkLocalKernel linkLocalAction
        refine ⟨Real.exp_le_exp.mpr (by nlinarith [hsum_bounds.2]),
          Real.exp_le_one_iff.mpr (by nlinarith [hsum_bounds.1])⟩
      have hden_pos : 0 < linkLocalDenom e₁ β U := linkLocalDenom_pos e₁ β U
      have hden_le1 : linkLocalDenom e₁ β U ≤ 1 := by
        unfold linkLocalDenom
        calc
          ∫ V : SUN N, linkLocalKernel e₁ β U V ∂(sunHaar N)
              ≤ ∫ _V : SUN N, (1 : ℝ) ∂(sunHaar N) :=
                integral_mono
                  ((continuous_linkLocalKernel_right e₁ β U).integrable_of_hasCompactSupport
                    (HasCompactSupport.of_compactSpace _))
                  (integrable_const 1) fun V => (hker_bounds V).2
          _ = 1 := by simp [Measure.real]
      have hcU : Continuous (fun V : SUN N => Function.update U e₁ V) := by
        refine continuous_pi fun e => ?_
        by_cases h : e = e₁
        · rw [h]
          have hfn : (fun V : SUN N => Function.update U e₁ V e₁) = id :=
            funext fun V => Function.update_self e₁ V U
          rw [hfn]; exact continuous_id
        · have hfn : (fun V : SUN N => Function.update U e₁ V e) = fun _ => U e :=
            funext fun V => Function.update_of_ne h V U
          rw [hfn]; exact continuous_const
      have hHU_eq : ∀ V : SUN N,
          H (Function.update U e₁ V) = (P (Function.update U e₁ V) - Q U) ^ 2 := by
        intro V; dsimp only [H, Q]; rw [linkGibbsUpdate_update_self]
      have hinj := plaquetteBoundaryLinks_injective hL p₀
      have hne0 : plaquetteBoundaryLinks p₀ 0 ≠ e₁ := fun h =>
        absurd (hinj h) (show (0 : Fin 4) ≠ 1 by decide)
      have hne2 : plaquetteBoundaryLinks p₀ 2 ≠ e₁ := fun h =>
        absurd (hinj h) (show (2 : Fin 4) ≠ 1 by decide)
      have hne3 : plaquetteBoundaryLinks p₀ 3 ≠ e₁ := fun h =>
        absurd (hinj h) (show (3 : Fin 4) ≠ 1 by decide)
      let W : SUN N :=
        (U (plaquetteBoundaryLinks p₀ 2))⁻¹ *
          (U (plaquetteBoundaryLinks p₀ 3))⁻¹ *
          U (plaquetteBoundaryLinks p₀ 0)
      let c_rest : ℝ :=
        (∑ c ∈ (Finset.univ : Finset CloverIdx).erase c0,
          (plaquetteHolonomy U (zeroSliceCloverPlaquette x c)).1.trace.re) / (12 * (N : ℝ))
      have hPU_eq : ∀ V : SUN N,
          P (Function.update U e₁ V) =
            c_rest + (1 / 12 : ℝ) * ((V * W).1.trace.re / (N : ℝ)) := by
        intro V
        dsimp only [P, zeroSliceOctahedralScalarPlaquette, c_rest]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c0)]
        have hother_eq :
            (∑ c ∈ (Finset.univ : Finset CloverIdx).erase c0,
              (plaquetteHolonomy (Function.update U e₁ V)
                (zeroSliceCloverPlaquette x c)).1.trace.re) =
            ∑ c ∈ (Finset.univ : Finset CloverIdx).erase c0,
              (plaquetteHolonomy U (zeroSliceCloverPlaquette x c)).1.trace.re := by
          refine Finset.sum_congr rfl fun c hc => ?_
          rw [plaquetteHolonomy_update_of_not_mem_boundaryFinset
            (hnot_mem_other c (Finset.ne_of_mem_erase hc))]
        rw [hother_eq]
        have hhol12 :
            (plaquetteHolonomy (Function.update U e₁ V) p₀).1.trace = (V * W).1.trace := by
          have hmul : plaquetteHolonomy (Function.update U e₁ V) p₀ =
              U (plaquetteBoundaryLinks p₀ 0) * V *
                (U (plaquetteBoundaryLinks p₀ 2))⁻¹ *
                (U (plaquetteBoundaryLinks p₀ 3))⁻¹ := by
            change Function.update U e₁ V (plaquetteBoundaryLinks p₀ 0) *
                Function.update U e₁ V e₁ *
                (Function.update U e₁ V (plaquetteBoundaryLinks p₀ 2))⁻¹ *
                (Function.update U e₁ V (plaquetteBoundaryLinks p₀ 3))⁻¹ = _
            rw [Function.update_of_ne hne0, Function.update_self,
              Function.update_of_ne hne2, Function.update_of_ne hne3]
          rw [hmul]
          change ((U (plaquetteBoundaryLinks p₀ 0)).1 * V.1 *
              ((U (plaquetteBoundaryLinks p₀ 2))⁻¹).1 *
              ((U (plaquetteBoundaryLinks p₀ 3))⁻¹).1).trace =
            (V.1 * (((U (plaquetteBoundaryLinks p₀ 2))⁻¹).1 *
              ((U (plaquetteBoundaryLinks p₀ 3))⁻¹).1 *
              (U (plaquetteBoundaryLinks p₀ 0)).1)).trace
          have hassoc :
              (U (plaquetteBoundaryLinks p₀ 0)).1 * V.1 *
                ((U (plaquetteBoundaryLinks p₀ 2))⁻¹).1 *
                ((U (plaquetteBoundaryLinks p₀ 3))⁻¹).1 =
              (U (plaquetteBoundaryLinks p₀ 0)).1 *
                (V.1 * (((U (plaquetteBoundaryLinks p₀ 2))⁻¹).1 *
                  ((U (plaquetteBoundaryLinks p₀ 3))⁻¹).1)) := by
            simp only [Matrix.mul_assoc]
          rw [hassoc, Matrix.trace_mul_comm]
          simp only [Matrix.mul_assoc]
        change ((plaquetteHolonomy (Function.update U e₁ V) p₀).1.trace.re + _) / (12 * (N : ℝ)) = _
        rw [hhol12]
        ring
      have hnum_ge :
          (1 / 144 : ℝ) * Real.exp (-12 * β) * haarTraceVariance N ≤
            ∫ V : SUN N, H (Function.update U e₁ V) * linkLocalKernel e₁ β U V ∂(sunHaar N) := by
        calc
          (1 / 144 : ℝ) * Real.exp (-12 * β) * haarTraceVariance N
              = (Real.exp (-12 * β) * (1 / 144 : ℝ)) * haarTraceVariance N := by ring
          _ ≤ (Real.exp (-12 * β) * (1 / 144 : ℝ)) *
                ∫ V : SUN N,
                  ((V * W).1.trace.re / (N : ℝ) - 12 * (Q U - c_rest)) ^ 2 ∂(sunHaar N) :=
              mul_le_mul_of_nonneg_left (hhaar_shift W (12 * (Q U - c_rest))) (by positivity)
          _ = ∫ V : SUN N,
                Real.exp (-12 * β) * (P (Function.update U e₁ V) - Q U) ^ 2 ∂(sunHaar N) := by
                rw [← integral_const_mul]
                refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
                dsimp only; rw [hPU_eq V]; ring
          _ ≤ ∫ V : SUN N, H (Function.update U e₁ V) * linkLocalKernel e₁ β U V ∂(sunHaar N) := by
                refine integral_mono
                  ((continuous_const.mul (((hP_cont.comp hcU).sub continuous_const).pow 2)).integrable_of_hasCompactSupport
                    (HasCompactSupport.of_compactSpace _))
                  (((hH_cont.comp hcU).mul (continuous_linkLocalKernel_right e₁ β U)).integrable_of_hasCompactSupport
                    (HasCompactSupport.of_compactSpace _)) fun V => ?_
                rw [hHU_eq V, mul_comm (Real.exp (-12 * β))]
                exact mul_le_mul_of_nonneg_left (hker_bounds V).1 (sq_nonneg _)
      unfold linkGibbsUpdate
      have hnum_nn : 0 ≤ (1 / 144 : ℝ) * Real.exp (-12 * β) * haarTraceVariance N :=
        mul_nonneg (by positivity) (le_of_lt (haarTraceVariance_pos hN))
      calc
        (1 / 144 : ℝ) * Real.exp (-12 * β) * haarTraceVariance N
            = ((1 / 144 : ℝ) * Real.exp (-12 * β) * haarTraceVariance N) / 1 := (div_one _).symm
        _ ≤ ((1 / 144 : ℝ) * Real.exp (-12 * β) * haarTraceVariance N) / linkLocalDenom e₁ β U :=
            div_le_div_of_nonneg_left hnum_nn hden_pos hden_le1
        _ ≤ (∫ V : SUN N, H (Function.update U e₁ V) * linkLocalKernel e₁ β U V ∂(sunHaar N)) /
              linkLocalDenom e₁ β U :=
            div_le_div_of_nonneg_right hnum_ge (le_of_lt hden_pos)
    calc
      (1 / 144 : ℝ) * Real.exp (-12 * β) * haarTraceVariance N
          = wilsonExpectation N L β
              (fun _ => (1 / 144 : ℝ) * Real.exp (-12 * β) * haarTraceVariance N) :=
            (wilsonExpectation_const β _).symm
      _ ≤ wilsonExpectation N L β (linkGibbsUpdate e₁ β H) :=
          hexp_mono continuous_const (continuous_linkGibbsUpdate e₁ β hH_cont) hpt_lb
      _ = wilsonExpectation N L β H := htower.symm
      _ ≤ sliceConnectedCorrelator N L β P 0 := htot_var
  · rw [hcorr0]
    have hvar_split :
        (fun U => (P U - μP) ^ 2) =
          fun U => ((P U) ^ 2 + (-2 * μP) * P U) + μP ^ 2 := by
      funext U; ring
    rw [hvar_split,
      wilsonExpectation_add β
        (f := fun U => (P U) ^ 2 + (-2 * μP) * P U) (g := fun _ => μP ^ 2)
        ((hP_cont.pow 2).add (continuous_const.mul hP_cont)) continuous_const,
      wilsonExpectation_add β
        (f := fun U => (P U) ^ 2) (g := fun U => (-2 * μP) * P U)
        (hP_cont.pow 2) (continuous_const.mul hP_cont),
      wilsonExpectation_const_mul, wilsonExpectation_const]
    have hPsq_le1 : wilsonExpectation N L β (fun U => (P U) ^ 2) ≤ 1 := by
      have h1 : (1 : ℝ) = wilsonExpectation N L β (fun _ => (1 : ℝ)) :=
        (wilsonExpectation_const β 1).symm
      rw [h1]
      refine hexp_mono (hP_cont.pow 2) continuous_const fun U => ?_
      have habs := habs_P_le1 U
      nlinarith [abs_le.mp habs]
    have hμP_sq : 0 ≤ μP ^ 2 := sq_nonneg μP
    dsimp only [μP] at hμP_sq ⊢
    nlinarith

/-- **Strict All-Coupling (`β > 0`) Positive-Time Non-Vanishing of the 12-Plaquette `O_h`-Symmetric
Clover Correlator (`0 < C_{\mathrm{oct}}(τ)`)**:
For every `N ≥ 2`, even-time 4D periodic torus `L` (`L 0 = 2 * M`, `2 ≤ M`,
`∀ i : Fin 3, 3 ≤ L i.succ`), coupling `0 < β`, anchor site `x`, and **every** Euclidean time
`τ : ℕ` (odd and even), `0 < sliceConnectedCorrelator N L β (zeroSliceOctahedralScalarPlaquette x) τ`,
with explicit volume-uniform half-torus exponential lower bound
`C_{\mathrm{oct}}(0) * (haarTraceVariance N / (144 e^{156 β} (2 + 768 N⁶ / β⁴))) ^ τ ≤
  C_{\mathrm{oct}}(τ)` for `τ ≤ M`. -/
theorem zeroSliceOctahedralScalarPlaquette_correlator_pos_and_ratio_ge
    {N : ℕ} (hN : 2 ≤ N) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M) (hLs : ∀ i : Fin 3, 3 ≤ L i.succ)
    {β : ℝ} (hβ : 0 < β) (x : Site4D L) :
    (∀ τ : ℕ, 0 < sliceConnectedCorrelator N L β (zeroSliceOctahedralScalarPlaquette x) τ) ∧
      ∀ {τ : ℕ}, τ ≤ M →
        sliceConnectedCorrelator N L β (zeroSliceOctahedralScalarPlaquette x) 0 *
          (haarTraceVariance N /
            (144 * Real.exp (156 * β) * (2 + 768 * (N : ℝ) ^ 6 / β ^ 4))) ^ τ ≤
        sliceConnectedCorrelator N L β (zeroSliceOctahedralScalarPlaquette x) τ := by
  have hN1 : 1 ≤ N := by omega
  have hL0 : 2 ≤ L 0 := by omega
  let C : ℕ → ℝ := sliceConnectedCorrelator N L β (zeroSliceOctahedralScalarPlaquette x)
  have hO := isZeroSliceSpatialObservable_zeroSliceOctahedralScalarPlaquette (N := N) x
  have hO_gauge := zeroSliceOctahedralScalarPlaquette_gaugeTransform (N := N) x
  have hO_cont := continuous_zeroSliceOctahedralScalarPlaquette (N := N) x
  have hC0_lb : (1 / 144 : ℝ) * Real.exp (-12 * β) * haarTraceVariance N ≤ C 0 :=
    (zeroSliceOctahedralScalarPlaquette_correlator_zero_ge_volumeUniform
      hN hL0 hLs (le_of_lt hβ) x).1
  have hv_pos : 0 < haarTraceVariance N := haarTraceVariance_pos hN
  have hC0_pos : 0 < C 0 :=
    lt_of_lt_of_le (mul_pos (by positivity) hv_pos) hC0_lb
  have hsq : (C 0) ^ 2 ≤ Real.exp (144 * β) * (2 + 768 * (N : ℝ) ^ 6 / β ^ 4) * C 1 :=
    zeroSliceOctahedralScalarPlaquette_correlator_zero_sq_le_one hN1 heven hM2 hβ x
  have hK1_pos : 0 < Real.exp (144 * β) * (2 + 768 * (N : ℝ) ^ 6 / β ^ 4) := by positivity
  let r₀ : ℝ := haarTraceVariance N /
    (144 * Real.exp (156 * β) * (2 + 768 * (N : ℝ) ^ 6 / β ^ 4))
  have hr₀_pos : 0 < r₀ := div_pos hv_pos (by positivity)
  have hr₀_le_unit : r₀ ≤ C 1 / C 0 := by
    have h1 : C 0 / (Real.exp (144 * β) * (2 + 768 * (N : ℝ) ^ 6 / β ^ 4)) ≤ C 1 / C 0 := by
      rw [div_le_div_iff₀ hK1_pos hC0_pos]
      linarith [sq (C 0)]
    have h2 : ((1 / 144 : ℝ) * Real.exp (-12 * β) * haarTraceVariance N) /
        (Real.exp (144 * β) * (2 + 768 * (N : ℝ) ^ 6 / β ^ 4)) ≤
        C 0 / (Real.exp (144 * β) * (2 + 768 * (N : ℝ) ^ 6 / β ^ 4)) :=
      div_le_div_of_nonneg_right hC0_lb (le_of_lt hK1_pos)
    have heq : ((1 / 144 : ℝ) * Real.exp (-12 * β) * haarTraceVariance N) /
        (Real.exp (144 * β) * (2 + 768 * (N : ℝ) ^ 6 / β ^ 4)) = r₀ := by
      dsimp only [r₀]
      have hexp : Real.exp (156 * β) = Real.exp (144 * β) * Real.exp (12 * β) := by
        rw [← Real.exp_add]; congr 1; ring
      have hneg : Real.exp (-12 * β) = (Real.exp (12 * β))⁻¹ := by
        rw [← Real.exp_neg]; congr 1; ring
      rw [hexp, hneg]
      have he144 : Real.exp (144 * β) ≠ 0 := ne_of_gt (Real.exp_pos _)
      have he12 : Real.exp (12 * β) ≠ 0 := ne_of_gt (Real.exp_pos _)
      have hpoly : 2 + 768 * (N : ℝ) ^ 6 / β ^ 4 ≠ 0 := by positivity
      field_simp [he144, he12, hpoly]
    rw [heq] at h2
    exact le_trans h2 h1
  have hratio_ge : ∀ {τ : ℕ}, τ ≤ M → C 0 * r₀ ^ τ ≤ C τ := by
    intro τ hτ
    have hpow_le : r₀ ^ τ ≤ (C 1 / C 0) ^ τ :=
      pow_le_pow_left₀ (le_of_lt hr₀_pos) hr₀_le_unit τ
    have hpow_C : C 0 * (C 1 / C 0) ^ τ ≤ C τ :=
      sliceConnectedCorrelator_ge_pow_unit_ratio heven hM2 (le_of_lt hβ) hO hO_gauge hO_cont hτ
    exact le_trans (mul_le_mul_of_nonneg_left hpow_le (le_of_lt hC0_pos)) hpow_C
  have hhalf_pos : ∀ r : ℕ, r ≤ M → 0 < C r := fun r hr =>
    lt_of_lt_of_le (mul_pos hC0_pos (pow_pos hr₀_pos r)) (hratio_ge hr)
  refine ⟨fun τ => ?_, hratio_ge⟩
  have hfull : ∀ r : ℕ, r < 2 * M → 0 < C r := by
    intro r hr
    by_cases hrM : r ≤ M
    · exact hhalf_pos r hrM
    · change 0 < sliceConnectedCorrelator N L β (zeroSliceOctahedralScalarPlaquette x) r
      rw [← sliceConnectedCorrelator_reflect_period heven β hO (τ := r) (by omega)]
      exact hhalf_pos (2 * M - r) (by omega)
  have hmod_eq : ∀ q : ℕ, C (τ % (2 * M) + (2 * M) * q) = C (τ % (2 * M)) := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      have hstep : τ % (2 * M) + (2 * M) * (q + 1) =
          (τ % (2 * M) + (2 * M) * q) + L 0 := by rw [heven]; ring
      change sliceConnectedCorrelator N L β (zeroSliceOctahedralScalarPlaquette x) _ = _
      rw [hstep, sliceConnectedCorrelator_add_period]
      exact ih
  have hdiv : τ = τ % (2 * M) + (2 * M) * (τ / (2 * M)) :=
    (Nat.mod_add_div τ (2 * M)).symm
  change 0 < C τ
  rw [hdiv, hmod_eq]
  exact hfull (τ % (2 * M)) (Nat.mod_lt τ (by omega))

/-- **Unconditional 4D `SU(N)` (`N ≥ 2`) Continuum UV Contact-Term Horizon Vanishing for the
12-Plaquette `O_h`-Symmetric Clover Observable**:
Across **every** 4D `SU(N)` (`N ≥ 2`) infinite-physical-volume continuum scaling sequence
(`β_k → +∞`, `L_k(μ) a_k → +∞` for all `μ`, `m_k a_k → δ > 0`), the geometric temporal-extent
schedule `(m_k² β_k) / M_k → 0` **unconditionally** forces
`((m_k : ℝ) * log (C_{\mathrm{oct},k}(0) / C_{\mathrm{oct},k}(m_k))) / (M_k : ℝ) → 0`. -/
theorem tendsto_octahedralPlaquette_uvContactHorizon_zero
    {N : ℕ} (hN : 2 ≤ N) {Λ_L δ : ℝ}
    (hΛ : 0 < Λ_L) (hδ : 0 < δ)
    (Lseq : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (Lseq k μ)]
    (Mseq : ℕ → ℕ) (heven : ∀ k, Lseq k 0 = 2 * Mseq k)
    (βseq : ℕ → ℝ) (hβ_top : Tendsto βseq atTop atTop)
    (hphys_vol : ∀ μ : Fin 4,
      Tendsto (fun k => (Lseq k μ : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) atTop atTop)
    (xseq : ∀ k, Site4D (Lseq k))
    (mseq : ℕ → ℕ)
    (hmesh : Tendsto (fun k => (mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k))
      atTop (nhds δ))
    (htemp_sched : Tendsto
      (fun k => ((mseq k : ℝ) ^ 2 * βseq k) / (Mseq k : ℝ))
      atTop (nhds 0)) :
    Tendsto
      (fun k =>
        ((mseq k : ℝ) * Real.log
          (sliceConnectedCorrelator N (Lseq k) (βseq k)
              (zeroSliceOctahedralScalarPlaquette (xseq k)) 0 /
            sliceConnectedCorrelator N (Lseq k) (βseq k)
              (zeroSliceOctahedralScalarPlaquette (xseq k)) (mseq k))) /
          (Mseq k : ℝ))
      atTop (nhds 0) := by
  have hN1 : 1 ≤ N := by omega
  have ha0 : Tendsto (fun k => twoLoopLatticeSpacing N Λ_L (βseq k)) atTop (nhds 0) :=
    (tendsto_twoLoopLatticeSpacing_zero hN1 hΛ).comp hβ_top
  have hL_top : ∀ μ : Fin 4, Tendsto (fun k => Lseq k μ) atTop atTop := by
    intro μ
    have hL_real : Tendsto (fun k => (Lseq k μ : ℝ)) atTop atTop := by
      rw [Filter.tendsto_atTop]
      intro B
      filter_upwards [(hphys_vol μ).eventually_ge_atTop (max B 1),
        ha0.eventually (gt_mem_nhds zero_lt_one)] with k hkB hka1
      have hle : max B 1 ≤ (Lseq k μ : ℝ) * 1 :=
        le_trans hkB
          (mul_le_mul_of_nonneg_left (le_of_lt hka1) (Nat.cast_nonneg (Lseq k μ)))
      linarith [le_max_left B 1]
    exact tendsto_natCast_atTop_iff.mp hL_real
  have hLs3 : ∀ᶠ k in atTop, ∀ i : Fin 3, 3 ≤ Lseq k i.succ := by
    filter_upwards [(hL_top 1).eventually_ge_atTop 3,
      (hL_top 2).eventually_ge_atTop 3,
      (hL_top 3).eventually_ge_atTop 3] with k hk1 hk2 hk3 i
    fin_cases i <;> assumption
  have hM_top : Tendsto Mseq atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro B
    filter_upwards [(hL_top 0).eventually_ge_atTop (2 * B)] with k hk
    have := heven k; omega
  have hm1 : ∀ᶠ k in atTop, 1 ≤ mseq k := by
    filter_upwards [hmesh.eventually (lt_mem_nhds hδ)] with k hkm
    by_contra h0
    have hm0 : mseq k = 0 := by omega
    rw [hm0, Nat.cast_zero, zero_mul] at hkm
    exact lt_irrefl 0 hkm
  have hm_le_M : ∀ᶠ k in atTop, mseq k ≤ Mseq k := by
    have h1 : Tendsto (fun k => (2 : ℝ) * ((mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)))
        atTop (nhds (2 * δ)) := hmesh.const_mul 2
    filter_upwards [h1.eventually (gt_mem_nhds (by linarith : 2 * δ < 2 * δ + 1)),
      (hphys_vol 0).eventually_ge_atTop (2 * δ + 1),
      hβ_top.eventually_gt_atTop 0] with k hkm hkL hβk
    have ha_pos : 0 < twoLoopLatticeSpacing N Λ_L (βseq k) :=
      twoLoopLatticeSpacing_pos hN1 hΛ hβk
    have hL0_eq : (Lseq k 0 : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) =
        2 * ((Mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) := by
      rw [heven k]; push_cast; ring
    rw [hL0_eq] at hkL
    have hlt_r : (mseq k : ℝ) < (Mseq k : ℝ) :=
      lt_of_mul_lt_mul_right (by linarith) (le_of_lt ha_pos)
    exact le_of_lt (Nat.cast_lt.mp hlt_r)
  let c_var : ℝ := (1 / 144 : ℝ) * haarTraceVariance N
  have hc_var : 0 < c_var := mul_pos (by norm_num) (haarTraceVariance_pos hN)
  let K_const : ℝ := max 1 ((2 + 768 * (N : ℝ) ^ 6) / c_var)
  have hK_ge1 : 1 ≤ K_const := le_max_left _ _
  have hK_pos : 0 < K_const := lt_of_lt_of_le zero_lt_one hK_ge1
  let C_slope : ℝ := Real.log K_const + 156
  have hupper_tendsto :
      Tendsto (fun k => C_slope * (((mseq k : ℝ) ^ 2 * βseq k) / (Mseq k : ℝ)))
        atTop (nhds 0) := by
    simpa only [mul_zero] using htemp_sched.const_mul C_slope
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tendsto ?_ ?_
  · filter_upwards [hM_top.eventually_ge_atTop 2, hLs3,
      hβ_top.eventually_ge_atTop 1, hm_le_M]
      with k hkM2 hkLs3 hβ1 hmMk
    have hβk : 0 < βseq k := lt_of_lt_of_le zero_lt_one hβ1
    let Ck : ℕ → ℝ :=
      sliceConnectedCorrelator N (Lseq k) (βseq k) (zeroSliceOctahedralScalarPlaquette (xseq k))
    have hCm_pos : 0 < Ck (mseq k) :=
      (zeroSliceOctahedralScalarPlaquette_correlator_pos_and_ratio_ge
        hN (heven k) hkM2 hkLs3 hβk (xseq k)).1 (mseq k)
    have hCm_le_C0 : Ck (mseq k) ≤ Ck 0 :=
      sliceConnectedCorrelator_unit_antitone (N := N) (heven k) hkM2 (le_of_lt hβk)
        (isZeroSliceSpatialObservable_zeroSliceOctahedralScalarPlaquette (xseq k))
        (zeroSliceOctahedralScalarPlaquette_gaugeTransform (xseq k))
        (continuous_zeroSliceOctahedralScalarPlaquette (xseq k))
        (Nat.zero_le _) hmMk
    exact div_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg ((one_le_div hCm_pos).mpr hCm_le_C0)))
      (Nat.cast_nonneg _)
  · filter_upwards [hM_top.eventually_ge_atTop 2, hLs3,
      hβ_top.eventually_ge_atTop 1, hm1, hm_le_M]
      with k hkM2 hkLs3 hβ1 hm1k hmMk
    have hβk : 0 < βseq k := lt_of_lt_of_le zero_lt_one hβ1
    have hL0_2 : 2 ≤ Lseq k 0 := by have := heven k; omega
    let Ck : ℕ → ℝ :=
      sliceConnectedCorrelator N (Lseq k) (βseq k) (zeroSliceOctahedralScalarPlaquette (xseq k))
    have hpos_k := (zeroSliceOctahedralScalarPlaquette_correlator_pos_and_ratio_ge
      hN (heven k) hkM2 hkLs3 hβk (xseq k)).1
    have hC0_pos : 0 < Ck 0 := hpos_k 0
    have hC1_pos : 0 < Ck 1 := hpos_k 1
    have hCm_pos : 0 < Ck (mseq k) := hpos_k (mseq k)
    have hpow_lb : Ck 0 * (Ck 1 / Ck 0) ^ (mseq k) ≤ Ck (mseq k) :=
      sliceConnectedCorrelator_ge_pow_unit_ratio (heven k) hkM2 (le_of_lt hβk)
        (isZeroSliceSpatialObservable_zeroSliceOctahedralScalarPlaquette (xseq k))
        (zeroSliceOctahedralScalarPlaquette_gaugeTransform (xseq k))
        (continuous_zeroSliceOctahedralScalarPlaquette (xseq k)) hmMk
    have hpow_pos : 0 < (Ck 1 / Ck 0) ^ (mseq k) := pow_pos (div_pos hC1_pos hC0_pos) _
    have hdiv_pow : Ck 0 / Ck (mseq k) ≤ (Ck 0 / Ck 1) ^ (mseq k) := by
      have h1 : Ck 0 / Ck (mseq k) ≤ Ck 0 / (Ck 0 * (Ck 1 / Ck 0) ^ (mseq k)) :=
        div_le_div_of_nonneg_left (le_of_lt hC0_pos) (mul_pos hC0_pos hpow_pos) hpow_lb
      have h2 : Ck 0 / (Ck 0 * (Ck 1 / Ck 0) ^ (mseq k)) = (Ck 0 / Ck 1) ^ (mseq k) := by
        rw [div_mul_eq_div_div, div_self (ne_of_gt hC0_pos), one_div, ← inv_pow, inv_div]
      rwa [h2] at h1
    have hlog_m : Real.log (Ck 0 / Ck (mseq k)) ≤ (mseq k : ℝ) * Real.log (Ck 0 / Ck 1) := by
      have h := Real.log_le_log (div_pos hC0_pos hCm_pos) hdiv_pow
      rwa [Real.log_pow] at h
    have hsq_1 : (Ck 0) ^ 2 ≤
        Real.exp (144 * βseq k) * (2 + 768 * (N : ℝ) ^ 6 / (βseq k) ^ 4) * Ck 1 :=
      zeroSliceOctahedralScalarPlaquette_correlator_zero_sq_le_one hN1 (heven k) hkM2 hβk (xseq k)
    have hβ4_ge1 : 1 ≤ (βseq k) ^ 4 := one_le_pow₀ hβ1
    have hpoly_le : 2 + 768 * (N : ℝ) ^ 6 / (βseq k) ^ 4 ≤ 2 + 768 * (N : ℝ) ^ 6 := by
      have hd : 768 * (N : ℝ) ^ 6 / (βseq k) ^ 4 ≤ 768 * (N : ℝ) ^ 6 / 1 :=
        div_le_div_of_nonneg_left (by positivity) zero_lt_one hβ4_ge1
      linarith
    have hsq_2 : (Ck 0) ^ 2 ≤ Real.exp (144 * βseq k) * (2 + 768 * (N : ℝ) ^ 6) * Ck 1 :=
      le_trans hsq_1
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpoly_le (le_of_lt (Real.exp_pos _)))
          (le_of_lt hC1_pos))
    have hrat_1 : Ck 0 / Ck 1 ≤ (Real.exp (144 * βseq k) * (2 + 768 * (N : ℝ) ^ 6)) / Ck 0 := by
      rw [div_le_div_iff₀ hC1_pos hC0_pos]
      linarith [sq (Ck 0)]
    have hvar_k : c_var * Real.exp (-12 * βseq k) ≤ Ck 0 := by
      have hlb := (zeroSliceOctahedralScalarPlaquette_correlator_zero_ge_volumeUniform
        hN hL0_2 hkLs3 (le_of_lt hβk) (xseq k)).1
      dsimp only [c_var]
      linarith [show (1 / 144 : ℝ) * haarTraceVariance N * Real.exp (-12 * βseq k) =
        (1 / 144 : ℝ) * Real.exp (-12 * βseq k) * haarTraceVariance N by ring]
    have hvar_pos : 0 < c_var * Real.exp (-12 * βseq k) := by positivity
    have hrat_2 : Ck 0 / Ck 1 ≤ K_const * Real.exp (156 * βseq k) := by
      calc
        Ck 0 / Ck 1 ≤ (Real.exp (144 * βseq k) * (2 + 768 * (N : ℝ) ^ 6)) / Ck 0 := hrat_1
        _ ≤ (Real.exp (144 * βseq k) * (2 + 768 * (N : ℝ) ^ 6)) /
              (c_var * Real.exp (-12 * βseq k)) :=
            div_le_div_of_nonneg_left (by positivity) hvar_pos hvar_k
        _ = ((2 + 768 * (N : ℝ) ^ 6) / c_var) * Real.exp (156 * βseq k) := by
            have hexp : Real.exp (156 * βseq k) = Real.exp (144 * βseq k) * Real.exp (12 * βseq k) := by
              rw [← Real.exp_add]; congr 1; ring
            have hneg : Real.exp (-12 * βseq k) = (Real.exp (12 * βseq k))⁻¹ := by
              rw [← Real.exp_neg]; congr 1; ring
            rw [hexp, hneg]
            field_simp [ne_of_gt hc_var, ne_of_gt (Real.exp_pos (12 * βseq k))]
        _ ≤ K_const * Real.exp (156 * βseq k) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (le_of_lt (Real.exp_pos _))
    have hlog_1 : Real.log (Ck 0 / Ck 1) ≤ C_slope * βseq k := by
      have h := Real.log_le_log (div_pos hC0_pos hC1_pos) hrat_2
      rw [Real.log_mul (ne_of_gt hK_pos) (ne_of_gt (Real.exp_pos _)), Real.log_exp] at h
      have hlogK_le : Real.log K_const ≤ Real.log K_const * βseq k := by
        have hnn : 0 ≤ Real.log K_const := Real.log_nonneg hK_ge1
        nlinarith
      dsimp only [C_slope]
      nlinarith
    have hnum_le :
        (mseq k : ℝ) * Real.log (Ck 0 / Ck (mseq k)) ≤
          C_slope * ((mseq k : ℝ) ^ 2 * βseq k) := by
      calc
        (mseq k : ℝ) * Real.log (Ck 0 / Ck (mseq k))
            ≤ (mseq k : ℝ) * ((mseq k : ℝ) * Real.log (Ck 0 / Ck 1)) :=
              mul_le_mul_of_nonneg_left hlog_m (Nat.cast_nonneg _)
        _ ≤ (mseq k : ℝ) * ((mseq k : ℝ) * (C_slope * βseq k)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hlog_1 (Nat.cast_nonneg _))
                (Nat.cast_nonneg _)
        _ = C_slope * ((mseq k : ℝ) ^ 2 * βseq k) := by ring
    have hdiv_le := div_le_div_of_nonneg_right hnum_le (Nat.cast_nonneg (Mseq k))
    simpa [mul_div_assoc] using hdiv_le

/-! ## Section 3: Lattice-Spacing-Uniform Positive-Time Equicontinuity and Mesh-Independent Continuous-Time Continuum Limit -/

/-- Positive-time-origin normalized step-function correlator on `ℝ`:
`H_{L, β, O, m, a}(t) = C_O(m + ⌊max(t, 0) / a⌋) / C_O(m)`, constant `1` on `(-∞, 0]` and sampling
physical Euclidean lag `t ≥ 0` above the positive-time anchor `m * a` at lattice spacing `a > 0`. -/
noncomputable def posTimeStepCorrelator (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (β : ℝ) (O : GaugeConfig N L → ℝ) (m : ℕ) (a : ℝ) (t : ℝ) : ℝ :=
  sliceConnectedCorrelator N L β O (m + Nat.floor (max t 0 / a)) /
    sliceConnectedCorrelator N L β O m

/-- **Lattice-Spacing-Uniform Positive-Time Step Ratio and Continuous-Time Equicontinuity Bound**:
On an even-time 4D periodic torus `L 0 = 2 * M` (`2 ≤ M`) at ferromagnetic coupling `0 ≤ β`,
if a continuous gauge-invariant zero-slice spatial observable `O` satisfies `0 < C(m / 2)` and
`c_half * C(m / 2) ≤ C(m)` (`2 ≤ m`, `2 * m ≤ M`, `0 < c_half`), then unit-step OS log-convexity
propagates the `O(1 / m)` single-step ratio lower bound across **every** step `m + d + 1 ≤ M` in
the positive half-torus:
1. Uniform single-step ratio floor: for all `d : ℕ` with `m + d + 1 ≤ M`,
   `exp(-((-log c_half) / (m - m / 2))) * C(m + d) ≤ C(m + d + 1)`;
2. Multi-step normalized variation bound: for all `d₁ ≤ d₂` with `m + d₂ ≤ M`,
   `0 ≤ C(m + d₁) / C(m) - C(m + d₂) / C(m) ≤ ((-log c_half) / (m - m / 2)) * (d₂ - d₁)`;
3. Continuous-time step-function equicontinuity: for any `a > 0` and `0 ≤ s ≤ t` with
   `m + ⌊t / a⌋ ≤ M`,
   `0 ≤ posTimeStepCorrelator N L β O m a s - posTimeStepCorrelator N L β O m a t ≤
     ((-log c_half) / ((m - m / 2) * a)) * ((t - s) + a)`. -/
theorem sliceConnectedCorrelator_posTime_uniform_step_and_equicontinuity {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    {β : ℝ} (hβ : 0 ≤ β) {O : GaugeConfig N L → ℝ} (hO : IsZeroSliceSpatialObservable O)
    (hO_gauge : ∀ (g : Site4D L → SUN N) (U : GaugeConfig N L), O (gaugeTransform g U) = O U)
    (hO_cont : Continuous O) {m : ℕ} (hm2 : 2 ≤ m) (h2m_le_M : 2 * m ≤ M)
    {c_half : ℝ} (hc_pos : 0 < c_half)
    (hChalf_pos : 0 < sliceConnectedCorrelator N L β O (m / 2))
    (hhalf : c_half * sliceConnectedCorrelator N L β O (m / 2) ≤
      sliceConnectedCorrelator N L β O m) :
    let C := sliceConnectedCorrelator N L β O
    let η : ℝ := (-Real.log c_half) / ((m - m / 2 : ℕ) : ℝ)
    c_half ≤ 1 ∧
      0 ≤ η ∧
      (∀ d : ℕ, m + d + 1 ≤ M → Real.exp (-η) * C (m + d) ≤ C (m + d + 1)) ∧
      (∀ {d₁ d₂ : ℕ}, d₁ ≤ d₂ → m + d₂ ≤ M →
        0 ≤ C (m + d₁) / C m - C (m + d₂) / C m ∧
          C (m + d₁) / C m - C (m + d₂) / C m ≤ η * ((d₂ - d₁ : ℕ) : ℝ)) ∧
      (∀ {a s t : ℝ}, 0 < a → 0 ≤ s → s ≤ t → m + Nat.floor (t / a) ≤ M →
        0 ≤ posTimeStepCorrelator N L β O m a s - posTimeStepCorrelator N L β O m a t ∧
          posTimeStepCorrelator N L β O m a s - posTimeStepCorrelator N L β O m a t ≤
            ((-Real.log c_half) / (((m - m / 2 : ℕ) : ℝ) * a)) * ((t - s) + a)) := by
  rcases sliceConnectedCorrelator_posTime_step_and_doubling_of_halfInterval_ratio
    heven hM2 hβ hO hO_gauge hO_cont hm2 h2m_le_M hc_pos hChalf_pos hhalf with
    ⟨hc_le1, hCm_pos, hstep0, _⟩
  let C : ℕ → ℝ := sliceConnectedCorrelator N L β O
  let η : ℝ := (-Real.log c_half) / ((m - m / 2 : ℕ) : ℝ)
  have hm_sub_pos : (0 : ℝ) < ((m - m / 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hη_nn : 0 ≤ η := div_nonneg (by linarith [Real.log_nonpos (le_of_lt hc_pos) hc_le1])
    (le_of_lt hm_sub_pos)
  have hr₀_pos : 0 < Real.exp (-η) := Real.exp_pos _
  -- Inductive propagation of `0 < C (m + d)` and `exp(-η) * C(m + d) ≤ C(m + d + 1)`
  have hstep_all : ∀ d : ℕ, m + d ≤ M →
      0 < C (m + d) ∧ (m + d + 1 ≤ M → Real.exp (-η) * C (m + d) ≤ C (m + d + 1)) := by
    intro d
    induction d with
    | zero =>
        intro _
        simp only [Nat.add_zero]
        exact ⟨hCm_pos, fun _ => hstep0⟩
    | succ d ih =>
        intro hmd1
        rcases ih (by omega) with ⟨hCd_pos, hstep_d⟩
        have hle_d : Real.exp (-η) * C (m + d) ≤ C (m + d + 1) := hstep_d hmd1
        have hCd1_pos : 0 < C (m + d + 1) := lt_of_lt_of_le (mul_pos hr₀_pos hCd_pos) hle_d
        refine ⟨hCd1_pos, fun hmd2 => ?_⟩
        have hlc := sliceConnectedCorrelator_unit_logConvex heven hM2 hβ hO hO_gauge hO_cont
          (τ := m + d + 1) (by omega) (by omega)
        change (C (m + d + 1)) ^ 2 ≤ C (m + d) * C (m + d + 2) at hlc
        have hmul : C (m + d) * (Real.exp (-η) * C (m + d + 1)) ≤
            C (m + d) * C (m + d + 2) := by
          calc
            C (m + d) * (Real.exp (-η) * C (m + d + 1))
                = (Real.exp (-η) * C (m + d)) * C (m + d + 1) := by ring
            _ ≤ C (m + d + 1) * C (m + d + 1) :=
                  mul_le_mul_of_nonneg_right hle_d (le_of_lt hCd1_pos)
            _ = (C (m + d + 1)) ^ 2 := (sq _).symm
            _ ≤ C (m + d) * C (m + d + 2) := hlc
        exact le_of_mul_le_mul_left hmul hCd_pos
  have hstep_only : ∀ d : ℕ, m + d + 1 ≤ M → Real.exp (-η) * C (m + d) ≤ C (m + d + 1) :=
    fun d hd => (hstep_all d (by omega)).2 hd
  -- `1 - exp(-η) ≤ η` from `add_one_le_exp (-η)`
  have h1_sub_exp : 1 - Real.exp (-η) ≤ η := by
    have h := Real.add_one_le_exp (-η)
    linarith
  have hunit_var : ∀ d : ℕ, m + d + 1 ≤ M →
      C (m + d) / C m - C (m + d + 1) / C m ≤ η := by
    intro d hd
    have hCd_le_Cm : C (m + d) ≤ C m :=
      sliceConnectedCorrelator_unit_antitone heven hM2 hβ hO hO_gauge hO_cont
        (Nat.le_add_right m d) (by omega)
    have hCd_nn : 0 ≤ C (m + d) := le_of_lt (hstep_all d (by omega)).1
    have hdiff : C (m + d) - C (m + d + 1) ≤ η * C m := by
      have h1 : C (m + d) - C (m + d + 1) ≤ (1 - Real.exp (-η)) * C (m + d) := by
        linarith [hstep_only d hd]
      have h2 : (1 - Real.exp (-η)) * C (m + d) ≤ η * C (m + d) :=
        mul_le_mul_of_nonneg_right h1_sub_exp hCd_nn
      have h3 : η * C (m + d) ≤ η * C m :=
        mul_le_mul_of_nonneg_left hCd_le_Cm hη_nn
      exact le_trans h1 (le_trans h2 h3)
    rw [← sub_div]
    exact (div_le_iff₀ hCm_pos).mpr hdiff
  have hdisc_var : ∀ {d₁ d₂ : ℕ}, d₁ ≤ d₂ → m + d₂ ≤ M →
      0 ≤ C (m + d₁) / C m - C (m + d₂) / C m ∧
        C (m + d₁) / C m - C (m + d₂) / C m ≤ η * ((d₂ - d₁ : ℕ) : ℝ) := by
    intro d₁ d₂ hd12 hm2M
    have hanti : C (m + d₂) ≤ C (m + d₁) :=
      sliceConnectedCorrelator_unit_antitone heven hM2 hβ hO hO_gauge hO_cont
        (by omega) hm2M
    refine ⟨sub_nonneg.mpr (div_le_div_of_nonneg_right hanti (le_of_lt hCm_pos)), ?_⟩
    have haux : ∀ k : ℕ, m + (d₁ + k) ≤ M →
        C (m + d₁) / C m - C (m + (d₁ + k)) / C m ≤ η * (k : ℝ) := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
          intro hmkM
          have hk_le : C (m + d₁) / C m - C (m + (d₁ + k)) / C m ≤ η * (k : ℝ) :=
            ih (by omega)
          have hstep_k : C (m + (d₁ + k)) / C m - C (m + (d₁ + k) + 1) / C m ≤ η :=
            hunit_var (d₁ + k) (by omega)
          rw [show m + (d₁ + (k + 1)) = m + (d₁ + k) + 1 by omega]
          push_cast
          linarith
    have hd2_eq : m + (d₁ + (d₂ - d₁)) = m + d₂ := by omega
    have hres := haux (d₂ - d₁) (by omega)
    rwa [hd2_eq] at hres
  refine ⟨hc_le1, hη_nn, hstep_only, hdisc_var, ?_⟩
  intro a s t ha hs hst hflM
  unfold posTimeStepCorrelator
  rw [max_eq_left hs, max_eq_left (le_trans hs hst)]
  have hfl_le : Nat.floor (s / a) ≤ Nat.floor (t / a) :=
    Nat.floor_mono (div_le_div_of_nonneg_right hst (le_of_lt ha))
  rcases hdisc_var hfl_le hflM with ⟨hnn, hle_disc⟩
  refine ⟨hnn, le_trans hle_disc ?_⟩
  have hfl_s : s / a - 1 < (Nat.floor (s / a) : ℝ) :=
    sub_lt_iff_lt_add.mpr (Nat.lt_floor_add_one (s / a))
  have hfl_t : (Nat.floor (t / a) : ℝ) ≤ t / a :=
    Nat.floor_le (div_nonneg (le_trans hs hst) (le_of_lt ha))
  have hsub_cast :
      ((Nat.floor (t / a) - Nat.floor (s / a) : ℕ) : ℝ) ≤ ((t - s) + a) / a := by
    rw [Nat.cast_sub hfl_le]
    have hdiff_lt : (Nat.floor (t / a) : ℝ) - (Nat.floor (s / a) : ℝ) ≤ t / a - (s / a - 1) := by
      linarith
    have heq_rhs : t / a - (s / a - 1) = ((t - s) + a) / a := by
      field_simp [ne_of_gt ha]; ring
    rwa [heq_rhs] at hdiff_lt
  calc
    η * ((Nat.floor (t / a) - Nat.floor (s / a) : ℕ) : ℝ)
        ≤ η * (((t - s) + a) / a) := mul_le_mul_of_nonneg_left hsub_cast hη_nn
    _ = ((-Real.log c_half) / (((m - m / 2 : ℕ) : ℝ) * a)) * ((t - s) + a) := by
        dsimp only [η]
        field_simp [ne_of_gt hm_sub_pos, ne_of_gt ha]

/-- **Continuous-Time Two-Sided Exponential Mass-Gap Sandwich and Complete Mesh Independence**:
Given any continuous-time correlator `H_cont : ℝ → ℝ` with `H_cont 0 = 1`, `H_cont t = 1` for
`t ≤ 0`, Lipschitz monotonicity `0 ≤ H_cont s - H_cont t ≤ L_lip * (t - s)` for `0 ≤ s ≤ t`
(`0 ≤ L_lip`), Stieltjes double-Hankel positivity across every sampling mesh `Δt > 0`, and upper
exponential decay at physical rate `m_phys > 0` on one reference mesh `δ > 0`, `H_cont` satisfies:
1. `Continuous H_cont`;
2. Strict positivity and unit-prefactor two-sided exponential bounds across **all** real times
   `t ≥ 0`: `0 < H_cont t`, `exp(-L_lip * t) ≤ H_cont t`, and `H_cont t ≤ exp(-m_phys * t)`;
3. Existence of a **mesh-independent** asymptotic physical decay rate `m_gap ∈ [m_phys, L_lip]`
   such that `(-log (H_cont t)) / t → m_gap` as real `t → +∞` **and**
   `continuumEffectiveMass Δt (fun n => H_cont (n * Δt)) → m_gap` for **every** mesh `Δt > 0`
   (whether commensurable or incommensurable with `δ`). -/
theorem continuousTimeOSCorrelator_twoSided_and_meshIndependent_massGap
    {H_cont : ℝ → ℝ} {δ m_phys L_lip : ℝ}
    (hδ : 0 < δ) (hm_pos : 0 < m_phys) (hL_nn : 0 ≤ L_lip)
    (hH_nonpos : ∀ t : ℝ, t ≤ 0 → H_cont t = 1)
    (hH_lip : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t →
      0 ≤ H_cont s - H_cont t ∧ H_cont s - H_cont t ≤ L_lip * (t - s))
    (hH_stieltjes : ∀ Δt : ℝ, 0 < Δt →
      IsStieltjesHankelPositiveCorrelator (fun n : ℕ => H_cont ((n : ℝ) * Δt)))
    (hH_upper_δ : ∀ n : ℕ, H_cont ((n : ℝ) * δ) ≤ Real.exp (-m_phys * ((n : ℝ) * δ))) :
    Continuous H_cont ∧
      (∀ t : ℝ, 0 ≤ t →
        0 < H_cont t ∧
          Real.exp (-L_lip * t) ≤ H_cont t ∧
          H_cont t ≤ Real.exp (-m_phys * t)) ∧
      ∃ m_gap : ℝ,
        m_phys ≤ m_gap ∧
          m_gap ≤ L_lip ∧
          Tendsto (fun t : ℝ => (-Real.log (H_cont t)) / t) atTop (nhds m_gap) ∧
          ∀ Δt : ℝ, 0 < Δt →
            Tendsto (continuumEffectiveMass Δt (fun n : ℕ => H_cont ((n : ℝ) * Δt)))
              atTop (nhds m_gap) := by
  have hH0 : H_cont 0 = 1 := hH_nonpos 0 le_rfl
  -- Global Lipschitz bound `|H_cont x - H_cont y| ≤ L_lip * |x - y|` on all of `ℝ`
  have hglob_lip : ∀ x y : ℝ, |H_cont x - H_cont y| ≤ L_lip * |x - y| := by
    have hord : ∀ u v : ℝ, u ≤ v → |H_cont u - H_cont v| ≤ L_lip * (v - u) := by
      intro u v huv
      by_cases hv0 : v ≤ 0
      · rw [hH_nonpos u (le_trans huv hv0), hH_nonpos v hv0, sub_self, abs_zero]
        nlinarith
      · push Not at hv0
        by_cases hu0 : u ≤ 0
        · rw [hH_nonpos u hu0, ← hH0]
          rcases hH_lip le_rfl (le_of_lt hv0) with ⟨h1, h2⟩
          rw [abs_of_nonneg h1]
          have hv_le : v - 0 ≤ v - u := by linarith
          exact le_trans h2 (mul_le_mul_of_nonneg_left hv_le hL_nn)
        · push Not at hu0
          rcases hH_lip (le_of_lt hu0) huv with ⟨h1, h2⟩
          rw [abs_of_nonneg h1]
          exact h2
    intro x y
    rcases le_total x y with hxy | hyx
    · rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]
      exact hord x y hxy
    · rw [abs_sub_comm (H_cont x) (H_cont y), abs_of_nonneg (sub_nonneg.mpr hyx)]
      exact hord y x hyx
  have hcont : Continuous H_cont := by
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨ε / (L_lip + 1), div_pos hε (by linarith), fun y hy => ?_⟩
    rw [Real.dist_eq] at hy ⊢
    calc
      |H_cont y - H_cont x| ≤ L_lip * |y - x| := hglob_lip y x
      _ ≤ (L_lip + 1) * |y - x| := by nlinarith [abs_nonneg (y - x)]
      _ < (L_lip + 1) * (ε / (L_lip + 1)) :=
          mul_lt_mul_of_pos_left hy (by linarith)
      _ = ε := mul_div_cancel₀ ε (by linarith)
  -- Every mesh `Δt > 0` yields `IsContinuumOSCorrelator`
  have hOS_mesh : ∀ Δt : ℝ, 0 < Δt →
      IsContinuumOSCorrelator (fun n : ℕ => H_cont ((n : ℝ) * Δt)) := by
    intro Δt hΔt
    refine ((hH_stieltjes Δt hΔt).isContinuumOSCorrelator fun n => ?_).1
    simp only [Nat.cast_zero, zero_mul]
    have hnn : 0 ≤ (n : ℝ) * Δt := mul_nonneg (Nat.cast_nonneg n) (le_of_lt hΔt)
    linarith [(hH_lip le_rfl hnn).1]
  -- Unit-step power lower bound `(G 1)^m ≤ G m` for any `IsContinuumOSCorrelator G` with `G 0 = 1`, `0 < G 1`
  have hpow_os : ∀ {G : ℕ → ℝ}, IsContinuumOSCorrelator G → G 0 = 1 → 0 < G 1 →
      ∀ m : ℕ, 0 < G m ∧ (G 1) ^ m ≤ G m := by
    intro G hG hG0 hG1
    have hstep : ∀ m : ℕ, 0 < G m ∧ G 1 * G m ≤ G (m + 1) := by
      intro m
      induction m with
      | zero => simp [hG0, zero_lt_one]
      | succ m ih =>
          rcases ih with ⟨hGm_pos, hle⟩
          have hGm1_pos : 0 < G (m + 1) := lt_of_lt_of_le (mul_pos hG1 hGm_pos) hle
          refine ⟨hGm1_pos, ?_⟩
          have hlc := hG.logConvex (m + 1) (by omega)
          simp only [Nat.add_sub_cancel] at hlc
          have hmul : G m * (G 1 * G (m + 1)) ≤ G m * G (m + 2) := by
            calc
              G m * (G 1 * G (m + 1)) = (G 1 * G m) * G (m + 1) := by ring
              _ ≤ G (m + 1) * G (m + 1) := mul_le_mul_of_nonneg_right hle (le_of_lt hGm1_pos)
              _ = (G (m + 1)) ^ 2 := (sq _).symm
              _ ≤ G m * G (m + 2) := hlc
          exact le_of_mul_le_mul_left hmul hGm_pos
    intro m
    refine ⟨(hstep m).1, ?_⟩
    induction m with
    | zero => simp [hG0]
    | succ m ih =>
        rw [pow_succ']
        exact le_trans (mul_le_mul_of_nonneg_left ih (le_of_lt hG1)) (hstep m).2
  -- Two-sided exponential bounds `exp(-L_lip * t) ≤ H_cont t ≤ exp(-m_phys * t)` for all `t ≥ 0`
  have htwo_sided : ∀ t : ℝ, 0 ≤ t →
      0 < H_cont t ∧ Real.exp (-L_lip * t) ≤ H_cont t ∧ H_cont t ≤ Real.exp (-m_phys * t) := by
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0
      simp [hH0, zero_lt_one]
    · have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      -- Upper bound via `IsContinuumOSCorrelator.le_mul_exp_of_eventually_le` on mesh `Δt = t`
      have hup : H_cont t ≤ Real.exp (-m_phys * t) := by
        have hOS_t := hOS_mesh t ht_pos
        have hev : ∀ᶠ (k : ℕ) in atTop,
            H_cont ((k : ℝ) * t) ≤ Real.exp (m_phys * δ) * Real.exp (-(m_phys * t) * (k : ℝ)) := by
          refine Filter.Eventually.of_forall fun k => ?_
          let nk : ℕ := Nat.floor (((k : ℝ) * t) / δ)
          have hnk_le : (nk : ℝ) * δ ≤ (k : ℝ) * t :=
            (le_div_iff₀ hδ).mp (Nat.floor_le (by positivity))
          have hkt_lt : (k : ℝ) * t < ((nk : ℝ) + 1) * δ :=
            (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one _)
          have hanti : H_cont ((k : ℝ) * t) ≤ H_cont ((nk : ℝ) * δ) := by
            linarith [(hH_lip (by positivity) hnk_le).1]
          refine le_trans hanti (le_trans (hH_upper_δ nk) ?_)
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          have hmul := mul_le_mul_of_nonneg_left (le_of_lt hkt_lt) (le_of_lt hm_pos)
          nlinarith
        have h1 := hOS_t.le_mul_exp_of_eventually_le hev 1
        simp only [Nat.cast_zero, zero_mul, hH0, one_mul, Nat.cast_one, mul_one] at h1
        simpa only [neg_mul] using h1
      -- Lower bound & strict positivity via dyadic mesh `Δt_k = t / 2^k`
      have hpos_and_low : 0 < H_cont t ∧ Real.exp (-L_lip * t) ≤ H_cont t := by
        have hex_k0 : ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k → L_lip * (t / ((2 : ℝ) ^ k)) ≤ 1 / 2 := by
          have htend : Tendsto (fun k : ℕ => L_lip * (t / ((2 : ℝ) ^ k))) atTop (nhds 0) := by
            have h2 : Tendsto (fun k : ℕ => ((2 : ℝ) ^ k)⁻¹) atTop (nhds 0) :=
              tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
            have hfn : (fun k : ℕ => L_lip * (t / ((2 : ℝ) ^ k))) =
                fun k : ℕ => (L_lip * t) * ((2 : ℝ) ^ k)⁻¹ := by
              funext k; ring
            rw [hfn]
            simpa only [mul_zero] using h2.const_mul (L_lip * t)
          exact Filter.eventually_atTop.mp
            (htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2) |>.mono fun _ h => le_of_lt h))
        rcases hex_k0 with ⟨K₀, hK₀⟩
        have hdyad : ∀ k : ℕ, K₀ ≤ k →
            0 < H_cont t ∧
              -Real.log (H_cont t) ≤ (L_lip * t) / (1 - L_lip * (t / ((2 : ℝ) ^ k))) := by
          intro k hk
          let u : ℝ := t / ((2 : ℝ) ^ k)
          have hu_pos : 0 < u := div_pos ht_pos (by positivity)
          have hLu_le : L_lip * u ≤ 1 / 2 := hK₀ k hk
          have h1_sub_pos : 0 < 1 - L_lip * u := by linarith
          have hHu_ge : 1 - L_lip * u ≤ H_cont u := by
            have h := (hH_lip le_rfl (le_of_lt hu_pos)).2
            rw [hH0, sub_zero] at h
            linarith
          have hHu_pos : 0 < H_cont u := lt_of_lt_of_le h1_sub_pos hHu_ge
          have hOS_u := hOS_mesh u hu_pos
          have hG0 : H_cont ((0 : ℕ) * u) = 1 := by simp [hH0]
          have hG1 : 0 < H_cont ((1 : ℕ) * u) := by simpa using hHu_pos
          have hpow := hpow_os hOS_u hG0 hG1 (2 ^ k)
          have h2ku : ((2 ^ k : ℕ) : ℝ) * u = t := by
            dsimp only [u]
            push_cast
            exact mul_div_cancel₀ t (ne_of_gt (by positivity : (0 : ℝ) < (2 : ℝ) ^ k))
          simp only [Nat.cast_one, one_mul, h2ku] at hpow
          have hHt_pos : 0 < H_cont t := hpow.1
          refine ⟨hHt_pos, ?_⟩
          have hpow_ge : (1 - L_lip * u) ^ (2 ^ k) ≤ H_cont t :=
            le_trans (pow_le_pow_left₀ (le_of_lt h1_sub_pos) hHu_ge (2 ^ k)) hpow.2
          have hlog_le : -Real.log (H_cont t) ≤ ((2 : ℝ) ^ k) * (-Real.log (1 - L_lip * u)) := by
            have h := Real.log_le_log (pow_pos h1_sub_pos _) hpow_ge
            rw [Real.log_pow] at h
            push_cast at h
            linarith
          -- Elementary inequality `-log x ≤ (1 - x) / x` for `x > 0` (from `1 - log x ≤ exp(-log x) = 1 / x`)
          have hlog_ub : -Real.log (1 - L_lip * u) ≤ (L_lip * u) / (1 - L_lip * u) := by
            have hexp := Real.add_one_le_exp (-Real.log (1 - L_lip * u))
            rw [Real.exp_neg, Real.exp_log h1_sub_pos] at hexp
            have hmul := mul_le_mul_of_nonneg_right hexp (le_of_lt h1_sub_pos)
            rw [inv_mul_cancel₀ (ne_of_gt h1_sub_pos)] at hmul
            rw [le_div_iff₀ h1_sub_pos]
            nlinarith
          calc
            -Real.log (H_cont t) ≤ ((2 : ℝ) ^ k) * (-Real.log (1 - L_lip * u)) := hlog_le
            _ ≤ ((2 : ℝ) ^ k) * ((L_lip * u) / (1 - L_lip * u)) :=
                mul_le_mul_of_nonneg_left hlog_ub (by positivity)
            _ = (L_lip * t) / (1 - L_lip * (t / ((2 : ℝ) ^ k))) := by
                dsimp only [u]
                rw [mul_div_assoc', ← mul_assoc, mul_comm ((2 : ℝ) ^ k) L_lip, mul_assoc,
                  mul_div_cancel₀ t (ne_of_gt (by positivity : (0 : ℝ) < (2 : ℝ) ^ k))]
        have hHt_pos : 0 < H_cont t := (hdyad K₀ le_rfl).1
        refine ⟨hHt_pos, ?_⟩
        -- Pass `k → ∞` in `-log(H_cont t) ≤ (L_lip * t) / (1 - L_lip * (t / 2^k))`
        have hrhs_lim :
            Tendsto (fun k : ℕ => (L_lip * t) / (1 - L_lip * (t / ((2 : ℝ) ^ k))))
              atTop (nhds (L_lip * t)) := by
          have h2 : Tendsto (fun k : ℕ => ((2 : ℝ) ^ k)⁻¹) atTop (nhds 0) :=
            tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
          have hden : Tendsto (fun k : ℕ => 1 - (L_lip * t) * ((2 : ℝ) ^ k)⁻¹) atTop (nhds 1) := by
            simpa using tendsto_const_nhds.sub (h2.const_mul (L_lip * t))
          have hfn : (fun k : ℕ => (L_lip * t) / (1 - L_lip * (t / ((2 : ℝ) ^ k)))) =
              fun k : ℕ => (L_lip * t) / (1 - (L_lip * t) * ((2 : ℝ) ^ k)⁻¹) := by
            funext k; congr 2; ring
          rw [hfn]
          have hq : Tendsto (fun k : ℕ => (L_lip * t) / (1 - (L_lip * t) * ((2 : ℝ) ^ k)⁻¹))
              atTop (nhds ((L_lip * t) / 1)) :=
            Filter.Tendsto.div tendsto_const_nhds hden one_ne_zero
          simpa only [div_one] using hq
        have hneg_log_le : -Real.log (H_cont t) ≤ L_lip * t :=
          ge_of_tendsto hrhs_lim
            (Filter.eventually_atTop.mpr ⟨K₀, fun k hk => (hdyad k hk).2⟩)
        have hexp := Real.exp_le_exp.mpr (show -L_lip * t ≤ Real.log (H_cont t) by linarith)
        rwa [Real.exp_log hHt_pos] at hexp
      exact ⟨hpos_and_low.1, hpos_and_low.2, hup⟩
  -- For ANY mesh `Δt > 0`, `continuumEffectiveMass Δt G_{Δt}` converges to a limit `μ(Δt) ∈ [m_phys, L_lip]`
  -- AND `(-log (H_cont (n * Δt))) / (n * Δt) → μ(Δt)` by antitone Cesàro averaging!
  have hmesh_lim : ∀ Δt : ℝ, 0 < Δt →
      ∃ μ : ℝ,
        m_phys ≤ μ ∧
          μ ≤ L_lip ∧
          Tendsto (continuumEffectiveMass Δt (fun n : ℕ => H_cont ((n : ℝ) * Δt)))
            atTop (nhds μ) ∧
          Tendsto (fun n : ℕ => (-Real.log (H_cont ((n : ℝ) * Δt))) / ((n : ℝ) * Δt))
            atTop (nhds μ) := by
    intro Δt hΔt
    let G : ℕ → ℝ := fun n => H_cont ((n : ℝ) * Δt)
    have hOS_G : IsContinuumOSCorrelator G := hOS_mesh Δt hΔt
    have hG0 : G 0 = 1 := by dsimp only [G]; simp [hH0]
    have hG_upper : ∀ n : ℕ, G n ≤ G 0 * Real.exp (-m_phys * ((n : ℝ) * Δt)) := by
      intro n
      rw [hG0, one_mul]
      exact (htwo_sided ((n : ℝ) * Δt) (by positivity)).2.2
    have hG1_pos : 0 < G 1 := (htwo_sided (((1 : ℕ) : ℝ) * Δt) (by positivity)).1
    rcases continuumOSCorrelator_pos_and_twoSided_of_pos_one hOS_G hΔt hG_upper hG1_pos with
      ⟨hG_pos, _, _, ⟨μ, hμ_lb, hμ_ub0, hμ_tend⟩⟩
    have heff0_le : continuumEffectiveMass Δt G 0 ≤ L_lip := by
      unfold continuumEffectiveMass
      rw [Nat.zero_add, hG0, div_one]
      have hlow1 : Real.exp (-L_lip * Δt) ≤ G 1 := by
        simpa [G] using (htwo_sided Δt (le_of_lt hΔt)).2.1
      have hlog := Real.log_le_log (Real.exp_pos _) hlow1
      rw [Real.log_exp] at hlog
      rw [div_le_iff₀ hΔt]
      linarith
    have hμ_le_L : μ ≤ L_lip := le_trans hμ_ub0 heff0_le
    refine ⟨μ, hμ_lb, hμ_le_L, hμ_tend, ?_⟩
    -- Cesàro average of antitone sequence `a k := continuumEffectiveMass Δt G k`
    let a : ℕ → ℝ := continuumEffectiveMass Δt G
    have ha_anti : Antitone a := by
      refine antitone_nat_of_succ_le fun k => ?_
      dsimp only [a, continuumEffectiveMass]
      have hlc := hOS_G.logConvex (k + 1) (by omega)
      simp only [Nat.add_sub_cancel] at hlc
      have hrat : G (k + 1) / G k ≤ G (k + 2) / G (k + 1) := by
        rw [div_le_div_iff₀ (hG_pos k) (hG_pos (k + 1))]
        linarith
      have hlog := Real.log_le_log (div_pos (hG_pos (k + 1)) (hG_pos k)) hrat
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hΔt)
    have ha_ge_μ : ∀ k : ℕ, μ ≤ a k := fun k =>
      le_of_tendsto hμ_tend
        (Filter.eventually_atTop.mpr ⟨k, fun m hm => ha_anti hm⟩)
    -- Telescoping sum `∑ k ∈ range n, a k * Δt = -log (G n)`
    have htele : ∀ n : ℕ, (∑ k ∈ Finset.range n, a k) * Δt = -Real.log (G n) := by
      intro n
      induction n with
      | zero => simp [hG0]
      | succ n ih =>
          rw [Finset.sum_range_succ, add_mul, ih]
          dsimp only [a, continuumEffectiveMass]
          rw [div_mul_cancel₀ _ (ne_of_gt hΔt),
            Real.log_div (ne_of_gt (hG_pos (n + 1))) (ne_of_gt (hG_pos n))]
          ring
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hμ_tend (ε / 2) (half_pos hε)
    let C_head : ℝ := (K : ℝ) * (|a 0| + |μ| + 1)
    let N₀ : ℕ := max (K + 1) (Nat.ceil ((2 * C_head) / ε) + 1)
    refine ⟨N₀, fun n hn => ?_⟩
    have hn_gt_K : K < n := lt_of_lt_of_le (Nat.lt_succ_self K)
      (le_trans (le_max_left _ _) hn)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hquot : (-Real.log (G n)) / ((n : ℝ) * Δt) = (∑ k ∈ Finset.range n, a k) / (n : ℝ) := by
      rw [← htele n, mul_div_mul_right _ _ (ne_of_gt hΔt)]
    change dist ((-Real.log (G n)) / ((n : ℝ) * Δt)) μ < ε
    rw [hquot, Real.dist_eq]
    have hlb : μ ≤ (∑ k ∈ Finset.range n, a k) / (n : ℝ) := by
      rw [le_div_iff₀ hn_pos]
      calc
        μ * (n : ℝ) = ∑ _k ∈ Finset.range n, μ := by simp [mul_comm]
        _ ≤ ∑ k ∈ Finset.range n, a k := Finset.sum_le_sum fun k _ => ha_ge_μ k
    have hub : (∑ k ∈ Finset.range n, a k) / (n : ℝ) < μ + ε := by
      have hsplit : Finset.range n = Finset.range K ∪ Finset.Ico K n := by
        ext k
        simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
        omega
      have hdisj : Disjoint (Finset.range K) (Finset.Ico K n) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        simp only [Finset.mem_range, Finset.mem_Ico] at hk1 hk2
        omega
      have hsum_le : ∑ k ∈ Finset.range n, a k ≤ C_head + (n : ℝ) * (μ + ε / 2) := by
        rw [hsplit, Finset.sum_union hdisj]
        have h1 : ∑ k ∈ Finset.range K, a k ≤ (K : ℝ) * a 0 := by
          calc
            ∑ k ∈ Finset.range K, a k ≤ ∑ _k ∈ Finset.range K, a 0 :=
              Finset.sum_le_sum fun k _ => ha_anti (Nat.zero_le k)
            _ = (K : ℝ) * a 0 := by simp
        have h2 : ∑ k ∈ Finset.Ico K n, a k ≤ ((n - K : ℕ) : ℝ) * (μ + ε / 2) := by
          calc
            ∑ k ∈ Finset.Ico K n, a k ≤ ∑ _k ∈ Finset.Ico K n, (μ + ε / 2) := by
              refine Finset.sum_le_sum fun k hk => ?_
              have hkK : K ≤ k := (Finset.mem_Ico.mp hk).1
              have hd := hK k hkK
              rw [Real.dist_eq] at hd
              linarith [(abs_lt.mp hd).2]
            _ = ((n - K : ℕ) : ℝ) * (μ + ε / 2) := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        have hsub_eq : ((n - K : ℕ) : ℝ) * (μ + ε / 2) =
            (n : ℝ) * (μ + ε / 2) - (K : ℝ) * (μ + ε / 2) := by
          rw [Nat.cast_sub (le_of_lt hn_gt_K)]; ring
        have hhead : (K : ℝ) * a 0 - (K : ℝ) * (μ + ε / 2) ≤ C_head := by
          dsimp only [C_head]
          have ha0 : a 0 ≤ |a 0| := le_abs_self (a 0)
          have hμa : -μ ≤ |μ| := neg_le_abs μ
          have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
          nlinarith
        linarith
      have hC_div : C_head / (n : ℝ) < ε / 2 := by
        have hC_nn : 0 ≤ C_head := by
          dsimp only [C_head]; positivity
        have hceil : (2 * C_head) / ε < (n : ℝ) := by
          have h1 : (2 * C_head) / ε ≤ (Nat.ceil ((2 * C_head) / ε) : ℝ) := Nat.le_ceil _
          have h2 : (Nat.ceil ((2 * C_head) / ε) + 1 : ℕ) ≤ n :=
            le_trans (le_max_right _ _) hn
          have h2r : (Nat.ceil ((2 * C_head) / ε) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h2
          linarith
        have hm := (div_lt_iff₀ hε).mp hceil
        rw [div_lt_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      calc
        (∑ k ∈ Finset.range n, a k) / (n : ℝ)
            ≤ (C_head + (n : ℝ) * (μ + ε / 2)) / (n : ℝ) :=
              div_le_div_of_nonneg_right hsum_le (le_of_lt hn_pos)
        _ = C_head / (n : ℝ) + (μ + ε / 2) := by
              rw [add_div, mul_div_cancel_left₀ _ (ne_of_gt hn_pos)]
        _ < ε / 2 + (μ + ε / 2) := by linarith
        _ = μ + ε := by ring
    rw [abs_of_nonneg (sub_nonneg.mpr hlb)]
    linarith
  -- Deduce continuous-time limit `(-log (H_cont t)) / t → m_gap := μ(δ)` and complete mesh independence!
  rcases hmesh_lim δ hδ with ⟨m_gap, hm_lb, hm_ub, hm_δ_eff, hm_δ_ces⟩
  have hcont_rate : Tendsto (fun t : ℝ => (-Real.log (H_cont t)) / t) atTop (nhds m_gap) := by
    -- Sandwich `(-log (H_cont t)) / t` between `(n / (n + 1)) * rate(n)` and `((n + 1) / n) * rate(n + 1)`
    -- where `n(t) = ⌊t / δ⌋`
    let fl : ℝ → ℕ := fun t => Nat.floor (t / δ)
    have hfl_top : Tendsto fl atTop atTop := by
      rw [Filter.tendsto_atTop]
      intro B
      filter_upwards [Filter.eventually_ge_atTop (((B : ℝ) + 1) * δ)] with t ht
      dsimp only [fl]
      have hdiv : (B : ℝ) ≤ t / δ := by
        rw [le_div_iff₀ hδ]; linarith
      exact Nat.le_floor hdiv
    let rate : ℕ → ℝ := fun n => (-Real.log (H_cont ((n : ℝ) * δ))) / ((n : ℝ) * δ)
    have hratio_left : Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) + 1)) atTop (nhds 1) := by
      have hfn : ∀ᶠ n : ℕ in atTop,
          (n : ℝ) / ((n : ℝ) + 1) = 1 / (1 + ((n : ℝ))⁻¹) := by
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hnr]
      refine Tendsto.congr' (hfn.mono fun _ h => h.symm) ?_
      have hinv : Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have hden1 : Tendsto (fun n : ℕ => 1 + ((n : ℝ))⁻¹) atTop (nhds 1) := by
        simpa only [add_zero] using Filter.Tendsto.add tendsto_const_nhds hinv
      have hq : Tendsto (fun n : ℕ => 1 / (1 + ((n : ℝ))⁻¹)) atTop (nhds (1 / 1)) :=
        Filter.Tendsto.div tendsto_const_nhds hden1 one_ne_zero
      simpa only [div_one] using hq
    have hratio_right : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / (n : ℝ)) atTop (nhds 1) := by
      have hfn : ∀ᶠ n : ℕ in atTop,
          ((n : ℝ) + 1) / (n : ℝ) = 1 + ((n : ℝ))⁻¹ := by
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hnr]
      refine Tendsto.congr' (hfn.mono fun _ h => h.symm) ?_
      have hinv : Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      simpa using tendsto_const_nhds.add hinv
    have hlow_seq : Tendsto (fun n : ℕ => ((n : ℝ) / ((n : ℝ) + 1)) * rate n)
        atTop (nhds m_gap) := by
      simpa only [one_mul] using hratio_left.mul hm_δ_ces
    have hhigh_seq : Tendsto (fun n : ℕ => (((n : ℝ) + 1) / (n : ℝ)) * rate (n + 1))
        atTop (nhds m_gap) := by
      have hshift : Tendsto (fun n : ℕ => rate (n + 1)) atTop (nhds m_gap) :=
        hm_δ_ces.comp (tendsto_add_atTop_nat 1)
      simpa only [one_mul] using hratio_right.mul hshift
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (hlow_seq.comp hfl_top) (hhigh_seq.comp hfl_top) ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop δ] with t ht
      have ht_pos : 0 < t := lt_of_lt_of_le hδ ht
      have hfl1 : 1 ≤ fl t := Nat.le_floor (by exact_mod_cast (one_le_div hδ).mpr ht)
      have hfl_pos : (0 : ℝ) < (fl t : ℝ) := Nat.cast_pos.mpr (by omega)
      have hnδ_le : (fl t : ℝ) * δ ≤ t :=
        (le_div_iff₀ hδ).mp (Nat.floor_le (div_nonneg (le_of_lt ht_pos) (le_of_lt hδ)))
      have ht_lt : t < ((fl t : ℝ) + 1) * δ :=
        (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one (t / δ))
      have hH_anti : H_cont t ≤ H_cont ((fl t : ℝ) * δ) := by
        linarith [(hH_lip (by positivity) hnδ_le).1]
      have hHt_pos : 0 < H_cont t := (htwo_sided t (le_of_lt ht_pos)).1
      have hHn_le1 : H_cont ((fl t : ℝ) * δ) ≤ 1 := by
        rw [← hH0]; linarith [(hH_lip le_rfl (by positivity : (0 : ℝ) ≤ (fl t : ℝ) * δ)).1]
      have hfn_nn : 0 ≤ -Real.log (H_cont ((fl t : ℝ) * δ)) := by
        linarith [Real.log_nonpos (le_of_lt (htwo_sided _ (by positivity)).1) hHn_le1]
      have hlog_le : -Real.log (H_cont ((fl t : ℝ) * δ)) ≤ -Real.log (H_cont t) := by
        linarith [Real.log_le_log hHt_pos hH_anti]
      calc
        ((fl t : ℝ) / ((fl t : ℝ) + 1)) * rate (fl t)
            = (-Real.log (H_cont ((fl t : ℝ) * δ))) / (((fl t : ℝ) + 1) * δ) := by
              dsimp only [rate]
              field_simp [ne_of_gt hfl_pos, ne_of_gt hδ]
        _ ≤ (-Real.log (H_cont ((fl t : ℝ) * δ))) / t :=
              div_le_div_of_nonneg_left hfn_nn ht_pos (le_of_lt ht_lt)
        _ ≤ (-Real.log (H_cont t)) / t :=
              div_le_div_of_nonneg_right hlog_le (le_of_lt ht_pos)
    · filter_upwards [Filter.eventually_ge_atTop δ] with t ht
      have ht_pos : 0 < t := lt_of_lt_of_le hδ ht
      have hfl1 : 1 ≤ fl t := Nat.le_floor (by exact_mod_cast (one_le_div hδ).mpr ht)
      have hfl_pos : (0 : ℝ) < (fl t : ℝ) := Nat.cast_pos.mpr (by omega)
      have hnδ_le : (fl t : ℝ) * δ ≤ t :=
        (le_div_iff₀ hδ).mp (Nat.floor_le (div_nonneg (le_of_lt ht_pos) (le_of_lt hδ)))
      have ht_le : t ≤ ((fl t + 1 : ℕ) : ℝ) * δ := by
        push_cast; exact le_of_lt ((div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one (t / δ)))
      have hH_anti : H_cont (((fl t + 1 : ℕ) : ℝ) * δ) ≤ H_cont t := by
        linarith [(hH_lip (le_of_lt ht_pos) ht_le).1]
      have hHn1_pos : 0 < H_cont (((fl t + 1 : ℕ) : ℝ) * δ) :=
        (htwo_sided _ (by positivity)).1
      have hHt_le1 : H_cont t ≤ 1 := by
        rw [← hH0]; linarith [(hH_lip le_rfl (le_of_lt ht_pos)).1]
      have hfn1_nn : 0 ≤ -Real.log (H_cont (((fl t + 1 : ℕ) : ℝ) * δ)) := by
        have hle1 : H_cont (((fl t + 1 : ℕ) : ℝ) * δ) ≤ 1 := le_trans hH_anti hHt_le1
        linarith [Real.log_nonpos (le_of_lt hHn1_pos) hle1]
      have hlog_le : -Real.log (H_cont t) ≤ -Real.log (H_cont (((fl t + 1 : ℕ) : ℝ) * δ)) := by
        linarith [Real.log_le_log hHn1_pos hH_anti]
      calc
        (-Real.log (H_cont t)) / t
            ≤ (-Real.log (H_cont (((fl t + 1 : ℕ) : ℝ) * δ))) / t :=
              div_le_div_of_nonneg_right hlog_le (le_of_lt ht_pos)
        _ ≤ (-Real.log (H_cont (((fl t + 1 : ℕ) : ℝ) * δ))) / ((fl t : ℝ) * δ) :=
              div_le_div_of_nonneg_left hfn1_nn (mul_pos hfl_pos hδ) hnδ_le
        _ = (((fl t : ℝ) + 1) / (fl t : ℝ)) * rate (fl t + 1) := by
              dsimp only [rate]
              push_cast
              field_simp [ne_of_gt hfl_pos, ne_of_gt hδ]
  refine ⟨hcont, htwo_sided, m_gap, hm_lb, hm_ub, hcont_rate, fun Δt hΔt => ?_⟩
  rcases hmesh_lim Δt hΔt with ⟨μ, _, _, hμ_eff, hμ_ces⟩
  have hsub_ces :
      Tendsto (fun n : ℕ => (-Real.log (H_cont ((n : ℝ) * Δt))) / ((n : ℝ) * Δt))
        atTop (nhds m_gap) := by
    have hmul_top : Tendsto (fun n : ℕ => (n : ℝ) * Δt) atTop atTop :=
      Filter.Tendsto.atTop_mul_const hΔt tendsto_natCast_atTop_atTop
    exact hcont_rate.comp hmul_top
  have hμ_eq : μ = m_gap := tendsto_nhds_unique hμ_ces hsub_ces
  rwa [hμ_eq] at hμ_eff

/-- **Stage 1 Continuous-Time Positive-Time Compactness and All-Mesh Stieltjes Reflection
Positivity (Slab-Contraction-Free)**:
Along any 4D `SU(N)` (`N ≥ 2`) infinite-physical-volume scaling sequence (`β_k → +∞`,
`L_k(μ) a_k → +∞`, `m_k a_k → δ > 0`) for any gauge-invariant continuous zero-slice spatial
observable family `Oseq k` satisfying `0 < C_k(m_k / 2)` and the positive-time half-interval
ratio `c_half * C_k(m_k / 2) ≤ C_k(m_k)` (`0 < c_half`), lattice-spacing-uniform `O(a_k)`
equicontinuity extracts a subsequence `φ` and a single Lipschitz function `H_cont : ℝ → ℝ`
(`H_cont t = 1` for `t ≤ 0`) converging **uniformly on every compact interval `[0, T]`**,
matching the discrete `δ`-mesh ratios `C((n + 1) m) / C(m) → H_cont (n * δ)`, and satisfying
full all-order `IsStieltjesHankelPositiveCorrelator` on **every** continuum mesh `Δt > 0`. -/
theorem exists_subseq_continuousTime_positiveTimeOrigin_compactness_of_halfIntervalRatio
    {N : ℕ} (hN : 2 ≤ N) {Λ_L δ c_half : ℝ}
    (hΛ : 0 < Λ_L) (hδ : 0 < δ) (hc_pos : 0 < c_half)
    (Lseq : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (Lseq k μ)]
    (Mseq : ℕ → ℕ) (heven : ∀ k, Lseq k 0 = 2 * Mseq k)
    (βseq : ℕ → ℝ) (hβ_top : Tendsto βseq atTop atTop)
    (hphys_vol : ∀ μ : Fin 4,
      Tendsto (fun k => (Lseq k μ : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) atTop atTop)
    (mseq : ℕ → ℕ)
    (hmesh : Tendsto (fun k => (mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k))
      atTop (nhds δ))
    (Oseq : ∀ k, GaugeConfig N (Lseq k) → ℝ)
    (hO : ∀ k, IsZeroSliceSpatialObservable (Oseq k))
    (hO_gauge : ∀ (k : ℕ) (g : Site4D (Lseq k) → SUN N) (U : GaugeConfig N (Lseq k)),
      Oseq k (gaugeTransform g U) = Oseq k U)
    (hO_cont : ∀ k, Continuous (Oseq k))
    (hChalf_pos : ∀ᶠ k in atTop,
      0 < sliceConnectedCorrelator N (Lseq k) (βseq k) (Oseq k) (mseq k / 2))
    (hhalf_ratio : ∀ᶠ k in atTop,
      c_half *
        sliceConnectedCorrelator N (Lseq k) (βseq k) (Oseq k) (mseq k / 2) ≤
      sliceConnectedCorrelator N (Lseq k) (βseq k) (Oseq k) (mseq k)) :
    c_half ≤ 1 ∧
      ∃ (φ : ℕ → ℕ) (H_cont : ℝ → ℝ),
        StrictMono φ ∧
        (∀ t : ℝ, t ≤ 0 → H_cont t = 1) ∧
        (∀ {s t : ℝ}, 0 ≤ s → s ≤ t →
          0 ≤ H_cont s - H_cont t ∧
            H_cont s - H_cont t ≤ ((2 * (-Real.log c_half)) / δ) * (t - s)) ∧
        (∀ T : ℝ, 0 ≤ T → ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
          ∀ t ∈ Set.Icc (0 : ℝ) T,
            |posTimeStepCorrelator N (Lseq (φ j)) (βseq (φ j)) (Oseq (φ j)) (mseq (φ j))
              (twoLoopLatticeSpacing N Λ_L (βseq (φ j))) t - H_cont t| < ε) ∧
        (∀ n : ℕ,
          Tendsto
            (fun j =>
              sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j)) (Oseq (φ j))
                  ((n + 1) * mseq (φ j)) /
                sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j)) (Oseq (φ j)) (mseq (φ j)))
            atTop (nhds (H_cont ((n : ℝ) * δ)))) ∧
        (∀ Δt : ℝ, 0 < Δt →
          IsStieltjesHankelPositiveCorrelator (fun n : ℕ => H_cont ((n : ℝ) * Δt))) := by
  have hN1 : 1 ≤ N := by omega
  let aseq : ℕ → ℝ := fun k => twoLoopLatticeSpacing N Λ_L (βseq k)
  have ha0 : Tendsto aseq atTop (nhds 0) :=
    (tendsto_twoLoopLatticeSpacing_zero hN1 hΛ).comp hβ_top
  have ha_pos_ev : ∀ᶠ k in atTop, 0 < aseq k :=
    (hβ_top.eventually_gt_atTop 0).mono fun k hβk => twoLoopLatticeSpacing_pos hN1 hΛ hβk
  have hMa_top : Tendsto (fun k => (Mseq k : ℝ) * aseq k) atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro B
    filter_upwards [(hphys_vol 0).eventually_ge_atTop (2 * B)] with k hk
    have hL0 : (Lseq k 0 : ℝ) * aseq k = 2 * ((Mseq k : ℝ) * aseq k) := by
      rw [heven k]; push_cast; ring
    linarith
  have hM2_ev : ∀ᶠ k in atTop, 2 ≤ Mseq k := by
    filter_upwards [hMa_top.eventually_ge_atTop 2,
      ha0.eventually (gt_mem_nhds zero_lt_one)] with k hkM hka1
    have hle : (2 : ℝ) ≤ (Mseq k : ℝ) * 1 :=
      le_trans hkM (mul_le_mul_of_nonneg_left (le_of_lt hka1) (Nat.cast_nonneg _))
    exact_mod_cast (show (2 : ℝ) ≤ (Mseq k : ℝ) by linarith)
  have hm2_ev : ∀ᶠ k in atTop, 2 ≤ mseq k := by
    filter_upwards [hmesh.eventually (lt_mem_nhds (by linarith : δ / 2 < δ)),
      ha0.eventually (gt_mem_nhds (div_pos (half_pos hδ) two_pos)),
      ha_pos_ev] with k hkm hka hkap
    by_contra hlt
    have hm_le1 : (mseq k : ℝ) ≤ 1 := by exact_mod_cast (show mseq k ≤ 1 by omega)
    have hprod : (mseq k : ℝ) * aseq k ≤ 1 * aseq k :=
      mul_le_mul_of_nonneg_right hm_le1 (le_of_lt hkap)
    linarith
  have hhor_time : ∀ T : ℝ, 0 ≤ T → ∀ᶠ k in atTop,
      mseq k + Nat.floor (T / aseq k) + 2 ≤ Mseq k := by
    intro T hT
    filter_upwards [hmesh.eventually (gt_mem_nhds (by linarith : δ < δ + 1)),
      ha0.eventually (gt_mem_nhds zero_lt_one),
      hMa_top.eventually_ge_atTop (δ + T + 4),
      ha_pos_ev] with k hkm hka1 hkMa hkap
    have hfl : (Nat.floor (T / aseq k) : ℝ) * aseq k ≤ T :=
      (le_div_iff₀ hkap).mp (Nat.floor_le (div_nonneg hT (le_of_lt hkap)))
    have hprod : ((mseq k + Nat.floor (T / aseq k) + 2 : ℕ) : ℝ) * aseq k ≤
        (Mseq k : ℝ) * aseq k := by
      push_cast; rw [add_mul, add_mul]; dsimp only [aseq] at *; linarith
    exact_mod_cast le_of_mul_le_mul_right hprod hkap
  have h2m_ev : ∀ᶠ k in atTop, 2 * mseq k ≤ Mseq k := by
    filter_upwards [hmesh.eventually (gt_mem_nhds (by linarith : δ < δ + 1)),
      hMa_top.eventually_ge_atTop (2 * (δ + 1) + 1),
      ha_pos_ev] with k hkm hkMa hkap
    have hprod : ((2 * mseq k : ℕ) : ℝ) * aseq k ≤ (Mseq k : ℝ) * aseq k := by
      push_cast; linarith
    exact_mod_cast le_of_mul_le_mul_right hprod hkap
  have hc_le1 : c_half ≤ 1 := by
    obtain ⟨k, hM2k, hβk, hm2k, h2mk, hCh, hhr⟩ :=
      (hM2_ev.and ((hβ_top.eventually_gt_atTop 0).and
        (hm2_ev.and (h2m_ev.and (hChalf_pos.and hhalf_ratio))))).exists
    exact (sliceConnectedCorrelator_posTime_uniform_step_and_equicontinuity
      (heven k) hM2k (le_of_lt hβk) (hO k) (hO_gauge k) (hO_cont k) hm2k h2mk hc_pos hCh hhr).1
  refine ⟨hc_le1, ?_⟩
  let L_lip : ℝ := (2 * (-Real.log c_half)) / δ
  have hL_nn : 0 ≤ L_lip :=
    div_nonneg (by linarith [Real.log_nonpos (le_of_lt hc_pos) hc_le1]) (le_of_lt hδ)
  have hm_half_mesh :
      Tendsto (fun k => ((mseq k - mseq k / 2 : ℕ) : ℝ) * aseq k) atTop (nhds (δ / 2)) := by
    have hlow : Tendsto (fun k => ((mseq k : ℝ) * aseq k) / 2) atTop (nhds (δ / 2)) :=
      hmesh.div_const 2
    have hhigh : Tendsto (fun k => ((mseq k : ℝ) * aseq k + aseq k) / 2) atTop (nhds (δ / 2)) := by
      have hsum : Tendsto (fun k => (mseq k : ℝ) * aseq k + aseq k) atTop (nhds (δ + 0)) :=
        hmesh.add ha0
      rw [add_zero] at hsum
      exact hsum.div_const 2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
    · filter_upwards [ha_pos_ev] with k hkap
      have h1 : mseq k ≤ 2 * (mseq k - mseq k / 2) := by omega
      have h1r : (mseq k : ℝ) ≤ 2 * ((mseq k - mseq k / 2 : ℕ) : ℝ) := by exact_mod_cast h1
      have hm := mul_le_mul_of_nonneg_right h1r (le_of_lt hkap)
      linarith
    · filter_upwards [ha_pos_ev] with k hkap
      have h2 : 2 * (mseq k - mseq k / 2) ≤ mseq k + 1 := by omega
      have h2r : 2 * ((mseq k - mseq k / 2 : ℕ) : ℝ) ≤ (mseq k : ℝ) + 1 := by exact_mod_cast h2
      have hm := mul_le_mul_of_nonneg_right h2r (le_of_lt hkap)
      linarith
  let Lk : ℕ → ℝ := fun k => (-Real.log c_half) / (((mseq k - mseq k / 2 : ℕ) : ℝ) * aseq k)
  have hLk_tend : Tendsto Lk atTop (nhds L_lip) := by
    have hq : Tendsto Lk atTop (nhds ((-Real.log c_half) / (δ / 2))) :=
      Filter.Tendsto.div tendsto_const_nhds hm_half_mesh (ne_of_gt (half_pos hδ))
    have heq : (-Real.log c_half) / (δ / 2) = L_lip := by
      dsimp only [L_lip]; field_simp [ne_of_gt hδ]
    rwa [heq] at hq
  let Hk : ℕ → ℝ → ℝ := fun k t =>
    posTimeStepCorrelator N (Lseq k) (βseq k) (Oseq k) (mseq k) (aseq k) t
  let qRat : ℕ × ℕ → ℝ := fun idx => (idx.1 : ℝ) / ((idx.2 : ℝ) + 1)
  have hqRat_nn : ∀ idx : ℕ × ℕ, 0 ≤ qRat idx := fun idx => by dsimp [qRat]; positivity
  let xclamp : ℕ → (ℕ × ℕ → ℝ) := fun k idx => max 0 (min 1 (Hk k (qRat idx)))
  let Kset : Set (ℕ × ℕ → ℝ) := Set.univ.pi fun _ : ℕ × ℕ => Set.Icc (0 : ℝ) 1
  have hK_compact : IsCompact Kset := isCompact_univ_pi fun _ => isCompact_Icc
  have hx_mem : ∀ k : ℕ, xclamp k ∈ Kset := fun k idx _ =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  obtain ⟨Hq, hHq_mem, φ, hφ_mono, hφ_lim⟩ := hK_compact.tendsto_subseq hx_mem
  have hHq_bounds : ∀ idx : ℕ × ℕ, 0 ≤ Hq idx ∧ Hq idx ≤ 1 :=
    fun idx => hHq_mem idx (Set.mem_univ _)
  have hclamp_lim : ∀ idx : ℕ × ℕ, Tendsto (fun j => xclamp (φ j) idx) atTop (nhds (Hq idx)) :=
    tendsto_pi_nhds.mp hφ_lim
  have hHk_bounds_ev : ∀ T : ℝ, 0 ≤ T → ∀ᶠ k in atTop,
      ∀ t ∈ Set.Icc (0 : ℝ) T, 0 ≤ Hk k t ∧ Hk k t ≤ 1 := by
    intro T hT
    filter_upwards [hM2_ev, hβ_top.eventually_gt_atTop 0, hm2_ev, h2m_ev,
      hChalf_pos, hhalf_ratio, ha_pos_ev, hhor_time T hT]
      with k hM2k hβk hm2k h2mk hCh hhr hkap hhor t ht
    have hCm_pos : 0 < sliceConnectedCorrelator N (Lseq k) (βseq k) (Oseq k) (mseq k) :=
      lt_of_lt_of_le (mul_pos hc_pos hCh) hhr
    have hfl_le : Nat.floor (t / aseq k) ≤ Nat.floor (T / aseq k) :=
      Nat.floor_mono (div_le_div_of_nonneg_right ht.2 (le_of_lt hkap))
    dsimp only [Hk, posTimeStepCorrelator]
    rw [max_eq_left ht.1]
    have hnn := sliceConnectedCorrelator_nonneg_all_times
      (heven k) hM2k (le_of_lt hβk) (hO k) (hO_gauge k) (hO_cont k)
      (mseq k + Nat.floor (t / aseq k))
    have hanti := sliceConnectedCorrelator_unit_antitone
      (heven k) hM2k (le_of_lt hβk) (hO k) (hO_gauge k) (hO_cont k)
      (Nat.le_add_right (mseq k) (Nat.floor (t / aseq k))) (by omega)
    exact ⟨div_nonneg hnn (le_of_lt hCm_pos), (div_le_one hCm_pos).mpr hanti⟩
  have hHq_lim : ∀ idx : ℕ × ℕ,
      Tendsto (fun j => Hk (φ j) (qRat idx)) atTop (nhds (Hq idx)) := by
    intro idx
    have hev_eq : ∀ᶠ j in atTop, xclamp (φ j) idx = Hk (φ j) (qRat idx) := by
      filter_upwards [hφ_mono.tendsto_atTop.eventually
        (hHk_bounds_ev (qRat idx) (hqRat_nn idx))] with j hj
      rcases hj (qRat idx) ⟨hqRat_nn idx, le_rfl⟩ with ⟨h0, h1⟩
      dsimp only [xclamp]
      rw [min_eq_right h1, max_eq_right h0]
    exact (hclamp_lim idx).congr' hev_eq
  have hHq_zero : Hq (0, 0) = 1 := by
    have hq0 : qRat (0, 0) = 0 := by simp [qRat]
    have hev1 : ∀ᶠ j in atTop, Hk (φ j) (qRat (0, 0)) = 1 := by
      filter_upwards [hφ_mono.tendsto_atTop.eventually
        (hM2_ev.and ((hβ_top.eventually_gt_atTop 0).and (hChalf_pos.and hhalf_ratio)))]
        with j ⟨_, _, hCh, hhr⟩
      have hCm_pos : 0 < sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j))
          (Oseq (φ j)) (mseq (φ j)) := lt_of_lt_of_le (mul_pos hc_pos hCh) hhr
      dsimp only [Hk, posTimeStepCorrelator]
      rw [hq0, max_self, zero_div, Nat.floor_zero, Nat.add_zero]
      exact div_self (ne_of_gt hCm_pos)
    exact tendsto_nhds_unique (hHq_lim (0, 0))
      (tendsto_const_nhds.congr' (hev1.mono fun _ h => h.symm))
  have hHq_lip : ∀ {idx₁ idx₂ : ℕ × ℕ}, qRat idx₁ ≤ qRat idx₂ →
      0 ≤ Hq idx₁ - Hq idx₂ ∧ Hq idx₁ - Hq idx₂ ≤ L_lip * (qRat idx₂ - qRat idx₁) := by
    intro idx₁ idx₂ hq12
    have hdiff_lim : Tendsto (fun j => Hk (φ j) (qRat idx₁) - Hk (φ j) (qRat idx₂))
        atTop (nhds (Hq idx₁ - Hq idx₂)) :=
      (hHq_lim idx₁).sub (hHq_lim idx₂)
    have hrhs_lim :
        Tendsto (fun j => Lk (φ j) * ((qRat idx₂ - qRat idx₁) + aseq (φ j)))
          atTop (nhds (L_lip * (qRat idx₂ - qRat idx₁))) := by
      have ha_sub : Tendsto (fun j => (qRat idx₂ - qRat idx₁) + aseq (φ j))
          atTop (nhds ((qRat idx₂ - qRat idx₁) + 0)) :=
        tendsto_const_nhds.add (ha0.comp hφ_mono.tendsto_atTop)
      rw [add_zero] at ha_sub
      exact (hLk_tend.comp hφ_mono.tendsto_atTop).mul ha_sub
    have hev_step : ∀ᶠ j in atTop,
        0 ≤ Hk (φ j) (qRat idx₁) - Hk (φ j) (qRat idx₂) ∧
          Hk (φ j) (qRat idx₁) - Hk (φ j) (qRat idx₂) ≤
            Lk (φ j) * ((qRat idx₂ - qRat idx₁) + aseq (φ j)) := by
      filter_upwards [hφ_mono.tendsto_atTop.eventually
        (hM2_ev.and ((hβ_top.eventually_gt_atTop 0).and
          (hm2_ev.and (h2m_ev.and (hChalf_pos.and (hhalf_ratio.and
            (ha_pos_ev.and (hhor_time (qRat idx₂) (hqRat_nn idx₂)))))))))]
        with j ⟨hM2j, hβj, hm2j, h2mj, hCh, hhr, hkap, hhor⟩
      exact (sliceConnectedCorrelator_posTime_uniform_step_and_equicontinuity
        (heven (φ j)) hM2j (le_of_lt hβj) (hO (φ j)) (hO_gauge (φ j)) (hO_cont (φ j))
        hm2j h2mj hc_pos hCh hhr).2.2.2.2 hkap (hqRat_nn idx₁) hq12 (by omega)
    exact ⟨ge_of_tendsto hdiff_lim (hev_step.mono fun _ h => h.1),
      le_of_tendsto_of_tendsto hdiff_lim hrhs_lim (hev_step.mono fun _ h => h.2)⟩
  let Sset : ℝ → Set ℝ := fun t => Hq '' { idx : ℕ × ℕ | qRat idx ≤ max t 0 }
  let H_cont : ℝ → ℝ := fun t => sInf (Sset t)
  have hS_ne : ∀ t : ℝ, (Sset t).Nonempty := fun t =>
    ⟨Hq (0, 0), (0, 0), by change qRat (0, 0) ≤ max t 0; simp [qRat], rfl⟩
  have hS_bdd : ∀ t : ℝ, BddBelow (Sset t) := fun t =>
    ⟨0, by rintro _ ⟨idx, _, rfl⟩; exact (hHq_bounds idx).1⟩
  have hH_nonpos : ∀ t : ℝ, t ≤ 0 → H_cont t = 1 := by
    intro t ht
    have hmax : max t 0 = 0 := max_eq_right ht
    apply le_antisymm
    · refine le_trans (csInf_le (hS_bdd t) ⟨(0, 0), ?_, rfl⟩) (le_of_eq hHq_zero)
      change qRat (0, 0) ≤ max t 0; simp [qRat, hmax]
    · refine le_csInf (hS_ne t) ?_
      rintro _ ⟨idx, hidx, rfl⟩
      change qRat idx ≤ max t 0 at hidx
      rw [hmax] at hidx
      have hq_eq0 : qRat idx = qRat (0, 0) := by
        have h00 : qRat (0, 0) = 0 := by simp [qRat]
        linarith [hqRat_nn idx]
      have h1 := (hHq_lip (le_of_eq hq_eq0)).2
      have h2 := (hHq_lip (le_of_eq hq_eq0.symm)).2
      rw [hq_eq0, sub_self, mul_zero] at h1 h2
      linarith [hHq_zero]
  have hH_on_rat : ∀ idx₀ : ℕ × ℕ, H_cont (qRat idx₀) = Hq idx₀ := by
    intro idx₀
    apply le_antisymm
    · exact csInf_le (hS_bdd _) ⟨idx₀, by
        change qRat idx₀ ≤ max (qRat idx₀) 0; rw [max_eq_left (hqRat_nn idx₀)], rfl⟩
    · refine le_csInf (hS_ne _) ?_
      rintro _ ⟨idx, hidx, rfl⟩
      change qRat idx ≤ max (qRat idx₀) 0 at hidx
      rw [max_eq_left (hqRat_nn idx₀)] at hidx
      linarith [(hHq_lip hidx).1]
  have hH_lip : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t →
      0 ≤ H_cont s - H_cont t ∧ H_cont s - H_cont t ≤ L_lip * (t - s) := by
    intro s t hs hst
    have ht_nn : 0 ≤ t := le_trans hs hst
    have hsub : Sset s ⊆ Sset t := by
      rintro _ ⟨idx, hidx, rfl⟩
      refine ⟨idx, ?_, rfl⟩
      change qRat idx ≤ max s 0 at hidx
      rw [max_eq_left hs] at hidx
      change qRat idx ≤ max t 0
      rw [max_eq_left ht_nn]
      exact le_trans hidx hst
    have hanti : H_cont t ≤ H_cont s := csInf_le_csInf (hS_bdd t) (hS_ne s) hsub
    refine ⟨sub_nonneg.mpr hanti, ?_⟩
    have hr_bound : ∀ r : ℕ,
        H_cont s - H_cont t ≤ L_lip * ((t - s) + 2 / ((r : ℝ) + 1)) := by
      intro r
      have hr_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
      let p₁ : ℕ := Nat.floor (s * ((r : ℝ) + 1))
      let p₂ : ℕ := Nat.ceil (t * ((r : ℝ) + 1))
      have hq1_le_s : qRat (p₁, r) ≤ s := by
        dsimp only [qRat]
        exact (div_le_iff₀ hr_pos).mpr (Nat.floor_le (mul_nonneg hs (le_of_lt hr_pos)))
      have hs_lt_q1 : s - 1 / ((r : ℝ) + 1) < qRat (p₁, r) := by
        dsimp only [qRat]
        rw [lt_div_iff₀ hr_pos, sub_mul, div_mul_cancel₀ _ (ne_of_gt hr_pos)]
        have := Nat.lt_floor_add_one (s * ((r : ℝ) + 1))
        dsimp only [p₁]; linarith
      have ht_le_q2 : t ≤ qRat (p₂, r) := by
        dsimp only [qRat]
        exact (le_div_iff₀ hr_pos).mpr (Nat.le_ceil _)
      have hq2_le_t1 : qRat (p₂, r) ≤ t + 1 / ((r : ℝ) + 1) := by
        dsimp only [qRat]
        rw [div_le_iff₀ hr_pos, add_mul, div_mul_cancel₀ _ (ne_of_gt hr_pos)]
        by_cases hp2_zero : p₂ = 0
        · rw [hp2_zero, Nat.cast_zero]
          exact add_nonneg (mul_nonneg ht_nn (le_of_lt hr_pos)) zero_le_one
        · have hlt : (p₂ : ℝ) - 1 < t * ((r : ℝ) + 1) := by
            have h := Nat.ceil_lt_add_one (mul_nonneg ht_nn (le_of_lt hr_pos))
            dsimp only [p₂] at h ⊢
            linarith
          linarith
      have hHs_le : H_cont s ≤ Hq (p₁, r) :=
        csInf_le (hS_bdd s) ⟨(p₁, r), by
          change qRat (p₁, r) ≤ max s 0; rw [max_eq_left hs]; exact hq1_le_s, rfl⟩
      have hHq2_le : Hq (p₂, r) ≤ H_cont t := by
        refine le_csInf (hS_ne t) ?_
        rintro _ ⟨idx, hidx, rfl⟩
        change qRat idx ≤ max t 0 at hidx
        rw [max_eq_left ht_nn] at hidx
        linarith [(hHq_lip (le_trans hidx ht_le_q2)).1]
      have hq1_le_q2 : qRat (p₁, r) ≤ qRat (p₂, r) := le_trans hq1_le_s (le_trans hst ht_le_q2)
      have hq_diff : qRat (p₂, r) - qRat (p₁, r) ≤ (t - s) + 2 / ((r : ℝ) + 1) := by
        have : 1 / ((r : ℝ) + 1) + 1 / ((r : ℝ) + 1) = 2 / ((r : ℝ) + 1) := by ring
        linarith
      calc
        H_cont s - H_cont t ≤ Hq (p₁, r) - Hq (p₂, r) := by linarith
        _ ≤ L_lip * (qRat (p₂, r) - qRat (p₁, r)) := (hHq_lip hq1_le_q2).2
        _ ≤ L_lip * ((t - s) + 2 / ((r : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hq_diff hL_nn
    have hr_tend : Tendsto (fun r : ℕ => L_lip * ((t - s) + 2 / ((r : ℝ) + 1)))
        atTop (nhds (L_lip * (t - s))) := by
      have hinv : Tendsto (fun r : ℕ => 2 / ((r : ℝ) + 1)) atTop (nhds 0) := by
        have h1 : Tendsto (fun r : ℕ => ((r : ℝ) + 1)⁻¹) atTop (nhds 0) :=
          tendsto_inv_atTop_zero.comp
            (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
        have hfn : (fun r : ℕ => 2 / ((r : ℝ) + 1)) = fun r : ℕ => 2 * ((r : ℝ) + 1)⁻¹ := by
          funext r; ring
        rw [hfn]
        simpa only [mul_zero] using h1.const_mul 2
      have hadd : Tendsto (fun r : ℕ => (t - s) + 2 / ((r : ℝ) + 1)) atTop (nhds ((t - s) + 0)) :=
        tendsto_const_nhds.add hinv
      rw [add_zero] at hadd
      exact hadd.const_mul L_lip
    exact ge_of_tendsto hr_tend (Filter.Eventually.of_forall hr_bound)
  have hunif : ∀ T : ℝ, 0 ≤ T → ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      ∀ t ∈ Set.Icc (0 : ℝ) T, |Hk (φ j) t - H_cont t| < ε := by
    intro T hT ε hε
    let r : ℕ := Nat.ceil ((3 * (L_lip + 1)) / ε)
    have hr_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
    have hstep_lt : L_lip * (1 / ((r : ℝ) + 1)) < ε / 3 := by
      have hceil : (3 * (L_lip + 1)) / ε ≤ (r : ℝ) := Nat.le_ceil _
      have hlt_r : (3 * L_lip) / ε < (r : ℝ) + 1 := by
        have : (3 * L_lip) / ε < (3 * (L_lip + 1)) / ε :=
          div_lt_div_of_pos_right (by linarith) hε
        linarith
      have hm := (div_lt_iff₀ hε).mp hlt_r
      rw [mul_one_div, div_lt_div_iff₀ hr_pos (by norm_num : (0 : ℝ) < 3)]
      linarith
    let P_max : ℕ := Nat.ceil (T * ((r : ℝ) + 1)) + 1
    have hfin_ev : ∀ᶠ j in atTop,
        ∀ p ∈ Finset.range (P_max + 1), |Hk (φ j) (qRat (p, r)) - H_cont (qRat (p, r))| < ε / 3 := by
      rw [Filter.eventually_all_finset]
      intro p _
      have hlim_p := hHq_lim (p, r)
      rw [← hH_on_rat (p, r)] at hlim_p
      exact (Metric.tendsto_nhds.mp hlim_p (ε / 3) (by positivity)).mono fun j hj => by
        rwa [Real.dist_eq] at hj
    have hanti_ev : ∀ᶠ j in atTop,
        mseq (φ j) + Nat.floor (qRat (P_max, r) / aseq (φ j)) + 2 ≤ Mseq (φ j) ∧
          2 ≤ Mseq (φ j) ∧ 0 < βseq (φ j) ∧ 0 < aseq (φ j) ∧
          0 < sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j)) (Oseq (φ j)) (mseq (φ j)) := by
      filter_upwards [hφ_mono.tendsto_atTop.eventually
        ((hhor_time (qRat (P_max, r)) (hqRat_nn (P_max, r))).and
          (hM2_ev.and ((hβ_top.eventually_gt_atTop 0).and
            (ha_pos_ev.and (hChalf_pos.and hhalf_ratio)))))]
        with j ⟨hhor, hM2j, hβj, hkap, hCh, hhr⟩
      exact ⟨hhor, hM2j, hβj, hkap, lt_of_lt_of_le (mul_pos hc_pos hCh) hhr⟩
    filter_upwards [hfin_ev, hanti_ev] with j hfin ⟨hhor, hM2j, hβj, hkap, hCm_pos⟩ t ht
    let p : ℕ := Nat.floor (t * ((r : ℝ) + 1))
    have hp_lt : p < P_max := by
      have h1 : p ≤ Nat.ceil (T * ((r : ℝ) + 1)) := by
        have hfl_le : (p : ℝ) ≤ T * ((r : ℝ) + 1) :=
          le_trans (Nat.floor_le (mul_nonneg ht.1 (le_of_lt hr_pos)))
            (mul_le_mul_of_nonneg_right ht.2 (le_of_lt hr_pos))
        exact_mod_cast le_trans hfl_le (Nat.le_ceil _)
      dsimp only [P_max]; omega
    have hp_mem : p ∈ Finset.range (P_max + 1) := Finset.mem_range.mpr (by omega)
    have hp1_mem : p + 1 ∈ Finset.range (P_max + 1) := Finset.mem_range.mpr (by omega)
    have hqp_le_t : qRat (p, r) ≤ t :=
      (div_le_iff₀ hr_pos).mpr (Nat.floor_le (mul_nonneg ht.1 (le_of_lt hr_pos)))
    have ht_le_qp1 : t ≤ qRat (p + 1, r) := by
      dsimp only [qRat]; push_cast
      exact le_of_lt ((lt_div_iff₀ hr_pos).mpr (Nat.lt_floor_add_one _))
    have hqp1_le_qmax : qRat (p + 1, r) ≤ qRat (P_max, r) := by
      dsimp only [qRat]
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hr_pos)
      exact_mod_cast (show p + 1 ≤ P_max by omega)
    have hHk_mono : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → v ≤ qRat (P_max, r) →
        Hk (φ j) v ≤ Hk (φ j) u := by
      intro u v hu huv hvmax
      dsimp only [Hk, posTimeStepCorrelator]
      rw [max_eq_left hu, max_eq_left (le_trans hu huv)]
      have hfl1 : Nat.floor (u / aseq (φ j)) ≤ Nat.floor (v / aseq (φ j)) :=
        Nat.floor_mono (div_le_div_of_nonneg_right huv (le_of_lt hkap))
      have hfl2 : Nat.floor (v / aseq (φ j)) ≤ Nat.floor (qRat (P_max, r) / aseq (φ j)) :=
        Nat.floor_mono (div_le_div_of_nonneg_right hvmax (le_of_lt hkap))
      have hc_anti := sliceConnectedCorrelator_unit_antitone
        (heven (φ j)) hM2j (le_of_lt hβj) (hO (φ j)) (hO_gauge (φ j)) (hO_cont (φ j))
        (by omega : mseq (φ j) + Nat.floor (u / aseq (φ j)) ≤
          mseq (φ j) + Nat.floor (v / aseq (φ j))) (by omega)
      exact div_le_div_of_nonneg_right hc_anti (le_of_lt hCm_pos)
    have hHk_low : Hk (φ j) (qRat (p + 1, r)) ≤ Hk (φ j) t :=
      hHk_mono ht.1 ht_le_qp1 hqp1_le_qmax
    have hHk_high : Hk (φ j) t ≤ Hk (φ j) (qRat (p, r)) :=
      hHk_mono (hqRat_nn (p, r)) hqp_le_t (le_trans ht_le_qp1 hqp1_le_qmax)
    have hHc_low : H_cont (qRat (p + 1, r)) ≤ H_cont t := by
      linarith [(hH_lip ht.1 ht_le_qp1).1]
    have hHc_high : H_cont t ≤ H_cont (qRat (p, r)) := by
      linarith [(hH_lip (hqRat_nn (p, r)) hqp_le_t).1]
    have hHc_step : H_cont (qRat (p, r)) - H_cont (qRat (p + 1, r)) < ε / 3 := by
      have h1 := (hH_lip (hqRat_nn (p, r)) (le_trans hqp_le_t ht_le_qp1)).2
      have hdiff_q : qRat (p + 1, r) - qRat (p, r) = 1 / ((r : ℝ) + 1) := by
        dsimp only [qRat]; push_cast; field_simp [ne_of_gt hr_pos]; ring
      rw [hdiff_q] at h1
      exact lt_of_le_of_lt h1 hstep_lt
    have he0 := abs_lt.mp (hfin p hp_mem)
    have he1 := abs_lt.mp (hfin (p + 1) hp1_mem)
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hpt_lim : ∀ t : ℝ, 0 ≤ t → Tendsto (fun j => Hk (φ j) t) atTop (nhds (H_cont t)) := by
    intro t ht
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hunif t ht ε hε] with j hj
    rw [Real.dist_eq]
    exact hj t ⟨ht, le_rfl⟩
  have hdisc_lim : ∀ n : ℕ,
      Tendsto
        (fun j =>
          sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j)) (Oseq (φ j))
              ((n + 1) * mseq (φ j)) /
            sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j)) (Oseq (φ j)) (mseq (φ j)))
        atTop (nhds (H_cont ((n : ℝ) * δ))) := by
    intro n
    have hnδ_nn : 0 ≤ (n : ℝ) * δ := mul_nonneg (Nat.cast_nonneg n) (le_of_lt hδ)
    have hbase := hpt_lim ((n : ℝ) * δ) hnδ_nn
    have herr_zero :
        Tendsto (fun j =>
          sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j)) (Oseq (φ j))
              ((n + 1) * mseq (φ j)) /
            sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j)) (Oseq (φ j)) (mseq (φ j)) -
          Hk (φ j) ((n : ℝ) * δ)) atTop (nhds 0) := by
      have hbound_zero :
          Tendsto (fun j =>
            Lk (φ j) * ((n : ℝ) * |(mseq (φ j) : ℝ) * aseq (φ j) - δ| + aseq (φ j)))
            atTop (nhds 0) := by
        have hm_sub : Tendsto (fun j => |(mseq (φ j) : ℝ) * aseq (φ j) - δ|) atTop (nhds 0) := by
          have h1 : Tendsto (fun j => (mseq (φ j) : ℝ) * aseq (φ j) - δ) atTop (nhds (δ - δ)) :=
            (hmesh.comp hφ_mono.tendsto_atTop).sub tendsto_const_nhds
          rw [sub_self] at h1
          simpa using h1.abs
        have hinner : Tendsto
            (fun j => (n : ℝ) * |(mseq (φ j) : ℝ) * aseq (φ j) - δ| + aseq (φ j))
            atTop (nhds ((n : ℝ) * 0 + 0)) :=
          (hm_sub.const_mul (n : ℝ)).add (ha0.comp hφ_mono.tendsto_atTop)
        simp only [mul_zero, add_zero] at hinner
        simpa only [Function.comp_apply, mul_zero] using
          (hLk_tend.comp hφ_mono.tendsto_atTop).mul hinner
      refine squeeze_zero_norm' ?_ hbound_zero
      filter_upwards [hφ_mono.tendsto_atTop.eventually
        (hM2_ev.and ((hβ_top.eventually_gt_atTop 0).and
          (hm2_ev.and (h2m_ev.and (hChalf_pos.and (hhalf_ratio.and (ha_pos_ev.and
            ((hhor_time ((n : ℝ) * δ) hnδ_nn).and
              ((hmesh.eventually (gt_mem_nhds (by linarith : δ < δ + 1))).and
                (hMa_top.eventually_ge_atTop (((n + 2 : ℕ) : ℝ) * (δ + 1))))))))))))]
        with j ⟨hM2j, hβj, hm2j, h2mj, hCh, hhr, hkap, hhor1, hmj, hkMa⟩
      rw [Real.norm_eq_abs]
      dsimp only [Hk, posTimeStepCorrelator]
      rw [max_eq_left hnδ_nn]
      have hnm_eq : (n + 1) * mseq (φ j) = mseq (φ j) + n * mseq (φ j) := by ring
      rw [hnm_eq]
      have hnm_le_M : mseq (φ j) + n * mseq (φ j) ≤ Mseq (φ j) := by
        have hprod : ((mseq (φ j) + n * mseq (φ j) : ℕ) : ℝ) * aseq (φ j) ≤
            (Mseq (φ j) : ℝ) * aseq (φ j) := by
          have hlhs : ((mseq (φ j) + n * mseq (φ j) : ℕ) : ℝ) * aseq (φ j) =
              ((n : ℝ) + 1) * ((mseq (φ j) : ℝ) * aseq (φ j)) := by push_cast; ring
          have h1 : ((n : ℝ) + 1) * ((mseq (φ j) : ℝ) * aseq (φ j)) ≤
              ((n : ℝ) + 1) * (δ + 1) :=
            mul_le_mul_of_nonneg_left (le_of_lt hmj) (by positivity)
          have h2 : ((n : ℝ) + 1) * (δ + 1) ≤ ((n + 2 : ℕ) : ℝ) * (δ + 1) := by
            push_cast; nlinarith
          rw [hlhs]
          exact le_trans h1 (le_trans h2 hkMa)
        exact_mod_cast le_of_mul_le_mul_right hprod hkap
      rcases sliceConnectedCorrelator_posTime_uniform_step_and_equicontinuity
        (heven (φ j)) hM2j (le_of_lt hβj) (hO (φ j)) (hO_gauge (φ j)) (hO_cont (φ j))
        hm2j h2mj hc_pos hCh hhr with ⟨_, _, _, hdisc_v, _⟩
      let d₁ : ℕ := n * mseq (φ j)
      let d₂ : ℕ := Nat.floor (((n : ℝ) * δ) / aseq (φ j))
      have habs_disc :
          |sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j)) (Oseq (φ j)) (mseq (φ j) + d₁) /
              sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j)) (Oseq (φ j)) (mseq (φ j)) -
            sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j)) (Oseq (φ j)) (mseq (φ j) + d₂) /
              sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j)) (Oseq (φ j)) (mseq (φ j))| ≤
            ((-Real.log c_half) / ((mseq (φ j) - mseq (φ j) / 2 : ℕ) : ℝ)) *
              |(d₁ : ℝ) - (d₂ : ℝ)| := by
        rcases le_total d₁ d₂ with h12 | h21
        · rcases hdisc_v h12 (by omega) with ⟨h0, hle⟩
          rw [abs_of_nonneg h0, abs_sub_comm (d₁ : ℝ) (d₂ : ℝ),
            abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h12)), ← Nat.cast_sub h12]
          exact hle
        · rcases hdisc_v h21 hnm_le_M with ⟨h0, hle⟩
          rw [abs_sub_comm, abs_of_nonneg h0,
            abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h21)), ← Nat.cast_sub h21]
          exact hle
      have hstep_dist : |(d₁ : ℝ) - (d₂ : ℝ)| * aseq (φ j) ≤
          (n : ℝ) * |(mseq (φ j) : ℝ) * aseq (φ j) - δ| + aseq (φ j) := by
        have hlhs_abs : |(d₁ : ℝ) - (d₂ : ℝ)| * aseq (φ j) =
            |(d₁ : ℝ) * aseq (φ j) - (d₂ : ℝ) * aseq (φ j)| := by
          rw [← sub_mul, abs_mul, abs_of_pos hkap]
        rw [hlhs_abs]
        have hd1_eq : (d₁ : ℝ) * aseq (φ j) = (n : ℝ) * ((mseq (φ j) : ℝ) * aseq (φ j)) := by
          dsimp only [d₁]; push_cast; ring
        have hfl_le : (d₂ : ℝ) * aseq (φ j) ≤ (n : ℝ) * δ :=
          (le_div_iff₀ hkap).mp (Nat.floor_le (div_nonneg hnδ_nn (le_of_lt hkap)))
        have hfl_gt : (n : ℝ) * δ - aseq (φ j) < (d₂ : ℝ) * aseq (φ j) := by
          have h := (div_lt_iff₀ hkap).mp (Nat.lt_floor_add_one (((n : ℝ) * δ) / aseq (φ j)))
          dsimp only [d₂] at h ⊢; linarith
        have hfl_abs : |(n : ℝ) * δ - (d₂ : ℝ) * aseq (φ j)| ≤ aseq (φ j) :=
          abs_le.mpr ⟨by linarith, by linarith⟩
        calc
          |(d₁ : ℝ) * aseq (φ j) - (d₂ : ℝ) * aseq (φ j)|
              = |((n : ℝ) * ((mseq (φ j) : ℝ) * aseq (φ j)) - (n : ℝ) * δ) +
                  ((n : ℝ) * δ - (d₂ : ℝ) * aseq (φ j))| := by rw [hd1_eq]; ring_nf
          _ ≤ |(n : ℝ) * ((mseq (φ j) : ℝ) * aseq (φ j) - δ)| +
                |(n : ℝ) * δ - (d₂ : ℝ) * aseq (φ j)| := by
                simpa [mul_sub] using abs_add_le
                  ((n : ℝ) * ((mseq (φ j) : ℝ) * aseq (φ j)) - (n : ℝ) * δ)
                  ((n : ℝ) * δ - (d₂ : ℝ) * aseq (φ j))
          _ ≤ (n : ℝ) * |(mseq (φ j) : ℝ) * aseq (φ j) - δ| + aseq (φ j) := by
                rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
                linarith
      have hm_sub_pos : (0 : ℝ) < ((mseq (φ j) - mseq (φ j) / 2 : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (by omega)
      have hLk_nn : 0 ≤ Lk (φ j) :=
        div_nonneg (by linarith [Real.log_nonpos (le_of_lt hc_pos) hc_le1]) (by positivity)
      calc
        |sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j)) (Oseq (φ j)) (mseq (φ j) + d₁) /
            sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j)) (Oseq (φ j)) (mseq (φ j)) -
          sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j)) (Oseq (φ j)) (mseq (φ j) + d₂) /
            sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j)) (Oseq (φ j)) (mseq (φ j))|
            ≤ ((-Real.log c_half) / ((mseq (φ j) - mseq (φ j) / 2 : ℕ) : ℝ)) *
                |(d₁ : ℝ) - (d₂ : ℝ)| := habs_disc
        _ = Lk (φ j) * (|(d₁ : ℝ) - (d₂ : ℝ)| * aseq (φ j)) := by
              dsimp only [Lk]
              field_simp [ne_of_gt hm_sub_pos, ne_of_gt hkap]
        _ ≤ Lk (φ j) * ((n : ℝ) * |(mseq (φ j) : ℝ) * aseq (φ j) - δ| + aseq (φ j)) :=
              mul_le_mul_of_nonneg_left hstep_dist hLk_nn
    simpa using herr_zero.add hbase
  have hcont_kernel : ∀ (K : ℕ) (s : Fin (K + 1) → ℝ), (∀ i, 0 ≤ s i) →
      ∀ (t₀ : ℝ), 0 ≤ t₀ → ∀ (c : Fin (K + 1) → ℂ),
        (∑ i : Fin (K + 1), ∑ l : Fin (K + 1),
            star (c i) * c l * (H_cont (s i + s l + t₀) : ℂ)).im = 0 ∧
          0 ≤ (∑ i : Fin (K + 1), ∑ l : Fin (K + 1),
            star (c i) * c l * (H_cont (s i + s l + t₀) : ℂ)).re := by
    intro K s hs_nn t₀ ht₀ c
    let u : Fin (K + 1) → ℝ := fun i => s i + t₀ / 2
    have hu_nn : ∀ i, 0 ≤ u i := fun i => by dsimp [u]; linarith [hs_nn i]
    let U_max : ℝ := 2 * (∑ i : Fin (K + 1), u i) + 1
    have hU_nn : 0 ≤ U_max := by
      dsimp only [U_max]
      have hsum_nn : 0 ≤ ∑ i : Fin (K + 1), u i := Finset.sum_nonneg fun i _ => hu_nn i
      linarith
    have hu_sum_le : ∀ i l : Fin (K + 1), u i + u l ≤ U_max := by
      intro i l
      dsimp only [U_max]
      have hi : u i ≤ ∑ r : Fin (K + 1), u r :=
        Finset.single_le_sum (fun r _ => hu_nn r) (Finset.mem_univ i)
      have hl : u l ≤ ∑ r : Fin (K + 1), u r :=
        Finset.single_le_sum (fun r _ => hu_nn r) (Finset.mem_univ l)
      linarith
    have hpair_lim : ∀ i l : Fin (K + 1),
        Tendsto (fun j =>
          sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j)) (Oseq (φ j))
              (mseq (φ j) + (Nat.floor (u i / aseq (φ j)) + Nat.floor (u l / aseq (φ j)))) /
            sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j)) (Oseq (φ j)) (mseq (φ j)))
          atTop (nhds (H_cont (s i + s l + t₀))) := by
      intro i l
      have hus_eq : u i + u l = s i + s l + t₀ := by dsimp [u]; ring
      rw [← hus_eq]
      have hbase := hpt_lim (u i + u l) (add_nonneg (hu_nn i) (hu_nn l))
      have herr : Tendsto (fun j =>
          sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j)) (Oseq (φ j))
              (mseq (φ j) + (Nat.floor (u i / aseq (φ j)) + Nat.floor (u l / aseq (φ j)))) /
            sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j)) (Oseq (φ j)) (mseq (φ j)) -
          Hk (φ j) (u i + u l)) atTop (nhds 0) := by
        have hLa0 : Tendsto (fun j => Lk (φ j) * aseq (φ j)) atTop (nhds 0) := by
          simpa only [Function.comp_apply, mul_zero] using
            (hLk_tend.comp hφ_mono.tendsto_atTop).mul (ha0.comp hφ_mono.tendsto_atTop)
        refine squeeze_zero_norm' ?_ hLa0
        filter_upwards [hφ_mono.tendsto_atTop.eventually
          (hM2_ev.and ((hβ_top.eventually_gt_atTop 0).and
            (hm2_ev.and (h2m_ev.and (hChalf_pos.and (hhalf_ratio.and
              (ha_pos_ev.and (hhor_time U_max hU_nn))))))))]
          with j ⟨hM2j, hβj, hm2j, h2mj, hCh, hhr, hkap, hhor⟩
        rw [Real.norm_eq_abs]
        dsimp only [Hk, posTimeStepCorrelator]
        rw [max_eq_left (add_nonneg (hu_nn i) (hu_nn l))]
        let d₁ : ℕ := Nat.floor (u i / aseq (φ j)) + Nat.floor (u l / aseq (φ j))
        let d₂ : ℕ := Nat.floor ((u i + u l) / aseq (φ j))
        have hd1_le_d2 : d₁ ≤ d₂ := by
          have h1 : (Nat.floor (u i / aseq (φ j)) : ℝ) ≤ u i / aseq (φ j) :=
            Nat.floor_le (div_nonneg (hu_nn i) (le_of_lt hkap))
          have h2 : (Nat.floor (u l / aseq (φ j)) : ℝ) ≤ u l / aseq (φ j) :=
            Nat.floor_le (div_nonneg (hu_nn l) (le_of_lt hkap))
          have hsum : (d₁ : ℝ) ≤ (u i + u l) / aseq (φ j) := by
            dsimp only [d₁]; push_cast
            rw [add_div (u i) (u l) (aseq (φ j))]; linarith
          exact Nat.le_floor hsum
        have hd2_le_d1_1 : d₂ ≤ d₁ + 1 := by
          have h1 := Nat.lt_floor_add_one (u i / aseq (φ j))
          have h2 := Nat.lt_floor_add_one (u l / aseq (φ j))
          have hlt : (u i + u l) / aseq (φ j) < ((d₁ + 2 : ℕ) : ℝ) := by
            dsimp only [d₁]; push_cast
            rw [add_div (u i) (u l) (aseq (φ j))]; linarith
          have hfl_lt : d₂ < d₁ + 2 :=
            (Nat.floor_lt (div_nonneg (add_nonneg (hu_nn i) (hu_nn l)) (le_of_lt hkap))).mpr hlt
          omega
        have hd2_le_U : d₂ ≤ Nat.floor (U_max / aseq (φ j)) :=
          Nat.floor_mono (div_le_div_of_nonneg_right (hu_sum_le i l) (le_of_lt hkap))
        rcases (sliceConnectedCorrelator_posTime_uniform_step_and_equicontinuity
          (heven (φ j)) hM2j (le_of_lt hβj) (hO (φ j)) (hO_gauge (φ j)) (hO_cont (φ j))
          hm2j h2mj hc_pos hCh hhr).2.2.2.1 hd1_le_d2 (by omega) with ⟨h0, hle⟩
        rw [abs_of_nonneg h0]
        have hsub_le1 : ((d₂ - d₁ : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (show d₂ - d₁ ≤ 1 by omega)
        have hη_nn : 0 ≤ (-Real.log c_half) / ((mseq (φ j) - mseq (φ j) / 2 : ℕ) : ℝ) :=
          div_nonneg (by linarith [Real.log_nonpos (le_of_lt hc_pos) hc_le1]) (Nat.cast_nonneg _)
        have hm_sub_pos : (0 : ℝ) < ((mseq (φ j) - mseq (φ j) / 2 : ℕ) : ℝ) :=
          Nat.cast_pos.mpr (by omega)
        refine le_trans hle ?_
        calc
          ((-Real.log c_half) / ((mseq (φ j) - mseq (φ j) / 2 : ℕ) : ℝ)) * ((d₂ - d₁ : ℕ) : ℝ)
              ≤ ((-Real.log c_half) / ((mseq (φ j) - mseq (φ j) / 2 : ℕ) : ℝ)) * 1 :=
                mul_le_mul_of_nonneg_left hsub_le1 hη_nn
          _ = Lk (φ j) * aseq (φ j) := by
                dsimp only [Lk]; field_simp [ne_of_gt hm_sub_pos, ne_of_gt hkap]
      simpa using herr.add hbase
    have hsum_lim :
        Tendsto (fun j =>
          ∑ i : Fin (K + 1), ∑ l : Fin (K + 1),
            star (c i) * c l *
              ((sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j)) (Oseq (φ j))
                  (mseq (φ j) + (Nat.floor (u i / aseq (φ j)) + Nat.floor (u l / aseq (φ j)))) /
                sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j)) (Oseq (φ j))
                  (mseq (φ j)) : ℝ) : ℂ))
          atTop
          (nhds (∑ i : Fin (K + 1), ∑ l : Fin (K + 1),
            star (c i) * c l * (H_cont (s i + s l + t₀) : ℂ))) :=
      tendsto_finsetSum _ fun i _ =>
        tendsto_finsetSum _ fun l _ =>
          tendsto_const_nhds.mul
            (Complex.continuous_ofReal.continuousAt.tendsto.comp (hpair_lim i l))
    have him_lim := Complex.continuous_im.continuousAt.tendsto.comp hsum_lim
    have hre_lim := Complex.continuous_re.continuousAt.tendsto.comp hsum_lim
    have hev_psd : ∀ᶠ j in atTop,
        (∑ i : Fin (K + 1), ∑ l : Fin (K + 1),
            star (c i) * c l *
              ((sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j)) (Oseq (φ j))
                  (mseq (φ j) + (Nat.floor (u i / aseq (φ j)) + Nat.floor (u l / aseq (φ j)))) /
                sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j)) (Oseq (φ j))
                  (mseq (φ j)) : ℝ) : ℂ)).im = 0 ∧
          0 ≤ (∑ i : Fin (K + 1), ∑ l : Fin (K + 1),
            star (c i) * c l *
              ((sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j)) (Oseq (φ j))
                  (mseq (φ j) + (Nat.floor (u i / aseq (φ j)) + Nat.floor (u l / aseq (φ j)))) /
                sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j)) (Oseq (φ j))
                  (mseq (φ j)) : ℝ) : ℂ)).re := by
      filter_upwards [hφ_mono.tendsto_atTop.eventually
        (hM2_ev.and ((hβ_top.eventually_gt_atTop 0).and
          (hChalf_pos.and (hhalf_ratio.and (ha_pos_ev.and (hhor_time U_max hU_nn))))))]
        with j ⟨hM2j, hβj, hCh, hhr, hkap, hhor⟩
      have hCm_pos : 0 < sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j))
          (Oseq (φ j)) (mseq (φ j)) := lt_of_lt_of_le (mul_pos hc_pos hCh) hhr
      let Zj : ℝ := (sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j))
        (Oseq (φ j)) (mseq (φ j)))⁻¹
      have hZj_nn : 0 ≤ Zj := inv_nonneg.mpr (le_of_lt hCm_pos)
      let τj : Fin (K + 1) → ℕ := fun i => mseq (φ j) / 2 + Nat.floor (u i / aseq (φ j))
      have hfl_U : ∀ i : Fin (K + 1),
          Nat.floor (u i / aseq (φ j)) ≤ Nat.floor (U_max / aseq (φ j)) := fun i =>
        Nat.floor_mono (div_le_div_of_nonneg_right
          (by have := hu_sum_le i i; linarith [hu_nn i]) (le_of_lt hkap))
      by_cases hpar : mseq (φ j) % 2 = 0
      · have hτM : ∀ i : Fin (K + 1), τj i ≤ Mseq (φ j) := fun i => by
          have := hfl_U i; dsimp only [τj]; omega
        have hhk := sliceConnectedCorrelator_hankel_sampled_complex_nonneg
          (heven (φ j)) (βseq (φ j)) (hO (φ j)) (hO_cont (φ j)) τj hτM c
        have hfac :
            (∑ i : Fin (K + 1), ∑ l : Fin (K + 1),
                star (c i) * c l *
                  ((sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j)) (Oseq (φ j))
                      (mseq (φ j) + (Nat.floor (u i / aseq (φ j)) + Nat.floor (u l / aseq (φ j)))) /
                    sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j)) (Oseq (φ j))
                      (mseq (φ j)) : ℝ) : ℂ)) =
              (Zj : ℂ) *
                ∑ i : Fin (K + 1), ∑ l : Fin (K + 1),
                  star (c i) * c l *
                    (sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j)) (Oseq (φ j))
                      (τj i + τj l) : ℂ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          have hadd : mseq (φ j) + (Nat.floor (u i / aseq (φ j)) + Nat.floor (u l / aseq (φ j))) =
              τj i + τj l := by dsimp only [τj]; omega
          rw [hadd, div_eq_inv_mul]; dsimp only [Zj]; push_cast; ring
        rw [hfac, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hhk.1,
          mul_zero, zero_mul, add_zero, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
        exact ⟨rfl, mul_nonneg hZj_nn hhk.2⟩
      · have hτM : ∀ i : Fin (K + 1), τj i + 1 ≤ Mseq (φ j) := fun i => by
          have := hfl_U i; dsimp only [τj]; omega
        have hhk := sliceConnectedCorrelator_shiftedHankel_sampled_complex_nonneg
          (heven (φ j)) hM2j (le_of_lt hβj) (hO (φ j)) (hO_gauge (φ j)) (hO_cont (φ j)) τj hτM c
        have hfac :
            (∑ i : Fin (K + 1), ∑ l : Fin (K + 1),
                star (c i) * c l *
                  ((sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j)) (Oseq (φ j))
                      (mseq (φ j) + (Nat.floor (u i / aseq (φ j)) + Nat.floor (u l / aseq (φ j)))) /
                    sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j)) (Oseq (φ j))
                      (mseq (φ j)) : ℝ) : ℂ)) =
              (Zj : ℂ) *
                ∑ i : Fin (K + 1), ∑ l : Fin (K + 1),
                  star (c i) * c l *
                    (sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j)) (Oseq (φ j))
                      (τj i + τj l + 1) : ℂ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          have hadd : mseq (φ j) + (Nat.floor (u i / aseq (φ j)) + Nat.floor (u l / aseq (φ j))) =
              τj i + τj l + 1 := by dsimp only [τj]; omega
          rw [hadd, div_eq_inv_mul]; dsimp only [Zj]; push_cast; ring
        rw [hfac, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hhk.1,
          mul_zero, zero_mul, add_zero, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
        exact ⟨rfl, mul_nonneg hZj_nn hhk.2⟩
    exact ⟨tendsto_nhds_unique him_lim
      (tendsto_const_nhds.congr' (hev_psd.mono fun _ h => h.1.symm)),
      ge_of_tendsto hre_lim (hev_psd.mono fun _ h => h.2)⟩
  have hH_stieltjes : ∀ Δt : ℝ, 0 < Δt →
      IsStieltjesHankelPositiveCorrelator (fun n : ℕ => H_cont ((n : ℝ) * Δt)) := by
    intro Δt hΔt
    refine ⟨fun K c => ?_, fun K c => ?_⟩
    · have hk := hcont_kernel K (fun i => (i.1 : ℝ) * Δt) (fun i => by positivity) 0 le_rfl c
      have heq : (∑ i : Fin (K + 1), ∑ l : Fin (K + 1),
          star (c i) * c l * (H_cont (((i.1 + l.1 : ℕ) : ℝ) * Δt) : ℂ)) =
        ∑ i : Fin (K + 1), ∑ l : Fin (K + 1),
          star (c i) * c l * (H_cont ((i.1 : ℝ) * Δt + (l.1 : ℝ) * Δt + 0) : ℂ) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
        congr 1; apply congrArg Complex.ofReal; apply congrArg H_cont; push_cast; ring
      rwa [heq]
    · have hk := hcont_kernel K (fun i => (i.1 : ℝ) * Δt) (fun i => by positivity) Δt
        (le_of_lt hΔt) c
      have heq : (∑ i : Fin (K + 1), ∑ l : Fin (K + 1),
          star (c i) * c l * (H_cont (((i.1 + l.1 + 1 : ℕ) : ℝ) * Δt) : ℂ)) =
        ∑ i : Fin (K + 1), ∑ l : Fin (K + 1),
          star (c i) * c l * (H_cont ((i.1 : ℝ) * Δt + (l.1 : ℝ) * Δt + Δt) : ℂ) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
        congr 1; apply congrArg Complex.ofReal; apply congrArg H_cont; push_cast; ring
      rwa [heq]
  exact ⟨φ, H_cont, hφ_mono, hH_nonpos, hH_lip, hunif, hdisc_lim, hH_stieltjes⟩

/-- **Stage 2 Continuous-Time Positive-Time Continuum Limit with Uniform Convergence on Compacta,
All-Mesh Stieltjes Reflection Positivity, and Mesh-Independent Asymptotic Mass Gap**:
Upgrades `exists_subseq_continuousTime_positiveTimeOrigin_compactness_of_halfIntervalRatio` with
target-sequence slab contraction `hseq_slab` (`0 < q₀ < 1`, `d_blk > 0`) and UV contact-horizon
vanishing `huv_log` to yield the unit-prefactor continuous-time two-sided exponential mass-gap
sandwich `exp(-(2 (-log c_half) / δ) t) ≤ H_cont t ≤ exp(-((-log q₀) / d_blk) t)` for all `t ≥ 0`
and complete mesh independence (`∀ Δt > 0`) of the asymptotic physical decay rate `m_gap`. -/
theorem exists_subseq_continuousTime_positiveTimeOrigin_massGap_of_seqSlab_and_uvHorizon
    {N : ℕ} (hN : 2 ≤ N) {Λ_L δ d_blk q₀ c_half : ℝ}
    (hΛ : 0 < Λ_L) (hδ : 0 < δ) (hd : 0 < d_blk)
    (hq_pos : 0 < q₀) (hq_lt1 : q₀ < 1) (hc_pos : 0 < c_half)
    (Lseq : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (Lseq k μ)]
    (Mseq : ℕ → ℕ) (heven : ∀ k, Lseq k 0 = 2 * Mseq k)
    (βseq : ℕ → ℝ) (hβ_top : Tendsto βseq atTop atTop)
    (hphys_vol : ∀ μ : Fin 4,
      Tendsto (fun k => (Lseq k μ : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) atTop atTop)
    (mseq : ℕ → ℕ)
    (hmesh : Tendsto (fun k => (mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k))
      atTop (nhds δ))
    (Oseq : ∀ k, GaugeConfig N (Lseq k) → ℝ)
    (hO : ∀ k, IsZeroSliceSpatialObservable (Oseq k))
    (hO_gauge : ∀ (k : ℕ) (g : Site4D (Lseq k) → SUN N) (U : GaugeConfig N (Lseq k)),
      Oseq k (gaugeTransform g U) = Oseq k U)
    (hO_cont : ∀ k, Continuous (Oseq k))
    (hChalf_pos : ∀ᶠ k in atTop,
      0 < sliceConnectedCorrelator N (Lseq k) (βseq k) (Oseq k) (mseq k / 2))
    (huv_log : Tendsto
      (fun k =>
        ((mseq k : ℝ) * Real.log
          (sliceConnectedCorrelator N (Lseq k) (βseq k) (Oseq k) 0 /
            sliceConnectedCorrelator N (Lseq k) (βseq k) (Oseq k) (mseq k))) /
          (Mseq k : ℝ))
      atTop (nhds 0))
    (hseq_slab : ∀ᶠ k in atTop,
      HasCenteredGaugeInvariantSlabCovarianceDecay N (Lseq k) (Mseq k)
        (Nat.ceil (d_blk / twoLoopLatticeSpacing N Λ_L (βseq k))) (βseq k) q₀)
    (hhalf_ratio : ∀ᶠ k in atTop,
      c_half *
        sliceConnectedCorrelator N (Lseq k) (βseq k) (Oseq k) (mseq k / 2) ≤
      sliceConnectedCorrelator N (Lseq k) (βseq k) (Oseq k) (mseq k)) :
    c_half ≤ 1 ∧
      ∃ (φ : ℕ → ℕ) (H_cont : ℝ → ℝ),
        StrictMono φ ∧
        Continuous H_cont ∧
        H_cont 0 = 1 ∧
        (∀ {s t : ℝ}, 0 ≤ s → s ≤ t →
          0 ≤ H_cont s - H_cont t ∧
            H_cont s - H_cont t ≤ ((2 * (-Real.log c_half)) / δ) * (t - s)) ∧
        (∀ T : ℝ, 0 ≤ T → ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
          ∀ t ∈ Set.Icc (0 : ℝ) T,
            |posTimeStepCorrelator N (Lseq (φ j)) (βseq (φ j)) (Oseq (φ j)) (mseq (φ j))
              (twoLoopLatticeSpacing N Λ_L (βseq (φ j))) t - H_cont t| < ε) ∧
        (∀ n : ℕ,
          Tendsto
            (fun j =>
              sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j)) (Oseq (φ j))
                  ((n + 1) * mseq (φ j)) /
                sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j)) (Oseq (φ j)) (mseq (φ j)))
            atTop (nhds (H_cont ((n : ℝ) * δ)))) ∧
        (∀ Δt : ℝ, 0 < Δt →
          IsStieltjesHankelPositiveCorrelator (fun n : ℕ => H_cont ((n : ℝ) * Δt)) ∧
            IsContinuumOSCorrelator (fun n : ℕ => H_cont ((n : ℝ) * Δt))) ∧
        (∀ t : ℝ, 0 ≤ t →
          0 < H_cont t ∧
            Real.exp (-((2 * (-Real.log c_half)) / δ) * t) ≤ H_cont t ∧
            H_cont t ≤ Real.exp (-((-Real.log q₀) / d_blk) * t)) ∧
        (∃ m_gap : ℝ,
          0 < (-Real.log q₀) / d_blk ∧
            (-Real.log q₀) / d_blk ≤ m_gap ∧
            m_gap ≤ (2 * (-Real.log c_half)) / δ ∧
            Tendsto (fun t : ℝ => (-Real.log (H_cont t)) / t) atTop (nhds m_gap) ∧
            ∀ Δt : ℝ, 0 < Δt →
              Tendsto (continuumEffectiveMass Δt (fun n : ℕ => H_cont ((n : ℝ) * Δt)))
                atTop (nhds m_gap)) := by
  rcases exists_subseq_continuousTime_positiveTimeOrigin_compactness_of_halfIntervalRatio
    hN hΛ hδ hc_pos Lseq Mseq heven βseq hβ_top hphys_vol mseq hmesh Oseq hO hO_gauge hO_cont
    hChalf_pos hhalf_ratio with
    ⟨hc_le1, φ, H_cont, hφ_mono, hH_nonpos, hH_lip, hunif, hdisc_lim, hH_stieltjes⟩
  refine ⟨hc_le1, ?_⟩
  have hN1 : 1 ≤ N := by omega
  let L_lip : ℝ := (2 * (-Real.log c_half)) / δ
  have hL_nn : 0 ≤ L_lip :=
    div_nonneg (by linarith [Real.log_nonpos (le_of_lt hc_pos) hc_le1]) (le_of_lt hδ)
  let m_phys : ℝ := (-Real.log q₀) / d_blk
  have hm_pos : 0 < m_phys := div_pos (neg_pos.mpr (Real.log_neg hq_pos hq_lt1)) hd
  let aseq : ℕ → ℝ := fun k => twoLoopLatticeSpacing N Λ_L (βseq k)
  have ha_pos_ev : ∀ᶠ k in atTop, 0 < aseq k :=
    (hβ_top.eventually_gt_atTop 0).mono fun k hβk => twoLoopLatticeSpacing_pos hN1 hΛ hβk
  have hMa_top : Tendsto (fun k => (Mseq k : ℝ) * aseq k) atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro B
    filter_upwards [(hphys_vol 0).eventually_ge_atTop (2 * B)] with k hk
    have hL0 : (Lseq k 0 : ℝ) * aseq k = 2 * ((Mseq k : ℝ) * aseq k) := by
      rw [heven k]; push_cast; ring
    linarith
  have hH_upper_δ : ∀ n : ℕ, H_cont ((n : ℝ) * δ) ≤ Real.exp (-m_phys * ((n : ℝ) * δ)) := by
    let ℓseq : ℕ → ℕ := fun k => Nat.ceil (d_blk / twoLoopLatticeSpacing N Λ_L (βseq k))
    rcases tendsto_ceil_div_twoLoopLatticeSpacing_mul hN1 hΛ hd βseq hβ_top with ⟨hℓ2_ev, hℓ_phys⟩
    let ℓseq1 : ℕ → ℕ := fun k => max 1 (ℓseq k)
    have hℓ1 : ∀ j, 1 ≤ ℓseq1 (φ j) := fun _ => le_max_left _ _
    have hblk_ev : ∀ᶠ j in atTop,
        HasBlockTransferContraction N (Lseq (φ j)) (Mseq (φ j))
          (ℓseq1 (φ j)) (βseq (φ j)) q₀ := by
      filter_upwards [hφ_mono.tendsto_atTop.eventually (hseq_slab.and hℓ2_ev)] with j ⟨hks, hkℓ2⟩
      have hmax : ℓseq1 (φ j) = ℓseq (φ j) :=
        max_eq_right (le_trans (by decide : 1 ≤ 2) hkℓ2)
      rw [hmax]
      exact (hasBlockTransferContraction_iff_centeredGaugeInvariantSlabCovariance
        (heven (φ j)) hkℓ2 (βseq (φ j)) q₀).mpr hks
    have hhor_blk : ∀ B : ℕ, ∀ᶠ j in atTop,
        B * (mseq (φ j) + ℓseq1 (φ j)) ≤ Mseq (φ j) := by
      intro B
      filter_upwards [hφ_mono.tendsto_atTop.eventually
        (hℓ2_ev.and
          ((hmesh.eventually (gt_mem_nhds (by linarith : δ < δ + 1))).and
            ((hℓ_phys.eventually (gt_mem_nhds (by linarith : d_blk < d_blk + 1))).and
              ((hMa_top.eventually_ge_atTop ((B : ℝ) * (δ + d_blk + 2) + 1)).and
                ha_pos_ev))))]
        with j ⟨hkℓ2, hkm, hkℓ, hkMa, hkap⟩
      have hmax : ℓseq1 (φ j) = ℓseq (φ j) :=
        max_eq_right (le_trans (by decide : 1 ≤ 2) hkℓ2)
      rw [hmax]
      have hprod : ((B * (mseq (φ j) + ℓseq (φ j)) : ℕ) : ℝ) * aseq (φ j) ≤
          (Mseq (φ j) : ℝ) * aseq (φ j) := by
        push_cast
        have hB : (B : ℝ) * ((mseq (φ j) : ℝ) * aseq (φ j) + (ℓseq (φ j) : ℝ) * aseq (φ j)) ≤
            (B : ℝ) * (δ + d_blk + 2) :=
          mul_le_mul_of_nonneg_left (by dsimp only [aseq]; linarith) (Nat.cast_nonneg B)
        linarith
      exact_mod_cast le_of_mul_le_mul_right hprod hkap
    have hden_pos : ∀ᶠ j in atTop,
        0 < sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j)) (Oseq (φ j)) (mseq (φ j)) := by
      filter_upwards [hφ_mono.tendsto_atTop.eventually (hChalf_pos.and hhalf_ratio)]
        with j ⟨hCh, hhr⟩
      exact lt_of_lt_of_le (mul_pos hc_pos hCh) hhr
    have hrate_lim :
        Tendsto (fun j => (-Real.log q₀) / ((ℓseq1 (φ j) : ℝ) * aseq (φ j)))
          atTop (nhds m_phys) := by
      have h1 : Tendsto (fun j => (-Real.log q₀) / ((ℓseq (φ j) : ℝ) * aseq (φ j)))
          atTop (nhds m_phys) :=
        Filter.Tendsto.div tendsto_const_nhds (hℓ_phys.comp hφ_mono.tendsto_atTop) (ne_of_gt hd)
      refine h1.congr' ?_
      filter_upwards [hφ_mono.tendsto_atTop.eventually hℓ2_ev] with j hkℓ2
      have hmax : ℓseq1 (φ j) = ℓseq (φ j) :=
        max_eq_right (le_trans (by decide : 1 ≤ 2) hkℓ2)
      rw [hmax]
    intro n
    have hr_le : ∀ r : ℕ,
        H_cont ((n : ℝ) * δ) ≤
          Real.exp (-((((r : ℝ) + 1) / ((r : ℝ) + 2)) * m_phys) * ((n : ℝ) * δ)) := by
      intro r
      let mr : ℝ := (((r : ℝ) + 1) / ((r : ℝ) + 2)) * m_phys
      have hmr_pos : 0 < mr := by dsimp [mr]; positivity
      have hmr_lt : mr < m_phys := by
        dsimp [mr]
        have hlt1 : ((r : ℝ) + 1) / ((r : ℝ) + 2) < 1 :=
          (div_lt_one (by positivity)).mpr (by linarith)
        nlinarith
      have hrate_r : ∀ᶠ j in atTop,
          mr ≤ (-Real.log q₀) / ((ℓseq1 (φ j) : ℝ) * aseq (φ j)) :=
        (hrate_lim.eventually (lt_mem_nhds hmr_lt)).mono fun _ h => le_of_lt h
      have hbridge := continuum_positiveTimeOrigin_massGap_of_blockTransferContraction
        hN1 hΛ hδ hmr_pos
        (fun j => Lseq (φ j)) (fun j => Mseq (φ j)) (fun j => heven (φ j))
        (fun j => βseq (φ j)) (hβ_top.comp hφ_mono.tendsto_atTop)
        (fun μ => (hphys_vol μ).comp hφ_mono.tendsto_atTop)
        (fun j => mseq (φ j)) (fun j => ℓseq1 (φ j)) hℓ1
        (fun _ => q₀) (fun _ => hq_pos) hhor_blk
        (hmesh.comp hφ_mono.tendsto_atTop)
        (fun j => Oseq (φ j)) (fun j => hO (φ j)) (fun j g U => hO_gauge (φ j) g U)
        (fun j => hO_cont (φ j)) hden_pos (huv_log.comp hφ_mono.tendsto_atTop)
        hblk_ev hrate_r hdisc_lim
      exact (hbridge.2.2.2.2.1 n).2
    have hmr_tend :
        Tendsto (fun r : ℕ =>
          Real.exp (-((((r : ℝ) + 1) / ((r : ℝ) + 2)) * m_phys) * ((n : ℝ) * δ)))
          atTop (nhds (Real.exp (-m_phys * ((n : ℝ) * δ)))) := by
      have hrat1 : Tendsto (fun r : ℕ => ((r : ℝ) + 1) / ((r : ℝ) + 2)) atTop (nhds 1) := by
        have hfn : ∀ᶠ r : ℕ in atTop,
            ((r : ℝ) + 1) / ((r : ℝ) + 2) = 1 - 1 / ((r : ℝ) + 2) := by
          refine Filter.Eventually.of_forall fun r => ?_
          have hne : (r : ℝ) + 2 ≠ 0 := by positivity
          field_simp [hne]; ring
        refine Tendsto.congr' (hfn.mono fun _ h => h.symm) ?_
        have hinv : Tendsto (fun r : ℕ => 1 / ((r : ℝ) + 2)) atTop (nhds 0) := by
          have h2 : Tendsto (fun r : ℕ => ((r : ℝ) + 2)⁻¹) atTop (nhds 0) :=
            tendsto_inv_atTop_zero.comp
              (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
          simpa only [one_div] using h2
        simpa using tendsto_const_nhds.sub hinv
      have harg : Tendsto
          (fun r : ℕ => -((((r : ℝ) + 1) / ((r : ℝ) + 2)) * m_phys) * ((n : ℝ) * δ))
          atTop (nhds (-m_phys * ((n : ℝ) * δ))) := by
        have h1 : Tendsto
            (fun r : ℕ => -(((r : ℝ) + 1) / ((r : ℝ) + 2) * m_phys) * ((n : ℝ) * δ))
            atTop (nhds (-(1 * m_phys) * ((n : ℝ) * δ))) :=
          ((hrat1.mul_const m_phys).neg).mul_const ((n : ℝ) * δ)
        rwa [one_mul] at h1
      exact Real.continuous_exp.continuousAt.tendsto.comp harg
    exact ge_of_tendsto hmr_tend (Filter.Eventually.of_forall hr_le)
  rcases continuousTimeOSCorrelator_twoSided_and_meshIndependent_massGap
    hδ hm_pos hL_nn hH_nonpos hH_lip hH_stieltjes hH_upper_δ with
    ⟨hcont, htwo_sided, ⟨m_gap, hm_lb, hm_ub, hcont_rate, hall_mesh⟩⟩
  have hall_st_os : ∀ Δt : ℝ, 0 < Δt →
      IsStieltjesHankelPositiveCorrelator (fun n : ℕ => H_cont ((n : ℝ) * Δt)) ∧
        IsContinuumOSCorrelator (fun n : ℕ => H_cont ((n : ℝ) * Δt)) := by
    intro Δt hΔt
    have hst := hH_stieltjes Δt hΔt
    refine ⟨hst, (hst.isContinuumOSCorrelator fun n => ?_).1⟩
    simp only [Nat.cast_zero, zero_mul]
    linarith [(hH_lip le_rfl (by positivity : (0 : ℝ) ≤ (n : ℝ) * Δt)).1]
  exact ⟨φ, H_cont, hφ_mono, hcont, hH_nonpos 0 le_rfl, hH_lip, hunif, hdisc_lim,
    hall_st_os, htwo_sided, ⟨m_gap, hm_pos, hm_lb, hm_ub, hcont_rate, hall_mesh⟩⟩

/-- **Continuous-Time Positive-Time Continuum Limit for `zeroSliceCubicScalarPlaquette`
(`huv_log`-Free under `(m_k² β_k) / M_k → 0`)**:
Specializes `exists_subseq_continuousTime_positiveTimeOrigin_massGap_of_seqSlab_and_uvHorizon` to
`zeroSliceCubicScalarPlaquette (xseq k)`, discharging both `0 < C_k(m_k / 2)` and `huv_log`
unconditionally via `zeroSliceCubicScalarPlaquette_correlator_pos` and
`tendsto_cubicPlaquette_uvContactHorizon_zero`. -/
theorem exists_subseq_continuousTime_cubicPlaquette_massGap_of_seqSlab_and_halfIntervalRatio
    {N : ℕ} (hN : 2 ≤ N) {Λ_L δ d_blk q₀ c_half : ℝ}
    (hΛ : 0 < Λ_L) (hδ : 0 < δ) (hd : 0 < d_blk)
    (hq_pos : 0 < q₀) (hq_lt1 : q₀ < 1) (hc_pos : 0 < c_half)
    (Lseq : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (Lseq k μ)]
    (Mseq : ℕ → ℕ) (heven : ∀ k, Lseq k 0 = 2 * Mseq k)
    (βseq : ℕ → ℝ) (hβ_top : Tendsto βseq atTop atTop)
    (hphys_vol : ∀ μ : Fin 4,
      Tendsto (fun k => (Lseq k μ : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) atTop atTop)
    (xseq : ∀ k, Site4D (Lseq k))
    (mseq : ℕ → ℕ)
    (hmesh : Tendsto (fun k => (mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k))
      atTop (nhds δ))
    (htemp_sched : Tendsto
      (fun k => ((mseq k : ℝ) ^ 2 * βseq k) / (Mseq k : ℝ))
      atTop (nhds 0))
    (hseq_slab : ∀ᶠ k in atTop,
      HasCenteredGaugeInvariantSlabCovarianceDecay N (Lseq k) (Mseq k)
        (Nat.ceil (d_blk / twoLoopLatticeSpacing N Λ_L (βseq k))) (βseq k) q₀)
    (hhalf_ratio : ∀ᶠ k in atTop,
      c_half *
        sliceConnectedCorrelator N (Lseq k) (βseq k)
          (zeroSliceCubicScalarPlaquette (xseq k)) (mseq k / 2) ≤
      sliceConnectedCorrelator N (Lseq k) (βseq k)
        (zeroSliceCubicScalarPlaquette (xseq k)) (mseq k)) :
    c_half ≤ 1 ∧
      ∃ (φ : ℕ → ℕ) (H_cont : ℝ → ℝ),
        StrictMono φ ∧
        Continuous H_cont ∧
        H_cont 0 = 1 ∧
        (∀ {s t : ℝ}, 0 ≤ s → s ≤ t →
          0 ≤ H_cont s - H_cont t ∧
            H_cont s - H_cont t ≤ ((2 * (-Real.log c_half)) / δ) * (t - s)) ∧
        (∀ T : ℝ, 0 ≤ T → ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
          ∀ t ∈ Set.Icc (0 : ℝ) T,
            |posTimeStepCorrelator N (Lseq (φ j)) (βseq (φ j))
              (zeroSliceCubicScalarPlaquette (xseq (φ j))) (mseq (φ j))
              (twoLoopLatticeSpacing N Λ_L (βseq (φ j))) t - H_cont t| < ε) ∧
        (∀ n : ℕ,
          Tendsto
            (fun j =>
              sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j))
                  (zeroSliceCubicScalarPlaquette (xseq (φ j))) ((n + 1) * mseq (φ j)) /
                sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j))
                  (zeroSliceCubicScalarPlaquette (xseq (φ j))) (mseq (φ j)))
            atTop (nhds (H_cont ((n : ℝ) * δ)))) ∧
        (∀ Δt : ℝ, 0 < Δt →
          IsStieltjesHankelPositiveCorrelator (fun n : ℕ => H_cont ((n : ℝ) * Δt)) ∧
            IsContinuumOSCorrelator (fun n : ℕ => H_cont ((n : ℝ) * Δt))) ∧
        (∀ t : ℝ, 0 ≤ t →
          0 < H_cont t ∧
            Real.exp (-((2 * (-Real.log c_half)) / δ) * t) ≤ H_cont t ∧
            H_cont t ≤ Real.exp (-((-Real.log q₀) / d_blk) * t)) ∧
        (∃ m_gap : ℝ,
          0 < (-Real.log q₀) / d_blk ∧
            (-Real.log q₀) / d_blk ≤ m_gap ∧
            m_gap ≤ (2 * (-Real.log c_half)) / δ ∧
            Tendsto (fun t : ℝ => (-Real.log (H_cont t)) / t) atTop (nhds m_gap) ∧
            ∀ Δt : ℝ, 0 < Δt →
              Tendsto (continuumEffectiveMass Δt (fun n : ℕ => H_cont ((n : ℝ) * Δt)))
                atTop (nhds m_gap)) := by
  have ha0 : Tendsto (fun k => twoLoopLatticeSpacing N Λ_L (βseq k)) atTop (nhds 0) :=
    (tendsto_twoLoopLatticeSpacing_zero (by omega) hΛ).comp hβ_top
  have hL_top : ∀ μ : Fin 4, Tendsto (fun k => Lseq k μ) atTop atTop := by
    intro μ
    have hL_real : Tendsto (fun k => (Lseq k μ : ℝ)) atTop atTop := by
      rw [Filter.tendsto_atTop]
      intro B
      filter_upwards [(hphys_vol μ).eventually_ge_atTop (max B 1),
        ha0.eventually (gt_mem_nhds zero_lt_one)] with k hkB hka1
      have hle := le_trans hkB
        (mul_le_mul_of_nonneg_left (le_of_lt hka1) (Nat.cast_nonneg (Lseq k μ)))
      linarith [le_max_left B 1]
    exact tendsto_natCast_atTop_iff.mp hL_real
  have hChalf_pos : ∀ᶠ k in atTop,
      0 < sliceConnectedCorrelator N (Lseq k) (βseq k)
        (zeroSliceCubicScalarPlaquette (xseq k)) (mseq k / 2) := by
    filter_upwards [(hL_top 0).eventually_ge_atTop 4,
      (hL_top 1).eventually_ge_atTop 2, (hL_top 2).eventually_ge_atTop 2,
      (hL_top 3).eventually_ge_atTop 2, hβ_top.eventually_gt_atTop 0]
      with k hk0 hk1 hk2 hk3 hβk
    have hkM2 : 2 ≤ Mseq k := by have := heven k; omega
    have hkL2 : ∀ μ : Fin 4, 2 ≤ Lseq k μ := fun μ => by
      fin_cases μ
      · exact le_trans (by decide : 2 ≤ 4) hk0
      · exact hk1
      · exact hk2
      · exact hk3
    exact zeroSliceCubicScalarPlaquette_correlator_pos hN (heven k) hkM2 hkL2 hβk (xseq k) _
  exact exists_subseq_continuousTime_positiveTimeOrigin_massGap_of_seqSlab_and_uvHorizon
    hN hΛ hδ hd hq_pos hq_lt1 hc_pos Lseq Mseq heven βseq hβ_top hphys_vol mseq hmesh
    (fun k => zeroSliceCubicScalarPlaquette (xseq k))
    (fun k => isZeroSliceSpatialObservable_zeroSliceCubicScalarPlaquette (xseq k))
    (fun k g U => zeroSliceCubicScalarPlaquette_gaugeTransform (xseq k) g U)
    (fun k => continuous_zeroSliceCubicScalarPlaquette (xseq k))
    hChalf_pos
    (tendsto_cubicPlaquette_uvContactHorizon_zero hN hΛ hδ Lseq Mseq heven βseq hβ_top
      hphys_vol xseq mseq hmesh htemp_sched)
    hseq_slab hhalf_ratio

/-- **Continuous-Time Positive-Time Continuum Limit for the Full 48-Element `O_h`-Invariant
12-Plaquette Clover Observable `zeroSliceOctahedralScalarPlaquette`**:
Unifies full signed-octahedral `O_h` scalar symmetry (`zeroSliceOctahedralScalarPlaquette`),
sequence-specific slab contraction (`hseq_slab`), unconditional UV contact-horizon vanishing
(`tendsto_octahedralPlaquette_uvContactHorizon_zero` under `(m_k² β_k) / M_k → 0`), and
mesh-independent continuous-time continuum convergence (`H_cont : ℝ → ℝ`). -/
theorem exists_subseq_continuousTime_octahedralPlaquette_massGap_of_seqSlab_and_halfIntervalRatio
    {N : ℕ} (hN : 2 ≤ N) {Λ_L δ d_blk q₀ c_half : ℝ}
    (hΛ : 0 < Λ_L) (hδ : 0 < δ) (hd : 0 < d_blk)
    (hq_pos : 0 < q₀) (hq_lt1 : q₀ < 1) (hc_pos : 0 < c_half)
    (Lseq : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (Lseq k μ)]
    (Mseq : ℕ → ℕ) (heven : ∀ k, Lseq k 0 = 2 * Mseq k)
    (βseq : ℕ → ℝ) (hβ_top : Tendsto βseq atTop atTop)
    (hphys_vol : ∀ μ : Fin 4,
      Tendsto (fun k => (Lseq k μ : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) atTop atTop)
    (xseq : ∀ k, Site4D (Lseq k))
    (mseq : ℕ → ℕ)
    (hmesh : Tendsto (fun k => (mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k))
      atTop (nhds δ))
    (htemp_sched : Tendsto
      (fun k => ((mseq k : ℝ) ^ 2 * βseq k) / (Mseq k : ℝ))
      atTop (nhds 0))
    (hseq_slab : ∀ᶠ k in atTop,
      HasCenteredGaugeInvariantSlabCovarianceDecay N (Lseq k) (Mseq k)
        (Nat.ceil (d_blk / twoLoopLatticeSpacing N Λ_L (βseq k))) (βseq k) q₀)
    (hhalf_ratio : ∀ᶠ k in atTop,
      c_half *
        sliceConnectedCorrelator N (Lseq k) (βseq k)
          (zeroSliceOctahedralScalarPlaquette (xseq k)) (mseq k / 2) ≤
      sliceConnectedCorrelator N (Lseq k) (βseq k)
        (zeroSliceOctahedralScalarPlaquette (xseq k)) (mseq k)) :
    c_half ≤ 1 ∧
      ∃ (φ : ℕ → ℕ) (H_cont : ℝ → ℝ),
        StrictMono φ ∧
        Continuous H_cont ∧
        H_cont 0 = 1 ∧
        (∀ {s t : ℝ}, 0 ≤ s → s ≤ t →
          0 ≤ H_cont s - H_cont t ∧
            H_cont s - H_cont t ≤ ((2 * (-Real.log c_half)) / δ) * (t - s)) ∧
        (∀ T : ℝ, 0 ≤ T → ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
          ∀ t ∈ Set.Icc (0 : ℝ) T,
            |posTimeStepCorrelator N (Lseq (φ j)) (βseq (φ j))
              (zeroSliceOctahedralScalarPlaquette (xseq (φ j))) (mseq (φ j))
              (twoLoopLatticeSpacing N Λ_L (βseq (φ j))) t - H_cont t| < ε) ∧
        (∀ n : ℕ,
          Tendsto
            (fun j =>
              sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j))
                  (zeroSliceOctahedralScalarPlaquette (xseq (φ j))) ((n + 1) * mseq (φ j)) /
                sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j))
                  (zeroSliceOctahedralScalarPlaquette (xseq (φ j))) (mseq (φ j)))
            atTop (nhds (H_cont ((n : ℝ) * δ)))) ∧
        (∀ Δt : ℝ, 0 < Δt →
          IsStieltjesHankelPositiveCorrelator (fun n : ℕ => H_cont ((n : ℝ) * Δt)) ∧
            IsContinuumOSCorrelator (fun n : ℕ => H_cont ((n : ℝ) * Δt))) ∧
        (∀ t : ℝ, 0 ≤ t →
          0 < H_cont t ∧
            Real.exp (-((2 * (-Real.log c_half)) / δ) * t) ≤ H_cont t ∧
            H_cont t ≤ Real.exp (-((-Real.log q₀) / d_blk) * t)) ∧
        (∃ m_gap : ℝ,
          0 < (-Real.log q₀) / d_blk ∧
            (-Real.log q₀) / d_blk ≤ m_gap ∧
            m_gap ≤ (2 * (-Real.log c_half)) / δ ∧
            Tendsto (fun t : ℝ => (-Real.log (H_cont t)) / t) atTop (nhds m_gap) ∧
            ∀ Δt : ℝ, 0 < Δt →
              Tendsto (continuumEffectiveMass Δt (fun n : ℕ => H_cont ((n : ℝ) * Δt)))
                atTop (nhds m_gap)) := by
  have ha0 : Tendsto (fun k => twoLoopLatticeSpacing N Λ_L (βseq k)) atTop (nhds 0) :=
    (tendsto_twoLoopLatticeSpacing_zero (by omega) hΛ).comp hβ_top
  have hL_top : ∀ μ : Fin 4, Tendsto (fun k => Lseq k μ) atTop atTop := by
    intro μ
    have hL_real : Tendsto (fun k => (Lseq k μ : ℝ)) atTop atTop := by
      rw [Filter.tendsto_atTop]
      intro B
      filter_upwards [(hphys_vol μ).eventually_ge_atTop (max B 1),
        ha0.eventually (gt_mem_nhds zero_lt_one)] with k hkB hka1
      have hle := le_trans hkB
        (mul_le_mul_of_nonneg_left (le_of_lt hka1) (Nat.cast_nonneg (Lseq k μ)))
      linarith [le_max_left B 1]
    exact tendsto_natCast_atTop_iff.mp hL_real
  have hChalf_pos : ∀ᶠ k in atTop,
      0 < sliceConnectedCorrelator N (Lseq k) (βseq k)
        (zeroSliceOctahedralScalarPlaquette (xseq k)) (mseq k / 2) := by
    filter_upwards [(hL_top 0).eventually_ge_atTop 4,
      (hL_top 1).eventually_ge_atTop 3, (hL_top 2).eventually_ge_atTop 3,
      (hL_top 3).eventually_ge_atTop 3, hβ_top.eventually_gt_atTop 0]
      with k hk0 hk1 hk2 hk3 hβk
    have hkM2 : 2 ≤ Mseq k := by have := heven k; omega
    have hkLs3 : ∀ i : Fin 3, 3 ≤ Lseq k i.succ := fun i => by
      fin_cases i
      · exact hk1
      · exact hk2
      · exact hk3
    exact (zeroSliceOctahedralScalarPlaquette_correlator_pos_and_ratio_ge
      hN (heven k) hkM2 hkLs3 hβk (xseq k)).1 _
  exact exists_subseq_continuousTime_positiveTimeOrigin_massGap_of_seqSlab_and_uvHorizon
    hN hΛ hδ hd hq_pos hq_lt1 hc_pos Lseq Mseq heven βseq hβ_top hphys_vol mseq hmesh
    (fun k => zeroSliceOctahedralScalarPlaquette (xseq k))
    (fun k => isZeroSliceSpatialObservable_zeroSliceOctahedralScalarPlaquette (xseq k))
    (fun k g U => zeroSliceOctahedralScalarPlaquette_gaugeTransform (xseq k) g U)
    (fun k => continuous_zeroSliceOctahedralScalarPlaquette (xseq k))
    hChalf_pos
    (tendsto_octahedralPlaquette_uvContactHorizon_zero hN hΛ hδ Lseq Mseq heven βseq hβ_top
      hphys_vol xseq mseq hmesh htemp_sched)
    hseq_slab hhalf_ratio

/-- **Non-Trivial Continuum `OSQuotientSpace` All-Sector Spectral-Gap and Single-Channel
Effective-Mass Sandwich Anchored by the 48-Element `O_h`-Symmetric 12-Plaquette Clover
`zeroSliceOctahedralScalarPlaquette`**:
Identical in structure to
`exists_subseq_nonTrivial_continuum_osQuotient_spectralGap_of_seqSlab_and_halfIntervalRatio`,
replacing the spatial-reflection-breaking 3-plaquette anchor with the full `O_h` (`0++`)
12-plaquette clover `zeroSliceOctahedralScalarPlaquette`. -/
theorem exists_subseq_nonTrivial_continuum_osQuotient_octahedralPlaquette_of_seqSlab_and_halfIntervalRatio
    {N : ℕ} (hN : 2 ≤ N) {Λ_L δ d_blk q₀ c_half : ℝ}
    (hΛ : 0 < Λ_L) (hδ : 0 < δ) (hd : 0 < d_blk)
    (hq_pos : 0 < q₀) (hq_lt1 : q₀ < 1) (hc_pos : 0 < c_half)
    {ι : Type*} [Fintype ι]
    (Lseq : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (Lseq k μ)]
    (Mseq : ℕ → ℕ) (heven : ∀ k, Lseq k 0 = 2 * Mseq k)
    (βseq : ℕ → ℝ) (hβ_top : Tendsto βseq atTop atTop)
    (hphys_vol : ∀ μ : Fin 4,
      Tendsto (fun k => (Lseq k μ : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) atTop atTop)
    (xseq : ∀ k, Site4D (Lseq k))
    (mseq : ℕ → ℕ)
    (hmesh : Tendsto (fun k => (mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k))
      atTop (nhds δ))
    (htemp_sched : Tendsto
      (fun k => ((mseq k : ℝ) ^ 2 * βseq k) / (Mseq k : ℝ))
      atTop (nhds 0))
    (hseq_slab : ∀ᶠ k in atTop,
      HasCenteredGaugeInvariantSlabCovarianceDecay N (Lseq k) (Mseq k)
        (Nat.ceil (d_blk / twoLoopLatticeSpacing N Λ_L (βseq k))) (βseq k) q₀)
    (hhalf_ratio : ∀ᶠ k in atTop,
      c_half *
        sliceConnectedCorrelator N (Lseq k) (βseq k)
          (zeroSliceOctahedralScalarPlaquette (xseq k)) (mseq k / 2) ≤
      sliceConnectedCorrelator N (Lseq k) (βseq k)
        (zeroSliceOctahedralScalarPlaquette (xseq k)) (mseq k))
    (rseq : ℕ → ι → ℕ)
    (hR_phys : ∃ R_phys : ℝ, 0 ≤ R_phys ∧ ∀ᶠ k in atTop, ∀ α : ι,
      (rseq k α : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) ≤ R_phys)
    (Fseq : ∀ k, ι → GaugeConfig N (Lseq k) → ℝ)
    (hF : ∀ k α, IsMultiTimePosWindowObservable (rseq k α) (Fseq k α))
    (Zseq : ℕ → ι → ℝ)
    (hos_bd : ∃ B_os : ℝ, 0 ≤ B_os ∧ ∀ᶠ k in atTop, ∀ α : ι,
      (Zseq k α) ^ 2 * osCorrelator N (Lseq k) (βseq k) (Fseq k α) 0 ≤ B_os)
    (huv_os : ∀ α : ι,
      Tendsto
        (fun k =>
          ((mseq k : ℝ) *
            Real.log (max 1 ((Zseq k α) ^ 2 *
              wilsonVariance N (Lseq k) (βseq k) (Fseq k α)))) /
          (Mseq k : ℝ))
        atTop (nhds 0)) :
    let aseq : ℕ → ℕ := fun k => min ((mseq k + 1) / 2) (Lseq k 0 - 1)
    let Fext : ∀ k, Option ι → GaugeConfig N (Lseq k) → ℝ := fun k o =>
      match o with
      | none => fun U => zeroSliceOctahedralScalarPlaquette (xseq k)
          (timeShiftConfig ((aseq k : ℕ) : ZMod (Lseq k 0)) U)
      | some α => Fseq k α
    let Zext : ℕ → Option ι → ℝ := fun k o =>
      match o with
      | none => (Real.sqrt (osCorrelator N (Lseq k) (βseq k) (Fext k none) 0))⁻¹
      | some α => Zseq k α
    c_half ≤ 1 ∧
      ∃ (φ : ℕ → ℕ) (Γ : Option ι → Option ι → ℕ → ℝ)
        (hΓ : IsJointMultiChannelOSGramFamily Γ)
        (hbd : ∀ o₁ o₂ : Option ι, ∃ B : ℝ, ∀ n : ℕ, |Γ o₁ o₂ n| ≤ B),
        StrictMono φ ∧
        (∀ (o₁ o₂ : Option ι) (n : ℕ),
          Tendsto
            (fun j =>
              (Zext (φ j) o₁ * Zext (φ j) o₂) *
                osCrossCorrelator N (Lseq (φ j)) (βseq (φ j))
                  (Fext (φ j) o₁) (Fext (φ j) o₂) (n * mseq (φ j)))
            atTop (nhds (Γ o₁ o₂ n))) ∧
        Γ none none 0 = 1 ∧
        osChannelClass hΓ none ≠ 0 ∧
        osQuotientNormSq hΓ (osChannelClass hΓ none) = 1 ∧
        0 < c_half ^ 2 ∧
        c_half ^ 2 ≤ osQuotientShiftOpNorm hΓ hbd 1 ∧
        osQuotientShiftOpNorm hΓ hbd 1 ≤ Real.exp (-δ * ((-Real.log q₀) / d_blk)) ∧
        Real.exp (-δ * ((-Real.log q₀) / d_blk)) < 1 ∧
        (∀ n : ℕ, osQuotientShiftOpNorm hΓ hbd n = (osQuotientShiftOpNorm hΓ hbd 1) ^ n) ∧
        (∀ (n : ℕ) (Ψ : OSQuotientSpace hΓ),
          osQuotientNormSq hΓ (osQuotientShift hΓ hbd n Ψ) ≤
            Real.exp (-2 * osQuotientSpectralGap hΓ hbd δ * ((n : ℝ) * δ)) *
              osQuotientNormSq hΓ Ψ) ∧
        (∃ m_gap : ℝ,
          0 < (-Real.log q₀) / d_blk ∧
          (-Real.log q₀) / d_blk ≤ osQuotientSpectralGap hΓ hbd δ ∧
          osQuotientSpectralGap hΓ hbd δ ≤ m_gap ∧
          m_gap ≤ (2 * (-Real.log c_half)) / δ ∧
          Tendsto (continuumEffectiveMass δ (Γ none none)) atTop (nhds m_gap)) := by
  intro aseq Fext Zext
  have hN1 : 1 ≤ N := by omega
  let rext : ℕ → Option ι → ℕ := fun k o =>
    match o with
    | none => aseq k
    | some α => rseq k α
  have ha0 : Tendsto (fun k => twoLoopLatticeSpacing N Λ_L (βseq k)) atTop (nhds 0) :=
    (tendsto_twoLoopLatticeSpacing_zero hN1 hΛ).comp hβ_top
  have hm2 : ∀ᶠ k in atTop, 2 ≤ mseq k := by
    filter_upwards [hmesh.eventually (lt_mem_nhds (half_lt_self hδ)),
      ha0.eventually (gt_mem_nhds (half_pos (half_pos hδ))),
      hβ_top.eventually_gt_atTop 0] with k hkm hka hβk
    have ha_pos : 0 < twoLoopLatticeSpacing N Λ_L (βseq k) :=
      twoLoopLatticeSpacing_pos hN1 hΛ hβk
    by_contra hlt
    have hm_le1 : (mseq k : ℝ) ≤ 1 := by exact_mod_cast (show mseq k ≤ 1 by omega)
    have hprod : (mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) ≤ (δ / 2) / 2 := by
      calc (mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)
          ≤ 1 * twoLoopLatticeSpacing N Λ_L (βseq k) :=
            mul_le_mul_of_nonneg_right hm_le1 (le_of_lt ha_pos)
        _ ≤ (δ / 2) / 2 := by linarith
    linarith
  have hL_top : ∀ μ : Fin 4, Tendsto (fun k => Lseq k μ) atTop atTop := by
    intro μ
    have hL_real : Tendsto (fun k => (Lseq k μ : ℝ)) atTop atTop := by
      rw [Filter.tendsto_atTop]
      intro B
      filter_upwards [(hphys_vol μ).eventually_ge_atTop (max B 1),
        ha0.eventually (gt_mem_nhds zero_lt_one)] with k hkB hka1
      have hle : max B 1 ≤ (Lseq k μ : ℝ) * 1 :=
        le_trans hkB
          (mul_le_mul_of_nonneg_left (le_of_lt hka1) (Nat.cast_nonneg (Lseq k μ)))
      linarith [le_max_left B 1]
    exact tendsto_natCast_atTop_iff.mp hL_real
  have hLs3 : ∀ᶠ k in atTop, ∀ i : Fin 3, 3 ≤ Lseq k i.succ := by
    filter_upwards [(hL_top 1).eventually_ge_atTop 3,
      (hL_top 2).eventually_ge_atTop 3,
      (hL_top 3).eventually_ge_atTop 3] with k hk1 hk2 hk3 i
    fin_cases i <;> assumption
  have h3m_M : ∀ᶠ k in atTop, 3 * mseq k + 2 ≤ Mseq k := by
    filter_upwards [hmesh.eventually (gt_mem_nhds (by linarith : δ < δ + 1)),
      (hphys_vol 0).eventually_ge_atTop (2 * (3 * (δ + 1) + 3)),
      ha0.eventually (gt_mem_nhds zero_lt_one),
      hβ_top.eventually_gt_atTop 0] with k hkm hk0 hka1 hβk
    have ha_pos : 0 < twoLoopLatticeSpacing N Λ_L (βseq k) :=
      twoLoopLatticeSpacing_pos hN1 hΛ hβk
    have hL0 : (Lseq k 0 : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) =
        2 * ((Mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) := by
      rw [heven k]; push_cast; ring
    have hprod :
        ((3 * mseq k + 2 : ℕ) : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) ≤
          (Mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) := by
      have hrew : ((3 * mseq k + 2 : ℕ) : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) =
          3 * ((mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) +
            2 * twoLoopLatticeSpacing N Λ_L (βseq k) := by push_cast; ring
      linarith
    exact_mod_cast le_of_mul_le_mul_right hprod ha_pos
  have hnone_ev : ∀ᶠ k in atTop,
      c_half ≤ 1 ∧
      (Zext k none) ^ 2 * osCorrelator N (Lseq k) (βseq k) (Fext k none) 0 = 1 ∧
      c_half ^ 2 ≤ (Zext k none) ^ 2 * osCorrelator N (Lseq k) (βseq k) (Fext k none) (mseq k) ∧
      (Zext k none) ^ 2 * wilsonVariance N (Lseq k) (βseq k) (Fext k none) ≤
        (c_half ^ 2)⁻¹ *
          (sliceConnectedCorrelator N (Lseq k) (βseq k)
              (zeroSliceOctahedralScalarPlaquette (xseq k)) 0 /
            sliceConnectedCorrelator N (Lseq k) (βseq k)
              (zeroSliceOctahedralScalarPlaquette (xseq k)) (mseq k)) := by
    filter_upwards [hLs3, hm2, h3m_M, hβ_top.eventually_gt_atTop 0, hhalf_ratio]
      with k hkLs3 hmk2 h3mk hβk hhalfk
    have hM2k : 2 ≤ Mseq k := by omega
    have ha_eq : aseq k = (mseq k + 1) / 2 := by
      dsimp only [aseq]; apply min_eq_left; have he := heven k; omega
    let P₀ : GaugeConfig N (Lseq k) → ℝ := zeroSliceOctahedralScalarPlaquette (xseq k)
    let Ck : ℕ → ℝ := sliceConnectedCorrelator N (Lseq k) (βseq k) P₀
    have hpos_all := zeroSliceOctahedralScalarPlaquette_correlator_pos_and_ratio_ge
      hN (heven k) hM2k hkLs3 hβk (xseq k)
    have hChalf_pos : 0 < Ck (mseq k / 2) := hpos_all.1 _
    have hC2a_pos : 0 < Ck (2 * aseq k) := hpos_all.1 _
    rcases sliceConnectedCorrelator_posTime_step_and_doubling_of_halfInterval_ratio
      (heven k) hM2k (le_of_lt hβk)
      (isZeroSliceSpatialObservable_zeroSliceOctahedralScalarPlaquette (xseq k))
      (zeroSliceOctahedralScalarPlaquette_gaugeTransform (xseq k))
      (continuous_zeroSliceOctahedralScalarPlaquette (xseq k))
      hmk2 (by omega : 2 * mseq k ≤ Mseq k) hc_pos hChalf_pos hhalfk with
      ⟨hc_le1, hCm_pos, hstep_m, _⟩
    have hos_eq : ∀ τ : ℕ,
        osCorrelator N (Lseq k) (βseq k) (Fext k none) τ = Ck (2 * aseq k + τ) := by
      intro τ; dsimp only [Fext, osCorrelator]
      rw [osCrossCorrelator_timeShift, show aseq k + aseq k + τ = 2 * aseq k + τ by omega]
      exact osCorrelator_eq_sliceConnectedCorrelator (heven k) (βseq k)
        (isZeroSliceSpatialObservable_zeroSliceOctahedralScalarPlaquette (xseq k))
        (continuous_zeroSliceOctahedralScalarPlaquette (xseq k)) _
    have hnorm1 : (Zext k none) ^ 2 * osCorrelator N (Lseq k) (βseq k) (Fext k none) 0 = 1 := by
      dsimp only [Zext]
      rw [hos_eq 0, Nat.add_zero, inv_pow, Real.sq_sqrt (le_of_lt hC2a_pos),
        inv_mul_cancel₀ (ne_of_gt hC2a_pos)]
    set d : ℕ := mseq k - mseq k / 2
    set r_st : ℝ := Real.exp (-((-Real.log c_half) / (d : ℝ)))
    have hr_pos : 0 < r_st := Real.exp_pos _
    have h2a_le_m1 : 2 * aseq k ≤ mseq k + 1 := by rw [ha_eq]; omega
    have hstep_2a : r_st * Ck (2 * aseq k) ≤ Ck (2 * aseq k + 1) := by
      have hprop := sliceConnectedCorrelator_ge_pow_posTime_unit_ratio
        (heven k) hM2k (le_of_lt hβk)
        (isZeroSliceSpatialObservable_zeroSliceOctahedralScalarPlaquette (xseq k))
        (zeroSliceOctahedralScalarPlaquette_gaugeTransform (xseq k))
        (continuous_zeroSliceOctahedralScalarPlaquette (xseq k))
        hr_pos hCm_pos hstep_m (2 * aseq k - mseq k) (by omega)
      have hidx : mseq k + (2 * aseq k - mseq k) = 2 * aseq k := by omega
      have hs := hprop.2.1 (by omega); rwa [hidx] at hs
    have hpow_2a : r_st ^ (mseq k) * Ck (2 * aseq k) ≤ Ck (2 * aseq k + mseq k) :=
      (sliceConnectedCorrelator_ge_pow_posTime_unit_ratio
        (heven k) hM2k (le_of_lt hβk)
        (isZeroSliceSpatialObservable_zeroSliceOctahedralScalarPlaquette (xseq k))
        (zeroSliceOctahedralScalarPlaquette_gaugeTransform (xseq k))
        (continuous_zeroSliceOctahedralScalarPlaquette (xseq k))
        hr_pos hC2a_pos hstep_2a (mseq k) (by omega)).2.2
    have hdr_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by dsimp only [d]; omega)
    have hr_d : r_st ^ d = c_half := by
      dsimp only [r_st]; rw [← Real.exp_nat_mul]
      have harg : (d : ℝ) * (-((-Real.log c_half) / (d : ℝ))) = Real.log c_half := by
        field_simp [hdr_ne]
      rw [harg, Real.exp_log hc_pos]
    have hr_le1 : r_st ≤ 1 := by
      by_contra hgt; push Not at hgt
      have h1 : 1 < r_st ^ d := one_lt_pow₀ hgt (by dsimp only [d]; omega)
      linarith
    have hc2_le_rm : c_half ^ 2 ≤ r_st ^ (mseq k) := by
      have hm_le_2d : mseq k ≤ 2 * d := by dsimp only [d]; omega
      calc
        c_half ^ 2 = (r_st ^ d) ^ 2 := by rw [hr_d]
        _ = r_st ^ (2 * d) := by rw [← pow_mul, Nat.mul_comm]
        _ ≤ r_st ^ (mseq k) := pow_le_pow_of_le_one (le_of_lt hr_pos) hr_le1 hm_le_2d
    have hrat_1 :
        c_half ^ 2 ≤ (Zext k none) ^ 2 * osCorrelator N (Lseq k) (βseq k) (Fext k none) (mseq k) := by
      dsimp only [Zext]
      rw [hos_eq 0, hos_eq (mseq k), Nat.add_zero, inv_pow, Real.sq_sqrt (le_of_lt hC2a_pos),
        inv_mul_eq_div, le_div_iff₀ hC2a_pos]
      exact le_trans (mul_le_mul_of_nonneg_right hc2_le_rm (le_of_lt hC2a_pos)) hpow_2a
    have hC2a_ge : c_half ^ 2 * Ck (mseq k) ≤ Ck (2 * aseq k) := by
      have hanti_2a : Ck (mseq k + 1) ≤ Ck (2 * aseq k) :=
        sliceConnectedCorrelator_unit_antitone (heven k) hM2k (le_of_lt hβk)
          (isZeroSliceSpatialObservable_zeroSliceOctahedralScalarPlaquette (xseq k))
          (zeroSliceOctahedralScalarPlaquette_gaugeTransform (xseq k))
          (continuous_zeroSliceOctahedralScalarPlaquette (xseq k)) h2a_le_m1 (by omega)
      have hc2_le_r : c_half ^ 2 ≤ r_st := by
        have h2d : 1 ≤ 2 * d := by dsimp only [d]; omega
        calc
          c_half ^ 2 = r_st ^ (2 * d) := by rw [← hr_d, ← pow_mul, Nat.mul_comm]
          _ ≤ r_st ^ 1 := pow_le_pow_of_le_one (le_of_lt hr_pos) hr_le1 h2d
          _ = r_st := pow_one r_st
      exact le_trans (mul_le_mul_of_nonneg_right hc2_le_r (le_of_lt hCm_pos))
        (le_trans hstep_m hanti_2a)
    have hvar_eq : wilsonVariance N (Lseq k) (βseq k) (Fext k none) = Ck 0 := by
      dsimp only [Fext, Ck, P₀]; rw [wilsonVariance_timeShiftConfig]
      unfold wilsonVariance sliceConnectedCorrelator; congr 1; funext U
      have h0 : timeShiftConfig ((0 : ℕ) : ZMod (Lseq k 0)) U = U := by
        rw [Nat.cast_zero, timeShiftConfig_zero]
      rw [h0, sq]
    have hC0_nn : 0 ≤ Ck 0 :=
      sliceConnectedCorrelator_nonneg_all_times (heven k) hM2k (le_of_lt hβk)
        (isZeroSliceSpatialObservable_zeroSliceOctahedralScalarPlaquette (xseq k))
        (zeroSliceOctahedralScalarPlaquette_gaugeTransform (xseq k))
        (continuous_zeroSliceOctahedralScalarPlaquette (xseq k)) 0
    have hvar_rat :
        (Zext k none) ^ 2 * wilsonVariance N (Lseq k) (βseq k) (Fext k none) ≤
          (c_half ^ 2)⁻¹ * (Ck 0 / Ck (mseq k)) := by
      dsimp only [Zext]
      rw [hos_eq 0, Nat.add_zero, hvar_eq, inv_pow, Real.sq_sqrt (le_of_lt hC2a_pos),
        inv_mul_eq_div]
      have hpos_prod : 0 < c_half ^ 2 * Ck (mseq k) := mul_pos (sq_pos_of_pos hc_pos) hCm_pos
      calc
        Ck 0 / Ck (2 * aseq k)
            ≤ Ck 0 / (c_half ^ 2 * Ck (mseq k)) :=
              div_le_div_of_nonneg_left hC0_nn hpos_prod hC2a_ge
        _ = (c_half ^ 2)⁻¹ * (Ck 0 / Ck (mseq k)) := by ring
    exact ⟨hc_le1, hnorm1, hrat_1, hvar_rat⟩
  obtain ⟨k₀, hk₀⟩ := hnone_ev.exists
  have hc_le1 : c_half ≤ 1 := hk₀.1
  have hFext : ∀ k (o : Option ι), IsMultiTimePosWindowObservable (rext k o) (Fext k o) := by
    intro k o
    cases o with
    | some α => exact hF k α
    | none =>
        dsimp only [rext, Fext]
        have ha_lt : aseq k + 0 < Lseq k 0 := by
          dsimp only [aseq]; have := NeZero.pos (Lseq k 0); omega
        simpa only [Nat.add_zero] using
          (isMultiTimePosWindowObservable_of_zeroSlice
            (isZeroSliceSpatialObservable_zeroSliceOctahedralScalarPlaquette (xseq k))
            (continuous_zeroSliceOctahedralScalarPlaquette (xseq k))
            (zeroSliceOctahedralScalarPlaquette_gaugeTransform (xseq k))).timeShift (aseq k) ha_lt
  have hRext : ∃ R_ext : ℝ, 0 ≤ R_ext ∧ ∀ᶠ k in atTop, ∀ o : Option ι,
      (rext k o : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) ≤ R_ext := by
    rcases hR_phys with ⟨R_phys, hR_nn, hR_ev⟩
    refine ⟨max R_phys (δ + 1), le_trans hR_nn (le_max_left _ _), ?_⟩
    filter_upwards [hR_ev, hmesh.eventually (gt_mem_nhds (by linarith : δ < δ + 1)),
      hm2, hβ_top.eventually_gt_atTop 0] with k hkR hkm hmk2 hβk o
    cases o with
    | none =>
        have ha_nn : 0 ≤ twoLoopLatticeSpacing N Λ_L (βseq k) :=
          le_of_lt (twoLoopLatticeSpacing_pos hN1 hΛ hβk)
        have hle_m : aseq k ≤ mseq k := le_trans (min_le_left _ _) (by omega)
        have h1 : (aseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) ≤
            (mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hle_m) ha_nn
        exact le_trans h1 (le_trans (le_of_lt hkm) (le_max_right _ _))
    | some α => exact le_trans (hkR α) (le_max_left _ _)
  have hos_ext : ∃ B' : ℝ, 0 ≤ B' ∧ ∀ᶠ k in atTop, ∀ o : Option ι,
      (Zext k o) ^ 2 * osCorrelator N (Lseq k) (βseq k) (Fext k o) 0 ≤ B' := by
    rcases hos_bd with ⟨B_os, hBos_nn, hos_ev⟩
    refine ⟨max B_os 1, le_trans hBos_nn (le_max_left _ _), ?_⟩
    filter_upwards [hos_ev, hnone_ev] with k hko hkn o
    cases o with
    | some α => exact le_trans (hko α) (le_max_left _ _)
    | none => rw [hkn.2.1]; exact le_max_right _ _
  have hm_over_M : Tendsto (fun k => (mseq k : ℝ) / (Mseq k : ℝ)) atTop (nhds 0) := by
    have hMa_top : Tendsto (fun k => (Mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k))
        atTop atTop := by
      rw [Filter.tendsto_atTop]
      intro B
      filter_upwards [(hphys_vol 0).eventually_ge_atTop (2 * B)] with k hk
      have hL0 : (Lseq k 0 : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) =
          2 * ((Mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) := by
        rw [heven k]; push_cast; ring
      linarith
    have hinv0 : Tendsto (fun k => ((Mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k))⁻¹)
        atTop (nhds 0) := tendsto_inv_atTop_zero.comp hMa_top
    have hprod : Tendsto
        (fun k => ((mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) *
          ((Mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k))⁻¹)
        atTop (nhds 0) := by simpa only [mul_zero] using hmesh.mul hinv0
    refine hprod.congr' ?_
    filter_upwards [hβ_top.eventually_gt_atTop 0] with k hβk
    have ha_ne : twoLoopLatticeSpacing N Λ_L (βseq k) ≠ 0 :=
      ne_of_gt (twoLoopLatticeSpacing_pos hN1 hΛ hβk)
    field_simp [ha_ne]
  have huv_none := tendsto_octahedralPlaquette_uvContactHorizon_zero hN hΛ hδ Lseq Mseq heven βseq
    hβ_top hphys_vol xseq mseq hmesh htemp_sched
  have huv_ext : ∀ o : Option ι,
      Tendsto
        (fun k =>
          ((mseq k : ℝ) *
            Real.log (max 1 ((Zext k o) ^ 2 *
              wilsonVariance N (Lseq k) (βseq k) (Fext k o)))) /
          (Mseq k : ℝ))
        atTop (nhds 0) := by
    intro o
    cases o with
    | some α => exact huv_os α
    | none =>
        have hup : Tendsto
            (fun k =>
              Real.log ((c_half ^ 2)⁻¹) * ((mseq k : ℝ) / (Mseq k : ℝ)) +
                ((mseq k : ℝ) * Real.log
                  (sliceConnectedCorrelator N (Lseq k) (βseq k)
                      (zeroSliceOctahedralScalarPlaquette (xseq k)) 0 /
                    sliceConnectedCorrelator N (Lseq k) (βseq k)
                      (zeroSliceOctahedralScalarPlaquette (xseq k)) (mseq k))) /
                  (Mseq k : ℝ))
            atTop (nhds 0) := by
          have h1 : Tendsto (fun k => Real.log ((c_half ^ 2)⁻¹) * ((mseq k : ℝ) / (Mseq k : ℝ)))
              atTop (nhds 0) := by
            simpa only [mul_zero] using hm_over_M.const_mul (Real.log ((c_half ^ 2)⁻¹))
          simpa only [add_zero] using h1.add huv_none
        refine squeeze_zero' ?_ ?_ hup
        · refine Filter.Eventually.of_forall fun k => ?_
          exact div_nonneg (mul_nonneg (Nat.cast_nonneg _)
            (Real.log_nonneg (le_max_left 1 _))) (Nat.cast_nonneg _)
        · filter_upwards [hnone_ev, h3m_M, hm2, hLs3,
            hβ_top.eventually_gt_atTop 0] with k hkn h3mk hm2k hkLs3 hβk
          have hM2 : 2 ≤ Mseq k := by omega
          let Ck := sliceConnectedCorrelator N (Lseq k) (βseq k)
            (zeroSliceOctahedralScalarPlaquette (xseq k))
          have hCm_pos : 0 < Ck (mseq k) :=
            (zeroSliceOctahedralScalarPlaquette_correlator_pos_and_ratio_ge
              hN (heven k) hM2 hkLs3 hβk (xseq k)).1 (mseq k)
          have hCm_le_C0 : Ck (mseq k) ≤ Ck 0 :=
            sliceConnectedCorrelator_unit_antitone (heven k) hM2 (le_of_lt hβk)
              (isZeroSliceSpatialObservable_zeroSliceOctahedralScalarPlaquette (xseq k))
              (zeroSliceOctahedralScalarPlaquette_gaugeTransform (xseq k))
              (continuous_zeroSliceOctahedralScalarPlaquette (xseq k))
              (Nat.zero_le _) (by omega)
          have hrat_ge1 : 1 ≤ Ck 0 / Ck (mseq k) := (one_le_div hCm_pos).mpr hCm_le_C0
          have hc2_pos : 0 < c_half ^ 2 := sq_pos_of_pos hc_pos
          have hc2_le1 : c_half ^ 2 ≤ 1 := by nlinarith [hc_le1]
          have hinv_ge1 : 1 ≤ (c_half ^ 2)⁻¹ := (one_le_inv₀ hc2_pos).mpr hc2_le1
          have hprod_ge1 : 1 ≤ (c_half ^ 2)⁻¹ * (Ck 0 / Ck (mseq k)) :=
            one_le_mul_of_one_le_of_one_le hinv_ge1 hrat_ge1
          have hmax_le :
              max 1 ((Zext k none) ^ 2 * wilsonVariance N (Lseq k) (βseq k) (Fext k none)) ≤
                (c_half ^ 2)⁻¹ * (Ck 0 / Ck (mseq k)) :=
            max_le hprod_ge1 hkn.2.2.2
          have hlog_le :
              Real.log (max 1 ((Zext k none) ^ 2 *
                  wilsonVariance N (Lseq k) (βseq k) (Fext k none))) ≤
                Real.log ((c_half ^ 2)⁻¹) + Real.log (Ck 0 / Ck (mseq k)) := by
            have h := Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left 1 _)) hmax_le
            rwa [Real.log_mul (ne_of_gt (lt_of_lt_of_le zero_lt_one hinv_ge1))
              (ne_of_gt (lt_of_lt_of_le zero_lt_one hrat_ge1))] at h
          have hmul := mul_le_mul_of_nonneg_left hlog_le (Nat.cast_nonneg (mseq k))
          have hdiv := div_le_div_of_nonneg_right hmul (Nat.cast_nonneg (Mseq k))
          linarith [show ((mseq k : ℝ) * (Real.log ((c_half ^ 2)⁻¹) + Real.log (Ck 0 / Ck (mseq k)))) /
              (Mseq k : ℝ) =
            Real.log ((c_half ^ 2)⁻¹) * ((mseq k : ℝ) / (Mseq k : ℝ)) +
              ((mseq k : ℝ) * Real.log (Ck 0 / Ck (mseq k))) / (Mseq k : ℝ) by
            rw [mul_add, add_div, mul_comm (mseq k : ℝ) (Real.log ((c_half ^ 2)⁻¹)),
              mul_div_assoc]]
  rcases exists_subseq_continuum_jointMultiChannel_osQuotient_contraction_of_seqSlab_and_osNormBound
    hN1 hΛ hδ hd hq_pos hq_lt1 Lseq Mseq heven βseq hβ_top hphys_vol mseq hmesh
    hseq_slab rext hRext Fext hFext Zext hos_ext huv_ext with
    ⟨φ, Γ, hΓ, hbd, hφ_mono, hm_pos, hlim, hdiag_props, _, hTnorm_dec⟩
  have hΓ0_eq1 : Γ none none 0 = 1 := by
    refine tendsto_nhds_unique (hlim none none 0) ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hφ_mono.tendsto_atTop.eventually hnone_ev] with j hj
    simpa only [osCorrelator, Nat.zero_mul, ← sq] using hj.2.1.symm
  have hc2_pos : 0 < c_half ^ 2 := sq_pos_of_pos hc_pos
  have hc2_le_Γ1 : c_half ^ 2 ≤ Γ none none 1 := by
    refine ge_of_tendsto (hlim none none 1) ?_
    filter_upwards [hφ_mono.tendsto_atTop.eventually hnone_ev] with j hj
    simpa only [osCorrelator, Nat.one_mul, ← sq] using hj.2.2.1
  rcases osQuotientSpectralGap_sandwich_of_anchorChannel hΓ hbd hδ hm_pos hc2_pos
    (none : Option ι) (hdiag_props none).2.1 hΓ0_eq1 hc2_le_Γ1
    (fun n Ψ => by simpa [mul_assoc, mul_comm (n : ℝ) δ] using hTnorm_dec n Ψ) with
    ⟨hnone_ne0, hnorm_none, hc2_le_op1, hop1_le_exp, hexp_lt1, hop_pow, hspec_decay,
      ⟨m_gap, hspec_lb, hspec_le_mgap, hmgap_ub, hm_lim⟩⟩
  have hub_rew : (-Real.log (c_half ^ 2)) / δ = (2 * (-Real.log c_half)) / δ := by
    rw [Real.log_pow]; push_cast; ring
  rw [hub_rew] at hmgap_ub
  exact ⟨hc_le1, φ, Γ, hΓ, hbd, hφ_mono, hlim, hΓ0_eq1, hnone_ne0, hnorm_none,
    hc2_pos, hc2_le_op1, hop1_le_exp, hexp_lt1, hop_pow, hspec_decay,
    ⟨m_gap, hm_pos, hspec_lb, hspec_le_mgap, hmgap_ub, hm_lim⟩⟩

/-- **Unified Common-Subsequence 48-Element `O_h` `OSQuotientSpace` Spectral-Gap Sandwich and
Mesh-Independent Continuous-Time Limit `H_cont : ℝ → ℝ`**:
Connects the full `O_h`-symmetric 12-plaquette clover `zeroSliceOctahedralScalarPlaquette`
simultaneously as the `none` anchor of the `Option ι` `OSQuotientSpace` and as the observable of
the continuous-time limit `H_cont` on a **single common subsequence `φ`**, proving
`Γ none none n = H_cont (n * δ)` for all `n : ℕ` so that `O_h` symmetry, quotient operator-norm
contraction, all-sector quotient spectral gap, and mesh-independent continuous-time decay all
refer to the **same observable** and the **same effective mass `m_gap`**. -/
theorem exists_subseq_unified_octahedral_osQuotient_and_continuousTime_massGap
    {N : ℕ} (hN : 2 ≤ N) {Λ_L δ d_blk q₀ c_half : ℝ}
    (hΛ : 0 < Λ_L) (hδ : 0 < δ) (hd : 0 < d_blk)
    (hq_pos : 0 < q₀) (hq_lt1 : q₀ < 1) (hc_pos : 0 < c_half)
    {ι : Type*} [Fintype ι]
    (Lseq : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (Lseq k μ)]
    (Mseq : ℕ → ℕ) (heven : ∀ k, Lseq k 0 = 2 * Mseq k)
    (βseq : ℕ → ℝ) (hβ_top : Tendsto βseq atTop atTop)
    (hphys_vol : ∀ μ : Fin 4,
      Tendsto (fun k => (Lseq k μ : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) atTop atTop)
    (xseq : ∀ k, Site4D (Lseq k))
    (mseq : ℕ → ℕ)
    (hmesh : Tendsto (fun k => (mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k))
      atTop (nhds δ))
    (htemp_sched : Tendsto
      (fun k => ((mseq k : ℝ) ^ 2 * βseq k) / (Mseq k : ℝ))
      atTop (nhds 0))
    (hseq_slab : ∀ᶠ k in atTop,
      HasCenteredGaugeInvariantSlabCovarianceDecay N (Lseq k) (Mseq k)
        (Nat.ceil (d_blk / twoLoopLatticeSpacing N Λ_L (βseq k))) (βseq k) q₀)
    (hhalf_ratio : ∀ᶠ k in atTop,
      c_half *
        sliceConnectedCorrelator N (Lseq k) (βseq k)
          (zeroSliceOctahedralScalarPlaquette (xseq k)) (mseq k / 2) ≤
      sliceConnectedCorrelator N (Lseq k) (βseq k)
        (zeroSliceOctahedralScalarPlaquette (xseq k)) (mseq k))
    (rseq : ℕ → ι → ℕ)
    (hR_phys : ∃ R_phys : ℝ, 0 ≤ R_phys ∧ ∀ᶠ k in atTop, ∀ α : ι,
      (rseq k α : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) ≤ R_phys)
    (Fseq : ∀ k, ι → GaugeConfig N (Lseq k) → ℝ)
    (hF : ∀ k α, IsMultiTimePosWindowObservable (rseq k α) (Fseq k α))
    (Zseq : ℕ → ι → ℝ)
    (hos_bd : ∃ B_os : ℝ, 0 ≤ B_os ∧ ∀ᶠ k in atTop, ∀ α : ι,
      (Zseq k α) ^ 2 * osCorrelator N (Lseq k) (βseq k) (Fseq k α) 0 ≤ B_os)
    (huv_os : ∀ α : ι,
      Tendsto
        (fun k =>
          ((mseq k : ℝ) *
            Real.log (max 1 ((Zseq k α) ^ 2 *
              wilsonVariance N (Lseq k) (βseq k) (Fseq k α)))) /
          (Mseq k : ℝ))
        atTop (nhds 0)) :
    let aseq : ℕ → ℕ := fun k => min ((mseq k + 1) / 2) (Lseq k 0 - 1)
    let Fext : ∀ k, Option ι → GaugeConfig N (Lseq k) → ℝ := fun k o =>
      match o with
      | none => fun U => zeroSliceOctahedralScalarPlaquette (xseq k)
          (timeShiftConfig ((aseq k : ℕ) : ZMod (Lseq k 0)) U)
      | some α => Fseq k α
    let Zext : ℕ → Option ι → ℝ := fun k o =>
      match o with
      | none => (Real.sqrt (osCorrelator N (Lseq k) (βseq k) (Fext k none) 0))⁻¹
      | some α => Zseq k α
    c_half ≤ 1 ∧
      ∃ (φ : ℕ → ℕ) (Γ : Option ι → Option ι → ℕ → ℝ)
        (hΓ : IsJointMultiChannelOSGramFamily Γ)
        (hbd : ∀ o₁ o₂ : Option ι, ∃ B : ℝ, ∀ n : ℕ, |Γ o₁ o₂ n| ≤ B)
        (H_cont : ℝ → ℝ),
        StrictMono φ ∧
        (∀ (o₁ o₂ : Option ι) (n : ℕ),
          Tendsto
            (fun j =>
              (Zext (φ j) o₁ * Zext (φ j) o₂) *
                osCrossCorrelator N (Lseq (φ j)) (βseq (φ j))
                  (Fext (φ j) o₁) (Fext (φ j) o₂) (n * mseq (φ j)))
            atTop (nhds (Γ o₁ o₂ n))) ∧
        Γ none none 0 = 1 ∧
        osChannelClass hΓ none ≠ 0 ∧
        osQuotientNormSq hΓ (osChannelClass hΓ none) = 1 ∧
        0 < c_half ^ 2 ∧
        c_half ^ 2 ≤ osQuotientShiftOpNorm hΓ hbd 1 ∧
        osQuotientShiftOpNorm hΓ hbd 1 ≤ Real.exp (-δ * ((-Real.log q₀) / d_blk)) ∧
        Real.exp (-δ * ((-Real.log q₀) / d_blk)) < 1 ∧
        (∀ n : ℕ, osQuotientShiftOpNorm hΓ hbd n = (osQuotientShiftOpNorm hΓ hbd 1) ^ n) ∧
        (∀ (n : ℕ) (Ψ : OSQuotientSpace hΓ),
          osQuotientNormSq hΓ (osQuotientShift hΓ hbd n Ψ) ≤
            Real.exp (-2 * osQuotientSpectralGap hΓ hbd δ * ((n : ℝ) * δ)) *
              osQuotientNormSq hΓ Ψ) ∧
        Continuous H_cont ∧
        H_cont 0 = 1 ∧
        (∀ {s t : ℝ}, 0 ≤ s → s ≤ t →
          0 ≤ H_cont s - H_cont t ∧
            H_cont s - H_cont t ≤ ((2 * (-Real.log c_half)) / δ) * (t - s)) ∧
        (∀ T : ℝ, 0 ≤ T → ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
          ∀ t ∈ Set.Icc (0 : ℝ) T,
            |posTimeStepCorrelator N (Lseq (φ j)) (βseq (φ j))
              (zeroSliceOctahedralScalarPlaquette (xseq (φ j))) (mseq (φ j))
              (twoLoopLatticeSpacing N Λ_L (βseq (φ j))) t - H_cont t| < ε) ∧
        (∀ n : ℕ, Γ none none n = H_cont ((n : ℝ) * δ)) ∧
        (∀ Δt : ℝ, 0 < Δt →
          IsStieltjesHankelPositiveCorrelator (fun n : ℕ => H_cont ((n : ℝ) * Δt)) ∧
            IsContinuumOSCorrelator (fun n : ℕ => H_cont ((n : ℝ) * Δt))) ∧
        (∀ t : ℝ, 0 ≤ t →
          0 < H_cont t ∧
            Real.exp (-((2 * (-Real.log c_half)) / δ) * t) ≤ H_cont t ∧
            H_cont t ≤ Real.exp (-((-Real.log q₀) / d_blk) * t)) ∧
        (∃ m_gap : ℝ,
          0 < (-Real.log q₀) / d_blk ∧
          (-Real.log q₀) / d_blk ≤ osQuotientSpectralGap hΓ hbd δ ∧
          osQuotientSpectralGap hΓ hbd δ ≤ m_gap ∧
          m_gap ≤ (2 * (-Real.log c_half)) / δ ∧
          Tendsto (continuumEffectiveMass δ (Γ none none)) atTop (nhds m_gap) ∧
          Tendsto (fun t : ℝ => (-Real.log (H_cont t)) / t) atTop (nhds m_gap) ∧
          ∀ Δt : ℝ, 0 < Δt →
            Tendsto (continuumEffectiveMass Δt (fun n : ℕ => H_cont ((n : ℝ) * Δt)))
              atTop (nhds m_gap)) := by
  intro aseq Fext Zext
  rcases exists_subseq_nonTrivial_continuum_osQuotient_octahedralPlaquette_of_seqSlab_and_halfIntervalRatio
    hN hΛ hδ hd hq_pos hq_lt1 hc_pos Lseq Mseq heven βseq hβ_top hphys_vol xseq mseq hmesh
    htemp_sched hseq_slab hhalf_ratio rseq hR_phys Fseq hF Zseq hos_bd huv_os with
    ⟨hc_le1, φ₁, Γ, hΓ, hbd, hφ₁_mono, hlim₁, hΓ0_eq1, hnone_ne0, hnorm_none,
      hc2_pos, hc2_le_op1, hop1_le_exp, hexp_lt1, hop_pow, hspec_decay,
      ⟨m_gap, hm_pos, hspec_lb, hspec_le_mgap, hmgap_ub, hm_lim⟩⟩
  have hφ₁_top : Tendsto φ₁ atTop atTop := hφ₁_mono.tendsto_atTop
  rcases exists_subseq_continuousTime_octahedralPlaquette_massGap_of_seqSlab_and_halfIntervalRatio
    hN hΛ hδ hd hq_pos hq_lt1 hc_pos
    (fun j => Lseq (φ₁ j)) (fun j => Mseq (φ₁ j)) (fun j => heven (φ₁ j))
    (fun j => βseq (φ₁ j)) (hβ_top.comp hφ₁_top)
    (fun μ => (hphys_vol μ).comp hφ₁_top)
    (fun j => xseq (φ₁ j)) (fun j => mseq (φ₁ j))
    (hmesh.comp hφ₁_top) (htemp_sched.comp hφ₁_top)
    (hφ₁_top.eventually hseq_slab) (hφ₁_top.eventually hhalf_ratio) with
    ⟨_, ψ, H_cont, hψ_mono, hH_cont, hH0, hH_lip, hH_unif, hH_disc, hH_os, hH_sand,
      ⟨m_gap₂, _, _, _, hH_slope, hH_eff⟩⟩
  let φ : ℕ → ℕ := φ₁ ∘ ψ
  have hφ_mono : StrictMono φ := hφ₁_mono.comp hψ_mono
  have hφ_top : Tendsto φ atTop atTop := hφ_mono.tendsto_atTop
  have hlim : ∀ (o₁ o₂ : Option ι) (n : ℕ),
      Tendsto
        (fun j =>
          (Zext (φ j) o₁ * Zext (φ j) o₂) *
            osCrossCorrelator N (Lseq (φ j)) (βseq (φ j))
              (Fext (φ j) o₁) (Fext (φ j) o₂) (n * mseq (φ j)))
        atTop (nhds (Γ o₁ o₂ n)) :=
    fun o₁ o₂ n => (hlim₁ o₁ o₂ n).comp hψ_mono.tendsto_atTop
  have hN1 : 1 ≤ N := by omega
  have ha0 : Tendsto (fun k => twoLoopLatticeSpacing N Λ_L (βseq k)) atTop (nhds 0) :=
    (tendsto_twoLoopLatticeSpacing_zero hN1 hΛ).comp hβ_top
  have hm2 : ∀ᶠ k in atTop, 2 ≤ mseq k := by
    filter_upwards [hmesh.eventually (lt_mem_nhds (half_lt_self hδ)),
      ha0.eventually (gt_mem_nhds (half_pos (half_pos hδ))),
      hβ_top.eventually_gt_atTop 0] with k hkm hka hβk
    have ha_pos : 0 < twoLoopLatticeSpacing N Λ_L (βseq k) :=
      twoLoopLatticeSpacing_pos hN1 hΛ hβk
    by_contra hlt
    have hm_le1 : (mseq k : ℝ) ≤ 1 := by exact_mod_cast (show mseq k ≤ 1 by omega)
    have hprod : (mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) ≤ (δ / 2) / 2 := by
      calc (mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)
          ≤ 1 * twoLoopLatticeSpacing N Λ_L (βseq k) :=
            mul_le_mul_of_nonneg_right hm_le1 (le_of_lt ha_pos)
        _ ≤ (δ / 2) / 2 := by linarith
    linarith
  have hL_top : ∀ μ : Fin 4, Tendsto (fun k => Lseq k μ) atTop atTop := by
    intro μ
    have hL_real : Tendsto (fun k => (Lseq k μ : ℝ)) atTop atTop := by
      rw [Filter.tendsto_atTop]
      intro B
      filter_upwards [(hphys_vol μ).eventually_ge_atTop (max B 1),
        ha0.eventually (gt_mem_nhds zero_lt_one)] with k hkB hka1
      have hle : max B 1 ≤ (Lseq k μ : ℝ) * 1 :=
        le_trans hkB
          (mul_le_mul_of_nonneg_left (le_of_lt hka1) (Nat.cast_nonneg (Lseq k μ)))
      linarith [le_max_left B 1]
    exact tendsto_natCast_atTop_iff.mp hL_real
  have hLs3 : ∀ᶠ k in atTop, ∀ i : Fin 3, 3 ≤ Lseq k i.succ := by
    filter_upwards [(hL_top 1).eventually_ge_atTop 3,
      (hL_top 2).eventually_ge_atTop 3,
      (hL_top 3).eventually_ge_atTop 3] with k hk1 hk2 hk3 i
    fin_cases i <;> assumption
  have hm_top : Tendsto mseq atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro B
    let B' : ℕ := max B 1
    have hB'_pos : (0 : ℝ) < (B' : ℝ) := Nat.cast_pos.mpr (by omega)
    filter_upwards [hmesh.eventually (lt_mem_nhds (half_lt_self hδ)),
      ha0.eventually (gt_mem_nhds (div_pos (half_pos hδ) hB'_pos)),
      hβ_top.eventually_gt_atTop 0] with k hkm hka hβk
    have ha_pos : 0 < twoLoopLatticeSpacing N Λ_L (βseq k) :=
      twoLoopLatticeSpacing_pos hN1 hΛ hβk
    have hprod : (B' : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) <
        (mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) := by
      have h1 : (B' : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) <
          (B' : ℝ) * ((δ / 2) / (B' : ℝ)) :=
        mul_lt_mul_of_pos_left hka hB'_pos
      have h2 : (B' : ℝ) * ((δ / 2) / (B' : ℝ)) = δ / 2 := by
        field_simp [ne_of_gt hB'_pos]
      linarith
    have hle : B' ≤ mseq k := by
      exact_mod_cast le_of_lt (lt_of_mul_lt_mul_right hprod (le_of_lt ha_pos))
    exact le_trans (le_max_left B 1) hle
  have hη_lim : Tendsto (fun k => (-Real.log c_half) / ((mseq k - mseq k / 2 : ℕ) : ℝ))
      atTop (nhds 0) := by
    have hsub_top : Tendsto (fun k => ((mseq k - mseq k / 2 : ℕ) : ℝ)) atTop atTop := by
      rw [Filter.tendsto_atTop]
      intro B
      filter_upwards [hm_top.eventually_ge_atTop (2 * Nat.ceil (max B 0))] with k hk
      have hle : Nat.ceil (max B 0) ≤ mseq k - mseq k / 2 := by omega
      exact le_trans (le_max_left B 0) (le_trans (Nat.le_ceil _) (by exact_mod_cast hle))
    exact tendsto_const_nhds.div_atTop hsub_top
  have hΓ_eq_H : ∀ n : ℕ, Γ none none n = H_cont ((n : ℝ) * δ) := by
    intro n
    have hnm_M : ∀ᶠ k in atTop, (n + 2) * mseq k + 2 ≤ Mseq k := by
      filter_upwards [hmesh.eventually (gt_mem_nhds (by linarith : δ < δ + 1)),
        (hphys_vol 0).eventually_ge_atTop (2 * (((n + 2 : ℕ) : ℝ) * (δ + 1) + 3)),
        ha0.eventually (gt_mem_nhds zero_lt_one),
        hβ_top.eventually_gt_atTop 0] with k hkm hk0 hka1 hβk
      have ha_pos : 0 < twoLoopLatticeSpacing N Λ_L (βseq k) :=
        twoLoopLatticeSpacing_pos hN1 hΛ hβk
      have hL0 : (Lseq k 0 : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) =
          2 * ((Mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) := by
        rw [heven k]; push_cast; ring
      have hprod :
          (((n + 2) * mseq k + 2 : ℕ) : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) ≤
            (Mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) := by
        have hrew : (((n + 2) * mseq k + 2 : ℕ) : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) =
            ((n + 2 : ℕ) : ℝ) * ((mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) +
              2 * twoLoopLatticeSpacing N Λ_L (βseq k) := by push_cast; ring
        have hmul_le : ((n + 2 : ℕ) : ℝ) * ((mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) ≤
            ((n + 2 : ℕ) : ℝ) * (δ + 1) :=
          mul_le_mul_of_nonneg_left (le_of_lt hkm) (Nat.cast_nonneg _)
        linarith
      exact_mod_cast le_of_mul_le_mul_right hprod ha_pos
    have hdiff_ev : ∀ᶠ j in atTop,
        |sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j))
            (zeroSliceOctahedralScalarPlaquette (xseq (φ j))) (2 * aseq (φ j)) /
          sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j))
            (zeroSliceOctahedralScalarPlaquette (xseq (φ j))) (mseq (φ j)) - 1| ≤
          (-Real.log c_half) / ((mseq (φ j) - mseq (φ j) / 2 : ℕ) : ℝ) ∧
        |sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j))
            (zeroSliceOctahedralScalarPlaquette (xseq (φ j)))
            (2 * aseq (φ j) + n * mseq (φ j)) /
          sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j))
            (zeroSliceOctahedralScalarPlaquette (xseq (φ j))) (mseq (φ j)) -
          sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j))
            (zeroSliceOctahedralScalarPlaquette (xseq (φ j))) ((n + 1) * mseq (φ j)) /
          sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j))
            (zeroSliceOctahedralScalarPlaquette (xseq (φ j))) (mseq (φ j))| ≤
          (-Real.log c_half) / ((mseq (φ j) - mseq (φ j) / 2 : ℕ) : ℝ) ∧
        0 < sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j))
            (zeroSliceOctahedralScalarPlaquette (xseq (φ j))) (2 * aseq (φ j)) ∧
        (Zext (φ j) none * Zext (φ j) none) *
          osCrossCorrelator N (Lseq (φ j)) (βseq (φ j))
            (Fext (φ j) none) (Fext (φ j) none) (n * mseq (φ j)) =
          sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j))
            (zeroSliceOctahedralScalarPlaquette (xseq (φ j)))
            (2 * aseq (φ j) + n * mseq (φ j)) /
          sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j))
            (zeroSliceOctahedralScalarPlaquette (xseq (φ j))) (2 * aseq (φ j)) := by
      filter_upwards [hφ_top.eventually (hLs3.and (hm2.and (hnm_M.and
        (hβ_top.eventually_gt_atTop 0 |>.and hhalf_ratio))))]
        with j ⟨hkLs3, hmk2, hnmM, hβk, hhalfk⟩
      have hM2k : 2 ≤ Mseq (φ j) := by omega
      have ha_eq : aseq (φ j) = (mseq (φ j) + 1) / 2 := by
        dsimp only [aseq]; apply min_eq_left
        have he := heven (φ j)
        have h2m : 2 * mseq (φ j) ≤ Mseq (φ j) := by nlinarith
        omega
      let P₀ : GaugeConfig N (Lseq (φ j)) → ℝ := zeroSliceOctahedralScalarPlaquette (xseq (φ j))
      let Ck : ℕ → ℝ := sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j)) P₀
      have hpos_all := zeroSliceOctahedralScalarPlaquette_correlator_pos_and_ratio_ge
        hN (heven (φ j)) hM2k hkLs3 hβk (xseq (φ j))
      have hChalf_pos : 0 < Ck (mseq (φ j) / 2) := hpos_all.1 _
      have hC2a_pos : 0 < Ck (2 * aseq (φ j)) := hpos_all.1 _
      have hCm_pos : 0 < Ck (mseq (φ j)) := hpos_all.1 _
      have heq_step := sliceConnectedCorrelator_posTime_uniform_step_and_equicontinuity
        (heven (φ j)) hM2k (le_of_lt hβk)
        (isZeroSliceSpatialObservable_zeroSliceOctahedralScalarPlaquette (xseq (φ j)))
        (zeroSliceOctahedralScalarPlaquette_gaugeTransform (xseq (φ j)))
        (continuous_zeroSliceOctahedralScalarPlaquette (xseq (φ j)))
        hmk2 (by nlinarith : 2 * mseq (φ j) ≤ Mseq (φ j)) hc_pos hChalf_pos hhalfk
      have h2a_ge : mseq (φ j) ≤ 2 * aseq (φ j) := by rw [ha_eq]; omega
      have h2a_le : 2 * aseq (φ j) ≤ mseq (φ j) + 1 := by rw [ha_eq]; omega
      have hnm_exp : n * mseq (φ j) + 2 * mseq (φ j) + 2 ≤ Mseq (φ j) := by
        calc n * mseq (φ j) + 2 * mseq (φ j) + 2 = (n + 2) * mseq (φ j) + 2 := by ring
          _ ≤ Mseq (φ j) := hnmM
      have h1_bd : |Ck (2 * aseq (φ j)) / Ck (mseq (φ j)) - 1| ≤
          (-Real.log c_half) / ((mseq (φ j) - mseq (φ j) / 2 : ℕ) : ℝ) := by
        have hv := heq_step.2.2.2.1 (d₁ := 0) (d₂ := 2 * aseq (φ j) - mseq (φ j))
          (Nat.zero_le _) (by omega)
        have hidx0 : mseq (φ j) + 0 = mseq (φ j) := by omega
        have hidx1 : mseq (φ j) + (2 * aseq (φ j) - mseq (φ j)) = 2 * aseq (φ j) := by omega
        rw [hidx0, hidx1, div_self (ne_of_gt hCm_pos)] at hv
        have hsub : (2 * aseq (φ j) - mseq (φ j) - 0 : ℕ) ≤ 1 := by omega
        have hmul_le : ((-Real.log c_half) / ((mseq (φ j) - mseq (φ j) / 2 : ℕ) : ℝ)) *
            ((2 * aseq (φ j) - mseq (φ j) - 0 : ℕ) : ℝ) ≤
            (-Real.log c_half) / ((mseq (φ j) - mseq (φ j) / 2 : ℕ) : ℝ) := by
          have h1 : ((2 * aseq (φ j) - mseq (φ j) - 0 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hsub
          calc ((-Real.log c_half) / ((mseq (φ j) - mseq (φ j) / 2 : ℕ) : ℝ)) *
                ((2 * aseq (φ j) - mseq (φ j) - 0 : ℕ) : ℝ)
              ≤ ((-Real.log c_half) / ((mseq (φ j) - mseq (φ j) / 2 : ℕ) : ℝ)) * 1 :=
                mul_le_mul_of_nonneg_left h1 heq_step.2.1
            _ = (-Real.log c_half) / ((mseq (φ j) - mseq (φ j) / 2 : ℕ) : ℝ) := mul_one _
        rw [abs_sub_comm, abs_of_nonneg hv.1]
        exact le_trans hv.2 hmul_le
      have h2_bd : |Ck (2 * aseq (φ j) + n * mseq (φ j)) / Ck (mseq (φ j)) -
            Ck ((n + 1) * mseq (φ j)) / Ck (mseq (φ j))| ≤
          (-Real.log c_half) / ((mseq (φ j) - mseq (φ j) / 2 : ℕ) : ℝ) := by
        have hv := heq_step.2.2.2.1 (d₁ := n * mseq (φ j))
          (d₂ := (2 * aseq (φ j) - mseq (φ j)) + n * mseq (φ j))
          (Nat.le_add_left _ _) (by omega)
        have hidx0 : mseq (φ j) + n * mseq (φ j) = (n + 1) * mseq (φ j) := by ring
        have hidx1 : mseq (φ j) + ((2 * aseq (φ j) - mseq (φ j)) + n * mseq (φ j)) =
            2 * aseq (φ j) + n * mseq (φ j) := by omega
        rw [hidx0, hidx1] at hv
        have hsub : ((2 * aseq (φ j) - mseq (φ j)) + n * mseq (φ j) - n * mseq (φ j) : ℕ) ≤ 1 := by
          omega
        have hmul_le : ((-Real.log c_half) / ((mseq (φ j) - mseq (φ j) / 2 : ℕ) : ℝ)) *
            (((2 * aseq (φ j) - mseq (φ j)) + n * mseq (φ j) - n * mseq (φ j) : ℕ) : ℝ) ≤
            (-Real.log c_half) / ((mseq (φ j) - mseq (φ j) / 2 : ℕ) : ℝ) := by
          have h1 : (((2 * aseq (φ j) - mseq (φ j)) + n * mseq (φ j) -
              n * mseq (φ j) : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hsub
          calc ((-Real.log c_half) / ((mseq (φ j) - mseq (φ j) / 2 : ℕ) : ℝ)) * _
              ≤ ((-Real.log c_half) / ((mseq (φ j) - mseq (φ j) / 2 : ℕ) : ℝ)) * 1 :=
                mul_le_mul_of_nonneg_left h1 heq_step.2.1
            _ = (-Real.log c_half) / ((mseq (φ j) - mseq (φ j) / 2 : ℕ) : ℝ) := mul_one _
        rw [abs_sub_comm, abs_of_nonneg hv.1]
        exact le_trans hv.2 hmul_le
      have hos_eq : ∀ τ : ℕ,
          osCorrelator N (Lseq (φ j)) (βseq (φ j)) (Fext (φ j) none) τ =
            Ck (2 * aseq (φ j) + τ) := by
        intro τ; dsimp only [Fext, osCorrelator]
        rw [osCrossCorrelator_timeShift, show aseq (φ j) + aseq (φ j) + τ = 2 * aseq (φ j) + τ by
          omega]
        exact osCorrelator_eq_sliceConnectedCorrelator (heven (φ j)) (βseq (φ j))
          (isZeroSliceSpatialObservable_zeroSliceOctahedralScalarPlaquette (xseq (φ j)))
          (continuous_zeroSliceOctahedralScalarPlaquette (xseq (φ j))) _
      have hprod_eq :
          (Zext (φ j) none * Zext (φ j) none) *
            osCrossCorrelator N (Lseq (φ j)) (βseq (φ j))
              (Fext (φ j) none) (Fext (φ j) none) (n * mseq (φ j)) =
            Ck (2 * aseq (φ j) + n * mseq (φ j)) / Ck (2 * aseq (φ j)) := by
        dsimp only [Zext]
        change (Real.sqrt (osCorrelator N (Lseq (φ j)) (βseq (φ j)) (Fext (φ j) none) 0))⁻¹ *
            (Real.sqrt (osCorrelator N (Lseq (φ j)) (βseq (φ j)) (Fext (φ j) none) 0))⁻¹ *
            osCorrelator N (Lseq (φ j)) (βseq (φ j)) (Fext (φ j) none) (n * mseq (φ j)) = _
        rw [hos_eq 0, Nat.add_zero, hos_eq (n * mseq (φ j)),
          ← mul_inv, Real.mul_self_sqrt (le_of_lt hC2a_pos), mul_comm, ← div_eq_mul_inv]
      exact ⟨h1_bd, h2_bd, hC2a_pos, hprod_eq⟩
    have hden_lim :
        Tendsto (fun j =>
          sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j))
              (zeroSliceOctahedralScalarPlaquette (xseq (φ j))) (2 * aseq (φ j)) /
            sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j))
              (zeroSliceOctahedralScalarPlaquette (xseq (φ j))) (mseq (φ j)))
          atTop (nhds 1) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _)
        (hdiff_ev.mono fun j hj => by simpa only [Function.comp_apply, Real.norm_eq_abs] using hj.1)
        (hη_lim.comp hφ_top)
    have hnum_diff_lim :
        Tendsto (fun j =>
          sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j))
              (zeroSliceOctahedralScalarPlaquette (xseq (φ j)))
              (2 * aseq (φ j) + n * mseq (φ j)) /
            sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j))
              (zeroSliceOctahedralScalarPlaquette (xseq (φ j))) (mseq (φ j)) -
          sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j))
              (zeroSliceOctahedralScalarPlaquette (xseq (φ j))) ((n + 1) * mseq (φ j)) /
            sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j))
              (zeroSliceOctahedralScalarPlaquette (xseq (φ j))) (mseq (φ j)))
          atTop (nhds 0) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _)
        (hdiff_ev.mono fun j hj => by
          simpa only [Function.comp_apply, sub_zero, Real.norm_eq_abs] using hj.2.1)
        (hη_lim.comp hφ_top)
    have hnum_lim :
        Tendsto (fun j =>
          sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j))
              (zeroSliceOctahedralScalarPlaquette (xseq (φ j)))
              (2 * aseq (φ j) + n * mseq (φ j)) /
            sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j))
              (zeroSliceOctahedralScalarPlaquette (xseq (φ j))) (mseq (φ j)))
          atTop (nhds (H_cont ((n : ℝ) * δ))) := by
      simpa only [φ, Function.comp_apply, zero_add, sub_add_cancel] using hnum_diff_lim.add (hH_disc n)
    have hquot_lim :
        Tendsto (fun j =>
          sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j))
              (zeroSliceOctahedralScalarPlaquette (xseq (φ j)))
              (2 * aseq (φ j) + n * mseq (φ j)) /
            sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j))
              (zeroSliceOctahedralScalarPlaquette (xseq (φ j))) (2 * aseq (φ j)))
          atTop (nhds (H_cont ((n : ℝ) * δ))) := by
      have hdiv := hnum_lim.div hden_lim one_ne_zero
      rw [div_one] at hdiv
      refine hdiv.congr' ?_
      filter_upwards [hdiff_ev, hφ_top.eventually (hLs3.and (hm2.and (hnm_M.and
        (hβ_top.eventually_gt_atTop 0 |>.and hhalf_ratio))))] with j hj ⟨hkLs3, hmk2, hnmM, hβk, hhalfk⟩
      have hM2k : 2 ≤ Mseq (φ j) := by omega
      have hpos_all := zeroSliceOctahedralScalarPlaquette_correlator_pos_and_ratio_ge
        hN (heven (φ j)) hM2k hkLs3 hβk (xseq (φ j))
      have hCm_ne : sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j))
          (zeroSliceOctahedralScalarPlaquette (xseq (φ j))) (mseq (φ j)) ≠ 0 :=
        ne_of_gt (hpos_all.1 _)
      have hC2a_ne : sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j))
          (zeroSliceOctahedralScalarPlaquette (xseq (φ j))) (2 * aseq (φ j)) ≠ 0 :=
        ne_of_gt hj.2.2.1
      simp only [Pi.div_apply]
      field_simp [hCm_ne, hC2a_ne]
    have hlim_Γ_congr :
        Tendsto (fun j =>
          sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j))
              (zeroSliceOctahedralScalarPlaquette (xseq (φ j)))
              (2 * aseq (φ j) + n * mseq (φ j)) /
            sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j))
              (zeroSliceOctahedralScalarPlaquette (xseq (φ j))) (2 * aseq (φ j)))
          atTop (nhds (Γ none none n)) :=
      (hlim none none n).congr' (hdiff_ev.mono fun _ hj => hj.2.2.2)
    exact tendsto_nhds_unique hlim_Γ_congr hquot_lim
  have hmgap_eq : m_gap = m_gap₂ := by
    have h_eq_seq : continuumEffectiveMass δ (Γ none none) =
        continuumEffectiveMass δ (fun n => H_cont ((n : ℝ) * δ)) := by
      funext n
      simp only [continuumEffectiveMass, hΓ_eq_H]
    rw [h_eq_seq] at hm_lim
    exact tendsto_nhds_unique hm_lim (hH_eff δ hδ)
  rw [← hmgap_eq] at hH_slope hH_eff
  exact ⟨hc_le1, φ, Γ, hΓ, hbd, H_cont, hφ_mono, hlim, hΓ0_eq1, hnone_ne0, hnorm_none,
    hc2_pos, hc2_le_op1, hop1_le_exp, hexp_lt1, hop_pow, hspec_decay,
    hH_cont, hH0, hH_lip, hH_unif, hΓ_eq_H, hH_os, hH_sand,
    ⟨m_gap, hm_pos, hspec_lb, hspec_le_mgap, hmgap_ub, hm_lim, hH_slope, hH_eff⟩⟩

/-! ## Section 6: Finite-Torus & Continuum `(q₀, d_blk, c_half, δ)` Mutual Compatibility Gates and Pure 3D Spatial-Boundary-Slice Mass-Gap Reduction -/

/-- **Finite-Torus Non-Asymptotic Mutual Compatibility Inequality Between Slab Contraction `(q, ℓ)`
and Positive-Time Half-Interval Lower Ratio `(c_half, m)`**:
On any single even-time 4D `SU(N)` periodic torus `L` (`L 0 = 2 * M`, `2 ≤ M`, `2 ≤ ℓ`, `2 ≤ m`,
`2 * m ≤ (M / ℓ) * ℓ`, `0 ≤ β`, `0 < q ≤ 1`), if `HasCenteredGaugeInvariantSlabCovarianceDecay N L M ℓ β q`
and `c_half * C_O(m / 2) ≤ C_O(m)` (`0 < c_half`, `0 < C_O(m / 2)`) hold simultaneously for a
continuous gauge-invariant zero-slice spatial observable `O`, then necessarily `c_half ≤ 1` and
`c_half ^ 2 ≤ exp(-((-ln q) / ℓ) * m + (m * ln(C_O(0) / C_O(m))) / ((M / ℓ) * ℓ - m))`. -/
theorem halfIntervalRatio_sq_le_of_centeredSlabCovariance {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M ℓ m : ℕ}
    (heven : L 0 = 2 * M) (hM2 : 2 ≤ M) (hℓ : 2 ≤ ℓ) (hm2 : 2 ≤ m)
    (h2m : 2 * m ≤ (M / ℓ) * ℓ)
    {β q c_half : ℝ} (hβ : 0 ≤ β) (hq_pos : 0 < q) (hq_le1 : q ≤ 1) (hc_pos : 0 < c_half)
    (hslab : HasCenteredGaugeInvariantSlabCovarianceDecay N L M ℓ β q)
    {O : GaugeConfig N L → ℝ} (hO : IsZeroSliceSpatialObservable O)
    (hO_gauge : ∀ (g : Site4D L → SUN N) (U : GaugeConfig N L), O (gaugeTransform g U) = O U)
    (hO_cont : Continuous O)
    (hChalf_pos : 0 < sliceConnectedCorrelator N L β O (m / 2))
    (hhalf : c_half * sliceConnectedCorrelator N L β O (m / 2) ≤
      sliceConnectedCorrelator N L β O m) :
    c_half ≤ 1 ∧
      c_half ^ 2 ≤
        Real.exp
          (-((-Real.log q) / (ℓ : ℝ)) * (m : ℝ) +
            ((m : ℝ) * Real.log (sliceConnectedCorrelator N L β O 0 /
              sliceConnectedCorrelator N L β O m)) /
              (((M / ℓ) * ℓ - m : ℕ) : ℝ)) := by
  have hKM : (M / ℓ) * ℓ ≤ M := Nat.div_mul_le_self M ℓ
  rcases sliceConnectedCorrelator_posTime_step_and_doubling_of_halfInterval_ratio
    heven hM2 hβ hO hO_gauge hO_cont hm2 (le_trans h2m hKM) hc_pos hChalf_pos hhalf with
    ⟨hc_le1, hCm_pos, _, hdoub⟩
  have hblk : HasBlockTransferContraction N L M ℓ β q :=
    (hasBlockTransferContraction_iff_centeredGaugeInvariantSlabCovariance heven hℓ β q).mpr hslab
  have hup := (sliceConnectedCorrelator_positiveTimeOrigin_le_of_blockTransferContraction
    heven hM2 (by omega : 1 ≤ ℓ) (by omega : 1 ≤ m) hβ hq_pos hq_le1 hblk
    hO hO_gauge hO_cont hCm_pos (n := 1) (by simpa using h2m) (by omega)).2
  simp only [Nat.cast_one, mul_one, show (1 + 1) * m = 2 * m by ring] at hup
  have hlow : c_half ^ 2 ≤
      sliceConnectedCorrelator N L β O (2 * m) / sliceConnectedCorrelator N L β O m :=
    (le_div_iff₀ hCm_pos).mpr hdoub
  exact ⟨hc_le1, le_trans hlow hup⟩

/-- **Explicit `(N, β, M, ℓ, m)`-Only Finite-Torus Compatibility Gate for the 48-Element `O_h`
Clover `zeroSliceOctahedralScalarPlaquette`**:
Eliminates `0 < C_oct(m / 2)` and `ln(C_oct(0) / C_oct(m))` unconditionally across all `β > 0`
(`N ≥ 2`, `L 0 = 2 * M`, `2 ≤ M`, `∀ i, 3 ≤ L i.succ`, `2 ≤ ℓ`, `2 ≤ m`, `2 * m ≤ (M / ℓ) * ℓ`),
bounding `c_half²` directly in terms of `(N, β, M, ℓ, m, q)` alone. -/
theorem octahedralPlaquette_halfIntervalRatio_sq_le_of_centeredSlabCovariance
    {N : ℕ} (hN : 2 ≤ N) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M ℓ m : ℕ}
    (heven : L 0 = 2 * M) (hM2 : 2 ≤ M) (hLs : ∀ i : Fin 3, 3 ≤ L i.succ)
    (hℓ : 2 ≤ ℓ) (hm2 : 2 ≤ m) (h2m : 2 * m ≤ (M / ℓ) * ℓ)
    {β q c_half : ℝ} (hβ : 0 < β) (hq_pos : 0 < q) (hq_le1 : q ≤ 1) (hc_pos : 0 < c_half)
    (hslab : HasCenteredGaugeInvariantSlabCovarianceDecay N L M ℓ β q)
    (x : Site4D L)
    (hhalf : c_half *
        sliceConnectedCorrelator N L β (zeroSliceOctahedralScalarPlaquette x) (m / 2) ≤
      sliceConnectedCorrelator N L β (zeroSliceOctahedralScalarPlaquette x) m) :
    c_half ≤ 1 ∧
      c_half ^ 2 ≤
        Real.exp
          (-((-Real.log q) / (ℓ : ℝ)) * (m : ℝ) +
            ((m : ℝ) ^ 2 *
              Real.log
                ((144 * Real.exp (156 * β) * (2 + 768 * (N : ℝ) ^ 6 / β ^ 4)) /
                  haarTraceVariance N)) /
              (((M / ℓ) * ℓ - m : ℕ) : ℝ)) := by
  have hKM : (M / ℓ) * ℓ ≤ M := Nat.div_mul_le_self M ℓ
  have hmM : m ≤ M := by omega
  rcases zeroSliceOctahedralScalarPlaquette_correlator_pos_and_ratio_ge
    hN heven hM2 hLs hβ x with ⟨hpos_all, hratio_m⟩
  rcases halfIntervalRatio_sq_le_of_centeredSlabCovariance
    heven hM2 hℓ hm2 h2m (le_of_lt hβ) hq_pos hq_le1 hc_pos hslab
    (isZeroSliceSpatialObservable_zeroSliceOctahedralScalarPlaquette x)
    (zeroSliceOctahedralScalarPlaquette_gaugeTransform x)
    (continuous_zeroSliceOctahedralScalarPlaquette x)
    (hpos_all (m / 2)) hhalf with ⟨hc_le1, hbd0⟩
  refine ⟨hc_le1, le_trans hbd0 (Real.exp_le_exp.mpr ?_)⟩
  set K_oct : ℝ := (144 * Real.exp (156 * β) * (2 + 768 * (N : ℝ) ^ 6 / β ^ 4)) /
    haarTraceVariance N
  have hv_pos : 0 < haarTraceVariance N := haarTraceVariance_pos hN
  have hden_pos : 0 < 144 * Real.exp (156 * β) * (2 + 768 * (N : ℝ) ^ 6 / β ^ 4) := by positivity
  have hK_pos : 0 < K_oct := div_pos hden_pos hv_pos
  have hC0_pos : 0 < sliceConnectedCorrelator N L β (zeroSliceOctahedralScalarPlaquette x) 0 :=
    hpos_all 0
  have hCm_pos : 0 < sliceConnectedCorrelator N L β (zeroSliceOctahedralScalarPlaquette x) m :=
    hpos_all m
  have hrm := hratio_m hmM
  have hinv_eq :
      haarTraceVariance N /
          (144 * Real.exp (156 * β) * (2 + 768 * (N : ℝ) ^ 6 / β ^ 4)) = K_oct⁻¹ := by
    dsimp only [K_oct]; rw [inv_div]
  rw [hinv_eq, inv_pow] at hrm
  have hquot_le :
      sliceConnectedCorrelator N L β (zeroSliceOctahedralScalarPlaquette x) 0 /
        sliceConnectedCorrelator N L β (zeroSliceOctahedralScalarPlaquette x) m ≤
      K_oct ^ m := by
    rw [div_le_iff₀ hCm_pos]
    have hKpow_pos : 0 < K_oct ^ m := pow_pos hK_pos m
    have h1 := mul_le_mul_of_nonneg_right hrm (le_of_lt hKpow_pos)
    rw [mul_assoc, inv_mul_cancel₀ (ne_of_gt hKpow_pos), mul_one] at h1
    linarith [h1, mul_comm (K_oct ^ m)
      (sliceConnectedCorrelator N L β (zeroSliceOctahedralScalarPlaquette x) m)]
  have hlog_le :
      Real.log (sliceConnectedCorrelator N L β (zeroSliceOctahedralScalarPlaquette x) 0 /
        sliceConnectedCorrelator N L β (zeroSliceOctahedralScalarPlaquette x) m) ≤
      (m : ℝ) * Real.log K_oct := by
    calc
      Real.log (sliceConnectedCorrelator N L β (zeroSliceOctahedralScalarPlaquette x) 0 /
          sliceConnectedCorrelator N L β (zeroSliceOctahedralScalarPlaquette x) m)
          ≤ Real.log (K_oct ^ m) := Real.log_le_log (div_pos hC0_pos hCm_pos) hquot_le
      _ = (m : ℝ) * Real.log K_oct := Real.log_pow K_oct m
  have hD_nn : (0 : ℝ) ≤ (((M / ℓ) * ℓ - m : ℕ) : ℝ) := Nat.cast_nonneg _
  have hnum_le :
      (m : ℝ) * Real.log (sliceConnectedCorrelator N L β (zeroSliceOctahedralScalarPlaquette x) 0 /
          sliceConnectedCorrelator N L β (zeroSliceOctahedralScalarPlaquette x) m) ≤
        (m : ℝ) ^ 2 * Real.log K_oct := by
    have := mul_le_mul_of_nonneg_left hlog_le (Nat.cast_nonneg m)
    linarith [show (m : ℝ) * ((m : ℝ) * Real.log K_oct) = (m : ℝ) ^ 2 * Real.log K_oct by ring]
  linarith [div_le_div_of_nonneg_right hnum_le hD_nn]

/-- **Asymptotic Continuum Compatibility Gate Between `(q₀, d_blk)` and `(c_half, δ)`**:
Whenever `hseq_slab` (`0 < q₀ < 1`, `d_blk > 0`) and `hhalf_ratio` (`0 < c_half`) hold eventually
along a continuum scaling sequence `(Lseq k, Mseq k, βseq k, mseq k)` (`m_k a_k → δ > 0`,
`(m_k² β_k) / M_k → 0`), the candidate constants must satisfy
`c_half² ≤ exp(-δ * ((-ln q₀) / d_blk)) < 1` (forcing strict `c_half < 1`) and
`0 < (-ln q₀) / d_blk ≤ (2 * (-ln c_half)) / δ`. -/
theorem continuum_slab_and_halfInterval_compatibility_of_octahedralPlaquette
    {N : ℕ} (hN : 2 ≤ N) {Λ_L δ d_blk q₀ c_half : ℝ}
    (hΛ : 0 < Λ_L) (hδ : 0 < δ) (hd : 0 < d_blk)
    (hq_pos : 0 < q₀) (hq_lt1 : q₀ < 1) (hc_pos : 0 < c_half)
    (Lseq : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (Lseq k μ)]
    (Mseq : ℕ → ℕ) (heven : ∀ k, Lseq k 0 = 2 * Mseq k)
    (βseq : ℕ → ℝ) (hβ_top : Tendsto βseq atTop atTop)
    (hphys_vol : ∀ μ : Fin 4,
      Tendsto (fun k => (Lseq k μ : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) atTop atTop)
    (xseq : ∀ k, Site4D (Lseq k))
    (mseq : ℕ → ℕ)
    (hmesh : Tendsto (fun k => (mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k))
      atTop (nhds δ))
    (htemp_sched : Tendsto
      (fun k => ((mseq k : ℝ) ^ 2 * βseq k) / (Mseq k : ℝ))
      atTop (nhds 0))
    (hseq_slab : ∀ᶠ k in atTop,
      HasCenteredGaugeInvariantSlabCovarianceDecay N (Lseq k) (Mseq k)
        (Nat.ceil (d_blk / twoLoopLatticeSpacing N Λ_L (βseq k))) (βseq k) q₀)
    (hhalf_ratio : ∀ᶠ k in atTop,
      c_half *
        sliceConnectedCorrelator N (Lseq k) (βseq k)
          (zeroSliceOctahedralScalarPlaquette (xseq k)) (mseq k / 2) ≤
      sliceConnectedCorrelator N (Lseq k) (βseq k)
        (zeroSliceOctahedralScalarPlaquette (xseq k)) (mseq k)) :
    c_half ^ 2 ≤ Real.exp (-δ * ((-Real.log q₀) / d_blk)) ∧
      Real.exp (-δ * ((-Real.log q₀) / d_blk)) < 1 ∧
      c_half < 1 ∧
      0 < (-Real.log q₀) / d_blk ∧
      (-Real.log q₀) / d_blk ≤ (2 * (-Real.log c_half)) / δ := by
  rcases exists_subseq_continuousTime_octahedralPlaquette_massGap_of_seqSlab_and_halfIntervalRatio
    hN hΛ hδ hd hq_pos hq_lt1 hc_pos Lseq Mseq heven βseq hβ_top hphys_vol xseq mseq
    hmesh htemp_sched hseq_slab hhalf_ratio with
    ⟨_, _, H_cont, _, _, _, _, _, _, _, hH_sand, ⟨m_gap, hm_pos, hm_lb, hm_ub, _, _⟩⟩
  rcases hH_sand δ (le_of_lt hδ) with ⟨_, hlow_δ, hup_δ⟩
  have hlhs_eq : Real.exp (-((2 * (-Real.log c_half)) / δ) * δ) = c_half ^ 2 := by
    have harg : -((2 * (-Real.log c_half)) / δ) * δ = ((2 : ℕ) : ℝ) * Real.log c_half := by
      have hδ_ne : δ ≠ 0 := ne_of_gt hδ
      push_cast; field_simp [hδ_ne]
    rw [harg, Real.exp_nat_mul, Real.exp_log hc_pos]
  have hrhs_eq : Real.exp (-((-Real.log q₀) / d_blk) * δ) =
      Real.exp (-δ * ((-Real.log q₀) / d_blk)) := by
    congr 1; ring
  rw [hlhs_eq] at hlow_δ
  rw [hrhs_eq] at hup_δ
  have hc2_le : c_half ^ 2 ≤ Real.exp (-δ * ((-Real.log q₀) / d_blk)) := le_trans hlow_δ hup_δ
  have hexp_lt1 : Real.exp (-δ * ((-Real.log q₀) / d_blk)) < 1 :=
    Real.exp_lt_one_iff.mpr (by nlinarith)
  have hc2_lt1 : c_half ^ 2 < 1 := lt_of_le_of_lt hc2_le hexp_lt1
  have hc_lt1 : c_half < 1 := by nlinarith
  exact ⟨hc2_le, hexp_lt1, hc_lt1, hm_pos, le_trans hm_lb hm_ub⟩

/-- **Unified `O_h` Clover `OSQuotientSpace` & Continuous-Time Mass-Gap Sandwich with `hseq_slab`
Replaced by Exact Separation-`ℓ_k` Pure 3D Spatial-Boundary-Slice Covariance Decay**:
Combines `hasCenteredGaugeInvariantSlabCovarianceDecay_of_spatialBoundarySlices` (at exact slice
separation `ℓ_k = ⌈d_blk / a(β_k)⌉`, via `crownAxialGauge` temporal-link elimination and Markov
conditional Gibbs boundary projection) with
`exists_subseq_unified_octahedral_osQuotient_and_continuousTime_massGap`. This replaces the 4D bulk
slab-contraction hypothesis `hseq_slab` by pure 3D spatial-boundary-slice covariance decay
`hseq_spatial` across `(s * ℓ_k, (s + 1) * ℓ_k)`, while retaining the temporal horizon schedule
`htemp_sched`, the positive-time half-interval lower ratio `hhalf_ratio`, and the auxiliary-channel
OS-norm and UV bounds `hos_bd`, `huv_os`. (On general anisotropic tori `Lseq k`,
`zeroSliceOctahedralScalarPlaquette` enjoys 8-element `(ℤ/2ℤ)³` signed spatial-reflection
invariance; see
`exists_subseq_spIso_octahedralCertified_osQuotient_and_continuousTime_massGap_of_spatialBoundarySlices`
below for spatially isotropic sequences `spIsoTorus (2 * Mseq k) (Ls_seq k)` carrying faithful
48-element `O_h` symmetry at every lattice step.) -/
theorem exists_subseq_unified_octahedral_osQuotient_and_continuousTime_massGap_of_spatialBoundarySlices
    {N : ℕ} (hN : 2 ≤ N) {Λ_L δ d_blk q₀ c_half : ℝ}
    (hΛ : 0 < Λ_L) (hδ : 0 < δ) (hd : 0 < d_blk)
    (hq_pos : 0 < q₀) (hq_lt1 : q₀ < 1) (hc_pos : 0 < c_half)
    {ι : Type*} [Fintype ι]
    (Lseq : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (Lseq k μ)]
    (Mseq : ℕ → ℕ) (heven : ∀ k, Lseq k 0 = 2 * Mseq k)
    (βseq : ℕ → ℝ) (hβ_top : Tendsto βseq atTop atTop)
    (hphys_vol : ∀ μ : Fin 4,
      Tendsto (fun k => (Lseq k μ : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) atTop atTop)
    (xseq : ∀ k, Site4D (Lseq k))
    (mseq : ℕ → ℕ)
    (hmesh : Tendsto (fun k => (mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k))
      atTop (nhds δ))
    (htemp_sched : Tendsto
      (fun k => ((mseq k : ℝ) ^ 2 * βseq k) / (Mseq k : ℝ))
      atTop (nhds 0))
    (hseq_spatial : ∀ᶠ k in atTop, ∀ s : ℕ,
      (s + 1) * Nat.ceil (d_blk / twoLoopLatticeSpacing N Λ_L (βseq k)) ≤ Mseq k →
      HasSpatialBoundarySliceCovarianceDecay N (Lseq k) (Mseq k)
        (s * Nat.ceil (d_blk / twoLoopLatticeSpacing N Λ_L (βseq k)))
        ((s + 1) * Nat.ceil (d_blk / twoLoopLatticeSpacing N Λ_L (βseq k)))
        (βseq k) q₀)
    (hhalf_ratio : ∀ᶠ k in atTop,
      c_half *
        sliceConnectedCorrelator N (Lseq k) (βseq k)
          (zeroSliceOctahedralScalarPlaquette (xseq k)) (mseq k / 2) ≤
      sliceConnectedCorrelator N (Lseq k) (βseq k)
        (zeroSliceOctahedralScalarPlaquette (xseq k)) (mseq k))
    (rseq : ℕ → ι → ℕ)
    (hR_phys : ∃ R_phys : ℝ, 0 ≤ R_phys ∧ ∀ᶠ k in atTop, ∀ α : ι,
      (rseq k α : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) ≤ R_phys)
    (Fseq : ∀ k, ι → GaugeConfig N (Lseq k) → ℝ)
    (hF : ∀ k α, IsMultiTimePosWindowObservable (rseq k α) (Fseq k α))
    (Zseq : ℕ → ι → ℝ)
    (hos_bd : ∃ B_os : ℝ, 0 ≤ B_os ∧ ∀ᶠ k in atTop, ∀ α : ι,
      (Zseq k α) ^ 2 * osCorrelator N (Lseq k) (βseq k) (Fseq k α) 0 ≤ B_os)
    (huv_os : ∀ α : ι,
      Tendsto
        (fun k =>
          ((mseq k : ℝ) *
            Real.log (max 1 ((Zseq k α) ^ 2 *
              wilsonVariance N (Lseq k) (βseq k) (Fseq k α)))) /
          (Mseq k : ℝ))
        atTop (nhds 0)) :
    let aseq : ℕ → ℕ := fun k => min ((mseq k + 1) / 2) (Lseq k 0 - 1)
    let Fext : ∀ k, Option ι → GaugeConfig N (Lseq k) → ℝ := fun k o =>
      match o with
      | none => fun U => zeroSliceOctahedralScalarPlaquette (xseq k)
          (timeShiftConfig ((aseq k : ℕ) : ZMod (Lseq k 0)) U)
      | some α => Fseq k α
    let Zext : ℕ → Option ι → ℝ := fun k o =>
      match o with
      | none => (Real.sqrt (osCorrelator N (Lseq k) (βseq k) (Fext k none) 0))⁻¹
      | some α => Zseq k α
    c_half ≤ 1 ∧
      ∃ (φ : ℕ → ℕ) (Γ : Option ι → Option ι → ℕ → ℝ)
        (hΓ : IsJointMultiChannelOSGramFamily Γ)
        (hbd : ∀ o₁ o₂ : Option ι, ∃ B : ℝ, ∀ n : ℕ, |Γ o₁ o₂ n| ≤ B)
        (H_cont : ℝ → ℝ),
        StrictMono φ ∧
        (∀ (o₁ o₂ : Option ι) (n : ℕ),
          Tendsto
            (fun j =>
              (Zext (φ j) o₁ * Zext (φ j) o₂) *
                osCrossCorrelator N (Lseq (φ j)) (βseq (φ j))
                  (Fext (φ j) o₁) (Fext (φ j) o₂) (n * mseq (φ j)))
            atTop (nhds (Γ o₁ o₂ n))) ∧
        Γ none none 0 = 1 ∧
        osChannelClass hΓ none ≠ 0 ∧
        osQuotientNormSq hΓ (osChannelClass hΓ none) = 1 ∧
        0 < c_half ^ 2 ∧
        c_half ^ 2 ≤ osQuotientShiftOpNorm hΓ hbd 1 ∧
        osQuotientShiftOpNorm hΓ hbd 1 ≤ Real.exp (-δ * ((-Real.log q₀) / d_blk)) ∧
        Real.exp (-δ * ((-Real.log q₀) / d_blk)) < 1 ∧
        (∀ n : ℕ, osQuotientShiftOpNorm hΓ hbd n = (osQuotientShiftOpNorm hΓ hbd 1) ^ n) ∧
        (∀ (n : ℕ) (Ψ : OSQuotientSpace hΓ),
          osQuotientNormSq hΓ (osQuotientShift hΓ hbd n Ψ) ≤
            Real.exp (-2 * osQuotientSpectralGap hΓ hbd δ * ((n : ℝ) * δ)) *
              osQuotientNormSq hΓ Ψ) ∧
        Continuous H_cont ∧
        H_cont 0 = 1 ∧
        (∀ {s t : ℝ}, 0 ≤ s → s ≤ t →
          0 ≤ H_cont s - H_cont t ∧
            H_cont s - H_cont t ≤ ((2 * (-Real.log c_half)) / δ) * (t - s)) ∧
        (∀ T : ℝ, 0 ≤ T → ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
          ∀ t ∈ Set.Icc (0 : ℝ) T,
            |posTimeStepCorrelator N (Lseq (φ j)) (βseq (φ j))
              (zeroSliceOctahedralScalarPlaquette (xseq (φ j))) (mseq (φ j))
              (twoLoopLatticeSpacing N Λ_L (βseq (φ j))) t - H_cont t| < ε) ∧
        (∀ n : ℕ, Γ none none n = H_cont ((n : ℝ) * δ)) ∧
        (∀ Δt : ℝ, 0 < Δt →
          IsStieltjesHankelPositiveCorrelator (fun n : ℕ => H_cont ((n : ℝ) * Δt)) ∧
            IsContinuumOSCorrelator (fun n : ℕ => H_cont ((n : ℝ) * Δt))) ∧
        (∀ t : ℝ, 0 ≤ t →
          0 < H_cont t ∧
            Real.exp (-((2 * (-Real.log c_half)) / δ) * t) ≤ H_cont t ∧
            H_cont t ≤ Real.exp (-((-Real.log q₀) / d_blk) * t)) ∧
        (∃ m_gap : ℝ,
          0 < (-Real.log q₀) / d_blk ∧
          (-Real.log q₀) / d_blk ≤ osQuotientSpectralGap hΓ hbd δ ∧
          osQuotientSpectralGap hΓ hbd δ ≤ m_gap ∧
          m_gap ≤ (2 * (-Real.log c_half)) / δ ∧
          Tendsto (continuumEffectiveMass δ (Γ none none)) atTop (nhds m_gap) ∧
          Tendsto (fun t : ℝ => (-Real.log (H_cont t)) / t) atTop (nhds m_gap) ∧
          ∀ Δt : ℝ, 0 < Δt →
            Tendsto (continuumEffectiveMass Δt (fun n : ℕ => H_cont ((n : ℝ) * Δt)))
              atTop (nhds m_gap)) := by
  have hN1 : 1 ≤ N := by omega
  rcases tendsto_ceil_div_twoLoopLatticeSpacing_mul hN1 hΛ hd βseq hβ_top with ⟨hℓ2_ev, _⟩
  have hseq_slab : ∀ᶠ k in atTop,
      HasCenteredGaugeInvariantSlabCovarianceDecay N (Lseq k) (Mseq k)
        (Nat.ceil (d_blk / twoLoopLatticeSpacing N Λ_L (βseq k))) (βseq k) q₀ := by
    filter_upwards [hseq_spatial, hℓ2_ev] with k hsp hkℓ2
    exact hasCenteredGaugeInvariantSlabCovarianceDecay_of_spatialBoundarySlices
      (heven k) hkℓ2 (βseq k) q₀ hsp
  exact exists_subseq_unified_octahedral_osQuotient_and_continuousTime_massGap
    hN hΛ hδ hd hq_pos hq_lt1 hc_pos Lseq Mseq heven βseq hβ_top hphys_vol xseq mseq
    hmesh htemp_sched hseq_slab hhalf_ratio rseq hR_phys Fseq hF Zseq hos_bd huv_os

/-- **Spatially Isotropic (`spIsoTorus`) 48-Element `O_h`-Certified Unified `OSQuotientSpace` &
Continuous-Time Continuum Mass-Gap Theorem**:
Along a spatially isotropic 4D torus sequence `spIsoTorus (2 * Mseq k) (Ls_seq k)` (`3 ≤ Ls_seq k`),
certifies faithful 48-element signed cubic/octahedral (`O_h`, lattice `A_1^{++}`, distinct from
continuum `SO(3)` spin `J = 0^{++}`) point-group
invariance of the origin anchor observable `zeroSliceOctahedralScalarPlaquette 0` and `O_h`-orbit
invariance of `sliceConnectedCorrelator` at **every** lattice approximation `k`, together with the
unified `OSQuotientSpace` four-term spectral-gap sandwich and continuous-time limit `H_cont`
conditional on `htemp_sched`, exact separation-`ℓ_k` pure 3D spatial-boundary-slice covariance decay
`hseq_spatial`, `hhalf_ratio`, `hos_bd`, and `huv_os` (full continuum Euclidean `SO(4)` rotational
restoration and `J = 0` vs. `J ≥ 4` continuum spin decoupling remain open). -/
theorem exists_subseq_spIso_octahedralCertified_osQuotient_and_continuousTime_massGap_of_spatialBoundarySlices
    {N : ℕ} (hN : 2 ≤ N) {Λ_L δ d_blk q₀ c_half : ℝ}
    (hΛ : 0 < Λ_L) (hδ : 0 < δ) (hd : 0 < d_blk)
    (hq_pos : 0 < q₀) (hq_lt1 : q₀ < 1) (hc_pos : 0 < c_half)
    {ι : Type*} [Fintype ι]
    (Mseq Ls_seq : ℕ → ℕ) [∀ k, NeZero (2 * Mseq k)] [∀ k, NeZero (Ls_seq k)]
    (hLs3 : ∀ k, 3 ≤ Ls_seq k)
    (βseq : ℕ → ℝ) (hβ_top : Tendsto βseq atTop atTop)
    (hphys_time : Tendsto
      (fun k => ((2 * Mseq k : ℕ) : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) atTop atTop)
    (hphys_space : Tendsto
      (fun k => (Ls_seq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) atTop atTop)
    (mseq : ℕ → ℕ)
    (hmesh : Tendsto (fun k => (mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k))
      atTop (nhds δ))
    (htemp_sched : Tendsto
      (fun k => ((mseq k : ℝ) ^ 2 * βseq k) / (Mseq k : ℝ))
      atTop (nhds 0))
    (hseq_spatial : ∀ᶠ k in atTop, ∀ s : ℕ,
      (s + 1) * Nat.ceil (d_blk / twoLoopLatticeSpacing N Λ_L (βseq k)) ≤ Mseq k →
      HasSpatialBoundarySliceCovarianceDecay N
        (spIsoTorus (2 * Mseq k) (Ls_seq k)) (Mseq k)
        (s * Nat.ceil (d_blk / twoLoopLatticeSpacing N Λ_L (βseq k)))
        ((s + 1) * Nat.ceil (d_blk / twoLoopLatticeSpacing N Λ_L (βseq k)))
        (βseq k) q₀)
    (hhalf_ratio : ∀ᶠ k in atTop,
      c_half *
        sliceConnectedCorrelator N (spIsoTorus (2 * Mseq k) (Ls_seq k)) (βseq k)
          (zeroSliceOctahedralScalarPlaquette 0) (mseq k / 2) ≤
      sliceConnectedCorrelator N (spIsoTorus (2 * Mseq k) (Ls_seq k)) (βseq k)
        (zeroSliceOctahedralScalarPlaquette 0) (mseq k))
    (rseq : ℕ → ι → ℕ)
    (hR_phys : ∃ R_phys : ℝ, 0 ≤ R_phys ∧ ∀ᶠ k in atTop, ∀ α : ι,
      (rseq k α : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) ≤ R_phys)
    (Fseq : ∀ k, ι → GaugeConfig N (spIsoTorus (2 * Mseq k) (Ls_seq k)) → ℝ)
    (hF : ∀ k α, IsMultiTimePosWindowObservable (rseq k α) (Fseq k α))
    (Zseq : ℕ → ι → ℝ)
    (hos_bd : ∃ B_os : ℝ, 0 ≤ B_os ∧ ∀ᶠ k in atTop, ∀ α : ι,
      (Zseq k α) ^ 2 *
        osCorrelator N (spIsoTorus (2 * Mseq k) (Ls_seq k)) (βseq k) (Fseq k α) 0 ≤ B_os)
    (huv_os : ∀ α : ι,
      Tendsto
        (fun k =>
          ((mseq k : ℝ) *
            Real.log (max 1 ((Zseq k α) ^ 2 *
              wilsonVariance N (spIsoTorus (2 * Mseq k) (Ls_seq k)) (βseq k) (Fseq k α)))) /
          (Mseq k : ℝ))
        atTop (nhds 0)) :
    let Lseq : ℕ → Fin 4 → ℕ := fun k => spIsoTorus (2 * Mseq k) (Ls_seq k)
    let aseq : ℕ → ℕ := fun k => min ((mseq k + 1) / 2) (Lseq k 0 - 1)
    let Fext : ∀ k, Option ι → GaugeConfig N (Lseq k) → ℝ := fun k o =>
      match o with
      | none => fun U => zeroSliceOctahedralScalarPlaquette (0 : Site4D (Lseq k))
          (timeShiftConfig ((aseq k : ℕ) : ZMod (Lseq k 0)) U)
      | some α => Fseq k α
    let Zext : ℕ → Option ι → ℝ := fun k o =>
      match o with
      | none => (Real.sqrt (osCorrelator N (Lseq k) (βseq k) (Fext k none) 0))⁻¹
      | some α => Zseq k α
    Fintype.card OctahedralGroup48 = 48 ∧
      (∀ k : ℕ, Function.Injective (octahedralActSite (L₀ := 2 * Mseq k) (L_s := Ls_seq k))) ∧
      (∀ (k : ℕ) (g : OctahedralGroup48)
        (U : GaugeConfig N (spIsoTorus (2 * Mseq k) (Ls_seq k))),
        zeroSliceOctahedralScalarPlaquette (0 : Site4D (spIsoTorus (2 * Mseq k) (Ls_seq k)))
          (octahedralActConfig g U) =
        zeroSliceOctahedralScalarPlaquette 0 U) ∧
      (∀ (k : ℕ) (g : OctahedralGroup48)
        (x : Site4D (spIsoTorus (2 * Mseq k) (Ls_seq k))) (τ : ℕ),
        sliceConnectedCorrelator N (spIsoTorus (2 * Mseq k) (Ls_seq k)) (βseq k)
          (zeroSliceOctahedralScalarPlaquette (octahedralActSite g x)) τ =
        sliceConnectedCorrelator N (spIsoTorus (2 * Mseq k) (Ls_seq k)) (βseq k)
          (zeroSliceOctahedralScalarPlaquette x) τ) ∧
      c_half ≤ 1 ∧
      ∃ (φ : ℕ → ℕ) (Γ : Option ι → Option ι → ℕ → ℝ)
        (hΓ : IsJointMultiChannelOSGramFamily Γ)
        (hbd : ∀ o₁ o₂ : Option ι, ∃ B : ℝ, ∀ n : ℕ, |Γ o₁ o₂ n| ≤ B)
        (H_cont : ℝ → ℝ),
        StrictMono φ ∧
        (∀ (o₁ o₂ : Option ι) (n : ℕ),
          Tendsto
            (fun j =>
              (Zext (φ j) o₁ * Zext (φ j) o₂) *
                osCrossCorrelator N (Lseq (φ j)) (βseq (φ j))
                  (Fext (φ j) o₁) (Fext (φ j) o₂) (n * mseq (φ j)))
            atTop (nhds (Γ o₁ o₂ n))) ∧
        Γ none none 0 = 1 ∧
        osChannelClass hΓ none ≠ 0 ∧
        osQuotientNormSq hΓ (osChannelClass hΓ none) = 1 ∧
        0 < c_half ^ 2 ∧
        c_half ^ 2 ≤ osQuotientShiftOpNorm hΓ hbd 1 ∧
        osQuotientShiftOpNorm hΓ hbd 1 ≤ Real.exp (-δ * ((-Real.log q₀) / d_blk)) ∧
        Real.exp (-δ * ((-Real.log q₀) / d_blk)) < 1 ∧
        (∀ n : ℕ, osQuotientShiftOpNorm hΓ hbd n = (osQuotientShiftOpNorm hΓ hbd 1) ^ n) ∧
        (∀ (n : ℕ) (Ψ : OSQuotientSpace hΓ),
          osQuotientNormSq hΓ (osQuotientShift hΓ hbd n Ψ) ≤
            Real.exp (-2 * osQuotientSpectralGap hΓ hbd δ * ((n : ℝ) * δ)) *
              osQuotientNormSq hΓ Ψ) ∧
        Continuous H_cont ∧
        H_cont 0 = 1 ∧
        (∀ {s t : ℝ}, 0 ≤ s → s ≤ t →
          0 ≤ H_cont s - H_cont t ∧
            H_cont s - H_cont t ≤ ((2 * (-Real.log c_half)) / δ) * (t - s)) ∧
        (∀ T : ℝ, 0 ≤ T → ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
          ∀ t ∈ Set.Icc (0 : ℝ) T,
            |posTimeStepCorrelator N (Lseq (φ j)) (βseq (φ j))
              (zeroSliceOctahedralScalarPlaquette 0) (mseq (φ j))
              (twoLoopLatticeSpacing N Λ_L (βseq (φ j))) t - H_cont t| < ε) ∧
        (∀ n : ℕ, Γ none none n = H_cont ((n : ℝ) * δ)) ∧
        (∀ Δt : ℝ, 0 < Δt →
          IsStieltjesHankelPositiveCorrelator (fun n : ℕ => H_cont ((n : ℝ) * Δt)) ∧
            IsContinuumOSCorrelator (fun n : ℕ => H_cont ((n : ℝ) * Δt))) ∧
        (∀ t : ℝ, 0 ≤ t →
          0 < H_cont t ∧
            Real.exp (-((2 * (-Real.log c_half)) / δ) * t) ≤ H_cont t ∧
            H_cont t ≤ Real.exp (-((-Real.log q₀) / d_blk) * t)) ∧
        (∃ m_gap : ℝ,
          0 < (-Real.log q₀) / d_blk ∧
          (-Real.log q₀) / d_blk ≤ osQuotientSpectralGap hΓ hbd δ ∧
          osQuotientSpectralGap hΓ hbd δ ≤ m_gap ∧
          m_gap ≤ (2 * (-Real.log c_half)) / δ ∧
          Tendsto (continuumEffectiveMass δ (Γ none none)) atTop (nhds m_gap) ∧
          Tendsto (fun t : ℝ => (-Real.log (H_cont t)) / t) atTop (nhds m_gap) ∧
          ∀ Δt : ℝ, 0 < Δt →
            Tendsto (continuumEffectiveMass Δt (fun n : ℕ => H_cont ((n : ℝ) * Δt)))
              atTop (nhds m_gap)) := by
  have hphys_vol : ∀ μ : Fin 4,
      Tendsto (fun k => ((spIsoTorus (2 * Mseq k) (Ls_seq k) μ : ℕ) : ℝ) *
        twoLoopLatticeSpacing N Λ_L (βseq k)) atTop atTop := by
    intro μ
    rcases μ with ⟨m, hm⟩
    cases m with
    | zero => exact hphys_time
    | succ _ => exact hphys_space
  refine ⟨card_octahedralGroup48, fun k => octahedralActSite_injective (hLs3 k),
    fun k g U => (zeroSliceOctahedralScalarPlaquette_octahedralAct g 0 U (βseq k) 0).2.1,
    fun k g x τ => (zeroSliceOctahedralScalarPlaquette_octahedralAct g x
      (fun _ => (1 : SUN N)) (βseq k) τ).2.2, ?_⟩
  exact exists_subseq_unified_octahedral_osQuotient_and_continuousTime_massGap_of_spatialBoundarySlices
    hN hΛ hδ hd hq_pos hq_lt1 hc_pos
    (fun k => spIsoTorus (2 * Mseq k) (Ls_seq k)) Mseq (fun _ => rfl)
    βseq hβ_top hphys_vol (fun _ => 0) mseq hmesh htemp_sched
    hseq_spatial hhalf_ratio rseq hR_phys Fseq hF Zseq hos_bd huv_os

/-- **Spatially Isotropic (`spIsoTorus`) 48-Element Semidirect-Product `O_h` Plus Charge-Conjugation
`ℤ_2^{(C)}` (96-Element Direct-Product `O_h × ℤ_2^{(C)}`) Lattice-`A_1^{++}`-Certified Unified
`OSQuotientSpace` & Continuous-Time Continuum Mass-Gap Theorem from Single-Collar 3D
Conditional-Fluctuation Variance-Ratio Floor**:
Along `spIsoTorus (2 * Mseq k) (Ls_seq k)` (`3 ≤ Ls_seq k`), combines:
1. Genuine faithful 48-element semidirect-product group homomorphism
   `MulAction.toPermHom OctahedralGroup48 (Site4D (spIsoTorus (2 * Mseq k) (Ls_seq k)))`,
   contravariant configuration pullback `octahedralActConfig (g * h) U = octahedralActConfig h (octahedralActConfig g U)`,
   and exact `C = +1` charge conjugation `chargeConjConfig` commuting with `OctahedralGroup48` and
   enforcing `osCrossCorrelator` orthogonality against every `C = -1` observable (certifying lattice
   `A_1^{++}` symmetry at every approximation `k`; distinct from continuum `SO(3)` spin `J = 0^{++}`,
   as cubic `A_1` subduces continuum `J = 0, 4, 6, ...`);
2. The single-observable 3D spatial-collar conditional-fluctuation variance-ratio floor
   `HasSpatialCollarConditionalVarianceFloor` across thickness `ℓ_k = ⌈d_blk / a_k⌉` (with **no**
   second observable `g` and **no** 4D bulk observables), together with `htemp_sched`, `hhalf_ratio`,
   `hos_bd`, and `huv_os`,
to construct the unified `OSQuotientSpace` four-term spectral-gap sandwich and continuous-time
limit `H_cont : ℝ → ℝ`. -/
theorem exists_subseq_spIso_A1ppCertified_osQuotient_and_continuousTime_massGap_of_spatialCollarVarianceFloor
    {N : ℕ} (hN : 2 ≤ N) {Λ_L δ d_blk q₀ c_half : ℝ}
    (hΛ : 0 < Λ_L) (hδ : 0 < δ) (hd : 0 < d_blk)
    (hq_pos : 0 < q₀) (hq_lt1 : q₀ < 1) (hc_pos : 0 < c_half)
    {ι : Type*} [Fintype ι]
    (Mseq Ls_seq : ℕ → ℕ) [∀ k, NeZero (2 * Mseq k)] [∀ k, NeZero (Ls_seq k)]
    (hLs3 : ∀ k, 3 ≤ Ls_seq k)
    (βseq : ℕ → ℝ) (hβ_top : Tendsto βseq atTop atTop)
    (hphys_time : Tendsto
      (fun k => ((2 * Mseq k : ℕ) : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) atTop atTop)
    (hphys_space : Tendsto
      (fun k => (Ls_seq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) atTop atTop)
    (mseq : ℕ → ℕ)
    (hmesh : Tendsto (fun k => (mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k))
      atTop (nhds δ))
    (htemp_sched : Tendsto
      (fun k => ((mseq k : ℝ) ^ 2 * βseq k) / (Mseq k : ℝ))
      atTop (nhds 0))
    (hseq_collar_floor : ∀ᶠ k in atTop, ∀ s : ℕ,
      (s + 1) * Nat.ceil (d_blk / twoLoopLatticeSpacing N Λ_L (βseq k)) ≤ Mseq k →
      HasSpatialCollarConditionalVarianceFloor N
        (spIsoTorus (2 * Mseq k) (Ls_seq k)) (Mseq k)
        (s * Nat.ceil (d_blk / twoLoopLatticeSpacing N Λ_L (βseq k)))
        (Nat.ceil (d_blk / twoLoopLatticeSpacing N Λ_L (βseq k)))
        (βseq k) q₀)
    (hhalf_ratio : ∀ᶠ k in atTop,
      c_half *
        sliceConnectedCorrelator N (spIsoTorus (2 * Mseq k) (Ls_seq k)) (βseq k)
          (zeroSliceOctahedralScalarPlaquette 0) (mseq k / 2) ≤
      sliceConnectedCorrelator N (spIsoTorus (2 * Mseq k) (Ls_seq k)) (βseq k)
        (zeroSliceOctahedralScalarPlaquette 0) (mseq k))
    (rseq : ℕ → ι → ℕ)
    (hR_phys : ∃ R_phys : ℝ, 0 ≤ R_phys ∧ ∀ᶠ k in atTop, ∀ α : ι,
      (rseq k α : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) ≤ R_phys)
    (Fseq : ∀ k, ι → GaugeConfig N (spIsoTorus (2 * Mseq k) (Ls_seq k)) → ℝ)
    (hF : ∀ k α, IsMultiTimePosWindowObservable (rseq k α) (Fseq k α))
    (Zseq : ℕ → ι → ℝ)
    (hos_bd : ∃ B_os : ℝ, 0 ≤ B_os ∧ ∀ᶠ k in atTop, ∀ α : ι,
      (Zseq k α) ^ 2 *
        osCorrelator N (spIsoTorus (2 * Mseq k) (Ls_seq k)) (βseq k) (Fseq k α) 0 ≤ B_os)
    (huv_os : ∀ α : ι,
      Tendsto
        (fun k =>
          ((mseq k : ℝ) *
            Real.log (max 1 ((Zseq k α) ^ 2 *
              wilsonVariance N (spIsoTorus (2 * Mseq k) (Ls_seq k)) (βseq k) (Fseq k α)))) /
          (Mseq k : ℝ))
        atTop (nhds 0)) :
    let Lseq : ℕ → Fin 4 → ℕ := fun k => spIsoTorus (2 * Mseq k) (Ls_seq k)
    let aseq : ℕ → ℕ := fun k => min ((mseq k + 1) / 2) (Lseq k 0 - 1)
    let Fext : ∀ k, Option ι → GaugeConfig N (Lseq k) → ℝ := fun k o =>
      match o with
      | none => fun U => zeroSliceOctahedralScalarPlaquette (0 : Site4D (Lseq k))
          (timeShiftConfig ((aseq k : ℕ) : ZMod (Lseq k 0)) U)
      | some α => Fseq k α
    let Zext : ℕ → Option ι → ℝ := fun k o =>
      match o with
      | none => (Real.sqrt (osCorrelator N (Lseq k) (βseq k) (Fext k none) 0))⁻¹
      | some α => Zseq k α
    Fintype.card OctahedralGroup48 = 48 ∧
      (∀ k : ℕ, Function.Injective
        (MulAction.toPermHom OctahedralGroup48
          (Site4D (spIsoTorus (2 * Mseq k) (Ls_seq k))))) ∧
      (∀ (k : ℕ) (g h : OctahedralGroup48)
        (U : GaugeConfig N (spIsoTorus (2 * Mseq k) (Ls_seq k))),
        octahedralActConfig (g * h) U =
          octahedralActConfig h (octahedralActConfig g U)) ∧
      (∀ (k : ℕ) (g : OctahedralGroup48)
        (U : GaugeConfig N (spIsoTorus (2 * Mseq k) (Ls_seq k))),
        zeroSliceOctahedralScalarPlaquette (0 : Site4D (spIsoTorus (2 * Mseq k) (Ls_seq k)))
          (octahedralActConfig g U) =
          zeroSliceOctahedralScalarPlaquette 0 U ∧
        zeroSliceOctahedralScalarPlaquette (0 : Site4D (spIsoTorus (2 * Mseq k) (Ls_seq k)))
          (chargeConjConfig U) =
          zeroSliceOctahedralScalarPlaquette 0 U ∧
        chargeConjConfig (octahedralActConfig g U) =
          octahedralActConfig g (chargeConjConfig U)) ∧
      (∀ (k : ℕ) (G : GaugeConfig N (spIsoTorus (2 * Mseq k) (Ls_seq k)) → ℝ) (τ : ℕ),
        (∀ U, G (chargeConjConfig U) = -G U) →
          osCrossCorrelator N (spIsoTorus (2 * Mseq k) (Ls_seq k)) (βseq k)
            (zeroSliceOctahedralScalarPlaquette 0) G τ = 0) ∧
      (∀ (k : ℕ) (g : OctahedralGroup48)
        (x : Site4D (spIsoTorus (2 * Mseq k) (Ls_seq k))) (τ : ℕ),
        sliceConnectedCorrelator N (spIsoTorus (2 * Mseq k) (Ls_seq k)) (βseq k)
          (zeroSliceOctahedralScalarPlaquette (octahedralActSite g x)) τ =
        sliceConnectedCorrelator N (spIsoTorus (2 * Mseq k) (Ls_seq k)) (βseq k)
          (zeroSliceOctahedralScalarPlaquette x) τ) ∧
      c_half ≤ 1 ∧
      ∃ (φ : ℕ → ℕ) (Γ : Option ι → Option ι → ℕ → ℝ)
        (hΓ : IsJointMultiChannelOSGramFamily Γ)
        (hbd : ∀ o₁ o₂ : Option ι, ∃ B : ℝ, ∀ n : ℕ, |Γ o₁ o₂ n| ≤ B)
        (H_cont : ℝ → ℝ),
        StrictMono φ ∧
        (∀ (o₁ o₂ : Option ι) (n : ℕ),
          Tendsto
            (fun j =>
              (Zext (φ j) o₁ * Zext (φ j) o₂) *
                osCrossCorrelator N (Lseq (φ j)) (βseq (φ j))
                  (Fext (φ j) o₁) (Fext (φ j) o₂) (n * mseq (φ j)))
            atTop (nhds (Γ o₁ o₂ n))) ∧
        Γ none none 0 = 1 ∧
        osChannelClass hΓ none ≠ 0 ∧
        osQuotientNormSq hΓ (osChannelClass hΓ none) = 1 ∧
        0 < c_half ^ 2 ∧
        c_half ^ 2 ≤ osQuotientShiftOpNorm hΓ hbd 1 ∧
        osQuotientShiftOpNorm hΓ hbd 1 ≤ Real.exp (-δ * ((-Real.log q₀) / d_blk)) ∧
        Real.exp (-δ * ((-Real.log q₀) / d_blk)) < 1 ∧
        (∀ n : ℕ, osQuotientShiftOpNorm hΓ hbd n = (osQuotientShiftOpNorm hΓ hbd 1) ^ n) ∧
        (∀ (n : ℕ) (Ψ : OSQuotientSpace hΓ),
          osQuotientNormSq hΓ (osQuotientShift hΓ hbd n Ψ) ≤
            Real.exp (-2 * osQuotientSpectralGap hΓ hbd δ * ((n : ℝ) * δ)) *
              osQuotientNormSq hΓ Ψ) ∧
        Continuous H_cont ∧
        H_cont 0 = 1 ∧
        (∀ {s t : ℝ}, 0 ≤ s → s ≤ t →
          0 ≤ H_cont s - H_cont t ∧
            H_cont s - H_cont t ≤ ((2 * (-Real.log c_half)) / δ) * (t - s)) ∧
        (∀ T : ℝ, 0 ≤ T → ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
          ∀ t ∈ Set.Icc (0 : ℝ) T,
            |posTimeStepCorrelator N (Lseq (φ j)) (βseq (φ j))
              (zeroSliceOctahedralScalarPlaquette 0) (mseq (φ j))
              (twoLoopLatticeSpacing N Λ_L (βseq (φ j))) t - H_cont t| < ε) ∧
        (∀ n : ℕ, Γ none none n = H_cont ((n : ℝ) * δ)) ∧
        (∀ Δt : ℝ, 0 < Δt →
          IsStieltjesHankelPositiveCorrelator (fun n : ℕ => H_cont ((n : ℝ) * Δt)) ∧
            IsContinuumOSCorrelator (fun n : ℕ => H_cont ((n : ℝ) * Δt))) ∧
        (∀ t : ℝ, 0 ≤ t →
          0 < H_cont t ∧
            Real.exp (-((2 * (-Real.log c_half)) / δ) * t) ≤ H_cont t ∧
            H_cont t ≤ Real.exp (-((-Real.log q₀) / d_blk) * t)) ∧
        (∃ m_gap : ℝ,
          0 < (-Real.log q₀) / d_blk ∧
          (-Real.log q₀) / d_blk ≤ osQuotientSpectralGap hΓ hbd δ ∧
          osQuotientSpectralGap hΓ hbd δ ≤ m_gap ∧
          m_gap ≤ (2 * (-Real.log c_half)) / δ ∧
          Tendsto (continuumEffectiveMass δ (Γ none none)) atTop (nhds m_gap) ∧
          Tendsto (fun t : ℝ => (-Real.log (H_cont t)) / t) atTop (nhds m_gap) ∧
          ∀ Δt : ℝ, 0 < Δt →
            Tendsto (continuumEffectiveMass Δt (fun n : ℕ => H_cont ((n : ℝ) * Δt)))
              atTop (nhds m_gap)) := by
  have hN1 : 1 ≤ N := by omega
  rcases tendsto_ceil_div_twoLoopLatticeSpacing_mul hN1 hΛ hd βseq hβ_top with ⟨hℓ2_ev, _⟩
  have hseq_spatial : ∀ᶠ k in atTop, ∀ s : ℕ,
      (s + 1) * Nat.ceil (d_blk / twoLoopLatticeSpacing N Λ_L (βseq k)) ≤ Mseq k →
      HasSpatialBoundarySliceCovarianceDecay N
        (spIsoTorus (2 * Mseq k) (Ls_seq k)) (Mseq k)
        (s * Nat.ceil (d_blk / twoLoopLatticeSpacing N Λ_L (βseq k)))
        ((s + 1) * Nat.ceil (d_blk / twoLoopLatticeSpacing N Λ_L (βseq k)))
        (βseq k) q₀ := by
    filter_upwards [hseq_collar_floor, hℓ2_ev] with k hfl hkℓ2 s hs
    set ℓ : ℕ := Nat.ceil (d_blk / twoLoopLatticeSpacing N Λ_L (βseq k))
    have hadd : s * ℓ + ℓ = (s + 1) * ℓ := (Nat.succ_mul s ℓ).symm
    have hle : s * ℓ + ℓ ≤ Mseq k := by omega
    rw [← hadd]
    exact (hasSpatialBoundarySliceCovarianceDecay_iff_spatialCollarVarianceFloor
      (L := spIsoTorus (2 * Mseq k) (Ls_seq k)) rfl hkℓ2 hle (βseq k) q₀).mpr (hfl s hs)
  have hbase :=
    exists_subseq_spIso_octahedralCertified_osQuotient_and_continuousTime_massGap_of_spatialBoundarySlices
      hN hΛ hδ hd hq_pos hq_lt1 hc_pos Mseq Ls_seq hLs3 βseq hβ_top
      hphys_time hphys_space mseq hmesh htemp_sched hseq_spatial hhalf_ratio
      rseq hR_phys Fseq hF Zseq hos_bd huv_os
  refine ⟨card_octahedralGroup48,
    fun k => octahedralToPermHom_injective (hLs3 k),
    fun _ g h U => octahedralActConfig_mul g h U,
    fun k g U => ⟨hbase.2.2.1 k g U,
      zeroSliceOctahedralScalarPlaquette_chargeConjConfig 0 U,
      chargeConjConfig_octahedralActConfig g U⟩,
    fun k G τ hGC =>
      (osCrossCorrelator_eq_zero_of_chargeConj_even_odd (βseq k)
        (zeroSliceOctahedralScalarPlaquette_chargeConjConfig 0) hGC τ).2,
    hbase.2.2.2.1, hbase.2.2.2.2⟩

/-! ## Section 12: Volume-Uniform Single-Block Clover Contraction, 96-Element `O_h × ℤ_2^{(C)}`
Direct Product (`C = +1` Kernel Analysis), and Half-Interval Log-Step-Ratio Sum Formulation -/

/-- **Pointwise Single-Link `SU(N)` Haar Variance Floor for `zeroSliceOctahedralScalarPlaquette`**:
For `x : Site4D L` (`2 ≤ L 0`, `∀ i : Fin 3, 3 ≤ L i.succ`), resampling the single spatial link
`e₁ = plaquetteBoundaryLinks (zeroSliceCloverPlaquette x ((0, 1), false, false)) 1` on slice
`x_0 = 0` yields `linkHaarVariance e₁ (zeroSliceOctahedralScalarPlaquette x) U ≥ (1 / 144) * haarTraceVariance N`
uniformly across all configurations `U` and all 4D torus sizes `L`. -/
theorem linkHaarVariance_zeroSliceOctahedralScalarPlaquette_ge
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hL0 : 2 ≤ L 0) (hLs : ∀ i : Fin 3, 3 ≤ L i.succ)
    (x : Site4D L) (U : GaugeConfig N L) :
    (1 / 144 : ℝ) * haarTraceVariance N ≤
      linkHaarVariance
        (plaquetteBoundaryLinks
          (zeroSliceCloverPlaquette x (⟨(0, 1), by decide⟩, false, false)) 1)
        (zeroSliceOctahedralScalarPlaquette x) U := by
  have hL : ∀ μ : Fin 4, 2 ≤ L μ := by
    intro μ; refine Fin.cases hL0 (fun i => le_trans (by decide : 2 ≤ 3) (hLs i)) μ
  let c0 : CloverIdx := (⟨(0, 1), by decide⟩, false, false)
  let p₀ : Plaquette4D L := zeroSliceCloverPlaquette x c0
  let e₁ : Link4D L := plaquetteBoundaryLinks p₀ 1
  let P : GaugeConfig N L → ℝ := zeroSliceOctahedralScalarPlaquette x
  have hz_add1_ne : ∀ (i : Fin 3) (z : ZMod (L i.succ)), z + 1 ≠ z := by
    intro i z hc
    have h10 : (1 : ZMod (L i.succ)) = 0 := by
      have := congrArg (· - z) hc; ring_nf at this; exact this
    have hv := congrArg ZMod.val h10
    have hLi := hLs i
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hv
    omega
  have hz_sub1_ne_add1 : ∀ (i : Fin 3) (z : ZMod (L i.succ)), z - 1 ≠ z + 1 := by
    intro i z hc
    have h20 : (2 : ZMod (L i.succ)) = 0 := by
      have := congrArg (fun w => (z + 1) - w) hc
      have h1 : (z + 1) - (z - 1) = (2 : ZMod (L i.succ)) := by ring
      have h2 : (z + 1) - (z + 1) = (0 : ZMod (L i.succ)) := by ring
      rw [h1, h2] at this
      exact this
    have hv := congrArg ZMod.val h20
    have hLi := hLs i
    have hv2 : ((2 : ℕ) : ZMod (L i.succ)).val = 2 := ZMod.val_natCast_of_lt (by omega)
    rw [ZMod.val_zero] at hv
    exact absurd (hv2.symm.trans hv) (by omega)
  have hnot_mem_other : ∀ c : CloverIdx, c ≠ c0 →
      e₁ ∉ boundaryFinset (zeroSliceCloverPlaquette x c) := by
    rintro ⟨⟨⟨a, b⟩, hab⟩, b₁, b₂⟩ hne hmem
    rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
    have he₁_def : e₁ = (shiftSite (Function.update x 0 0) 1, (2 : Fin 4)) := rfl
    rw [he₁_def] at hj
    fin_cases a <;> fin_cases b
    · exact absurd hab (by decide)
    · fin_cases j
      · have hd := congrArg Prod.snd hj
        dsimp [plaquetteBoundaryLinks, zeroSliceCloverPlaquette] at hd
        exact absurd hd (by decide)
      · have hs1 := congrArg (fun e : Link4D L => e.1 ((0 : Fin 3).succ)) hj
        have hs2 := congrArg (fun e : Link4D L => e.1 ((1 : Fin 3).succ)) hj
        dsimp [plaquetteBoundaryLinks, zeroSliceCloverPlaquette, shiftSite, unshiftSiteIf] at hs1 hs2
        cases hb1 : b₁
        · cases hb2 : b₂
          · exact hne (by subst hb1 hb2; rfl)
          · subst hb1 hb2
            simp only [↓reduceIte, Bool.false_eq_true, Function.update_self,
              Function.update_of_ne (by decide : (2 : Fin 4) ≠ 1)] at hs2
            have hs2' : (Function.update x 0 0) ((1 : Fin 3).succ) - 1 =
                (Function.update x 0 0) ((1 : Fin 3).succ) := hs2
            exact hz_add1_ne 1 ((Function.update x 0 0) ((1 : Fin 3).succ) - 1) (by
              calc ((Function.update x 0 0) ((1 : Fin 3).succ) - 1) + 1
                  = (Function.update x 0 0) ((1 : Fin 3).succ) := by ring
                _ = (Function.update x 0 0) ((1 : Fin 3).succ) - 1 := hs2'.symm)
        · subst hb1
          cases hb2 : b₂ <;>
            { subst hb2
              simp only [↓reduceIte, Bool.false_eq_true, Function.update_self,
                Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2)] at hs1
              have hsub : ((Function.update x 0 0) 1 - 1) + 1 = (Function.update x 0 0) 1 := by ring
              rw [hsub] at hs1
              exact hz_add1_ne 0 ((Function.update x 0 0) 1) hs1.symm }
      · have hd := congrArg Prod.snd hj
        dsimp [plaquetteBoundaryLinks, zeroSliceCloverPlaquette] at hd
        exact absurd hd (by decide)
      · have hs1 := congrArg (fun e : Link4D L => e.1 ((0 : Fin 3).succ)) hj
        dsimp [plaquetteBoundaryLinks, zeroSliceCloverPlaquette, shiftSite, unshiftSiteIf] at hs1
        cases hb1 : b₁ <;> cases hb2 : b₂ <;>
          { subst hb1 hb2
            simp only [↓reduceIte, Bool.false_eq_true, Function.update_self,
              Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2)] at hs1
            first
            | exact hz_add1_ne 0 ((Function.update x 0 0) 1) hs1.symm
            | exact hz_sub1_ne_add1 0 ((Function.update x 0 0) 1) hs1 }
    · fin_cases j <;>
        { have hd := congrArg Prod.snd hj
          dsimp [plaquetteBoundaryLinks, zeroSliceCloverPlaquette] at hd
          exact absurd hd (by decide) }
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)
    · fin_cases j <;>
        { have hs1 := congrArg (fun e : Link4D L => e.1 ((0 : Fin 3).succ)) hj
          dsimp [plaquetteBoundaryLinks, zeroSliceCloverPlaquette, shiftSite, unshiftSiteIf] at hs1
          cases hb1 : b₁ <;> cases hb2 : b₂ <;>
            { subst hb1 hb2
              simp only [↓reduceIte, Bool.false_eq_true, Function.update_self,
                Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2),
                Function.update_of_ne (by decide : (1 : Fin 4) ≠ 3)] at hs1
              exact hz_add1_ne 0 ((Function.update x 0 0) 1) hs1.symm } }
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)
  have hinj := plaquetteBoundaryLinks_injective hL p₀
  have hne0 : plaquetteBoundaryLinks p₀ 0 ≠ e₁ := fun h =>
    absurd (hinj h) (show (0 : Fin 4) ≠ 1 by decide)
  have hne2 : plaquetteBoundaryLinks p₀ 2 ≠ e₁ := fun h =>
    absurd (hinj h) (show (2 : Fin 4) ≠ 1 by decide)
  have hne3 : plaquetteBoundaryLinks p₀ 3 ≠ e₁ := fun h =>
    absurd (hinj h) (show (3 : Fin 4) ≠ 1 by decide)
  let W : SUN N :=
    (U (plaquetteBoundaryLinks p₀ 2))⁻¹ *
      (U (plaquetteBoundaryLinks p₀ 3))⁻¹ *
      U (plaquetteBoundaryLinks p₀ 0)
  let c_rest : ℝ :=
    (∑ c ∈ (Finset.univ : Finset CloverIdx).erase c0,
      (plaquetteHolonomy U (zeroSliceCloverPlaquette x c)).1.trace.re) / (12 * (N : ℝ))
  have hPU_eq : ∀ V : SUN N,
      P (Function.update U e₁ V) =
        c_rest + (1 / 12 : ℝ) * ((V * W).1.trace.re / (N : ℝ)) := by
    intro V
    dsimp only [P, zeroSliceOctahedralScalarPlaquette, c_rest]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c0)]
    have hother_eq :
        (∑ c ∈ (Finset.univ : Finset CloverIdx).erase c0,
          (plaquetteHolonomy (Function.update U e₁ V)
            (zeroSliceCloverPlaquette x c)).1.trace.re) =
        ∑ c ∈ (Finset.univ : Finset CloverIdx).erase c0,
          (plaquetteHolonomy U (zeroSliceCloverPlaquette x c)).1.trace.re := by
      refine Finset.sum_congr rfl fun c hc => ?_
      rw [plaquetteHolonomy_update_of_not_mem_boundaryFinset
        (hnot_mem_other c (Finset.ne_of_mem_erase hc))]
    rw [hother_eq]
    have hhol12 :
        (plaquetteHolonomy (Function.update U e₁ V) p₀).1.trace = (V * W).1.trace := by
      have hmul : plaquetteHolonomy (Function.update U e₁ V) p₀ =
          U (plaquetteBoundaryLinks p₀ 0) * V *
            (U (plaquetteBoundaryLinks p₀ 2))⁻¹ *
            (U (plaquetteBoundaryLinks p₀ 3))⁻¹ := by
        change Function.update U e₁ V (plaquetteBoundaryLinks p₀ 0) *
            Function.update U e₁ V e₁ *
            (Function.update U e₁ V (plaquetteBoundaryLinks p₀ 2))⁻¹ *
            (Function.update U e₁ V (plaquetteBoundaryLinks p₀ 3))⁻¹ = _
        rw [Function.update_of_ne hne0, Function.update_self,
          Function.update_of_ne hne2, Function.update_of_ne hne3]
      rw [hmul]
      change ((U (plaquetteBoundaryLinks p₀ 0)).1 * V.1 *
          ((U (plaquetteBoundaryLinks p₀ 2))⁻¹).1 *
          ((U (plaquetteBoundaryLinks p₀ 3))⁻¹).1).trace =
        (V.1 * (((U (plaquetteBoundaryLinks p₀ 2))⁻¹).1 *
          ((U (plaquetteBoundaryLinks p₀ 3))⁻¹).1 *
          (U (plaquetteBoundaryLinks p₀ 0)).1)).trace
      have hassoc :
          (U (plaquetteBoundaryLinks p₀ 0)).1 * V.1 *
            ((U (plaquetteBoundaryLinks p₀ 2))⁻¹).1 *
            ((U (plaquetteBoundaryLinks p₀ 3))⁻¹).1 =
          (U (plaquetteBoundaryLinks p₀ 0)).1 *
            (V.1 * (((U (plaquetteBoundaryLinks p₀ 2))⁻¹).1 *
              ((U (plaquetteBoundaryLinks p₀ 3))⁻¹).1)) := by
        simp only [Matrix.mul_assoc]
      rw [hassoc, Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    change ((plaquetteHolonomy (Function.update U e₁ V) p₀).1.trace.re + _) / (12 * (N : ℝ)) = _
    rw [hhol12]
    ring
  calc
    (1 / 144 : ℝ) * haarTraceVariance N
        ≤ (1 / 144 : ℝ) *
            ∫ V : SUN N,
              ((V * W).1.trace.re / (N : ℝ) - 12 * (linkHaarMean e₁ P U - c_rest)) ^ 2
              ∂(sunHaar N) :=
          mul_le_mul_of_nonneg_left
            (haarTraceVariance_le_mul_right_sq_oct W (12 * (linkHaarMean e₁ P U - c_rest)))
            (by positivity)
    _ = ∫ V : SUN N,
          (1 / 144 : ℝ) *
            ((V * W).1.trace.re / (N : ℝ) - 12 * (linkHaarMean e₁ P U - c_rest)) ^ 2
          ∂(sunHaar N) := (integral_const_mul _ _).symm
    _ = linkHaarVariance e₁ P U := by
          unfold linkHaarVariance
          refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
          dsimp only
          rw [hPU_eq V]
          ring

/-- **4D-Volume-Uniform Single-Block Variance Contraction of `zeroSliceOctahedralScalarPlaquette`
(`1 ≤ ℓ ≤ M`, `β ≥ 0`)**:
Applies `exp_neg_twelve_mul_linkHaarVariance_le_blockFoldedTransfer_fluct` to eliminate the
full-slice Doeblin spatial-volume loss `exp(-12 β L_1 L_2 L_3)` for the `O_h` clover observable:
`Var_β(blockFoldedTransfer M 0 β ℓ P) ≤ (1 - (1 / 144) e^{-12 β} haarTraceVariance N) Var_β(P)`
across **all** spatial torus extents `L_1, L_2, L_3 ≥ 3` and temporal half-extents `M ≥ ℓ ≥ 1`
(note that extending this fixed-`β` single-observable contraction to arbitrary delocalized two-slice
gauge-invariant collar observables and to uniform `q₀ < 1` as `β → ∞` remains open). -/
theorem wilsonVariance_blockFoldedTransfer_octahedralPlaquette_le_volumeUniform
    {N : ℕ} (hN : 2 ≤ N) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M ℓ : ℕ} (heven : L 0 = 2 * M) (hℓ : 1 ≤ ℓ) (hℓM : ℓ ≤ M)
    (hLs : ∀ i : Fin 3, 3 ≤ L i.succ) {β : ℝ} (hβ : 0 ≤ β) (x : Site4D L) :
    0 < (1 / 144 : ℝ) * Real.exp (-12 * β) * haarTraceVariance N ∧
      1 - (1 / 144 : ℝ) * Real.exp (-12 * β) * haarTraceVariance N < 1 ∧
      wilsonVariance N L β
          (blockFoldedTransfer M 0 β ℓ (zeroSliceOctahedralScalarPlaquette x)) ≤
        (1 - (1 / 144 : ℝ) * Real.exp (-12 * β) * haarTraceVariance N) *
          wilsonVariance N L β (zeroSliceOctahedralScalarPlaquette x) := by
  have hN1 : 1 ≤ N := by omega
  have hL0 : 2 ≤ L 0 := by omega
  let P : GaugeConfig N L → ℝ := zeroSliceOctahedralScalarPlaquette x
  have hP_cont : Continuous P := continuous_zeroSliceOctahedralScalarPlaquette x
  have hP_zero : IsZeroSliceSpatialObservable P :=
    isZeroSliceSpatialObservable_zeroSliceOctahedralScalarPlaquette x
  have hP_supp0 : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink M 0 e → U₁ e = U₂ e) → P U₁ = P U₂ :=
    fun U₁ U₂ heq => hP_zero U₁ U₂ fun ⟨y, μ⟩ hμ hy0 =>
      heq (y, μ) ((isPastFoldedLink_zero_iff heven (y, μ)).mpr ⟨hμ, hy0⟩)
  let c0 : CloverIdx := (⟨(0, 1), by decide⟩, false, false)
  let e₁ : Link4D L := plaquetteBoundaryLinks (zeroSliceCloverPlaquette x c0) 1
  have he₁_def : e₁ = (shiftSite (Function.update x 0 0) 1, (2 : Fin 4)) := rfl
  have he₁_past0 : IsPastFoldedLink M 0 e₁ := by
    rw [isPastFoldedLink_zero_iff heven, he₁_def]
    exact ⟨show (2 : Fin 4) ≠ 0 by decide, by simp [shiftSite]⟩
  have he₁_pastm : IsPastFoldedLink M (0 + ℓ - 1) e₁ :=
    IsPastFoldedLink.mono (Nat.zero_le _) he₁_past0
  have hfluct_ge :
      (1 / 144 : ℝ) * Real.exp (-12 * β) * haarTraceVariance N ≤
        wilsonExpectation N L β (fun U => (P U - blockFoldedTransfer M 0 β ℓ P U) ^ 2) := by
    have hhaar_ge : (1 / 144 : ℝ) * haarTraceVariance N ≤
        wilsonExpectation N L β (linkHaarVariance e₁ P) := by
      have hconst := (wilsonExpectation_const (N := N) (L := L) β
        ((1 / 144 : ℝ) * haarTraceVariance N)).symm
      rw [hconst]
      unfold wilsonExpectation
      refine div_le_div_of_nonneg_right ?_ (le_of_lt (partitionFunction_pos N L β))
      exact integral_mono
        ((continuous_const.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        (((continuous_linkHaarVariance e₁ hP_cont).mul
          (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        fun U => mul_le_mul_of_nonneg_right
          (linkHaarVariance_zeroSliceOctahedralScalarPlaquette_ge hL0 hLs x U)
          (le_of_lt (boltzmannWeight_pos β U))
    have h1 := exp_neg_twelve_mul_linkHaarVariance_le_blockFoldedTransfer_fluct
      hN1 heven hℓ (by omega : 0 + ℓ ≤ M) hβ he₁_pastm hP_cont hP_supp0
    have h2 : (1 / 144 : ℝ) * Real.exp (-12 * β) * haarTraceVariance N ≤
        Real.exp (-12 * β) * wilsonExpectation N L β (linkHaarVariance e₁ P) := by
      calc
        (1 / 144 : ℝ) * Real.exp (-12 * β) * haarTraceVariance N
            = Real.exp (-12 * β) * ((1 / 144 : ℝ) * haarTraceVariance N) := by ring
        _ ≤ Real.exp (-12 * β) * wilsonExpectation N L β (linkHaarVariance e₁ P) :=
              mul_le_mul_of_nonneg_left hhaar_ge (le_of_lt (Real.exp_pos _))
    exact le_trans h2 h1
  have hVP_eq : wilsonVariance N L β P = sliceConnectedCorrelator N L β P 0 := by
    unfold wilsonVariance sliceConnectedCorrelator
    have hcast : ((0 : ℕ) : ZMod (L 0)) = 0 := Nat.cast_zero
    simp_rw [hcast, timeShiftConfig_zero, sq]
  have hVP_le1 : wilsonVariance N L β P ≤ 1 := by
    rw [hVP_eq]
    exact (zeroSliceOctahedralScalarPlaquette_correlator_zero_ge_volumeUniform
      hN hL0 hLs hβ x).2
  set c_fl : ℝ := (1 / 144 : ℝ) * Real.exp (-12 * β) * haarTraceVariance N
  have hc_pos : 0 < c_fl :=
    mul_pos (by positivity) (haarTraceVariance_pos hN)
  have hfluct_var :
      c_fl * wilsonVariance N L β P ≤
        wilsonExpectation N L β (fun U => (P U - blockFoldedTransfer M 0 β ℓ P U) ^ 2) := by
    calc
      c_fl * wilsonVariance N L β P ≤ c_fl * 1 :=
        mul_le_mul_of_nonneg_left hVP_le1 (le_of_lt hc_pos)
      _ = c_fl := mul_one _
      _ ≤ wilsonExpectation N L β (fun U => (P U - blockFoldedTransfer M 0 β ℓ P U) ^ 2) :=
        hfluct_ge
  have hcollapse : blockFoldedTransfer M 0 β ℓ P = foldedTransfer M (ℓ - 1) β P := by
    simpa only [zero_add] using
      blockFoldedTransfer_eq_foldedTransfer_last heven hℓ (by omega : 0 + ℓ ≤ M) β hP_cont hP_supp0
  have hP_suppm : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink M (ℓ - 1) e → U₁ e = U₂ e) → P U₁ = P U₂ :=
    fun _ _ heq => hP_supp0 _ _ fun e he => heq e (IsPastFoldedLink.mono (Nat.zero_le _) he)
  have hpyth : wilsonExpectation N L β (fun U => (P U - blockFoldedTransfer M 0 β ℓ P U) ^ 2) +
      wilsonVariance N L β (blockFoldedTransfer M 0 β ℓ P) =
    wilsonVariance N L β P := by
    rw [hcollapse]
    exact wilsonVariance_foldedTransfer_pythagoras heven (by omega : ℓ - 1 < M) β hP_cont hP_suppm
  refine ⟨hc_pos, by linarith, ?_⟩
  linarith

/-- **96-Element Direct-Product `O_h × ℤ_2^{(C)}` Group (`OctahedralChargeGroup96`)**:
Combines the 48-element spatial octahedral semidirect product `OctahedralGroup48 ≅ S₃ ⋊ (ℤ/2ℤ)³`
with the commuting 2-element charge-conjugation involution `ℤ_2^{(C)}`. -/
@[ext]
structure OctahedralChargeGroup96 where
  oct : OctahedralGroup48
  charge : Bool

def octahedralChargeGroup96EquivProd :
    OctahedralChargeGroup96 ≃ OctahedralGroup48 × Bool where
  toFun g := (g.oct, g.charge)
  invFun p := ⟨p.1, p.2⟩
  left_inv g := by cases g; rfl
  right_inv p := by cases p; rfl

instance instFintypeOctahedralChargeGroup96 : Fintype OctahedralChargeGroup96 :=
  Fintype.ofEquiv (OctahedralGroup48 × Bool) octahedralChargeGroup96EquivProd.symm

theorem card_octahedralChargeGroup96 : Fintype.card OctahedralChargeGroup96 = 96 := by
  rw [Fintype.card_congr octahedralChargeGroup96EquivProd, Fintype.card_prod,
    card_octahedralGroup48, Fintype.card_bool]

instance instGroupOctahedralChargeGroup96 : Group OctahedralChargeGroup96 where
  mul a b := ⟨a.oct * b.oct, xor a.charge b.charge⟩
  one := ⟨1, false⟩
  inv a := ⟨a.oct⁻¹, a.charge⟩
  mul_assoc a b c := OctahedralChargeGroup96.ext (mul_assoc a.oct b.oct c.oct)
    (Bool.bne_assoc a.charge b.charge c.charge)
  one_mul a := OctahedralChargeGroup96.ext (one_mul a.oct) (Bool.false_bne a.charge)
  mul_one a := OctahedralChargeGroup96.ext (mul_one a.oct) (Bool.bne_false a.charge)
  inv_mul_cancel a := by
    rcases a with ⟨ao, false | true⟩
    · exact OctahedralChargeGroup96.ext (inv_mul_cancel ao) rfl
    · exact OctahedralChargeGroup96.ext (inv_mul_cancel ao) rfl

/-- Contravariant configuration action of the 96-element direct product `O_h × ℤ_2^{(C)}`. -/
noncomputable def octahedralChargeActConfig {N L₀ L_s : ℕ}
    (gc : OctahedralChargeGroup96)
    (U : GaugeConfig N (spIsoTorus L₀ L_s)) : GaugeConfig N (spIsoTorus L₀ L_s) :=
  if gc.charge then chargeConjConfig (octahedralActConfig gc.oct U)
  else octahedralActConfig gc.oct U

theorem octahedralChargeActConfig_one {N L₀ L_s : ℕ}
    [NeZero L₀] [NeZero L_s]
    (U : GaugeConfig N (spIsoTorus L₀ L_s)) :
    octahedralChargeActConfig (1 : OctahedralChargeGroup96) U = U := by
  change (if false then _ else octahedralActConfig (1 : OctahedralGroup48) U) = U
  simp [octahedralActConfig_one]

theorem octahedralChargeActConfig_mul {N L₀ L_s : ℕ}
    [NeZero L₀] [NeZero L_s]
    (a b : OctahedralChargeGroup96)
    (U : GaugeConfig N (spIsoTorus L₀ L_s)) :
    octahedralChargeActConfig (a * b) U =
      octahedralChargeActConfig b (octahedralChargeActConfig a U) := by
  change (if xor a.charge b.charge then chargeConjConfig (octahedralActConfig (a.oct * b.oct) U)
    else octahedralActConfig (a.oct * b.oct) U) = _
  unfold octahedralChargeActConfig
  cases ha : a.charge <;> cases hb : b.charge
  · simp [octahedralActConfig_mul]
  · simp [octahedralActConfig_mul]
  · simp [octahedralActConfig_mul, chargeConjConfig_octahedralActConfig]
  · simp [octahedralActConfig_mul, chargeConjConfig_octahedralActConfig,
      chargeConjConfig_involutive]

theorem zeroSliceOctahedralScalarPlaquette_octahedralChargeActConfig
    {N L₀ L_s : ℕ} [NeZero L₀] [NeZero L_s]
    (gc : OctahedralChargeGroup96)
    (U : GaugeConfig N (spIsoTorus L₀ L_s)) :
    zeroSliceOctahedralScalarPlaquette (0 : Site4D (spIsoTorus L₀ L_s))
        (octahedralChargeActConfig gc U) =
      zeroSliceOctahedralScalarPlaquette 0 U := by
  unfold octahedralChargeActConfig
  cases gc.charge
  · simp [(zeroSliceOctahedralScalarPlaquette_octahedralAct gc.oct 0 U 0 0).2.1]
  · simp [zeroSliceOctahedralScalarPlaquette_chargeConjConfig,
      (zeroSliceOctahedralScalarPlaquette_octahedralAct gc.oct 0 U 0 0).2.1]

/-- The pure charge-conjugation generator `(1, true)` of order `2` inside `OctahedralChargeGroup96`. -/
def chargeConjElem96 : OctahedralChargeGroup96 := ⟨1, true⟩

/-- **Explicit Kernel vs. Configuration Action of `ℤ_2^{(C)}` Inside `OctahedralChargeGroup96`**:
`chargeConjElem96 ≠ 1` has order `2` (`chargeConjElem96 * chargeConjElem96 = 1`) and acts
non-trivially on raw `SU(N)` link configurations `GaugeConfig N (spIsoTorus L₀ L_s)` (`N ≥ 2`),
yet lies in the kernel of the induced action on **every** `C = +1` observable `F` (so faithfulness
of the 48-element spatial `OctahedralGroup48` site action does **not** extend to a faithful action
of the 96-element direct product `O_h × ℤ_2^{(C)}` on the `C = +1` observable sector). -/
theorem octahedralChargeActConfig_chargeConj_kernel_on_C_even
    {N L₀ L_s : ℕ} [NeZero L₀] [NeZero L_s] (hN : 2 ≤ N) :
    chargeConjElem96 ≠ (1 : OctahedralChargeGroup96) ∧
      chargeConjElem96 * chargeConjElem96 = 1 ∧
      (∃ U : GaugeConfig N (spIsoTorus L₀ L_s),
        octahedralChargeActConfig chargeConjElem96 U ≠ U) ∧
      ∀ (F : GaugeConfig N (spIsoTorus L₀ L_s) → ℝ),
        (∀ U, F (chargeConjConfig U) = F U) →
        ∀ U, F (octahedralChargeActConfig chargeConjElem96 U) = F U := by
  have hne : chargeConjElem96 ≠ (1 : OctahedralChargeGroup96) := fun h =>
    Bool.noConfusion (congrArg OctahedralChargeGroup96.charge h)
  have hsq : chargeConjElem96 * chargeConjElem96 = 1 :=
    OctahedralChargeGroup96.ext (one_mul 1) rfl
  let k0 : Fin N := ⟨0, by omega⟩
  let k1 : Fin N := ⟨1, by omega⟩
  have hk10 : k1 ≠ k0 := fun h => by
    have hv := congrArg Fin.val h; dsimp [k0, k1] at hv; omega
  let d : Fin N → ℂ := fun k =>
    if k = k0 then Complex.I else if k = k1 then -Complex.I else 1
  have hd_unit : Matrix.diagonal d ∈ Matrix.unitaryGroup (Fin N) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    have hprod1 : (fun i : Fin N => d i * (star d) i) = fun _ => (1 : ℂ) := by
      funext i
      dsimp only [d, Pi.star_apply]
      by_cases h0 : i = k0
      · subst h0; simp
      · by_cases h1 : i = k1
        · subst h1; simp [hk10]
        · simp [h0, h1]
    rw [hprod1, Matrix.diagonal_one]
  have hd_det : (Matrix.diagonal d).det = 1 := by
    rw [Matrix.det_diagonal]
    rw [← Finset.mul_prod_erase Finset.univ d (Finset.mem_univ k0)]
    have hk1_mem : k1 ∈ (Finset.univ : Finset (Fin N)).erase k0 :=
      Finset.mem_erase.mpr ⟨hk10, Finset.mem_univ k1⟩
    rw [← Finset.mul_prod_erase _ d hk1_mem]
    have hrest : ∏ x ∈ ((Finset.univ : Finset (Fin N)).erase k0).erase k1, d x = 1 := by
      refine Finset.prod_eq_one fun x hx => ?_
      have hx1 : x ≠ k1 := (Finset.mem_erase.mp hx).1
      have hx0 : x ≠ k0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      simp [d, hx0, hx1]
    rw [hrest, mul_one]
    simp [d, hk10]
  let W₀ : SUN N := ⟨Matrix.diagonal d, Matrix.mem_specialUnitaryGroup_iff.mpr ⟨hd_unit, hd_det⟩⟩
  let U₀ : GaugeConfig N (spIsoTorus L₀ L_s) := fun _ => W₀
  have hU₀_ne : octahedralChargeActConfig chargeConjElem96 U₀ ≠ U₀ := by
    intro hc
    have heval := congrFun hc ((0 : Site4D (spIsoTorus L₀ L_s)), (0 : Fin 4))
    unfold octahedralChargeActConfig chargeConjElem96 at heval
    simp only [↓reduceIte, octahedralActConfig_one] at heval
    have hmat := congrArg (fun M : SUN N => M.1 k0 k0) heval
    change star (W₀.1 k0 k0) = W₀.1 k0 k0 at hmat
    have hW00 : W₀.1 k0 k0 = Complex.I := by simp [W₀, d]
    rw [hW00, Complex.star_def, Complex.conj_I] at hmat
    have him := congrArg Complex.im hmat
    norm_num at him
  refine ⟨hne, hsq, ⟨U₀, hU₀_ne⟩, fun F hFC U => ?_⟩
  unfold octahedralChargeActConfig chargeConjElem96
  simp only [↓reduceIte, octahedralActConfig_one, hFC U]

/-- **Half-Interval Telescopic Logarithmic Step-Ratio Sum (`[m / 2, m]`)**:
Sums the single-step logarithmic effective masses `log (C (m / 2 + d) / C (m / 2 + d + 1))`
across the positive-time half-interval `d ∈ {0, ..., m - m / 2 - 1}`. -/
noncomputable def halfIntervalLogStepSum (C : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ d ∈ Finset.range (m - m / 2), Real.log (C (m / 2 + d) / C (m / 2 + d + 1))

theorem telescoping_sum_log_div_eq (C : ℕ → ℝ) (a K : ℕ)
    (hpos : ∀ d ≤ K, 0 < C (a + d)) :
    (∑ d ∈ Finset.range K, Real.log (C (a + d) / C (a + d + 1))) =
      Real.log (C a / C (a + K)) := by
  induction K with
  | zero =>
      simp [div_self (ne_of_gt (by simpa using hpos 0 le_rfl))]
  | succ K ih =>
      rw [Finset.sum_range_succ, ih (fun d hd => hpos d (Nat.le_succ_of_le hd))]
      have h0 : 0 < C a := by simpa using hpos 0 (Nat.zero_le _)
      have hK : 0 < C (a + K) := hpos K (Nat.le_succ K)
      have hK1 : 0 < C (a + (K + 1)) := hpos (K + 1) le_rfl
      have hEq1 : a + K + 1 = a + (K + 1) := by omega
      rw [hEq1, ← Real.log_mul (ne_of_gt (div_pos h0 hK)) (ne_of_gt (div_pos hK hK1))]
      congr 1
      field_simp [ne_of_gt hK, ne_of_gt hK1]

theorem halfIntervalLogStepSum_eq_log_div (C : ℕ → ℝ) (m : ℕ)
    (hpos : ∀ d ≤ m - m / 2, 0 < C (m / 2 + d)) :
    halfIntervalLogStepSum C m = Real.log (C (m / 2) / C m) := by
  unfold halfIntervalLogStepSum
  rw [telescoping_sum_log_div_eq C (m / 2) (m - m / 2) hpos]
  have hm_eq : m / 2 + (m - m / 2) = m := by omega
  rw [hm_eq]

/-- **Exact Equivalence Between Uniform Half-Interval Log-Step-Ratio Sum Upper Bound `B_half` and
Positive-Time Half-Interval Lower Ratio `exp(-B_half) * C(m / 2) ≤ C(m)`**: -/
theorem halfIntervalLogStepSum_le_iff_exp_neg_mul_le (C : ℕ → ℝ) (m : ℕ)
    (hpos : ∀ d ≤ m - m / 2, 0 < C (m / 2 + d)) (B_half : ℝ) :
    halfIntervalLogStepSum C m ≤ B_half ↔
      Real.exp (-B_half) * C (m / 2) ≤ C m := by
  rw [halfIntervalLogStepSum_eq_log_div C m hpos]
  have h0 : 0 < C (m / 2) := by simpa using hpos 0 (Nat.zero_le _)
  have hm : 0 < C m := by
    have h1 := hpos (m - m / 2) le_rfl
    have hm_eq : m / 2 + (m - m / 2) = m := by omega
    rwa [hm_eq] at h1
  constructor
  · intro hle
    have hexp_le : C (m / 2) / C m ≤ Real.exp B_half := by
      rw [← Real.exp_log (div_pos h0 hm)]
      exact Real.exp_le_exp.mpr hle
    have hmul1 : C (m / 2) ≤ Real.exp B_half * C m :=
      (div_le_iff₀ hm).mp hexp_le
    calc
      Real.exp (-B_half) * C (m / 2)
          ≤ Real.exp (-B_half) * (Real.exp B_half * C m) :=
            mul_le_mul_of_nonneg_left hmul1 (le_of_lt (Real.exp_pos _))
      _ = (Real.exp (-B_half) * Real.exp B_half) * C m := by ring
      _ = C m := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  · intro hle
    have hmul1 : C (m / 2) ≤ Real.exp B_half * C m := by
      calc
        C (m / 2) = (Real.exp B_half * Real.exp (-B_half)) * C (m / 2) := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
        _ = Real.exp B_half * (Real.exp (-B_half) * C (m / 2)) := by ring
        _ ≤ Real.exp B_half * C m :=
          mul_le_mul_of_nonneg_left hle (le_of_lt (Real.exp_pos _))
    have hdiv : C (m / 2) / C m ≤ Real.exp B_half := (div_le_iff₀ hm).mpr hmul1
    have hlog := Real.log_le_log (div_pos h0 hm) hdiv
    rwa [Real.log_exp] at hlog

/-- On any even-time 4D periodic torus (`L 0 = 2 * M`, `2 ≤ M`, `m ≤ M`, `∀ i, 3 ≤ L i.succ`,
`N ≥ 2`, `β > 0`), `zeroSliceOctahedralScalarPlaquette x` has strictly positive, non-negative-log
step summands across `[m / 2, m]`, and `halfIntervalLogStepSum C m ≤ B_half` is strictly equivalent
to `exp(-B_half) * C(m / 2) ≤ C(m)`. -/
theorem halfIntervalLogStepSum_octahedralPlaquette_nonneg_and_iff
    {N : ℕ} (hN : 2 ≤ N) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M m : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M) (hmM : m ≤ M)
    (hLs : ∀ i : Fin 3, 3 ≤ L i.succ) {β : ℝ} (hβ : 0 < β)
    (x : Site4D L) (B_half : ℝ) :
    let C := sliceConnectedCorrelator N L β (zeroSliceOctahedralScalarPlaquette x)
    (∀ d ∈ Finset.range (m - m / 2),
      0 ≤ Real.log (C (m / 2 + d) / C (m / 2 + d + 1))) ∧
      0 ≤ halfIntervalLogStepSum C m ∧
      (halfIntervalLogStepSum C m ≤ B_half ↔ Real.exp (-B_half) * C (m / 2) ≤ C m) := by
  let C := sliceConnectedCorrelator N L β (zeroSliceOctahedralScalarPlaquette x)
  have hall_pos : ∀ τ : ℕ, 0 < C τ :=
    (zeroSliceOctahedralScalarPlaquette_correlator_pos_and_ratio_ge
      hN heven hM2 hLs hβ x).1
  have hO := isZeroSliceSpatialObservable_zeroSliceOctahedralScalarPlaquette (N := N) x
  have hO_gauge := zeroSliceOctahedralScalarPlaquette_gaugeTransform (N := N) x
  have hO_cont := continuous_zeroSliceOctahedralScalarPlaquette (N := N) x
  have hterm_nn : ∀ d ∈ Finset.range (m - m / 2),
      0 ≤ Real.log (C (m / 2 + d) / C (m / 2 + d + 1)) := by
    intro d hd
    have hd_lt : d < m - m / 2 := Finset.mem_range.mp hd
    have hanti : C (m / 2 + d + 1) ≤ C (m / 2 + d) :=
      sliceConnectedCorrelator_unit_antitone heven hM2 (le_of_lt hβ) hO hO_gauge hO_cont
        (Nat.le_succ (m / 2 + d)) (by omega)
    exact Real.log_nonneg ((one_le_div (hall_pos (m / 2 + d + 1))).mpr hanti)
  refine ⟨hterm_nn, Finset.sum_nonneg hterm_nn,
    halfIntervalLogStepSum_le_iff_exp_neg_mul_le C m (fun d _ => hall_pos _) B_half⟩

/-- **Asymptotic Continuum Compatibility Cross-Check Between Single-Collar Variance Floor
`(q₀, d_blk)` and Half-Interval Logarithmic Step-Ratio Sum Bound `(B_half, δ)`**:
Whenever `HasSpatialCollarConditionalVarianceFloor` (`q₀ ∈ (0, 1)`, `d_blk > 0`) and
`halfIntervalLogStepSum C_k m_k ≤ B_half` hold eventually along a 4D continuum scaling sequence,
`c_half := exp(-B_half)` satisfies `exp(-2 B_half) ≤ exp(-δ (-ln q₀) / d_blk) < 1`, forcing strict
positivity `0 < (δ (-ln q₀) / d_blk) / 2 ≤ B_half` and
`0 < (-ln q₀) / d_blk ≤ (2 * B_half) / δ`. -/
theorem continuum_collarFloor_and_halfIntervalLogStepSum_compatibility_of_octahedralPlaquette
    {N : ℕ} (hN : 2 ≤ N) {Λ_L δ d_blk q₀ B_half : ℝ}
    (hΛ : 0 < Λ_L) (hδ : 0 < δ) (hd : 0 < d_blk)
    (hq_pos : 0 < q₀) (hq_lt1 : q₀ < 1)
    (Lseq : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (Lseq k μ)]
    (Mseq : ℕ → ℕ) (heven : ∀ k, Lseq k 0 = 2 * Mseq k)
    (βseq : ℕ → ℝ) (hβ_top : Tendsto βseq atTop atTop)
    (hphys_vol : ∀ μ : Fin 4,
      Tendsto (fun k => (Lseq k μ : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) atTop atTop)
    (xseq : ∀ k, Site4D (Lseq k))
    (mseq : ℕ → ℕ)
    (hmesh : Tendsto (fun k => (mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k))
      atTop (nhds δ))
    (htemp_sched : Tendsto
      (fun k => ((mseq k : ℝ) ^ 2 * βseq k) / (Mseq k : ℝ))
      atTop (nhds 0))
    (hseq_collar_floor : ∀ᶠ k in atTop, ∀ s : ℕ,
      (s + 1) * Nat.ceil (d_blk / twoLoopLatticeSpacing N Λ_L (βseq k)) ≤ Mseq k →
      HasSpatialCollarConditionalVarianceFloor N (Lseq k) (Mseq k)
        (s * Nat.ceil (d_blk / twoLoopLatticeSpacing N Λ_L (βseq k)))
        (Nat.ceil (d_blk / twoLoopLatticeSpacing N Λ_L (βseq k)))
        (βseq k) q₀)
    (hlog_step_sum : ∀ᶠ k in atTop,
      halfIntervalLogStepSum
        (sliceConnectedCorrelator N (Lseq k) (βseq k)
          (zeroSliceOctahedralScalarPlaquette (xseq k)))
        (mseq k) ≤ B_half) :
    (Real.exp (-B_half)) ^ 2 ≤ Real.exp (-δ * ((-Real.log q₀) / d_blk)) ∧
      Real.exp (-2 * B_half) ≤ Real.exp (-δ * ((-Real.log q₀) / d_blk)) ∧
      0 < (δ * ((-Real.log q₀) / d_blk)) / 2 ∧
      (δ * ((-Real.log q₀) / d_blk)) / 2 ≤ B_half ∧
      0 < B_half ∧
      0 < (-Real.log q₀) / d_blk ∧
      (-Real.log q₀) / d_blk ≤ (2 * B_half) / δ := by
  have hN1 : 1 ≤ N := by omega
  have ha0 : Tendsto (fun k => twoLoopLatticeSpacing N Λ_L (βseq k)) atTop (nhds 0) :=
    (tendsto_twoLoopLatticeSpacing_zero hN1 hΛ).comp hβ_top
  have hL_top : ∀ μ : Fin 4, Tendsto (fun k => Lseq k μ) atTop atTop := by
    intro μ
    have hL_real : Tendsto (fun k => (Lseq k μ : ℝ)) atTop atTop := by
      rw [Filter.tendsto_atTop]
      intro B
      filter_upwards [(hphys_vol μ).eventually_ge_atTop (max B 1),
        ha0.eventually (gt_mem_nhds zero_lt_one)] with k hkB hka1
      have hle := le_trans hkB
        (mul_le_mul_of_nonneg_left (le_of_lt hka1) (Nat.cast_nonneg (Lseq k μ)))
      linarith [le_max_left B 1]
    exact tendsto_natCast_atTop_iff.mp hL_real
  rcases tendsto_ceil_div_twoLoopLatticeSpacing_mul hN1 hΛ hd βseq hβ_top with ⟨hℓ2_ev, _⟩
  have hseq_slab : ∀ᶠ k in atTop,
      HasCenteredGaugeInvariantSlabCovarianceDecay N (Lseq k) (Mseq k)
        (Nat.ceil (d_blk / twoLoopLatticeSpacing N Λ_L (βseq k))) (βseq k) q₀ := by
    filter_upwards [hseq_collar_floor, hℓ2_ev] with k hfl hkℓ2
    exact (hasCenteredGaugeInvariantSlabCovarianceDecay_iff_spatialCollarVarianceFloor
      (heven k) hkℓ2 (βseq k) q₀).mpr hfl
  have hhalf_ratio : ∀ᶠ k in atTop,
      Real.exp (-B_half) *
        sliceConnectedCorrelator N (Lseq k) (βseq k)
          (zeroSliceOctahedralScalarPlaquette (xseq k)) (mseq k / 2) ≤
      sliceConnectedCorrelator N (Lseq k) (βseq k)
        (zeroSliceOctahedralScalarPlaquette (xseq k)) (mseq k) := by
    filter_upwards [hlog_step_sum, (hL_top 0).eventually_ge_atTop 4,
      (hL_top 1).eventually_ge_atTop 3, (hL_top 2).eventually_ge_atTop 3,
      (hL_top 3).eventually_ge_atTop 3, hβ_top.eventually_gt_atTop 0]
      with k hsum hk0 hk1 hk2 hk3 hβk
    have hkM2 : 2 ≤ Mseq k := by have := heven k; omega
    have hkLs3 : ∀ i : Fin 3, 3 ≤ Lseq k i.succ := fun i => by
      fin_cases i
      · exact hk1
      · exact hk2
      · exact hk3
    have hall_pos : ∀ τ : ℕ,
        0 < sliceConnectedCorrelator N (Lseq k) (βseq k)
          (zeroSliceOctahedralScalarPlaquette (xseq k)) τ :=
      (zeroSliceOctahedralScalarPlaquette_correlator_pos_and_ratio_ge
        hN (heven k) hkM2 hkLs3 hβk (xseq k)).1
    exact (halfIntervalLogStepSum_le_iff_exp_neg_mul_le _ (mseq k)
      (fun d _ => hall_pos _) B_half).mp hsum
  rcases continuum_slab_and_halfInterval_compatibility_of_octahedralPlaquette
    hN hΛ hδ hd hq_pos hq_lt1 (Real.exp_pos (-B_half))
    Lseq Mseq heven βseq hβ_top hphys_vol xseq mseq hmesh htemp_sched
    hseq_slab hhalf_ratio with
    ⟨hc2_le, _, _, hm_pos, hm_le⟩
  have hexp_sq : (Real.exp (-B_half)) ^ 2 = Real.exp (-2 * B_half) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have hexp2_le : Real.exp (-2 * B_half) ≤ Real.exp (-δ * ((-Real.log q₀) / d_blk)) := by
    rwa [← hexp_sq]
  have hexp_arg_le : -2 * B_half ≤ -δ * ((-Real.log q₀) / d_blk) :=
    Real.exp_le_exp.mp hexp2_le
  have hhalf_pos : 0 < (δ * ((-Real.log q₀) / d_blk)) / 2 := by positivity
  have hB_ge : (δ * ((-Real.log q₀) / d_blk)) / 2 ≤ B_half := by linarith
  have hB_pos : 0 < B_half := lt_of_lt_of_le hhalf_pos hB_ge
  have hlog_c : -Real.log (Real.exp (-B_half)) = B_half := by
    rw [Real.log_exp, neg_neg]
  rw [hlog_c] at hm_le
  exact ⟨hc2_le, hexp2_le, hhalf_pos, hB_ge, hB_pos, hm_pos, hm_le⟩

/-- **Spatially Isotropic (`spIsoTorus`) Lattice-`A_1^{++}` Continuum `OSQuotientSpace` &
Continuous-Time Mass-Gap Sandwich Formulated Directly via `HasSpatialCollarConditionalVarianceFloor`
and `halfIntervalLogStepSum ≤ B_half`**:
Certifies both the 48-element faithful spatial `OctahedralGroup48` site action and the 96-element
direct-product `OctahedralChargeGroup96 = O_h × ℤ_2^{(C)}` configuration symmetry (with explicit
`ℤ_2^{(C)}` kernel on the `C = +1` sector) alongside the continuum mass-gap sandwich
`0 < (-ln q₀) / d_blk ≤ osQuotientSpectralGap hΓ hbd δ ≤ m_gap ≤ (2 * B_half) / δ`. -/
theorem exists_subseq_spIso_A1ppCertified_osQuotient_and_continuousTime_massGap_of_spatialCollarVarianceFloor_and_logStepSum
    {N : ℕ} (hN : 2 ≤ N) {Λ_L δ d_blk q₀ B_half : ℝ}
    (hΛ : 0 < Λ_L) (hδ : 0 < δ) (hd : 0 < d_blk)
    (hq_pos : 0 < q₀) (hq_lt1 : q₀ < 1)
    {ι : Type*} [Fintype ι]
    (Mseq Ls_seq : ℕ → ℕ) [∀ k, NeZero (2 * Mseq k)] [∀ k, NeZero (Ls_seq k)]
    (hLs3 : ∀ k, 3 ≤ Ls_seq k)
    (βseq : ℕ → ℝ) (hβ_top : Tendsto βseq atTop atTop)
    (hphys_time : Tendsto
      (fun k => ((2 * Mseq k : ℕ) : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) atTop atTop)
    (hphys_space : Tendsto
      (fun k => (Ls_seq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) atTop atTop)
    (mseq : ℕ → ℕ)
    (hmesh : Tendsto (fun k => (mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k))
      atTop (nhds δ))
    (htemp_sched : Tendsto
      (fun k => ((mseq k : ℝ) ^ 2 * βseq k) / (Mseq k : ℝ))
      atTop (nhds 0))
    (hseq_collar_floor : ∀ᶠ k in atTop, ∀ s : ℕ,
      (s + 1) * Nat.ceil (d_blk / twoLoopLatticeSpacing N Λ_L (βseq k)) ≤ Mseq k →
      HasSpatialCollarConditionalVarianceFloor N
        (spIsoTorus (2 * Mseq k) (Ls_seq k)) (Mseq k)
        (s * Nat.ceil (d_blk / twoLoopLatticeSpacing N Λ_L (βseq k)))
        (Nat.ceil (d_blk / twoLoopLatticeSpacing N Λ_L (βseq k)))
        (βseq k) q₀)
    (hlog_step_sum : ∀ᶠ k in atTop,
      halfIntervalLogStepSum
        (sliceConnectedCorrelator N (spIsoTorus (2 * Mseq k) (Ls_seq k)) (βseq k)
          (zeroSliceOctahedralScalarPlaquette 0))
        (mseq k) ≤ B_half)
    (rseq : ℕ → ι → ℕ)
    (hR_phys : ∃ R_phys : ℝ, 0 ≤ R_phys ∧ ∀ᶠ k in atTop, ∀ α : ι,
      (rseq k α : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) ≤ R_phys)
    (Fseq : ∀ k, ι → GaugeConfig N (spIsoTorus (2 * Mseq k) (Ls_seq k)) → ℝ)
    (hF : ∀ k α, IsMultiTimePosWindowObservable (rseq k α) (Fseq k α))
    (Zseq : ℕ → ι → ℝ)
    (hos_bd : ∃ B_os : ℝ, 0 ≤ B_os ∧ ∀ᶠ k in atTop, ∀ α : ι,
      (Zseq k α) ^ 2 *
        osCorrelator N (spIsoTorus (2 * Mseq k) (Ls_seq k)) (βseq k) (Fseq k α) 0 ≤ B_os)
    (huv_os : ∀ α : ι,
      Tendsto
        (fun k =>
          ((mseq k : ℝ) *
            Real.log (max 1 ((Zseq k α) ^ 2 *
              wilsonVariance N (spIsoTorus (2 * Mseq k) (Ls_seq k)) (βseq k) (Fseq k α)))) /
          (Mseq k : ℝ))
        atTop (nhds 0)) :
    let Lseq : ℕ → Fin 4 → ℕ := fun k => spIsoTorus (2 * Mseq k) (Ls_seq k)
    let aseq : ℕ → ℕ := fun k => min ((mseq k + 1) / 2) (Lseq k 0 - 1)
    let Fext : ∀ k, Option ι → GaugeConfig N (Lseq k) → ℝ := fun k o =>
      match o with
      | none => fun U => zeroSliceOctahedralScalarPlaquette (0 : Site4D (Lseq k))
          (timeShiftConfig ((aseq k : ℕ) : ZMod (Lseq k 0)) U)
      | some α => Fseq k α
    let Zext : ℕ → Option ι → ℝ := fun k o =>
      match o with
      | none => (Real.sqrt (osCorrelator N (Lseq k) (βseq k) (Fext k none) 0))⁻¹
      | some α => Zseq k α
    Fintype.card OctahedralGroup48 = 48 ∧
      Fintype.card OctahedralChargeGroup96 = 96 ∧
      (∀ k : ℕ, Function.Injective
        (MulAction.toPermHom OctahedralGroup48
          (Site4D (spIsoTorus (2 * Mseq k) (Ls_seq k))))) ∧
      (∀ (k : ℕ) (a b : OctahedralChargeGroup96)
        (U : GaugeConfig N (spIsoTorus (2 * Mseq k) (Ls_seq k))),
        octahedralChargeActConfig (a * b) U =
          octahedralChargeActConfig b (octahedralChargeActConfig a U) ∧
        zeroSliceOctahedralScalarPlaquette 0 (octahedralChargeActConfig a U) =
          zeroSliceOctahedralScalarPlaquette 0 U) ∧
      (∀ (k : ℕ) (G : GaugeConfig N (spIsoTorus (2 * Mseq k) (Ls_seq k)) → ℝ) (τ : ℕ),
        (∀ U, G (chargeConjConfig U) = -G U) →
          osCrossCorrelator N (spIsoTorus (2 * Mseq k) (Ls_seq k)) (βseq k)
            (zeroSliceOctahedralScalarPlaquette 0) G τ = 0) ∧
      (δ * ((-Real.log q₀) / d_blk)) / 2 ≤ B_half ∧
      0 < B_half ∧
      ∃ (φ : ℕ → ℕ) (Γ : Option ι → Option ι → ℕ → ℝ)
        (hΓ : IsJointMultiChannelOSGramFamily Γ)
        (hbd : ∀ o₁ o₂ : Option ι, ∃ B : ℝ, ∀ n : ℕ, |Γ o₁ o₂ n| ≤ B)
        (H_cont : ℝ → ℝ),
        StrictMono φ ∧
        (∀ (o₁ o₂ : Option ι) (n : ℕ),
          Tendsto
            (fun j =>
              (Zext (φ j) o₁ * Zext (φ j) o₂) *
                osCrossCorrelator N (Lseq (φ j)) (βseq (φ j))
                  (Fext (φ j) o₁) (Fext (φ j) o₂) (n * mseq (φ j)))
            atTop (nhds (Γ o₁ o₂ n))) ∧
        Γ none none 0 = 1 ∧
        osChannelClass hΓ none ≠ 0 ∧
        osQuotientNormSq hΓ (osChannelClass hΓ none) = 1 ∧
        Real.exp (-2 * B_half) ≤ osQuotientShiftOpNorm hΓ hbd 1 ∧
        osQuotientShiftOpNorm hΓ hbd 1 ≤ Real.exp (-δ * ((-Real.log q₀) / d_blk)) ∧
        Real.exp (-δ * ((-Real.log q₀) / d_blk)) < 1 ∧
        (∀ n : ℕ, osQuotientShiftOpNorm hΓ hbd n = (osQuotientShiftOpNorm hΓ hbd 1) ^ n) ∧
        (∀ (n : ℕ) (Ψ : OSQuotientSpace hΓ),
          osQuotientNormSq hΓ (osQuotientShift hΓ hbd n Ψ) ≤
            Real.exp (-2 * osQuotientSpectralGap hΓ hbd δ * ((n : ℝ) * δ)) *
              osQuotientNormSq hΓ Ψ) ∧
        Continuous H_cont ∧
        H_cont 0 = 1 ∧
        (∀ {s t : ℝ}, 0 ≤ s → s ≤ t →
          0 ≤ H_cont s - H_cont t ∧
            H_cont s - H_cont t ≤ ((2 * B_half) / δ) * (t - s)) ∧
        (∀ T : ℝ, 0 ≤ T → ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
          ∀ t ∈ Set.Icc (0 : ℝ) T,
            |posTimeStepCorrelator N (Lseq (φ j)) (βseq (φ j))
              (zeroSliceOctahedralScalarPlaquette 0) (mseq (φ j))
              (twoLoopLatticeSpacing N Λ_L (βseq (φ j))) t - H_cont t| < ε) ∧
        (∀ n : ℕ, Γ none none n = H_cont ((n : ℝ) * δ)) ∧
        (∀ Δt : ℝ, 0 < Δt →
          IsStieltjesHankelPositiveCorrelator (fun n : ℕ => H_cont ((n : ℝ) * Δt)) ∧
            IsContinuumOSCorrelator (fun n : ℕ => H_cont ((n : ℝ) * Δt))) ∧
        (∀ t : ℝ, 0 ≤ t →
          0 < H_cont t ∧
            Real.exp (-((2 * B_half) / δ) * t) ≤ H_cont t ∧
            H_cont t ≤ Real.exp (-((-Real.log q₀) / d_blk) * t)) ∧
        (∃ m_gap : ℝ,
          0 < (-Real.log q₀) / d_blk ∧
          (-Real.log q₀) / d_blk ≤ osQuotientSpectralGap hΓ hbd δ ∧
          osQuotientSpectralGap hΓ hbd δ ≤ m_gap ∧
          m_gap ≤ (2 * B_half) / δ ∧
          Tendsto (continuumEffectiveMass δ (Γ none none)) atTop (nhds m_gap) ∧
          Tendsto (fun t : ℝ => (-Real.log (H_cont t)) / t) atTop (nhds m_gap) ∧
          ∀ Δt : ℝ, 0 < Δt →
            Tendsto (continuumEffectiveMass Δt (fun n : ℕ => H_cont ((n : ℝ) * Δt)))
              atTop (nhds m_gap)) := by
  have hphys_vol : ∀ μ : Fin 4,
      Tendsto (fun k => ((spIsoTorus (2 * Mseq k) (Ls_seq k) μ : ℕ) : ℝ) *
        twoLoopLatticeSpacing N Λ_L (βseq k)) atTop atTop := by
    intro μ
    rcases μ with ⟨m, hm⟩
    cases m with
    | zero => exact hphys_time
    | succ _ => exact hphys_space
  rcases continuum_collarFloor_and_halfIntervalLogStepSum_compatibility_of_octahedralPlaquette
    hN hΛ hδ hd hq_pos hq_lt1
    (fun k => spIsoTorus (2 * Mseq k) (Ls_seq k)) Mseq (fun _ => rfl)
    βseq hβ_top hphys_vol (fun _ => 0) mseq hmesh htemp_sched
    hseq_collar_floor hlog_step_sum with
    ⟨_, _, _, hB_ge, hB_pos, _, _⟩
  have hN1 : 1 ≤ N := by omega
  have ha0 : Tendsto (fun k => twoLoopLatticeSpacing N Λ_L (βseq k)) atTop (nhds 0) :=
    (tendsto_twoLoopLatticeSpacing_zero hN1 hΛ).comp hβ_top
  have hL0_top : Tendsto (fun k => 2 * Mseq k) atTop atTop := by
    have hL_real : Tendsto (fun k => ((2 * Mseq k : ℕ) : ℝ)) atTop atTop := by
      rw [Filter.tendsto_atTop]
      intro B
      filter_upwards [hphys_time.eventually_ge_atTop (max B 1),
        ha0.eventually (gt_mem_nhds zero_lt_one)] with k hkB hka1
      have hle := le_trans hkB
        (mul_le_mul_of_nonneg_left (le_of_lt hka1) (Nat.cast_nonneg (2 * Mseq k)))
      linarith [le_max_left B 1]
    exact tendsto_natCast_atTop_iff.mp hL_real
  have hhalf_ratio : ∀ᶠ k in atTop,
      Real.exp (-B_half) *
        sliceConnectedCorrelator N (spIsoTorus (2 * Mseq k) (Ls_seq k)) (βseq k)
          (zeroSliceOctahedralScalarPlaquette 0) (mseq k / 2) ≤
      sliceConnectedCorrelator N (spIsoTorus (2 * Mseq k) (Ls_seq k)) (βseq k)
        (zeroSliceOctahedralScalarPlaquette 0) (mseq k) := by
    filter_upwards [hlog_step_sum, hL0_top.eventually_ge_atTop 4,
      hβ_top.eventually_gt_atTop 0] with k hsum hk0 hβk
    have hkM2 : 2 ≤ Mseq k := by omega
    have hkLs3 : ∀ i : Fin 3, 3 ≤ spIsoTorus (2 * Mseq k) (Ls_seq k) i.succ :=
      fun _ => hLs3 k
    have hall_pos : ∀ τ : ℕ,
        0 < sliceConnectedCorrelator N (spIsoTorus (2 * Mseq k) (Ls_seq k)) (βseq k)
          (zeroSliceOctahedralScalarPlaquette 0) τ :=
      (zeroSliceOctahedralScalarPlaquette_correlator_pos_and_ratio_ge
        (L := spIsoTorus (2 * Mseq k) (Ls_seq k)) hN rfl hkM2 hkLs3 hβk 0).1
    exact (halfIntervalLogStepSum_le_iff_exp_neg_mul_le _ (mseq k)
      (fun d _ => hall_pos _) B_half).mp hsum
  have hmain :=
    exists_subseq_spIso_A1ppCertified_osQuotient_and_continuousTime_massGap_of_spatialCollarVarianceFloor
      hN hΛ hδ hd hq_pos hq_lt1 (Real.exp_pos (-B_half))
      Mseq Ls_seq hLs3 βseq hβ_top hphys_time hphys_space mseq hmesh htemp_sched
      hseq_collar_floor hhalf_ratio rseq hR_phys Fseq hF Zseq hos_bd huv_os
  rcases hmain with ⟨h48, hinj, _, _, horth, _, _, φ, Γ, hΓ, hbd, H_cont, hφ, hconv,
    hΓ0, hne0, hnorm1, _, hc2_op, hop_ub, hub_lt1, hpow, hshift, hH_cont, hH0, hH_lip,
    hH_unif, hΓH, hH_st, hH_sand, ⟨m_gap, hm_pos, hm_lb, hm_mid, hm_ub, hm1, hm2, hm3⟩⟩
  have hexp_sq : (Real.exp (-B_half)) ^ 2 = Real.exp (-2 * B_half) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have hlog_c : -Real.log (Real.exp (-B_half)) = B_half := by
    rw [Real.log_exp, neg_neg]
  rw [hexp_sq] at hc2_op
  rw [hlog_c] at hm_ub
  refine ⟨h48, card_octahedralChargeGroup96, hinj,
    fun k a b U => ⟨octahedralChargeActConfig_mul a b U,
      zeroSliceOctahedralScalarPlaquette_octahedralChargeActConfig a U⟩,
    horth, hB_ge, hB_pos, φ, Γ, hΓ, hbd, H_cont, hφ, hconv, hΓ0, hne0, hnorm1,
    hc2_op, hop_ub, hub_lt1, hpow, hshift, hH_cont, hH0, ?_, hH_unif, hΓH, hH_st, ?_,
    ⟨m_gap, hm_pos, hm_lb, hm_mid, hm_ub, hm1, hm2, hm3⟩⟩
  · intro s t hs hst
    have h := hH_lip hs hst
    rwa [hlog_c] at h
  · intro t ht
    have h := hH_sand t ht
    rwa [hlog_c] at h

/-! ## Section 13: Separated Multi-Clover Extensive Block Fluctuation Floor, Two-Sided Log-Convex
Step-Ratio Sandwich on `[m / 2, m]`, and Strict Non-Equivalence Counterexample -/

/-- Canonical spatial link `(shiftSite (update x 0 0) 1, 2)` on slice `x_0 = 0` belonging to
exactly one of the 12 plaquettes of `zeroSliceOctahedralScalarPlaquette x`. -/
def octahedralCloverAnchorLink {L : Fin 4 → ℕ} (x : Site4D L) : Link4D L :=
  plaquetteBoundaryLinks (zeroSliceCloverPlaquette x (⟨(0, 1), by decide⟩, false, false)) 1

private theorem linkHaarVariance_const_mul_oct {N : ℕ} {L : Fin 4 → ℕ}
    (e₀ : Link4D L) (c : ℝ) (F : GaugeConfig N L → ℝ)
    (U : GaugeConfig N L) :
    linkHaarVariance e₀ (fun W => c * F W) U = c ^ 2 * linkHaarVariance e₀ F U := by
  have hmean : linkHaarMean e₀ (fun W => c * F W) U = c * linkHaarMean e₀ F U := by
    unfold linkHaarMean
    exact integral_const_mul c _
  unfold linkHaarVariance
  have hpt : (fun V : SUN N => (c * F (Function.update U e₀ V) -
      linkHaarMean e₀ (fun W => c * F W) U) ^ 2) =
      fun V => c ^ 2 * (F (Function.update U e₀ V) - linkHaarMean e₀ F U) ^ 2 := by
    funext V; rw [hmean]; ring
  rw [hpt, integral_const_mul]

/-- **All-Coupling (`β ≥ 0`) 4D-Volume-Uniform Plaquette-Disjoint Zero-Slice Multi-Clover
Absolute Block Fluctuation Lower Bound (`1 ≤ ℓ ≤ M`)**:
Applies `exp_neg_twelve_mul_sum_linkHaarVariance_le_blockFoldedTransfer_fluct` across any family of
separated `t = 0` `O_h` clovers `sites : Fin r → Site4D L` whose anchor links
`octahedralCloverAnchorLink (sites i)` are pairwise plaquette-disjoint and do not touch
`zeroSliceOctahedralScalarPlaquette (sites j)` for `j ≠ i`: intermediate `linkGibbsUpdate`
distortion vanishes identically and
`(1 / 144) e^{-12 β} haarTraceVariance N * ∑ i, (coeff i)² ≤ ⟨(H - blockFoldedTransfer M 0 β ℓ H)²⟩_β`.
Scope note: this is an *absolute* fluctuation floor for linear combinations of non-interfering
`t = 0` clovers and still carries `e^{-12 β}`; bridging to the *variance-ratio* floor
`HasSpatialCollarConditionalVarianceFloor` with a `β`-uniform `q₀ < 1` across *arbitrary*
(overlapping/nonlinear) gauge-invariant observables jointly depending on two spatial boundary
slices at general block positions `s * ℓ_k` as `β → ∞` remains a major open problem. -/
theorem wilsonExpectation_blockFoldedTransfer_fluct_sum_octahedralPlaquette_ge
    {N : ℕ} (hN : 2 ≤ N) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M ℓ r : ℕ} (heven : L 0 = 2 * M) (hℓ : 1 ≤ ℓ) (hℓM : ℓ ≤ M)
    (hLs : ∀ i : Fin 3, 3 ≤ L i.succ) {β : ℝ} (hβ : 0 ≤ β)
    (sites : Fin r → Site4D L) (coeff : Fin r → ℝ)
    (hdisj : ∀ i j : Fin r, i ≠ j →
      octahedralCloverAnchorLink (sites i) ≠ octahedralCloverAnchorLink (sites j) ∧
        sharedIncidentPlaquettes
          (octahedralCloverAnchorLink (sites i))
          (octahedralCloverAnchorLink (sites j)) = ∅)
    (hclover_sep : ∀ i j : Fin r, i ≠ j →
      ∀ (U : GaugeConfig N L) (V : SUN N),
        zeroSliceOctahedralScalarPlaquette (sites i)
          (Function.update U (octahedralCloverAnchorLink (sites j)) V) =
          zeroSliceOctahedralScalarPlaquette (sites i) U) :
    let H : GaugeConfig N L → ℝ :=
      fun U => ∑ i : Fin r, coeff i * zeroSliceOctahedralScalarPlaquette (sites i) U
    (1 / 144 : ℝ) * Real.exp (-12 * β) * haarTraceVariance N *
        (∑ i : Fin r, (coeff i) ^ 2) ≤
      wilsonExpectation N L β
        (fun U => (H U - blockFoldedTransfer M 0 β ℓ H U) ^ 2) := by
  have hN1 : 1 ≤ N := by omega
  have hL0 : 2 ≤ L 0 := by omega
  let links : Fin r → Link4D L := fun i => octahedralCloverAnchorLink (sites i)
  let fs : Fin r → GaugeConfig N L → ℝ :=
    fun i U => coeff i * zeroSliceOctahedralScalarPlaquette (sites i) U
  let f₀ : GaugeConfig N L → ℝ := fun _ => 0
  have hlinks_past : ∀ i : Fin r, IsPastFoldedLink M (0 + ℓ - 1) (links i) := by
    intro i
    have hp0 : IsPastFoldedLink M 0 (links i) := by
      rw [isPastFoldedLink_zero_iff heven]
      have hdef : links i = (shiftSite (Function.update (sites i) 0 0) 1, (2 : Fin 4)) := rfl
      rw [hdef]
      exact ⟨show (2 : Fin 4) ≠ 0 by decide, by simp [shiftSite]⟩
    exact IsPastFoldedLink.mono (Nat.zero_le _) hp0
  have hfs_cont : ∀ i : Fin r, Continuous (fs i) :=
    fun i => continuous_const.mul (continuous_zeroSliceOctahedralScalarPlaquette (sites i))
  have hfs_indep : ∀ i j : Fin r, i ≠ j →
      ∀ (U : GaugeConfig N L) (V : SUN N), fs i (Function.update U (links j) V) = fs i U := by
    intro i j hij U V
    dsimp only [fs, links]
    rw [hclover_sep i j hij U V]
  have hsupp : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink M 0 e → U₁ e = U₂ e) →
        (∑ i : Fin r, fs i U₁) + f₀ U₁ = (∑ i : Fin r, fs i U₂) + f₀ U₂ := by
    intro U₁ U₂ heq
    dsimp only [fs, f₀]
    rw [add_zero, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [isZeroSliceSpatialObservable_zeroSliceOctahedralScalarPlaquette (sites i) U₁ U₂
      fun ⟨y, μ⟩ hμ hy0 => heq (y, μ) ((isPastFoldedLink_zero_iff heven (y, μ)).mpr ⟨hμ, hy0⟩)]
  have hmain := exp_neg_twelve_mul_sum_linkHaarVariance_le_blockFoldedTransfer_fluct
    hN1 heven hℓ (by omega : 0 + ℓ ≤ M) hβ links fs f₀
    hlinks_past hfs_cont continuous_const hdisj hfs_indep (fun _ _ _ => rfl) hsupp
  let H : GaugeConfig N L → ℝ :=
    fun U => ∑ i : Fin r, coeff i * zeroSliceOctahedralScalarPlaquette (sites i) U
  have hH_eq : (fun U : GaugeConfig N L => (∑ i : Fin r, fs i U) + f₀ U) = H := by
    funext U; simp [fs, f₀, H]
  change Real.exp (-12 * β) *
      (∑ i : Fin r, wilsonExpectation N L β (linkHaarVariance (links i) (fs i))) ≤
    wilsonExpectation N L β
      (fun U => (((fun W => (∑ i : Fin r, fs i W) + f₀ W) U) -
        blockFoldedTransfer M 0 β ℓ (fun W => (∑ i : Fin r, fs i W) + f₀ W) U) ^ 2) at hmain
  rw [hH_eq] at hmain
  have hterm_ge : ∀ i : Fin r,
      (coeff i) ^ 2 * ((1 / 144 : ℝ) * haarTraceVariance N) ≤
        wilsonExpectation N L β (linkHaarVariance (links i) (fs i)) := by
    intro i
    have hpt : ∀ U : GaugeConfig N L,
        (coeff i) ^ 2 * ((1 / 144 : ℝ) * haarTraceVariance N) ≤
          linkHaarVariance (links i) (fs i) U := by
      intro U
      dsimp only [fs, links, octahedralCloverAnchorLink]
      rw [linkHaarVariance_const_mul_oct _ (coeff i)
        (zeroSliceOctahedralScalarPlaquette (sites i)) U]
      exact mul_le_mul_of_nonneg_left
        (linkHaarVariance_zeroSliceOctahedralScalarPlaquette_ge hL0 hLs (sites i) U)
        (sq_nonneg (coeff i))
    rw [← wilsonExpectation_const (N := N) (L := L) β
      ((coeff i) ^ 2 * ((1 / 144 : ℝ) * haarTraceVariance N))]
    unfold wilsonExpectation
    refine div_le_div_of_nonneg_right ?_ (le_of_lt (partitionFunction_pos N L β))
    exact integral_mono
      ((continuous_const.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      (((continuous_linkHaarVariance (links i) (hfs_cont i)).mul
        (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      fun U => mul_le_mul_of_nonneg_right (hpt U) (le_of_lt (boltzmannWeight_pos β U))
  have hsum_ge :
      (∑ i : Fin r, (coeff i) ^ 2) * ((1 / 144 : ℝ) * haarTraceVariance N) ≤
        ∑ i : Fin r, wilsonExpectation N L β (linkHaarVariance (links i) (fs i)) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => hterm_ge i
  calc
    (1 / 144 : ℝ) * Real.exp (-12 * β) * haarTraceVariance N * (∑ i : Fin r, (coeff i) ^ 2)
        = Real.exp (-12 * β) *
            ((∑ i : Fin r, (coeff i) ^ 2) * ((1 / 144 : ℝ) * haarTraceVariance N)) := by ring
    _ ≤ Real.exp (-12 * β) *
          (∑ i : Fin r, wilsonExpectation N L β (linkHaarVariance (links i) (fs i))) :=
        mul_le_mul_of_nonneg_left hsum_ge (le_of_lt (Real.exp_pos _))
    _ ≤ _ := hmain

/-- **Two-Sided Log-Convex Single-Step Sandwich for `halfIntervalLogStepSum` on `[m / 2, m]`**:
For any strictly positive sequence `C` on `[m / 2, m + 1]` that is unit-step log-convex on
`[m / 2 + 1, m]` (`(C τ)² ≤ C (τ - 1) * C (τ + 1)`), the single-step logarithmic effective mass
`τ ↦ log (C τ / C (τ + 1))` is monotone non-increasing across `[m / 2, m]`, yielding:
`(m - m / 2) * log (C m / C (m + 1)) ≤ halfIntervalLogStepSum C m ≤ (m - m / 2) * log (C (m / 2) / C (m / 2 + 1))`.
In particular, while `halfIntervalLogStepSum C m ≤ B_half` implies the right-endpoint single-step
bound at `t = m`, the reverse implication holds from a single-step effective-mass ceiling at the
**left endpoint** `t = m / 2` (and fails from the right endpoint `t = m`; see
`twoExpLogConvexProfile_rightStepBounded_but_halfIntervalLogStepSum_atTop`). -/
theorem halfIntervalLogStepSum_sandwich_of_logConvex (C : ℕ → ℝ) {m : ℕ} (hm2 : 2 ≤ m)
    (hpos : ∀ τ : ℕ, m / 2 ≤ τ → τ ≤ m + 1 → 0 < C τ)
    (hlc : ∀ τ : ℕ, m / 2 + 1 ≤ τ → τ ≤ m → (C τ) ^ 2 ≤ C (τ - 1) * C (τ + 1)) :
    (∀ d ∈ Finset.range (m - m / 2),
      Real.log (C m / C (m + 1)) ≤ Real.log (C (m / 2 + d) / C (m / 2 + d + 1)) ∧
        Real.log (C (m / 2 + d) / C (m / 2 + d + 1)) ≤
          Real.log (C (m / 2) / C (m / 2 + 1))) ∧
      ((m - m / 2 : ℕ) : ℝ) * Real.log (C m / C (m + 1)) ≤ halfIntervalLogStepSum C m ∧
      halfIntervalLogStepSum C m ≤
        ((m - m / 2 : ℕ) : ℝ) * Real.log (C (m / 2) / C (m / 2 + 1)) := by
  have hstep_antitone : ∀ j : ℕ, j < m - m / 2 →
      C (m / 2 + (j + 1)) / C (m / 2 + (j + 1) + 1) ≤
        C (m / 2 + j) / C (m / 2 + j + 1) := by
    intro j hj
    let τ : ℕ := m / 2 + j + 1
    have hτ_lo : m / 2 + 1 ≤ τ := by dsimp only [τ]; omega
    have hτ_hi : τ ≤ m := by dsimp only [τ]; omega
    have h1 := hlc τ hτ_lo hτ_hi
    have hprev_pos : 0 < C (τ - 1) := hpos (τ - 1) (by dsimp only [τ]; omega) (by dsimp only [τ]; omega)
    have hcurr_pos : 0 < C τ := hpos τ (by dsimp only [τ]; omega) (by dsimp only [τ]; omega)
    have hnext_pos : 0 < C (τ + 1) := hpos (τ + 1) (by dsimp only [τ]; omega) (by dsimp only [τ]; omega)
    have hdiv : C τ / C (τ + 1) ≤ C (τ - 1) / C τ := by
      rw [div_le_div_iff₀ hnext_pos hcurr_pos]
      nlinarith
    have hlhs : C (m / 2 + (j + 1)) / C (m / 2 + (j + 1) + 1) = C τ / C (τ + 1) := by
      have h1_eq : m / 2 + (j + 1) = τ := by dsimp only [τ]; omega
      rw [h1_eq]
    have hrhs : C (m / 2 + j) / C (m / 2 + j + 1) = C (τ - 1) / C τ := by
      have h2_eq : m / 2 + j = τ - 1 := by dsimp only [τ]; omega
      have h3_eq : m / 2 + j + 1 = τ := rfl
      rw [h3_eq, ← h2_eq]
    rw [hlhs, hrhs]
    exact hdiv
  have hchain : ∀ a b : ℕ, a ≤ b → b ≤ m - m / 2 →
      C (m / 2 + b) / C (m / 2 + b + 1) ≤ C (m / 2 + a) / C (m / 2 + a + 1) := by
    intro a b hab hb
    induction b with
    | zero =>
        have ha0 : a = 0 := by omega
        subst ha0; exact le_rfl
    | succ b ih =>
        by_cases heq : a = b + 1
        · subst heq; exact le_rfl
        · exact le_trans (hstep_antitone b (by omega)) (ih (by omega) (by omega))
  have hterm : ∀ d ∈ Finset.range (m - m / 2),
      Real.log (C m / C (m + 1)) ≤ Real.log (C (m / 2 + d) / C (m / 2 + d + 1)) ∧
        Real.log (C (m / 2 + d) / C (m / 2 + d + 1)) ≤
          Real.log (C (m / 2) / C (m / 2 + 1)) := by
    intro d hd
    have hd_lt : d < m - m / 2 := Finset.mem_range.mp hd
    have hlo_div := hchain d (m - m / 2) (by omega) le_rfl
    have hhi_div := hchain 0 d (Nat.zero_le d) (by omega)
    have hm_eq : m / 2 + (m - m / 2) = m := by omega
    rw [hm_eq] at hlo_div
    simp only [Nat.add_zero] at hhi_div
    have hpos_m : 0 < C m / C (m + 1) :=
      div_pos (hpos m (by omega) (by omega)) (hpos (m + 1) (by omega) le_rfl)
    have hpos_d : 0 < C (m / 2 + d) / C (m / 2 + d + 1) :=
      div_pos (hpos _ (by omega) (by omega)) (hpos _ (by omega) (by omega))
    exact ⟨Real.log_le_log hpos_m hlo_div, Real.log_le_log hpos_d hhi_div⟩
  refine ⟨hterm, ?_, ?_⟩
  · unfold halfIntervalLogStepSum
    calc
      ((m - m / 2 : ℕ) : ℝ) * Real.log (C m / C (m + 1))
          = ∑ _d ∈ Finset.range (m - m / 2), Real.log (C m / C (m + 1)) := by simp
      _ ≤ ∑ d ∈ Finset.range (m - m / 2), Real.log (C (m / 2 + d) / C (m / 2 + d + 1)) :=
          Finset.sum_le_sum fun d hd => (hterm d hd).1
  · unfold halfIntervalLogStepSum
    calc
      ∑ d ∈ Finset.range (m - m / 2), Real.log (C (m / 2 + d) / C (m / 2 + d + 1))
          ≤ ∑ _d ∈ Finset.range (m - m / 2), Real.log (C (m / 2) / C (m / 2 + 1)) :=
            Finset.sum_le_sum fun d hd => (hterm d hd).2
      _ = ((m - m / 2 : ℕ) : ℝ) * Real.log (C (m / 2) / C (m / 2 + 1)) := by simp

/-- **Reverse Sufficient Condition from Half-Interval Left Endpoint (`t = m / 2`)**:
Under unit-step log-convexity on `[m / 2 + 1, m]`, a single-step effective-mass ceiling
`exp(-κ) * C (m / 2) ≤ C (m / 2 + 1)` at the start of the half-interval implies
`halfIntervalLogStepSum C m ≤ (m - m / 2) * κ` and `exp(-((m - m / 2) * κ)) * C (m / 2) ≤ C m`. -/
theorem halfIntervalLogStepSum_le_of_leftEndpoint_step (C : ℕ → ℝ) {m : ℕ} (hm2 : 2 ≤ m)
    (hpos : ∀ τ : ℕ, m / 2 ≤ τ → τ ≤ m + 1 → 0 < C τ)
    (hlc : ∀ τ : ℕ, m / 2 + 1 ≤ τ → τ ≤ m → (C τ) ^ 2 ≤ C (τ - 1) * C (τ + 1))
    {κ : ℝ} (hleft : Real.exp (-κ) * C (m / 2) ≤ C (m / 2 + 1)) :
    halfIntervalLogStepSum C m ≤ ((m - m / 2 : ℕ) : ℝ) * κ ∧
      Real.exp (-(((m - m / 2 : ℕ) : ℝ) * κ)) * C (m / 2) ≤ C m := by
  have h0 : 0 < C (m / 2) := hpos (m / 2) le_rfl (by omega)
  have h1 : 0 < C (m / 2 + 1) := hpos (m / 2 + 1) (by omega) (by omega)
  have hdiv : C (m / 2) / C (m / 2 + 1) ≤ Real.exp κ := by
    rw [div_le_iff₀ h1]
    calc
      C (m / 2) = (Real.exp κ * Real.exp (-κ)) * C (m / 2) := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      _ = Real.exp κ * (Real.exp (-κ) * C (m / 2)) := by ring
      _ ≤ Real.exp κ * C (m / 2 + 1) :=
        mul_le_mul_of_nonneg_left hleft (le_of_lt (Real.exp_pos κ))
  have hlog : Real.log (C (m / 2) / C (m / 2 + 1)) ≤ κ := by
    have h := Real.log_le_log (div_pos h0 h1) hdiv
    rwa [Real.log_exp] at h
  have hup := (halfIntervalLogStepSum_sandwich_of_logConvex C hm2 hpos hlc).2.2
  have hsum_le : halfIntervalLogStepSum C m ≤ ((m - m / 2 : ℕ) : ℝ) * κ :=
    le_trans hup (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _))
  refine ⟨hsum_le, ?_⟩
  exact (halfIntervalLogStepSum_le_iff_exp_neg_mul_le C m
    (fun d hd => hpos (m / 2 + d) (by omega) (by omega))
    (((m - m / 2 : ℕ) : ℝ) * κ)).mp hsum_le

/-- Concrete specialization of the two-sided log-convex step-ratio sandwich and left-endpoint
reverse implication to `zeroSliceOctahedralScalarPlaquette` on any 4D periodic `SU(N)` torus
(`L 0 = 2 * M`, `2 ≤ m`, `m ≤ M`, `∀ i, 3 ≤ L i.succ`, `N ≥ 2`, `β > 0`). -/
theorem halfIntervalLogStepSum_octahedralPlaquette_sandwich
    {N : ℕ} (hN : 2 ≤ N) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M m : ℕ} (heven : L 0 = 2 * M) (hm2 : 2 ≤ m) (hmM : m ≤ M)
    (hLs : ∀ i : Fin 3, 3 ≤ L i.succ) {β : ℝ} (hβ : 0 < β) (x : Site4D L) :
    let C := sliceConnectedCorrelator N L β (zeroSliceOctahedralScalarPlaquette x)
    ((m - m / 2 : ℕ) : ℝ) * Real.log (C m / C (m + 1)) ≤ halfIntervalLogStepSum C m ∧
      halfIntervalLogStepSum C m ≤
        ((m - m / 2 : ℕ) : ℝ) * Real.log (C (m / 2) / C (m / 2 + 1)) := by
  let C := sliceConnectedCorrelator N L β (zeroSliceOctahedralScalarPlaquette x)
  have hM2 : 2 ≤ M := by omega
  have hall_pos : ∀ τ : ℕ, 0 < C τ :=
    (zeroSliceOctahedralScalarPlaquette_correlator_pos_and_ratio_ge
      hN heven hM2 hLs hβ x).1
  have hO := isZeroSliceSpatialObservable_zeroSliceOctahedralScalarPlaquette (N := N) x
  have hO_gauge := zeroSliceOctahedralScalarPlaquette_gaugeTransform (N := N) x
  have hO_cont := continuous_zeroSliceOctahedralScalarPlaquette (N := N) x
  have hlc : ∀ τ : ℕ, m / 2 + 1 ≤ τ → τ ≤ m → (C τ) ^ 2 ≤ C (τ - 1) * C (τ + 1) :=
    fun τ hlo hhi => sliceConnectedCorrelator_unit_logConvex heven hM2 (le_of_lt hβ)
      hO hO_gauge hO_cont (by omega) (by omega)
  exact (halfIntervalLogStepSum_sandwich_of_logConvex C hm2 (fun τ _ _ => hall_pos τ) hlc).2

/-- **Abstract Two-Exponential Log-Convex Sequence Certifying Strict Non-Equivalence Between
Right-Endpoint (`t = m`) Single-Step Ceilings and `halfIntervalLogStepSum ≤ B_half`**:
`twoExpLogConvexProfile m n := exp(-n) + exp(-3 m / 4 - n / m)` is an *abstract* strictly positive,
unit-step log-convex sequence (not claimed to arise from a 4D `SU(N)` Wilson measure) showing that
positivity and OS log-convexity alone cannot upgrade a right-endpoint (`t = m`) single-step bound to
a half-interval bound on `[m / 2, m]`: for `m = 2 * k` (`k ≥ 1`, mesh `a = 1 / (2 * k)`),
`(2 * k) * log (C_{2k}(2k) / C_{2k}(2k + 1)) ≤ 17`, yet
`halfIntervalLogStepSum (C_{2k}) (2 * k) ≥ k / 2 - 1 → +∞` (`C_{2k}(2 * k) / C_{2k}(k) → 0`).
Conversely, because `posTimeStepCorrelator` normalizes by `C(m)` rather than `C(m / 2)`, Section 14
below shows that a single-step ceiling at `m` suffices directly for continuous-time convergence
without any half-interval `[m / 2, m]` assumption. -/
noncomputable def twoExpLogConvexProfile (m n : ℕ) : ℝ :=
  Real.exp (-(n : ℝ)) + Real.exp (-3 * (m : ℝ) / 4 - (n : ℝ) / (m : ℝ))

theorem twoExpLogConvexProfile_pos_and_logConvex (m n : ℕ) :
    0 < twoExpLogConvexProfile m n ∧
      (twoExpLogConvexProfile m (n + 1)) ^ 2 ≤
        twoExpLogConvexProfile m n * twoExpLogConvexProfile m (n + 2) := by
  set u : ℝ := Real.exp (-(n : ℝ))
  set v : ℝ := Real.exp (-3 * (m : ℝ) / 4 - (n : ℝ) / (m : ℝ))
  set α : ℝ := Real.exp (-1)
  set β : ℝ := Real.exp (-(1 : ℝ) / (m : ℝ))
  have hu : 0 < u := Real.exp_pos _
  have hv : 0 < v := Real.exp_pos _
  have h0 : twoExpLogConvexProfile m n = u + v := rfl
  have h1 : twoExpLogConvexProfile m (n + 1) = α * u + β * v := by
    unfold twoExpLogConvexProfile
    dsimp only [u, v, α, β]
    rw [← Real.exp_add, ← Real.exp_add]
    push_cast
    congr 1
    · congr 1; ring
    · congr 1; ring
  have h2 : twoExpLogConvexProfile m (n + 2) = α ^ 2 * u + β ^ 2 * v := by
    unfold twoExpLogConvexProfile
    dsimp only [u, v, α, β]
    have hα2 : (Real.exp (-1)) ^ 2 = Real.exp (-2) := by
      rw [sq, ← Real.exp_add]; congr 1; norm_num
    have hβ2 : (Real.exp (-(1 : ℝ) / (m : ℝ))) ^ 2 = Real.exp (-(2 : ℝ) / (m : ℝ)) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [hα2, hβ2, ← Real.exp_add, ← Real.exp_add]
    push_cast
    congr 1
    · congr 1; ring
    · congr 1; ring
  refine ⟨by rw [h0]; linarith, ?_⟩
  rw [h0, h1, h2]
  have hdiff : (u + v) * (α ^ 2 * u + β ^ 2 * v) - (α * u + β * v) ^ 2 =
      (u * v) * (α - β) ^ 2 := by ring
  nlinarith [mul_nonneg (le_of_lt hu) (le_of_lt hv), sq_nonneg (α - β)]

theorem twoExpLogConvexProfile_rightStepBounded_but_halfIntervalLogStepSum_atTop :
    (∀ k : ℕ, 1 ≤ k →
      ((2 * k : ℕ) : ℝ) *
        Real.log (twoExpLogConvexProfile (2 * k) (2 * k) /
          twoExpLogConvexProfile (2 * k) (2 * k + 1)) ≤ 17) ∧
      (∀ k : ℕ, 1 ≤ k →
        (k : ℝ) / 2 - 1 ≤
          halfIntervalLogStepSum (twoExpLogConvexProfile (2 * k)) (2 * k)) ∧
      Tendsto
        (fun k : ℕ => halfIntervalLogStepSum (twoExpLogConvexProfile (2 * k)) (2 * k))
        atTop atTop ∧
      Tendsto
        (fun k : ℕ =>
          twoExpLogConvexProfile (2 * k) (2 * k) / twoExpLogConvexProfile (2 * k) k)
        atTop (nhds 0) := by
  have h2_le_exp1 : (2 : ℝ) ≤ Real.exp 1 := by
    have h := Real.add_one_le_exp (1 : ℝ)
    norm_num at h
    exact h
  have hright : ∀ k : ℕ, 1 ≤ k →
      ((2 * k : ℕ) : ℝ) *
        Real.log (twoExpLogConvexProfile (2 * k) (2 * k) /
          twoExpLogConvexProfile (2 * k) (2 * k + 1)) ≤ 17 := by
    intro k hk1
    by_cases hk2 : 2 ≤ k
    · have hkr_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have h2kr_pos : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have h2kr_eq : ((2 * k : ℕ) : ℝ) = 2 * (k : ℝ) := by push_cast; ring
      let x : ℝ := (k : ℝ) / 2 - 1
      have hx_nn : 0 ≤ x := by
        have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
        dsimp only [x]; linarith
      have hexp_quad : (x / 2 + 1) ^ 2 ≤ Real.exp x := by
        have h1 : x / 2 + 1 ≤ Real.exp (x / 2) := Real.add_one_le_exp (x / 2)
        have hsq : (x / 2 + 1) ^ 2 ≤ (Real.exp (x / 2)) ^ 2 :=
          pow_le_pow_left₀ (by linarith) h1 2
        have hexp2 : (Real.exp (x / 2)) ^ 2 = Real.exp x := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        rwa [hexp2] at hsq
      have hpoly : 2 * (k : ℝ) ≤ 16 * (x / 2 + 1) ^ 2 := by
        dsimp only [x]; nlinarith
      have h2k_le_exp : 2 * (k : ℝ) ≤ 16 * Real.exp x :=
        le_trans hpoly (mul_le_mul_of_nonneg_left hexp_quad (by norm_num))
      let B : ℝ := Real.exp (-3 * (k : ℝ) / 2 - 1)
      have hB_pos : 0 < B := Real.exp_pos _
      have hA_eq : Real.exp (-(2 * (k : ℝ))) = Real.exp (-x) * B := by
        change Real.exp (-(2 * (k : ℝ))) =
          Real.exp (-((k : ℝ) / 2 - 1)) * Real.exp (-3 * (k : ℝ) / 2 - 1)
        rw [← Real.exp_add]; congr 1; ring
      have hexp_neg_x : Real.exp (-x) ≤ (8 : ℝ) / (k : ℝ) := by
        rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos x),
          div_mul_eq_mul_div, one_le_div hkr_pos]
        linarith
      have hnum_eq : twoExpLogConvexProfile (2 * k) (2 * k) =
          Real.exp (-(2 * (k : ℝ))) + B := by
        unfold twoExpLogConvexProfile
        rw [h2kr_eq]
        congr 2
        have hne : (2 * (k : ℝ)) ≠ 0 := ne_of_gt (by positivity)
        field_simp [hne]
        ring
      have hnum_le : twoExpLogConvexProfile (2 * k) (2 * k) ≤
          Real.exp ((8 : ℝ) / (k : ℝ)) * B := by
        rw [hnum_eq, hA_eq]
        have h1 : Real.exp (-x) * B + B = ((8 : ℝ) / (k : ℝ) + 1 - ((8 : ℝ) / (k : ℝ) - Real.exp (-x))) * B := by
          ring
        have h2 : Real.exp (-x) + 1 ≤ Real.exp ((8 : ℝ) / (k : ℝ)) :=
          le_trans (by linarith) (Real.add_one_le_exp ((8 : ℝ) / (k : ℝ)))
        nlinarith
      have hden_ge : Real.exp (-(1 : ℝ) / (2 * (k : ℝ))) * B ≤
          twoExpLogConvexProfile (2 * k) (2 * k + 1) := by
        unfold twoExpLogConvexProfile
        have hpos1 : 0 < Real.exp (-(((2 * k + 1 : ℕ) : ℝ))) := Real.exp_pos _
        have hsecond :
            Real.exp (-3 * ((2 * k : ℕ) : ℝ) / 4 - ((2 * k + 1 : ℕ) : ℝ) / ((2 * k : ℕ) : ℝ)) =
              Real.exp (-(1 : ℝ) / (2 * (k : ℝ))) * B := by
          change Real.exp (-3 * ((2 * k : ℕ) : ℝ) / 4 - ((2 * k + 1 : ℕ) : ℝ) / ((2 * k : ℕ) : ℝ)) =
            Real.exp (-(1 : ℝ) / (2 * (k : ℝ))) * Real.exp (-3 * (k : ℝ) / 2 - 1)
          rw [← Real.exp_add, h2kr_eq]
          push_cast
          congr 1
          have hne : (k : ℝ) ≠ 0 := ne_of_gt hkr_pos
          field_simp [hne]
          ring
        rw [hsecond]
        linarith
      have hden_pos : 0 < twoExpLogConvexProfile (2 * k) (2 * k + 1) :=
        (twoExpLogConvexProfile_pos_and_logConvex (2 * k) (2 * k + 1)).1
      have hnum_pos : 0 < twoExpLogConvexProfile (2 * k) (2 * k) :=
        (twoExpLogConvexProfile_pos_and_logConvex (2 * k) (2 * k)).1
      have hdiv_le :
          twoExpLogConvexProfile (2 * k) (2 * k) /
            twoExpLogConvexProfile (2 * k) (2 * k + 1) ≤
            Real.exp ((17 : ℝ) / (2 * (k : ℝ))) := by
        calc
          twoExpLogConvexProfile (2 * k) (2 * k) /
              twoExpLogConvexProfile (2 * k) (2 * k + 1)
              ≤ (Real.exp ((8 : ℝ) / (k : ℝ)) * B) /
                  (Real.exp (-(1 : ℝ) / (2 * (k : ℝ))) * B) :=
                div_le_div₀ (by positivity) hnum_le
                  (mul_pos (Real.exp_pos _) hB_pos) hden_ge
          _ = Real.exp ((8 : ℝ) / (k : ℝ)) / Real.exp (-(1 : ℝ) / (2 * (k : ℝ))) :=
                mul_div_mul_right _ _ (ne_of_gt hB_pos)
          _ = Real.exp ((17 : ℝ) / (2 * (k : ℝ))) := by
                rw [← Real.exp_sub]
                congr 1
                have hne : (k : ℝ) ≠ 0 := ne_of_gt hkr_pos
                field_simp [hne]
                ring
      have hlog_le :
          Real.log (twoExpLogConvexProfile (2 * k) (2 * k) /
            twoExpLogConvexProfile (2 * k) (2 * k + 1)) ≤ (17 : ℝ) / (2 * (k : ℝ)) := by
        have h := Real.log_le_log (div_pos hnum_pos hden_pos) hdiv_le
        rwa [Real.log_exp] at h
      calc
        ((2 * k : ℕ) : ℝ) *
            Real.log (twoExpLogConvexProfile (2 * k) (2 * k) /
              twoExpLogConvexProfile (2 * k) (2 * k + 1))
            ≤ (2 * (k : ℝ)) * ((17 : ℝ) / (2 * (k : ℝ))) := by
              rw [h2kr_eq]
              exact mul_le_mul_of_nonneg_left hlog_le (by positivity)
        _ = 17 := mul_div_cancel₀ 17 (ne_of_gt (by positivity))
    · have hk_eq1 : k = 1 := by omega
      subst hk_eq1
      have hnum_le : twoExpLogConvexProfile 2 2 ≤ Real.exp (-1) := by
        unfold twoExpLogConvexProfile
        push_cast
        have hle1 : Real.exp (-3 * (2 : ℝ) / 4 - (2 : ℝ) / (2 : ℝ)) ≤ Real.exp (-2) :=
          Real.exp_le_exp.mpr (by norm_num)
        calc
          Real.exp (-2) + Real.exp (-3 * (2 : ℝ) / 4 - (2 : ℝ) / (2 : ℝ))
              ≤ 2 * Real.exp (-2) := by linarith
          _ ≤ Real.exp 1 * Real.exp (-2) :=
              mul_le_mul_of_nonneg_right h2_le_exp1 (le_of_lt (Real.exp_pos _))
          _ = Real.exp (-1) := by rw [← Real.exp_add]; congr 1; norm_num
      have hden_ge : Real.exp (-3) ≤ twoExpLogConvexProfile 2 3 := by
        unfold twoExpLogConvexProfile
        push_cast
        have : 0 < Real.exp (-3 * (2 : ℝ) / 4 - (3 : ℝ) / (2 : ℝ)) := Real.exp_pos _
        linarith
      have hnum_pos := (twoExpLogConvexProfile_pos_and_logConvex 2 2).1
      have hden_pos := (twoExpLogConvexProfile_pos_and_logConvex 2 3).1
      have hdiv_le : twoExpLogConvexProfile 2 2 / twoExpLogConvexProfile 2 3 ≤ Real.exp 2 := by
        calc
          twoExpLogConvexProfile 2 2 / twoExpLogConvexProfile 2 3
              ≤ Real.exp (-1) / Real.exp (-3) :=
                div_le_div₀ (le_of_lt (Real.exp_pos _)) hnum_le (Real.exp_pos _) hden_ge
          _ = Real.exp 2 := by rw [← Real.exp_sub]; congr 1; norm_num
      have hlog_le :
          Real.log (twoExpLogConvexProfile 2 2 / twoExpLogConvexProfile 2 3) ≤ 2 := by
        have h := Real.log_le_log (div_pos hnum_pos hden_pos) hdiv_le
        rwa [Real.log_exp] at h
      push_cast
      linarith
  have hhalf_ge : ∀ k : ℕ, 1 ≤ k →
      (k : ℝ) / 2 - 1 ≤
        halfIntervalLogStepSum (twoExpLogConvexProfile (2 * k)) (2 * k) := by
    intro k hk1
    rw [halfIntervalLogStepSum_eq_log_div (twoExpLogConvexProfile (2 * k)) (2 * k)
      (fun d _ => (twoExpLogConvexProfile_pos_and_logConvex (2 * k) _).1)]
    have hdiv2 : 2 * k / 2 = k := Nat.mul_div_right k (by decide : 0 < 2)
    rw [hdiv2]
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hCk_ge : Real.exp (-(k : ℝ)) ≤ twoExpLogConvexProfile (2 * k) k := by
      unfold twoExpLogConvexProfile
      have : 0 < Real.exp (-3 * ((2 * k : ℕ) : ℝ) / 4 - (k : ℝ) / ((2 * k : ℕ) : ℝ)) :=
        Real.exp_pos _
      linarith
    have hC2k_le : twoExpLogConvexProfile (2 * k) (2 * k) ≤
        Real.exp (1 - 3 * (k : ℝ) / 2) := by
      unfold twoExpLogConvexProfile
      have h2kr : ((2 * k : ℕ) : ℝ) = 2 * (k : ℝ) := by push_cast; ring
      rw [h2kr]
      have he1 : Real.exp (-(2 * (k : ℝ))) ≤ Real.exp (-3 * (k : ℝ) / 2) :=
        Real.exp_le_exp.mpr (by linarith)
      have he2 : Real.exp (-3 * (2 * (k : ℝ)) / 4 - (2 * (k : ℝ)) / (2 * (k : ℝ))) ≤
          Real.exp (-3 * (k : ℝ) / 2) := by
        refine Real.exp_le_exp.mpr ?_
        have hne : (2 * (k : ℝ)) ≠ 0 := ne_of_gt (by positivity)
        have hdiv1 : (2 * (k : ℝ)) / (2 * (k : ℝ)) = 1 := div_self hne
        rw [hdiv1]
        linarith
      calc
        Real.exp (-(2 * (k : ℝ))) +
            Real.exp (-3 * (2 * (k : ℝ)) / 4 - (2 * (k : ℝ)) / (2 * (k : ℝ)))
            ≤ 2 * Real.exp (-3 * (k : ℝ) / 2) := by linarith
        _ ≤ Real.exp 1 * Real.exp (-3 * (k : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right h2_le_exp1 (le_of_lt (Real.exp_pos _))
        _ = Real.exp (1 - 3 * (k : ℝ) / 2) := by rw [← Real.exp_add]; congr 1; ring
    have hC2k_pos := (twoExpLogConvexProfile_pos_and_logConvex (2 * k) (2 * k)).1
    have hratio_ge :
        Real.exp ((k : ℝ) / 2 - 1) ≤
          twoExpLogConvexProfile (2 * k) k / twoExpLogConvexProfile (2 * k) (2 * k) := by
      calc
        Real.exp ((k : ℝ) / 2 - 1)
            = Real.exp (-(k : ℝ)) / Real.exp (1 - 3 * (k : ℝ) / 2) := by
              rw [← Real.exp_sub]; congr 1; ring
        _ ≤ twoExpLogConvexProfile (2 * k) k / twoExpLogConvexProfile (2 * k) (2 * k) :=
              div_le_div₀ (le_of_lt (lt_of_lt_of_le (Real.exp_pos _) hCk_ge))
                hCk_ge hC2k_pos hC2k_le
    have hlog_ge := Real.log_le_log (Real.exp_pos _) hratio_ge
    rwa [Real.log_exp] at hlog_ge
  have hsum_top :
      Tendsto
        (fun k : ℕ => halfIntervalLogStepSum (twoExpLogConvexProfile (2 * k)) (2 * k))
        atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro B
    filter_upwards [Filter.eventually_ge_atTop (max 1 (Nat.ceil (2 * (B + 1))))] with k hk
    have hk1 : 1 ≤ k := le_trans (le_max_left _ _) hk
    have hkB : 2 * (B + 1) ≤ (k : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hk)
    linarith [hhalf_ge k hk1]
  have hrat_zero :
      Tendsto
        (fun k : ℕ =>
          twoExpLogConvexProfile (2 * k) (2 * k) / twoExpLogConvexProfile (2 * k) k)
        atTop (nhds 0) := by
    have hexp_zero :
        Tendsto (fun k : ℕ => Real.exp (-(halfIntervalLogStepSum
          (twoExpLogConvexProfile (2 * k)) (2 * k)))) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp hsum_top)
    refine hexp_zero.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k _
    rw [halfIntervalLogStepSum_eq_log_div (twoExpLogConvexProfile (2 * k)) (2 * k)
      (fun d _ => (twoExpLogConvexProfile_pos_and_logConvex (2 * k) _).1)]
    have hdiv2 : 2 * k / 2 = k := Nat.mul_div_right k (by decide : 0 < 2)
    rw [hdiv2, Real.exp_neg,
      Real.exp_log (div_pos
        (twoExpLogConvexProfile_pos_and_logConvex (2 * k) k).1
        (twoExpLogConvexProfile_pos_and_logConvex (2 * k) (2 * k)).1),
      inv_div]
  exact ⟨hright, hhalf_ge, hsum_top, hrat_zero⟩

/-! ## Section 14: Half-Interval-Free Direct Single-Step Continuous-Time Bridge (`K((t - s) + a)`
Equicontinuity at Reference Time `δ`) and Doubled-Reference (`2 * δ`) Unified `OSQuotientSpace`
Corollary -/

/-- **Direct Reference-Time Single-Step Propagation and `K((t - s) + a)` Continuous-Time
Equicontinuity (Half-Interval-Free)**:
Because `posTimeStepCorrelator N L β O m a t = C(m + ⌊max(t, 0) / a⌋) / C(m)` normalizes directly
by `C(m)` without referencing `C(m / 2)`, inputting the single-step lower bound
`exp(-K * a) * C(m) ≤ C(m + 1)` (`0 ≤ K`, `0 < a`, `0 < C(m)`) at the reference slice `m` propagates
by unit-step OS log-convexity to every future slice `m + d + 1 ≤ M` and bounds the variation of
`posTimeStepCorrelator` on `[0, ∞)` by `K * ((t - s) + a)` without any `[m / 2, m]` half-interval
assumption. -/
theorem sliceConnectedCorrelator_posTime_uniform_step_and_equicontinuity_of_singleStep {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    {β : ℝ} (hβ : 0 ≤ β) {O : GaugeConfig N L → ℝ} (hO : IsZeroSliceSpatialObservable O)
    (hO_gauge : ∀ (g : Site4D L → SUN N) (U : GaugeConfig N L), O (gaugeTransform g U) = O U)
    (hO_cont : Continuous O) (m : ℕ)
    {K a : ℝ} (hK : 0 ≤ K) (ha : 0 < a)
    (hCm_pos : 0 < sliceConnectedCorrelator N L β O m)
    (hstep0 : Real.exp (-K * a) * sliceConnectedCorrelator N L β O m ≤
      sliceConnectedCorrelator N L β O (m + 1)) :
    let C := sliceConnectedCorrelator N L β O
    (∀ d : ℕ, m + d + 1 ≤ M → Real.exp (-K * a) * C (m + d) ≤ C (m + d + 1)) ∧
      (∀ {d₁ d₂ : ℕ}, d₁ ≤ d₂ → m + d₂ ≤ M →
        0 ≤ C (m + d₁) / C m - C (m + d₂) / C m ∧
          C (m + d₁) / C m - C (m + d₂) / C m ≤ (K * a) * ((d₂ - d₁ : ℕ) : ℝ)) ∧
      (∀ {s t : ℝ}, 0 ≤ s → s ≤ t → m + Nat.floor (t / a) ≤ M →
        0 ≤ posTimeStepCorrelator N L β O m a s - posTimeStepCorrelator N L β O m a t ∧
          posTimeStepCorrelator N L β O m a s - posTimeStepCorrelator N L β O m a t ≤
            K * ((t - s) + a)) := by
  let C : ℕ → ℝ := sliceConnectedCorrelator N L β O
  let η : ℝ := K * a
  have hη_nn : 0 ≤ η := mul_nonneg hK (le_of_lt ha)
  have hneg_eq : -K * a = -η := by dsimp [η]; ring
  have hr₀_pos : 0 < Real.exp (-η) := Real.exp_pos _
  have hstep0' : Real.exp (-η) * C m ≤ C (m + 1) := by rwa [← hneg_eq]
  have hstep_all : ∀ d : ℕ, m + d ≤ M →
      0 < C (m + d) ∧ (m + d + 1 ≤ M → Real.exp (-η) * C (m + d) ≤ C (m + d + 1)) := by
    intro d
    induction d with
    | zero =>
        intro _
        simp only [Nat.add_zero]
        exact ⟨hCm_pos, fun _ => hstep0'⟩
    | succ d ih =>
        intro hmd1
        rcases ih (by omega) with ⟨hCd_pos, hstep_d⟩
        have hle_d : Real.exp (-η) * C (m + d) ≤ C (m + d + 1) := hstep_d hmd1
        have hCd1_pos : 0 < C (m + d + 1) := lt_of_lt_of_le (mul_pos hr₀_pos hCd_pos) hle_d
        refine ⟨hCd1_pos, fun hmd2 => ?_⟩
        have hlc := sliceConnectedCorrelator_unit_logConvex heven hM2 hβ hO hO_gauge hO_cont
          (τ := m + d + 1) (by omega) (by omega)
        change (C (m + d + 1)) ^ 2 ≤ C (m + d) * C (m + d + 2) at hlc
        have hmul : C (m + d) * (Real.exp (-η) * C (m + d + 1)) ≤
            C (m + d) * C (m + d + 2) := by
          calc
            C (m + d) * (Real.exp (-η) * C (m + d + 1))
                = (Real.exp (-η) * C (m + d)) * C (m + d + 1) := by ring
            _ ≤ C (m + d + 1) * C (m + d + 1) :=
                  mul_le_mul_of_nonneg_right hle_d (le_of_lt hCd1_pos)
            _ = (C (m + d + 1)) ^ 2 := (sq _).symm
            _ ≤ C (m + d) * C (m + d + 2) := hlc
        exact le_of_mul_le_mul_left hmul hCd_pos
  have hstep_only : ∀ d : ℕ, m + d + 1 ≤ M → Real.exp (-K * a) * C (m + d) ≤ C (m + d + 1) := by
    intro d hd
    rw [hneg_eq]
    exact (hstep_all d (by omega)).2 hd
  have h1_sub_exp : 1 - Real.exp (-η) ≤ η := by
    have h := Real.add_one_le_exp (-η)
    linarith
  have hunit_var : ∀ d : ℕ, m + d + 1 ≤ M →
      C (m + d) / C m - C (m + d + 1) / C m ≤ η := by
    intro d hd
    have hCd_le_Cm : C (m + d) ≤ C m :=
      sliceConnectedCorrelator_unit_antitone heven hM2 hβ hO hO_gauge hO_cont
        (Nat.le_add_right m d) (by omega)
    have hCd_nn : 0 ≤ C (m + d) := le_of_lt (hstep_all d (by omega)).1
    have hdiff : C (m + d) - C (m + d + 1) ≤ η * C m := by
      have h1 : C (m + d) - C (m + d + 1) ≤ (1 - Real.exp (-η)) * C (m + d) := by
        have hs := (hstep_all d (by omega)).2 hd
        linarith
      have h2 : (1 - Real.exp (-η)) * C (m + d) ≤ η * C (m + d) :=
        mul_le_mul_of_nonneg_right h1_sub_exp hCd_nn
      have h3 : η * C (m + d) ≤ η * C m :=
        mul_le_mul_of_nonneg_left hCd_le_Cm hη_nn
      exact le_trans h1 (le_trans h2 h3)
    rw [← sub_div]
    exact (div_le_iff₀ hCm_pos).mpr hdiff
  have hdisc_var : ∀ {d₁ d₂ : ℕ}, d₁ ≤ d₂ → m + d₂ ≤ M →
      0 ≤ C (m + d₁) / C m - C (m + d₂) / C m ∧
        C (m + d₁) / C m - C (m + d₂) / C m ≤ η * ((d₂ - d₁ : ℕ) : ℝ) := by
    intro d₁ d₂ hd12 hm2M
    have hanti : C (m + d₂) ≤ C (m + d₁) :=
      sliceConnectedCorrelator_unit_antitone heven hM2 hβ hO hO_gauge hO_cont
        (by omega) hm2M
    refine ⟨sub_nonneg.mpr (div_le_div_of_nonneg_right hanti (le_of_lt hCm_pos)), ?_⟩
    have haux : ∀ k : ℕ, m + (d₁ + k) ≤ M →
        C (m + d₁) / C m - C (m + (d₁ + k)) / C m ≤ η * (k : ℝ) := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
          intro hmkM
          have hk_le : C (m + d₁) / C m - C (m + (d₁ + k)) / C m ≤ η * (k : ℝ) :=
            ih (by omega)
          have hstep_k : C (m + (d₁ + k)) / C m - C (m + (d₁ + k) + 1) / C m ≤ η :=
            hunit_var (d₁ + k) (by omega)
          rw [show m + (d₁ + (k + 1)) = m + (d₁ + k) + 1 by omega]
          push_cast
          linarith
    have hd2_eq : m + (d₁ + (d₂ - d₁)) = m + d₂ := by omega
    have hres := haux (d₂ - d₁) (by omega)
    rwa [hd2_eq] at hres
  refine ⟨hstep_only, hdisc_var, ?_⟩
  intro s t hs hst hflM
  unfold posTimeStepCorrelator
  rw [max_eq_left hs, max_eq_left (le_trans hs hst)]
  have hfl_le : Nat.floor (s / a) ≤ Nat.floor (t / a) :=
    Nat.floor_mono (div_le_div_of_nonneg_right hst (le_of_lt ha))
  rcases hdisc_var hfl_le hflM with ⟨hnn, hle_disc⟩
  refine ⟨hnn, le_trans hle_disc ?_⟩
  have hfl_s : s / a - 1 < (Nat.floor (s / a) : ℝ) :=
    sub_lt_iff_lt_add.mpr (Nat.lt_floor_add_one (s / a))
  have hfl_t : (Nat.floor (t / a) : ℝ) ≤ t / a :=
    Nat.floor_le (div_nonneg (le_trans hs hst) (le_of_lt ha))
  have hsub_cast :
      ((Nat.floor (t / a) - Nat.floor (s / a) : ℕ) : ℝ) ≤ ((t - s) + a) / a := by
    rw [Nat.cast_sub hfl_le]
    have hdiff_lt : (Nat.floor (t / a) : ℝ) - (Nat.floor (s / a) : ℝ) ≤ t / a - (s / a - 1) := by
      linarith
    have heq_rhs : t / a - (s / a - 1) = ((t - s) + a) / a := by
      field_simp [ne_of_gt ha]; ring
    rwa [heq_rhs] at hdiff_lt
  calc
    η * ((Nat.floor (t / a) - Nat.floor (s / a) : ℕ) : ℝ)
        ≤ η * (((t - s) + a) / a) := mul_le_mul_of_nonneg_left hsub_cast hη_nn
    _ = K * ((t - s) + a) := by
        dsimp only [η]
        field_simp [ne_of_gt ha]

/-- **Slab-Contraction-Free Continuous-Time Positive-Time Compactness Directly from a Single-Step
Effective-Mass Ceiling at `t = m_k` (Half-Interval-Free)**:
Replaces `hhalf_ratio` in `exists_subseq_continuousTime_positiveTimeOrigin_compactness_of_halfIntervalRatio`
with the strictly weaker single-step lower bound
`exp(-K * twoLoopLatticeSpacing N Λ_L (βseq k)) * C_k(m_k) ≤ C_k(m_k + 1)` (`0 ≤ K`), extracting a
subsequence `φ` and a `K`-Lipschitz continuous-time limit `H_cont : ℝ → ℝ` (`H_cont t = 1` for
`t ≤ 0`, `0 ≤ H_cont s - H_cont t ≤ K * (t - s)` for `0 ≤ s ≤ t`, factor-2-free) converging
uniformly on every compact `[0, T]` and satisfying all-order `IsStieltjesHankelPositiveCorrelator`
on every continuum mesh `Δt > 0`. -/
theorem exists_subseq_continuousTime_positiveTimeOrigin_compactness_of_singleStep
    {N : ℕ} (hN : 2 ≤ N) {Λ_L δ K : ℝ}
    (hΛ : 0 < Λ_L) (hδ : 0 < δ) (hK : 0 ≤ K)
    (Lseq : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (Lseq k μ)]
    (Mseq : ℕ → ℕ) (heven : ∀ k, Lseq k 0 = 2 * Mseq k)
    (βseq : ℕ → ℝ) (hβ_top : Tendsto βseq atTop atTop)
    (hphys_vol : ∀ μ : Fin 4,
      Tendsto (fun k => (Lseq k μ : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) atTop atTop)
    (mseq : ℕ → ℕ)
    (hmesh : Tendsto (fun k => (mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k))
      atTop (nhds δ))
    (Oseq : ∀ k, GaugeConfig N (Lseq k) → ℝ)
    (hO : ∀ k, IsZeroSliceSpatialObservable (Oseq k))
    (hO_gauge : ∀ (k : ℕ) (g : Site4D (Lseq k) → SUN N) (U : GaugeConfig N (Lseq k)),
      Oseq k (gaugeTransform g U) = Oseq k U)
    (hO_cont : ∀ k, Continuous (Oseq k))
    (hCm_pos : ∀ᶠ k in atTop,
      0 < sliceConnectedCorrelator N (Lseq k) (βseq k) (Oseq k) (mseq k))
    (hsingle_step : ∀ᶠ k in atTop,
      Real.exp (-K * twoLoopLatticeSpacing N Λ_L (βseq k)) *
        sliceConnectedCorrelator N (Lseq k) (βseq k) (Oseq k) (mseq k) ≤
      sliceConnectedCorrelator N (Lseq k) (βseq k) (Oseq k) (mseq k + 1)) :
    ∃ (φ : ℕ → ℕ) (H_cont : ℝ → ℝ),
      StrictMono φ ∧
      (∀ t : ℝ, t ≤ 0 → H_cont t = 1) ∧
      (∀ {s t : ℝ}, 0 ≤ s → s ≤ t →
        0 ≤ H_cont s - H_cont t ∧
          H_cont s - H_cont t ≤ K * (t - s)) ∧
      (∀ T : ℝ, 0 ≤ T → ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
        ∀ t ∈ Set.Icc (0 : ℝ) T,
          |posTimeStepCorrelator N (Lseq (φ j)) (βseq (φ j)) (Oseq (φ j)) (mseq (φ j))
            (twoLoopLatticeSpacing N Λ_L (βseq (φ j))) t - H_cont t| < ε) ∧
      (∀ n : ℕ,
        Tendsto
          (fun j =>
            sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j)) (Oseq (φ j))
                ((n + 1) * mseq (φ j)) /
              sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j)) (Oseq (φ j)) (mseq (φ j)))
          atTop (nhds (H_cont ((n : ℝ) * δ)))) ∧
      (∀ Δt : ℝ, 0 < Δt →
        IsStieltjesHankelPositiveCorrelator (fun n : ℕ => H_cont ((n : ℝ) * Δt))) := by
  have hN1 : 1 ≤ N := by omega
  let aseq : ℕ → ℝ := fun k => twoLoopLatticeSpacing N Λ_L (βseq k)
  have ha0 : Tendsto aseq atTop (nhds 0) :=
    (tendsto_twoLoopLatticeSpacing_zero hN1 hΛ).comp hβ_top
  have ha_pos_ev : ∀ᶠ k in atTop, 0 < aseq k :=
    (hβ_top.eventually_gt_atTop 0).mono fun k hβk => twoLoopLatticeSpacing_pos hN1 hΛ hβk
  have hMa_top : Tendsto (fun k => (Mseq k : ℝ) * aseq k) atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro B
    filter_upwards [(hphys_vol 0).eventually_ge_atTop (2 * B)] with k hk
    have hL0 : (Lseq k 0 : ℝ) * aseq k = 2 * ((Mseq k : ℝ) * aseq k) := by
      rw [heven k]; push_cast; ring
    linarith
  have hM2_ev : ∀ᶠ k in atTop, 2 ≤ Mseq k := by
    filter_upwards [hMa_top.eventually_ge_atTop 2,
      ha0.eventually (gt_mem_nhds zero_lt_one)] with k hkM hka1
    have hle : (2 : ℝ) ≤ (Mseq k : ℝ) * 1 :=
      le_trans hkM (mul_le_mul_of_nonneg_left (le_of_lt hka1) (Nat.cast_nonneg _))
    exact_mod_cast (show (2 : ℝ) ≤ (Mseq k : ℝ) by linarith)
  have hhor_time : ∀ T : ℝ, 0 ≤ T → ∀ᶠ k in atTop,
      mseq k + Nat.floor (T / aseq k) + 2 ≤ Mseq k := by
    intro T hT
    filter_upwards [hmesh.eventually (gt_mem_nhds (by linarith : δ < δ + 1)),
      ha0.eventually (gt_mem_nhds zero_lt_one),
      hMa_top.eventually_ge_atTop (δ + T + 4),
      ha_pos_ev] with k hkm hka1 hkMa hkap
    have hfl : (Nat.floor (T / aseq k) : ℝ) * aseq k ≤ T :=
      (le_div_iff₀ hkap).mp (Nat.floor_le (div_nonneg hT (le_of_lt hkap)))
    have hprod : ((mseq k + Nat.floor (T / aseq k) + 2 : ℕ) : ℝ) * aseq k ≤
        (Mseq k : ℝ) * aseq k := by
      push_cast; rw [add_mul, add_mul]; dsimp only [aseq] at *; linarith
    exact_mod_cast le_of_mul_le_mul_right hprod hkap
  let Hk : ℕ → ℝ → ℝ := fun k t =>
    posTimeStepCorrelator N (Lseq k) (βseq k) (Oseq k) (mseq k) (aseq k) t
  let qRat : ℕ × ℕ → ℝ := fun idx => (idx.1 : ℝ) / ((idx.2 : ℝ) + 1)
  have hqRat_nn : ∀ idx : ℕ × ℕ, 0 ≤ qRat idx := fun idx => by dsimp [qRat]; positivity
  let xclamp : ℕ → (ℕ × ℕ → ℝ) := fun k idx => max 0 (min 1 (Hk k (qRat idx)))
  let Kset : Set (ℕ × ℕ → ℝ) := Set.univ.pi fun _ : ℕ × ℕ => Set.Icc (0 : ℝ) 1
  have hK_compact : IsCompact Kset := isCompact_univ_pi fun _ => isCompact_Icc
  have hx_mem : ∀ k : ℕ, xclamp k ∈ Kset := fun k idx _ =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  obtain ⟨Hq, hHq_mem, φ, hφ_mono, hφ_lim⟩ := hK_compact.tendsto_subseq hx_mem
  have hHq_bounds : ∀ idx : ℕ × ℕ, 0 ≤ Hq idx ∧ Hq idx ≤ 1 :=
    fun idx => hHq_mem idx (Set.mem_univ _)
  have hclamp_lim : ∀ idx : ℕ × ℕ, Tendsto (fun j => xclamp (φ j) idx) atTop (nhds (Hq idx)) :=
    tendsto_pi_nhds.mp hφ_lim
  have hHk_bounds_ev : ∀ T : ℝ, 0 ≤ T → ∀ᶠ k in atTop,
      ∀ t ∈ Set.Icc (0 : ℝ) T, 0 ≤ Hk k t ∧ Hk k t ≤ 1 := by
    intro T hT
    filter_upwards [hM2_ev, hβ_top.eventually_gt_atTop 0,
      hCm_pos, ha_pos_ev, hhor_time T hT]
      with k hM2k hβk hCmp hkap hhor t ht
    have hfl_le : Nat.floor (t / aseq k) ≤ Nat.floor (T / aseq k) :=
      Nat.floor_mono (div_le_div_of_nonneg_right ht.2 (le_of_lt hkap))
    dsimp only [Hk, posTimeStepCorrelator]
    rw [max_eq_left ht.1]
    have hnn := sliceConnectedCorrelator_nonneg_all_times
      (heven k) hM2k (le_of_lt hβk) (hO k) (hO_gauge k) (hO_cont k)
      (mseq k + Nat.floor (t / aseq k))
    have hanti := sliceConnectedCorrelator_unit_antitone
      (heven k) hM2k (le_of_lt hβk) (hO k) (hO_gauge k) (hO_cont k)
      (Nat.le_add_right (mseq k) (Nat.floor (t / aseq k))) (by omega)
    exact ⟨div_nonneg hnn (le_of_lt hCmp), (div_le_one hCmp).mpr hanti⟩
  have hHq_lim : ∀ idx : ℕ × ℕ,
      Tendsto (fun j => Hk (φ j) (qRat idx)) atTop (nhds (Hq idx)) := by
    intro idx
    have hev_eq : ∀ᶠ j in atTop, xclamp (φ j) idx = Hk (φ j) (qRat idx) := by
      filter_upwards [hφ_mono.tendsto_atTop.eventually
        (hHk_bounds_ev (qRat idx) (hqRat_nn idx))] with j hj
      rcases hj (qRat idx) ⟨hqRat_nn idx, le_rfl⟩ with ⟨h0, h1⟩
      dsimp only [xclamp]
      rw [min_eq_right h1, max_eq_right h0]
    exact (hclamp_lim idx).congr' hev_eq
  have hHq_zero : Hq (0, 0) = 1 := by
    have hq0 : qRat (0, 0) = 0 := by simp [qRat]
    have hev1 : ∀ᶠ j in atTop, Hk (φ j) (qRat (0, 0)) = 1 := by
      filter_upwards [hφ_mono.tendsto_atTop.eventually hCm_pos] with j hCmp
      dsimp only [Hk, posTimeStepCorrelator]
      rw [hq0, max_self, zero_div, Nat.floor_zero, Nat.add_zero]
      exact div_self (ne_of_gt hCmp)
    exact tendsto_nhds_unique (hHq_lim (0, 0))
      (tendsto_const_nhds.congr' (hev1.mono fun _ h => h.symm))
  have hHq_lip : ∀ {idx₁ idx₂ : ℕ × ℕ}, qRat idx₁ ≤ qRat idx₂ →
      0 ≤ Hq idx₁ - Hq idx₂ ∧ Hq idx₁ - Hq idx₂ ≤ K * (qRat idx₂ - qRat idx₁) := by
    intro idx₁ idx₂ hq12
    have hdiff_lim : Tendsto (fun j => Hk (φ j) (qRat idx₁) - Hk (φ j) (qRat idx₂))
        atTop (nhds (Hq idx₁ - Hq idx₂)) :=
      (hHq_lim idx₁).sub (hHq_lim idx₂)
    have hrhs_lim :
        Tendsto (fun j => K * ((qRat idx₂ - qRat idx₁) + aseq (φ j)))
          atTop (nhds (K * (qRat idx₂ - qRat idx₁))) := by
      have ha_sub : Tendsto (fun j => (qRat idx₂ - qRat idx₁) + aseq (φ j))
          atTop (nhds ((qRat idx₂ - qRat idx₁) + 0)) :=
        tendsto_const_nhds.add (ha0.comp hφ_mono.tendsto_atTop)
      rw [add_zero] at ha_sub
      exact ha_sub.const_mul K
    have hev_step : ∀ᶠ j in atTop,
        0 ≤ Hk (φ j) (qRat idx₁) - Hk (φ j) (qRat idx₂) ∧
          Hk (φ j) (qRat idx₁) - Hk (φ j) (qRat idx₂) ≤
            K * ((qRat idx₂ - qRat idx₁) + aseq (φ j)) := by
      filter_upwards [hφ_mono.tendsto_atTop.eventually
        (hM2_ev.and ((hβ_top.eventually_gt_atTop 0).and
          (hCm_pos.and (hsingle_step.and
            (ha_pos_ev.and (hhor_time (qRat idx₂) (hqRat_nn idx₂)))))))]
        with j ⟨hM2j, hβj, hCmp, hstj, hkap, hhor⟩
      exact (sliceConnectedCorrelator_posTime_uniform_step_and_equicontinuity_of_singleStep
        (heven (φ j)) hM2j (le_of_lt hβj) (hO (φ j)) (hO_gauge (φ j)) (hO_cont (φ j))
        (mseq (φ j)) hK hkap hCmp hstj).2.2 (hqRat_nn idx₁) hq12 (by omega)
    exact ⟨ge_of_tendsto hdiff_lim (hev_step.mono fun _ h => h.1),
      le_of_tendsto_of_tendsto hdiff_lim hrhs_lim (hev_step.mono fun _ h => h.2)⟩
  let Sset : ℝ → Set ℝ := fun t => Hq '' { idx : ℕ × ℕ | qRat idx ≤ max t 0 }
  let H_cont : ℝ → ℝ := fun t => sInf (Sset t)
  have hS_ne : ∀ t : ℝ, (Sset t).Nonempty := fun t =>
    ⟨Hq (0, 0), (0, 0), by change qRat (0, 0) ≤ max t 0; simp [qRat], rfl⟩
  have hS_bdd : ∀ t : ℝ, BddBelow (Sset t) := fun t =>
    ⟨0, by rintro _ ⟨idx, _, rfl⟩; exact (hHq_bounds idx).1⟩
  have hH_nonpos : ∀ t : ℝ, t ≤ 0 → H_cont t = 1 := by
    intro t ht
    have hmax : max t 0 = 0 := max_eq_right ht
    apply le_antisymm
    · refine le_trans (csInf_le (hS_bdd t) ⟨(0, 0), ?_, rfl⟩) (le_of_eq hHq_zero)
      change qRat (0, 0) ≤ max t 0; simp [qRat, hmax]
    · refine le_csInf (hS_ne t) ?_
      rintro _ ⟨idx, hidx, rfl⟩
      change qRat idx ≤ max t 0 at hidx
      rw [hmax] at hidx
      have hq_eq0 : qRat idx = qRat (0, 0) := by
        have h00 : qRat (0, 0) = 0 := by simp [qRat]
        linarith [hqRat_nn idx]
      have h1 := (hHq_lip (le_of_eq hq_eq0)).2
      have h2 := (hHq_lip (le_of_eq hq_eq0.symm)).2
      rw [hq_eq0, sub_self, mul_zero] at h1 h2
      linarith [hHq_zero]
  have hH_on_rat : ∀ idx₀ : ℕ × ℕ, H_cont (qRat idx₀) = Hq idx₀ := by
    intro idx₀
    apply le_antisymm
    · exact csInf_le (hS_bdd _) ⟨idx₀, by
        change qRat idx₀ ≤ max (qRat idx₀) 0; rw [max_eq_left (hqRat_nn idx₀)], rfl⟩
    · refine le_csInf (hS_ne _) ?_
      rintro _ ⟨idx, hidx, rfl⟩
      change qRat idx ≤ max (qRat idx₀) 0 at hidx
      rw [max_eq_left (hqRat_nn idx₀)] at hidx
      linarith [(hHq_lip hidx).1]
  have hH_lip : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t →
      0 ≤ H_cont s - H_cont t ∧ H_cont s - H_cont t ≤ K * (t - s) := by
    intro s t hs hst
    have ht_nn : 0 ≤ t := le_trans hs hst
    have hsub : Sset s ⊆ Sset t := by
      rintro _ ⟨idx, hidx, rfl⟩
      refine ⟨idx, ?_, rfl⟩
      change qRat idx ≤ max s 0 at hidx
      rw [max_eq_left hs] at hidx
      change qRat idx ≤ max t 0
      rw [max_eq_left ht_nn]
      exact le_trans hidx hst
    have hanti : H_cont t ≤ H_cont s := csInf_le_csInf (hS_bdd t) (hS_ne s) hsub
    refine ⟨sub_nonneg.mpr hanti, ?_⟩
    have hr_bound : ∀ r : ℕ,
        H_cont s - H_cont t ≤ K * ((t - s) + 2 / ((r : ℝ) + 1)) := by
      intro r
      have hr_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
      let p₁ : ℕ := Nat.floor (s * ((r : ℝ) + 1))
      let p₂ : ℕ := Nat.ceil (t * ((r : ℝ) + 1))
      have hq1_le_s : qRat (p₁, r) ≤ s :=
        (div_le_iff₀ hr_pos).mpr (Nat.floor_le (mul_nonneg hs (le_of_lt hr_pos)))
      have hs_lt_q1 : s - 1 / ((r : ℝ) + 1) < qRat (p₁, r) := by
        dsimp only [qRat]
        rw [lt_div_iff₀ hr_pos, sub_mul, div_mul_cancel₀ _ (ne_of_gt hr_pos)]
        have := Nat.lt_floor_add_one (s * ((r : ℝ) + 1))
        dsimp only [p₁]; linarith
      have ht_le_q2 : t ≤ qRat (p₂, r) :=
        (le_div_iff₀ hr_pos).mpr (Nat.le_ceil _)
      have hq2_le_t1 : qRat (p₂, r) ≤ t + 1 / ((r : ℝ) + 1) := by
        dsimp only [qRat]
        rw [div_le_iff₀ hr_pos, add_mul, div_mul_cancel₀ _ (ne_of_gt hr_pos)]
        by_cases hp2_zero : p₂ = 0
        · rw [hp2_zero, Nat.cast_zero]
          exact add_nonneg (mul_nonneg ht_nn (le_of_lt hr_pos)) zero_le_one
        · have hlt : (p₂ : ℝ) - 1 < t * ((r : ℝ) + 1) := by
            have h := Nat.ceil_lt_add_one (mul_nonneg ht_nn (le_of_lt hr_pos))
            dsimp only [p₂] at h ⊢; linarith
          linarith
      have hHs_le : H_cont s ≤ Hq (p₁, r) :=
        csInf_le (hS_bdd s) ⟨(p₁, r), by
          change qRat (p₁, r) ≤ max s 0; rw [max_eq_left hs]; exact hq1_le_s, rfl⟩
      have hHq2_le : Hq (p₂, r) ≤ H_cont t := by
        refine le_csInf (hS_ne t) ?_
        rintro _ ⟨idx, hidx, rfl⟩
        change qRat idx ≤ max t 0 at hidx
        rw [max_eq_left ht_nn] at hidx
        linarith [(hHq_lip (le_trans hidx ht_le_q2)).1]
      have hq1_le_q2 : qRat (p₁, r) ≤ qRat (p₂, r) := le_trans hq1_le_s (le_trans hst ht_le_q2)
      have hq_diff : qRat (p₂, r) - qRat (p₁, r) ≤ (t - s) + 2 / ((r : ℝ) + 1) := by
        have : 1 / ((r : ℝ) + 1) + 1 / ((r : ℝ) + 1) = 2 / ((r : ℝ) + 1) := by ring
        linarith
      calc
        H_cont s - H_cont t ≤ Hq (p₁, r) - Hq (p₂, r) := by linarith
        _ ≤ K * (qRat (p₂, r) - qRat (p₁, r)) := (hHq_lip hq1_le_q2).2
        _ ≤ K * ((t - s) + 2 / ((r : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hq_diff hK
    have hr_tend : Tendsto (fun r : ℕ => K * ((t - s) + 2 / ((r : ℝ) + 1)))
        atTop (nhds (K * (t - s))) := by
      have hinv : Tendsto (fun r : ℕ => 2 / ((r : ℝ) + 1)) atTop (nhds 0) := by
        have h1 : Tendsto (fun r : ℕ => ((r : ℝ) + 1)⁻¹) atTop (nhds 0) :=
          tendsto_inv_atTop_zero.comp
            (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
        have hfn : (fun r : ℕ => 2 / ((r : ℝ) + 1)) = fun r : ℕ => 2 * ((r : ℝ) + 1)⁻¹ := by
          funext r; ring
        rw [hfn]
        simpa only [mul_zero] using h1.const_mul 2
      have hadd : Tendsto (fun r : ℕ => (t - s) + 2 / ((r : ℝ) + 1)) atTop (nhds ((t - s) + 0)) :=
        tendsto_const_nhds.add hinv
      rw [add_zero] at hadd
      exact hadd.const_mul K
    exact ge_of_tendsto hr_tend (Filter.Eventually.of_forall hr_bound)
  have hunif : ∀ T : ℝ, 0 ≤ T → ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      ∀ t ∈ Set.Icc (0 : ℝ) T, |Hk (φ j) t - H_cont t| < ε := by
    intro T hT ε hε
    let r : ℕ := Nat.ceil ((3 * (K + 1)) / ε)
    have hr_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
    have hstep_lt : K * (1 / ((r : ℝ) + 1)) < ε / 3 := by
      have hceil : (3 * (K + 1)) / ε ≤ (r : ℝ) := Nat.le_ceil _
      have hlt_r : (3 * K) / ε < (r : ℝ) + 1 := by
        have : (3 * K) / ε < (3 * (K + 1)) / ε :=
          div_lt_div_of_pos_right (by linarith) hε
        linarith
      have hm := (div_lt_iff₀ hε).mp hlt_r
      rw [mul_one_div, div_lt_div_iff₀ hr_pos (by norm_num : (0 : ℝ) < 3)]
      linarith
    let P_max : ℕ := Nat.ceil (T * ((r : ℝ) + 1)) + 1
    have hfin_ev : ∀ᶠ j in atTop,
        ∀ p ∈ Finset.range (P_max + 1), |Hk (φ j) (qRat (p, r)) - H_cont (qRat (p, r))| < ε / 3 := by
      rw [Filter.eventually_all_finset]
      intro p _
      have hlim_p := hHq_lim (p, r)
      rw [← hH_on_rat (p, r)] at hlim_p
      exact (Metric.tendsto_nhds.mp hlim_p (ε / 3) (by positivity)).mono fun j hj => by
        rwa [Real.dist_eq] at hj
    have hanti_ev : ∀ᶠ j in atTop,
        mseq (φ j) + Nat.floor (qRat (P_max, r) / aseq (φ j)) + 2 ≤ Mseq (φ j) ∧
          2 ≤ Mseq (φ j) ∧ 0 < βseq (φ j) ∧ 0 < aseq (φ j) ∧
          0 < sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j)) (Oseq (φ j)) (mseq (φ j)) := by
      filter_upwards [hφ_mono.tendsto_atTop.eventually
        ((hhor_time (qRat (P_max, r)) (hqRat_nn (P_max, r))).and
          (hM2_ev.and ((hβ_top.eventually_gt_atTop 0).and
            (ha_pos_ev.and hCm_pos))))]
        with j ⟨hhor, hM2j, hβj, hkap, hCmp⟩
      exact ⟨hhor, hM2j, hβj, hkap, hCmp⟩
    filter_upwards [hfin_ev, hanti_ev] with j hfin ⟨hhor, hM2j, hβj, hkap, hCmp⟩ t ht
    let p : ℕ := Nat.floor (t * ((r : ℝ) + 1))
    have hp_lt : p < P_max := by
      have h1 : p ≤ Nat.ceil (T * ((r : ℝ) + 1)) := by
        have hfl_le : (p : ℝ) ≤ T * ((r : ℝ) + 1) :=
          le_trans (Nat.floor_le (mul_nonneg ht.1 (le_of_lt hr_pos)))
            (mul_le_mul_of_nonneg_right ht.2 (le_of_lt hr_pos))
        exact_mod_cast le_trans hfl_le (Nat.le_ceil _)
      dsimp only [P_max]; omega
    have hp_mem : p ∈ Finset.range (P_max + 1) := Finset.mem_range.mpr (by omega)
    have hp1_mem : p + 1 ∈ Finset.range (P_max + 1) := Finset.mem_range.mpr (by omega)
    have hqp_le_t : qRat (p, r) ≤ t :=
      (div_le_iff₀ hr_pos).mpr (Nat.floor_le (mul_nonneg ht.1 (le_of_lt hr_pos)))
    have ht_le_qp1 : t ≤ qRat (p + 1, r) := by
      dsimp only [qRat]; push_cast
      exact le_of_lt ((lt_div_iff₀ hr_pos).mpr (Nat.lt_floor_add_one _))
    have hqp1_le_qmax : qRat (p + 1, r) ≤ qRat (P_max, r) := by
      dsimp only [qRat]
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hr_pos)
      exact_mod_cast (show p + 1 ≤ P_max by omega)
    have hHk_mono : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → v ≤ qRat (P_max, r) →
        Hk (φ j) v ≤ Hk (φ j) u := by
      intro u v hu huv hvmax
      dsimp only [Hk, posTimeStepCorrelator]
      rw [max_eq_left hu, max_eq_left (le_trans hu huv)]
      have hfl1 : Nat.floor (u / aseq (φ j)) ≤ Nat.floor (v / aseq (φ j)) :=
        Nat.floor_mono (div_le_div_of_nonneg_right huv (le_of_lt hkap))
      have hfl2 : Nat.floor (v / aseq (φ j)) ≤ Nat.floor (qRat (P_max, r) / aseq (φ j)) :=
        Nat.floor_mono (div_le_div_of_nonneg_right hvmax (le_of_lt hkap))
      have hc_anti := sliceConnectedCorrelator_unit_antitone
        (heven (φ j)) hM2j (le_of_lt hβj) (hO (φ j)) (hO_gauge (φ j)) (hO_cont (φ j))
        (by omega : mseq (φ j) + Nat.floor (u / aseq (φ j)) ≤
          mseq (φ j) + Nat.floor (v / aseq (φ j))) (by omega)
      exact div_le_div_of_nonneg_right hc_anti (le_of_lt hCmp)
    have hHk_low : Hk (φ j) (qRat (p + 1, r)) ≤ Hk (φ j) t :=
      hHk_mono ht.1 ht_le_qp1 hqp1_le_qmax
    have hHk_high : Hk (φ j) t ≤ Hk (φ j) (qRat (p, r)) :=
      hHk_mono (hqRat_nn (p, r)) hqp_le_t (le_trans ht_le_qp1 hqp1_le_qmax)
    have hHc_low : H_cont (qRat (p + 1, r)) ≤ H_cont t := by
      linarith [(hH_lip ht.1 ht_le_qp1).1]
    have hHc_high : H_cont t ≤ H_cont (qRat (p, r)) := by
      linarith [(hH_lip (hqRat_nn (p, r)) hqp_le_t).1]
    have hHc_step : H_cont (qRat (p, r)) - H_cont (qRat (p + 1, r)) < ε / 3 := by
      have h1 := (hH_lip (hqRat_nn (p, r)) (le_trans hqp_le_t ht_le_qp1)).2
      have hdiff_q : qRat (p + 1, r) - qRat (p, r) = 1 / ((r : ℝ) + 1) := by
        dsimp only [qRat]; push_cast; field_simp [ne_of_gt hr_pos]; ring
      rw [hdiff_q] at h1
      exact lt_of_le_of_lt h1 hstep_lt
    have he0 := abs_lt.mp (hfin p hp_mem)
    have he1 := abs_lt.mp (hfin (p + 1) hp1_mem)
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hpt_lim : ∀ t : ℝ, 0 ≤ t → Tendsto (fun j => Hk (φ j) t) atTop (nhds (H_cont t)) := by
    intro t ht
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hunif t ht ε hε] with j hj
    rw [Real.dist_eq]
    exact hj t ⟨ht, le_rfl⟩
  have hdisc_lim : ∀ n : ℕ,
      Tendsto
        (fun j =>
          sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j)) (Oseq (φ j))
              ((n + 1) * mseq (φ j)) /
            sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j)) (Oseq (φ j)) (mseq (φ j)))
        atTop (nhds (H_cont ((n : ℝ) * δ))) := by
    intro n
    have hnδ_nn : 0 ≤ (n : ℝ) * δ := mul_nonneg (Nat.cast_nonneg n) (le_of_lt hδ)
    have hbase := hpt_lim ((n : ℝ) * δ) hnδ_nn
    have herr_zero :
        Tendsto (fun j =>
          sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j)) (Oseq (φ j))
              ((n + 1) * mseq (φ j)) /
            sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j)) (Oseq (φ j)) (mseq (φ j)) -
          Hk (φ j) ((n : ℝ) * δ)) atTop (nhds 0) := by
      have hbound_zero :
          Tendsto (fun j =>
            K * ((n : ℝ) * |(mseq (φ j) : ℝ) * aseq (φ j) - δ| + aseq (φ j)))
            atTop (nhds 0) := by
        have hm_sub : Tendsto (fun j => |(mseq (φ j) : ℝ) * aseq (φ j) - δ|) atTop (nhds 0) := by
          have h1 : Tendsto (fun j => (mseq (φ j) : ℝ) * aseq (φ j) - δ) atTop (nhds (δ - δ)) :=
            (hmesh.comp hφ_mono.tendsto_atTop).sub tendsto_const_nhds
          rw [sub_self] at h1
          simpa using h1.abs
        have hinner : Tendsto
            (fun j => (n : ℝ) * |(mseq (φ j) : ℝ) * aseq (φ j) - δ| + aseq (φ j))
            atTop (nhds ((n : ℝ) * 0 + 0)) :=
          (hm_sub.const_mul (n : ℝ)).add (ha0.comp hφ_mono.tendsto_atTop)
        simp only [mul_zero, add_zero] at hinner
        simpa only [mul_zero] using hinner.const_mul K
      refine squeeze_zero_norm' ?_ hbound_zero
      filter_upwards [hφ_mono.tendsto_atTop.eventually
        (hM2_ev.and ((hβ_top.eventually_gt_atTop 0).and
          (hCm_pos.and (hsingle_step.and (ha_pos_ev.and
            ((hhor_time ((n : ℝ) * δ) hnδ_nn).and
              ((hmesh.eventually (gt_mem_nhds (by linarith : δ < δ + 1))).and
                (hMa_top.eventually_ge_atTop (((n + 2 : ℕ) : ℝ) * (δ + 1))))))))))]
        with j ⟨hM2j, hβj, hCmp, hstj, hkap, hhor1, hmj, hkMa⟩
      rw [Real.norm_eq_abs]
      dsimp only [Hk, posTimeStepCorrelator]
      rw [max_eq_left hnδ_nn]
      have hnm_eq : (n + 1) * mseq (φ j) = mseq (φ j) + n * mseq (φ j) := by ring
      rw [hnm_eq]
      have hnm_le_M : mseq (φ j) + n * mseq (φ j) ≤ Mseq (φ j) := by
        have hprod : ((mseq (φ j) + n * mseq (φ j) : ℕ) : ℝ) * aseq (φ j) ≤
            (Mseq (φ j) : ℝ) * aseq (φ j) := by
          have hlhs : ((mseq (φ j) + n * mseq (φ j) : ℕ) : ℝ) * aseq (φ j) =
              ((n : ℝ) + 1) * ((mseq (φ j) : ℝ) * aseq (φ j)) := by push_cast; ring
          have h1 : ((n : ℝ) + 1) * ((mseq (φ j) : ℝ) * aseq (φ j)) ≤
              ((n : ℝ) + 1) * (δ + 1) :=
            mul_le_mul_of_nonneg_left (le_of_lt hmj) (by positivity)
          have h2 : ((n : ℝ) + 1) * (δ + 1) ≤ ((n + 2 : ℕ) : ℝ) * (δ + 1) := by
            push_cast; nlinarith
          rw [hlhs]
          exact le_trans h1 (le_trans h2 hkMa)
        exact_mod_cast le_of_mul_le_mul_right hprod hkap
      rcases sliceConnectedCorrelator_posTime_uniform_step_and_equicontinuity_of_singleStep
        (heven (φ j)) hM2j (le_of_lt hβj) (hO (φ j)) (hO_gauge (φ j)) (hO_cont (φ j))
        (mseq (φ j)) hK hkap hCmp hstj with ⟨_, hdisc_v, _⟩
      let d₁ : ℕ := n * mseq (φ j)
      let d₂ : ℕ := Nat.floor (((n : ℝ) * δ) / aseq (φ j))
      have habs_disc :
          |sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j)) (Oseq (φ j)) (mseq (φ j) + d₁) /
              sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j)) (Oseq (φ j)) (mseq (φ j)) -
            sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j)) (Oseq (φ j)) (mseq (φ j) + d₂) /
              sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j)) (Oseq (φ j)) (mseq (φ j))| ≤
            (K * aseq (φ j)) * |(d₁ : ℝ) - (d₂ : ℝ)| := by
        rcases le_total d₁ d₂ with h12 | h21
        · rcases hdisc_v h12 (by omega) with ⟨h0, hle⟩
          rw [abs_of_nonneg h0, abs_sub_comm (d₁ : ℝ) (d₂ : ℝ),
            abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h12)), ← Nat.cast_sub h12]
          exact hle
        · rcases hdisc_v h21 hnm_le_M with ⟨h0, hle⟩
          rw [abs_sub_comm, abs_of_nonneg h0,
            abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h21)), ← Nat.cast_sub h21]
          exact hle
      have hstep_dist : |(d₁ : ℝ) - (d₂ : ℝ)| * aseq (φ j) ≤
          (n : ℝ) * |(mseq (φ j) : ℝ) * aseq (φ j) - δ| + aseq (φ j) := by
        have hlhs_abs : |(d₁ : ℝ) - (d₂ : ℝ)| * aseq (φ j) =
            |(d₁ : ℝ) * aseq (φ j) - (d₂ : ℝ) * aseq (φ j)| := by
          rw [← sub_mul, abs_mul, abs_of_pos hkap]
        rw [hlhs_abs]
        have hd1_eq : (d₁ : ℝ) * aseq (φ j) = (n : ℝ) * ((mseq (φ j) : ℝ) * aseq (φ j)) := by
          dsimp only [d₁]; push_cast; ring
        have hfl_le : (d₂ : ℝ) * aseq (φ j) ≤ (n : ℝ) * δ :=
          (le_div_iff₀ hkap).mp (Nat.floor_le (div_nonneg hnδ_nn (le_of_lt hkap)))
        have hfl_gt : (n : ℝ) * δ - aseq (φ j) < (d₂ : ℝ) * aseq (φ j) := by
          have h := (div_lt_iff₀ hkap).mp (Nat.lt_floor_add_one (((n : ℝ) * δ) / aseq (φ j)))
          dsimp only [d₂] at h ⊢; linarith
        have hfl_abs : |(n : ℝ) * δ - (d₂ : ℝ) * aseq (φ j)| ≤ aseq (φ j) :=
          abs_le.mpr ⟨by linarith, by linarith⟩
        calc
          |(d₁ : ℝ) * aseq (φ j) - (d₂ : ℝ) * aseq (φ j)|
              = |((n : ℝ) * ((mseq (φ j) : ℝ) * aseq (φ j)) - (n : ℝ) * δ) +
                  ((n : ℝ) * δ - (d₂ : ℝ) * aseq (φ j))| := by rw [hd1_eq]; ring_nf
          _ ≤ |(n : ℝ) * ((mseq (φ j) : ℝ) * aseq (φ j) - δ)| +
                |(n : ℝ) * δ - (d₂ : ℝ) * aseq (φ j)| := by
                simpa [mul_sub] using abs_add_le
                  ((n : ℝ) * ((mseq (φ j) : ℝ) * aseq (φ j)) - (n : ℝ) * δ)
                  ((n : ℝ) * δ - (d₂ : ℝ) * aseq (φ j))
          _ ≤ (n : ℝ) * |(mseq (φ j) : ℝ) * aseq (φ j) - δ| + aseq (φ j) := by
                rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
                linarith
      calc
        |sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j)) (Oseq (φ j)) (mseq (φ j) + d₁) /
            sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j)) (Oseq (φ j)) (mseq (φ j)) -
          sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j)) (Oseq (φ j)) (mseq (φ j) + d₂) /
            sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j)) (Oseq (φ j)) (mseq (φ j))|
            ≤ (K * aseq (φ j)) * |(d₁ : ℝ) - (d₂ : ℝ)| := habs_disc
        _ = K * (|(d₁ : ℝ) - (d₂ : ℝ)| * aseq (φ j)) := by ring
        _ ≤ K * ((n : ℝ) * |(mseq (φ j) : ℝ) * aseq (φ j) - δ| + aseq (φ j)) :=
              mul_le_mul_of_nonneg_left hstep_dist hK
    simpa using herr_zero.add hbase
  have hcont_kernel : ∀ (M_ord : ℕ) (s : Fin (M_ord + 1) → ℝ), (∀ i, 0 ≤ s i) →
      ∀ (t₀ : ℝ), 0 ≤ t₀ → ∀ (c : Fin (M_ord + 1) → ℂ),
        (∑ i : Fin (M_ord + 1), ∑ l : Fin (M_ord + 1),
            star (c i) * c l * (H_cont (s i + s l + t₀) : ℂ)).im = 0 ∧
          0 ≤ (∑ i : Fin (M_ord + 1), ∑ l : Fin (M_ord + 1),
            star (c i) * c l * (H_cont (s i + s l + t₀) : ℂ)).re := by
    intro M_ord s hs_nn t₀ ht₀ c
    let u : Fin (M_ord + 1) → ℝ := fun i => s i + t₀ / 2
    have hu_nn : ∀ i, 0 ≤ u i := fun i => by dsimp [u]; linarith [hs_nn i]
    let U_max : ℝ := 2 * (∑ i : Fin (M_ord + 1), u i) + 1
    have hU_nn : 0 ≤ U_max := by
      dsimp only [U_max]
      have hsum_nn : 0 ≤ ∑ i : Fin (M_ord + 1), u i := Finset.sum_nonneg fun i _ => hu_nn i
      linarith
    have hu_sum_le : ∀ i l : Fin (M_ord + 1), u i + u l ≤ U_max := by
      intro i l
      dsimp only [U_max]
      have hi : u i ≤ ∑ r : Fin (M_ord + 1), u r :=
        Finset.single_le_sum (fun r _ => hu_nn r) (Finset.mem_univ i)
      have hl : u l ≤ ∑ r : Fin (M_ord + 1), u r :=
        Finset.single_le_sum (fun r _ => hu_nn r) (Finset.mem_univ l)
      linarith
    have hpair_lim : ∀ i l : Fin (M_ord + 1),
        Tendsto (fun j =>
          sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j)) (Oseq (φ j))
              (mseq (φ j) + (Nat.floor (u i / aseq (φ j)) + Nat.floor (u l / aseq (φ j)))) /
            sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j)) (Oseq (φ j)) (mseq (φ j)))
          atTop (nhds (H_cont (s i + s l + t₀))) := by
      intro i l
      have hus_eq : u i + u l = s i + s l + t₀ := by dsimp [u]; ring
      rw [← hus_eq]
      have hbase := hpt_lim (u i + u l) (add_nonneg (hu_nn i) (hu_nn l))
      have herr : Tendsto (fun j =>
          sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j)) (Oseq (φ j))
              (mseq (φ j) + (Nat.floor (u i / aseq (φ j)) + Nat.floor (u l / aseq (φ j)))) /
            sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j)) (Oseq (φ j)) (mseq (φ j)) -
          Hk (φ j) (u i + u l)) atTop (nhds 0) := by
        have hKa0 : Tendsto (fun j => K * aseq (φ j)) atTop (nhds 0) := by
          simpa only [Function.comp_apply, mul_zero] using (ha0.comp hφ_mono.tendsto_atTop).const_mul K
        refine squeeze_zero_norm' ?_ hKa0
        filter_upwards [hφ_mono.tendsto_atTop.eventually
          (hM2_ev.and ((hβ_top.eventually_gt_atTop 0).and
            (hCm_pos.and (hsingle_step.and
              (ha_pos_ev.and (hhor_time U_max hU_nn))))))]
          with j ⟨hM2j, hβj, hCmp, hstj, hkap, hhor⟩
        rw [Real.norm_eq_abs]
        dsimp only [Hk, posTimeStepCorrelator]
        rw [max_eq_left (add_nonneg (hu_nn i) (hu_nn l))]
        let d₁ : ℕ := Nat.floor (u i / aseq (φ j)) + Nat.floor (u l / aseq (φ j))
        let d₂ : ℕ := Nat.floor ((u i + u l) / aseq (φ j))
        have hd1_le_d2 : d₁ ≤ d₂ := by
          have h1 : (Nat.floor (u i / aseq (φ j)) : ℝ) ≤ u i / aseq (φ j) :=
            Nat.floor_le (div_nonneg (hu_nn i) (le_of_lt hkap))
          have h2 : (Nat.floor (u l / aseq (φ j)) : ℝ) ≤ u l / aseq (φ j) :=
            Nat.floor_le (div_nonneg (hu_nn l) (le_of_lt hkap))
          have hsum : (d₁ : ℝ) ≤ (u i + u l) / aseq (φ j) := by
            dsimp only [d₁]; push_cast
            rw [add_div (u i) (u l) (aseq (φ j))]; linarith
          exact Nat.le_floor hsum
        have hd2_le_d1_1 : d₂ ≤ d₁ + 1 := by
          have h1 := Nat.lt_floor_add_one (u i / aseq (φ j))
          have h2 := Nat.lt_floor_add_one (u l / aseq (φ j))
          have hlt : (u i + u l) / aseq (φ j) < ((d₁ + 2 : ℕ) : ℝ) := by
            dsimp only [d₁]; push_cast
            rw [add_div (u i) (u l) (aseq (φ j))]; linarith
          have hfl_lt : d₂ < d₁ + 2 :=
            (Nat.floor_lt (div_nonneg (add_nonneg (hu_nn i) (hu_nn l)) (le_of_lt hkap))).mpr hlt
          omega
        have hd2_le_U : d₂ ≤ Nat.floor (U_max / aseq (φ j)) :=
          Nat.floor_mono (div_le_div_of_nonneg_right (hu_sum_le i l) (le_of_lt hkap))
        rcases (sliceConnectedCorrelator_posTime_uniform_step_and_equicontinuity_of_singleStep
          (heven (φ j)) hM2j (le_of_lt hβj) (hO (φ j)) (hO_gauge (φ j)) (hO_cont (φ j))
          (mseq (φ j)) hK hkap hCmp hstj).2.1 hd1_le_d2 (by omega) with ⟨h0, hle⟩
        rw [abs_of_nonneg h0]
        have hsub_le1 : ((d₂ - d₁ : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (show d₂ - d₁ ≤ 1 by omega)
        calc
          sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j)) (Oseq (φ j)) (mseq (φ j) + d₁) /
              sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j)) (Oseq (φ j)) (mseq (φ j)) -
            sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j)) (Oseq (φ j)) (mseq (φ j) + d₂) /
              sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j)) (Oseq (φ j)) (mseq (φ j))
              ≤ (K * aseq (φ j)) * ((d₂ - d₁ : ℕ) : ℝ) := hle
          _ ≤ (K * aseq (φ j)) * 1 :=
                mul_le_mul_of_nonneg_left hsub_le1 (mul_nonneg hK (le_of_lt hkap))
          _ = K * aseq (φ j) := mul_one _
      simpa using herr.add hbase
    have hsum_lim :
        Tendsto (fun j =>
          ∑ i : Fin (M_ord + 1), ∑ l : Fin (M_ord + 1),
            star (c i) * c l *
              ((sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j)) (Oseq (φ j))
                  (mseq (φ j) + (Nat.floor (u i / aseq (φ j)) + Nat.floor (u l / aseq (φ j)))) /
                sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j)) (Oseq (φ j))
                  (mseq (φ j)) : ℝ) : ℂ))
          atTop
          (nhds (∑ i : Fin (M_ord + 1), ∑ l : Fin (M_ord + 1),
            star (c i) * c l * (H_cont (s i + s l + t₀) : ℂ))) :=
      tendsto_finsetSum _ fun i _ =>
        tendsto_finsetSum _ fun l _ =>
          tendsto_const_nhds.mul
            (Complex.continuous_ofReal.continuousAt.tendsto.comp (hpair_lim i l))
    have him_lim := Complex.continuous_im.continuousAt.tendsto.comp hsum_lim
    have hre_lim := Complex.continuous_re.continuousAt.tendsto.comp hsum_lim
    have hev_psd : ∀ᶠ j in atTop,
        (∑ i : Fin (M_ord + 1), ∑ l : Fin (M_ord + 1),
            star (c i) * c l *
              ((sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j)) (Oseq (φ j))
                  (mseq (φ j) + (Nat.floor (u i / aseq (φ j)) + Nat.floor (u l / aseq (φ j)))) /
                sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j)) (Oseq (φ j))
                  (mseq (φ j)) : ℝ) : ℂ)).im = 0 ∧
          0 ≤ (∑ i : Fin (M_ord + 1), ∑ l : Fin (M_ord + 1),
            star (c i) * c l *
              ((sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j)) (Oseq (φ j))
                  (mseq (φ j) + (Nat.floor (u i / aseq (φ j)) + Nat.floor (u l / aseq (φ j)))) /
                sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j)) (Oseq (φ j))
                  (mseq (φ j)) : ℝ) : ℂ)).re := by
      filter_upwards [hφ_mono.tendsto_atTop.eventually
        (hM2_ev.and ((hβ_top.eventually_gt_atTop 0).and
          (hCm_pos.and (ha_pos_ev.and (hhor_time U_max hU_nn)))))]
        with j ⟨hM2j, hβj, hCmp, hkap, hhor⟩
      let Zj : ℝ := (sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j))
        (Oseq (φ j)) (mseq (φ j)))⁻¹
      have hZj_nn : 0 ≤ Zj := inv_nonneg.mpr (le_of_lt hCmp)
      let τj : Fin (M_ord + 1) → ℕ := fun i => mseq (φ j) / 2 + Nat.floor (u i / aseq (φ j))
      have hfl_U : ∀ i : Fin (M_ord + 1),
          Nat.floor (u i / aseq (φ j)) ≤ Nat.floor (U_max / aseq (φ j)) := fun i =>
        Nat.floor_mono (div_le_div_of_nonneg_right
          (by have := hu_sum_le i i; linarith [hu_nn i]) (le_of_lt hkap))
      by_cases hpar : mseq (φ j) % 2 = 0
      · have hτM : ∀ i : Fin (M_ord + 1), τj i ≤ Mseq (φ j) := fun i => by
          have := hfl_U i; dsimp only [τj]; omega
        have hhk := sliceConnectedCorrelator_hankel_sampled_complex_nonneg
          (heven (φ j)) (βseq (φ j)) (hO (φ j)) (hO_cont (φ j)) τj hτM c
        have hfac :
            (∑ i : Fin (M_ord + 1), ∑ l : Fin (M_ord + 1),
                star (c i) * c l *
                  ((sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j)) (Oseq (φ j))
                      (mseq (φ j) + (Nat.floor (u i / aseq (φ j)) + Nat.floor (u l / aseq (φ j)))) /
                    sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j)) (Oseq (φ j))
                      (mseq (φ j)) : ℝ) : ℂ)) =
              (Zj : ℂ) *
                ∑ i : Fin (M_ord + 1), ∑ l : Fin (M_ord + 1),
                  star (c i) * c l *
                    (sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j)) (Oseq (φ j))
                      (τj i + τj l) : ℂ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          have hadd : mseq (φ j) + (Nat.floor (u i / aseq (φ j)) + Nat.floor (u l / aseq (φ j))) =
              τj i + τj l := by dsimp only [τj]; omega
          rw [hadd, div_eq_inv_mul]; dsimp only [Zj]; push_cast; ring
        rw [hfac, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hhk.1,
          mul_zero, zero_mul, add_zero, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
        exact ⟨rfl, mul_nonneg hZj_nn hhk.2⟩
      · have hτM : ∀ i : Fin (M_ord + 1), τj i + 1 ≤ Mseq (φ j) := fun i => by
          have := hfl_U i; dsimp only [τj]; omega
        have hhk := sliceConnectedCorrelator_shiftedHankel_sampled_complex_nonneg
          (heven (φ j)) hM2j (le_of_lt hβj) (hO (φ j)) (hO_gauge (φ j)) (hO_cont (φ j)) τj hτM c
        have hfac :
            (∑ i : Fin (M_ord + 1), ∑ l : Fin (M_ord + 1),
                star (c i) * c l *
                  ((sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j)) (Oseq (φ j))
                      (mseq (φ j) + (Nat.floor (u i / aseq (φ j)) + Nat.floor (u l / aseq (φ j)))) /
                    sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j)) (Oseq (φ j))
                      (mseq (φ j)) : ℝ) : ℂ)) =
              (Zj : ℂ) *
                ∑ i : Fin (M_ord + 1), ∑ l : Fin (M_ord + 1),
                  star (c i) * c l *
                    (sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j)) (Oseq (φ j))
                      (τj i + τj l + 1) : ℂ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          have hadd : mseq (φ j) + (Nat.floor (u i / aseq (φ j)) + Nat.floor (u l / aseq (φ j))) =
              τj i + τj l + 1 := by dsimp only [τj]; omega
          rw [hadd, div_eq_inv_mul]; dsimp only [Zj]; push_cast; ring
        rw [hfac, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hhk.1,
          mul_zero, zero_mul, add_zero, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
        exact ⟨rfl, mul_nonneg hZj_nn hhk.2⟩
    exact ⟨tendsto_nhds_unique him_lim
      (tendsto_const_nhds.congr' (hev_psd.mono fun _ h => h.1.symm)),
      ge_of_tendsto hre_lim (hev_psd.mono fun _ h => h.2)⟩
  have hH_stieltjes : ∀ Δt : ℝ, 0 < Δt →
      IsStieltjesHankelPositiveCorrelator (fun n : ℕ => H_cont ((n : ℝ) * Δt)) := by
    intro Δt hΔt
    refine ⟨fun M_ord c => ?_, fun M_ord c => ?_⟩
    · have hk := hcont_kernel M_ord (fun i => (i.1 : ℝ) * Δt) (fun i => by positivity) 0 le_rfl c
      have heq : (∑ i : Fin (M_ord + 1), ∑ l : Fin (M_ord + 1),
          star (c i) * c l * (H_cont (((i.1 + l.1 : ℕ) : ℝ) * Δt) : ℂ)) =
        ∑ i : Fin (M_ord + 1), ∑ l : Fin (M_ord + 1),
          star (c i) * c l * (H_cont ((i.1 : ℝ) * Δt + (l.1 : ℝ) * Δt + 0) : ℂ) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
        congr 1; apply congrArg Complex.ofReal; apply congrArg H_cont; push_cast; ring
      rwa [heq]
    · have hk := hcont_kernel M_ord (fun i => (i.1 : ℝ) * Δt) (fun i => by positivity) Δt
        (le_of_lt hΔt) c
      have heq : (∑ i : Fin (M_ord + 1), ∑ l : Fin (M_ord + 1),
          star (c i) * c l * (H_cont (((i.1 + l.1 + 1 : ℕ) : ℝ) * Δt) : ℂ)) =
        ∑ i : Fin (M_ord + 1), ∑ l : Fin (M_ord + 1),
          star (c i) * c l * (H_cont ((i.1 : ℝ) * Δt + (l.1 : ℝ) * Δt + Δt) : ℂ) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
        congr 1; apply congrArg Complex.ofReal; apply congrArg H_cont; push_cast; ring
      rwa [heq]
  exact ⟨φ, H_cont, hφ_mono, hH_nonpos, hH_lip, hunif, hdisc_lim, hH_stieltjes⟩

/-- **Unshifted-`δ` Continuous-Time `spIsoTorus` `O_h`-Clover Continuum Mass-Gap Sandwich
Directly from `HasSpatialCollarConditionalVarianceFloor` and a Single-Step Effective-Mass Ceiling
at `m_k` (Half-Interval-Free, Sharp Factor-2-Free Upper Bound `m_gap ≤ K`)**:
Eliminates the `[m_k / 2, m_k]` half-interval hypothesis `halfIntervalLogStepSum ≤ B_half` for the
continuous-time normalized correlator `posTimeStepCorrelator ... (mseq k)` at reference scale `δ`:
assuming `HasSpatialCollarConditionalVarianceFloor` (`0 < q₀ < 1`), `(m_k² β_k) / M_k → 0`
(`huv_log` discharged unconditionally), and the single-step ceiling
`exp(-K * twoLoopLatticeSpacing N Λ_L (βseq k)) * C_k(m_k) ≤ C_k(m_k + 1)` (`0 ≤ K`), extracts a
subsequence `φ` and continuous-time limit `H_cont : ℝ → ℝ` with `0 ≤ H_cont s - H_cont t ≤ K (t - s)`,
`exp(-K t) ≤ H_cont t ≤ exp(-((-ln q₀)/d_blk) t)`, and `0 < (-ln q₀) / d_blk ≤ m_gap ≤ K`. -/
theorem exists_subseq_continuousTime_octahedralPlaquette_massGap_of_spatialCollarVarianceFloor_and_singleStep
    {N : ℕ} (hN : 2 ≤ N) {Λ_L δ d_blk q₀ K : ℝ}
    (hΛ : 0 < Λ_L) (hδ : 0 < δ) (hd : 0 < d_blk)
    (hq_pos : 0 < q₀) (hq_lt1 : q₀ < 1) (hK : 0 ≤ K)
    (Mseq Ls_seq : ℕ → ℕ) [∀ k, NeZero (2 * Mseq k)] [∀ k, NeZero (Ls_seq k)]
    (hLs3 : ∀ k, 3 ≤ Ls_seq k)
    (βseq : ℕ → ℝ) (hβ_top : Tendsto βseq atTop atTop)
    (hphys_time : Tendsto
      (fun k => ((2 * Mseq k : ℕ) : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) atTop atTop)
    (hphys_space : Tendsto
      (fun k => (Ls_seq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) atTop atTop)
    (mseq : ℕ → ℕ)
    (hmesh : Tendsto (fun k => (mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k))
      atTop (nhds δ))
    (htemp_sched : Tendsto
      (fun k => ((mseq k : ℝ) ^ 2 * βseq k) / (Mseq k : ℝ))
      atTop (nhds 0))
    (hseq_collar_floor : ∀ᶠ k in atTop, ∀ s : ℕ,
      (s + 1) * Nat.ceil (d_blk / twoLoopLatticeSpacing N Λ_L (βseq k)) ≤ Mseq k →
      HasSpatialCollarConditionalVarianceFloor N
        (spIsoTorus (2 * Mseq k) (Ls_seq k)) (Mseq k)
        (s * Nat.ceil (d_blk / twoLoopLatticeSpacing N Λ_L (βseq k)))
        (Nat.ceil (d_blk / twoLoopLatticeSpacing N Λ_L (βseq k)))
        (βseq k) q₀)
    (hsingle_step : ∀ᶠ k in atTop,
      Real.exp (-K * twoLoopLatticeSpacing N Λ_L (βseq k)) *
        sliceConnectedCorrelator N (spIsoTorus (2 * Mseq k) (Ls_seq k)) (βseq k)
          (zeroSliceOctahedralScalarPlaquette 0) (mseq k) ≤
      sliceConnectedCorrelator N (spIsoTorus (2 * Mseq k) (Ls_seq k)) (βseq k)
        (zeroSliceOctahedralScalarPlaquette 0) (mseq k + 1)) :
    let Lseq : ℕ → Fin 4 → ℕ := fun k => spIsoTorus (2 * Mseq k) (Ls_seq k)
    ∃ (φ : ℕ → ℕ) (H_cont : ℝ → ℝ),
      StrictMono φ ∧
      Continuous H_cont ∧
      H_cont 0 = 1 ∧
      (∀ {s t : ℝ}, 0 ≤ s → s ≤ t →
        0 ≤ H_cont s - H_cont t ∧
          H_cont s - H_cont t ≤ K * (t - s)) ∧
      (∀ T : ℝ, 0 ≤ T → ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
        ∀ t ∈ Set.Icc (0 : ℝ) T,
          |posTimeStepCorrelator N (Lseq (φ j)) (βseq (φ j))
            (zeroSliceOctahedralScalarPlaquette 0) (mseq (φ j))
            (twoLoopLatticeSpacing N Λ_L (βseq (φ j))) t - H_cont t| < ε) ∧
      (∀ n : ℕ,
        Tendsto
          (fun j =>
            sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j))
                (zeroSliceOctahedralScalarPlaquette 0) ((n + 1) * mseq (φ j)) /
              sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j))
                (zeroSliceOctahedralScalarPlaquette 0) (mseq (φ j)))
          atTop (nhds (H_cont ((n : ℝ) * δ)))) ∧
      (∀ Δt : ℝ, 0 < Δt →
        IsStieltjesHankelPositiveCorrelator (fun n : ℕ => H_cont ((n : ℝ) * Δt)) ∧
          IsContinuumOSCorrelator (fun n : ℕ => H_cont ((n : ℝ) * Δt))) ∧
      (∀ t : ℝ, 0 ≤ t →
        0 < H_cont t ∧
          Real.exp (-K * t) ≤ H_cont t ∧
          H_cont t ≤ Real.exp (-((-Real.log q₀) / d_blk) * t)) ∧
      (∃ m_gap : ℝ,
        0 < (-Real.log q₀) / d_blk ∧
        (-Real.log q₀) / d_blk ≤ m_gap ∧
        m_gap ≤ K ∧
        Tendsto (fun t : ℝ => (-Real.log (H_cont t)) / t) atTop (nhds m_gap) ∧
        ∀ Δt : ℝ, 0 < Δt →
          Tendsto (continuumEffectiveMass Δt (fun n : ℕ => H_cont ((n : ℝ) * Δt)))
            atTop (nhds m_gap)) := by
  intro Lseq
  have hN1 : 1 ≤ N := by omega
  have hphys_vol : ∀ μ : Fin 4,
      Tendsto (fun k => (Lseq k μ : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) atTop atTop := by
    intro μ
    rcases μ with ⟨m, _⟩
    cases m with
    | zero => exact hphys_time
    | succ _ => exact hphys_space
  let aseq : ℕ → ℝ := fun k => twoLoopLatticeSpacing N Λ_L (βseq k)
  have ha0 : Tendsto aseq atTop (nhds 0) :=
    (tendsto_twoLoopLatticeSpacing_zero hN1 hΛ).comp hβ_top
  have ha_pos_ev : ∀ᶠ k in atTop, 0 < aseq k :=
    (hβ_top.eventually_gt_atTop 0).mono fun k hβk => twoLoopLatticeSpacing_pos hN1 hΛ hβk
  have hMa_top : Tendsto (fun k => (Mseq k : ℝ) * aseq k) atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro B
    filter_upwards [hphys_time.eventually_ge_atTop (2 * B)] with k hk
    have hL0 : ((2 * Mseq k : ℕ) : ℝ) * aseq k = 2 * ((Mseq k : ℝ) * aseq k) := by
      push_cast; ring
    linarith
  have hM2_ev : ∀ᶠ k in atTop, 2 ≤ Mseq k := by
    filter_upwards [hMa_top.eventually_ge_atTop 2,
      ha0.eventually (gt_mem_nhds zero_lt_one)] with k hkM hka1
    have hle : (2 : ℝ) ≤ (Mseq k : ℝ) * 1 :=
      le_trans hkM (mul_le_mul_of_nonneg_left (le_of_lt hka1) (Nat.cast_nonneg _))
    exact_mod_cast (show (2 : ℝ) ≤ (Mseq k : ℝ) by linarith)
  have hCm_pos : ∀ᶠ k in atTop,
      0 < sliceConnectedCorrelator N (Lseq k) (βseq k)
        (zeroSliceOctahedralScalarPlaquette 0) (mseq k) := by
    filter_upwards [hM2_ev, hβ_top.eventually_gt_atTop 0] with k hM2k hβk
    exact (zeroSliceOctahedralScalarPlaquette_correlator_pos_and_ratio_ge
      (L := Lseq k) hN rfl hM2k (fun _ => hLs3 k) hβk 0).1 (mseq k)
  rcases exists_subseq_continuousTime_positiveTimeOrigin_compactness_of_singleStep
    hN hΛ hδ hK Lseq Mseq (fun _ => rfl) βseq hβ_top hphys_vol mseq hmesh
    (fun k => zeroSliceOctahedralScalarPlaquette (0 : Site4D (Lseq k)))
    (fun _ => isZeroSliceSpatialObservable_zeroSliceOctahedralScalarPlaquette 0)
    (fun _ => zeroSliceOctahedralScalarPlaquette_gaugeTransform 0)
    (fun _ => continuous_zeroSliceOctahedralScalarPlaquette 0)
    hCm_pos hsingle_step with
    ⟨φ, H_cont, hφ_mono, hH_nonpos, hH_lip, hunif, hdisc_lim, hH_stieltjes⟩
  have huv_log := tendsto_octahedralPlaquette_uvContactHorizon_zero
    hN hΛ hδ Lseq Mseq (fun _ => rfl) βseq hβ_top hphys_vol (fun _ => 0) mseq hmesh htemp_sched
  let m_phys : ℝ := (-Real.log q₀) / d_blk
  have hm_pos : 0 < m_phys := div_pos (neg_pos.mpr (Real.log_neg hq_pos hq_lt1)) hd
  rcases tendsto_ceil_div_twoLoopLatticeSpacing_mul hN1 hΛ hd βseq hβ_top with ⟨hℓ2_ev, hℓ_phys⟩
  have hseq_slab : ∀ᶠ k in atTop,
      HasCenteredGaugeInvariantSlabCovarianceDecay N (Lseq k) (Mseq k)
        (Nat.ceil (d_blk / twoLoopLatticeSpacing N Λ_L (βseq k))) (βseq k) q₀ := by
    filter_upwards [hseq_collar_floor, hℓ2_ev] with k hfl hkℓ2
    exact (hasCenteredGaugeInvariantSlabCovarianceDecay_iff_spatialCollarVarianceFloor
      (L := Lseq k) rfl hkℓ2 (βseq k) q₀).mpr hfl
  have hH_upper_δ : ∀ n : ℕ, H_cont ((n : ℝ) * δ) ≤ Real.exp (-m_phys * ((n : ℝ) * δ)) := by
    let ℓseq : ℕ → ℕ := fun k => Nat.ceil (d_blk / twoLoopLatticeSpacing N Λ_L (βseq k))
    let ℓseq1 : ℕ → ℕ := fun k => max 1 (ℓseq k)
    have hℓ1 : ∀ j, 1 ≤ ℓseq1 (φ j) := fun _ => le_max_left _ _
    have hblk_ev : ∀ᶠ j in atTop,
        HasBlockTransferContraction N (Lseq (φ j)) (Mseq (φ j))
          (ℓseq1 (φ j)) (βseq (φ j)) q₀ := by
      filter_upwards [hφ_mono.tendsto_atTop.eventually (hseq_slab.and hℓ2_ev)] with j ⟨hks, hkℓ2⟩
      have hmax : ℓseq1 (φ j) = ℓseq (φ j) :=
        max_eq_right (le_trans (by decide : 1 ≤ 2) hkℓ2)
      rw [hmax]
      exact (hasBlockTransferContraction_iff_centeredGaugeInvariantSlabCovariance
        (L := Lseq (φ j)) rfl hkℓ2 (βseq (φ j)) q₀).mpr hks
    have hhor_blk : ∀ B : ℕ, ∀ᶠ j in atTop,
        B * (mseq (φ j) + ℓseq1 (φ j)) ≤ Mseq (φ j) := by
      intro B
      filter_upwards [hφ_mono.tendsto_atTop.eventually
        (hℓ2_ev.and
          ((hmesh.eventually (gt_mem_nhds (by linarith : δ < δ + 1))).and
            ((hℓ_phys.eventually (gt_mem_nhds (by linarith : d_blk < d_blk + 1))).and
              ((hMa_top.eventually_ge_atTop ((B : ℝ) * (δ + d_blk + 2) + 1)).and
                ha_pos_ev))))]
        with j ⟨hkℓ2, hkm, hkℓ, hkMa, hkap⟩
      have hmax : ℓseq1 (φ j) = ℓseq (φ j) :=
        max_eq_right (le_trans (by decide : 1 ≤ 2) hkℓ2)
      rw [hmax]
      have hprod : ((B * (mseq (φ j) + ℓseq (φ j)) : ℕ) : ℝ) * aseq (φ j) ≤
          (Mseq (φ j) : ℝ) * aseq (φ j) := by
        push_cast
        have hB : (B : ℝ) * ((mseq (φ j) : ℝ) * aseq (φ j) + (ℓseq (φ j) : ℝ) * aseq (φ j)) ≤
            (B : ℝ) * (δ + d_blk + 2) :=
          mul_le_mul_of_nonneg_left (by dsimp only [aseq]; linarith) (Nat.cast_nonneg B)
        linarith
      exact_mod_cast le_of_mul_le_mul_right hprod hkap
    have hden_pos : ∀ᶠ j in atTop,
        0 < sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j))
          (zeroSliceOctahedralScalarPlaquette 0) (mseq (φ j)) :=
      hφ_mono.tendsto_atTop.eventually hCm_pos
    have hrate_lim :
        Tendsto (fun j => (-Real.log q₀) / ((ℓseq1 (φ j) : ℝ) * aseq (φ j)))
          atTop (nhds m_phys) := by
      have h1 : Tendsto (fun j => (-Real.log q₀) / ((ℓseq (φ j) : ℝ) * aseq (φ j)))
          atTop (nhds m_phys) :=
        Filter.Tendsto.div tendsto_const_nhds (hℓ_phys.comp hφ_mono.tendsto_atTop) (ne_of_gt hd)
      refine h1.congr' ?_
      filter_upwards [hφ_mono.tendsto_atTop.eventually hℓ2_ev] with j hkℓ2
      have hmax : ℓseq1 (φ j) = ℓseq (φ j) :=
        max_eq_right (le_trans (by decide : 1 ≤ 2) hkℓ2)
      rw [hmax]
    intro n
    have hr_le : ∀ r : ℕ,
        H_cont ((n : ℝ) * δ) ≤
          Real.exp (-((((r : ℝ) + 1) / ((r : ℝ) + 2)) * m_phys) * ((n : ℝ) * δ)) := by
      intro r
      let mr : ℝ := (((r : ℝ) + 1) / ((r : ℝ) + 2)) * m_phys
      have hmr_pos : 0 < mr := by dsimp [mr]; positivity
      have hmr_lt : mr < m_phys := by
        dsimp [mr]
        have hlt1 : ((r : ℝ) + 1) / ((r : ℝ) + 2) < 1 :=
          (div_lt_one (by positivity)).mpr (by linarith)
        nlinarith
      have hrate_r : ∀ᶠ j in atTop,
          mr ≤ (-Real.log q₀) / ((ℓseq1 (φ j) : ℝ) * aseq (φ j)) :=
        (hrate_lim.eventually (lt_mem_nhds hmr_lt)).mono fun _ h => le_of_lt h
      have hbridge := continuum_positiveTimeOrigin_massGap_of_blockTransferContraction
        hN1 hΛ hδ hmr_pos
        (fun j => Lseq (φ j)) (fun j => Mseq (φ j)) (fun _ => rfl)
        (fun j => βseq (φ j)) (hβ_top.comp hφ_mono.tendsto_atTop)
        (fun μ => (hphys_vol μ).comp hφ_mono.tendsto_atTop)
        (fun j => mseq (φ j)) (fun j => ℓseq1 (φ j)) hℓ1
        (fun _ => q₀) (fun _ => hq_pos) hhor_blk
        (hmesh.comp hφ_mono.tendsto_atTop)
        (fun j => zeroSliceOctahedralScalarPlaquette (0 : Site4D (Lseq (φ j))))
        (fun _ => isZeroSliceSpatialObservable_zeroSliceOctahedralScalarPlaquette 0)
        (fun _ g U => zeroSliceOctahedralScalarPlaquette_gaugeTransform 0 g U)
        (fun _ => continuous_zeroSliceOctahedralScalarPlaquette 0)
        hden_pos (huv_log.comp hφ_mono.tendsto_atTop)
        hblk_ev hrate_r hdisc_lim
      exact (hbridge.2.2.2.2.1 n).2
    have hmr_tend :
        Tendsto (fun r : ℕ =>
          Real.exp (-((((r : ℝ) + 1) / ((r : ℝ) + 2)) * m_phys) * ((n : ℝ) * δ)))
          atTop (nhds (Real.exp (-m_phys * ((n : ℝ) * δ)))) := by
      have hrat1 : Tendsto (fun r : ℕ => ((r : ℝ) + 1) / ((r : ℝ) + 2)) atTop (nhds 1) := by
        have hfn : ∀ᶠ r : ℕ in atTop,
            ((r : ℝ) + 1) / ((r : ℝ) + 2) = 1 - 1 / ((r : ℝ) + 2) := by
          refine Filter.Eventually.of_forall fun r => ?_
          have hne : (r : ℝ) + 2 ≠ 0 := by positivity
          field_simp [hne]; ring
        refine Tendsto.congr' (hfn.mono fun _ h => h.symm) ?_
        have hinv : Tendsto (fun r : ℕ => 1 / ((r : ℝ) + 2)) atTop (nhds 0) := by
          have h2 : Tendsto (fun r : ℕ => ((r : ℝ) + 2)⁻¹) atTop (nhds 0) :=
            tendsto_inv_atTop_zero.comp
              (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
          simpa only [one_div] using h2
        simpa using tendsto_const_nhds.sub hinv
      have harg : Tendsto
          (fun r : ℕ => -((((r : ℝ) + 1) / ((r : ℝ) + 2)) * m_phys) * ((n : ℝ) * δ))
          atTop (nhds (-m_phys * ((n : ℝ) * δ))) := by
        have h1 : Tendsto
            (fun r : ℕ => -(((r : ℝ) + 1) / ((r : ℝ) + 2) * m_phys) * ((n : ℝ) * δ))
            atTop (nhds (-(1 * m_phys) * ((n : ℝ) * δ))) :=
          ((hrat1.mul_const m_phys).neg).mul_const ((n : ℝ) * δ)
        rwa [one_mul] at h1
      exact Real.continuous_exp.continuousAt.tendsto.comp harg
    exact ge_of_tendsto hmr_tend (Filter.Eventually.of_forall hr_le)
  rcases continuousTimeOSCorrelator_twoSided_and_meshIndependent_massGap
    hδ hm_pos hK hH_nonpos hH_lip hH_stieltjes hH_upper_δ with
    ⟨hcont, htwo_sided, ⟨m_gap, hm_lb, hm_ub, hcont_rate, hall_mesh⟩⟩
  have hall_st_os : ∀ Δt : ℝ, 0 < Δt →
      IsStieltjesHankelPositiveCorrelator (fun n : ℕ => H_cont ((n : ℝ) * Δt)) ∧
        IsContinuumOSCorrelator (fun n : ℕ => H_cont ((n : ℝ) * Δt)) := by
    intro Δt hΔt
    have hst := hH_stieltjes Δt hΔt
    refine ⟨hst, (hst.isContinuumOSCorrelator fun n => ?_).1⟩
    simp only [Nat.cast_zero, zero_mul]
    linarith [(hH_lip le_rfl (by positivity : (0 : ℝ) ≤ (n : ℝ) * Δt)).1]
  exact ⟨φ, H_cont, hφ_mono, hcont, hH_nonpos 0 le_rfl, hH_lip, hunif, hdisc_lim,
    hall_st_os, htwo_sided, ⟨m_gap, hm_pos, hm_lb, hm_ub, hcont_rate, hall_mesh⟩⟩

/-- **Doubled-Reference Half-Interval Bound (`2 * m`) from a Single-Step Effective-Mass Ceiling
at `m`**:
Applying `halfIntervalLogStepSum_le_of_leftEndpoint_step` at `2 * m` (`1 ≤ m`, whose half-interval
start is `(2 * m) / 2 = m` of length `2 * m - m = m`) bounds `halfIntervalLogStepSum C (2 * m)`
directly by `(m : ℝ) * log (C m / C (m + 1)) ≤ B_step`. -/
theorem halfIntervalLogStepSum_two_mul_le_of_singleStep (C : ℕ → ℝ) {m : ℕ} (hm1 : 1 ≤ m)
    (hpos : ∀ τ : ℕ, m ≤ τ → τ ≤ 2 * m + 1 → 0 < C τ)
    (hlc : ∀ τ : ℕ, m + 1 ≤ τ → τ ≤ 2 * m → (C τ) ^ 2 ≤ C (τ - 1) * C (τ + 1))
    {B_step : ℝ}
    (hstep : (m : ℝ) * Real.log (C m / C (m + 1)) ≤ B_step) :
    halfIntervalLogStepSum C (2 * m) ≤ B_step := by
  have h2m : 2 ≤ 2 * m := by omega
  have hdiv : (2 * m) / 2 = m := Nat.mul_div_right m (by decide : 0 < 2)
  have hsub : 2 * m - (2 * m) / 2 = m := by rw [hdiv]; omega
  have hpos' : ∀ τ : ℕ, (2 * m) / 2 ≤ τ → τ ≤ 2 * m + 1 → 0 < C τ := by
    rw [hdiv]; exact hpos
  have hlc' : ∀ τ : ℕ, (2 * m) / 2 + 1 ≤ τ → τ ≤ 2 * m → (C τ) ^ 2 ≤ C (τ - 1) * C (τ + 1) := by
    rw [hdiv]; exact hlc
  have hle := (halfIntervalLogStepSum_sandwich_of_logConvex C h2m hpos' hlc').2.2
  rw [hsub, hdiv] at hle
  exact le_trans hle hstep

/-- **Doubled-Reference (`2 * δ`, `2 * m_k`) `spIsoTorus` Lattice-`A_1^{++}` Unified Continuum
`OSQuotientSpace` & Continuous-Time Mass-Gap Sandwich Directly from a Single-Step Ceiling at `m_k`
(Half-Interval-Free, Sharp Factor-2-Free Upper Bound `m_gap ≤ B_step / δ`)**:
Because `(2 * m_k)² β_k / M_k = 4 * (m_k² β_k / M_k) → 0` and `(2 * m_k) * log(...) / M_k =
2 * (m_k * log(...) / M_k) → 0` preserve all temporal horizon schedules up to constant factors,
shifting the physical reference time from `δ` (`m_k`) to `2 * δ` (`2 * m_k`) upgrades the
single-step ceiling `(m_k : ℝ) * log(C_k(m_k) / C_k(m_k + 1)) ≤ B_step` at `m_k` into
`halfIntervalLogStepSum C_k (2 * m_k) ≤ B_step` via `halfIntervalLogStepSum_two_mul_le_of_singleStep`
and yields the finite-channel-family quotient `OSQuotientSpace hΓ` (`Option ι`) and continuous-time
`H_cont : ℝ → ℝ` with `(2 * B_step) / (2 * δ) = B_step / δ`:
`0 < (-ln q₀) / d_blk ≤ osQuotientSpectralGap hΓ hbd (2 * δ) ≤ m_gap ≤ B_step / δ`. -/
theorem exists_subseq_spIso_A1ppCertified_osQuotient_and_continuousTime_massGap_at_twoDelta_of_singleStep
    {N : ℕ} (hN : 2 ≤ N) {Λ_L δ d_blk q₀ B_step : ℝ}
    (hΛ : 0 < Λ_L) (hδ : 0 < δ) (hd : 0 < d_blk)
    (hq_pos : 0 < q₀) (hq_lt1 : q₀ < 1)
    {ι : Type*} [Fintype ι]
    (Mseq Ls_seq : ℕ → ℕ) [∀ k, NeZero (2 * Mseq k)] [∀ k, NeZero (Ls_seq k)]
    (hLs3 : ∀ k, 3 ≤ Ls_seq k)
    (βseq : ℕ → ℝ) (hβ_top : Tendsto βseq atTop atTop)
    (hphys_time : Tendsto
      (fun k => ((2 * Mseq k : ℕ) : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) atTop atTop)
    (hphys_space : Tendsto
      (fun k => (Ls_seq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) atTop atTop)
    (mseq : ℕ → ℕ)
    (hmesh : Tendsto (fun k => (mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k))
      atTop (nhds δ))
    (htemp_sched : Tendsto
      (fun k => ((mseq k : ℝ) ^ 2 * βseq k) / (Mseq k : ℝ))
      atTop (nhds 0))
    (hseq_collar_floor : ∀ᶠ k in atTop, ∀ s : ℕ,
      (s + 1) * Nat.ceil (d_blk / twoLoopLatticeSpacing N Λ_L (βseq k)) ≤ Mseq k →
      HasSpatialCollarConditionalVarianceFloor N
        (spIsoTorus (2 * Mseq k) (Ls_seq k)) (Mseq k)
        (s * Nat.ceil (d_blk / twoLoopLatticeSpacing N Λ_L (βseq k)))
        (Nat.ceil (d_blk / twoLoopLatticeSpacing N Λ_L (βseq k)))
        (βseq k) q₀)
    (hsingle_step : ∀ᶠ k in atTop,
      (mseq k : ℝ) *
        Real.log
          (sliceConnectedCorrelator N (spIsoTorus (2 * Mseq k) (Ls_seq k)) (βseq k)
              (zeroSliceOctahedralScalarPlaquette 0) (mseq k) /
            sliceConnectedCorrelator N (spIsoTorus (2 * Mseq k) (Ls_seq k)) (βseq k)
              (zeroSliceOctahedralScalarPlaquette 0) (mseq k + 1)) ≤ B_step)
    (rseq : ℕ → ι → ℕ)
    (hR_phys : ∃ R_phys : ℝ, 0 ≤ R_phys ∧ ∀ᶠ k in atTop, ∀ α : ι,
      (rseq k α : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) ≤ R_phys)
    (Fseq : ∀ k, ι → GaugeConfig N (spIsoTorus (2 * Mseq k) (Ls_seq k)) → ℝ)
    (hF : ∀ k α, IsMultiTimePosWindowObservable (rseq k α) (Fseq k α))
    (Zseq : ℕ → ι → ℝ)
    (hos_bd : ∃ B_os : ℝ, 0 ≤ B_os ∧ ∀ᶠ k in atTop, ∀ α : ι,
      (Zseq k α) ^ 2 *
        osCorrelator N (spIsoTorus (2 * Mseq k) (Ls_seq k)) (βseq k) (Fseq k α) 0 ≤ B_os)
    (huv_os : ∀ α : ι,
      Tendsto
        (fun k =>
          ((mseq k : ℝ) *
            Real.log (max 1 ((Zseq k α) ^ 2 *
              wilsonVariance N (spIsoTorus (2 * Mseq k) (Ls_seq k)) (βseq k) (Fseq k α)))) /
          (Mseq k : ℝ))
        atTop (nhds 0)) :
    let Lseq : ℕ → Fin 4 → ℕ := fun k => spIsoTorus (2 * Mseq k) (Ls_seq k)
    let aseq2 : ℕ → ℕ := fun k => min ((2 * mseq k + 1) / 2) (Lseq k 0 - 1)
    let Fext : ∀ k, Option ι → GaugeConfig N (Lseq k) → ℝ := fun k o =>
      match o with
      | none => fun U => zeroSliceOctahedralScalarPlaquette (0 : Site4D (Lseq k))
          (timeShiftConfig ((aseq2 k : ℕ) : ZMod (Lseq k 0)) U)
      | some α => Fseq k α
    let Zext : ℕ → Option ι → ℝ := fun k o =>
      match o with
      | none => (Real.sqrt (osCorrelator N (Lseq k) (βseq k) (Fext k none) 0))⁻¹
      | some α => Zseq k α
    Fintype.card OctahedralGroup48 = 48 ∧
      Fintype.card OctahedralChargeGroup96 = 96 ∧
      (∀ k : ℕ, Function.Injective
        (MulAction.toPermHom OctahedralGroup48
          (Site4D (spIsoTorus (2 * Mseq k) (Ls_seq k))))) ∧
      (∀ (k : ℕ) (a b : OctahedralChargeGroup96)
        (U : GaugeConfig N (spIsoTorus (2 * Mseq k) (Ls_seq k))),
        octahedralChargeActConfig (a * b) U =
          octahedralChargeActConfig b (octahedralChargeActConfig a U) ∧
        zeroSliceOctahedralScalarPlaquette 0 (octahedralChargeActConfig a U) =
          zeroSliceOctahedralScalarPlaquette 0 U) ∧
      (∀ (k : ℕ) (G : GaugeConfig N (spIsoTorus (2 * Mseq k) (Ls_seq k)) → ℝ) (τ : ℕ),
        (∀ U, G (chargeConjConfig U) = -G U) →
          osCrossCorrelator N (spIsoTorus (2 * Mseq k) (Ls_seq k)) (βseq k)
            (zeroSliceOctahedralScalarPlaquette 0) G τ = 0) ∧
      δ * ((-Real.log q₀) / d_blk) ≤ B_step ∧
      0 < B_step ∧
      ∃ (φ : ℕ → ℕ) (Γ : Option ι → Option ι → ℕ → ℝ)
        (hΓ : IsJointMultiChannelOSGramFamily Γ)
        (hbd : ∀ o₁ o₂ : Option ι, ∃ B : ℝ, ∀ n : ℕ, |Γ o₁ o₂ n| ≤ B)
        (H_cont : ℝ → ℝ),
        StrictMono φ ∧
        (∀ (o₁ o₂ : Option ι) (n : ℕ),
          Tendsto
            (fun j =>
              (Zext (φ j) o₁ * Zext (φ j) o₂) *
                osCrossCorrelator N (Lseq (φ j)) (βseq (φ j))
                  (Fext (φ j) o₁) (Fext (φ j) o₂) (n * (2 * mseq (φ j))))
            atTop (nhds (Γ o₁ o₂ n))) ∧
        Γ none none 0 = 1 ∧
        osChannelClass hΓ none ≠ 0 ∧
        osQuotientNormSq hΓ (osChannelClass hΓ none) = 1 ∧
        Real.exp (-2 * B_step) ≤ osQuotientShiftOpNorm hΓ hbd 1 ∧
        osQuotientShiftOpNorm hΓ hbd 1 ≤ Real.exp (-(2 * δ) * ((-Real.log q₀) / d_blk)) ∧
        Real.exp (-(2 * δ) * ((-Real.log q₀) / d_blk)) < 1 ∧
        (∀ n : ℕ, osQuotientShiftOpNorm hΓ hbd n = (osQuotientShiftOpNorm hΓ hbd 1) ^ n) ∧
        (∀ (n : ℕ) (Ψ : OSQuotientSpace hΓ),
          osQuotientNormSq hΓ (osQuotientShift hΓ hbd n Ψ) ≤
            Real.exp (-2 * osQuotientSpectralGap hΓ hbd (2 * δ) * ((n : ℝ) * (2 * δ))) *
              osQuotientNormSq hΓ Ψ) ∧
        Continuous H_cont ∧
        H_cont 0 = 1 ∧
        (∀ {s t : ℝ}, 0 ≤ s → s ≤ t →
          0 ≤ H_cont s - H_cont t ∧
            H_cont s - H_cont t ≤ (B_step / δ) * (t - s)) ∧
        (∀ T : ℝ, 0 ≤ T → ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
          ∀ t ∈ Set.Icc (0 : ℝ) T,
            |posTimeStepCorrelator N (Lseq (φ j)) (βseq (φ j))
              (zeroSliceOctahedralScalarPlaquette 0) (2 * mseq (φ j))
              (twoLoopLatticeSpacing N Λ_L (βseq (φ j))) t - H_cont t| < ε) ∧
        (∀ n : ℕ, Γ none none n = H_cont ((n : ℝ) * (2 * δ))) ∧
        (∀ Δt : ℝ, 0 < Δt →
          IsStieltjesHankelPositiveCorrelator (fun n : ℕ => H_cont ((n : ℝ) * Δt)) ∧
            IsContinuumOSCorrelator (fun n : ℕ => H_cont ((n : ℝ) * Δt))) ∧
        (∀ t : ℝ, 0 ≤ t →
          0 < H_cont t ∧
            Real.exp (-(B_step / δ) * t) ≤ H_cont t ∧
            H_cont t ≤ Real.exp (-((-Real.log q₀) / d_blk) * t)) ∧
        (∃ m_gap : ℝ,
          0 < (-Real.log q₀) / d_blk ∧
          (-Real.log q₀) / d_blk ≤ osQuotientSpectralGap hΓ hbd (2 * δ) ∧
          osQuotientSpectralGap hΓ hbd (2 * δ) ≤ m_gap ∧
          m_gap ≤ B_step / δ ∧
          Tendsto (continuumEffectiveMass (2 * δ) (Γ none none)) atTop (nhds m_gap) ∧
          Tendsto (fun t : ℝ => (-Real.log (H_cont t)) / t) atTop (nhds m_gap) ∧
          ∀ Δt : ℝ, 0 < Δt →
            Tendsto (continuumEffectiveMass Δt (fun n : ℕ => H_cont ((n : ℝ) * Δt)))
              atTop (nhds m_gap)) := by
  have hN1 : 1 ≤ N := by omega
  have h2δ : 0 < 2 * δ := by positivity
  let aseq : ℕ → ℝ := fun k => twoLoopLatticeSpacing N Λ_L (βseq k)
  have ha0 : Tendsto aseq atTop (nhds 0) :=
    (tendsto_twoLoopLatticeSpacing_zero hN1 hΛ).comp hβ_top
  have ha_pos_ev : ∀ᶠ k in atTop, 0 < aseq k :=
    (hβ_top.eventually_gt_atTop 0).mono fun k hβk => twoLoopLatticeSpacing_pos hN1 hΛ hβk
  have hmesh2 : Tendsto (fun k => ((2 * mseq k : ℕ) : ℝ) * aseq k) atTop (nhds (2 * δ)) := by
    have h1 := hmesh.const_mul 2
    refine h1.congr' (Filter.Eventually.of_forall fun k => ?_)
    dsimp only [aseq]; push_cast; ring
  have htemp2 : Tendsto
      (fun k => (((2 * mseq k : ℕ) : ℝ) ^ 2 * βseq k) / (Mseq k : ℝ))
      atTop (nhds 0) := by
    have h1 : Tendsto (fun k => 4 * (((mseq k : ℝ) ^ 2 * βseq k) / (Mseq k : ℝ)))
        atTop (nhds (4 * 0)) := htemp_sched.const_mul 4
    rw [mul_zero] at h1
    refine h1.congr' (Filter.Eventually.of_forall fun k => ?_)
    push_cast; ring
  have huv2 : ∀ α : ι,
      Tendsto
        (fun k =>
          (((2 * mseq k : ℕ) : ℝ) *
            Real.log (max 1 ((Zseq k α) ^ 2 *
              wilsonVariance N (spIsoTorus (2 * Mseq k) (Ls_seq k)) (βseq k) (Fseq k α)))) /
          (Mseq k : ℝ))
        atTop (nhds 0) := by
    intro α
    have h1 : Tendsto (fun k => 2 * (((mseq k : ℝ) *
        Real.log (max 1 ((Zseq k α) ^ 2 *
          wilsonVariance N (spIsoTorus (2 * Mseq k) (Ls_seq k)) (βseq k) (Fseq k α)))) /
        (Mseq k : ℝ))) atTop (nhds (2 * 0)) := (huv_os α).const_mul 2
    rw [mul_zero] at h1
    refine h1.congr' (Filter.Eventually.of_forall fun k => ?_)
    push_cast; ring
  have hMa_top : Tendsto (fun k => (Mseq k : ℝ) * aseq k) atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro B
    filter_upwards [hphys_time.eventually_ge_atTop (2 * B)] with k hk
    have hL0 : ((2 * Mseq k : ℕ) : ℝ) * aseq k = 2 * ((Mseq k : ℝ) * aseq k) := by
      push_cast; ring
    linarith
  have hm1_ev : ∀ᶠ k in atTop, 1 ≤ mseq k := by
    filter_upwards [hmesh.eventually (lt_mem_nhds (half_lt_self hδ)),
      ha0.eventually (gt_mem_nhds (half_pos hδ)), ha_pos_ev] with k hkm hka hkap
    by_contra hlt
    have hm0 : mseq k = 0 := by omega
    rw [hm0, Nat.cast_zero, zero_mul] at hkm
    linarith
  have h2m_M_ev : ∀ᶠ k in atTop, 2 * mseq k ≤ Mseq k := by
    filter_upwards [hmesh.eventually (gt_mem_nhds (by linarith : δ < δ + 1)),
      hMa_top.eventually_ge_atTop (2 * (δ + 1) + 1), ha_pos_ev] with k hkm hkMa hkap
    have hprod : ((2 * mseq k : ℕ) : ℝ) * aseq k ≤ (Mseq k : ℝ) * aseq k := by
      push_cast; dsimp only [aseq] at *; linarith
    exact_mod_cast le_of_mul_le_mul_right hprod hkap
  have hlog2 : ∀ᶠ k in atTop,
      halfIntervalLogStepSum
        (sliceConnectedCorrelator N (spIsoTorus (2 * Mseq k) (Ls_seq k)) (βseq k)
          (zeroSliceOctahedralScalarPlaquette 0))
        (2 * mseq k) ≤ B_step := by
    filter_upwards [hm1_ev, h2m_M_ev, hβ_top.eventually_gt_atTop 0, hsingle_step]
      with k hm1k h2mk hβk hstk
    have hM2k : 2 ≤ Mseq k := by omega
    let Ck := sliceConnectedCorrelator N (spIsoTorus (2 * Mseq k) (Ls_seq k)) (βseq k)
      (zeroSliceOctahedralScalarPlaquette 0)
    have hall_pos : ∀ τ : ℕ, 0 < Ck τ :=
      (zeroSliceOctahedralScalarPlaquette_correlator_pos_and_ratio_ge
        (L := spIsoTorus (2 * Mseq k) (Ls_seq k)) hN rfl hM2k (fun _ => hLs3 k) hβk 0).1
    have hlc : ∀ τ : ℕ, mseq k + 1 ≤ τ → τ ≤ 2 * mseq k → (Ck τ) ^ 2 ≤ Ck (τ - 1) * Ck (τ + 1) :=
      fun τ hlo hhi => sliceConnectedCorrelator_unit_logConvex
        (L := spIsoTorus (2 * Mseq k) (Ls_seq k)) rfl hM2k (le_of_lt hβk)
        (isZeroSliceSpatialObservable_zeroSliceOctahedralScalarPlaquette 0)
        (zeroSliceOctahedralScalarPlaquette_gaugeTransform 0)
        (continuous_zeroSliceOctahedralScalarPlaquette 0) (by omega) (by omega)
    exact halfIntervalLogStepSum_two_mul_le_of_singleStep Ck hm1k
      (fun τ _ _ => hall_pos τ) hlc hstk
  have hmain :=
    exists_subseq_spIso_A1ppCertified_osQuotient_and_continuousTime_massGap_of_spatialCollarVarianceFloor_and_logStepSum
      hN hΛ h2δ hd hq_pos hq_lt1 Mseq Ls_seq hLs3 βseq hβ_top
      hphys_time hphys_space (fun k => 2 * mseq k) hmesh2 htemp2
      hseq_collar_floor hlog2 rseq hR_phys Fseq hF Zseq hos_bd huv2
  rcases hmain with ⟨h48, h96, hinj, hact, horth, hB_ge, hB_pos,
    φ, Γ, hΓ, hbd, H_cont, hφ, hconv, hΓ0, hne0, hnorm1,
    hc2_op, hop_ub, hub_lt1, hpow, hshift, hH_cont, hH0, hH_lip,
    hH_unif, hΓH, hH_st, hH_sand, ⟨m_gap, hm_pos, hm_lb, hm_mid, hm_ub, hm1, hm2, hm3⟩⟩
  have hdiv_cancel : (2 * B_step) / (2 * δ) = B_step / δ :=
    mul_div_mul_left B_step δ (by norm_num : (2 : ℝ) ≠ 0)
  have hB_ge' : δ * ((-Real.log q₀) / d_blk) ≤ B_step := by linarith
  rw [hdiv_cancel] at hm_ub
  refine ⟨h48, h96, hinj, hact, horth, hB_ge', hB_pos,
    φ, Γ, hΓ, hbd, H_cont, hφ, hconv, hΓ0, hne0, hnorm1,
    hc2_op, hop_ub, hub_lt1, hpow, hshift, hH_cont, hH0, ?_,
    hH_unif, hΓH, hH_st, ?_, ⟨m_gap, hm_pos, hm_lb, hm_mid, hm_ub, hm1, hm2, hm3⟩⟩
  · intro s t hs hst
    have h := hH_lip hs hst
    rwa [hdiv_cancel] at h
  · intro t ht
    have h := hH_sand t ht
    rwa [hdiv_cancel] at h

/-- **Continuum Exponential Convergence & Doubled-Reference Half-Interval Bound on the Abstract
Profile `twoExpLogConvexProfile`**:
Even though `twoExpLogConvexProfile (2 * k)` (`a_k = 1 / (2 * k)`) violates the `[k, 2 * k]`
half-interval bound (`halfIntervalLogStepSum (C_{2k}) (2 * k) → +∞` and
`C_{2k}(2 * k) / C_{2k}(k) → 0`), its right-endpoint single-step bound at `2 * k` implies:
1. Uniform doubled-reference half-interval bound `halfIntervalLogStepSum (C_{2k}) (4 * k) ≤ 17`
   for all `k ≥ 1`; and
2. Pointwise convergence of the `C_{2k}(2 * k)`-normalized step correlator
   `C_{2k}(2 * k + ⌊2 * k * t⌋) / C_{2k}(2 * k) → exp(-t)` for every `t ≥ 0` as `k → ∞`. -/
theorem twoExpLogConvexProfile_doubledHalfInterval_and_normalizedStep_tendsto_exp :
    (∀ k : ℕ, 1 ≤ k →
      halfIntervalLogStepSum (twoExpLogConvexProfile (2 * k)) (4 * k) ≤ 17) ∧
      (∀ t : ℝ, 0 ≤ t →
        Tendsto
          (fun k : ℕ =>
            twoExpLogConvexProfile (2 * k) (2 * k + Nat.floor (((2 * k : ℕ) : ℝ) * t)) /
              twoExpLogConvexProfile (2 * k) (2 * k))
          atTop (nhds (Real.exp (-t)))) := by
  refine ⟨fun k hk1 => ?_, fun t ht => ?_⟩
  · have h4k : 4 * k = 2 * (2 * k) := by ring
    rw [h4k]
    refine halfIntervalLogStepSum_two_mul_le_of_singleStep
      (twoExpLogConvexProfile (2 * k)) (by omega : 1 ≤ 2 * k)
      (fun τ _ _ => (twoExpLogConvexProfile_pos_and_logConvex (2 * k) τ).1)
      (fun τ hlo _ => ?_)
      (twoExpLogConvexProfile_rightStepBounded_but_halfIntervalLogStepSum_atTop.1 k hk1)
    have hlc0 := (twoExpLogConvexProfile_pos_and_logConvex (2 * k) (τ - 1)).2
    have h1 : τ - 1 + 1 = τ := by omega
    have h2 : τ - 1 + 2 = τ + 1 := by omega
    rwa [h1, h2] at hlc0
  · let dk : ℕ → ℕ := fun k => Nat.floor (((2 * k : ℕ) : ℝ) * t)
    have hexp_decay : Tendsto (fun k : ℕ => Real.exp (-(k : ℝ) / 2 + 1)) atTop (nhds 0) := by
      have hbot : Tendsto (fun k : ℕ => -(k : ℝ) / 2 + 1) atTop atBot := by
        rw [Filter.tendsto_atBot]
        intro b
        filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (2 * (1 - b)) + 1)] with k hk
        have hceil : 2 * (1 - b) ≤ (k : ℝ) :=
          le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (Nat.le_succ _) hk)
        linarith
      exact Real.tendsto_exp_atBot.comp hbot
    have hnum1 : Tendsto (fun k : ℕ => Real.exp (-(k : ℝ) / 2 + 1 - (dk k : ℝ)))
        atTop (nhds 0) := by
      refine squeeze_zero (fun _ => le_of_lt (Real.exp_pos _)) (fun k => ?_) hexp_decay
      apply Real.exp_le_exp.mpr
      have hdk_nn : (0 : ℝ) ≤ (dk k : ℝ) := Nat.cast_nonneg (dk k)
      linarith
    have hquot_t : Tendsto (fun k : ℕ => (dk k : ℝ) / ((2 * k : ℕ) : ℝ)) atTop (nhds t) := by
      have hinv0 : Tendsto (fun k : ℕ => t - 1 / ((2 * k : ℕ) : ℝ)) atTop (nhds t) := by
        have h1 : Tendsto (fun k : ℕ => (((2 * k : ℕ) : ℝ))⁻¹) atTop (nhds 0) := by
          have h2 : Tendsto (fun k : ℕ => (2 : ℝ) * (k : ℝ)) atTop atTop :=
            Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop
          refine (tendsto_inv_atTop_zero.comp h2).congr' (Filter.Eventually.of_forall fun k => ?_)
          push_cast; rfl
        simpa only [one_div, sub_zero] using tendsto_const_nhds.sub h1
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hinv0 tendsto_const_nhds ?_ ?_
      · filter_upwards [Filter.eventually_ge_atTop 1] with k hk1
        have h2k_pos : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * k)
        have hgt := Nat.lt_floor_add_one (((2 * k : ℕ) : ℝ) * t)
        rw [sub_div' (ne_of_gt h2k_pos), div_le_div_iff_of_pos_right h2k_pos]
        dsimp only [dk]; linarith
      · filter_upwards [Filter.eventually_ge_atTop 1] with k hk1
        have h2k_pos : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * k)
        have hfl0 := Nat.floor_le (mul_nonneg (le_of_lt h2k_pos) ht)
        have hfl : (dk k : ℝ) ≤ t * ((2 * k : ℕ) : ℝ) := by dsimp only [dk]; linarith
        exact (div_le_iff₀ h2k_pos).mpr hfl
    have hnum2 : Tendsto (fun k : ℕ => Real.exp (-((dk k : ℝ) / ((2 * k : ℕ) : ℝ))))
        atTop (nhds (Real.exp (-t))) :=
      Real.continuous_exp.continuousAt.tendsto.comp hquot_t.neg
    have hfrac :
        Tendsto
          (fun k : ℕ =>
            (Real.exp (-(k : ℝ) / 2 + 1 - (dk k : ℝ)) +
                Real.exp (-((dk k : ℝ) / ((2 * k : ℕ) : ℝ)))) /
              (Real.exp (-(k : ℝ) / 2 + 1) + 1))
          atTop (nhds (Real.exp (-t))) := by
      have hlim := Filter.Tendsto.div (hnum1.add hnum2)
        (hexp_decay.add tendsto_const_nhds) (by norm_num : (0 : ℝ) + 1 ≠ 0)
      rw [zero_add, zero_add, div_one] at hlim
      exact hlim
    refine hfrac.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk1
    have h2k_ne : ((2 * k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : 2 * k ≠ 0)
    let c : ℝ := Real.exp (-3 * ((2 * k : ℕ) : ℝ) / 4 - 1)
    have hc_ne : c ≠ 0 := ne_of_gt (Real.exp_pos _)
    have hnum_eq :
        twoExpLogConvexProfile (2 * k) (2 * k + dk k) =
          c * (Real.exp (-(k : ℝ) / 2 + 1 - (dk k : ℝ)) +
            Real.exp (-((dk k : ℝ) / ((2 * k : ℕ) : ℝ)))) := by
      unfold twoExpLogConvexProfile
      dsimp only [c]
      rw [mul_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      · congr 1; push_cast; ring
      · congr 1
        have hdiv_add : ((2 * k + dk k : ℕ) : ℝ) / ((2 * k : ℕ) : ℝ) =
            1 + (dk k : ℝ) / ((2 * k : ℕ) : ℝ) := by
          push_cast; field_simp [h2k_ne]
        rw [hdiv_add]; push_cast; ring
    have hden_eq :
        twoExpLogConvexProfile (2 * k) (2 * k) =
          c * (Real.exp (-(k : ℝ) / 2 + 1) + 1) := by
      unfold twoExpLogConvexProfile
      dsimp only [c]
      rw [mul_add, mul_one, ← Real.exp_add]
      congr 1
      · congr 1; push_cast; ring
      · congr 1
        have hdiv_self : ((2 * k : ℕ) : ℝ) / ((2 * k : ℕ) : ℝ) = 1 := div_self h2k_ne
        rw [hdiv_self]
    rw [hnum_eq, hden_eq, mul_div_mul_left _ _ hc_ne]

end TruthMines.YangMills4DMassGap
