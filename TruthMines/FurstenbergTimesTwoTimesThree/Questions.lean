import TruthMines.Frontier
import TruthMines.FurstenbergTimesTwoTimesThree.TorsionOrbitGrowth
import TruthMines.FurstenbergTimesTwoTimesThree.KloecknerAndWienerBarriers

/-!
# Named Questions and Frontier for Furstenberg's `×2, ×3` Invariant Measure Conjecture

Hillel Furstenberg (*Math. Systems Theory* 1 (1967), 1–49) conjectured that normalized Haar/Lebesgue
measure is the unique atomless Borel probability measure on `𝕋 = ℝ / ℤ` (`AddCircle (1 : ℝ)`) that
is jointly invariant and ergodic under `x ↦ 2x` and `x ↦ 3x` (and more generally under `×p` and
`×q` for any multiplicatively independent integers `p, q ≥ 2`). Daniel Rudolph (*Invent. Math.* 99
(1990), 455–487) and Aimee S. A. Johnson (*Israel J. Math.* 80 (1992), 285–310) settled the
positive-entropy regime, leaving zero-entropy singular non-Rajchman measures as the open frontier.

This module registers:
* two open landmark questions: `FurstenbergTwoThreeMeasureRigidity` and `FurstenbergPTimesQMeasureRigidity`, and
* five settled non-weakening reductions and machine-checked literature obstructions:
  - `FurstenbergArbitrarySublatticeEquivalence` (reducing `FurstenbergTwoThreeMeasureRigidity` without
    weakening to Fourier vanishing on the coprime-to-`6` multiples `D · m` of *some* `μ`-dependent
    modulus `D ≥ 1`),
  - `RajchmanTimesPInvarianceCollapse` (every `×p`-invariant Rajchman probability measure for `p ≥ 2`
    is Haar measure),
  - `SmoothRayWienerCesaroBarrier` (the `{2, 3}`-smooth indicator sequence satisfies `(×2, ×3)`
    invariance and Wiener's exact atomlessness `L²`-Cesàro limit `0` while remaining nonzero, yet
    cannot come from any Borel probability measure at any nonzero amplitude `ε`),
  - `KloecknerInfinitesimalPreimageBarrier` (Benoît Kloeckner's 2015 continuous zero-mean nonzero
    Kubo primitive simultaneously invariant under both the `2`-fold and `3`-fold preimage-sum
    operators, ruling out linearized `W₁`-tangent proofs around Haar measure), and
  - `FurstenbergQuadraticLogTorsionGrowth` (quadratic logarithmic lower bound `L^2 < |H|` for
    `(×p, ×q)`-invariant torsion orbits modulo `r ≥ (p*q)^L`, contrasted with linear size `L` on
    Mersenne moduli `2^L - 1` for `(×2, ×4)`).
-/

set_option autoImplicit false

namespace TruthMines.FurstenbergTimesTwoTimesThree

open MeasureTheory Filter

/-! ## Open landmark questions -/

/-- **Furstenberg's `×2, ×3` Invariant Measure Conjecture** (Furstenberg 1967):
Every atomless (`NullSingletonClass`) Borel probability measure on `AddCircle (1 : ℝ)` that is
jointly invariant and ergodic under `×2` and `×3` equals `AddCircle.haarAddCircle`. -/
@[open_question, search_keys "Furstenberg x2 x3 conjecture" "Furstenberg times 2 times 3" "invariant measure circle 2x 3x" "Rudolph Furstenberg conjecture"]
def FurstenbergTwoThreeMeasureRigidity : Prop :=
  FurstenbergTimesTwoTimesThreeConjecture

/-- **Furstenberg's `×p, ×q` Invariant Measure Conjecture** (multiplicatively independent bases):
For all multiplicatively independent `p, q ≥ 2`, every atomless jointly `(×p, ×q)`-ergodic Borel
probability measure on `AddCircle (1 : ℝ)` equals `AddCircle.haarAddCircle`. -/
@[open_question, search_keys "Furstenberg times p times q" "multiplicatively independent circle endomorphisms" "Johnson Rudolph measure rigidity" "AddCircle invariant measure"]
def FurstenbergPTimesQMeasureRigidity : Prop :=
  FurstenbergTimesPTimesQConjecture

/-! ## Settled non-weakening reductions and literature obstructions -/

/-- **Non-Weakening Arbitrary-Sublattice Equivalence for Furstenberg `×2, ×3`**:
`FurstenbergTimesTwoTimesThreeConjecture` is strictly equivalent to the existence, for each atomless
jointly `(×2, ×3)`-ergodic Borel probability measure `μ` on `AddCircle (1 : ℝ)`, of at least one
modulus `D ≥ 1` such that `measureFourierCoeff μ (D * m) = 0` for all `m ≥ 1` coprime to `6`. -/
@[open_question, search_keys "Furstenberg Fourier sublattice reduction" "coprime to 6 Fourier coefficients" "lacunary Van der Corput circle measure" "Furstenberg x2 x3 equivalence"]
def FurstenbergArbitrarySublatticeEquivalence : Prop :=
  FurstenbergTimesTwoTimesThreeConjecture ↔
    ∀ (μ : Measure (AddCircle (1 : ℝ))),
      IsProbabilityMeasure μ →
      NullSingletonClass μ →
      IsJointlyTimesErgodic 2 3 μ →
      ∃ D : ℕ, 0 < D ∧
        ∀ m : ℕ, 0 < m → Nat.Coprime m 6 → measureFourierCoeff μ ((D : ℤ) * (m : ℤ)) = 0

/-- Proof of `FurstenbergArbitrarySublatticeEquivalence`. -/
theorem furstenbergArbitrarySublatticeEquivalence_proved :
    FurstenbergArbitrarySublatticeEquivalence :=
  furstenbergTimesTwoTimesThree_iff_arbitrarySublattice

/-- **Rajchman `×p`-Invariance Rigidity Collapse for Circle Measures**:
For every `p ≥ 2`, any `×p`-invariant Borel probability measure on `AddCircle (1 : ℝ)` whose Fourier
coefficients decay to `0` at infinity (`IsRajchmanMeasure`) equals `AddCircle.haarAddCircle`. -/
@[open_question, search_keys "Rajchman measure times p invariant" "Lyons Furstenberg Rajchman" "Fourier decay circle endomorphism" "non-Rajchman singular measure"]
def RajchmanTimesPInvarianceCollapse : Prop :=
  ∀ (p : ℕ), 2 ≤ p →
    ∀ (μ : Measure (AddCircle (1 : ℝ))),
      IsProbabilityMeasure μ →
      IsTimesInvariant p μ →
      IsRajchmanMeasure μ →
      μ = AddCircle.haarAddCircle

/-- Proof of `RajchmanTimesPInvarianceCollapse`. -/
theorem rajchmanTimesPInvarianceCollapse_proved :
    RajchmanTimesPInvarianceCollapse :=
  fun _ hp _ hprob hinv hraj =>
    @eq_haarAddCircle_of_isTimesInvariant_of_rajchman _ hp _ hprob hinv hraj

/-- **The `{2, 3}`-Smooth Wiener–Cesàro Spectral Barrier & Herglotz–Bochner Collapse**:
`smoothRaySeq` satisfies normalization (`c_0 = 1`), Hermitian symmetry, `‖c_k‖ ≤ 1`, exact `(×2, ×3)`
invariance, and Wiener's exact atomlessness `L²`-Cesàro limit `0` with `c_1 = 1 ≠ 0`, while no Borel
probability measure on `AddCircle (1 : ℝ)` can perturb Haar measure along `{2, 3}`-smooth
frequencies with any nonzero amplitude `ε ≠ 0`. -/
@[open_question, search_keys "Wiener lemma Cesaro spectral barrier" "2-3 smooth Fourier sequence" "Herglotz Bochner positivity Furstenberg" "lacunary 8^i arrowhead"]
def SmoothRayWienerCesaroBarrier : Prop :=
  (smoothRaySeq 0 = 1 ∧
    (∀ k : ℤ, smoothRaySeq (-k) = starRingEnd ℂ (smoothRaySeq k)) ∧
    (∀ k : ℤ, ‖smoothRaySeq k‖ ≤ 1) ∧
    (∀ k : ℤ, smoothRaySeq (2 * k) = smoothRaySeq k) ∧
    (∀ k : ℤ, smoothRaySeq (3 * k) = smoothRaySeq k) ∧
    Tendsto
      (fun N : ℕ => ((2 * (N : ℝ) + 1)⁻¹) *
        ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ‖smoothRaySeq k‖ ^ 2)
      atTop (nhds 0) ∧
    smoothRaySeq 1 ≠ 0) ∧
  (∀ (ε : ℂ), ε ≠ 0 →
    ¬ ∃ (μ : Measure (AddCircle (1 : ℝ))), IsProbabilityMeasure μ ∧
      (∀ k : ℤ, k ≠ 0 →
        measureFourierCoeff μ k = (open Classical in if IsTwoThreeSmooth k.natAbs then ε else 0)))

/-- Proof of `SmoothRayWienerCesaroBarrier`. -/
theorem smoothRayWienerCesaroBarrier_proved :
    SmoothRayWienerCesaroBarrier :=
  ⟨smoothRaySeq_wiener_cesaro_barrier, fun _ hε => no_probability_measure_perturbation_along_smoothRay hε⟩

/-- **Kloeckner's (2015) Infinitesimal Preimage-Sum Obstruction on `AddCircle (1 : ℝ)`**:
There exists a continuous zero-mean nonzero function `U : AddCircle (1 : ℝ) → ℂ` that is
simultaneously invariant under both the `2`-fold and `3`-fold preimage-sum Kubo operators for all
`t ∈ ℝ`, ruling out linearized Wasserstein-`1` tangent proofs around Haar measure. -/
@[open_question, search_keys "Kloeckner infinitesimal Furstenberg conjecture" "Kubo preimage sum functional equation" "Wasserstein tangent Haar measure" "ETDS 2015 Furstenberg counterexample"]
def KloecknerInfinitesimalPreimageBarrier : Prop :=
  ∃ U : AddCircle (1 : ℝ) → ℂ,
    Continuous U ∧
    (∫ x : AddCircle (1 : ℝ), U x ∂AddCircle.haarAddCircle) = 0 ∧
    (∫ x : AddCircle (1 : ℝ), U x * fourier (-1) x ∂AddCircle.haarAddCircle) = 1 ∧
    (∀ t : ℝ,
      U ((t / 2 : ℝ) : AddCircle (1 : ℝ)) + U (((t + 1) / 2 : ℝ) : AddCircle (1 : ℝ)) =
        U (t : AddCircle (1 : ℝ))) ∧
    (∀ t : ℝ,
      U ((t / 3 : ℝ) : AddCircle (1 : ℝ)) + U (((t + 1) / 3 : ℝ) : AddCircle (1 : ℝ)) +
        U (((t + 2) / 3 : ℝ) : AddCircle (1 : ℝ)) =
        U (t : AddCircle (1 : ℝ)))

/-- Proof of `KloecknerInfinitesimalPreimageBarrier`. -/
theorem kloecknerInfinitesimalPreimageBarrier_proved :
    KloecknerInfinitesimalPreimageBarrier :=
  ⟨kloecknerPrimitive,
    kloecknerPrimitive_continuous,
    kloecknerPrimitive_integral_zero,
    kloecknerPrimitive_fourier_one,
    kloecknerPrimitive_two_preimage_sum,
    kloecknerPrimitive_three_preimage_sum⟩

/-- **Furstenberg's Quadratic Logarithmic `(×p, ×q)`-Torsion Orbit Lower Bound**:
For all multiplicatively independent `p, q ≥ 2`, every `(×p, ×q)`-invariant subset `H ⊆ ZMod r`
containing a unit mod `r` with `Nat.Coprime r (p * q)` and `(p * q) ^ L ≤ r` satisfies
`L ^ 2 < H.card`. -/
@[open_question, search_keys "Furstenberg torsion orbit growth" "multiplicatively independent subgroup ZMod" "quadratic logarithmic orbit bound" "Furstenberg Theorem IV.1"]
def FurstenbergQuadraticLogTorsionGrowth : Prop :=
  ∀ (p q r L : ℕ),
    MultiplicativelyIndependent p q →
    Nat.Coprime r (p * q) →
    (p * q) ^ L ≤ r →
    ∀ (u : (ZMod r)ˣ) (H : Finset (ZMod r)),
      IsTimesInvariantModSet p q r u H →
      L ^ 2 < H.card

/-- Proof of `FurstenbergQuadraticLogTorsionGrowth`. -/
theorem furstenbergQuadraticLogTorsionGrowth_proved :
    FurstenbergQuadraticLogTorsionGrowth :=
  fun _ _ _ _ hMI hcop hr u H hH =>
    quadratic_log_torsion_orbit_lower_bound hMI hcop hr u H hH

end TruthMines.FurstenbergTimesTwoTimesThree
