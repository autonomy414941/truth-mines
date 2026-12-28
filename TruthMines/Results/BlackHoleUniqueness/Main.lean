module

public import TruthMines.Results.BlackHoleUniqueness.HorizonJetAgreement

/-!
# Local Non-Uniqueness and Finite-Jet Non-Determination of 4D Pure-Vacuum Spacetimes Containing an Extremal Kerr Killing Horizon

Main entry point for `TruthMines.BlackHoleUniqueness`, answering in the negative the local vacuum
uniqueness question posed by J. Lucietti (*Gen. Relativ. Gravit.* **58**, no. 7, Paper No. 79,
6 pp., July 2026, p. 4, closing paragraph: *"is the extremal Kerr black hole solution the unique
vacuum spacetime that contains an extremal Kerr Killing horizon?"*; cf. Y. Huang, J. Li, and
X.-P. Zhu, `arXiv:2611.03766v1`, §3) and establishing the four-dimensional `Λ = 0` (`A = -1 < 0`)
counterpart to the `Λ > 0` (`A > 0`) finite transverse-jet determination and local rigidity theorems
of D. Katona and J. Lucietti (*Lett. Math. Phys.* **114**:18, 2024, `arXiv:2309.04238`) and Y. Zhou
(`arXiv:2611.11495v2`, Dec 2026, Theorems 1.1, 5.1, and 6.1).

## Single Main Result (`extremal_kerr_horizon_local_vacuum_nonuniqueness`)

For every Kerr rotation scale `a₀ > 0`, finite multipole truncation order `N ≥ 2`, and coefficient
function `q : ℕ → ℝ` evaluated on `Finset.Icc 2 N` (`(q₂, …, q_N) ∈ ℝ^{N-1}`, allowing mixed even
and odd multipoles simultaneously):

1. **Two-sided two-chart `C^∞(S²)` pure-vacuum collar and degenerate (`κ = 0`) Killing horizon**:
   There exists `r_star > 0` such that on `{z ∈ ℝ⁴ | |z 1| < r_star}` in both North (`b = true`)
   and South (`b = false`) stereographic polar charts covering all of `S²` (including both poles
   `(v, 0, 0, 0)`), `distortedExtremalKerrPolarMetric4 b a₀ N q` satisfies the 4D pure-vacuum
   Einstein equations (`SatisfiesEinsteinVacuum4`), admits `{z 1 = 0}` as a smooth degenerate
   (`κ = 0`) Killing horizon (`IsDegenerateKillingHorizon4`), pulls back the cylindrical Weyl–Ernst
   metric away from the poles, and glues across `{X² + Y² ≠ 0}` via `stereoTransition4`.
2. **Supporting zero-multipole identification with textbook extremal Kerr**:
   When `q` vanishes on `Finset.Icc 2 N`, `distortedExtremalKerrPolarMetric4 b a₀ N q` and its
   regular polar domain coincide with `extremalKerrPolarMetric4 b a₀` and
   `extremalKerrPolarDomain4 b a₀`, whose cylindrical restriction pulls back textbook ingoing
   Eddington–Finkelstein extremal Kerr (which in turn pulls back to exterior Boyer–Lindquist
   extremal Kerr).
3. **Unconditional intrinsic extremal Kerr horizon geometry and arbitrary-`C^k` 4D spacetime
   horizon-jet agreement across all of `S²`**:
   - Unconditionally for every `q` (even when `q₂ ≠ 0`), all 15 non-`(1, 1)` metric components of
     `distortedExtremalKerrPolarMetric4 b a₀ N q` agree identically on `{z 1 = 0}` in both charts
     (including both poles) with `extremalKerrPolarMetric4 b a₀`, so every member induces the exact
     extremal Kerr degenerate Killing horizon geometry on `{z 1 = 0} = ℝ × S²`.
   - For every `k : ℕ`, whenever `q m = 0` for all `m ∈ Finset.Icc 2 (k + 2)`, all `j`-th 4D Fréchet
     derivatives `iteratedFDeriv ℝ j` (`0 ≤ j ≤ k`) of all 16 metric components (including `(1, 1)`)
     of `distortedExtremalKerrPolarMetric4 b a₀ N q` coincide at every horizon point `z` (`z 1 = 0`)
     of both charts `b : Bool` (including both poles) with `extremalKerrPolarMetric4 b a₀`.
4. **Global two-chart `S²` equatorial-reflection duality and unmarked `C^m` (`2 ≤ m ≤ ∞`) local
   non-isometry across `S²`**:
   - Across the entire polar domain including both North and South poles `(v, r, 0, 0)`, the
     chart-swapping reflection `(b, z) ↦ (!b, z)` (matching `equatorialReflect4` away from the
     poles) pulls back `distortedExtremalKerrPolarMetric4 (!b) a₀ N (parityFlipMultipoles q)`
     (`(parityFlipMultipoles q) n = (-1)^n q n`) identically to
     `distortedExtremalKerrPolarMetric4 b a₀ N q` and defines a global unmarked `C^∞` isometry.
   - Conversely, whenever `q` and `q'` differ at some `n ∈ Finset.Icc 2 N`, no orientation-preserving
     unmarked local `C^m` (`2 ≤ m ≤ ∞`) isometry exists from any neighborhood `U₁` of any horizon
     point `z₀` (`z₀ 1 = 0`, including both poles) in `distortedExtremalKerrPolarDomain4 b a₀ N q`
     to any open target `U₂ ⊆ distortedExtremalKerrPolarDomain4 b a₀ N q'`; and whenever
     `(∃ n ∈ Finset.Icc 2 N, q n ≠ q' n)` and `(∃ n ∈ Finset.Icc 2 N, q n ≠ (-1)^n * q' n)`, no
     unmarked local `C^m` (`2 ≤ m ≤ ∞`, orientation-preserving or orientation-reversing) isometry
     exists between any charts `b₁, b₂ : Bool` from any neighborhood `U₁` of `z₀` (`z₀ 1 = 0`) in
     `distortedExtremalKerrPolarDomain4 b₁ a₀ N q` to any
     `U₂ ⊆ distortedExtremalKerrPolarDomain4 b₂ a₀ N q'`.
   - In particular, choosing `N ≥ k + 3` with `q₂ = ⋯ = q_{k+2} = 0` yields an `(N - k - 2)`-parameter
     family `(q_{k+3}, …, q_N) ∈ ℝ^{N-k-2}` of smooth two-sided 4D pure-vacuum spacetimes containing
     an extremal Kerr Killing horizon and matching extremal Kerr in all `C^k` 4D spacetime metric
     jets across `S²`, which are pairwise locally `C²`-non-isometric (within their regular polar
     domains) around every horizon point of `S²` modulo the equatorial `ℤ₂` parity flip
     `q_n ↦ (-1)^n q_n` (for example, pairwise locally `C²`-non-isometric on the fundamental domain
     where either all odd-index coefficients in `[k + 3, N]` vanish or the smallest odd index
     `n ∈ [k + 3, N]` with `q n ≠ 0` satisfies `q n > 0`), while every nonzero member
     (`∃ n ∈ Finset.Icc 2 N, q n ≠ 0`, taking `q' = 0`) admits no unmarked local `C²` isometry
     around any horizon point of `S²` into `extremalKerrPolarDomain4 b₂ a₀` equipped with
     `extremalKerrPolarMetric4 b₂ a₀`.
-/

@[expose] public section

noncomputable section

open Finset Set

namespace TruthMines.BlackHoleUniqueness

/-- Local non-uniqueness, unconditional intrinsic horizon universality, arbitrary-`C^k` 4D
horizon-jet indistinguishability, two-chart `S²` equatorial-reflection duality, and unmarked `C^m`
(`2 ≤ m ≤ ∞`) local non-isometry for smooth two-sided 4D pure-vacuum (`Ric(g) = 0`, `Λ = 0`)
finite-multipole deformations `(q₂, …, q_N)` of the extremal Kerr Killing horizon across `S²`. -/
theorem extremal_kerr_horizon_local_vacuum_nonuniqueness
    {a₀ : ℝ} (ha₀ : 0 < a₀) {N : ℕ} (hN : 2 ≤ N) (q : ℕ → ℝ) :
    (∃ r_star : ℝ, 0 < r_star ∧
      (∀ isNorth : Bool,
        SatisfiesEinsteinVacuum4 (distortedExtremalKerrPolarMetric4 isNorth a₀ N q)
          {z : Vec4 | |z 1| < r_star} ∧
        IsDegenerateKillingHorizon4 (distortedExtremalKerrPolarMetric4 isNorth a₀ N q)
          horizonGeneratorVec4 {z : Vec4 | |z 1| < r_star} {z : Vec4 | z 1 = 0}) ∧
      (∀ isNorth : Bool, ∀ z : Vec4, |z 1| < r_star → z 2 ≠ 0 →
        pullbackSym2_4 (stereoToCylX4 isNorth) (distortedExtremalKerrMetric4 a₀ N q) z =
          distortedExtremalKerrPolarMetric4 isNorth a₀ N q z) ∧
      (∀ isNorth : Bool, ∀ z : Vec4, |z 1| < r_star → z 3 ≠ 0 →
        pullbackSym2_4 (stereoToCylY4 isNorth) (distortedExtremalKerrMetric4 a₀ N q) z =
          distortedExtremalKerrPolarMetric4 isNorth a₀ N q z) ∧
      (∀ z : Vec4, (z 2) ^ 2 + (z 3) ^ 2 ≠ 0 →
        pullbackSym2_4 stereoTransition4 (distortedExtremalKerrPolarMetric4 false a₀ N q) z =
          distortedExtremalKerrPolarMetric4 true a₀ N q z)) ∧
    (((∀ m ∈ Finset.Icc 2 N, q m = 0) →
        ∀ b : Bool,
          distortedExtremalKerrPolarMetric4 b a₀ N q = extremalKerrPolarMetric4 b a₀ ∧
          distortedExtremalKerrPolarDomain4 b a₀ N q = extremalKerrPolarDomain4 b a₀) ∧
      (∀ x ∈ distortedExtremalKerrDomain4 a₀ 2 (fun _ => 0),
        pullbackSym2_4 (efExtremalKerrCoordMap4 a₀)
          (standardIngoingEFExtremalKerrMetric4 a₀) x = extremalKerrMetric4 a₀ x) ∧
      (∀ z ∈ blExtremalKerrDomain4 a₀,
        pullbackSym2_4 (blToIngoingEF4 a₀)
          (standardIngoingEFExtremalKerrMetric4 a₀) z = boyerLindquistExtremalKerrMetric4 a₀ z)) ∧
    ((∀ (b : Bool) (z : Vec4), z 1 = 0 → ∀ μ ν : Fin 4, (μ, ν) ≠ (1, 1) →
        distortedExtremalKerrPolarMetric4 b a₀ N q z μ ν =
          extremalKerrPolarMetric4 b a₀ z μ ν) ∧
      (∀ (k : ℕ), (∀ m ∈ Finset.Icc 2 (k + 2), q m = 0) →
        ∀ (b : Bool) (z : Vec4), z 1 = 0 → ∀ j ≤ k, ∀ μ ν : Fin 4,
          iteratedFDeriv ℝ j (fun w => distortedExtremalKerrPolarMetric4 b a₀ N q w μ ν) z =
            iteratedFDeriv ℝ j (fun w => extremalKerrPolarMetric4 b a₀ w μ ν) z)) ∧
    ((∀ b : Bool,
        (∀ z : Vec4,
          distortedExtremalKerrPolarMetric4 (!b) a₀ N (parityFlipMultipoles q) z =
            distortedExtremalKerrPolarMetric4 b a₀ N q z ∧
          stereoToCylX4 (!b) z = equatorialReflect4 (stereoToCylX4 b z) ∧
          stereoToCylY4 (!b) z = equatorialReflect4 (stereoToCylY4 b z)) ∧
        IsLocalIsometry4 (⊤ : ℕ∞)
          (distortedExtremalKerrPolarMetric4 b a₀ N q)
          (distortedExtremalKerrPolarMetric4 (!b) a₀ N (parityFlipMultipoles q))
          (distortedExtremalKerrPolarDomain4 b a₀ N q)
          (distortedExtremalKerrPolarDomain4 (!b) a₀ N (parityFlipMultipoles q))
          id) ∧
      (∀ (b : Bool) {m : ℕ∞}, (2 : ℕ∞) ≤ m →
        ∀ {q' : ℕ → ℝ}, (∃ n ∈ Finset.Icc 2 N, q n ≠ q' n) →
        ∀ {z₀ : Vec4}, z₀ 1 = 0 →
        ∀ {U₁ U₂ : Set Vec4}, z₀ ∈ U₁ →
          U₁ ⊆ distortedExtremalKerrPolarDomain4 b a₀ N q →
          U₂ ⊆ distortedExtremalKerrPolarDomain4 b a₀ N q' →
        ∀ ψ : Vec4 → Vec4,
          ¬ IsLocalOrientedIsometry4 m
              (distortedExtremalKerrPolarMetric4 b a₀ N q)
              (distortedExtremalKerrPolarMetric4 b a₀ N q') U₁ U₂ ψ) ∧
      (∀ (b₁ b₂ : Bool) {m : ℕ∞}, (2 : ℕ∞) ≤ m →
        ∀ {q' : ℕ → ℝ},
          (∃ n ∈ Finset.Icc 2 N, q n ≠ q' n) →
          (∃ n ∈ Finset.Icc 2 N, q n ≠ (-1 : ℝ) ^ n * q' n) →
        ∀ {z₀ : Vec4}, z₀ 1 = 0 →
        ∀ {U₁ U₂ : Set Vec4}, z₀ ∈ U₁ →
          U₁ ⊆ distortedExtremalKerrPolarDomain4 b₁ a₀ N q →
          U₂ ⊆ distortedExtremalKerrPolarDomain4 b₂ a₀ N q' →
        ∀ ψ : Vec4 → Vec4,
          ¬ IsLocalIsometry4 m
              (distortedExtremalKerrPolarMetric4 b₁ a₀ N q)
              (distortedExtremalKerrPolarMetric4 b₂ a₀ N q') U₁ U₂ ψ)) :=
  ⟨exists_polarCollar_distortedExtremalKerr ha₀ N q,
   ⟨fun hq0 b => extremalKerrPolarMetric4_eq_of_zero_on_Icc b a₀ N hq0,
    fun _ hx => extremalKerrMetric4_eq_pullback_standardIngoingEF hx,
    fun _ hz => boyerLindquistExtremalKerrMetric4_eq_pullback_standardIngoingEF ha₀ hz⟩,
   ⟨fun b _ hz μ ν hμν =>
      distortedExtremalKerrPolarMetric4_horizon_eq_kerr_off_radial b a₀ N q hz μ ν hμν,
    fun k hq_low b _ hz _ hj μ ν =>
      distortedExtremalKerrPolarMetric4_iteratedFDeriv_eq_kerr k b ha₀ N hq_low hz hj μ ν⟩,
   ⟨fun b =>
      ⟨fun z =>
        ⟨distortedExtremalKerrPolarMetric4_parityFlip b a₀ N q z,
         stereoToCylX4_not_eq_equatorialReflect4 b z,
         stereoToCylY4_not_eq_equatorialReflect4 b z⟩,
       isLocalIsometry4_polarEquatorialReflect b a₀ N q⟩,
    fun b _ hm _ hne _ hz₀ _ _ hz₀_mem hU₁ hU₂ ψ =>
      distortedExtremalKerrPolarMetric4_not_oriented_unmarked_isometric
        b hm ha₀ hN hne hz₀ hz₀_mem hU₁ hU₂ ψ,
    fun b₁ b₂ _ hm _ hne hne_flip _ hz₀ _ _ hz₀_mem hU₁ hU₂ ψ =>
      distortedExtremalKerrPolarMetric4_not_unmarked_isometric
        b₁ b₂ hm ha₀ hN hne hne_flip hz₀ hz₀_mem hU₁ hU₂ ψ⟩⟩

end TruthMines.BlackHoleUniqueness
