module

public import TruthMines.Results.BlackHoleUniqueness.Statement.Kerr

/-!
# Statements for Local Non-Uniqueness of 4D Pure-Vacuum Extremal Kerr Horizons

Declares the headline claim extracted verbatim from `Main.lean`.
-/

@[expose] public section

set_option autoImplicit false

open Finset Set

namespace TruthMines.Results.BlackHoleUniqueness

open TruthMines.BlackHoleUniqueness

/-- Local non-uniqueness, unconditional intrinsic horizon universality, arbitrary-`C^k` 4D
horizon-jet indistinguishability, two-chart `S²` equatorial-reflection duality, and unmarked `C^m`
(`2 ≤ m ≤ ∞`) local non-isometry for smooth two-sided 4D pure-vacuum (`Ric(g) = 0`, `Λ = 0`)
finite-multipole deformations `(q₂, …, q_N)` of the extremal Kerr Killing horizon across `S²`. -/
def Claim.extremal_kerr_horizon_local_vacuum_nonuniqueness : Prop :=
  ∀ {a₀ : ℝ} (_ha₀ : 0 < a₀) {N : ℕ} (_hN : 2 ≤ N) (q : ℕ → ℝ),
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
              (distortedExtremalKerrPolarMetric4 b₂ a₀ N q') U₁ U₂ ψ))

end TruthMines.Results.BlackHoleUniqueness
