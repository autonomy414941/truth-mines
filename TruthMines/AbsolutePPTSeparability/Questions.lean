import TruthMines.AbsolutePPTSeparability.Main

/-!
# Named Questions and Frontier for Absolute PPT = Absolute Separability

Registers our unconditional theorems on the Absolute PPT = Absolute Separability problem
(Kus–Życzkowski 2001; Hildebrand 2007; Arunachalam–Johnston–Russo 2015;
Ahiable–Kothakonda–Winter `arXiv:2608.03390`, Aug 2026) alongside the open conjecture
`APPT_{m, n} = ASEP_{m, n}` (`3 ≤ m ≤ n`) and its minimal open two-qutrit case `3 ⊗ 3`.

## Settled
* `TwoQutritAPPTSharpPurityAndRealignment` (**proved**): exact maximum purity `17 / 121` (from a
  single `3 × 3` Hildebrand LMI via a 154-monomial Positivstellensatz identity) and exact maximum
  realignment contraction pairing `9 / 11` over `APPT_{3, 3}`, with explicit attainment of both.
* `UniversalRealignmentPurityEnvelopeTheorem` (**proved**): sharp trace-centered realignment purity
  envelope `Re Tr(R(ρ) Wᴴ) ≤ 1 / √(mn) + √(m^2 - 1) √(Tr(ρ^2) - 1 / (mn))` across all `2 ≤ m`,
  `1 ≤ n` and contractions `W`.
* `CurvedAPPTBoundaryConvexHullEscapeAndOrbitSeparability` (**proved**): across every bipartite
  dimension `2 ≤ m ≤ n`, all-unitary `IsAbsolutelyPPT` membership of the curved determinantal
  boundary family `curvedDiagState`, strict hyperplane separation of `(b, δ) = (1, 1 / 4)` from the
  entire convex hull `conv(P_{m, n} ∪ BALL_{m, n})` of Tran's inscribed polytope and the
  Gurvits–Barnum Frobenius ball, and explicit `IsSeparableState` decompositions along both
  singular-PT and Bell global unitary orbits.

## Open frontier questions
* `TwoQutritAbsolutePPTImpliesSeparable`: minimal open dimension `3 ⊗ 3` (`APPT_{3, 3} ⊆ ASEP_{3, 3}`).
* `AllDimensionAbsolutePPTSeparabilityConjecture`: general bipartite conjecture
  `APPT_{m, n} = ASEP_{m, n}` for all `m, n ≥ 2`.
-/

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

namespace TruthMines.AbsolutePPTSeparability

/-! ## Settled questions -/

/-- Exact global maxima `Tr(ρ^2) ≤ 17 / 121` and `Re Tr(R(ρ) Wᴴ) ≤ 9 / 11` (with equality attained)
over the two-qutrit absolutely PPT state space `APPT_{3, 3}`. -/
def TwoQutritAPPTSharpPurityAndRealignment : Prop :=
  (∀ ρ : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ,
    IsAbsolutelyPPT ρ → (ρ * ρ).trace.re ≤ (17 : ℝ) / 121) ∧
  (∃ ρ : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ,
    IsAbsolutelyPPT ρ ∧ (ρ * ρ).trace.re = (17 : ℝ) / 121) ∧
  (∀ (ρ W : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ),
    IsAbsolutelyPPT ρ →
    ((1 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) - W * Wᴴ).PosSemidef →
    ((realignMap ρ * Wᴴ).trace).re ≤ (9 : ℝ) / 11) ∧
  (∃ (ρ W : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ),
    IsAbsolutelyPPT ρ ∧
    ((1 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) - W * Wᴴ).PosSemidef ∧
    ((realignMap ρ * Wᴴ).trace).re = (9 : ℝ) / 11)

/-- Proof of `TwoQutritAPPTSharpPurityAndRealignment`. -/
theorem twoQutritAPPTSharpPurityAndRealignment_proved :
    TwoQutritAPPTSharpPurityAndRealignment :=
  twoQutrit_absolutelyPPT_sharp_purity_and_realignment

/-- Universal trace-centered realignment purity envelope across all bipartite dimensions
`2 ≤ m`, `1 ≤ n`. -/
def UniversalRealignmentPurityEnvelopeTheorem : Prop :=
  ∀ (m n : ℕ), 2 ≤ m → 1 ≤ n →
    ∀ (ρ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ),
      IsQuantumState ρ → (ρ * ρ).trace.re ≤ (m : ℝ) / (n : ℝ) →
      ∀ (W : Matrix (Fin m × Fin m) (Fin n × Fin n) ℂ),
        ((1 : Matrix (Fin m × Fin m) (Fin m × Fin m) ℂ) - W * Wᴴ).PosSemidef →
        ((realignMap ρ * Wᴴ).trace).re ≤
          1 / Real.sqrt ((m : ℝ) * (n : ℝ)) +
            Real.sqrt ((m : ℝ) ^ 2 - 1) *
              Real.sqrt ((ρ * ρ).trace.re - 1 / ((m : ℝ) * (n : ℝ)))

/-- Proof of `UniversalRealignmentPurityEnvelopeTheorem`. -/
theorem universalRealignmentPurityEnvelopeTheorem_proved :
    UniversalRealignmentPurityEnvelopeTheorem :=
  fun _ _ hm hn _ hρ hp _ hW => realignMap_contraction_le_purity_envelope hm hn hρ hp hW

/-- All-dimension `2 ≤ m ≤ n` curved determinantal `APPT` boundary membership, strict escape from
`conv(P_{m, n} ∪ BALL_{m, n})`, and explicit `IsSeparableState` decompositions along singular-PT and
shared-Schmidt Bell unitary orbits. -/
def CurvedAPPTBoundaryConvexHullEscapeAndOrbitSeparability : Prop :=
  ∀ (m n : ℕ) (hm : 2 ≤ m) (hmn : m ≤ n),
    (∀ (b δ : ℝ), 0 < b → 0 ≤ δ → δ ≤ b →
      IsAbsolutelyPPT (curvedDiagState hm (le_trans hm hmn) b δ)) ∧
    (∀ (b δ : ℝ), 0 < b → 0 ≤ δ → δ ≤ b →
      ∀ (UA : Matrix (Fin m) (Fin m) ℂ), UA ∈ Matrix.unitaryGroup (Fin m) ℂ →
      ∀ (UB : Matrix (Fin n) (Fin n) ℂ), UB ∈ Matrix.unitaryGroup (Fin n) ℂ →
        IsSeparableState
          (unitaryConj (singularPTUnitary hm hmn UA UB)
            (curvedDiagState hm (le_trans hm hmn) b δ)) ∧
        IsSeparableState
          (unitaryConj (bellOrbitUnitary hm hmn UA UB)
            (curvedDiagState hm (le_trans hm hmn) b δ))) ∧
    ((∀ k : Fin (m * n), 0 < curvedOrderedTuple (m * n) 1 (1 / 4) k) ∧
      ¬ InGurvitsBarnumBall (curvedOrderedTuple (m * n) 1 (1 / 4)) ∧
      inscribedPolytopeFunctional hm hmn (curvedOrderedTuple (m * n) 1 (1 / 4)) < 0 ∧
      ∀ (x y : Fin (m * n) → ℝ) (θ : ℝ),
        0 ≤ θ → θ ≤ 1 →
        Antitone x → 0 ≤ inscribedPolytopeFunctional hm hmn x →
        Antitone y → (∑ k : Fin (m * n), y k) = 1 → InGurvitsBarnumBall y →
        curvedOrderedTuple (m * n) 1 (1 / 4) ≠ fun k => θ * x k + (1 - θ) * y k)

/-- Proof of `CurvedAPPTBoundaryConvexHullEscapeAndOrbitSeparability`. -/
theorem curvedAPPTBoundaryConvexHullEscapeAndOrbitSeparability_proved :
    CurvedAPPTBoundaryConvexHullEscapeAndOrbitSeparability :=
  curvedBoundary_allDim_absolutelyPPT_escape_and_orbits

/-! ## Open frontier questions -/

/-- **Two-Qutrit Absolute PPT Implies Absolute Separability (`3 ⊗ 3`)**:
does every absolutely PPT two-qutrit state `ρ` on `ℂ^3 ⊗ ℂ^3` belong to `ASEP_{3, 3}`? -/
def TwoQutritAbsolutePPTImpliesSeparable : Prop :=
  AbsolutePPTImpliesSeparable 3 3

/-- **All-Dimension Absolute PPT = Absolute Separability Conjecture**:
for all `m, n ≥ 2`, does `IsAbsolutelyPPT ρ ↔ IsAbsolutelySeparable ρ` hold on `ℂ^m ⊗ ℂ^n`? -/
def AllDimensionAbsolutePPTSeparabilityConjecture : Prop :=
  AbsolutePPTSeparabilityConjecture

end TruthMines.AbsolutePPTSeparability
