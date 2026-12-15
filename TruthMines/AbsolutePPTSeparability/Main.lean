import TruthMines.AbsolutePPTSeparability.ConvexHullEscape
import TruthMines.AbsolutePPTSeparability.SingularPTOrbitSeparability
import TruthMines.AbsolutePPTSeparability.BellOrbitSeparability
import TruthMines.AbsolutePPTSeparability.RealignmentEnvelope

/-!
# Main Theorems on Absolute PPT and Absolute Separability (`APPT` vs. `ASEP`)

Assembles the unconditional results proved across `TruthMines.AbsolutePPTSeparability`:

1. **`absolutelySeparable_implies_absolutelyPPT_and_nonvacuous`**: unconditional inclusion
   `ASEP ⊆ APPT` across arbitrary finite bipartite systems, with non-vacuity witnessed by
   `maximallyMixedState`.
2. **`twoQutrit_absolutelyPPT_sharp_purity_and_realignment`**:
   - Sharp two-qutrit `APPT_{3, 3}` maximum purity `Tr(ρ^2) ≤ 17 / 121` proved directly from a
     single `3 × 3` Hildebrand LMI via an explicit 154-monomial positive-integer degree-3
     Positivstellensatz identity (with zero KKT face enumeration), together with exact attainment
     `Tr(ρ^2) = 17 / 121`.
   - Sharp two-qutrit `APPT_{3, 3}` realignment contraction bound
     `((realignMap ρ * Wᴴ).trace).re ≤ 9 / 11 < 1` (sharpening Arunachalam–Johnston–Russo's
     qualitative bound `≤ 1`), together with exact attainment `9 / 11`.
3. **`curvedBoundary_allDim_absolutelyPPT_escape_and_orbits`**: across every bipartite dimension
   `2 ≤ m ≤ n`, the curved determinantal boundary family `curvedDiagState` (`0 < b`, `0 ≤ δ ≤ b`)
   is unconditionally `IsAbsolutelyPPT` over the entire continuous unitary group `U(mn)`, its
   full-rank rational point `(b, δ) = (1, 1 / 4)` strictly escapes the entire convex hull
   `conv(P_{m, n} ∪ BALL_{m, n})` of Tran's inscribed linear polytope and the Gurvits–Barnum
   separable ball, and both its singular-partial-transpose and shared-Schmidt Bell global unitary
   orbits are explicitly separable (`IsSeparableState`) via the 3-point `ω^3 = 1` gadget.
-/

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

namespace TruthMines.AbsolutePPTSeparability

/-- Unconditional inclusion `ASEP ⊆ APPT` and non-vacuity on every `m ⊗ n` (`1 ≤ m, n`). -/
theorem absolutelySeparable_implies_absolutelyPPT_and_nonvacuous
    (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (∀ ρ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ,
      IsAbsolutelySeparable ρ → IsAbsolutelyPPT ρ) ∧
    (IsAbsolutelySeparable (maximallyMixedState (Fin m) (Fin n)) ∧
      IsAbsolutelyPPT (maximallyMixedState (Fin m) (Fin n))) := by
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact ⟨fun _ h => h.isAbsolutelyPPT,
    maximallyMixedState_isAbsolutelySeparable (Fin m) (Fin n),
    maximallyMixedState_isAbsolutelyPPT (Fin m) (Fin n)⟩

/-- **Sharp Two-Qutrit `APPT_{3, 3}` Maximum Purity (`17 / 121`) and Realignment Norm (`9 / 11`)**:
every `ρ ∈ APPT_{3, 3}` satisfies `Tr(ρ^2) ≤ 17 / 121` and every `9 × 9` contraction `W`
(`(1 - W * Wᴴ).PosSemidef`) satisfies `Re Tr(R(ρ) Wᴴ) ≤ 9 / 11`, and both rational constants are
attained on `APPT_{3, 3}`. -/
theorem twoQutrit_absolutelyPPT_sharp_purity_and_realignment :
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
      ((realignMap ρ * Wᴴ).trace).re = (9 : ℝ) / 11) :=
  ⟨fun _ hρ => (twoQutrit_purity_le_of_isAbsolutelyPPT hρ).2,
   exists_twoQutrit_isAbsolutelyPPT_purity_eq,
   fun _ _ hρ hW => twoQutrit_realignment_le_nine_elevenths hρ hW,
   exists_twoQutrit_isAbsolutelyPPT_realignment_eq⟩

/-- **All-Dimension Curved Determinantal `APPT` Boundary, Convex-Hull Escape, and Orbit
Separability**: across all `2 ≤ m ≤ n`, `curvedDiagState` (`0 < b`, `0 ≤ δ ≤ b`) lies in `APPT`,
admits explicit `IsSeparableState` decompositions along both singular-PT and Bell global unitary
orbits, and at `(b, δ) = (1, 1 / 4)` strictly escapes `conv(P_{m, n} ∪ BALL_{m, n})`. -/
theorem curvedBoundary_allDim_absolutelyPPT_escape_and_orbits
    (m n : ℕ) (hm : 2 ≤ m) (hmn : m ≤ n) :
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
        curvedOrderedTuple (m * n) 1 (1 / 4) ≠ fun k => θ * x k + (1 - θ) * y k) :=
  ⟨fun _ _ hb hδ hδb => curvedDiagState_isAbsolutelyPPT hm (le_trans hm hmn) hb hδ hδb,
   fun _ _ hb hδ hδb _ hUA _ hUB =>
    ⟨curvedSingularPTOrbit_isSeparableState hm hmn hb hδ hδb hUA hUB,
     curvedBellOrbit_isSeparableState hm hmn hb hδ hδb hUA hUB⟩,
   curvedQuarter_escapes_convexHull hm hmn⟩

end TruthMines.AbsolutePPTSeparability
