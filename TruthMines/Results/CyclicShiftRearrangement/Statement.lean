module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic

/-!
# Statements for Weighted Cyclic Shift Least Numerical Range Rearrangements

Defines weighted cyclic shift matrices `S(w)`, the true numerical range
`W(A) = {⟪x, A x⟫_ℂ | ‖x‖ = 1}` on `EuclideanSpace ℂ (Fin n)`, and `HasLeastRearrangement`,
together with the complete dimensional classification (`n ≤ 5` iff) and uniform `n ≥ 6` open-set
and rational counterexample claims (Chien–Kirkland–Li–Nakazato, LAA 2023, §7).
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Matrix ComplexConjugate

namespace TruthMines.Results.CyclicShiftRearrangement

/-- The weighted cyclic shift matrix `S(w)` of order `n`, with `S(w)_{j, j+1 mod n} = w_j` and
all other entries zero. -/
def weightedCyclicShift {n : ℕ} (w : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ if (i.val + 1) % n = j.val then (w i : ℂ) else 0

/-- Linear action of a complex `n × n` matrix on `EuclideanSpace ℂ (Fin n)`. -/
def matApply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (x : EuclideanSpace ℂ (Fin n)) :
    EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 (A.mulVec x.ofLp)

/-- Quadratic form / Rayleigh value `x^* A x = ⟪x, A x⟫_ℂ` on `EuclideanSpace ℂ (Fin n)`. -/
noncomputable def rayleigh {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (x : EuclideanSpace ℂ (Fin n)) : ℂ :=
  @inner ℂ _ _ x (matApply A x)

/-- True numerical range `W(A) = {⟪x, A x⟫_ℂ | ‖x‖ = 1}` of `A` on `EuclideanSpace ℂ (Fin n)`. -/
def numericalRange {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : Set ℂ :=
  {z : ℂ | ∃ x : EuclideanSpace ℂ (Fin n), ‖x‖ = 1 ∧ rayleigh A x = z}

/-- A weight vector `w : Fin n → ℝ` admits a least rearrangement if some permutation `σ` has
`W(S(w ∘ σ)) ⊆ W(S(w ∘ τ))` for every permutation `τ` of `Fin n`. -/
def HasLeastRearrangement {n : ℕ} (w : Fin n → ℝ) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), ∀ τ : Equiv.Perm (Fin n),
    numericalRange (weightedCyclicShift (w ∘ σ)) ⊆
      numericalRange (weightedCyclicShift (w ∘ τ))

/-- Complete dimensional classification: every nonnegative weight vector `w : Fin n → ℝ` admits a
least numerical range rearrangement if and only if `n ≤ 5`. -/
def Claim.forall_nonneg_hasLeastRearrangement_iff : Prop :=
  ∀ n : ℕ, (∀ w : Fin n → ℝ, (∀ i, 0 ≤ w i) → HasLeastRearrangement w) ↔ n ≤ 5

/-- Bundled classification statement combining the universal `iff` characterization (`n ≤ 5`),
the `n ≥ 6` nonempty open sets of positive counterexamples in every `ℓ∞`-neighborhood of `1`, and
the `n ≥ 6` pairwise distinct positive rational counterexamples in every `ℓ∞`-neighborhood of `1`. -/
def Claim.cyclicShiftLeastNumericalRangeRearrangement_proved : Prop :=
  (∀ n : ℕ, (∀ w : Fin n → ℝ, (∀ i, 0 ≤ w i) → HasLeastRearrangement w) ↔ n ≤ 5) ∧
  (∀ n : ℕ, 6 ≤ n → ∀ r : ℝ, 0 < r →
    ∃ B : Set (Fin n → ℝ),
      IsOpen B ∧ B.Nonempty ∧
      (∀ v ∈ B, (∀ i, 0 < v i) ∧ (∀ i, |v i - 1| < r)) ∧
      (∀ v ∈ B, ¬ HasLeastRearrangement v) ∧
      (∃ q : Fin n → ℚ, Function.Injective q ∧ (fun i ↦ (q i : ℝ)) ∈ B)) ∧
  (∀ n : ℕ, 6 ≤ n → ∀ r : ℝ, 0 < r →
    ∃ q : Fin n → ℚ,
      Function.Injective q ∧
      (∀ i, 0 < q i) ∧
      (∀ i, |(q i : ℝ) - 1| < r) ∧
      ¬ HasLeastRearrangement (fun i ↦ (q i : ℝ)))

end TruthMines.Results.CyclicShiftRearrangement
