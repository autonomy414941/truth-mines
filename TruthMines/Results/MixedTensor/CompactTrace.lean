module

public import TruthMines.Results.MixedTensor.ExactModel
import Mathlib.Tactic

/-!
# Homogeneous coordinates for the mixed-tensor moment cone

Put `s = (1 + ∑ xᵢ)^(-1/2)`. The compact coordinates are `s² xᵢ`
and `s^g t`, where `g` is the degree of the squared pointwise bound on
`t`. In particular, in the adjoint triple-quartic row the raw target
can grow to order `(1 + ∑ xᵢ)^(7/2)`, not just the third power.
After multiplication by `s^8`, all target coordinates vanish at
`s = 0`. The two fourth-power companion coordinates are treated
differently: their limiting leading coefficient is nonnegative.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Results.MixedTensor.CompactTrace

open TruthMines.Core.NumberTheory.Analytic.EulerHalfDisk TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.GL2Trace

/-- Degree of the squared dominating trace. -/
def weight : MixedKind → ℕ
  | .twoQuarticCoincident => 6
  | .tripleCubic .standard => 3
  | .tripleCubic .adjoint => 4
  | .tripleQuartic .standard => 2
  | .tripleQuartic .adjoint => 3
  | .fourMixed .standard => 5
  | .fourMixed .adjoint => 6

def a (s y : ℝ) : ℝ := y - s^2
def b (s y : ℝ) : ℝ := y^2 - 3*y*s^2 + s^4
def d (s y : ℝ) : ℝ := (y - 2*s^2)^2

def squareBound : (k : MixedKind) → ℝ → (Fin k.arity → ℝ) → ℝ
  | .twoQuarticCoincident, s, y => (a s (y 0))^2 * (b s (y 1))^2
  | .tripleCubic .standard, _, y => y 0 * y 1 * y 2
  | .tripleCubic .adjoint, s, y => y 0 * (a s (y 1))^2 * y 2
  | .tripleQuartic .standard, _, y => y 0 * y 1
  | .tripleQuartic .adjoint, s, y => y 0 * (a s (y 1))^2
  | .fourMixed .standard, s, y => y 0 * y 1 * y 2 * (a s (y 3))^2
  | .fourMixed .adjoint, s, y => y 0 * y 1 * (a s (y 2))^2 * (a s (y 3))^2

/-- The coordinates one needs to keep when replacing a finite
expectation by a short positive combination of atoms. Fourth-by-fourth
on the diagonal is included in the last pair family. -/
inductive Column (n : ℕ)
  | mass
  | adj (i : Fin n)
  | fourth (i : Fin n)
  | quot (i : Fin n)
  | adjFourth (i j : Fin n)
  | adjAdj (i j : Fin n)
  | fourthFourth (i j : Fin n)
  | extra₁
  | extra₂
  | target
  deriving DecidableEq, Fintype

/-- A common, continuous polynomial extension of the normalized
trace column across the boundary at infinity. Unused extras are zero. -/
def values (k : MixedKind) (s : ℝ) (y : Fin k.arity → ℝ) (v : ℝ) :
    Column k.arity → ℝ
  | .mass => s^8
  | .adj i => s^6 * a s (y i)
  | .fourth i => s^4 * b s (y i)
  | .quot i => s^2 * (a s (y i) - s^2) * b s (y i)
  | .adjFourth i j => s^2 * a s (y i) * b s (y j)
  | .adjAdj i j => s^4 * a s (y i) * a s (y j)
  | .fourthFourth i j => b s (y i) * b s (y j)
  | .extra₁ => match k with
    | .tripleCubic _ | .tripleQuartic _ => s^(8 - weight k) * v
    | _ => 0
  | .extra₂ => match k, y with
    | .tripleQuartic r, y => s^(6 - weight (.tripleQuartic r)) * a s (y 2) * v
    | _, _ => 0
  | .target => match k, y with
    | .tripleCubic r, y => s^(6 - weight (.tripleCubic r)) * (a s (y 2) - s^2) * v
    | .tripleQuartic r, y => s^(4 - weight (.tripleQuartic r)) * b s (y 2) * v
    | k, _ => s^(8 - weight k) * v

theorem squareBound_scale (k : MixedKind) (s : ℝ) (x : Fin k.arity → ℝ) :
    squareBound k s (fun i => s^2 * x i) = (s^(weight k))^2 * squareBound k 1 x := by
  cases k with
  | twoQuarticCoincident => simp [squareBound, weight, a, b]; ring
  | tripleCubic r | tripleQuartic r | fourMixed r =>
    cases r <;> simp [squareBound, weight, a] <;> ring

theorem values_scale (k : MixedKind) (c : Column k.arity) (s : ℝ)
    (x : Fin k.arity → ℝ) (t : ℝ) :
    values k s (fun i => s^2 * x i) (s^(weight k) * t) c = s^8 * values k 1 x t c := by
  cases k with
  | twoQuarticCoincident =>
    cases c <;> simp [values, weight, a, b] <;> ring
  | tripleCubic r | tripleQuartic r | fourMixed r =>
    cases r <;> cases c <;> simp [values, weight, a, b] <;> ring

/-- No subquartic trace can carry mass at infinity. For the other
coordinates the lost contribution is nonnegative, the right sign for
the one-sided companion upper bounds. -/
theorem boundary_nonnegative (k : MixedKind) (c : Column k.arity)
    (y : Fin k.arity → ℝ) (v : ℝ) : 0 ≤ values k 0 y v c := by
  cases k with
  | twoQuarticCoincident =>
    cases c <;> simp [values, weight, a, b]; positivity
  | tripleCubic r | tripleQuartic r | fourMixed r =>
    cases r <;> cases c <;> simp [values, weight, a, b] <;> positivity

theorem squareBound_original {ι : Type} (k : MixedKind) (x : Fin k.arity → ι → ℝ)
    (p : ι) : squareBound k 1 (fun i => x i p) = k.boundTrace x p := by
  cases k with
  | twoQuarticCoincident => simp [squareBound, MixedKind.boundTrace, a, b, adj, fourth]
  | tripleCubic r | tripleQuartic r | fourMixed r =>
    cases r <;> simp [squareBound, MixedKind.boundTrace, FactorType.sqTrace, a, adj]

theorem values_target_original {ι : Type} (k : MixedKind) (x : Fin k.arity → ι → ℝ)
    (t : ι → ℝ) (p : ι) : values k 1 (fun i => x i p) (t p) .target = k.targetTrace x t p := by
  cases k with
  | twoQuarticCoincident => simp [values, MixedKind.targetTrace]
  | tripleCubic r | tripleQuartic r | fourMixed r =>
    cases r <;> simp [values, MixedKind.targetTrace, a, b, adj, fourth]

end TruthMines.Results.MixedTensor.CompactTrace
