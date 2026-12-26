module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Independent vacuum jets at infinitely many scales of an asymptotically flat end

All coordinates are spatial Cartesian coordinates. The first entry of a data pair is
the metric **minus** the Euclidean metric. The second is the second fundamental form.
Only the exterior is constrained. Global smooth representatives simplify differentiation
and may be chosen arbitrarily in the inner cube.
-/

@[expose] public noncomputable section

open scoped ContDiff

namespace TruthMines.Results.VacuumJetInterpolation

abbrev I := Fin 3
abbrev E := I → ℝ
abbrev Mat (A : Type) := I → I → A
abbrev Fields := Mat (E → ℝ) × Mat (E → ℝ)

/-- Cartesian derivative of a scalar field. -/
def pd (i : I) (u : E → ℝ) (x : E) : ℝ := fderiv ℝ u x (Pi.single i 1)

/-- Order of the blocks is metric perturbation, second form, metric gradient,
gradient of the second form and metric Hessian. Derivative indices come first. -/
abbrev Blocks (A B C : Type) :=
  Mat A × Mat B × (I → Mat B) × (I → Mat C) × (I → I → Mat C)

abbrev Jet := Blocks ℝ ℝ ℝ

def jet (u : Fields) (x : E) : Jet :=
  (fun i j => u.1 i j x, fun i j => u.2 i j x,
   fun i j k => pd i (u.1 j k) x, fun i j k => pd i (u.2 j k) x,
   fun i j k l => pd i (pd j (u.1 k l)) x)

def sym (m : Mat ℝ) : Prop := ∀ i j, m i j = m j i

/-- The usual algebraic symmetries of the jet. -/
def symmetric (v : Jet) : Prop :=
  sym v.1 ∧ sym v.2.1 ∧ (∀ i, sym (v.2.2.1 i)) ∧ (∀ i, sym (v.2.2.2.1 i)) ∧
  (∀ i j, sym (v.2.2.2.2 i j)) ∧ (∀ i j, v.2.2.2.2 i j = v.2.2.2.2 j i)

def metric (v : Jet) : Matrix I I ℝ := 1 + Matrix.of v.1

def positive (v : Jet) : Prop :=
  ∀ z : E, z ≠ 0 → 0 < ∑ i, ∑ j, metric v i j * z i * z j

/-- Christoffel symbol with the output index lowered. -/
def lower (v : Jet) (a i j : I) : ℝ :=
  (v.2.2.1 i j a + v.2.2.1 j i a - v.2.2.1 a i j) / 2

/-- Scalar curvature plus trace squared minus norm squared of the second form.
The second-derivative terms are the contraction of the coordinate Riemann formula. -/
def hamiltonian (v : Jet) : ℝ :=
  let a := (metric v)⁻¹
  let k := v.2.1
  let d := v.2.2.2.2
  ∑ i, ∑ j, ∑ l, ∑ m, a i j * a l m *
    (d i l j m - d i j l m + k i j * k l m - k i l * k j m +
      ∑ b, ∑ c, a b c *
        (lower v b i l * lower v c j m - lower v b i j * lower v c l m))

/-- Divergence of the second form minus differential of its trace. -/
def momentum (v : Jet) (i : I) : ℝ :=
  let a := (metric v)⁻¹
  let k := v.2.1
  let d := v.2.2.2.1
  ∑ j, ∑ l, a j l * (d j i l - d i j l +
    ∑ b, ∑ c, a b c * (lower v b i l * k j c - lower v b j l * k i c))

def admissible (v : Jet) : Prop :=
  symmetric v ∧ positive v ∧ hamiltonian v = 0 ∧ momentum v = 0

def weight (x : E) : ℝ := max 1 ‖x‖

/-- All-order symbol estimates in the given Cartesian end chart. -/
def symbol (k : ℕ) (u : E → ℝ) : Prop :=
  ContDiff ℝ ∞ u ∧ ∀ m : ℕ, ∃ C : ℝ,
    ∀ x : E, weight x ^ (k + m) * ‖iteratedFDeriv ℝ m u x‖ ≤ C

def vacuumEnd (u : Fields) : Prop :=
  (∀ i j, symbol 1 (u.1 i j) ∧ symbol 2 (u.2 i j)) ∧
  ∀ x : E, 1 ≤ ‖x‖ → admissible (jet u x)

/-- Basic weighted smooth control, including the part of the end kept fixed. -/
def small (k m : ℕ) (ε : ℝ) (u : E → ℝ) : Prop :=
  ∀ j ≤ m, ∀ x : E, weight x ^ (k + j) * ‖iteratedFDeriv ℝ j u x‖ ≤ ε

def close (m : ℕ) (ε : ℝ) (u v : Fields) : Prop :=
  ∀ i j, small 1 m ε (u.1 i j - v.1 i j) ∧ small 2 m ε (u.2 i j - v.2 i j)

/-- Weight the pointwise jet by the critical powers 1, 2 and 3. -/
def normalize (r : ℝ) (v : Jet) : Jet :=
  (r • v.1, r ^ 2 • v.2.1, r ^ 2 • v.2.2.1, r ^ 3 • v.2.2.2.1, r ^ 3 • v.2.2.2.2)

/-- A sequence with multiplicatively separated radii. Directions may vary. -/
def separated (y : ℕ → E) : Prop :=
  (∀ n, 4 ≤ ‖y n‖ ∧ ‖y n‖ ≤ 2 * y n 0) ∧ ∀ n, 4 * ‖y n‖ ≤ ‖y (n + 1)‖

/-- At any smooth vacuum end, all sufficiently small, independently specified,
pointwise constraint-compatible jets on an infinite, sufficiently distant array are
simultaneously realized by another exact vacuum end. The whole inner half-space is
unchanged. The jet tolerance is uniform over the infinite array. -/
def Claim.vacuum_jet_interpolation : Prop :=
  ∀ u : Fields, vacuumEnd u → ∀ y : ℕ → E, separated y →
  ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ R ≥ R₀, ∀ m : ℕ, ∀ ε : ℝ, 0 < ε →
  ∃ δ : ℝ, 0 < δ ∧ ∀ v : ℕ → Jet,
    (∀ n, admissible (v n) ∧ ‖normalize ‖R • y n‖ (v n - jet u (R • y n))‖ ≤ δ) →
    ∃ w : Fields, vacuumEnd w ∧ close m ε w u ∧
      (∀ x : E, x 0 ≤ R → ∀ i j, w.1 i j x = u.1 i j x ∧ w.2 i j x = u.2 i j x) ∧
      ∀ n, jet w (R • y n) = v n

end TruthMines.Results.VacuumJetInterpolation
