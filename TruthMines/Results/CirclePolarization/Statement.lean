module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Statement: Weighted circle polarization in concave order

Specification for the sharp simultaneous comparison, attainment/rigidity,
equilibrium existence/uniqueness, polarization equivalence, and reciprocal
stability results on the projective circle.
-/

@[expose] public section

open Finset MeasureTheory Real Set

noncomputable section

namespace TruthMines.CirclePolarization

variable {ι : Type*} [Fintype ι]

def mass (w : ι → ℝ) : ℝ := ∑ i, w i

def Separated (a : ι → ℝ) : Prop := ∀ i j, i ≠ j → sin (a i - a j) ≠ 0

def Regular (a : ι → ℝ) (x : ℝ) : Prop := ∀ j, sin (x - a j) ≠ 0

def potential (w a : ι → ℝ) (x : ℝ) : ℝ := ∑ i, w i ^ 2 / sin (x - a i) ^ 2

def phase (w a : ι → ℝ) (x : ℝ) : ℝ := -(∑ i, w i * cot (x - a i))

def slope (w a : ι → ℝ) (x : ℝ) : ℝ := ∑ i, w i / sin (x - a i) ^ 2

/-- The diagonal term is zero by the totalized convention for cotangent. -/
def force (w a : ι → ℝ) (i : ι) : ℝ := ∑ j, w j * cot (a i - a j)

def Balanced (w a : ι → ℝ) : Prop := ∀ i, force w a i = 0

def imbalance (w a : ι → ℝ) : ℝ := ∑ i, w i * force w a i ^ 2

/-- The indicated labels give the cyclic order, with an arbitrary choice of origin. -/
structure Cyclic {n : ℕ} [NeZero n] (a : Fin n → ℝ) : Prop where
  strict : StrictMono a
  span : ∀ i, a i < a 0 + π

def distortion (z : ℝ) : ℝ := 1 + 2 * z + 2 * √(z + z ^ 2)

/-- Attainment of the one-pole upper bound for every concave test integrable
under the one-pole law. See `Cyclic.concave_order` for the bound. -/
def Simultaneous {n : ℕ} [NeZero n] (w a : Fin n → ℝ) : Prop :=
  ∀ φ : ℝ → ℝ, ConcaveOn ℝ (Ioi 0) φ →
    IntervalIntegrable (fun y => φ (mass w ^ 2 / sin y ^ 2)) volume 0 π →
    (∫ y in a 0..a 0 + π, φ (potential w a y)) = ∫ y in (0 : ℝ)..π, φ (mass w ^ 2 / sin y ^ 2)

/-- For every positive weight sequence there is a unique configuration with
the given cyclic order and first angle zero that realizes the upper bound
for all admissible concave averages of the inverse-square potential. -/
def SimultaneousCirclePolarization : Prop :=
  ∀ (n : ℕ) [NeZero n] (w : Fin n → ℝ), (∀ i, 0 < w i) →
    ∃! a : Fin n → ℝ, Cyclic a ∧ a 0 = 0 ∧ Simultaneous w a

end TruthMines.CirclePolarization

namespace TruthMines.Results.CirclePolarization

open MeasureTheory Real Set TruthMines.CirclePolarization

def Claim.integrable : Prop :=
  ∀ {φ : ℝ → ℝ} {n : ℕ} [NeZero n] {a w : Fin n → ℝ},
    Cyclic a → (∀ i, 0 < w i) →
    ConcaveOn ℝ (Ioi 0) φ →
    IntervalIntegrable (fun y => φ (mass w ^ 2 / sin y ^ 2)) volume 0 π →
    IntervalIntegrable (fun y => φ (potential w a y)) volume (a 0) (a 0 + π)

def Claim.concave_order : Prop :=
  ∀ {n : ℕ} [NeZero n] {a w : Fin n → ℝ} {φ : ℝ → ℝ},
    Cyclic a → (∀ i, 0 < w i) →
    ConcaveOn ℝ (Ioi 0) φ →
    IntervalIntegrable (fun y => φ (mass w ^ 2 / sin y ^ 2)) volume 0 π →
    (∫ y in a 0..a 0 + π, φ (potential w a y)) ≤ ∫ y in (0 : ℝ)..π, φ (mass w ^ 2 / sin y ^ 2)

def Claim.balanced_eq : Prop :=
  ∀ {n : ℕ} [NeZero n] {a w : Fin n → ℝ} {φ : ℝ → ℝ},
    Cyclic a → (∀ i, 0 < w i) → Balanced w a →
    ConcaveOn ℝ (Ioi 0) φ →
    IntervalIntegrable (fun y => φ (mass w ^ 2 / sin y ^ 2)) volume 0 π →
    (∫ y in a 0..a 0 + π, φ (potential w a y)) = ∫ y in (0 : ℝ)..π, φ (mass w ^ 2 / sin y ^ 2)

def Claim.eq_iff_balanced : Prop :=
  ∀ {n : ℕ} [NeZero n] {a w : Fin n → ℝ} {φ : ℝ → ℝ},
    Cyclic a → (∀ i, 0 < w i) →
    StrictConcaveOn ℝ (Ioi 0) φ →
    IntervalIntegrable (fun y => φ (mass w ^ 2 / sin y ^ 2)) volume 0 π →
    ((∫ y in a 0..a 0 + π, φ (potential w a y)) =
      (∫ y in (0 : ℝ)..π, φ (mass w ^ 2 / sin y ^ 2)) ↔ Balanced w a)

def Claim.exists_balanced : Prop :=
  ∀ {n : ℕ} [NeZero n] {w : Fin n → ℝ}, (∀ i, 0 < w i) →
    ∃ a : Fin n → ℝ, Cyclic a ∧ a 0 = 0 ∧ Balanced w a

def Claim.balanced_unique : Prop :=
  ∀ {n : ℕ} [NeZero n] {a b w : Fin n → ℝ}, (∀ i, 0 < w i) →
    Cyclic a → Cyclic b → Balanced w a → Balanced w b →
    ∀ j, a j - a 0 = b j - b 0

def Claim.simultaneous_iff : Prop :=
  ∀ {n : ℕ} [NeZero n] {a w : Fin n → ℝ},
    Cyclic a → (∀ i, 0 < w i) → (Simultaneous w a ↔ Balanced w a)

def Claim.polarization : Prop :=
  ∀ {n : ℕ} [NeZero n] {a w : Fin n → ℝ},
    Cyclic a → (∀ i, 0 < w i) →
    (∃ y, Regular a y ∧ potential w a y ≤ mass w ^ 2) ∧
    ((∀ y, Regular a y → mass w ^ 2 ≤ potential w a y) ↔ Simultaneous w a)

def Claim.simultaneousCirclePolarization_proved : Prop :=
  SimultaneousCirclePolarization

def Claim.reciprocal_stability : Prop :=
  ∀ {m : ℝ} {n : ℕ} [NeZero n] {u v : Fin n → ℝ},
    Cyclic v → (∀ i, 0 < u i) → 0 < m → (∀ i, m ≤ u i) →
    let R := distortion (imbalance u v / (m * mass u ^ 2))
    let A := 3 * π * imbalance u v / (2 * mass u ^ 5)
    let D := (∫ y in v 0..v 0 + π, (potential u v y)⁻¹) - π / (2 * mass u ^ 2)
    A / R ≤ D ∧ D ≤ R * A

end TruthMines.Results.CirclePolarization
