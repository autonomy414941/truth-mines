module

public import TruthMines.Core.Analysis.TransportDual.Sliced
public import TruthMines.Results.WeakSlicing.Statement
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Statement: Inverse sliced transport under polynomial tails

Specification for `endpoint` and `first_moment`, along with shared weak-tail,
scaling, and sliced-distance vocabulary.
-/

@[expose] public section

open Set Metric MeasureTheory Real
open scoped RealInnerProductSpace

noncomputable section

namespace TruthMines.MomentSlicing

open TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.OrthogonalHaar TruthMines.WeakSlicing

section DistanceDefs

variable {d : ℕ}

structure Probe (d : ℕ) where
  f : Space d → ℝ
  zero : f 0 = 0
  lip : ∀ x y, |f x - f y| ≤ dist x y

variable (μ ν : Measure (Space d)) (V : Submodule ℝ (Space d))

def mean (p : Probe d) (g : Orth d) := ∫ x, p.f (project V g x) ∂μ

/-- Kantorovich–Rubinstein duality with the additive constant fixed at zero. -/
def direction (g : Orth d) := ⨆ p, mean μ V p g - mean ν V p g

/-- Haar average, with the usual Euclidean distance on every target. -/
def average := ∫ g, direction μ ν V g ∂orthHaar d

end DistanceDefs

/-- The order p of the observation, the exponent m of the spatial
volume penalty, and the available tail order q. -/
structure Scaling (p m q : ℝ) : Prop where
  one : 1 ≤ p
  loss : 0 < m
  lt : p < q

namespace Scaling

def radius (p m q : ℝ) := (m+p)/(q+m)

def point (p m q : ℝ) := radius p m q * q

def weight (m q : ℝ) := q/(q+m)

def power (p m q t : ℝ) := min (t/(m+p)) ((q-t)/(q-p))

def momentFactor (s C q t : ℝ) :=
  if t < s then s/(s-t) * C^(t/s)
  else (t/(t-s) + t/(q-t)) * C^((q-t)/(q-s)) * (2 * 2^q)^((t-s)/(q-s))

def weakCost (m q C M D : ℝ) := C * M^(1-weight m q) * D^weight m q

def momentCost (p m q C M D t : ℝ) :=
  momentFactor (point p m q) C q t * M^((t - p * power p m q t)/q) * D^power p m q t

end Scaling

def radiusPower (m : ℕ) (q : ℝ) := (m+1 : ℝ)/(q+m)

def critical (m : ℕ) (q : ℝ) := radiusPower m q * q

def mix (m : ℕ) (q : ℝ) := q/(q+m)

def lossFactor (q : ℝ) := q/(q-1)

/-- The coefficient A includes the power of the weak norm. -/
def Weak {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X → ℝ) (a A : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → t^a * μ.real {x | t ≤ f x} ≤ A

/-- The tail coefficient bounds each marginal. -/
def Tails {d : ℕ} (μ : Measure (Space d)) (q M : ℝ) : Prop :=
  Weak μ (fun x => ‖x‖) q M

def localConstant := 72 * inflation * rateConstant^4

def globalConstant := 8 * localConstant

def optimum (m : ℕ) (q M S : ℝ) := (M/(64^(m+1)*S)) ^ (q-1)⁻¹

def absolute := 64 * globalConstant

def budget (m : ℕ) (q M S : ℝ) :=
  absolute ^ critical m q * lossFactor q * M^(1-mix m q) * S^mix m q

def exponent (m : ℕ) (q p : ℝ) :=
  min (p/(m+1 : ℝ)) ((q-p)/(q-1))

def powerConstant (m : ℕ) (q p : ℝ) :=
  Scaling.momentFactor (critical m q) (absolute ^ critical m q * lossFactor q) q p

def pricePower (m : ℕ) (q p M S : ℝ) :=
  powerConstant m q p * M^((p - exponent m q p)/q) * S^exponent m q p

end TruthMines.MomentSlicing

namespace TruthMines.Results.MomentSlicing

open MeasureTheory TruthMines.Core.Analysis.SlicedTransport TruthMines.MomentSlicing

def Claim.endpoint : Prop :=
  ∀ {d m : ℕ} [NeZero d] {V : Submodule ℝ (Space d)}
    {μ ν : Measure (Space d)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {q M : ℝ},
    0 < m → m < d → Module.finrank ℝ V = m → 1 < q →
    Tails μ q M → Tails ν q M →
    ∃ η : Measure (Space d × Space d), IsProbabilityMeasure η ∧ η.fst = μ ∧ η.snd = ν ∧
      Weak η (fun z => dist z.1 z.2) (critical m q) (budget m q M (average μ ν V)) ∧
      ∀ p : ℝ, 0 < p → p < q → p ≠ critical m q →
        Integrable (fun z => dist z.1 z.2 ^ p) η ∧
        ∫ z, dist z.1 z.2 ^ p ∂η ≤ pricePower m q p M (average μ ν V)

def Claim.first_moment : Prop :=
  ∀ {d m : ℕ} [NeZero d] {V : Submodule ℝ (Space d)}
    {μ ν : Measure (Space d)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {q M : ℝ},
    0 < m → m < d → Module.finrank ℝ V = m → 1 < q →
    Integrable (fun x : Space d => ‖x‖^q) μ → Integrable (fun x : Space d => ‖x‖^q) ν →
    ∫ x, ‖x‖^q ∂μ ≤ M → ∫ x, ‖x‖^q ∂ν ≤ M →
    ∃ η : Measure (Space d × Space d), IsProbabilityMeasure η ∧ η.fst = μ ∧ η.snd = ν ∧
      Integrable (fun z => dist z.1 z.2) η ∧
      ∫ z, dist z.1 z.2 ∂η ≤ powerConstant m q 1 * M^((m:ℝ)/(q*(m+1))) *
        (average μ ν V)^(1/(m+1:ℝ))

end TruthMines.Results.MomentSlicing
