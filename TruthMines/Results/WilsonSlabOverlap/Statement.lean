module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import TruthMines.Core.MeasureTheory.GaugeTheory.FiniteVolumeWilsonMeasure

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonSlabOverlap

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory

/-- The same periodic box in all four directions. Time is direction zero. -/
abbrev box (n : ℕ) : Fin 4 → ℕ := fun _ => n

abbrev Field (n : ℕ) := GaugeConfig 2 (box n)

variable {n : ℕ} [NeZero n]

/-- Replace just the temporal links going from time zero to time one.
All other coordinates of the auxiliary field are unused. -/
def refresh (U W : Field n) : Field n :=
  fun e => if e.2 = 0 ∧ e.1 0 = 0 then W e else U e

/-- One Gibbs update of the whole slab, with an independent Haar field
as integration variable. The original plaquette action is used throughout. -/
def conditionalWeight (b : ℝ) (U W : Field n) : ℝ :=
  boltzmannWeight b (refresh U W) /
    (∫ V, boltzmannWeight b (refresh U V) ∂configHaar 2 (box n))

/-- Pointwise spin overlap in the four-real-coordinate representation of SU(2). -/
def overlap (U V : Field n) (x : Site4D (box n)) : ℝ :=
  ((U (x, 0) * (V (x, 0))⁻¹).1.trace.re) / 2

/-- Two conditionally independent samplings of the temporal layer in
one and the same Wilson background, averaged over that background. -/
def overlapCorrelation (b : ℝ) (x y : Site4D (box n)) : ℝ :=
  ∫ U, (∫ W, conditionalWeight b U W * (overlap U (refresh U W) x *
    overlap U (refresh U W) y) ∂configHaar 2 (box n)) ∂wilsonMeasure 2 (box n) b

/-- Real coordinates of a temporal spin in the fundamental representation. -/
def spin (x : Site4D (box n)) (i : Fin 4) (W : Field n) : ℝ :=
  let u := (W (x,0)).1
  ![(u 0 0).re, (u 0 0).im, (u 0 1).re, (u 0 1).im] i

def slabMean (b : ℝ) (U : Field n) (f : Field n → ℝ) : ℝ :=
  ∫ W, conditionalWeight b U W * f W ∂configHaar 2 (box n)

/-- Conditional covariance given the complementary links. -/
def slabCov (b : ℝ) (U : Field n) (x y : Site4D (box n)) (i j : Fin 4) : ℝ :=
  slabMean b U (fun W => spin x i W * spin y j W) -
    slabMean b U (spin x i) * slabMean b U (spin y j)

def axisDist (a b : ZMod n) : ℕ := min (a-b).val (b-a).val

/-- Exact relation to the charged two-spin matrix. -/
def replicaIdentity : Prop :=
  ∀ (L : ℕ) [NeZero L], 4 ≤ L → ∀ b : ℝ, ∀ x y : Site4D (box L), x 0 = 0 → y 0 = 0 →
    overlapCorrelation b x y =
      (∫ U, ∑ i, ∑ j, slabCov b U x y i j ^ 2 ∂wilsonMeasure 2 (box L) b) ∧
    0 ≤ overlapCorrelation b x y ∧ overlapCorrelation b x y ≤ 1

/-- Exponential decay along each coordinate in the Dobrushin regime. -/
def strongCouplingDecay : Prop :=
  ∀ (L : ℕ) [NeZero L], 4 ≤ L → ∀ b : ℝ, 0 ≤ b → 6 * Real.tanh b < 1 →
    ∀ x y : Site4D (box L), x 0 = 0 → y 0 = 0 → ∀ a : Fin 4,
      overlapCorrelation b x y ≤
        256 * (6 * Real.tanh b) ^ (2 * axisDist (x a) (y a))

/-- Uniform long-range replica order at weak coupling on the periodic four-torus.
The two sites are specified before averaging, with arbitrary spatial separation. -/
def weakCouplingOrder : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∃ n₀ : ℕ, ∀ b : ℝ, B ≤ b →
    ∀ (L : ℕ) [NeZero L], Even L → n₀ ≤ L →
    ∀ x y : Site4D (box L), x 0 = 0 → y 0 = 0 →
      1 - ε ≤ overlapCorrelation b x y

/-- The two regimes of temporal replica overlap for the pure, isotropic Wilson law. -/
def Claim.replicaOrder : Prop :=
  replicaIdentity ∧ strongCouplingDecay ∧ weakCouplingOrder

end TruthMines.Results.WilsonSlabOverlap
