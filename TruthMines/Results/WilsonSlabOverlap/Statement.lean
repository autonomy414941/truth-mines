module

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

/-- Uniform long-range replica order at weak coupling on the periodic four-torus.
The two sites are specified before averaging, with arbitrary spatial separation. -/
def Claim.weakCouplingOrder : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∃ n₀ : ℕ, ∀ b : ℝ, B ≤ b →
    ∀ (L : ℕ) [NeZero L], Even L → n₀ ≤ L →
    ∀ x y : Site4D (box L), x 0 = 0 → y 0 = 0 →
      1 - ε ≤ overlapCorrelation b x y

end TruthMines.Results.WilsonSlabOverlap
