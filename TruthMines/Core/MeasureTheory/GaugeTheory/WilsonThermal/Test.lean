module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonThermal.Trace
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Thermal.Linear

/-!
# Finite spatial tests and their reflected Wilson moments
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonThermal

open scoped InnerProductSpace
open WilsonTransfer
open TruthMines.Core.OperatorTheory.OsterwalderSchrader


/-- A finite combination of words on the same interval. This includes
linear combinations of products, such as thermally centered words. -/
structure SpatialTest (S : Fin 3 → ℕ) [∀ j, NeZero (S j)] (N w : ℕ) where
  Index : Type
  [finite : Fintype Index]
  coef : Index → ℂ
  word : Index → Word S N
  width : ∀ i, (word i).width = w

namespace SpatialTest

attribute [instance] finite

variable {N : ℕ} {S : Fin 3 → ℕ} [∀ j, NeZero (S j)] {β : ℝ}
variable {w : ℕ}

/-- A sum of genuine Wilson integrals of periodic spatial observables. -/
def expect (β : ℝ) (p : ℕ) [NeZero p] (X : SpatialTest S N w) : ℂ :=
  ∑ i, X.coef i * (X.word i).expectation β p

def op (β : ℝ) (X : SpatialTest S N w) :
    gaugeFixed (S := S) (N := N) →L[ℂ] gaugeFixed (S := S) (N := N) :=
  ∑ i, X.coef i • (X.word i).op β

/-- Free propagation between the adjoint and the original insertion. -/
def pair (X : SpatialTest S N w) (n : ℕ) : SpatialTest S N (2*w+n) where
  Index := X.Index × X.Index
  coef ij := star (X.coef ij.1) * X.coef ij.2
  word ij := ((X.word ij.1).reflect.join (Word.free n)).join (X.word ij.2)
  width ij := by simp only [Word.width_join, Word.width_reflect, Word.width_free, X.width]; omega

theorem op_pair (hβ : 0 ≤ β) (X : SpatialTest S N w) (n : ℕ) :
    (X.pair n).op β = star (X.op β) * spatialPhysicalWilsonTransfer β ^ n * X.op β := by
  simp only [op, pair, Word.op_join, Word.op_reflect hβ, Word.op_free]
  exact ThermalTransfer.reflected_sum X.coef (fun i => (X.word i).op β) _

/-- Subtract the thermal mean times the empty word of the same width. -/
def center (β : ℝ) (p : ℕ) [NeZero p] (X : SpatialTest S N w) : SpatialTest S N w where
  Index := Option X.Index
  coef i := Option.elim i (-X.expect β p) X.coef
  word i := Option.elim i (Word.free w) X.word
  width i := by cases i with
    | none => exact Word.width_free w
    | some i => exact X.width i

variable {p : ℕ} [NeZero p]

theorem mean_eq (hβ : 0 ≤ β) (X : SpatialTest S N w) (h : w < p) :
    (transfer N S hβ).mean p w (X.op β) = X.expect β p := by
  rw [op, ThermalTransfer.mean_sum _ h, expect]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := (X.word i).mean_eq hβ (show (X.word i).width < p by rwa [X.width])
  rw [X.width] at hi
  rw [hi]

theorem op_center (hβ : 0 ≤ β) (X : SpatialTest S N w) (h : w < p) :
    (X.center β p).op β = (transfer N S hβ).center p w (X.op β) := by
  simp only [ThermalTransfer.center, X.mean_eq hβ h, op_eq]
  refine (Fintype.sum_option (fun i : Option X.Index => i.elim (-X.expect β p) X.coef •
    (i.elim (Word.free w) X.word).op β)).trans ?_
  simp only [Option.elim_none, Option.elim_some, Word.op_free, sub_eq_neg_add]
  exact congrArg (· + X.op β) (neg_smul (X.expect β p)
    (spatialPhysicalWilsonTransfer (S := S) (N := N) β ^ w))

theorem pair_eq (hβ : 0 ≤ β) (X : SpatialTest S N w) {n : ℕ} (h : 2*w+n < p) :
    (transfer N S hβ).pair p w n (X.op β) = (X.pair n).expect β p := by
  rw [← (X.pair n).mean_eq hβ h, op_pair hβ, ThermalTransfer.pair, op_eq]
  rfl

/-- Connected Wilson moment of an arbitrary finite spatial test. -/
def connectedMoment (β : ℝ) (p : ℕ) [NeZero p] (X : SpatialTest S N w) (n : ℕ) : ℂ :=
  (X.pair n).expect β p - (‖X.expect β p‖ : ℂ)^2

/-- Four thermally centered copies glued along the time boundaries. -/
def fourthMoment (β : ℝ) (p : ℕ) [NeZero p] (X : SpatialTest S N w) : ℝ :=
  ‖(((X.center β p).pair 0).pair 0).expect β p‖

theorem covariance_eq (hβ : 0 ≤ β) (X : SpatialTest S N w) {n : ℕ} (h : 2*w+n < p) :
    (transfer N S hβ).covariance p w n (X.op β) = X.connectedMoment β p n := by
  rw [ThermalTransfer.covariance_eq _ h, X.pair_eq hβ h, X.mean_eq hβ (by omega)]
  rfl

theorem fourth_eq (hβ : 0 ≤ β) (X : SpatialTest S N w) (h : 4*w < p) :
    (transfer N S hβ).fourth p w (X.op β) = X.fourthMoment β p := by
  rw [fourthMoment, ← ((X.center β p).pair 0).pair_eq hβ (by omega),
    op_pair hβ, X.op_center hβ (by omega), pow_zero, mul_one]
  rfl

end SpatialTest

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonThermal

