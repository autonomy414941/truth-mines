module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonThermal.Transfer
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonThermal.Word
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Thermal.Connected
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Thermal.Lehmann

/-!
# Lehmann representation for reflected spatial Wilson words
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonThermal

open scoped InnerProductSpace
open WilsonTransfer
open TruthMines.Core.OperatorTheory.OsterwalderSchrader

variable {N : ℕ} {S : Fin 3 → ℕ} [∀ j, NeZero (S j)] {β : ℝ}
variable {p : ℕ} [NeZero p]

namespace Word

open SliceObs

/-- Complete the period by the identity at every remaining slice. -/
def pad (x : Word S N) (p : ℕ) : List (SliceObs S N) :=
  x.front ++ x.last :: List.replicate (p - (x.width+1)) 1

omit [NeZero p] in
theorem length_pad (x : Word S N) (h : x.width < p) : (x.pad p).length = p := by
  simp only [pad, List.length_append, List.length_cons, List.length_replicate]
  unfold width at *
  omega

/-- The actual choice of a multiplier at each time slice. Only used
for fitting words (`x.width < p`). -/
def slice (x : Word S N) (p : ℕ) [NeZero p] (t : ZMod p) : SliceObs S N :=
  ((x.pad p)[((ZMod.finEquiv p).symm t).val]?).getD 1

theorem slices (x : Word S N) (h : x.width < p) :
    (List.ofFn fun i : Fin p => x.slice p (ZMod.finEquiv p i)) = x.pad p := by
  apply List.ext_getElem
  · rw [List.length_ofFn, length_pad x h]
  intro i hi hi'
  simp [List.getElem_ofFn, slice, List.getElem?_eq_getElem hi']

omit [NeZero p] in
theorem steps_pad (x : Word S N) (h : x.width < p) (β : ℝ) :
    steps β (x.pad p) = x.op β * spatialPhysicalWilsonTransfer β ^ (p - x.width) := by
  have hp : p-x.width = p-(x.width+1) + 1 := by omega
  simp only [hp, pad, steps_append, steps_cons, steps_free, op, pow_succ', mul_assoc]

theorem ordered_eq (x : Word S N) (h : x.width < p) (β : ℝ) :
    spatialWilsonOrderedTransfer β (fun t => (x.slice p t).1) (fun t => (x.slice p t).2) =
      x.op β * spatialPhysicalWilsonTransfer β ^ (p - x.width) := by
  have heq := congrArg (steps β) (x.slices h)
  unfold steps at heq
  rw [List.map_ofFn] at heq
  exact heq.trans (x.steps_pad h β)

/-- The Wilson expectation on the full periodic gauge-field space
with no change of measure. Only used for `x.width < p`. -/
def expectation (β : ℝ) (p : ℕ) [NeZero p] (x : Word S N) : ℂ :=
  wilsonExpectationC N (Fin.cons p S) β (spatialWilsonPeriodicObservable
    (N := N) (L := Fin.cons p S) (fun t => (x.slice p t).1))

private theorem trace_sum (hβ : 0 ≤ β) (x : Word S N) (p : ℕ) [NeZero p] :
    let T := transfer N S hβ
    HasSum (fun j =>
      ⟪T.basis j, spatialWilsonOrderedTransfer β (fun t => (x.slice p t).1)
        (fun t => (x.slice p t).2) (T.basis j)⟫_ℂ / (partitionFunction N (Fin.cons p S) β : ℂ))
      (x.expectation β p) :=
  wilsonExpectationC_hasSum_spatialWilsonOrderedTransfer (N := N) (L := Fin.cons p S)
    hβ (fun t => (x.slice p t).1) (fun t => (x.slice p t).2) (transfer N S hβ).basis

theorem mean_eq (hβ : 0 ≤ β) (x : Word S N) (h : x.width < p) :
    (transfer N S hβ).mean p x.width (x.op β) = x.expectation β p := by
  have he := trace_sum hβ x p
  simp only [x.ordered_eq h, ← op_eq N S hβ, ← Z_eq N S hβ p] at he
  exact ((transfer N S hβ).hasSum_mean_ordered h (x.op β)).unique he

theorem pair_eq (hβ : 0 ≤ β) (x : Word S N) {n : ℕ} (h : 2*x.width+n < p) :
    (transfer N S hβ).pair p x.width n (x.op β) = (x.reflectedPair n).expectation β p := by
  have he := (x.reflectedPair n).mean_eq hβ (p := p) (by rwa [width_reflectedPair])
  rw [width_reflectedPair, op_reflectedPair hβ] at he
  rw [ThermalTransfer.pair, op_eq]
  exact he

/-- Wilson two-point function minus the squared one-point function,
including shared boundary multipliers for a zero delay. -/
theorem covariance_eq (hβ : 0 ≤ β) (x : Word S N) {n : ℕ} (h : 2*x.width+n < p) :
    (transfer N S hβ).covariance p x.width n (x.op β) =
      (x.reflectedPair n).expectation β p - (‖x.expectation β p‖ : ℂ)^2 := by
  rw [ThermalTransfer.covariance_eq _ h, x.pair_eq hβ h, x.mean_eq hβ (by omega)]

/-- The periodic Wilson integral has a nonnegative, absolutely summable
two-energy expansion, for spatial words of arbitrary thickness. -/
theorem lehmann (hβ : 0 ≤ β) (x : Word S N) {n : ℕ} (h : 2*x.width+n < p) :
    HasSum ((transfer N S hβ).weight p x.width n (x.op β))
      ((x.reflectedPair n).expectation β p).re ∧
      (((x.reflectedPair n).expectation β p).re : ℂ) = (x.reflectedPair n).expectation β p := by
  rw [← x.pair_eq hβ h]
  exact (transfer N S hβ).lehmann h _

end Word

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonThermal

