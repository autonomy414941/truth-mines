/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.InvariantPolynomials.HypercubicDegreeFive

/-! # Central-inversion exclusion for arbitrary finite-order polynomial jets

For ordinary connection derivatives the tensor rank of the k-th coordinate
derivative is k+1; for covariant curvature derivatives it is k+2. Under the
coordinate transformation -I all such covariant indices receive a minus
sign, independently of color. Thus every homogeneous odd engineering
weight is excluded on any set of coordinate assignments invariant under
this genuine transformation, including the actual connection jets through
order four and covariant curvature jets through order three. No higher-jet
gauge replacement theorem is assumed or asserted.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open MvPolynomial
namespace TruthMines.Core.MeasureTheory.GaugeTheory.InvariantPolynomials

open Wegner

/-- All ordinary derivative slots through order N, including the actual
connection one-form index. -/
abbrev ConnectionDerivativeSlot (N : ℕ) := Σ k : Fin (N+1), (Fin (k.val+1)→Fin 4)

/-- All covariant curvature derivative slots through order N, including
the two antisymmetric curvature indices. -/
abbrev CovariantDerivativeSlot (N : ℕ) := Σ k : Fin (N+1), (Fin k.val→Fin 4) × PlaneAxes

def connectionDerivativeWeight {N : ℕ} {ι : Type*}
    (v : ConnectionDerivativeSlot N × ι) : ℕ := v.1.1.val+1

def covariantDerivativeWeight {N : ℕ} {ι : Type*}
    (v : CovariantDerivativeSlot N × ι) : ℕ := v.1.1.val+2

/-- Literal -I pullback on all the covariant indices of an ordinary
connection derivative. -/
def reverseConnectionCoordinates {N : ℕ} {ι : Type*}
    (x : ConnectionDerivativeSlot N × ι → ℝ) (v : ConnectionDerivativeSlot N × ι) : ℝ :=
  (∏ _ : Fin (v.1.1.val+1), (-1:ℝ))*x v

/-- Literal -I pullback on every derivative index and both curvature
indices. -/
def reverseCovariantCoordinates {N : ℕ} {ι : Type*}
    (x : CovariantDerivativeSlot N × ι→ℝ) (v : CovariantDerivativeSlot N × ι) : ℝ :=
  (∏ _ : Fin v.1.1.val, (-1:ℝ))*(-1)*(-1)*x v

theorem reverseConnectionCoordinates_weight {N : ℕ} {ι : Type*}
    (x : ConnectionDerivativeSlot N × ι→ℝ) (v : ConnectionDerivativeSlot N × ι) :
    reverseConnectionCoordinates x v = (-1:ℝ)^(connectionDerivativeWeight v)*x v := by
  simp [reverseConnectionCoordinates,connectionDerivativeWeight]

theorem reverseCovariantCoordinates_weight {N : ℕ} {ι : Type*}
    (x : CovariantDerivativeSlot N × ι→ℝ) (v : CovariantDerivativeSlot N × ι) :
    reverseCovariantCoordinates x v = (-1:ℝ)^(covariantDerivativeWeight v)*x v := by
  simp only [reverseCovariantCoordinates,covariantDerivativeWeight,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,pow_succ]

theorem weightedHomogeneous_five_centralInvariant_zero {V : Type*}
    (w : V→ℕ) {p : MvPolynomial V ℝ} (hp : p.IsWeightedHomogeneous w 5)
    (x : V→ℝ) (hinv : eval (fun v => (-1:ℝ)^(w v)*x v) p = eval x p) :
    eval x p=0 := by
  rw [weightedHomogeneous_eval_dilate w hp] at hinv
  norm_num at hinv
  linarith

theorem general_connection_jet_dimension_five_zero {N : ℕ} {ι : Type*}
    {p : MvPolynomial (ConnectionDerivativeSlot N × ι) ℝ}
    (hp : p.IsWeightedHomogeneous connectionDerivativeWeight 5)
    (x : ConnectionDerivativeSlot N × ι→ℝ)
    (hinv : eval (reverseConnectionCoordinates x) p=eval x p) : eval x p=0 := by
  apply weightedHomogeneous_five_centralInvariant_zero connectionDerivativeWeight hp x
  simpa only [← reverseConnectionCoordinates_weight] using hinv

theorem general_covariant_jet_dimension_five_zero {N : ℕ} {ι : Type*}
    {p : MvPolynomial (CovariantDerivativeSlot N × ι) ℝ}
    (hp : p.IsWeightedHomogeneous covariantDerivativeWeight 5)
    (x : CovariantDerivativeSlot N × ι→ℝ)
    (hinv : eval (reverseCovariantCoordinates x) p=eval x p) : eval x p=0 := by
  apply weightedHomogeneous_five_centralInvariant_zero covariantDerivativeWeight hp x
  simpa only [← reverseCovariantCoordinates_weight] using hinv

/-- If the coordinate polynomial itself is invariant, it is the zero
polynomial, not just zero on a test set. -/
theorem general_connection_jet_dimension_five_polynomial_zero {N : ℕ} {ι : Type*}
    {p : MvPolynomial (ConnectionDerivativeSlot N × ι) ℝ}
    (hp : p.IsWeightedHomogeneous connectionDerivativeWeight 5)
    (hinv : ∀ x, eval (reverseConnectionCoordinates x) p=eval x p) : p=0 := by
  apply MvPolynomial.funext
  intro x
  simpa using general_connection_jet_dimension_five_zero hp x (hinv x)

theorem general_covariant_jet_dimension_five_polynomial_zero {N : ℕ} {ι : Type*}
    {p : MvPolynomial (CovariantDerivativeSlot N × ι) ℝ}
    (hp : p.IsWeightedHomogeneous covariantDerivativeWeight 5)
    (hinv : ∀ x, eval (reverseCovariantCoordinates x) p=eval x p) : p=0 := by
  apply MvPolynomial.funext
  intro x
  simpa using general_covariant_jet_dimension_five_zero hp x (hinv x)

end TruthMines.Core.MeasureTheory.GaugeTheory.InvariantPolynomials
end
