module

public import TruthMines.Results.VacuumHarmonicContinuation.ComponentBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! # Moving a wave contraction past the first two derivatives -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumHarmonicContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation
open TruthMines.Results.VacuumCumulativeContinuation.Polar
namespace Clock

variable {x y z : ℝ}

theorem residue_est {A : Arr 4} (h : residue A = 0) (hc : Fits (curl A) x) :
    Fits (tr A) (8*x) := by
  have he : tr A = crossTr (curl A) + crossTr (curl A) := by
    have hh := sub_eq_zero.mp h
    exact sub_eq_iff_eq_add.mp hh
  rw [he]
  exact (hc.cross.add hc.cross).le (by linarith)

theorem trace_swap {A : Arr 6}
    (h : ∀ i j, residue (slice A i j) = 0)
    (h₀ : Fits (curl A) x)
    (h₁ : ∀ d, Fits (curl (row A d)) y)
    (h₂ : ∀ d e, Fits (curl (slice A d e)) z) :
    Fits (tr A) (4*(x+2*y+z)+8*z) := by
  have hstep (a i j k l : Idx) : |A ![a,a,i,j,k,l] - A ![i,j,a,a,k,l]| ≤ x+2*y+z := by
    have h₁' : |A ![a,a,i,j,k,l] - A ![a,i,a,j,k,l]| ≤ y := h₁ a ![a,i,j,k,l]
    have h₂' : |A ![a,i,a,j,k,l] - A ![i,a,a,j,k,l]| ≤ x := h₀ ![a,i,a,j,k,l]
    have h₃' : |A ![i,a,a,j,k,l] - A ![i,a,j,a,k,l]| ≤ z := h₂ i a ![a,j,k,l]
    have h₄' : |A ![i,a,j,a,k,l] - A ![i,j,a,a,k,l]| ≤ y := h₁ i ![a,j,a,k,l]
    have h₅ := bound_add (bound_add h₁' h₂') (bound_add h₃' h₄')
    rw [sub_add_sub_cancel,sub_add_sub_cancel,sub_add_sub_cancel] at h₅
    exact h₅.trans_eq (by ring)
  have he (i j k l : Idx) : |tr A ![i,j,k,l]| ≤ 4*(x+2*y+z)+8*z := by
    have hh : |tr A ![i,j,k,l] - tr (slice A i j) ![k,l]| ≤ 4*(x+2*y+z) := by
      unfold tr
      rw [← Finset.sum_sub_distrib]
      apply sum_abs4
      intro a
      rw [← mul_sub,abs_sign_mul]
      exact hstep a i j k l
    simpa only [sub_add_cancel] using
      bound_add hh (residue_est (h i j) (h₂ i j) ![k,l])
  intro I
  have hi : I = ![I 0,I 1,I 2,I 3] := by funext k; fin_cases k <;> rfl
  rw [hi]
  exact he _ _ _ _

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
