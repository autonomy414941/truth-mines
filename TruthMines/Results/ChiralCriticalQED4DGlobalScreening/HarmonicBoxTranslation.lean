/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Abel

/-!
# Exact translation invariance of a harmonic fundamental box

The actual half-open Lebesgue fundamental intervals are integrated
coordinate by coordinate. Mathlib's period-integral identity and
the genuine product-measure reindexing prove shift invariance for
the entire box; the periods may differ along the four axes.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open MeasureTheory Set Finset Filter

variable {n : ℕ}

/-- A shift only in the designated coordinate. -/
def harmonicCoordShift (i : Fin (n+1)) (d : ℝ) : Fin (n+1) → ℝ :=
  fun j ↦ if j=i then d else 0

private theorem insertNth_add_harmonicCoordShift (i : Fin (n+1)) (a d : ℝ)
    (b : Fin n → ℝ) :
    i.insertNth a b + harmonicCoordShift i d = i.insertNth (a+d) b := by
  funext j
  refine Fin.succAboveCases i (α := fun j ↦
    (i.insertNth a b : Fin (n+1) → ℝ) j+harmonicCoordShift i d j=
      (i.insertNth (a+d) b : Fin (n+1) → ℝ) j) ?_ (fun k ↦ ?_) j
  · simp [harmonicCoordShift]
  · simp [harmonicCoordShift,Fin.succAbove_ne]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private theorem integral_Ico_periodic_shift (T d : ℝ) (hT : 0 < T)
    (f : ℝ → E) (hf : Function.Periodic f T) :
    (∫ x in Ico 0 T, f (x+d)) = ∫ x in Ico 0 T, f x := by
  simp only [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT.le]
  rw [intervalIntegral.integral_comp_add_right]
  simpa [add_comm] using hf.intervalIntegral_add_eq d 0

/-- Exact periodic-coordinate translation formula on the original
Lebesgue product. Integrability follows from actual boundedness on
a finite-volume box. -/
theorem harmonicBox_integral_single_shift (T : Fin (n+1) → ℝ)
    (hT : ∀ i, 0 < T i) (f : (Fin (n+1) → ℝ) → E)
    (hf : Continuous f) (C : ℝ) (hC : ∀ x, ‖f x‖ ≤ C)
    (i : Fin (n+1)) (hper : ∀ x, f (x+harmonicCoordShift i (T i))=f x) (d : ℝ) :
    (∫ x in Set.pi Set.univ (fun i ↦ Ico (0:ℝ) (T i)),
      f (x+harmonicCoordShift i d)) =
    ∫ x in Set.pi Set.univ (fun i ↦ Ico (0:ℝ) (T i)), f x := by
  let μ (j : Fin (n+1)) := (volume : Measure ℝ).restrict (Ico 0 (T j))
  have (j : Fin (n+1)) : IsFiniteMeasure (μ j) := ⟨by
    rw [show μ j Set.univ = (volume : Measure ℝ) (Ico 0 (T j)) by
      exact Measure.restrict_apply_univ _]
    rw [Real.volume_Ico]
    exact ENNReal.ofReal_lt_top⟩
  rw [MeasureTheory.volume_pi,Measure.restrict_pi_pi]
  change (∫ x, f (x+harmonicCoordShift i d) ∂Measure.pi μ) = ∫ x, f x ∂Measure.pi μ
  let e : (ℝ × (Fin n → ℝ)) ≃ᵐ (Fin (n+1) → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) i).symm
  let ν : Measure (Fin n → ℝ) := Measure.pi fun j ↦ μ (i.succAbove j)
  have hem : MeasurePreserving e ((μ i).prod ν) (Measure.pi μ) :=
    (measurePreserving_piFinSuccAbove μ i).symm _
  rw [← hem.integral_comp' (fun x ↦ f (x+harmonicCoordShift i d)),← hem.integral_comp' f]
  have hfi : Integrable (fun z : ℝ × (Fin n → ℝ) ↦ f (e z)) ((μ i).prod ν) :=
    Integrable.of_bound (hf.measurable.comp e.measurable).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun _ ↦ hC _)
  have hfd : Continuous (fun x : Fin (n+1) → ℝ ↦ f (x+harmonicCoordShift i d)) :=
    hf.comp (continuous_id.add continuous_const)
  have hdi : Integrable (fun z : ℝ × (Fin n → ℝ) ↦ f (e z+harmonicCoordShift i d))
      ((μ i).prod ν) :=
    Integrable.of_bound (hfd.measurable.comp e.measurable).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun _ ↦ hC _)
  rw [integral_prod_symm _ hdi,integral_prod_symm _ hfi]
  apply integral_congr_ae
  filter_upwards [] with b
  have hp : Function.Periodic (fun a : ℝ ↦ f (i.insertNth a b)) (T i) := by
    intro a
    change f (i.insertNth (a+T i) b) = f (i.insertNth a b)
    rw [← insertNth_add_harmonicCoordShift,hper]
  change (∫ a in Ico 0 (T i), f (i.insertNth a b+harmonicCoordShift i d)) =
    ∫ a in Ico 0 (T i), f (i.insertNth a b)
  simp_rw [insertNth_add_harmonicCoordShift]
  exact integral_Ico_periodic_shift (T i) d (hT i) _ hp

/-- Simultaneous arbitrary real translations of all harmonic
coordinates, using only their individual genuine periods. -/
theorem harmonicBox_integral_shift (T : Fin (n+1) → ℝ)
    (hT : ∀ i, 0 < T i) (f : (Fin (n+1) → ℝ) → E)
    (hf : Continuous f) (C : ℝ) (hC : ∀ x, ‖f x‖ ≤ C)
    (hper : ∀ i x, f (x+harmonicCoordShift i (T i))=f x)
    (c : Fin (n+1) → ℝ) :
    (∫ x in Set.pi Set.univ (fun i ↦ Ico (0:ℝ) (T i)), f (x+c)) =
      ∫ x in Set.pi Set.univ (fun i ↦ Ico (0:ℝ) (T i)), f x := by
  classical
  let v (s : Finset (Fin (n+1))) : Fin (n+1) → ℝ :=
    fun j ↦ if j∈s then c j else 0
  have hpartial (s : Finset (Fin (n+1))) :
      (∫ x in Set.pi Set.univ (fun i ↦ Ico (0:ℝ) (T i)), f (x+v s)) =
        ∫ x in Set.pi Set.univ (fun i ↦ Ico (0:ℝ) (T i)), f x := by
    induction s using Finset.induction_on with
    | empty =>
      have hv : v ∅ = 0 := by funext j; simp [v]
      rw [hv]; simp
    | @insert i s hi ih =>
      have he : v (insert i s) = v s+harmonicCoordShift i (c i) := by
        funext j
        by_cases h : j=i
        · subst j; simp [v,harmonicCoordShift,hi]
        · simp [v,harmonicCoordShift,h]
      let g := fun x : Fin (n+1) → ℝ ↦ f (x+v s)
      have hg : Continuous g := hf.comp (continuous_id.add continuous_const)
      have hgp (x : Fin (n+1) → ℝ) :
          g (x+harmonicCoordShift i (T i)) = g x := by
        unfold g
        rw [show x+harmonicCoordShift i (T i)+v s =
            x+v s+harmonicCoordShift i (T i) by abel,hper]
      have hs := harmonicBox_integral_single_shift T hT g hg C (fun _ ↦ hC _) i hgp (c i)
      rw [he]
      calc
        _ = ∫ x in Set.pi Set.univ (fun i ↦ Ico (0:ℝ) (T i)),
            g (x+harmonicCoordShift i (c i)) := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall fun x ↦ congrArg f (by abel)
        _ = _ := hs.trans ih
  simpa [v] using hpartial Finset.univ

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
