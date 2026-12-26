module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonSlabKernel
import Mathlib.Data.List.OfFn

/-!
# Time-ordered spatial observables for the finite Wilson transfer

Gauge-invariant continuous functions of one spatial slice multiply the
physical Haar-L² states. Their products with the physical transfer give
the finite periodic time-ordered path integrals.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory InnerProductSpace
open scoped BigOperators InnerProductSpace ENNReal

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer

noncomputable section

variable {S : Fin 3 → ℕ} [∀ j, NeZero (S j)] {N : ℕ}

/-- Increasing-index operator word `M₀ T M₁ T ⋯ M_{r-1} T` for
the oriented kernel acting from its input to its output. The rightmost
factor acts first. The reverse, source-oriented word is defined below. -/
def spatialWilsonOrderedTransfer {r : ℕ} [NeZero r] (β : ℝ)
    (F : ZMod r → C(SliceSpace S N, ℂ))
    (hF : ∀ t g U, F t (sliceGauge g U) = F t U) :
    gaugeFixed (S := S) (N := N) →L[ℂ] gaugeFixed (S := S) (N := N) :=
  (List.ofFn fun t : Fin r =>
    physicalSliceMultiplier (F (ZMod.finEquiv r t)) (hF (ZMod.finEquiv r t)) *
      spatialPhysicalWilsonTransfer β).prod

theorem starSliceObservable_gauge (F : C(SliceSpace S N, ℂ))
    (hF : ∀ g U, F (sliceGauge g U) = F U) (g : SliceGaugeGroup (S := S) (N := N))
    (U : SliceSpace S N) : (star F) (sliceGauge g U) = (star F) U := by
  simp only [ContinuousMap.star_apply, hF]

theorem physicalSliceMultiplier_adjoint (F : C(SliceSpace S N, ℂ))
    (hF : ∀ g U, F (sliceGauge g U) = F U) :
    star (physicalSliceMultiplier F hF) =
      physicalSliceMultiplier (star F) (starSliceObservable_gauge F hF) := by
  rw [ContinuousLinearMap.star_eq_adjoint, eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro f q
  let G := gaugeFixed (S := S) (N := N)
  simp only [G.coe_inner, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [physicalSliceMultiplier_apply_ae F hF q,
    physicalSliceMultiplier_apply_ae (star F) (starSliceObservable_gauge F hF) f]
    with U hq hf
  rw [hq, hf]
  simp only [RCLike.inner_apply, ContinuousMap.star_apply, map_mul, starRingEnd_apply, star_star]
  ring

/-- Source-oriented word `T M_{r-1} ⋯ T M₀`. The rightmost factor acts
first, so the observable at time zero acts before the first transfer. -/
def spatialWilsonSourceOrderedTransfer {r : ℕ} [NeZero r] (β : ℝ)
    (F : ZMod r → C(SliceSpace S N, ℂ))
    (hF : ∀ t g U, F t (sliceGauge g U) = F t U) :
    gaugeFixed (S := S) (N := N) →L[ℂ] gaugeFixed (S := S) (N := N) :=
  (List.ofFn fun t : Fin r => spatialPhysicalWilsonTransfer β *
    physicalSliceMultiplier (F (ZMod.finEquiv r t)) (hF (ZMod.finEquiv r t))).reverse.prod

private theorem star_operators_prod {R : Type*} [Monoid R] [StarMul R] (l : List R) :
    star l.prod = (l.reverse.map star).prod := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.reverse_cons, List.map_append, star_mul, ih]

/-- Reversing the factor order requires the adjoint of the conjugated
insertions, not a cyclic permutation of the factors. -/
theorem spatialWilsonSourceOrderedTransfer_eq_star {r : ℕ} [NeZero r]
    {β : ℝ} (hβ : 0 ≤ β) (F : ZMod r → C(SliceSpace S N, ℂ))
    (hF : ∀ t g U, F t (sliceGauge g U) = F t U) :
    spatialWilsonSourceOrderedTransfer β F hF =
      star (spatialWilsonOrderedTransfer β (fun t => star (F t))
        (fun t => starSliceObservable_gauge (F t) (hF t))) := by
  have hT : star (spatialPhysicalWilsonTransfer (S := S) (N := N) β) =
      spatialPhysicalWilsonTransfer β :=
    (spatialPhysicalWilsonTransfer_positive hβ).isSelfAdjoint
  let G := gaugeFixed (S := S) (N := N)
  let A : Fin r → (G →L[ℂ] G) := fun i =>
    physicalSliceMultiplier (star (F (ZMod.finEquiv r i)))
      (starSliceObservable_gauge _ (hF _)) * spatialPhysicalWilsonTransfer β
  let B : Fin r → (G →L[ℂ] G) := fun i => spatialPhysicalWilsonTransfer β *
    physicalSliceMultiplier (F (ZMod.finEquiv r i)) (hF _)
  change (List.ofFn B).reverse.prod = star (List.ofFn A).prod
  have hAB (i : Fin r) : star (A i) = B i := by
    let t := ZMod.finEquiv r i
    let M : G →L[ℂ] G :=
      physicalSliceMultiplier (star (F t)) (starSliceObservable_gauge (F t) (hF t))
    let T : G →L[ℂ] G := spatialPhysicalWilsonTransfer β
    have hM : star M = physicalSliceMultiplier (F t) (hF t) := by
      simpa only [M, star_star] using
        (physicalSliceMultiplier_adjoint (star (F t)) (starSliceObservable_gauge (F t) (hF t)))
    change star (M * T) = T * physicalSliceMultiplier (F t) (hF t)
    exact (star_mul M T).trans (congrArg₂ (· * ·) hT hM)
  calc
    _ = ((List.ofFn A).reverse.map star).prod := by
      rw [List.map_reverse, List.map_ofFn]
      exact congrArg (fun q : Fin r → (G →L[ℂ] G) => (List.ofFn q).reverse.prod)
        (funext fun i => (hAB i).symm)
    _ = _ := (star_operators_prod (List.ofFn A)).symm

/-- A word of starting-slice insertions is the spatial multiplier word. -/
theorem orderedWilsonSlabTransfer_eq_spatial {r : ℕ} [NeZero r] {β : ℝ} (hβ : 0 ≤ β)
    (F : ZMod r → C(SliceSpace S N, ℂ)) (hF : ∀ t g U, F t (sliceGauge g U) = F t U) :
    orderedWilsonSlabTransfer β (fun t => separatedSlabObservable (F t) 1) =
      spatialWilsonOrderedTransfer β F hF := by
  simp only [orderedWilsonSlabTransfer, spatialWilsonOrderedTransfer,
    fun t => insertedWilsonSlabTransfer_eq_spatial hβ (F t) (hF t)]

/-- Insert arbitrary continuous gauge-invariant spatial observables into
the physical Hilbert trace and the same closed periodic Wilson path.
There is one observable at every slice; unused slices take the unit. -/
theorem spatialWilsonOrderedTransfer_hasSum_periodicKernel {β : ℝ} (hβ : 0 ≤ β)
    (n : ℕ) (F : ZMod (n + 1) → C(SliceSpace S N, ℂ))
    (hF : ∀ t g U, F t (sliceGauge g U) = F t U)
    {J : Type*} (e : HilbertBasis J ℂ (gaugeFixed (S := S) (N := N))) :
    HasSum (fun j => ⟪e j, spatialWilsonOrderedTransfer β F hF (e j)⟫_ℂ)
      (∫ V : ZMod (n + 1) → SliceSpace S N, ∏ t : ZMod (n + 1),
        F t (V t) *
          (∫ W : SliceGaugeGroup (S := S) (N := N),
            (slabWilsonWeight β (V t) (V (t + 1)) W : ℂ) ∂(vertexHaar S N))
        ∂(Measure.pi fun _ : ZMod (n + 1) => sunProductHaar N (SliceLink S))) := by
  have ht := orderedWilsonSlabTransfer_hasSum_periodicKernel hβ n
    (fun t => separatedSlabObservable (F t) 1)
    (fun t g U V => by simp only [separatedSlabObservable_apply, hF, ContinuousMap.one_apply])
    (.separated _ _) e
  simpa only [orderedWilsonSlabTransfer_eq_spatial hβ F hF, separatedSlabObservable_apply,
    ContinuousMap.one_apply, mul_one, integral_const_mul] using ht

end
end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer
