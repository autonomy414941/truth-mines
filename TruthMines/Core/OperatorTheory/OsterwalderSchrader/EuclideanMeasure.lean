module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Semigroup
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Shifted Euclidean two-point functions as transfer matrix coefficients

The measure-level time reflection and translations act by actual Koopman
pullbacks on Mathlib's complex `L²(μ)`, not postulated operators on a physical
space. This distinguishes the ambient strong-continuity assumption from its
nontrivial conclusion for the completed reflected Hilbert space.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader

open MeasureTheory
open scoped NNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Composition of Koopman pullbacks, with pointwise configuration-space laws. -/
theorem pull_comp_eq (f g k : X → X) (hf : MeasurePreserving f μ μ)
    (hg : MeasurePreserving g μ μ) (hk : MeasurePreserving k μ μ)
    (h : ∀ x, g (f x) = k x) (v : Lp ℂ 2 μ) :
    Lp.compMeasurePreserving f hf (Lp.compMeasurePreserving g hg v) =
      Lp.compMeasurePreserving k hk v := by
  have h' : g ∘ f = k := funext h
  subst k
  exact (Lp.compMeasurePreserving_comp_apply v hg hf).symm

/-- A pointwise identity measurable action induces the true identity on equivalence classes. -/
theorem pull_id_eq (f : X → X) (hf : MeasurePreserving f μ μ) (h : f = id)
    (v : Lp ℂ 2 μ) : Lp.compMeasurePreserving f hf v = v := by
  subst f
  exact Lp.compMeasurePreserving_id_apply v

/-- The unitary pullback induced by a measure-preserving measurable automorphism. -/
def koopman (e : X ≃ᵐ X) (he : MeasurePreserving e μ μ) : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ :=
  LinearIsometryEquiv.ofSurjective (Lp.compMeasurePreservingₗᵢ ℂ e he) fun v => by
    have hi := MeasurePreserving.symm e he
    refine ⟨Lp.compMeasurePreserving e.symm hi v, ?_⟩
    exact (pull_comp_eq e e.symm id he hi (MeasurePreserving.id μ) e.symm_apply_apply v).trans
      (Lp.compMeasurePreserving_id_apply _)

theorem inner_koopman (e : X ≃ᵐ X) (he : MeasurePreserving e μ μ) (v w : Lp ℂ 2 μ) :
    inner ℂ (koopman e he v) w = ∫ x, star (v (e x)) * w x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_compMeasurePreserving v he] with x hx
  change inner ℂ (Lp.compMeasurePreserving e he v x) (w x) = _
  rw [hx, RCLike.inner_apply']
  rfl

/-- Measure-level reflection positivity for a positive-time submodule of
square-integrable observables. All correlation hypotheses are literal integrals. -/
structure ReflectionPositiveMeasure (μ : Measure X) where
  reflection : X ≃ᵐ X
  measure_reflection : MeasurePreserving reflection μ μ
  involutive : Function.Involutive reflection
  positive : Submodule ℂ (Lp ℂ 2 μ)
  nonnegative : ∀ v : positive, 0 ≤ (∫ x, star (v.val (reflection x)) * v.val x ∂μ).re

namespace ReflectionPositiveMeasure

variable (D : ReflectionPositiveMeasure μ)

/-- Realization on ambient `L²(μ)`, before carrying out the OS radical quotient. -/
def space : ReflectionPositiveSpace (Lp ℂ 2 μ) where
  reflection := koopman D.reflection D.measure_reflection
  involutive v :=
    (pull_comp_eq _ _ id D.measure_reflection D.measure_reflection (MeasurePreserving.id μ)
      D.involutive v).trans (Lp.compMeasurePreserving_id_apply _)
  positive := D.positive
  nonnegative v := by
    rw [inner_koopman]
    exact D.nonnegative v

theorem inner_q (v w : D.positive) :
    inner ℂ (D.space.q v) (D.space.q w) =
      ∫ x, star (v.val (D.reflection x)) * w.val x ∂μ :=
  (FormDomain.inner_quantize D.space.form v w).trans
    (inner_koopman D.reflection D.measure_reflection v.val w.val)

/-- A measure-preserving time action whose actual Koopman representation is strongly
continuous. No positivity, continuity or boundedness of the *transferred* semigroup
is an input. The right-action convention matches contravariant function pullback. -/
structure TimeAction where
  shift : ℝ → X ≃ᵐ X
  measure_shift : ∀ t, MeasurePreserving (shift t) μ μ
  zero_apply : ∀ x, shift 0 x = x
  add_apply : ∀ s t x, shift (s+t) x = shift t (shift s x)
  reverse_apply : ∀ t x, shift t (D.reflection x) = D.reflection (shift (-t) x)
  positive_time : ∀ t : ℝ, 0 ≤ t → ∀ v ∈ D.positive,
    Lp.compMeasurePreserving (shift t) (measure_shift t) v ∈ D.positive
  continuous_L2 : ∀ v : Lp ℂ 2 μ,
    Continuous (fun t : ℝ => Lp.compMeasurePreserving (shift t) (measure_shift t) v)

namespace TimeAction

variable {D} (A : D.TimeAction)

/-- The actual geometric action induces a reflection-positive one-parameter group. -/
def flow : D.space.ReflectionPositiveFlow where
  action t := koopman (A.shift t) (A.measure_shift t)
  zero_apply v := pull_id_eq _ _ (funext A.zero_apply) v
  add_apply s t v := (pull_comp_eq _ _ _ (A.measure_shift s) (A.measure_shift t)
    (A.measure_shift (s+t)) (fun x => (A.add_apply s t x).symm) v).symm
  timeReverse t v := by
    exact (pull_comp_eq _ _ _ D.measure_reflection (A.measure_shift t)
      (D.measure_reflection.comp (A.measure_shift (-t))) (A.reverse_apply t) v).trans
      (Lp.compMeasurePreserving_comp_apply v D.measure_reflection (A.measure_shift (-t)))
  preserves := A.positive_time
  continuous_orbit := A.continuous_L2

/-- The shifted Euclidean correlator is exactly the transfer matrix coefficient on
the completed Hilbert space. Therefore the physical semigroup constructed above lives
on all observables, without a separate finite-channel or moment-sequence assumption. -/
theorem shifted_correlator (t : ℝ≥0) (v w : D.positive) :
    inner ℂ (D.space.q v) (A.flow.timeTransfer t (D.space.q w)) =
      ∫ x, star (v.val (D.reflection x)) * w.val (A.shift t x) ∂μ := by
  rw [(A.flow.forward t).transfer_q w]
  refine (D.inner_q v ((A.flow.forward t).restrictPos w)).trans ?_
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_compMeasurePreserving w.val (A.measure_shift t)] with x hx
  exact congrArg (star (v.val (D.reflection x)) * ·) hx

end TimeAction
end ReflectionPositiveMeasure
end TruthMines.Core.OperatorTheory.OsterwalderSchrader
