module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.EuclideanMeasure

/-!
# One-step OS transfer from a reflected measure

A discrete time step need not have a half-step. Positivity of its operator is
therefore obtained from its one-step reflected integral, rather than from one of
the continuous-time square-root arguments.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.ReflectionPositiveMeasure

open MeasureTheory UniformSpace

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} (D : ReflectionPositiveMeasure μ)

/-- A single actual measure-preserving Euclidean step, reversing under reflection and
carrying the original positive-time subspace into itself. No operator positivity is assumed. -/
structure Step where
  shift : X ≃ᵐ X
  preserves_measure : MeasurePreserving shift μ μ
  reverses : ∀ x, shift (D.reflection x) = D.reflection (shift.symm x)
  preserves_future : ∀ f ∈ D.positive, Lp.compMeasurePreserving shift preserves_measure f ∈ D.positive

namespace Step
variable {D} (A : D.Step)

/-- Underlying unitary on the ambient L²-measure space; its induced transfer is the
actual physical one-step operator from OS quantization. -/
def forward : D.space.ForwardUnitary where
  unitary := koopman A.shift A.preserves_measure
  preserves := A.preserves_future
  reflected f := by
    apply (koopman A.shift A.preserves_measure).injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    change Lp.compMeasurePreserving A.shift A.preserves_measure
      (Lp.compMeasurePreserving D.reflection D.measure_reflection
        (Lp.compMeasurePreserving A.shift A.preserves_measure f)) =
      Lp.compMeasurePreserving D.reflection D.measure_reflection f
    have he (x : X) : (A.shift ∘ D.reflection) (A.shift x) = D.reflection x := by
      rw [Function.comp_apply, A.reverses, A.shift.symm_apply_apply]
    rw [← Lp.compMeasurePreserving_comp_apply f A.preserves_measure D.measure_reflection]
    exact pull_comp_eq _ _ _ A.preserves_measure (A.preserves_measure.comp D.measure_reflection)
      D.measure_reflection he f

theorem shifted_inner (v w : D.positive) :
    inner ℂ (D.space.q v) (A.forward.transfer (D.space.q w)) =
      ∫ x, star (v.val (D.reflection x)) * w.val (A.shift x) ∂μ := by
  rw [A.forward.transfer_q w]
  refine (D.inner_q v (A.forward.restrictPos w)).trans ?_
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_compMeasurePreserving w.val A.preserves_measure] with x hx
  exact congrArg (star (v.val (D.reflection x)) * ·) hx

/-- A positive one-step Euclidean reflected form implies positivity of the
single discrete transfer on the *whole* completed physical Hilbert space. -/
theorem isPositive_transfer_of_shifted_form
    (h : ∀ v : D.positive,
      0 ≤ (∫ x, star (v.val (D.reflection x)) * v.val (A.shift x) ∂μ).re) :
    A.forward.transfer.IsPositive := by
  have hs := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp A.forward.isSelfAdjoint_transfer
  refine ⟨hs, fun x => ?_⟩
  change 0 ≤ (inner ℂ (A.forward.transfer x) x).re
  induction x using Completion.induction_on with
  | hp =>
    apply isClosed_le continuous_const
    exact Complex.continuous_re.comp (A.forward.transfer.continuous.inner continuous_id)
  | ih v =>
    let w : D.positive := v
    change 0 ≤ (inner ℂ (A.forward.transfer (D.space.q w)) (D.space.q w)).re
    have hsym : inner ℂ (A.forward.transfer (D.space.q w)) (D.space.q w) =
        inner ℂ (D.space.q w) (A.forward.transfer (D.space.q w)) := hs _ _
    rw [hsym, A.shifted_inner]
    exact h w

end Step
end TruthMines.Core.OperatorTheory.OsterwalderSchrader.ReflectionPositiveMeasure
