module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Transfer
public import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# OS quantization of a strongly continuous one-parameter unitary group

Neeb–Ólafsson, Definition 3.1 and Proposition 3.2.

For positive time the reflected group becomes a strongly continuous semigroup of
positive self-adjoint contractions. Positivity here is an additional *conclusion*,
from the existence of half-times, not a property of arbitrary discrete-time transfers.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.ReflectionPositiveSpace

open UniformSpace
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable (S : ReflectionPositiveSpace E)

/-- A strongly continuous ambient unitary group, time-reversed by the reflection and
preserving positive-time observables only for nonnegative times. -/
structure ReflectionPositiveFlow where
  action : ℝ → E ≃ₗᵢ[ℂ] E
  zero_apply : ∀ x : E, action 0 x = x
  add_apply : ∀ s t : ℝ, ∀ x : E, action (s+t) x = action s (action t x)
  timeReverse : ∀ t : ℝ, ∀ x : E, S.reflection (action t x) = action (-t) (S.reflection x)
  preserves : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ S.positive, action t x ∈ S.positive
  continuous_orbit : ∀ x : E, Continuous (fun t : ℝ => action t x)

namespace ReflectionPositiveFlow

variable {S} (P : S.ReflectionPositiveFlow)

/-- Restrict the ambient real group to the positive-time operators. -/
def forward (t : ℝ≥0) : S.ForwardUnitary where
  unitary := P.action t
  preserves := P.preserves t t.property
  reflected x := by
    apply (P.action t).injective
    rw [P.timeReverse, ← P.add_apply, add_neg_cancel, P.zero_apply,
      LinearIsometryEquiv.apply_symm_apply]

/-- Physical transfer semigroup. -/
abbrev timeTransfer (t : ℝ≥0) := (P.forward t).transfer

@[simp] theorem timeTransfer_zero (x : S.PhysicalHilbert) :
    P.timeTransfer 0 x = x := by
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq (P.timeTransfer 0).continuous continuous_id
  | ih v =>
    change (P.forward 0).transfer (S.q v) = S.q v
    exact ((P.forward 0).transfer_q (show S.positive from v)).trans
      (congrArg S.q (Subtype.ext (P.zero_apply _)))

theorem timeTransfer_add (s t : ℝ≥0) (x : S.PhysicalHilbert) :
    P.timeTransfer (s+t) x = P.timeTransfer s (P.timeTransfer t x) := by
  induction x using Completion.induction_on with
  | hp =>
    exact isClosed_eq (P.timeTransfer (s+t)).continuous
      ((P.timeTransfer s).continuous.comp (P.timeTransfer t).continuous)
  | ih v =>
    change (P.forward (s+t)).transfer (S.q v) =
      (P.forward s).transfer ((P.forward t).transfer (S.q v))
    let w : S.positive := v
    calc
      _ = S.q ((P.forward (s+t)).restrictPos w) := (P.forward (s+t)).transfer_q w
      _ = S.q ((P.forward s).restrictPos ((P.forward t).restrictPos w)) :=
        congrArg S.q (Subtype.ext (P.add_apply s t _))
      _ = _ := ((P.forward s).transfer_q ((P.forward t).restrictPos w)).symm.trans
        (congrArg (P.forward s).transfer ((P.forward t).transfer_q w).symm)

/-- Each semigroup element is positive, not merely self-adjoint. The key is that
it is the square of the self-adjoint operator at half time. -/
theorem timeTransfer_isPositive (t : ℝ≥0) : (P.timeTransfer t).IsPositive := by
  have hs := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (P.forward (t / 2)).isSelfAdjoint_transfer
  refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (P.forward t).isSelfAdjoint_transfer, fun x => ?_⟩
  change 0 ≤ (inner ℂ (P.timeTransfer t x) x).re
  have ht : t/2 + t/2 = t := add_halves _
  have h := P.timeTransfer_add (t/2) (t/2) x
  rw [ht] at h
  have hs' : inner ℂ (P.timeTransfer (t/2) (P.timeTransfer (t/2) x)) x =
      inner ℂ (P.timeTransfer (t/2) x) (P.timeTransfer (t/2) x) :=
    hs (P.timeTransfer (t/2) x) x
  rw [h, hs']
  exact inner_self_nonneg (𝕜 := ℂ) (x := P.timeTransfer (t/2) x)

/-- Strong continuity first holds on the dense image, because the physical quotient
map is bounded for the original ambient norm. -/
theorem continuous_timeTransfer_q (v : S.positive) :
    Continuous (fun t : ℝ≥0 => P.timeTransfer t (S.q v)) := by
  have h : Continuous (fun t : ℝ≥0 => (P.forward t).restrictPos v) := by
    apply Continuous.subtype_mk
    exact (P.continuous_orbit (v : E)).comp NNReal.continuous_coe
  simp only [timeTransfer, ForwardUnitary.transfer_q]
  change Continuous (S.qL ∘ fun t : ℝ≥0 => (P.forward t).restrictPos v)
  exact S.qL.continuous.comp h

theorem timeTransfer_dist_le (t : ℝ≥0) (x y : S.PhysicalHilbert) :
    dist (P.timeTransfer t x) (P.timeTransfer t y) ≤ dist x y := by
  simpa only [dist_eq_norm, ← map_sub] using (P.forward t).norm_transfer_apply_le (x-y)

/-- Strong continuity on the *entire* completed, separated Hilbert space. -/
theorem continuous_timeTransfer (x : S.PhysicalHilbert) :
    Continuous (fun t : ℝ≥0 => P.timeTransfer t x) := by
  apply Metric.continuous_iff.mpr
  intro t ε hε
  have hε' : 0 < ε / 3 := by positivity
  obtain ⟨v, hv⟩ := (FormDomain.denseRange_quantize S.form).exists_dist_lt x hε'
  have hv' : dist x (S.q v) < ε / 3 := hv
  obtain ⟨δ, hδ, h⟩ := Metric.continuous_iff.mp (P.continuous_timeTransfer_q v) t _ hε'
  refine ⟨δ, hδ, fun s hs => ?_⟩
  have h1 := P.timeTransfer_dist_le s x (S.q v)
  have h2 := P.timeTransfer_dist_le t (S.q v) x
  have h3 := h s hs
  have h4 := dist_triangle (P.timeTransfer s x) (P.timeTransfer s (S.q v))
    (P.timeTransfer t x)
  have h5 := dist_triangle (P.timeTransfer s (S.q v)) (P.timeTransfer t (S.q v))
    (P.timeTransfer t x)
  rw [dist_comm (S.q v) x] at h2
  linarith

/-- OS semigroup theorem: strict separation and completion, positivity, self-adjointness,
contractivity, the semigroup identities, and strong continuity at zero and at all times. -/
theorem semigroup_quantization :
    (∀ x, P.timeTransfer 0 x = x) ∧
    (∀ s t x, P.timeTransfer (s+t) x = P.timeTransfer s (P.timeTransfer t x)) ∧
    (∀ t, (P.timeTransfer t).IsPositive ∧ IsSelfAdjoint (P.timeTransfer t) ∧
      ‖P.timeTransfer t‖ ≤ 1) ∧
    (∀ x, Continuous (fun t : ℝ≥0 => P.timeTransfer t x)) :=
  ⟨P.timeTransfer_zero, P.timeTransfer_add, fun t =>
    ⟨P.timeTransfer_isPositive t, (P.forward t).isSelfAdjoint_transfer,
      (P.forward t).norm_transfer_le_one⟩, P.continuous_timeTransfer⟩

end ReflectionPositiveFlow
end TruthMines.Core.OperatorTheory.OsterwalderSchrader.ReflectionPositiveSpace
