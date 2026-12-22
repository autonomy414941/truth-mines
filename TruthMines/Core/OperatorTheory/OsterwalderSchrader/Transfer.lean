module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Reflection

/-!
# The Osterwalder–Schrader transfer operator

The only positivity hypothesis is the original reflection form. Boundedness and
self-adjointness of the transferred operator are derived, not built into the data.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.ReflectionPositiveSpace

open UniformSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable (S : ReflectionPositiveSpace E)

/-- The reflection seminorm is dominated by the original norm. -/
theorem physical_norm_le (x : FormDomain S.form) :
    ‖x‖ ≤ ‖((show S.positive from x) : E)‖ := by
  let v : E := (show S.positive from x)
  have hsq : ‖x‖ ^ 2 = (inner ℂ (S.reflection v) v).re :=
    (inner_self_eq_norm_sq (𝕜 := ℂ) x).symm
  have h : (inner ℂ (S.reflection v) v).re ≤ ‖v‖ * ‖v‖ := by
    calc
      _ ≤ ‖inner ℂ (S.reflection v) v‖ := Complex.re_le_norm _
      _ ≤ ‖S.reflection v‖ * ‖v‖ := norm_inner_le_norm _ _
      _ = _ := by rw [S.reflection.norm_map]
  change ‖x‖ ≤ ‖v‖
  nlinarith [norm_nonneg x, norm_nonneg v]

/-- The projection from the *ambient* positive subspace is a continuous contraction. -/
def qL : S.positive →L[ℂ] S.PhysicalHilbert :=
  S.q.mkContinuous 1 fun x => by
    rw [one_mul]
    calc
      ‖S.q x‖ = ‖(show FormDomain S.form from x)‖ :=
        Completion.norm_coe (E := FormDomain S.form) x
      _ ≤ ‖x‖ := S.physical_norm_le x

namespace ForwardUnitary

variable {S} (U : S.ForwardUnitary)

/-- The algebraic restriction on the carrier with its physical seminorm. -/
abbrev onDomain : FormDomain S.form →ₗ[ℂ] FormDomain S.form := U.restrictPos

/-- Reflection covariance makes the unbounded algebraic restriction symmetric. -/
theorem onDomain_symmetric : U.onDomain.IsSymmetric := by
  intro x y
  let v : E := (show S.positive from x)
  let w : E := (show S.positive from y)
  change inner ℂ (S.reflection (U.unitary v)) w = inner ℂ (S.reflection v) (U.unitary w)
  rw [U.reflected]
  simpa only [U.unitary.apply_symm_apply] using
    (U.unitary.inner_map_map (U.unitary.symm (S.reflection v)) w).symm

/-- Ambient unitarity bounds every forward orbit, yielding physical contraction. -/
theorem onDomain_contracts (x : FormDomain S.form) : ‖U.onDomain x‖ ≤ ‖x‖ := by
  apply norm_apply_le_of_symmetric_bounded_orbits U.onDomain U.onDomain_symmetric _ x
  intro y
  let ambient (z : FormDomain S.form) : E := (show S.positive from z)
  refine ⟨‖ambient y‖, fun n => (S.physical_norm_le _).trans ?_⟩
  change ‖ambient (U.onDomain^[n] y)‖ ≤ ‖ambient y‖
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change ‖U.unitary (ambient (U.onDomain^[n] y))‖ ≤ _
    rwa [U.unitary.norm_map]

/-- Bounded positive-time restriction, now for the physical seminorm. -/
def boundedRestriction : FormDomain S.form →L[ℂ] FormDomain S.form :=
  U.onDomain.mkContinuous 1 fun x => by simpa only [one_mul] using U.onDomain_contracts x

/-- The OS transfer on the full physical Hilbert space. -/
def transfer : S.PhysicalHilbert →L[ℂ] S.PhysicalHilbert := U.boundedRestriction.completion

@[simp] theorem transfer_q (x : S.positive) :
    U.transfer (S.q x) = S.q (U.restrictPos x) :=
  ContinuousLinearMap.completion_apply_coe U.boundedRestriction (show FormDomain S.form from x)

theorem norm_transfer_apply_le (x : S.PhysicalHilbert) : ‖U.transfer x‖ ≤ ‖x‖ := by
  induction x using Completion.induction_on with
  | hp => exact isClosed_le U.transfer.continuous.norm continuous_norm
  | ih x =>
    change ‖U.boundedRestriction.completion (x : Completion (FormDomain S.form))‖ ≤ _
    rw [ContinuousLinearMap.completion_apply_coe, Completion.norm_coe, Completion.norm_coe]
    exact U.onDomain_contracts x

theorem norm_transfer_le_one : ‖U.transfer‖ ≤ 1 := by
  apply U.transfer.opNorm_le_bound zero_le_one
  intro x
  simpa only [one_mul] using U.norm_transfer_apply_le x

theorem isSelfAdjoint_transfer : IsSelfAdjoint U.transfer := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro x y
  induction x, y using Completion.induction_on₂ with
  | hp => apply isClosed_eq <;> fun_prop
  | ih x y =>
    change inner ℂ (U.boundedRestriction.completion (x : Completion (FormDomain S.form))) _ =
      inner ℂ _ (U.boundedRestriction.completion (y : Completion (FormDomain S.form)))
    simp only [ContinuousLinearMap.completion_apply_coe, Completion.inner_coe]
    exact U.onDomain_symmetric x y

/-- Neeb–Ólafsson, Lemma 2.2 and Example 2.3: existence and uniqueness on the completed Hilbert
space, even when the original physical form has a nontrivial radical. -/
theorem quantization : U.Quantization := by
  refine ⟨U.transfer, ⟨U.transfer_q, U.isSelfAdjoint_transfer, U.norm_transfer_le_one⟩, ?_⟩
  intro T hT
  apply ContinuousLinearMap.ext
  intro x
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq T.continuous U.transfer.continuous
  | ih v =>
    exact (hT.1 (show S.positive from v)).trans (U.transfer_q _).symm

end ForwardUnitary
end TruthMines.Core.OperatorTheory.OsterwalderSchrader.ReflectionPositiveSpace
