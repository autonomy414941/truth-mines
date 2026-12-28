module

public import TruthMines.Core.MeasureTheory.GaugeTheory.LocalWilson.StrictTransfer
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer.LocalResampling
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer.Hamiltonian

/-!
# No transfer-zero atom on an infinite Wilson lattice at positive coupling

This is the fixed-spacing strict-positivity theorem of Fredenhagen (1985)
for even-time periodic Wilson limits. The conclusion is on the original OS
completion. No uniform positive spectral lower bound is asserted.
-/

@[expose] public section

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer

open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.MeasureTheory.GaugeTheory.LocalWilson
open MeasureTheory Filter
open scoped Matrix Topology

variable {N : ℕ}

open TruthMines.Core.OperatorTheory.OsterwalderSchrader.LogHamiltonian

variable [NeZero N] {β : ℝ} {μ : ProbabilityMeasure (InfiniteGaugeConfig N)}

/-- Injectivity at positive coupling on all states, at fixed lattice spacing.
In particular this holds for every even-time periodic SU(2) Wilson limit. -/
theorem wilson_limit_transfer_injective (hβ : 0 < β) (hμ : IsEvenTimePeriodicLimit N β μ) :
    Function.Injective (measureStep hμ).forward.transfer :=
  LocalWilson.transfer_injective (localQ hμ) (localQ_inner hμ) hβ (denseRange_localQ hμ)
    (measureStep hμ).forward.transfer (measureStep hμ).forward.isSelfAdjoint_transfer
    (transfer_localQ hμ) (fun e => Incident.weight e.upper β) (fun e => Incident.rest e β)
    (fun e => Incident.weight_ne e.upper β) (fun e => Incident.gauge_weight e.upper β)
    (fun e => Incident.rest_ne e β) (fun e => Incident.rest_window e β)
    (fun e => Incident.weight_split e β) (fun e => Incident.limit_rotate e.upper hμ)

private theorem strict_of_injective {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (hp : T.IsPositive) (hn : ‖T‖ ≤ 1) (hi : Function.Injective T)
    {v : H} (hv : v ≠ 0) : 0 < (inner ℂ v (T v)).re := by
  have ht : T v ≠ 0 := fun h => hv (hi (h.trans (map_zero T).symm))
  have hpos : 0 ≤ (inner ℂ (v - T v) (T (v - T v))).re := hp.re_inner_nonneg_right _
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right,
    ← hp.inner_left_eq_inner_right v (T v)] at hpos
  have hsq : (inner ℂ (T v) (T v)).re = ‖T v‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  have hub : (inner ℂ (T v) (T (T v))).re ≤ ‖T v‖ ^ 2 := by
    refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    rw [sq]
    exact mul_le_mul_of_nonneg_left ((T.le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hn)) (norm_nonneg _)
  simp only [Complex.sub_re, hsq] at hpos
  linarith [sq_pos_of_pos (norm_pos_iff.mpr ht)]

/-- Every nonzero physical vector has a strictly positive one-step form. -/
theorem wilson_limit_transfer_strict (hβ : 0 < β) (hμ : IsEvenTimePeriodicLimit N β μ)
    {v : (measureData hμ).space.PhysicalHilbert} (hv : v ≠ 0) :
    0 < (inner ℂ v ((measureStep hμ).forward.transfer v)).re :=
  strict_of_injective _ (wilson_transfer_positive hμ hβ.le)
    (measureStep hμ).forward.norm_transfer_le_one (wilson_limit_transfer_injective hβ hμ) hv

/-- The support used by the global self-adjoint logarithm is the entire
physical space. This does not assert boundedness of the logarithm. -/
theorem wilson_full_log_hamiltonian (hβ : 0 < β) (hμ : IsEvenTimePeriodicLimit N β μ) :
    let T := (measureStep hμ).forward.transfer
    T.ker = ⊥ ∧ T.kerᗮ = ⊤ ∧
      HasGlobalLogHamiltonian T (wilson_transfer_positive hμ hβ.le)
        (measureStep hμ).forward.norm_transfer_le_one := by
  let T := (measureStep hμ).forward.transfer
  have hk : T.ker = ⊥ := LinearMap.ker_eq_bot.mpr (wilson_limit_transfer_injective hβ hμ)
  exact ⟨hk, by rw [hk, Submodule.bot_orthogonal_eq_top], (wilson_global_log_hamiltonian hμ hβ.le).1⟩

end TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer
