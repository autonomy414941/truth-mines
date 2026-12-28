module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.HamiltonianSupported
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer.HamiltonianSpecification

/-!
# The global nonnegative Hamiltonian of the physical Wilson transfer at unit spacing

For every actual even-periodic infinite-volume Wilson law the logarithm exists on the
full complement of the transfer kernel, even with continuous spectrum down to zero.
The specified ground state is the existing norm-one gauge-invariant Wilson vacuum.
-/

@[expose] public section

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.LogHamiltonian

/-- The genuine Wilson transfer has a unique supported self-adjoint logarithmic Hamiltonian
with its full resolvent domain. Its zero energy space includes the actual normalized vacuum. -/
theorem wilson_global_log_hamiltonian : WilsonGlobalLogHamiltonian := by
  intro N β μ hμ hβ
  let T := (measureStep hμ).forward.transfer
  let v := localQ hμ (vacuumObservable (SUN N))
  have hT := wilson_transfer_positive hμ hβ
  have hv : T v = v := (transfer_localQ hμ (vacuumObservable (SUN N))).trans
    (congrArg (localQ hμ) forwardObservable_vacuum)
  refine ⟨global_log_hamiltonian T hT (measureStep hμ).forward.norm_transfer_le_one,?_⟩
  have hs : v ∈ T.kerᗮ := by
    intro u hu
    have he : T u = 0 := hu
    calc
      _ = inner ℂ u (T v) := congrArg (inner ℂ u) hv.symm
      _ = inner ℂ (T u) v := (hT.inner_left_eq_inner_right u v).symm
      _ = 0 := by rw [he]; simp
  exact ⟨⟨v,hs⟩,rfl,localQ_vacuum_norm hμ,hv⟩

end TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer
