module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.WickWords
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer.WickWilsonSamples

/-! # Bounded holomorphic reconstruction from the true ordered Wilson correlations

The positive integer data are taken from the original infinite-volume law. No
hypothesis on a putative analytic continuation or cyclicity of the vacuum is used.
-/

@[expose] public section

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.ComplexTime
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick
open scoped BigOperators

/-- At every nonnegative coupling, all positive-gap Schwinger coefficients of
spatial time-zero Wilson fields determine their unique bounded holomorphic ordered
correlations. Their continuous imaginary-time boundary is the unitary evolution
on transfer support. The uniform estimate is the product of the original field
norms, and holds also on the boundary. -/
theorem wilson_ordered_wick_reconstruction : WilsonOrderedWickReconstruction := by
  intro N β μ hμ hβ
  let T := (measureStep hμ).forward.transfer
  let Ω := localQ hμ (vacuumObservable (SUN N))
  have ex := ordered_wick_calculus T (wilson_transfer_positive hμ hβ)
    (measureStep hμ).forward.norm_transfer_le_one
  refine Exists.elim ex ?_
  intro B hB
  refine ⟨B,hB.1,hB.2.1,hB.2.2.1,(boundary_orthogonal_projection hB.1 hB.2.2.1).1,?_⟩
  intro n f hf hf0
  refine Exists.elim (wilson_integer_insertion_fields hμ n f hf hf0) ?_
  intro A hA
  let F := fun z => inner ℂ Ω (wordVector (fun t => B t) Ω n A z)
  let c := fun d : Fin n → ℕ => ∫ u,
    ∏ i, f i (translate (∑ j ∈ Finset.Iic i, ((d j+1:ℕ):ℤ)) u) ∂(μ : Measure _)
  have hw := hB.2.2.2 n A Ω
  have hi' : IsInterpolation c F :=
    ⟨hw.1.1,hw.1.2.1,fun d => (hw.1.2.2 d).trans (hA.2.2 d)⟩
  refine ⟨A,hA.1,hi',hw.2.1,?_,fun _ hG => interpolations_eqOn hG hi'⟩
  intro z hz
  have hpos : (∏ i, ‖A i‖₊) ≤ ∏ i, ‖f i‖₊ :=
    Finset.prod_le_prod (fun i _ => show ‖A i‖₊ ≤ ‖f i‖₊ from hA.2.1 i)
  have hp : (∏ i, ‖A i‖) ≤ ∏ i, ‖f i‖ := by
    simpa only [NNReal.coe_prod,coe_nnnorm] using (NNReal.coe_le_coe.mpr hpos)
  have hv : ‖Ω‖ = 1 := localQ_vacuum_norm hμ
  exact (by simpa only [hv,one_pow,one_mul] using hw.2.2.1 z hz : ‖F z‖ ≤ ∏ i, ‖A i‖).trans hp

end TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer
