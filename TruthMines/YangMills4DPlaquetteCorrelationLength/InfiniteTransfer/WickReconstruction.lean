module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.WickWords
public import TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer.WickWilsonSamples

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

/-- Identifying the fixed space of the zero-time projection prevents a merely
abstract unitary-boundary statement from concealing which physical states support it. -/
private theorem boundary_support {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {T : H →L[ℂ] H} {B : ℂ → H →L[ℂ] H}
    (hb : IsSupportedHolomorphicSemigroup B) (hk : ∀ x, B 0 x = 0 ↔ T x = 0) :
    fixedSpace (B 0) = T.kerᗮ := by
  let P := B 0
  have h0 : (0 : ℂ) ∈ closedHalf := by
    change (0 : ℝ) ≤ (0 : ℂ).re
    simp
  have hs : P.adjoint = P := by
    simpa only [P,ContinuousLinearMap.star_eq_adjoint,star_zero] using hb.2.2.1 0 h0
  have hp : P = P*P := by simpa only [zero_add] using hb.2.1 0 h0 0 h0
  have hr : P.range = fixedSpace P := by
    ext x
    constructor
    · rintro ⟨v,rfl⟩
      change P (P v) - P v = 0
      exact sub_eq_zero.mpr (congrArg (fun L : H →L[ℂ] H => L v) hp).symm
    · intro hx
      change P x - x = 0 at hx
      exact ⟨x,sub_eq_zero.mp hx⟩
  have he : P.ker = T.ker := by ext x; exact hk x
  have hcl : IsClosed ((fixedSpace P : Submodule ℂ H) : Set H) := (P-1).isClosed_ker
  have hc : (fixedSpace P).topologicalClosure = fixedSpace P := by
    apply SetLike.coe_injective
    exact hcl.closure_eq
  calc
    fixedSpace (B 0) = (fixedSpace P).topologicalClosure := hc.symm
    _ = P.adjoint.range.topologicalClosure := by rw [hs,hr]
    _ = P.kerᗮ := P.orthogonal_ker.symm
    _ = T.kerᗮ := by rw [he]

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
  refine ⟨B,hB.1,hB.2.1,hB.2.2.1,boundary_support hB.1 hB.2.2.1,?_⟩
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
