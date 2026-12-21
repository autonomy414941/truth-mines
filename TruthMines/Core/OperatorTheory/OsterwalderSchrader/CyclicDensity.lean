module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.CyclicModel
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Density of the time powers in the scalar interval model

The coordinate is real-valued inside ℂ. Its powers span its star algebra; Stone–Weierstrass
followed by density of continuous functions gives all of L² of any finite interval measure.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.CyclicSpectrum

open MeasureTheory
open scoped Pointwise

private theorem star_complexTime : star complexTime = complexTime := by
  ext x
  exact Complex.conj_ofReal _

private theorem complexTime_separates :
    (StarAlgebra.adjoin ℂ ({complexTime} : Set C(unitInterval, ℂ))).SeparatesPoints := by
  intro x y hxy
  refine ⟨complexTime, ⟨complexTime, StarAlgebra.subset_adjoin ℂ _ (Set.mem_singleton _), rfl⟩, ?_⟩
  exact fun h => hxy (Subtype.ext (Complex.ofReal_injective h))

/-- Time-coordinate polynomials are uniformly dense among complex continuous tests. -/
theorem continuous_timePowers_dense :
    DenseRange (Finsupp.linearCombination ℂ fun n : ℕ => complexTime ^ n) := by
  let A := StarAlgebra.adjoin ℂ ({complexTime} : Set C(unitInterval, ℂ))
  have hA : A.topologicalClosure = ⊤ :=
    ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A complexTime_separates
  have hspan : A.toSubalgebra.toSubmodule =
      Submodule.span ℂ (Set.range fun n : ℕ => complexTime ^ n) := by
    rw [show A = StarAlgebra.adjoin ℂ {complexTime} from rfl, StarAlgebra.adjoin_eq_span]
    rw [Set.star_singleton, star_complexTime, Set.union_self, ← Submonoid.powers_eq_closure,
      Submonoid.coe_powers]
  rw [DenseRange, ← LinearMap.coe_range, Finsupp.range_linearCombination, ← hspan]
  change Dense (A : Set C(unitInterval, ℂ))
  rw [dense_iff_closure_eq]
  exact congrArg (fun B : StarSubalgebra ℂ C(unitInterval, ℂ) => (B : Set C(unitInterval, ℂ))) hA

/-- All scalar L²-vectors can be approximated by finite complex combinations of the time powers. -/
theorem lp_timePowers_dense (ν : Measure unitInterval) [IsFiniteMeasure ν] :
    DenseRange (Finsupp.linearCombination ℂ
      fun n : ℕ => ContinuousMap.toLp 2 ν ℂ (complexTime ^ n)) := by
  let L : C(unitInterval, ℂ) →L[ℂ] Lp ℂ 2 ν := ContinuousMap.toLp 2 ν ℂ
  have hd : DenseRange L := ContinuousMap.toLp_denseRange ℂ ν ℂ (by norm_num : (2 : ENNReal) ≠ ⊤)
  have he := hd.comp continuous_timePowers_dense L.continuous
  change DenseRange (Finsupp.linearCombination ℂ
    (L.toLinearMap ∘ (fun n : ℕ => complexTime ^ n)))
  rw [Finsupp.linearCombination_linear_comp]
  exact he

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.CyclicSpectrum
