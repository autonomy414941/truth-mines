module

public import TruthMines.Results.FiveBody.Shell

/-!
# Measurability of instantaneous tests

The definitions at collisions and at a vanishing tube axis use the
totalized inverse. All tests are Borel on the full phase space.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

namespace PhaseChange
open Real

@[fun_prop]
lemma meas_spin {α : Type*} [MeasurableSpace α] {x y : α → Space}
    (hx : Measurable x) (hy : Measurable y) :
    Measurable fun a => spin (x a) (y a) :=
  continuous_spin.measurable.comp (hx.prodMk hy)

@[fun_prop]
lemma meas_axis (m : Masses) (e : Arrangement) (i : Fin 3) :
    Measurable (axis m e i) := by
  let l := (exterior (firstOuter m .triple e) (lastOuter m .triple e) e).symm
  have he : Measurable l := l.toContinuousLinearEquiv.continuous.measurable
  change Measurable fun o => l (0,o) i - l (0,o) 0
  fun_prop

variable {ι : Type*} [Fintype ι] {M : ι → ℝ} (hm : ∀ i, 0 < M i)
    (p : Fin 5 ≃ ι) (e : Arrangement)

set_option synthInstance.maxSize 4096

@[fun_prop]
lemma meas_jacobi (h : Grouping) : Measurable (jacobi hm p h e) :=
  (jacobi hm p h e).toContinuousLinearEquiv.continuous.measurable

lemma meas_weight (v : ℝ) (j : Test) : Measurable (weight hm p e v j) := by
  cases j <;> unfold weight <;> fun_prop

lemma meas_base : Measurable (fun z : FullPhase ι => totalEnergy M z.1 z.2) ∧
    Measurable (fun z : FullPhase ι => totalSpin M z.1 z.2) := by
  unfold totalEnergy kinetic potential newton totalSpin
  constructor <;> fun_prop

lemma meas_detail (m : Masses) (s : Shell) (F v : ℝ) (j : Test) :
    MeasurableSet {z : Phase | detail m e s F v z.1 z.2.1.1 z.2.1.2 z.2.2.1 z.2.2.2 j} := by
  apply measurableSet_setOfPred.mpr
  cases j <;> simp only [detail,aimed,NormedSpace.normalize,← norm_pos_iff] <;> fun_prop

lemma meas_cell (s : Shell) (F v : ℝ) (j : Test) :
    MeasurableSet (cell hm p e s F v j) := by
  obtain ⟨he,hg⟩ := meas_base (M := M)
  let d := jacobi hm p j.group e
  have hd : Measurable d := meas_jacobi hm p e _
  refine MeasurableSet.inter (measurableSet_le hd.fst.norm measurable_const) ?_
  refine MeasurableSet.inter ?_ ((meas_detail e (labelMasses M hm p) s F v j).preimage hd.snd)
  apply measurableSet_setOfPred.mpr
  unfold spinTerm
  fun_prop

end PhaseChange
end TruthMines.FiveBody
