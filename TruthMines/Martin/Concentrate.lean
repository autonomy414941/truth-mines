module

public import TruthMines.Martin.Smooth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # A nearly invariant singular joining must concentrate on the diagonal -/

@[expose] public noncomputable section

open scoped Classical ENNReal NNReal
open Set Filter Topology MeasureTheory
namespace TruthMines.Martin


variable {π : Measure Pair} [IsProbabilityMeasure π] {δ : ℝ} {i j k : Row}

theorem measurable_step (i j : Row) (d : Params) : Measurable (both (update i j d)) :=
  measurable_pair_update i j (measurable_const (a:=d)) measurable_id

omit [IsProbabilityMeasure π] in
theorem map_close_le {A : Type} [MeasurableSpace A] {μ : Measure A} {f : A → A}
    (hm : Measurable f) (h : Close (μ.map f) μ δ) {E : Set A} (he : MeasurableSet E) :
    μ.real (f ⁻¹' E) ≤ μ.real E + δ := by
  have hh := (abs_le.mp (h E he)).2
  rw [Measure.real,Measure.map_apply hm he] at hh
  exact sub_le_iff_le_add'.mp hh

theorem Stable.randomize_close (h : Stable π δ) (hd : Distinct i j k) (t : Dice) :
    Close (π.map (randomize i j k t)) π (6 * cost δ) := by
  have hu := close_comp (measurable_step j k t.2.1) (measurable_step i k t.1)
    (h.update hd.2.2 t.1) (h.update hd.2.1 t.2.1)
  have he := close_comp (measurable_step k i t.2.2)
    ((measurable_step j k t.2.1).comp (measurable_step i k t.1)) hu
    (h.update hd.2.2.symm t.2.2)
  rw [show 6*cost δ = cost δ + cost δ + (cost δ+cost δ) + (cost δ+cost δ) by ring]
  exact he

theorem Stable.row_bound (h : Stable π δ) (hd : Distinct i j k)
    {E : Set Pair} (hm : MeasurableSet E) (hp : independent E = 0) (he : π Eᶜ = 0) :
    π.real {w | w.1 k ≠ w.2 k} ≤ 6 * cost δ := by
  let P (t : Dice) (w : Pair) := w.1 k ≠ w.2 k → randomize i j k t w ∉ E
  have h₁ : MeasurableSet {z : Dice × Pair | P z.1 z.2} := by
    have hu : MeasurableSet {z : Dice × Pair | z.2.1 k ≠ z.2.2 k} :=
      (measurableSet_eq_fun ((measurable_pi_apply k).comp measurable_snd.fst)
        ((measurable_pi_apply k).comp measurable_snd.snd)).compl
    exact hu.imp ((measurable_randomize i j k) hm).compl
  have h₂ : ∀ᵐ w ∂π, ∀ᵐ t ∂rolls, P t w := by
    refine Eventually.of_forall fun w => ?_
    by_cases hw : w.1 k = w.2 k
    · exact Eventually.of_forall fun _ h => False.elim (h hw)
    · exact (smooth hd hw hm hp).mono fun _ ht _ => ht
  obtain ⟨t,ht⟩ := ((Measure.ae_ae_comm (p:=P) h₁).mpr h₂).exists
  have ha : {w : Pair | w.1 k ≠ w.2 k} ≤ᵐ[π] randomize i j k t ⁻¹' Eᶜ := ht
  have hh := map_close_le (Measurable.of_uncurry_left (measurable_randomize i j k))
    (h.randomize_close hd t) hm.compl
  refine (ENNReal.toReal_mono (measure_ne_top π _) (measure_mono_ae ha)).trans ?_
  simpa only [Measure.real, he, ENNReal.toReal_zero,zero_add] using hh

theorem Stable.diagonal (h : Stable π δ) {E : Set Pair} (hm : MeasurableSet E)
    (hp : independent E = 0) (he : π Eᶜ = 0) :
    π.real {w | w.1 ≠ w.2} ≤ 18*cost δ := by
  let D (k : Row) := {w : Pair | w.1 k ≠ w.2 k}
  have hh : {w : Pair | w.1 ≠ w.2} ⊆ ⋃ k, D k := fun w hw =>
    mem_iUnion.mpr (Function.ne_iff.mp hw)
  refine (measureReal_mono hh).trans ((measureReal_iUnion_fintype_le _).trans ?_)
  have hd : ∀ k : Row, ∃ i j, Distinct i j k := by unfold Distinct; decide
  calc
    _ ≤ ∑ _ : Row, 6*cost δ := by
      apply Finset.sum_le_sum
      intro k _
      obtain ⟨i,j,hij⟩ := hd k
      exact h.row_bound hij hm hp he
    _ = _ := by simp [Row]; ring

end TruthMines.Martin
