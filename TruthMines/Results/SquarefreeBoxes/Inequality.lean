module

public import TruthMines.Results.SquarefreeBoxes.Evaluation
public import TruthMines.Core.NumberTheory.Vojta.Unbounded.Switch.RationalJacobianBound

/-!
# A uniform inequality for triangular charts on integer boxes

The chart may be selected separately at every place. The exceptional
polynomial depends only on the family of charts.
-/

@[expose] public section

open Filter TruthMines.Core.NumberTheory.Vojta.Geometry
  TruthMines.Core.NumberTheory.Vojta.Unbounded TruthMines.Core.NumberTheory.Arith
  TruthMines.Core.NumberTheory.Transcendence.Fields

noncomputable section
namespace SquarefreeBoxes

variable {σ ι A : Type} [Fintype σ] [Fintype ι] [Fintype A] [Nonempty A]

def Regular (q : A → ι → Poly σ) (z : σ ⊕ ι → ℚ) : Prop :=
  (∀ a j, chart (q a) z j ≠ 0) ∧ ∀ a, jac (q a) z ≠ 0

def charge (q : ι → Poly σ) (z : σ ⊕ ι → ℚ) (v : Place ℚ) : ℝ :=
  v.weight * (Real.log (v.abv (jac q z)) - ArithmeticJacobian.penalty v (chart q z))

def Estimate (q : A → ι → Poly σ) (H : ℝ) (x : σ ⊕ ι → ℕ) : Prop :=
  Regular q (point x) → ∀ sel : Place ℚ → A,
    (∑ᶠ v, charge (q (sel v)) (point x) v) ≤ Real.log H

theorem generic_estimate (q : A → ι → Poly σ) : Generic (Estimate q) := by
  classical
  refine generic_of_limits ?_
  intro κ u H x ht hx ha
  by_cases hv : ∀ᶠ i in u, Regular q (point (x i))
  swap
  · have hh : ∀ᶠ i in u, ¬ Regular q (point (x i)) :=
      Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp hv)
    exact hh.mono (fun _ hi he => (hi he).elim)
  let E := IntermediateField.adjoin ℚ (Set.range (coord u x))
  have : Countable E := countable_field ha
  let z : σ ⊕ ι → E := fun j =>
    ⟨coord u x j, IntermediateField.subset_adjoin _ _ (Set.mem_range_self j)⟩
  let φ : E →+* Limit u := E.val.toRingHom
  have hz : AlgebraicIndependent ℚ z := AlgebraicIndependent.of_comp E.val ha
  have hg : IntermediateField.adjoin ℚ (Set.range z) = ⊤ := generate _
  have hb : IsTranscendenceBasis ℚ z := by
    refine IntermediateField.tb_iff.mpr ⟨hz, ?_⟩
    rw [hg]
    exact top_unique (IntermediateField.le_acl _)
  have he (a : A) (j : σ ⊕ ι) :
      up u (fun i => chart (q a) (point (x i)) j) = φ (chart (q a) z j) := by
    rw [up_chart, map_chart]
    rfl
  have hj (a : A) : up u (fun i => jac (q a) (point (x i))) = φ (jac (q a) z) := by
    rw [up_jac, map_jac]
    rfl
  have hf0 (a : A) (j : σ ⊕ ι) : chart (q a) z j ≠ 0 := by
    intro hh
    have hne := Ultrafield.mk_ne_zero.mpr (hv.mono (fun _ h => h.1 a j))
    exact hne ((he a j).trans (by rw [hh, map_zero]))
  have hj0 (a : A) : jac (q a) z ≠ 0 := by
    intro hh
    have hne := Ultrafield.mk_ne_zero.mpr (hv.mono (fun _ h => h.2 a))
    exact hne ((hj a).trans (by rw [hh, map_zero]))
  have hlog := Real.tendsto_log_atTop.comp ht
  have hc : NegligibleFieldCost u (Real.log ∘ H) (fun _ => ℚ) :=
    ⟨fun _ => 1, fun _ => zero_lt_one, fun _ => hlog.eventually (eventually_ge_atTop _)⟩
  have h := rationalJacobianBound_of_jointRadical LinearForms.jointRadicalBound
    hlog hc φ (cheap_coord ht hx) z hz hg (kaehlerBasis hb)
    (fun a => chart (q a) z) hf0 (fun a => jac (q a) z)
    (fun a => jac_eq_det (q a) z hb) hj0 zero_lt_one
  have he' := eventually_all.mpr fun a => eventually_all.mpr fun j =>
    Ultrafield.mk_eq_iff.mp (he a j)
  have hj' := eventually_all.mpr fun a => Ultrafield.mk_eq_iff.mp (hj a)
  filter_upwards [h, he', hj'] with i hi hi' hi'' _ sel
  specialize hi sel
  simp only [one_mul, Function.comp_apply] at hi
  simp only [charge, hi'', show ∀ a,
      chart (q a) (point (x i)) = fun j => (φ (chart (q a) z j)).rep i from
        fun a => funext (hi' a)]
  exact hi

end SquarefreeBoxes
