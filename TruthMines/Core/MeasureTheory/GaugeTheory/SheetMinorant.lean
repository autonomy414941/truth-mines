module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SheetInsertions

/-!
# Largest common part for local sheet switches

Here the group acts independently at every *occurrence* of a factor.
The minimum can be used even with hard zeros. Measurability suffices.
Integrability of each term then follows from integrability of the two
whole partition functions.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.SheetSwitch

open _root_.MeasureTheory

variable {X I J U : Type*}

section

variable [Fintype U] [DecidableEq U] (w : (U → X) → ℝ)

def common (z : U → X × X) :=
  Finset.univ.inf' Finset.univ_nonempty fun s => pair w (change s z)

theorem common_le (s : U → Bool) (z : U → X × X) :
    common w z ≤ pair w (change s z) :=
  Finset.inf'_le _ (Finset.mem_univ s)

theorem common_le_change (s : U → Bool) (z : U → X × X) :
    common w z ≤ common w (change s z) := by
  apply Finset.le_inf' _ _
  intro t _
  rw [compose]
  exact common_le _ _ _

theorem common_change (s : U → Bool) (z : U → X × X) :
    common w (change s z) = common w z := by
  have h := common_le_change w s (change s z)
  rw [compose] at h
  simp only [Bool.xor_self] at h
  exact le_antisymm h (common_le_change _ _ _)

def Split.largest (hw : ∀ y, 0 ≤ w y) : Split X U where
  w := w
  m := common w
  lo := fun _ => Finset.le_inf' _ _ fun _ _ => mul_nonneg (hw _) (hw _)
  hi := common_le w (fun _ => false)
  inv := common_change w

theorem Split.maximal (D : Split X U) (z : U → X × X) :
    D.m z ≤ common D.w z := by
  apply Finset.le_inf' _ _
  intro s _
  exact (D.inv s z).ge.trans (D.hi _)

variable [MeasurableSpace X]

omit [Fintype U] [DecidableEq U] in
theorem measurable_pair (hw : Measurable w) : Measurable (pair w) := by
  apply Measurable.mul
  · exact hw.comp (Measurable.of_eval fun u => (measurable_pi_apply (X := fun _ : U => X × X) u).fst)
  · exact hw.comp (Measurable.of_eval fun u => (measurable_pi_apply (X := fun _ : U => X × X) u).snd)

omit [Fintype U] [DecidableEq U] in
theorem measurable_change (s : U → Bool) : Measurable (change (X := X) s) := by
  have h := (relabel (X := X) s).measurable
  simpa only [show (relabel (X := X) s : _ → _) = change s from funext (relabel_eq _)] using h

theorem measurable_common (hw : Measurable w) : Measurable (common w) := by
  apply measurable_of_Ioi
  intro y
  have h : common w ⁻¹' Set.Ioi y =
      ⋂ s : U → Bool, (fun z => pair w (change s z)) ⁻¹' Set.Ioi y := by
    ext
    simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_iInter, common, Finset.lt_inf'_iff,
      Finset.mem_univ, forall_true_left]
  rw [h]
  exact MeasurableSet.iInter fun s =>
    (measurable_pair w hw |>.comp (measurable_change s)) measurableSet_Ioi

end

namespace System

variable [MeasurableSpace X] {E : J → Type*} (A : System X I J E)
  [Fintype J] [DecidableEq J]

omit [MeasurableSpace X] in
theorem term_le (b : Bool) (S : Finset J) (x : I → X × X) :
    A.term b S x ≤ A.total b x := by
  rw [A.expansion]
  exact Finset.single_le_sum (fun T _ => A.term_nonneg b T x) (Finset.mem_univ S)

theorem term_measurable (hw : ∀ j, Measurable (A.part j).w)
    (hm : ∀ j, Measurable (A.part j).m) (b : Bool) (S : Finset J) :
    Measurable (A.term b S) := by
  have he (j : J) : Measurable (fun x : I → X × X => x ∘ A.atSite j) :=
    Measurable.of_eval fun u => measurable_pi_apply (A.atSite j u)
  have hf (j : J) : Measurable (A.free j) := (hm j).comp (he j)
  have ha (j : J) : Measurable (A.active b j) :=
    ((measurable_pair _ (hw j)).comp ((measurable_change _).comp (he j))).sub (hf j)
  exact (Finset.measurable_fun_prod _ fun j _ => ha j).mul
    (Finset.measurable_fun_prod _ fun j _ => hf j)

theorem term_integrable {ν : Measure (I → X × X)} (hw : ∀ j, Measurable (A.part j).w)
    (hm : ∀ j, Measurable (A.part j).m) (b : Bool) (hi : Integrable (A.total b) ν)
    (S : Finset J) : Integrable (A.term b S) ν :=
  hi.mono_nonneg (A.term_measurable hw hm b S).aestronglyMeasurable
    (Filter.Eventually.of_forall (A.term_nonneg b S))
    (Filter.Eventually.of_forall (A.term_le b S))

end System

end TruthMines.Core.MeasureTheory.GaugeTheory.SheetSwitch
