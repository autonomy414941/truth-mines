module

public import TruthMines.Results.FiveBody.Occupation
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap

/-!
# Symplectic Euler steps as two volume-preserving translations

Each fixed time approximation preserves volume even when the force
is merely measurable and has been assigned arbitrary values at collisions.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped Topology

namespace Splitting

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def drift (h : ℝ) (x : E × E) := (h • x.2 + x.1,x.2)
def kick (F : E → E) (h : ℝ) (x : E × E) := (x.1,h • F x.1 + x.2)
def step (F : E → E) (h : ℝ) := kick F h ∘ drift h
def approx (F : E → E) (n : ℕ) (x : (E × E) × ℝ) := (step F (x.2/n))^[n] x.1

variable [MeasureSpace E] [BorelSpace E] [SecondCountableTopology E]
  [SFinite (volume : Measure E)] [Measure.IsAddLeftInvariant (volume : Measure E)]

omit [NormedSpace ℝ E] in
lemma shear {g : E → E} (hg : Measurable g) :
    MeasurePreserving (fun z : E × E => (z.1,g z.1 + z.2)) :=
  (MeasurePreserving.id volume).skew_product (g := fun a b => g a + b)
    ((hg.comp measurable_fst).add measurable_snd)
    (Eventually.of_forall fun x => map_add_left_eq_self volume (g x))

lemma drift_preserving (h : ℝ) : MeasurePreserving (drift (E := E) h) := by
  have he : MeasurePreserving (Prod.swap : E × E → E × E) := Measure.measurePreserving_swap
  exact he.comp ((shear (g := fun x : E => h • x) (measurable_const.smul measurable_id)).comp he)

lemma step_preserving {F : E → E} (hF : Measurable F) (h : ℝ) :
    MeasurePreserving (step F h) :=
  (shear (g := fun x => h • F x) (measurable_const.smul hF)).comp (drift_preserving h)

lemma approx_preserving {F : E → E} (hF : Measurable F) (n : ℕ) (t : ℝ) :
    MeasurePreserving (fun x => approx F n (x,t)) :=
  (step_preserving hF (t/n)).iterate n

omit [SFinite (volume : Measure E)] [Measure.IsAddLeftInvariant (volume : Measure E)] in
lemma approx_measurable {F : E → E} (hF : Measurable F) (n : ℕ) :
    Measurable (approx F n) := by
  suffices ∀ k : ℕ, Measurable (fun x : (E × E) × ℝ => (step F (x.2/n))^[k] x.1) from this n
  intro k
  induction k with
  | zero => exact measurable_fst
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    have hh : Measurable (fun x : (E × E) × ℝ => x.2/(n : ℝ)) :=
      measurable_snd.div_const _
    have hq := (hh.smul ih.snd).add ih.fst
    exact hq.prodMk ((hh.smul (hF.comp hq)).add ih.snd)

end Splitting
end TruthMines.FiveBody
