/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.RadialShift

/-!
# Jacobian on the four free unipotent coordinates

The additive variables have unit lattice volume. Multiplication
by πʳ contributes qʳ to the pushforward of each measure.
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory Finset

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

open scoped Classical
open scoped ENNReal
open Geometry

namespace Fourier

variable (a : B → ℤ) (r : ℤ)

@[expose] public def change (z : Free v) : Free v :=
  (fun i => power v (a i) * z.1 i,power v r * z.2)

public lemma free_sigma : SigmaFinite (freeMeasure v) := by
  unfold freeMeasure tensorHaar
  infer_instance

public lemma free_add (z : Free v) :
    MeasurePreserving (fun w => w + z) (freeMeasure v) (freeMeasure v) := by
  unfold freeMeasure tensorHaar
  exact measurePreserving_add_right _ _

private lemma scale_one (e : ℤ) :
    MeasurePreserving (fun z => power v e * z) (unitAdditiveHaar v)
      (Q v e • unitAdditiveHaar v) := by
  refine ⟨measurable_const_mul _,?_⟩
  rw [power,unitAdditiveHaar_map_mul,moduleCharacter_uniformizer_zpow,zpow_neg,inv_inv]
  rfl

public lemma Q_sum (u : B → ℤ) : (∏ i, Q v (u i)) = Q v (∑ i, u i) := by
  rw [Fin.prod_univ_three,Fin.sum_univ_three,← Q_add,← Q_add]

private lemma scale_three :
    MeasurePreserving (fun z : Triple v => fun i => power v (a i) * z i) (tensorHaar v)
      (Q v (∑ i, a i) • tensorHaar v) := by
  let p (i : B) (z : LocalField v) := power v (a i) * z
  have hp (i) := scale_one v (a i)
  have hs (i) : SigmaFinite (Q v (a i) • unitAdditiveHaar v) := by
    rw [← ENNReal.coe_toNNReal (show Q v (a i) ≠ ⊤ from ENNReal.ofReal_ne_top)]
    exact inferInstanceAs (SigmaFinite ((Q v (a i)).toNNReal • unitAdditiveHaar v))
  have ht (i) : SigmaFinite ((unitAdditiveHaar v).map (p i)) := by
    unfold p
    rw [(hp i).map_eq]
    exact hs i
  refine ⟨Measurable.of_eval fun i => (hp i).measurable.comp
    (measurable_pi_apply (X := fun _ : B => LocalField v) i),?_⟩
  rw [tensorHaar,Measure.pi_map_pi (f := p) (fun i => (hp i).measurable.aemeasurable)]
  have he : (fun i => (unitAdditiveHaar v).map (p i)) =
      (fun i => Q v (a i) • unitAdditiveHaar v) := funext fun i => (hp i).map_eq
  rw [he]
  apply Measure.pi_eq
  intro s _
  simp only [Measure.smul_apply,Measure.pi_pi,smul_eq_mul,prod_mul_distrib,Q_sum]

public lemma change_measure : MeasurePreserving (change v a r) (freeMeasure v)
    (Q v ((∑ i, a i) + r) • freeMeasure v) := by
  let : SigmaFinite (tensorHaar v) := by unfold tensorHaar; infer_instance
  have h := (scale_three v a).prod (scale_one v r)
  rw [Measure.prod_smul_left,Measure.prod_smul_right,smul_smul,← Q_add] at h
  exact h

public lemma uniform_change :
    MeasurePreserving (change v (fun _ => r) r) (freeMeasure v) (Q v (4*r) • freeMeasure v) := by
  have h := change_measure v (fun _ => r) r
  rwa [show (∑ _ : B, r)+r = 4*r by rw [Fin.sum_univ_three]; ring] at h

end Fourier

end TruthMines.Results.TripleProductBasic
