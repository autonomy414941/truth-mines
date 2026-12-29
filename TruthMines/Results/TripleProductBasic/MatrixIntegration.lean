/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.GroupValue
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Integration on the matrix quotient

Averaging in the four free coordinates gives a function on complete flags.
For a Borel test the descended function is Borel even when the chosen
flag representatives have no regularity.
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open TruthMines.Core.MeasureTheory.InverseCoset
open MeasureTheory
open Geometry
open scoped Classical ENNReal

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

namespace Fourier

attribute [local instance] countableGL countableT free_sigma

private lemma polishGL {n : ℕ} : PolishSpace (FinitePlaceGL n v) := by
  let _ : PolishSpace (Matrix (Fin n) (Fin n) (LocalField v)) :=
    inferInstanceAs (PolishSpace (Fin n → Fin n → LocalField v))
  have he := GodementJacquet.matrixVal_isOpenEmbedding v n
  have ho := he.isOpen_range
  let _ := ho.polishSpace
  exact he.isEmbedding.toHomeomorph.isClosedEmbedding.polishSpace

attribute [local instance] polishGL

private lemma flags_separated :
    MeasurableSpace.CountablySeparated (BaseFlags v) := by
  let _ : IsClosed (Gn.N 3 (LocalField v) : Set (FinitePlaceGL 3 v)) := finitePlaceUnipotent_isClosed v
  let _ : IsClosed (Gn.N 2 (LocalField v) : Set (FinitePlaceGL 2 v)) := finitePlaceUnipotent_isClosed v
  let _ : BorelSpace (LeftUnipotentQuotient 3 v) := leftUnipotentQuotient_borelSpace v
  let _ : BorelSpace (LeftUnipotentQuotient 2 v) := leftUnipotentQuotient_borelSpace v
  let _ : SecondCountableTopology (BaseFlags v) := by infer_instance
  let _ : T1Space (BaseFlags v) := by infer_instance
  let _ : T0Space (BaseFlags v) := T1Space.t0Space
  let _ : BorelSpace (BaseFlags v) := by infer_instance
  let _ : MeasurableSpace.CountablyGenerated (BaseFlags v) := BorelSpace.countablyGenerated
  let _ : MeasurableSpace.SeparatesPoints (BaseFlags v) := OpensMeasurableSpace.separatesPoints
  exact MeasurableSpace.countablySeparated_of_separatesPoints

private lemma projection_onto : Function.Surjective (projection v) := by
  intro q
  choose g hg using (fun i => inverseCoset_surj (Gn.N 3 (LocalField v)) (q.1 i))
  choose h hh using (fun i => inverseCoset_surj (Gn.N 2 (LocalField v)) (q.2.1 i))
  exact ⟨(g,h,q.2.2),Prod.ext (funext hg) (Prod.ext (funext hh) rfl)⟩

private lemma same_flag {g g' : Gamma v} (he : projection v g = projection v g') :
    ∃ (u : Uppers v) (h : ShortUppers v), g' = upper v u h * g := by
  choose u hu using fun i => (inverseCoset_eq_iff (Gn.N 3 (LocalField v)) (g.1 i) (g'.1 i)).mp
    (congrArg (fun x : BaseFlags v => x.1 i) he)
  choose h hh using fun i => (inverseCoset_eq_iff (Gn.N 2 (LocalField v)) (g.2.1 i) (g'.2.1 i)).mp
    (congrArg (fun x : BaseFlags v => x.2.1 i) he)
  refine ⟨u,h,Prod.ext (funext hu) (Prod.ext (funext hh) ?_)⟩
  change g'.2.2 = 1 * g.2.2
  rw [one_mul]
  exact congrArg (fun x : BaseFlags v => x.2.2) he.symm

variable {v}
private lemma shift_free {f : Gamma v → ℝ≥0∞}
    (hf : ∀ u h, free u h = 0 → ∀ g, f (upper v u h * g) = f g)
    (g : Gamma v) (u : Uppers v) (h : ShortUppers v) (z : Free v) :
    f (input v z * (upper v u h * g)) = f (input v (z + free u h) * g) := by
  obtain ⟨u₁,h₁,e₁,_,h₁'⟩ := input_exists z
  obtain ⟨u₂,h₂,e₂,_,h₂'⟩ := input_exists (z + free u h)
  let r := u₁ * u / u₂
  let s := h₁ * h / h₂
  have hr : r * u₂ = u₁ * u := div_mul_cancel _ _
  have hs : s * h₂ = h₁ * h := div_mul_cancel _ _
  have hz : free r s + free u₂ h₂ = free u₂ h₂ := by
    rw [← free_mul,hr,hs,free_mul,h₁',h₂']
  rw [e₁,e₂,← mul_assoc,← upper_mul,← hr,← hs,upper_mul,mul_assoc,
    hf r s (add_right_cancel (hz.trans (zero_add _).symm))]


public theorem matrix_integration (v : FinPlace K) : disintegration v := by
  refine ⟨projection_onto v, ?_⟩
  intro f hf hi L hL F
  let _ := flags_separated v
  have hm (a : Gamma v) :
      Measurable (fun c : Coordinates v => f (input v c.2 * c.1 * a)) :=
    hf.comp ((((continuous_input v).comp continuous_snd).mul continuous_fst).mul
      continuous_const).measurable
  have hg (g : Gamma v) : F (projection v g) = ∫⁻ z, f (input v z * g) ∂freeMeasure v := by
    obtain ⟨u,h,he⟩ := same_flag v (hL (projection v g)).symm
    dsimp only [F]
    rw [he]
    refine Eq.trans ?_ ((free_add v (free u h)).lintegral_comp
      (hf.comp ((continuous_input v).mul continuous_const).measurable))
    exact lintegral_congr (shift_free hi g u h)
  have hF : Measurable F := by
    have hp : Measurable (projection v) := by
      simpa only [mul_one] using (project_shift v 1).measurable
    apply (hp.measurable_comp_iff_of_surjective (projection_onto v)).mp
    simp only [Function.comp_def,hg]
    apply Measurable.lintegral_prod_right
    change Measurable (fun c : Coordinates v => f (input v c.2 * c.1))
    simpa only [mul_one] using hm 1
  refine ⟨hF,fun a => ?_⟩
  rw [density,lintegral_prod _ (hm a).aemeasurable,← (project_shift v a).lintegral_comp hF]
  apply lintegral_congr
  intro g
  simp only [mul_assoc,hg]

end Fourier

end TruthMines.Results.TripleProductBasic
