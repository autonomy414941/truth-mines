/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Group.Measure

/-!
# Exact product measure in based orbit coordinates

For a measurable action and an equivariant gauge orientation, two Haar-preserving
skew products separate the normalization coordinate from any invariant observable.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory.BlockAxialGauge

open _root_.MeasureTheory Function

private theorem gaugeSection_eq_of_smul {G X : Type*} [Group G] [MulAction G X]
    (a : X → G) (heq : ∀ g x, a (g • x) = a x * g⁻¹) (g : G) (x : X) :
    a (g • x) • (g • x) = a x • x := by
  rw [heq, smul_smul, mul_assoc, inv_mul_cancel, mul_one]

/-- Exact Haar factorization of a measured gauge orbit for a normalized
measurable orientation on the actual configuration space. -/
theorem map_gaugeCoordinate_and_section {G X : Type*}
    [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
    [MeasurableSpace X] [MulAction G X] (hact : Measurable (fun p : G × X => p.1 • p.2))
    (ν : Measure G) [IsProbabilityMeasure ν] [Measure.IsMulLeftInvariant ν] [Measure.IsInvInvariant ν]
    (μ : Measure X) [IsFiniteMeasure μ] (a : X → G) (ha : Measurable a)
    (heq : ∀ g x, a (g • x) = a x * g⁻¹)
    (hm : ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ) :
    μ.map (fun x => (a x, a x • x)) = ν.prod (μ.map (fun x => a x • x)) := by
  let F (x : X) := a x • x
  let K (x : X) := (a x, F x)
  let T₁ (p : G × X) := (p.1, p.1 • p.2)
  let T₂ (p : G × X) := (a p.2*p.1⁻¹, p.2)
  have hF : Measurable F := hact.comp (ha.prodMk measurable_id)
  have hK : Measurable K := ha.prodMk hF
  have hT₁ : MeasurePreserving T₁ (ν.prod μ) (ν.prod μ) :=
    (MeasurePreserving.id ν).skew_product hact
      (ae_of_all _ fun g => (hm g).map_eq)
  have hAux : MeasurePreserving (fun p : X × G => (p.1, a p.1*p.2⁻¹))
      (μ.prod ν) (μ.prod ν) :=
    (MeasurePreserving.id μ).skew_product ((ha.comp measurable_fst).mul measurable_snd.inv)
      (ae_of_all _ fun x => ((measurePreserving_mul_left ν (a x)).comp (Measure.measurePreserving_inv ν)).map_eq)
  have hT₂ : MeasurePreserving T₂ (ν.prod μ) (ν.prod μ) :=
    (Measure.measurePreserving_swap (μ := μ) (ν := ν)).comp
      (hAux.comp (Measure.measurePreserving_swap (μ := ν) (ν := μ)))
  have hEq : (K ∘ Prod.snd) ∘ T₁ = (Prod.map id F) ∘ T₂ := by
    funext p
    rcases p with ⟨g, x⟩
    change (a (g • x), F (g • x)) = (a x*g⁻¹, F x)
    rw [heq, show F (g • x) = F x from gaugeSection_eq_of_smul a heq g x]
  calc
    μ.map K = (ν.prod μ).map (K ∘ Prod.snd) := by
      rw [← Measure.map_map hK measurable_snd, Measure.map_snd_prod, measure_univ, one_smul]
    _ = (ν.prod μ).map ((K ∘ Prod.snd) ∘ T₁) := by
      rw [← Measure.map_map (hK.comp measurable_snd) hT₁.measurable, hT₁.map_eq]
    _ = (ν.prod μ).map ((Prod.map id F) ∘ T₂) := congrArg (fun k : G × X → G × X => (ν.prod μ).map k) hEq
    _ = (ν.prod μ).map (Prod.map id F) := by
      have hprod := ((MeasurePreserving.id ν).prod (⟨hF, rfl⟩ : MeasurePreserving F μ (μ.map F)))
      rw [← Measure.map_map hprod.measurable hT₂.measurable, hT₂.map_eq]
    _ = ν.prod (μ.map F) :=
      ((MeasurePreserving.id ν).prod (⟨hF, rfl⟩ : MeasurePreserving F μ (μ.map F))).map_eq

/-- The two induced gauge-fixed laws are related by the exact change
of gauge, independently of a choice of Haar coordinates or tree. -/
theorem gaugeSection_compare {G X : Type*} [Group G] [MulAction G X]
    (a b : X → G) (hb : ∀ g x, b (g • x) = b x*g⁻¹) (x : X) :
    (b (a x • x)) • (a x • x) = b x • x :=
  gaugeSection_eq_of_smul b hb (a x) x

end TruthMines.Core.MeasureTheory.GaugeTheory.BlockAxialGauge
