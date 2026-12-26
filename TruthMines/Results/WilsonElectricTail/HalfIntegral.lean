module

public import TruthMines.Results.WilsonElectricTail.Cut

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonElectricTail

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory SU2WilsonBessel

theorem shift_star (f : Star → ℝ) (v : Star) :
    (∫ u, f (u*v⁻¹) ∂du) = ∫ u, f u ∂du := by
  let _ : MeasurableMul Ends := ContinuousMul.measurableMul
  let _ : MeasurableMul (Ends × Ends) := ContinuousMul.measurableMul
  let _ : MeasurableMul Star := ContinuousMul.measurableMul
  let _ : (de.prod de).IsMulRightInvariant :=
    Measure.prod.instIsMulRightInvariant (μ := de) (ν := de)
  let _ : du.IsMulRightInvariant :=
    Measure.prod.instIsMulRightInvariant (μ := ds) (ν := de.prod de)
  exact integral_mul_right_eq_self f v⁻¹

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

def cutKernel (K : X → X → ℝ) (H : X → X → Star → ℝ) (l r : X × Star) :=
  K l.1 r.1 * lift H l r

theorem half_integral (μ : Measure X) [IsProbabilityMeasure μ]
    {K : X → X → ℝ} {H : X → X → Star → ℝ} (hK : RP K)
    (hH : Continuous (fun p : (X × X) × Star => H p.1.1 p.1.2 p.2))
    (h : RP (cutKernel K H)) :
    (∫ p : (X × Star) × (X × Star), cutKernel K H p.1 p.2 ∂(μ.prod du).prod (μ.prod du)) =
      assemble μ K H := by
  let T := fun (p : X × X) => K p.1 p.2 * ∫ u, H p.1 p.2 u ∂du
  have ht : Continuous T := hK.cont.mul
    (cAv (f := fun (p : X × X) u => H p.1 p.2 u) hH)
  have aux (r : X × Star) :
      (∫ l, cutKernel K H l r ∂μ.prod du) = ∫ x, T (x,r.1) ∂μ := by
    have hl : Continuous (fun l => cutKernel K H l r) :=
      h.cont.comp (continuous_id.prodMk continuous_const)
    rw [integral_prod _ (cInt hl)]
    apply int_eq
    intro x
    change (∫ u, K x r.1 * H x r.1 (u*r.2⁻¹) ∂du) = _
    rw [integral_const_mul, shift_star]
  have hm : Continuous (fun r : X × Star => ∫ x, T (x,r.1) ∂μ) :=
    cAv (f := fun (r : X × Star) x => T (x,r.1))
      (ht.comp (continuous_snd.prodMk continuous_fst.fst))
  rw [integral_prod_symm _ (cInt (by exact h.cont))]
  simp_rw [aux]
  rw [integral_prod _ (cInt hm)]
  change _ = ∫ p, T p ∂μ.prod μ
  rw [integral_prod_symm T (cInt ht)]
  simp [Measure.real_def]

end TruthMines.Results.WilsonElectricTail
