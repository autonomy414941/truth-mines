module

public import TruthMines.Results.LatticeSpectralCondition.Wilson.Connected
public import TruthMines.Results.LatticeSpectralCondition.Wilson.Gram
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer.StrongCoupling

/-!
# Axial positivity from the physical Wilson transfer
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.LatticeSpectralCondition.Wilson

open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.YangMills4DPlaquetteCorrelationLength
open TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer
open MeasureTheory Filter
open scoped Topology ComplexOrder

variable {N : ℕ} {β : ℝ} {μ : ProbabilityMeasure (InfiniteGaugeConfig N)}

abbrev Axial (N : ℕ) := ↥(Local.ahead (N := N) (fun x => x 0))

/-- The centered cylinder is an ordinary positive-time Wilson observable. -/
theorem center_future (x : Axial N) : center μ x.val ∈ futureObservables (SUN N) := by
  obtain ⟨S, hs⟩ := x.val.finite
  have hx : DependsOn x.val.function {e | 0 ≤ e.1 0} := x.property
  have hb := center_depends (μ := μ) (dependsOn_inter hs hx)
  refine ⟨center_gauge _, S.sup (fun e => (e.1 0).toNat), fun u v huv => ?_⟩
  apply hb
  intro e he
  apply huv e he.2
  have h := Finset.le_sup (f := fun e : LinkZ4 => (e.1 0).toNat) (Finset.mem_coe.mp he.1)
  omega

def centeredObservable (μ : ProbabilityMeasure (InfiniteGaugeConfig N)) (x : Axial N) :
    futureObservables (SUN N) := ⟨center μ x.val, center_future x⟩

variable (hμ : IsEvenTimePeriodicLimit N β μ) (hβ : 0 ≤ β)

private theorem first_positive {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {T : H →L[ℂ] H} (ht : T.IsPositive)
    {n : ℕ} (hn : n ≤ 1) : (T ^ n).IsPositive := by
  interval_cases n
  · rw [pow_zero]
    exact ContinuousLinearMap.isPositive_one
  · rwa [pow_one]

include hμ hβ in
theorem axial_positive (n : ℕ) (hn : n ≤ 1) :
    (Matrix.of fun x y : Axial N => (connectedField hμ).pair x.val.axialReflect
      ((connectedField hμ).shift ((n : ℤ), 0) y.val)).PosSemidef := by
  apply matrix_of_integrals (μ := (μ : Measure (InfiniteGaugeConfig N))) _
    (fun x => center μ x.val) continuous_reflection
    (continuous_latticeTranslate (displacement ((n : ℤ),0)))
  · intro x y
    exact connectedField_pair hμ continuous_reflection _ x.val y.val _ (Local.axial_apply _)
  intro κ s f a
  let G : futureObservables (SUN N) :=
    ⟨∑ j ∈ s, a j • center μ (f j).val,
      Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (center_future _)⟩
  change 0 ≤ ∫ u, star (G.val (reflection u)) *
    G.val (latticeTranslate (displacement ((n : ℤ),0)) u) ∂(μ : Measure _)
  simp_rw [displacement_translate, spatialOffset_zero, latticeTranslate_zero]
  rw [← localQ_temporal_inner hμ]
  exact (first_positive (wilson_transfer_positive hμ hβ) hn).inner_nonneg_right (localQ hμ G)

def axialReflection : Reflection (connectedField hμ) ordinary where
  future := Local.ahead (fun x => x 0)
  reflect := Local.axialReflect
  involution x := by
    apply Local.ext
    intro u
    rw [Local.axial_apply, Local.axial_apply, reflection_involutive u]
  mirror n a x := by
    apply Local.ext
    intro u
    change (x.shift (displacement ((n : ℤ),a))).axialReflect.function u =
      (x.axialReflect.shift (displacement (((0 : ℤ),a) - ((n : ℤ),0)))).function u
    rw [Local.axial_apply, Local.shift_apply, Local.shift_apply, Local.axial_apply]
    have he : ((0 : ℤ),a) - ((n : ℤ),0) = (-(n : ℤ),a) := by simp
    rw [he, displacement_translate, displacement_translate, translate_reflection,
      spatialTranslate_reflection]
  stable n a x hx := Local.shift_ahead (h := fun x => x 0) (fun _ _ => rfl)
    (displacement ((n : ℤ),a)) (Int.natCast_nonneg _) hx
  localize x := Local.eventual_ahead (h := fun x => x 0) (fun _ _ => rfl)
    (fun n => displacement ((n : ℤ),0)) (fun _ => le_rfl) x
  positive := axial_positive hμ hβ

/-- The reconstructed diagonal measures refer to the original connected
Wilson correlations, for all signed spatial displacements. -/
theorem axial_correlation (x y : Axial N) (n : ℕ) (a : Fin 3 → ℤ) :
    (axialReflection hμ hβ).correlation x y n a =
      ∫ u, star (center μ x.val (reflection u)) *
        center μ y.val (latticeTranslate (spatialOffset a) (translate n u)) ∂(μ : Measure _) := by
  have he := connectedField_pair hμ continuous_reflection ((n : ℤ),a) x.val y.val _
    (Local.axial_apply _)
  simp_rw [displacement_translate] at he
  exact he

end TruthMines.LatticeSpectralCondition.Wilson
