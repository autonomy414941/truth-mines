module

public import TruthMines.Core.MeasureTheory.GaugeTheory.CompactHaarConvolution
public import TruthMines.Core.MeasureTheory.GaugeTheory.CompactHaarProbability
public import Mathlib.Topology.Algebra.ProperAction.Basic

/-!
# Haar probability on a compact homogeneous space

Use the Mathlib left coset space. Pullback by x ↦ x⁻¹H intertwines its
left regular action with the existing right regular action of the
ambient group. The pushforward measure and its L² pullback are actual
measure-preserving constructions, with no countability condition.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace ENNReal Topology ComplexConjugate

namespace TruthMines.Core.MeasureTheory.GaugeTheory.CompactHarmonic.Homogeneous

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]
variable (H : Subgroup G)

abbrev inverseCoset (x : G) : G ⧸ H := QuotientGroup.mk x⁻¹

omit [MeasurableSpace G] [BorelSpace G] in
theorem continuous_inverseCoset : Continuous (inverseCoset H) :=
  QuotientGroup.continuous_mk.comp continuous_inv

omit [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] in
theorem inverseCoset_mul (x g : G) :
    inverseCoset H (x * g) = g⁻¹ • inverseCoset H x := by
  simp only [inverseCoset, mul_inv_rev]
  rfl

section Measure

variable [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)] (μ : Measure G)

def homogeneousMeasure : Measure (G ⧸ H) := μ.map (inverseCoset H)

theorem measurePreserving_inverseCoset :
    MeasurePreserving (inverseCoset H) μ (homogeneousMeasure H μ) :=
  ⟨(continuous_inverseCoset H).measurable, rfl⟩

instance [IsProbabilityMeasure μ] : IsProbabilityMeasure (homogeneousMeasure H μ) :=
  (Measure.isProbabilityMeasure_map_iff (continuous_inverseCoset H).measurable.aemeasurable).2 inferInstance

theorem measurePreserving_cosetAct [Measure.IsMulRightInvariant μ] (g : G) :
    MeasurePreserving (fun x : G ⧸ H => g⁻¹ • x) (homogeneousMeasure H μ) (homogeneousMeasure H μ) := by
  have hm : Measurable (fun x : G ⧸ H => g⁻¹ • x) := (continuous_const_smul _).measurable
  refine ⟨hm, ?_⟩
  change (μ.map (inverseCoset H)).map (fun x : G ⧸ H => g⁻¹ • x) = homogeneousMeasure H μ
  rw [Measure.map_map hm (continuous_inverseCoset H).measurable]
  have he : (fun x : G ⧸ H => g⁻¹ • x) ∘ inverseCoset H =
      inverseCoset H ∘ (fun x : G => x * g) := funext (fun x => (inverseCoset_mul H x g).symm)
  rw [he]
  exact ((measurePreserving_inverseCoset H μ).comp (measurePreserving_mul_right μ g)).map_eq

def homogeneousPullback : Lp ℂ 2 (homogeneousMeasure H μ) →ₗᵢ[ℂ] HaarL2 μ :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_inverseCoset H μ)

def homogeneousLeftRegular [Measure.IsMulRightInvariant μ] (g : G) :
    Lp ℂ 2 (homogeneousMeasure H μ) →ₗᵢ[ℂ] Lp ℂ 2 (homogeneousMeasure H μ) :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_cosetAct H μ g)

theorem homogeneousPullback_commute [Measure.IsMulRightInvariant μ] (g : G)
    (f : Lp ℂ 2 (homogeneousMeasure H μ)) :
    homogeneousPullback H μ (homogeneousLeftRegular H μ g f) =
      rightRegular μ g (homogeneousPullback H μ f) := by
  change Lp.compMeasurePreserving (inverseCoset H) (measurePreserving_inverseCoset H μ)
      (Lp.compMeasurePreserving _ (measurePreserving_cosetAct H μ g) f) =
    Lp.compMeasurePreserving _ (measurePreserving_mul_right μ g)
      (Lp.compMeasurePreserving (inverseCoset H) (measurePreserving_inverseCoset H μ) f)
  rw [← Lp.compMeasurePreserving_comp_apply, ← Lp.compMeasurePreserving_comp_apply]
  have same (A B : G → G ⧸ H) (hA : MeasurePreserving A μ (homogeneousMeasure H μ))
      (hB : MeasurePreserving B μ (homogeneousMeasure H μ)) (hab : A = B) :
      Lp.compMeasurePreserving A hA f = Lp.compMeasurePreserving B hB f := by
    subst B
    rfl
  exact same _ _ _ _ (funext (fun x => (inverseCoset_mul H x g).symm))

end Measure

omit [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] in
theorem inverseCoset_surj : Function.Surjective (inverseCoset H) := by
  intro z
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective z
  refine ⟨x⁻¹, ?_⟩
  change QuotientGroup.mk ((x⁻¹)⁻¹) = QuotientGroup.mk x
  rw [inv_inv]

section NormalizedHaar

variable [CompactSpace G] [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)]
variable (μ : Measure G) [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ]

/-- Normalized Haar probability on a compact group is preserved by inversion. -/
theorem compactHaarInvInvariant : μ.IsInvInvariant := by
  have : Measure.IsMulRightInvariant μ := compactProbability_isMulRightInvariant μ
  have : IsProbabilityMeasure μ.inv := ⟨by simp [Measure.inv_apply]⟩
  have : μ.IsOpenPosMeasure :=
    isOpenPosMeasure_of_mulLeftInvariant_of_compact (μ := μ) Set.univ isCompact_univ (by simp)
  have : μ.inv.IsOpenPosMeasure :=
    isOpenPosMeasure_of_mulLeftInvariant_of_compact (μ := μ.inv) Set.univ isCompact_univ (by simp)
  have : μ.IsHaarMeasure := ⟨⟩
  have : μ.inv.IsHaarMeasure := ⟨⟩
  exact ⟨Measure.isHaarMeasure_eq_of_isProbabilityMeasure μ.inv μ⟩

/-- The inverse-coset pushforward is the usual quotient Haar probability:
inversion preserves normalized compact Haar measure. -/
theorem homogeneousMeasure_eq_quotient_pushforward :
    homogeneousMeasure H μ = μ.map (QuotientGroup.mk : G → G ⧸ H) := by
  have : μ.IsInvInvariant := compactHaarInvInvariant μ
  have hi : μ.map (Inv.inv : G → G) = μ := (compactHaarInvInvariant μ).inv_eq_self
  rw [homogeneousMeasure, show inverseCoset H = (QuotientGroup.mk : G → G ⧸ H) ∘ Inv.inv from rfl,
    ← Measure.map_map QuotientGroup.continuous_mk.measurable measurable_inv, hi]

/-- The quotient's actual left action under normalized left Haar assumptions.
Right invariance used in its pullback construction follows from compactness. -/
def homogeneousHaarLeftRegular (g : G) :
    Lp ℂ 2 (homogeneousMeasure H μ) →ₗᵢ[ℂ] Lp ℂ 2 (homogeneousMeasure H μ) := by
  letI : Measure.IsMulRightInvariant μ := compactProbability_isMulRightInvariant μ
  exact homogeneousLeftRegular H μ g

end NormalizedHaar

section PushRegular

variable [CompactSpace G] [T2Space G]
variable [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)] [IsClosed (H : Set G)]
  (μ : Measure G) [IsProbabilityMeasure μ] [μ.WeaklyRegular]

instance : (homogeneousMeasure H μ).WeaklyRegular := by
  have : μ.InnerRegular := ⟨fun _ hs r hr => by
    obtain ⟨F, hFs, hF, hrF⟩ := Measure.WeaklyRegular.innerRegular_measurable
      (μ := μ) ⟨hs, (measure_lt_top _ _).ne⟩ r hr
    exact ⟨F, hFs, hF.isCompact, hrF⟩⟩
  have hIR : (homogeneousMeasure H μ).InnerRegular :=
    Measure.InnerRegular.map_of_continuous (continuous_inverseCoset H)
  exact ⟨fun _ hs r hr => by
    obtain ⟨K, hKs, hK, hrK⟩ := hs.measurableSet.exists_lt_isCompact hr
    exact ⟨K, hKs, hK.isClosed, hrK⟩⟩

end PushRegular

end TruthMines.Core.MeasureTheory.GaugeTheory.CompactHarmonic.Homogeneous
