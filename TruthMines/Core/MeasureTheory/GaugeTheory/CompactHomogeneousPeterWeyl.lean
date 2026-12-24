module

public import TruthMines.Core.MeasureTheory.GaugeTheory.CompactHomogeneousCoefficients

/-!
# Peter–Weyl for compact homogeneous spaces

For a compact Hausdorff group and an arbitrary closed subgroup, the
left regular representation on the quotient Haar L² space is a
Hilbert sum of the genuine irreducibles, with one row for each member
of a basis of the subgroup-fixed vectors. See A. Ghaani Farashahi,
*Peter-Weyl theorem for homogeneous spaces of compact groups*,
Theorems 4.3, 4.5 and 4.6.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace ENNReal Topology ComplexConjugate

namespace TruthMines.Core.MeasureTheory.GaugeTheory.CompactHarmonic.Homogeneous

open TruthMines.Core.MeasureTheory.InverseCoset

open CompactGraph

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable (H : Subgroup G)

section Rows

variable [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)]
variable (μ : Measure G) [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ]

abbrev quotientToL2 : C(G ⧸ H, ℂ) →L[ℂ] Lp ℂ 2 (homogeneousMeasure H μ) :=
  ContinuousMap.toLp 2 (homogeneousMeasure H μ) ℂ

omit [μ.IsMulLeftInvariant] in
theorem homogeneousPullback_toLp (F : C(G ⧸ H, ℂ)) :
    homogeneousPullback H μ (quotientToL2 H μ F) =
      haarToL2 μ (F.comp ⟨inverseCoset H, continuous_inverseCoset H⟩) := by
  rfl

def fixedCoeffLinear (a : IrrepClass G) (u : subgroupFixed H a) :
    IrrepCarrier a →ₗ[ℂ] C(G ⧸ H, ℂ) where
  toFun := normalizedFixedCoefficient H a u
  map_add' := by
    intro v w
    ext y
    obtain ⟨x, rfl⟩ := inverseCoset_surj H y
    simp only [normalizedFixedCoefficient, ContinuousMap.smul_apply, ContinuousMap.add_apply, smul_eq_mul,
      fixedCoefficient_inverseCoset, map_add, inner_add_right, mul_add]
  map_smul' := by
    intro c v
    ext y
    obtain ⟨x, rfl⟩ := inverseCoset_surj H y
    simp only [RingHom.id_apply, normalizedFixedCoefficient, ContinuousMap.smul_apply, smul_eq_mul,
      fixedCoefficient_inverseCoset, map_smul, inner_smul_right]
    ring

def homogeneousRowMap (a : IrrepClass G) (u : subgroupFixed H a) :
    IrrepCarrier a →ₗ[ℂ] Lp ℂ 2 (homogeneousMeasure H μ) :=
  (quotientToL2 H μ).toLinearMap.comp (fixedCoeffLinear H a u)

omit [μ.IsMulLeftInvariant] in
theorem homogeneousRowMap_apply (a : IrrepClass G) (u : subgroupFixed H a) (v : IrrepCarrier a) :
    homogeneousRowMap H μ a u v = quotientToL2 H μ (normalizedFixedCoefficient H a u v) := rfl

theorem homogeneousRowMap_pullback (a : IrrepClass G) (u : subgroupFixed H a) (v : IrrepCarrier a) :
    homogeneousPullback H μ (homogeneousRowMap H μ a u v) =
      ∑ i : Fin a.dimension, star ((u : IrrepCarrier a) i) • haarFourierEmbed μ ⟨a,i⟩ v := by
  rw [homogeneousRowMap_apply, homogeneousPullback_toLp]
  simp_rw [haarFourierEmbed_apply, haarFourierAtom, Finset.smul_sum, smul_smul, ← map_smul, ← map_sum]
  congr 1
  ext x
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, normalizedFixedCoefficient, ContinuousMap.smul_apply,
    fixedCoefficient_inverseCoset, smul_eq_mul, ContinuousMap.sum_apply, normalizedCoefficient_apply]
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [irrepActionCLM_apply_coordinates, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => by simp only [Pi.star_apply]; ring)

theorem homogeneousRowMap_inner_ne (a b : IrrepClass G) (hab : a ≠ b)
    (u : subgroupFixed H a) (z : subgroupFixed H b) (v : IrrepCarrier a) (w : IrrepCarrier b) :
    ⟪homogeneousRowMap H μ a u v, homogeneousRowMap H μ b z w⟫_ℂ = 0 := by
  rw [← (homogeneousPullback H μ).inner_map_map, homogeneousRowMap_pullback, homogeneousRowMap_pullback, sum_inner]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  rw [inner_sum]
  refine Finset.sum_eq_zero (fun j _ => ?_)
  have hne : (⟨a,i⟩ : HaarFourierRow G) ≠ ⟨b,j⟩ := fun he => hab (congrArg Sigma.fst he)
  have hz := orthogonalFamily_haarFourierEmbed μ hne v w
  simp [inner_smul_left, inner_smul_right, hz]

theorem homogeneousRowMap_inner (a : IrrepClass G)
    (u z : subgroupFixed H a) (v w : IrrepCarrier a) :
    ⟪homogeneousRowMap H μ a u v, homogeneousRowMap H μ a z w⟫_ℂ = ⟪z, u⟫_ℂ * ⟪v, w⟫_ℂ := by
  rw [← (homogeneousPullback H μ).inner_map_map, homogeneousRowMap_pullback, homogeneousRowMap_pullback, sum_inner]
  calc
    _ = ∑ i : Fin a.dimension, (star ((z : IrrepCarrier a) i) * (u : IrrepCarrier a) i) * ⟪v, w⟫_ℂ := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [inner_sum, Finset.sum_eq_single i]
      · rw [inner_smul_left, inner_smul_right, (haarFourierEmbed μ ⟨a,i⟩).inner_map_map]
        simp
        ring
      · intro j _ hji
        have hn : (⟨a,i⟩ : HaarFourierRow G) ≠ ⟨a,j⟩ := fun he => hji (eq_of_heq (Sigma.mk.inj_iff.mp he).2).symm
        have hz := orthogonalFamily_haarFourierEmbed μ hn v w
        simp [inner_smul_left, inner_smul_right, hz]
      · simp
    _ = _ := by
      rw [← Finset.sum_mul]
      congr 1
      change _ = ⟪(z : IrrepCarrier a), (u : IrrepCarrier a)⟫_ℂ
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

end Rows

abbrev HomogeneousRow :=
  Σ a : IrrepClass G, Fin (Module.finrank ℂ (subgroupFixed H a))

def subgroupFixedBasis (a : IrrepClass G) :
    OrthonormalBasis (Fin (Module.finrank ℂ (subgroupFixed H a))) ℂ (subgroupFixed H a) :=
  stdOrthonormalBasis ℂ (↥(subgroupFixed H a))

omit [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
theorem normalizedFixedCoefficient_expansion (a : IrrepClass G)
    (u : subgroupFixed H a) (v : IrrepCarrier a) :
    normalizedFixedCoefficient H a u v =
      ∑ i, star ((subgroupFixedBasis H a).repr u i) •
        normalizedFixedCoefficient H a (subgroupFixedBasis H a i) v := by
  let b := subgroupFixedBasis H a
  have hb : (∑ i, (b.repr u i) • (b i : IrrepCarrier a)) = u := by
    have he := congrArg (subgroupFixed H a).subtype (b.sum_repr u)
    simpa only [map_sum, map_smul, Submodule.subtype_apply] using he
  ext y
  obtain ⟨x, rfl⟩ := inverseCoset_surj H y
  simp only [normalizedFixedCoefficient, ContinuousMap.smul_apply, smul_eq_mul,
    ContinuousMap.sum_apply, fixedCoefficient_inverseCoset]
  rw [← hb, sum_inner, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [inner_smul_left]
  simp only [starRingEnd_apply, b]
  ring

section Sum

variable [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)]
variable (μ : Measure G) [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ]

def homogeneousFourierEmbed (r : HomogeneousRow H) :
    IrrepCarrier r.1 →ₗᵢ[ℂ] Lp ℂ 2 (homogeneousMeasure H μ) where
  toLinearMap := homogeneousRowMap H μ r.1 (subgroupFixedBasis H r.1 r.2)
  norm_map' := by
    intro v
    let u := subgroupFixedBasis H r.1 r.2
    change ‖homogeneousRowMap H μ r.1 u v‖ = ‖v‖
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ) v, homogeneousRowMap_inner]
    have hOne : ⟪u, u⟫_ℂ = 1 := by simp [u]
    rw [hOne, one_mul]

theorem homogeneousFourierEmbed_apply (r : HomogeneousRow H) (v : IrrepCarrier r.1) :
    homogeneousFourierEmbed H μ r v =
      homogeneousRowMap H μ r.1 (subgroupFixedBasis H r.1 r.2) v := rfl

theorem orthogonalFamily_homogeneousFourierEmbed :
    OrthogonalFamily ℂ (fun r : HomogeneousRow H => IrrepCarrier r.1) (homogeneousFourierEmbed H μ) := by
  classical
  rintro ⟨a,i⟩ ⟨b,j⟩ hij v w
  simp only [homogeneousFourierEmbed_apply]
  by_cases hab : a = b
  · subst b
    have hji : j ≠ i := fun e => hij (by cases e; rfl)
    rw [homogeneousRowMap_inner]
    have hb := (orthonormal_iff_ite.mp (subgroupFixedBasis H a).orthonormal) j i
    simp [hb, hji]
  · exact homogeneousRowMap_inner_ne H μ a b hab _ _ v w

/-- Each Peter–Weyl row intertwines the actual quotient left action. -/
theorem homogeneousFourierEmbed_leftRegular
    (r : HomogeneousRow H) (g : G) (v : IrrepCarrier r.1) :
    homogeneousHaarLeftRegular H μ g (homogeneousFourierEmbed H μ r v) =
      homogeneousFourierEmbed H μ r (irrepActionCLM r.1 g v) := by
  have : Measure.IsMulRightInvariant μ := compactProbability_isMulRightInvariant μ
  change homogeneousLeftRegular H μ g (homogeneousFourierEmbed H μ r v) = _
  apply (homogeneousPullback H μ).injective
  rw [homogeneousPullback_commute, homogeneousFourierEmbed_apply, homogeneousFourierEmbed_apply,
    homogeneousRowMap_pullback, homogeneousRowMap_pullback]
  simp only [map_sum, map_smul, rightRegular_haarFourierEmbed]

variable [T2Space G] [IsClosed (H : Set G)]

/-- The Peter–Weyl decomposition of the actual compact quotient: each irreducible
appears once for each element of an orthonormal basis of its subgroup-fixed space. -/
theorem compactHomogeneousPeterWeyl :
    IsHilbertSum ℂ (fun r : HomogeneousRow H => IrrepCarrier r.1)
      (homogeneousFourierEmbed H μ) := by
  classical
  have : Measure.IsMulRightInvariant μ := compactProbability_isMulRightInvariant μ
  apply IsHilbertSum.mk (orthogonalFamily_homogeneousFourierEmbed H μ)
  let U := ⨆ r : HomogeneousRow H,
    LinearMap.range (homogeneousFourierEmbed H μ r).toLinearMap
  let C := irrepCoefficientSpan (G := G)
  let A := (quotientToL2 H μ).comp (cosetAverage H)
  have hA : DenseRange A := by
    apply DenseRange.comp _ (cosetAverage_surjective H).denseRange (quotientToL2 H μ).continuous
    exact ContinuousMap.toLp_denseRange ℂ (homogeneousMeasure H μ) ℂ (by norm_num)
  have hC : DenseRange (Subtype.val : C → C(G, ℂ)) := by
    rw [DenseRange, Subtype.range_coe]
    exact dense_irrepCoefficientSpan_compactHausdorff μ
  have hCU : C ≤ U.comap A.toLinearMap := by
    change irrepCoefficientSpan ≤ U.comap A.toLinearMap
    rw [irrepCoefficientSpan]
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨a,i,j⟩,rfl⟩
    change quotientToL2 H μ (cosetAverage H (normalizedCoefficient a i j)) ∈ U
    rw [cosetAverage_normalizedCoefficient, normalizedFixedCoefficient_expansion, map_sum]
    refine U.sum_mem (fun k _ => ?_)
    rw [map_smul]
    refine U.smul_mem _ ?_
    let r : HomogeneousRow H := ⟨a,k⟩
    apply Submodule.mem_iSup_of_mem r
    exact ⟨EuclideanSpace.basisFun (Fin a.dimension) ℂ j, rfl⟩
  have hDense : Dense (U : Set (Lp ℂ 2 (homogeneousMeasure H μ))) := by
    refine (hA.comp hC A.continuous).mono ?_
    rintro z ⟨⟨F,hF⟩,rfl⟩
    exact hCU hF
  have hTop : U.topologicalClosure = ⊤ := by
    apply SetLike.coe_injective
    rw [Submodule.topologicalClosure_coe, Submodule.top_coe]
    exact dense_iff_closure_eq.mp hDense
  exact le_of_eq hTop.symm


end Sum

end TruthMines.Core.MeasureTheory.GaugeTheory.CompactHarmonic.Homogeneous
