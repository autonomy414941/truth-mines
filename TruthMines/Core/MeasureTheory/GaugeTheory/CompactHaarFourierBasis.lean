module

public import TruthMines.Core.MeasureTheory.GaugeTheory.CompactGroupPointSeparation
public import TruthMines.Core.MeasureTheory.GaugeTheory.IrreducibleCoefficientAlgebra
public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# The row-wise Peter–Weyl decomposition of Haar L²

The irrep models, normalized coefficients, and Schur pairings are shared
with the finite-graph development. Grouping the coefficients by irrep and
row gives a Hilbert sum of Euclidean spaces, the multiplicity spaces for
integrated right translations.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace TruthMines.Core.MeasureTheory.GaugeTheory.CompactHarmonic

open CompactGraph

variable {G : Type*} [Group G] [TopologicalSpace G]

theorem star_mem_irrepCoefficientSpan {f : C(G, ℂ)}
    (hf : f ∈ irrepCoefficientSpan) : star f ∈ irrepCoefficientSpan := by
  refine Submodule.span_induction
    (p := fun f _ => star f ∈ (irrepCoefficientSpan (G := G))) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨⟨a,i,j⟩, rfl⟩
    have he : normalizedCoefficient a i j =
        irrepCoefficientScale a • finiteMatrixEntry a.representative.matrices
          a.representative.continuous_matrices i j := by ext g; rfl
    change star (normalizedCoefficient a i j) ∈ irrepCoefficientSpan
    rw [he, star_smul]
    exact Submodule.smul_mem _ _
      (star_finiteMatrixEntry_mem_irrepSpan _ _ _ _)
  · simpa only [star_zero] using (irrepCoefficientSpan (G := G)).zero_mem
  · intro x y _ _ hx hy
    rw [star_add]
    exact Submodule.add_mem _ hx hy
  · intro c x _ hx
    rw [star_smul]
    exact Submodule.smul_mem _ _ hx

def irrepCoefficientAlgebra : StarSubalgebra ℂ C(G, ℂ) where
  carrier := (irrepCoefficientSpan (G := G) : Set C(G, ℂ))
  zero_mem' := (irrepCoefficientSpan (G := G)).zero_mem
  one_mem' := one_mem_irrepCoefficientSpan
  add_mem' := (irrepCoefficientSpan (G := G)).add_mem
  mul_mem' := mul_mem_irrepCoefficientSpan
  algebraMap_mem' r := by
    change algebraMap ℂ C(G, ℂ) r ∈ irrepCoefficientSpan
    have hr : r • (1 : C(G, ℂ)) = algebraMap ℂ C(G, ℂ) r := by
      ext g
      change r * 1 = r
      exact mul_one r
    rw [← hr]
    exact Submodule.smul_mem (irrepCoefficientSpan (G := G)) r one_mem_irrepCoefficientSpan
  star_mem' := by
    intro f hf
    change f ∈ irrepCoefficientSpan at hf
    change star f ∈ irrepCoefficientSpan
    exact star_mem_irrepCoefficientSpan hf

variable [CompactSpace G]

omit [CompactSpace G] in
private theorem separating_coefficient_of_matrix {I : Type*} [Fintype I] [DecidableEq I]
    (ρ : G →* Matrix.unitaryGroup I ℂ) (hρ : Continuous ρ) {x y : G}
    (h : ρ x ≠ ρ y) :
    ∃ F ∈ (irrepCoefficientSpan (G := G)), F x ≠ F y := by
  classical
  have hm : (ρ x).1 ≠ (ρ y).1 := fun he => h (Subtype.ext he)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hm
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hi
  exact ⟨finiteMatrixEntry ρ hρ i j, finiteMatrixEntry_mem_irrepSpan ρ hρ i j, hj⟩

private theorem dense_irrepCoefficientSpan_of_separating_coefficients
    (h : ∀ ⦃x y : G⦄, x ≠ y → ∃ F ∈ (irrepCoefficientSpan (G := G)), F x ≠ F y) :
    Dense (irrepCoefficientSpan (G := G) : Set C(G, ℂ)) := by
  have hsep : (irrepCoefficientAlgebra (G := G)).SeparatesPoints := by
    intro x y hxy
    obtain ⟨F,hF,hne⟩ := h hxy
    exact ⟨F, ⟨F, hF, rfl⟩, hne⟩
  have hc : (irrepCoefficientAlgebra (G := G)).topologicalClosure = ⊤ :=
    ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ hsep
  change Dense (irrepCoefficientAlgebra (G := G) : Set C(G, ℂ))
  rw [dense_iff_closure_eq, ← StarSubalgebra.topologicalClosure_coe, hc]
  rfl

theorem dense_irrepCoefficientSpan {I : Type*} [Fintype I] [DecidableEq I]
    (ρ : G →* Matrix.unitaryGroup I ℂ) (hρ : Continuous ρ)
    (hf : Function.Injective ρ) :
    Dense (irrepCoefficientSpan (G := G) : Set C(G, ℂ)) :=
  dense_irrepCoefficientSpan_of_separating_coefficients
    (fun {x y} h => separating_coefficient_of_matrix ρ hρ (fun he : ρ x = ρ y => h (hf he)))

abbrev HaarFourierIndex (G : Type*) [Group G] [TopologicalSpace G] :=
  Σ a : IrrepClass G, Fin a.dimension × Fin a.dimension

abbrev HaarFourierRow (G : Type*) [Group G] [TopologicalSpace G] :=
  Σ a : IrrepClass G, Fin a.dimension

abbrev HaarFourierRowSpace (row : HaarFourierRow G) := EuclideanSpace ℂ (Fin row.1.dimension)

variable [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
variable (μ : Measure G) [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ]

include μ in
/-- Matrix coefficients are uniformly dense for compact Hausdorff
groups, with no faithful finite-dimensional representation assumed. -/
theorem dense_irrepCoefficientSpan_compactHausdorff
    [T2Space G] [Measure.IsMulRightInvariant μ] [μ.WeaklyRegular] :
    Dense (irrepCoefficientSpan (G := G) : Set C(G, ℂ)) := by
  apply dense_irrepCoefficientSpan_of_separating_coefficients
  intro x y hxy
  have h1 : x⁻¹ * y ≠ 1 := by
    intro he
    apply hxy
    calc x = x * (x⁻¹ * y) := by rw [he, mul_one]
      _ = y := mul_inv_cancel_left x y
  obtain ⟨n,ρ,hρ,hn⟩ := exists_unitaryMatrix_detects_ne_one μ (x⁻¹ * y) h1
  apply separating_coefficient_of_matrix ρ hρ
  intro he
  apply hn
  rw [map_mul, map_inv, he, inv_mul_cancel]

def haarFourierAtom (p : HaarFourierIndex G) : HaarL2 μ :=
  haarToL2 μ (normalizedCoefficient p.1 p.2.1 p.2.2)

theorem orthonormal_haarFourierAtom : Orthonormal ℂ (haarFourierAtom μ) := by
  classical
  rw [orthonormal_iff_ite]
  rintro ⟨a, i,j⟩ ⟨b,k,l⟩
  change ⟪ContinuousMap.toLp 2 μ ℂ (normalizedCoefficient a i j),
    ContinuousMap.toLp 2 μ ℂ (normalizedCoefficient b k l)⟫_ℂ = _
  rw [ContinuousMap.inner_toLp]
  change (∫ g, normalizedCoefficient b k l g * star (normalizedCoefficient a i j g) ∂μ) = _
  by_cases h : a = b
  · subst b
    rw [normalizedPairIntegral_self]
    simp [eq_comm]
  · rw [normalizedPairIntegral_ne μ h]
    simp [h]

omit [Measure.IsMulLeftInvariant μ] in
private theorem dense_haarFourierAtom_span_of_dense [μ.WeaklyRegular]
    (hd : Dense (irrepCoefficientSpan (G := G) : Set C(G, ℂ))) :
    Dense (Submodule.span ℂ (Set.range (haarFourierAtom μ)) : Set (HaarL2 μ)) := by
  let C := irrepCoefficientSpan (G := G)
  let L := (haarToL2 μ).toLinearMap
  have h₁ : DenseRange (haarToL2 μ) :=
    ContinuousMap.toLp_denseRange ℂ μ ℂ (by norm_num)
  have h₂ : DenseRange (Subtype.val : C → C(G, ℂ)) := by
    rw [DenseRange, Subtype.range_coe]
    exact hd
  have hmap : Dense (C.map L : Set (HaarL2 μ)) := by
    have hd := h₁.comp h₂ (haarToL2 μ).continuous
    rw [DenseRange] at hd
    convert hd using 1
    ext w
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x,hx⟩, rfl⟩
    · rintro ⟨⟨x,hx⟩,rfl⟩
      exact ⟨x,hx,rfl⟩
  change Dense ((irrepCoefficientSpan (G := G)).map L : Set (HaarL2 μ)) at hmap
  rwa [irrepCoefficientSpan, Submodule.map_span, ← Set.range_comp] at hmap

theorem orthonormal_haarFourierRow (r : HaarFourierRow G) :
    Orthonormal ℂ (fun j => haarFourierAtom μ ⟨r.1,r.2,j⟩) := by
  apply (orthonormal_haarFourierAtom μ).comp
  intro i j h
  simpa using h

omit [Measure.IsMulLeftInvariant μ] in
theorem dense_haarFourierAtom_span [μ.WeaklyRegular] {I : Type*} [Fintype I] [DecidableEq I]
    (ρ : G →* Matrix.unitaryGroup I ℂ) (hρ : Continuous ρ) (hf : Function.Injective ρ) :
    Dense (Submodule.span ℂ (Set.range (haarFourierAtom μ)) : Set (HaarL2 μ)) :=
  dense_haarFourierAtom_span_of_dense μ (dense_irrepCoefficientSpan ρ hρ hf)

def haarFourierEmbed (r : HaarFourierRow G) : HaarFourierRowSpace r →ₗᵢ[ℂ] HaarL2 μ :=
  (orthonormal_haarFourierRow μ r).orthogonalFamily.linearIsometry.comp
    (lpPiLpₗᵢ (fun _ : Fin r.1.dimension => ℂ) ℂ (p := 2)).symm.toLinearIsometry

theorem haarFourierEmbed_apply (r : HaarFourierRow G) (x : HaarFourierRowSpace r) :
    haarFourierEmbed μ r x =
      ∑ j : Fin r.1.dimension, x j • haarFourierAtom μ ⟨r.1,r.2,j⟩ := by
  change (∑' j : Fin r.1.dimension,
    ((lpPiLpₗᵢ (fun _ : Fin r.1.dimension => ℂ) ℂ (p := 2)).symm x) j •
      haarFourierAtom μ ⟨r.1,r.2,j⟩) = _
  rw [tsum_fintype]
  rfl

theorem orthogonalFamily_haarFourierEmbed :
    OrthogonalFamily ℂ HaarFourierRowSpace (haarFourierEmbed μ) := by
  classical
  intro r s hrs x y
  rw [haarFourierEmbed_apply, haarFourierEmbed_apply, sum_inner]
  apply Finset.sum_eq_zero
  intro k _
  rw [inner_sum]
  apply Finset.sum_eq_zero
  intro l _
  have hn : (⟨r.1,r.2,k⟩ : HaarFourierIndex G) ≠ ⟨s.1,s.2,l⟩ := fun h =>
    hrs (congrArg (fun p : HaarFourierIndex G => (⟨p.1,p.2.1⟩ : HaarFourierRow G)) h)
  have hinner := (orthonormal_iff_ite.mp (orthonormal_haarFourierAtom μ))
    ⟨r.1,r.2,k⟩ ⟨s.1,s.2,l⟩
  simp [inner_smul_left, inner_smul_right, hinner, hn]

private theorem isHilbertSum_haarFourier_of_denseAtoms
    (hAtoms : Dense (Submodule.span ℂ (Set.range (haarFourierAtom μ)) : Set (HaarL2 μ))) :
    IsHilbertSum ℂ HaarFourierRowSpace (haarFourierEmbed μ) := by
  classical
  apply IsHilbertSum.mk (orthogonalFamily_haarFourierEmbed μ)
  have hn : Submodule.span ℂ (Set.range (haarFourierAtom μ)) ≤
      ⨆ r : HaarFourierRow G, LinearMap.range (haarFourierEmbed μ r).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨a,i,j⟩,rfl⟩
    let r : HaarFourierRow G := ⟨a,i⟩
    apply Submodule.mem_iSup_of_mem r
    refine ⟨EuclideanSpace.basisFun (Fin a.dimension) ℂ j, ?_⟩
    change haarFourierEmbed μ r _ = _
    rw [haarFourierEmbed_apply]
    simp [r, EuclideanSpace.basisFun_apply, Finset.sum_ite_eq']
  have hd := hAtoms.mono hn
  have ht : (⨆ r : HaarFourierRow G, LinearMap.range
      (haarFourierEmbed μ r).toLinearMap).topologicalClosure = ⊤ := by
    apply SetLike.coe_injective
    rw [Submodule.topologicalClosure_coe, Submodule.top_coe]
    exact dense_iff_closure_eq.mp hd
  exact le_of_eq ht.symm

theorem isHilbertSum_haarFourier [μ.WeaklyRegular] {I : Type*} [Fintype I] [DecidableEq I]
    (ρ : G →* Matrix.unitaryGroup I ℂ) (hρ : Continuous ρ) (hf : Function.Injective ρ) :
    IsHilbertSum ℂ HaarFourierRowSpace (haarFourierEmbed μ) :=
  isHilbertSum_haarFourier_of_denseAtoms μ (dense_haarFourierAtom_span μ ρ hρ hf)

/-- The Peter–Weyl row Hilbert sum whenever the shared coefficients are dense. -/
theorem isHilbertSum_haarFourier_of_dense [μ.WeaklyRegular]
    (hd : Dense (irrepCoefficientSpan (G := G) : Set C(G, ℂ))) :
    IsHilbertSum ℂ HaarFourierRowSpace (haarFourierEmbed μ) :=
  isHilbertSum_haarFourier_of_denseAtoms μ (dense_haarFourierAtom_span_of_dense μ hd)

/-- The row embedding is the single-coordinate inclusion under the
Peter–Weyl Hilbert-sum isometry. -/
theorem haarFourierCoordinates_embed [DecidableEq (HaarFourierRow G)]
    (h : IsHilbertSum ℂ HaarFourierRowSpace (haarFourierEmbed μ))
    (r : HaarFourierRow G) (v : HaarFourierRowSpace r) :
    h.linearIsometryEquiv (haarFourierEmbed μ r v) = lp.single 2 r v := by
  apply h.linearIsometryEquiv.symm.injective
  rw [LinearIsometryEquiv.symm_apply_apply, h.linearIsometryEquiv_symm_apply_single]

/-- Continuous linear maps out of Haar L² are determined by their
actions on all of its Peter–Weyl rows. -/
theorem haarFourierRows_ext {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (h : IsHilbertSum ℂ HaarFourierRowSpace (haarFourierEmbed μ))
    {S T : HaarL2 μ →L[ℂ] H}
    (he : ∀ r (v : HaarFourierRowSpace r),
      S (haarFourierEmbed μ r v) = T (haarFourierEmbed μ r v)) : S = T := by
  apply ContinuousLinearMap.ext
  intro x
  have hs : HasSum (fun r => haarFourierEmbed μ r (h.linearIsometryEquiv x r)) x := by
    simpa only [LinearIsometryEquiv.symm_apply_apply] using
      h.hasSum_linearIsometryEquiv_symm (h.linearIsometryEquiv x)
  have hS := hs.map S.toLinearMap.toAddMonoidHom S.continuous
  have hT := hs.map T.toLinearMap.toAddMonoidHom T.continuous
  calc
    S x = ∑' r, S (haarFourierEmbed μ r (h.linearIsometryEquiv x r)) := hS.tsum_eq.symm
    _ = ∑' r, T (haarFourierEmbed μ r (h.linearIsometryEquiv x r)) := tsum_congr (fun r => he r _)
    _ = T x := hT.tsum_eq

end TruthMines.Core.MeasureTheory.GaugeTheory.CompactHarmonic
