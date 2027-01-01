/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity.SpatialCharts
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.AffineFamily

/-! # The affine cover of the blowup at zero time

The extended deformation scheme is the actual standard time-open of the
blowup, over the affine time-axis. It and the original-generator charts
cover the blowup even for an infinitely generated centre. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory Polynomial
open scoped Polynomial
namespace TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation (deformationScheme polynomialTime)
universe u
variable {R : Type u} [CommRing R] (I : Ideal R)
local notation "J" => center I
local notation "tJ" => timeGenerator I

def timeOpenIso : (Proj.basicOpen (reesPiece J) (parameter J tJ)).toScheme ≅
    deformationScheme I :=
  chartIso J tJ ≪≫ (Scheme.Spec.mapIso (timeChartEquiv I).toCommRingCatIso.op).symm

def deformationInclusion : deformationScheme I ⟶ overAffine J :=
  (Scheme.Spec.mapIso (timeChartEquiv I).toCommRingCatIso.op).hom ≫ chartInclusion J tJ

instance : IsOpenImmersion (deformationInclusion I) := by
  unfold deformationInclusion
  infer_instance

theorem deformationInclusion_range :
    (deformationInclusion I).opensRange = Proj.basicOpen (reesPiece J) (parameter J tJ) :=
  (Scheme.Hom.opensRange_comp_of_isIso _ _).trans (chartInclusion_range J tJ)

theorem deformationInclusion_projection :
    deformationInclusion I ≫ blowupProjection J = Spec.map (CommRingCat.ofHom (polynomialTime I)) := by
  rw [deformationInclusion,Category.assoc,chartInclusion_projection]
  change Spec.map (CommRingCat.ofHom (comparison I)) ≫
    Spec.map (CommRingCat.ofHom (algebraMap R[X] _)) = _
  rw [← Spec.map_comp,← CommRingCat.ofHom_comp]
  exact congrArg (fun f : R[X] →+* _ ↦ Spec.map (CommRingCat.ofHom f))
    (RingHom.ext (comparison_base I))

private theorem parameter_sum (b : J) :
    ∃ (a : I) (q : R[X]), parameter J b = parameter J (spatialGenerator I a) +
      algebraMap R[X] (reesAlgebra J) q * parameter J tJ := by
  have hbase (v : R[X]) (h : v ∈ J) : v.eval 0 ∈ I := by
    rwa [center_eq_comap_eval_zero] at h
  let a : I := ⟨b.val.eval 0,hbase _ b.property⟩
  obtain ⟨q,hq⟩ : X ∣ b.val - C (b.val.eval 0) := by
    rw [Polynomial.X_dvd_iff,Polynomial.coeff_zero_eq_eval_zero]
    simp
  refine ⟨a,q,Subtype.ext ?_⟩
  change monomial 1 b.val = monomial 1 (C (b.val.eval 0)) +
    C q * monomial 1 (X : R[X])
  rw [C_mul_monomial,←map_add]
  exact congrArg (monomial 1) (by rw [mul_comm,← hq]; abel)

/-- These specific charts cover the entire actual scheme, not just its
part over the complement of the closed centre. -/
theorem deformationCharts_cover :
    (deformationInclusion I).opensRange ⊔
      (⨆ a : I, (chartInclusion J (spatialGenerator I a)).opensRange) = ⊤ := by
  classical
  rw [deformationInclusion_range]
  simp only [chartInclusion_range]
  apply top_le_iff.mp
  intro x hx
  rw [← affineCharts_cover J] at hx
  obtain ⟨b,hb⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  rw [Proj.mem_basicOpen] at hb
  rw [TopologicalSpace.Opens.mem_sup,TopologicalSpace.Opens.mem_iSup]
  by_contra! h
  obtain ⟨a,q,eq⟩ := parameter_sum I b
  rw [eq] at hb
  simp only [Proj.mem_basicOpen,Decidable.not_not] at h
  exact hb (x.asHomogeneousIdeal.toIdeal.add_mem (h.2 a)
    (x.asHomogeneousIdeal.toIdeal.mul_mem_left _ h.1))

end TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
