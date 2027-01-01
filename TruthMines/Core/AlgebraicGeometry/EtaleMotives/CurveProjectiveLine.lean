/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.CurveProjectiveLineChart
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.FunctionField

/-! # The proper integral projective line over an arbitrary coefficient field
The two standard affine charts are the actual affine polynomial line over the field.
They are used to compute the principal cycle of the coordinate on a genuine proper scheme. -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory HomogeneousLocalization
open scoped Polynomial

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush.ProjectiveLine

universe u
variable (K : Type u) [Field K]
attribute [local instance] MvPolynomial.gradedAlgebra

abbrev lineScheme := Proj (grading K)
abbrev affineScheme := Spec (.of K[X])
abbrev baseScheme := Spec (.of K)

private theorem variables_adjoin :
    Algebra.adjoin (grading K 0) (Set.range (variableAt K)) = ⊤ := by
  apply eq_top_iff.mpr
  intro p hpTop
  clear hpTop
  induction p using MvPolynomial.induction_on with
  | C a => exact (Algebra.adjoin (grading K 0) (Set.range (variableAt K))).algebraMap_mem (scalarZero K a)
  | add p q hp hq => exact add_mem hp hq
  | mul_X p i hp => exact mul_mem hp (Algebra.subset_adjoin ⟨i,rfl⟩)

private instance gradeFinite : Algebra.FiniteType (grading K 0) (Binary K) := by
  classical
  refine ⟨⟨Finset.univ.image (variableAt K),?_⟩⟩
  simpa only [Finset.coe_image,Finset.coe_univ,Set.image_univ] using variables_adjoin K

/-- The actual structural morphism of the projective line. -/
def toBase : lineScheme K ⟶ baseScheme K :=
  Proj.toSpecZero (grading K) ≫ Spec.map (CommRingCat.ofHom (scalarZero K))

instance : IsProper (toBase K) := by
  let : IsIso (CommRingCat.ofHom (scalarZero K)) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (scalarZero_bijective K)
  unfold toBase
  infer_instance

instance : _root_.AlgebraicGeometry.IsNoetherian (lineScheme K) := by
  have := LocallyOfFiniteType.isLocallyNoetherian (toBase K)
  have := QuasiCompact.compactSpace_of_compactSpace (toBase K)
  constructor

abbrev chartIso (b : Bool) : affineScheme K ≅ Spec (.of (Chart K b)) :=
  Scheme.Spec.mapIso (chartEquiv K b).toCommRingCatIso.op

abbrev openOfChart (b : Bool) := Proj.basicOpen (grading K) (variableAt K b)

def openChartIso (b : Bool) : (openOfChart K b).toScheme ≅ affineScheme K :=
  Proj.basicOpenIsoSpec (grading K) _ (MvPolynomial.isHomogeneous_X K b) zero_lt_one ≪≫ (chartIso K b).symm

def chartMap (b : Bool) : affineScheme K ⟶ lineScheme K :=
  (openChartIso K b).inv ≫ (openOfChart K b).ι

instance (b : Bool) : IsOpenImmersion (chartMap K b) := by
  unfold chartMap
  infer_instance

theorem chartMap_range (b : Bool) : (chartMap K b).opensRange =
    Proj.basicOpen (grading K) (variableAt K b) :=
  (Scheme.Hom.opensRange_comp_of_isIso (openChartIso K b).inv (openOfChart K b).ι).trans (openOfChart K b).opensRange_ι


theorem charts_cover : ⨆ b, Proj.basicOpen (grading K) (variableAt K b) = ⊤ :=
  Proj.iSup_basicOpen_eq_top' _ _ (fun i ↦ ⟨1,MvPolynomial.isHomogeneous_X K i⟩) (variables_adjoin K)


private theorem line_reduced : IsReduced (lineScheme K) := by
  let 𝒰 := (lineScheme K).openCoverOfIsOpenCover (openOfChart K) (charts_cover K)
  apply (IsReduced.iff_of_openCover _ 𝒰).mpr
  intro i
  change IsReduced (openOfChart K i).toScheme
  exact ObjectProperty.IsClosedUnderIsomorphisms.of_iso (P := IsReduced) (openChartIso K i).symm inferInstance

/-- The homogeneous zero prime is a relevant point; its closure is all of the projective line. -/
def homogeneousGeneric : ProjectiveSpectrum (grading K) where
  asHomogeneousIdeal := ⊥
  isPrime := Ideal.isPrime_bot
  not_irrelevant_le h := by
    have hb := h (HomogeneousIdeal.mem_irrelevant_of_mem (grading K) zero_lt_one
      (MvPolynomial.isHomogeneous_X K false))
    exact MvPolynomial.X_ne_zero false (show MvPolynomial.X false = 0 from hb)

private theorem line_irreducible : IrreducibleSpace (lineScheme K) := by
  apply (irreducibleSpace_def _).mpr
  let x := homogeneousGeneric K
  have hc : closure ({x} : Set (ProjectiveSpectrum (grading K))) = Set.univ :=
    Set.eq_univ_of_forall fun y ↦ (ProjectiveSpectrum.le_iff_mem_closure (grading K) x y).mp (show x.asHomogeneousIdeal ≤ _ from bot_le)
  change IsIrreducible (Set.univ : Set (ProjectiveSpectrum (grading K)))
  rw [← hc]
  exact (isIrreducible_singleton (x := x)).closure

instance : IsIntegral (lineScheme K) := (isIntegral_iff_irreducibleSpace_and_isReduced _).mpr
  ⟨line_irreducible K,line_reduced K⟩

theorem chartMap_eq_away (b : Bool) : chartMap K b =
    (chartIso K b).hom ≫ Proj.awayι (grading K) _ (MvPolynomial.isHomogeneous_X K b) zero_lt_one := by
  simp only [chartMap,openChartIso,Iso.trans_inv,Iso.symm_inv,Category.assoc,Proj.awayι]

theorem chartMap_toBase (b : Bool) : chartMap K b ≫ toBase K =
    Spec.map (CommRingCat.ofHom (Polynomial.C : K →+* K[X])) := by
  rw [chartMap_eq_away,toBase,Category.assoc,Proj.awayι_toSpecZero_assoc (grading K) (variableAt K b)
    (MvPolynomial.isHomogeneous_X K b) zero_lt_one]
  change Spec.map (CommRingCat.ofHom (chartEquiv K b).toRingHom) ≫ _ = _
  simp only [← Spec.map_comp,← CommRingCat.ofHom_comp]
  apply congrArg (fun h : K →+* K[X] ↦ Spec.map (CommRingCat.ofHom h))
  apply RingHom.ext
  intro a
  exact chartEquiv_scalar K b a

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush.ProjectiveLine
