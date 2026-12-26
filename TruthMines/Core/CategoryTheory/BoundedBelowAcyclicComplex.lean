/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.CategoryTheory.BoundedAcyclicComplex
public import TruthMines.Core.CategoryTheory.DerivedFunctorConnectivity
import all Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus

/-! The classical acyclic resolution criterion: an arbitrary actual
bounded-below complex of right acyclic objects computes the native
total right derived functor, by comparison in each fixed degree with
a finite brutal upper truncation. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open HomologicalComplex

namespace TruthMines.Core.CategoryTheory

universe u v u' v' w w'

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
variable {D : Type u'} [Category.{v'} D] [Abelian D] [HasDerivedCategory.{w'} D]
variable (F : C ⥤ D) [F.Additive] [EnoughInjectives C]

set_option backward.isDefEq.respectTransparency false

/-- The underived homotopy-functor calculation identifies on the
actual complex with the localized termwise application. -/
def localizedMappedComplexIso (K : CochainComplex.Plus C) :
    (F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).obj
      ((HomotopyCategory.Plus.quotient C).obj K) ≅
    DerivedCategory.Plus.Q.obj (F.mapCochainComplexPlus.obj K) :=
  DerivedCategory.Plus.Qh.mapIso (F.quotientCompMapHomotopyCategoryPlusIso.app K) ≪≫
    (DerivedCategory.Plus.quotientCompQhIso D).app (F.mapCochainComplexPlus.obj K)

omit [HasDerivedCategory C] [EnoughInjectives C] in
/-- Connectivity of the underived calculation for a strictly
bounded-below complex. -/
theorem localizedMappedComplex_isGE (K : CochainComplex.Plus C) (n : ℤ)
    [K.obj.IsStrictlyGE n] :
    ((F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).obj
      ((HomotopyCategory.Plus.quotient C).obj K)).IsGE n := by
  let _ : (DerivedCategory.Plus.Q.obj (F.mapCochainComplexPlus.obj K)).IsGE n := by
    rw [← DerivedCategory.Plus.isGE_ι_obj_iff]
    change (DerivedCategory.Q.obj ((F.mapHomologicalComplex (.up ℤ)).obj K.obj)).IsGE n
    let _ : CochainComplex.IsStrictlyGE ((F.mapHomologicalComplex (.up ℤ)).obj K.obj) n := by
      infer_instance
    infer_instance
  exact (DerivedCategory.Plus.TStructure.t (C := D)).isGE_of_iso
    (localizedMappedComplexIso F K).symm n

/-- Connectivity of the genuinely derived calculation for the same
complex. The existing total-derived connectivity theorem is reused. -/
theorem localizedDerivedComplex_isGE (K : CochainComplex.Plus C) (n : ℤ)
    [K.obj.IsStrictlyGE n] :
    ((DerivedCategory.Plus.Qh ⋙ F.rightDerivedFunctorPlus).obj
      ((HomotopyCategory.Plus.quotient C).obj K)).IsGE n := by
  let _ : (DerivedCategory.Plus.Q.obj K).IsGE n := by
    rw [← DerivedCategory.Plus.isGE_ι_obj_iff]
    change (DerivedCategory.Q.obj K.obj).IsGE n
    infer_instance
  let e := (DerivedCategory.Plus.quotientCompQhIso C).app K
  let _ : (DerivedCategory.Plus.Qh.obj ((HomotopyCategory.Plus.quotient C).obj K)).IsGE n :=
    (DerivedCategory.Plus.TStructure.t (C := C)).isGE_of_iso e.symm n
  exact rightDerivedPlus_isGE F _ n

/-- If the first object of a distinguished triangle is cohomologically
above degree n+1, the second-to-third map is an isomorphism on the
actual n-th homology. -/
theorem boundedDerivedHomology_mor₂_isIso (T : Triangle (DerivedCategory.Plus D))
    (hT : T ∈ distTriang _) (n : ℤ) [T.obj₁.IsGE (n+2)] :
    IsIso ((DerivedCategory.Plus.homologyFunctor D n).map T.mor₂) := by
  let H := DerivedCategory.Plus.homologyFunctor D 0
  have hz := DerivedCategory.Plus.isZero_homology_of_isGE T.obj₁ (n+2) n (by omega)
  have hz' := DerivedCategory.Plus.isZero_homology_of_isGE T.obj₁ (n+2) (n+1) (by omega)
  let _ : Mono ((H.shift n).map T.mor₂) :=
    (H.homologySequence_mono_shift_map_mor₂_iff T hT n).2 (hz.eq_of_src _ _)
  let _ : Epi ((H.shift n).map T.mor₂) :=
    (H.homologySequence_epi_shift_map_mor₂_iff T hT n (n+1) rfl).2 (hz'.eq_of_tgt _ _)
  change IsIso ((H.shift n).map T.mor₂)
  exact isIso_of_mono_of_epi _

/-- Every actual bounded-below termwise right acyclic complex computes
the native total right derived functor. This is not a bounded-complex
statement: in degree n the finite truncation at n+1 suffices, because
both underived and derived calculations of the removed tail vanish
in degrees n and n+1. -/
theorem computesRightDerived_of_boundedBelow (K : CochainComplex.Plus C)
    (h : ∀ j, RightDerivedAcyclic F (K.obj.X j)) :
    ComputesRightDerived F ((HomotopyCategory.Plus.quotient C).obj K) := by
  let τ := F.rightDerivedFunctorPlusUnith
  change IsIso (τ.app ((HomotopyCategory.Plus.quotient C).obj K))
  rw [DerivedCategory.Plus.isIso_iff]
  intro n
  let A := F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh
  let B := DerivedCategory.Plus.Qh ⋙ F.rightDerivedFunctorPlus
  let H := DerivedCategory.Plus.homologyFunctor D n
  obtain ⟨m,hm⟩ := K.property
  let _ : K.obj.IsStrictlyGE m := hm
  let L := brutalLEPlus K (n+1)
  let U := brutalGEPlus K ((n+1)+1)
  let l : ℕ := (n+2-m).toNat
  have hlo : L.obj.IsStrictlyGE m := by dsimp [L,brutalLEPlus]; infer_instance
  have hhi : L.obj.IsStrictlyLE (m+(l : ℤ)-1) := by
    let _ : L.obj.IsStrictlyLE (n+1) := by dsimp [L,brutalLEPlus]; infer_instance
    apply CochainComplex.isStrictlyLE_of_le L.obj (n+1) _
    dsimp [l]
    omega
  have hL := computesRightDerived_of_bounded F m l L hlo hhi
    (rightDerivedAcyclic_brutalLE F K (n+1) h)
  let T := brutalTruncationTrianglePlus K (n+1)
  have hT := brutalTruncationTrianglePlus_distinguished K (n+1)
  let _ : U.obj.IsStrictlyGE (n+2) := by
    have hu' : U.obj.IsStrictlyGE (n+1+1) := by dsimp [U,brutalGEPlus]; infer_instance
    convert hu' using 1; omega
  let _ : (A.mapTriangle.obj T).obj₁.IsGE (n+2) := localizedMappedComplex_isGE F U (n+2)
  let _ : (B.mapTriangle.obj T).obj₁.IsGE (n+2) := localizedDerivedComplex_isGE F U (n+2)
  let _ : IsIso (H.map (A.map T.mor₂)) :=
    boundedDerivedHomology_mor₂_isIso (A.mapTriangle.obj T) (A.map_distinguished _ hT) n
  let _ : IsIso (H.map (B.map T.mor₂)) :=
    boundedDerivedHomology_mor₂_isIso (B.mapTriangle.obj T) (B.map_distinguished _ hT) n
  let _ : IsIso (τ.app T.obj₃) := hL
  have eq := congrArg (fun f => H.map f) (τ.naturality T.mor₂)
  rw [H.map_comp, H.map_comp] at eq
  have hcomp : IsIso (H.map (τ.app T.obj₂) ≫ H.map (B.map T.mor₂)) := by
    rw [← eq]
    change IsIso (H.map (A.map T.mor₂) ≫ H.map (τ.app T.obj₃))
    infer_instance
  change IsIso (H.map (τ.app T.obj₂))
  exact (isIso_comp_right_iff _ _).1 hcomp

/-- The same criterion for a termwise mapped complex in the
native homotopy category, using its canonical map/quotient comparison. -/
theorem computesRightDerived_of_mappedAcyclicTerms
    {B : Type*} [Category B] [Abelian B] (G : B ⥤ C) [G.Additive]
    (K : CochainComplex.Plus B)
    (h : ∀ j, RightDerivedAcyclic F (G.obj (K.obj.X j))) :
    ComputesRightDerived F (G.mapHomotopyCategoryPlus.obj
      ((HomotopyCategory.Plus.quotient B).obj K)) :=
  computesRightDerived_of_iso F (G.quotientCompMapHomotopyCategoryPlusIso.app K).symm
    (computesRightDerived_of_boundedBelow F (G.mapCochainComplexPlus.obj K) h)

/-- The native homotopy localization comparison and the native
cochain localization comparison have equivalent isomorphism
conditions. The formula is Mathlib's existing public unit-app
comparison; importing its implementation keeps the proof-valued
associator transports in that formula available to the kernel. -/
theorem rightDerivedPlusUnit_isIso_iff_computes (K : CochainComplex.Plus C) :
    IsIso (F.rightDerivedFunctorPlusUnit.app K) ↔
      ComputesRightDerived F ((HomotopyCategory.Plus.quotient C).obj K) := by
  rw [Functor.rightDerivedFunctorPlusUnit_app]
  change _ ↔ IsIso (F.rightDerivedFunctorPlusUnith.app
    ((HomotopyCategory.Plus.quotient C).obj K))
  let a := (DerivedCategory.Plus.quotientCompQhIso D).inv.app (F.mapCochainComplexPlus.obj K)
  let b := DerivedCategory.Plus.Qh.map (F.quotientCompMapHomotopyCategoryPlusIso.inv.app K)
  let c := F.rightDerivedFunctorPlusUnith.app ((HomotopyCategory.Plus.quotient C).obj K)
  let d := F.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.quotientCompQhIso C).hom.app K)
  change IsIso (a ≫ b ≫ c ≫ d) ↔ IsIso c
  let _ : IsIso a := by dsimp [a]; infer_instance
  let _ : IsIso b := by dsimp [b]; infer_instance
  let _ : IsIso d := by dsimp [d]; infer_instance
  exact (isIso_comp_left_iff a _).trans ((isIso_comp_left_iff b _).trans
    (isIso_comp_right_iff c d))

end TruthMines.Core.CategoryTheory
