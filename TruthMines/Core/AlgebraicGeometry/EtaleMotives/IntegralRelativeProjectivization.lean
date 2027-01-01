/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.RelativeProjectiveBundle
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.RelativeTautologicalSections
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveHyperplaneChern
public import Mathlib.Topology.Sets.OpenCover

/-! # Integrality of the projectivization of a vector bundle

For an integral base and a locally free sheaf of any positive finite rank,
the actual glued projective bundle is integral. Nonempty framed affine
charts are integral projective spectra and their images always intersect. -/
open TruthMines.Core.AlgebraicGeometry.VectorBundle.SymmetricChart (sectionRing sectionModule localBasis)
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite SymmetricAlgebra
open TruthMines.Core.Algebra.SymmetricGrading
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization.Relative
universe u
variable {X : Scheme.{u}} [IsIntegral X] (E : X.Modules) (n : ℕ) (he : HasLocalFrames E (n+1))
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private abbrev Good := {U : FramedAffine E (n+1) // Nonempty U.val.val}

private theorem chart_integral (U : Good E n) : IsIntegral
    (affineProjectivization (sectionRing E (n+1) U.val) (sectionModule E (n+1) U.val)) := by
  let V := U.val
  let R := sectionRing E (n+1) V
  let M := sectionModule E (n+1) V
  let b := localBasis E (n+1) (le_refl V)
  let i : ULift.{u} (Fin (n+1)) := ⟨0⟩
  have : Nonempty V.val.val := U.prop
  have : IsDomain R := IsIntegral.component_integral V.val.val
  have : Module.Free R M := Module.Free.of_basis b
  let a := degreeOne E (n+1) V (b i)
  have ha : a.val ≠ 0 := by
    intro hz
    have e := congrArg (SymmetricAlgebra.equivMvPolynomial b) hz
    change SymmetricAlgebra.equivMvPolynomial b (ι R M (b i)) = SymmetricAlgebra.equivMvPolynomial b 0 at e
    rw [equivMvPolynomial_ι_apply,map_zero] at e
    exact MvPolynomial.X_ne_zero i e
  exact ProjTwist.integral_of_positive_form (gradedPiece R M) Nat.zero_lt_one a ha

private def inhabitedCover : (projectivization E (n+1) he).OpenCover where
  I₀ := Good E n
  X U := affineProjectivization (sectionRing E (n+1) U.val) (sectionModule E (n+1) U.val)
  f U := chartIn E (n+1) he U.val
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x ↦ ?_,inferInstance⟩
    let π := projection E (n+1) he
    obtain ⟨_,⟨U,rfl⟩,hx,_⟩ := Opens.isBasis_iff_nbhd.mp (isBasis_framedAffines E (n+1) he) (Opens.mem_top (π x))
    refine ⟨⟨U,⟨⟨π x,hx⟩⟩⟩,?_⟩
    change x ∈ (chartIn E (n+1) he U).opensRange
    rw [chartRange]; exact hx

private theorem overlap (U V : Good E n) : ¬Disjoint
    (chartIn E (n+1) he U.val).opensRange (chartIn E (n+1) he V.val).opensRange := by
  let π := projection E (n+1) he
  let x := genericPoint X
  have hx : x ∈ U.val.val.val ⊓ V.val.val.val :=
    ⟨nonemptyPointGenericOpen _ U.prop,nonemptyPointGenericOpen _ V.prop⟩
  obtain ⟨_,⟨W,rfl⟩,hW,hWV⟩ := Opens.isBasis_iff_nbhd.mp (isBasis_framedAffines E (n+1) he) hx
  let A : Good E n := ⟨W,⟨⟨x,hW⟩⟩⟩
  have hA := chart_integral E n A
  let T := affineProjectivization (sectionRing E (n+1) W) (sectionModule E (n+1) W)
  have : Nonempty T := hA.nonempty
  let z : T := Classical.arbitrary T
  let j := chartIn E (n+1) he W
  have hz : π (j z) ∈ W.val.val := by
    change j z ∈ (projection E (n+1) he ⁻¹ᵁ W.val.val)
    rw [←chartRange]; exact ⟨z,rfl⟩
  have huv := hWV hz
  rw [chartRange,chartRange]
  intro hd
  have hmem : j z ∈ (π ⁻¹ᵁ U.val.val.val) ⊓ (π ⁻¹ᵁ V.val.val.val) := ⟨huv.1,huv.2⟩
  change Disjoint (π ⁻¹ᵁ U.val.val.val) (π ⁻¹ᵁ V.val.val.val) at hd
  exact hd.le_bot hmem

/-- Stacks Project, projective bundles: over an integral scheme the
projectivization of a positive-rank vector bundle is integral. -/
theorem projectivization_integral : IsIntegral (projectivization E (n+1) he) := by
  let P := projectivization E (n+1) he
  let C := inhabitedCover E n he
  have src (i : C.I₀) : IsIntegral (C.X i) := chart_integral E n i
  have (i : C.I₀) : IsReduced (C.X i) := @isReduced_of_isIntegral _ (src i)
  have red : IsReduced P := IsReduced.of_openCover P C
  have hp : PreirreducibleSpace P := by
    apply PreirreducibleSpace.of_isOpenCover _ C.isOpenCover_opensRange
    · intro i
      let f := C.f i
      have : IrreducibleSpace (C.X i) := @irreducibleSpace_of_isIntegral _ (src i)
      exact f.isoOpensRange.hom.surjective.preirreducibleSpace f.isoOpensRange.hom.continuous
    · intro i j _; exact overlap E n he i j
  have hn : Nonempty P := by
    let x := genericPoint X
    obtain ⟨_,⟨U,rfl⟩,hx,_⟩ := Opens.isBasis_iff_nbhd.mp (isBasis_framedAffines E (n+1) he) (Opens.mem_top x)
    let A : Good E n := ⟨U,⟨⟨x,hx⟩⟩⟩
    exact (src A).nonempty.map (C.f A)
  have : IrreducibleSpace P := ⟨hn⟩
  exact isIntegral_of_irreducibleSpace_of_isReduced _

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization.Relative
