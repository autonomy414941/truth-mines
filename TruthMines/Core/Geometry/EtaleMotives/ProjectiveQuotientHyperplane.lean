/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.ProjectiveLineKernelEquation
public import TruthMines.Core.Geometry.EtaleMotives.ProjectiveHyperplaneEquation
public import TruthMines.Core.Geometry.EtaleMotives.RelativeTautologicalSections

/-! # Scheme-theoretic hyperplane of a kernel line

The locally computed divisor is an equality of the quasi-coherent ideals,
not just an equality of closed sets. Every linear quotient with a kernel
line is covered, not only projections away from a chosen trivial summand. -/
open TruthMines.Core.AlgebraicGeometry.VectorBundle.SymmetricChart (sectionRing sectionModule)
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SymmetricAlgebra
open TruthMines.Core.Algebra.SymmetricGrading
open TruthMines.Core.Geometry.EtaleMotives.VectorTotalSpace
namespace TruthMines.Core.Geometry.EtaleMotives.Projectivization.Quotient
open Relative
universe u
variable {X : Scheme.{u}} (S : ShortComplex X.Modules) (h : S.ShortExact)
variable {e f : ℕ} (he : HasLocalFrames S.X₂ e) (hf : HasLocalFrames S.X₃ f)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A frame of the kernel line identifies the quotient closed subscheme
with the exact zero of the linear section of the actual twisting sheaf. -/
theorem chart_zero_ideal {U : X.Opens} (a : OpenModuleFrame S.X₁ U)
    (A : Index S.X₂ S.X₃ e f) (hA : A.tgt.val.val ≤ U)
    [AlgebraicGeometry.IsNoetherian (affineProjectivization (sectionRing S.X₂ e A.tgt) (sectionModule S.X₂ e A.tgt))] :
    letI := h.epi_g
    let v := degreeOne S.X₂ e A.tgt
    let G := gradedPiece (sectionRing S.X₂ e A.tgt) (sectionModule S.X₂ e A.tgt)
    sectionZeroIdeal (ProjTwist.isLine G v (generator_cover _ _) 1)
      (ProjTwist.polynomialSection G 1 (op ⊤) (v (equationVector S a hA))) =
        (chart he hf S.g A).ker := by
  let v := degreeOne S.X₂ e A.tgt
  have := h.epi_g
  exact ProjTwist.zeroIdeal_eq_projective_kernel v (generator_cover _ _)
    (linearGraded (sections S.g A.tgt.val.val))
    (linearGraded_surjective _ (sections_surjective he hf S.g A.tgt.val))
    (v (equationVector S a hA)) (lineKernel_projectiveEquation S h he hf a A hA)

end TruthMines.Core.Geometry.EtaleMotives.Projectivization.Quotient
