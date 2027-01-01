/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ComponentSectionCycle
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowCodimension

/-! # Degree of the actual fundamental intersection with a section
The pure generic-degree hypothesis grades every term in the genuine
multiplicity-weighted fundamental cycle, without requiring reducedness. -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace Order Module IsLocalRing
open scoped Classical
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
universe u
variable {X : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian X] {M N : X.Modules}
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local instance : Fintype (genericPoints X) :=
  (genericPoints.finite NoetherianSpace.finite_irreducibleComponents).fintype

theorem fundamentalSectionIntersection_mem (δ : CycleDimensionFunction X) (d : ℤ)
    (hd : ∀ η : genericPoints X, δ.dim η.val = d) (hM : IsRankOneSchemeModule M)
    (s : Γ(M,⊤)) (h : ∀ η, sectionOnComponent s η ≠ 0) :
    fundamentalSectionIntersection hM s h ∈ degreeCycles δ (d-1) := by
  unfold fundamentalSectionIntersection
  apply (degreeCycles δ (d-1)).sum_mem
  intro η _
  apply (degreeCycles δ (d-1)).zsmul_mem
  let W := pointClosure X η.val
  let δW := δ.onClosed W.inclusion
  let D := sectionZeroCartier (isRankOneSchemeModule_pullback W.inclusion hM) (sectionOnComponent s η) (h η)
  have hdim : δW.dim (genericPoint W.carrier) = d :=
    (congrArg δ.dim (pointClosure_generic η.val)).trans (hd η)
  have hW := cartierWeilCycle_mem W.carrier δW D
  rw [hdim] at hW
  exact (closedGradedPush W.inclusion δ (d-1) ⟨_,hW⟩).2

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
