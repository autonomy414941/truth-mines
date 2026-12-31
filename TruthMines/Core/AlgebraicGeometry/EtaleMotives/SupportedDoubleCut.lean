/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.PrincipalDoubleCutCycles

/-! # Equality on the common zero scheme for arbitrary integer cycles
The equality is taken in the Chow group of the common zero scheme, not after
a further pushforward to the original ambient scheme. It holds on nonreduced
schemes as well as for components on which either equation vanishes. -/
open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.SingularTame
@[expose] public noncomputable section
universe u
variable {X : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian X]

def supportedDoubleCut {D : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian D] (i : D ⟶ X) [IsClosedImmersion i]
    (a b : Γ(X,⊤)) (δ : CycleDimensionFunction X) (n : ℤ) :
    degreeCycles δ (n+1+1) →+ ChowGroup (δ.onClosed i) n :=
  (QuotientAddGroup.mk' _).comp ((restrictGraded (δ.onClosed i) δ n ⟨i,i.isClosedEmbedding.injective⟩ (fun _ ↦ rfl)).comp
    ((gradedScalarCut a δ n).comp (gradedScalarCut b δ (n+1))))

variable {k : Type u} [Field k] (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s]
variable (a b : Γ(X,⊤))
local notation "j" => Scheme.IdealSheafData.subschemeι (jointZeroIdeal a b)
include s in
theorem supportedDoubleCut_comm (δ : CycleDimensionFunction X) (n : ℤ) :
    letI := noetherian_of_immersion (j)
    supportedDoubleCut (j) a b δ n = supportedDoubleCut (j) b a δ n := by
  letI := noetherian_of_immersion (j)
  apply degreeHom_ext_on_points
  intro x hx
  have hn : δ.dim x - 2 = n := by omega
  have hr := scalarCut_pair_supported_point s a b δ x
  rw [hn] at hr
  obtain ⟨c,hc,hval⟩ := hr
  let Q := QuotientAddGroup.mk' (rationalEquivalences (δ.onClosed (j)) n)
  apply sub_eq_zero.mp
  change Q _ - Q _ = 0
  rw [←map_sub]
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  convert hc using 1
  apply Subtype.ext
  change cycleRestrict _ _ - cycleRestrict _ _ = c.val
  rw [hval,map_sub]
  rfl
end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.SingularTame
