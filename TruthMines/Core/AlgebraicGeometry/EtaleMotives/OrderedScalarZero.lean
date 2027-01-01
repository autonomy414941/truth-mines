/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.SupportedDoubleCut

/-! # The simultaneous zero scheme and successive scalar zero schemes
The comparison is over the ambient scheme and preserves nilpotent structure. -/
open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.SingularTame
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
attribute [local instance] topOpenNonempty
set_option quotPrecheck false
variable {X T : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian X]
local notation "Z(" a ")" => sectionZeroScheme scalarLineRankOne (scalarLineSection a)
local notation "j(" a ")" => sectionZeroImmersion scalarLineRankOne (scalarLineSection a)

local instance (a : Γ(X,⊤)) : _root_.AlgebraicGeometry.IsNoetherian (Z(a)) := noetherian_of_immersion (j(a))

theorem scalarZero_kernel_test (a : Γ(X,⊤)) (f : T ⟶ X) [QuasiCompact f] :
    (j(a)).ker ≤ f.ker ↔ f.appTop a = 0 := by
  rw [sectionZeroImmersion,Scheme.IdealSheafData.ker_subschemeι,principalSectionZeroIdeal,
    globalIdeal_le_ker,Ideal.span_singleton_le_iff_mem]
  rfl

private theorem scalarZero_kills (a : Γ(X,⊤)) : (j(a)).appTop a = 0 :=
  (scalarZero_kernel_test a _).mp le_rfl

variable (a b : Γ(X,⊤))
local notation "J" => jointZeroIdeal a b
local notation "I" => (J).subschemeι
local notation "b'" => (j(b)).appTop a
local notation "E" => Z(b')
local notation "q" => j(b') ≫ j(b)

theorem joint_test (f : T ⟶ X) [QuasiCompact f] :
    (I).ker ≤ f.ker ↔ f.appTop a = 0 ∧ f.appTop b = 0 := by
  rw [Scheme.IdealSheafData.ker_subschemeι,jointZeroIdeal,sup_le_iff,globalIdeal_le_ker,
    globalIdeal_le_ker,Ideal.span_singleton_le_iff_mem,Ideal.span_singleton_le_iff_mem]
  rfl

theorem ordered_zero_le : (I).ker ≤ (q).ker := by
  apply (joint_test a b (q)).mpr
  constructor
  · exact scalarZero_kills b'
  · change (j(b')).appTop ((j(b)).appTop b) = 0
    rw [scalarZero_kills,map_zero]

def jointToFirst : (J).subscheme ⟶ Z(b) :=
  IsClosedImmersion.lift (j(b)) (I)
    ((scalarZero_kernel_test b _).mpr (((joint_test a b (I)).mp le_rfl).2))

theorem jointToFirst_fac : jointToFirst a b ≫ j(b) = (I) :=
  IsClosedImmersion.lift_fac ..

theorem joint_next : (j(b')).ker ≤ (jointToFirst a b).ker := by
  letI := noetherian_of_immersion (I)
  apply (scalarZero_kernel_test b' _).mpr
  change (jointToFirst a b ≫ j(b)).appTop a = 0
  rw [jointToFirst_fac]
  exact ((joint_test a b (I)).mp le_rfl).1

/-- Successively imposing `b = 0` and the restriction of `a = 0` gives their
scheme-theoretic common zero locus, over the ambient scheme. -/
def orderedScalarZeroIso : E ≅ (J).subscheme where
  hom := IsClosedImmersion.lift (I) (q) (ordered_zero_le a b)
  inv := IsClosedImmersion.lift (j(b')) (jointToFirst a b) (joint_next a b)
  hom_inv_id := by
    apply (cancel_mono (q)).mp
    simp only [Category.assoc,IsClosedImmersion.lift_fac_assoc, jointToFirst_fac,
      IsClosedImmersion.lift_fac,Category.id_comp]
  inv_hom_id := by
    apply (cancel_mono (I)).mp
    simp only [Category.assoc,IsClosedImmersion.lift_fac,IsClosedImmersion.lift_fac_assoc,
      jointToFirst_fac,Category.id_comp]

@[reassoc (attr := simp)] theorem orderedScalarZeroIso_over :
    (orderedScalarZeroIso a b).hom ≫ (I) = (q) := IsClosedImmersion.lift_fac ..

end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.SingularTame