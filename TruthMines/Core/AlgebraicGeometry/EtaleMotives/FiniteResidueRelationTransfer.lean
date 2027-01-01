/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowEnvelopeRelations

/-! # Lifting principal relations after finite residue-field extension

The generic point of an integral subvariety admits a finite, not necessarily
split or separable, lift. Norm of its pulled rational function gives the
precise positive integer multiplier on its principal relation.
-/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
universe u
variable {K : Type u} [Field K] {X Y : Scheme.{u}}
set_option backward.isDefEq.respectTransparency false

/-- Every integral closed subscheme of the target has a proper dominating
integral closed lift of finite generic degree. -/
theorem exists_finite_generic_lift (f : Y ⟶ X) [IsProper f] [_root_.AlgebraicGeometry.Surjective f]
    (Z : IntegralSubscheme X) : ∃ (W : IntegralSubscheme Y) (m : W.carrier ⟶ Z.carrier),
      IsProper m ∧ m (genericPoint W.carrier) = genericPoint Z.carrier ∧
      0 < m.residueDegree (genericPoint W.carrier) ∧ W.inclusion ≫ f = m ≫ Z.inclusion := by
  let q := pullback.snd f Z.inclusion
  let z := finiteResidueLift q (genericPoint Z.carrier)
  obtain ⟨hx,hd⟩ := finiteResidueLift_spec q (genericPoint Z.carrier)
  obtain ⟨W,m,hP,hη,he,comm⟩ := genericLiftClosure f Z z hx
  exact ⟨W,m,hP,hη,he.symm ▸ hd,comm⟩

variable [_root_.AlgebraicGeometry.IsNoetherian X] [_root_.AlgebraicGeometry.IsNoetherian Y]

/-- For each principal generator there is one principal generator upstairs
whose image is a positive integral multiple of the original relation. -/
theorem proper_surjective_lifts_principal_multiple (f : Y ⟶ X) [IsProper f] [_root_.AlgebraicGeometry.Surjective f]
    (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s] (k : ℤ)
    {a : degreeCycles (.ofField s) k} (ha : IsRationalGenerator _ k a) :
    ∃ d : ℕ, 0 < d ∧ ∃ b : degreeCycles (.ofField (f ≫ s)) k, IsRationalGenerator _ k b ∧ gradedPush f _ _ k b = d • a := by
  obtain ⟨Z,hZ,z,hz,rfl⟩ := ha
  obtain ⟨W,m,hmP,hη,hd,comm⟩ := exists_finite_generic_lift f Z
  exact ⟨_,hd,push_lifted_principal f s k Z hZ z hz W m hη hd comm⟩

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
