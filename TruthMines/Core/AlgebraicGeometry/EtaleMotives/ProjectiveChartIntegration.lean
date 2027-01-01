/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveFiberIntegration

/-! # Computing Chern moments in an actual polarized trivialization -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveSpace
universe u
variable (n : ℕ) (k : Type u) [Field k] {P X U : Scheme.{u}} (π : P ⟶ X) (s : X ⟶ Spec (.of k))
  (M : P.Modules) (j : U ⟶ X)

theorem HasPolarizedChart.restriction (H : HasPolarizedChart n k π s M j) :
    ∃ e : (pullback π j : Scheme.{u}) ≅ over (StandardFlag.Index n) k (j ≫ s),
      e.hom ≫ overProjection (StandardFlag.Index n) k (j ≫ s) = pullback.snd π j ∧
      Nonempty ((Scheme.Modules.pullback e.hom).obj (relativeTwist (StandardFlag.Index n) k (j ≫ s)) ≅
        (Scheme.Modules.pullback (pullback.fst π j)).obj M) := by
  obtain ⟨V,l,q,v,A,S,⟨L⟩⟩ := H
  let h := A.isoPullback.inv
  let e := A.isoPullback.symm ≪≫ S.isoPullback
  let p := projection (StandardFlag.Index n) k
  have hfst : e.hom ≫ pullback.fst p (j ≫ s) = h ≫ v := by
    change (h ≫ S.isoPullback.hom) ≫ _ = _
    rw [Category.assoc,S.isoPullback_hom_fst]
  have hl : h ≫ l = pullback.fst π j := A.isoPullback_inv_fst
  refine ⟨e,?_,⟨?_⟩⟩
  · change (h ≫ S.isoPullback.hom) ≫ _ = _
    rw [Category.assoc,S.isoPullback_hom_snd]; exact A.isoPullback_inv_snd
  · exact (Scheme.Modules.pullbackComp _ _).app _ ≪≫ (Scheme.Modules.pullbackCongr hfst).app _ ≪≫
      ((Scheme.Modules.pullbackComp h v).app _).symm ≪≫ (Scheme.Modules.pullback h).mapIso L.symm ≪≫
      (Scheme.Modules.pullbackComp h l).app M ≪≫ (Scheme.Modules.pullbackCongr hl).app M

theorem HasPolarizedChart.integration [IsProper π] [Flat π] [LocallyOfFiniteType s] [IsSeparated s]
    [LocallyOfFiniteType j] [IsSeparated (j ≫ s)] [_root_.AlgebraicGeometry.IsNoetherian U]
    [_root_.AlgebraicGeometry.IsNoetherian (pullback π j : Scheme.{u})]
    (H : HasPolarizedChart n k π s M j) (hM : IsRankOneSchemeModule M)
    (hr : FibersOfPureDimension (pullback.snd π j) n) (b : ℕ) (hb : b ≤ n) (a : Graded.Family (j ≫ s)) :
    Graded.integrate (pullback.snd π j) (j ≫ s) (pullback.snd π j ≫ j ≫ s) rfl hr
      (isRankOneSchemeModule_pullback (pullback.fst π j) hM) b a = if b=n then a else 0 := by
  obtain ⟨e,he,⟨hL⟩⟩ := H.restriction n k π s M j
  have := noetherianOverField (baseStructure (StandardFlag.Index n) k (j ≫ s))
  let h := Graded.integrate_iso (overProjection (StandardFlag.Index n) k (j ≫ s)) (j ≫ s)
    (baseStructure (StandardFlag.Index n) k (j ≫ s)) rfl (StandardFlag.pure k (j ≫ s) n)
    (relativeTwist_rankOne (StandardFlag.Index n) k (j ≫ s)) e.hom (pullback.snd π j) he _
    rfl hr (isRankOneSchemeModule_pullback (pullback.fst π j) hM) hL b a
  exact h.trans (StandardFlag.standard_integrate k (j ≫ s) n b hb a)

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveSpace
