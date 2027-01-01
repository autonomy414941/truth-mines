/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveChowExpansion

/-! # The Chern-power expansion on a polarized scheme chart -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Function
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveSpace
namespace Graded
universe u
variable {k : Type u} [Field k] {Y X V : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian Y]
  [_root_.AlgebraicGeometry.IsNoetherian X] [_root_.AlgebraicGeometry.IsNoetherian V]
  (π : Y ⟶ X) [IsProper π] [Flat π] (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s]
  (t : Y ⟶ Spec (.of k)) [LocallyOfFiniteType t] [IsSeparated t] (e : π ≫ s = t)
  {r : ℕ} (hr : FibersOfPureDimension π r) {M : Y.Modules} (hM : IsRankOneSchemeModule M)

theorem expansion_iso_surjective (f : V ⟶ Y) [IsIso f] (σ : V ⟶ X) [IsProper σ] [Flat σ]
    (hf : f ≫ π = σ) (v : V ⟶ Spec (.of k)) [LocallyOfFiniteType v] [IsSeparated v] (ev : σ ≫ s = v)
    (hσ : FibersOfPureDimension σ r) {N : V.Modules} (hN : IsRankOneSchemeModule N)
    (E : (Scheme.Modules.pullback f).obj M ≅ N) (hs : Function.Surjective (expansion π s t e hr hM)) :
    Function.Surjective (expansion σ s v ev hσ hN) := by
  subst σ
  have ec : f ≫ t = v := by rw [← e,← Category.assoc,ev]
  let G := pull f t v ec (pureDimension_openOverField f t)
  have H : Semiconj G (cap t hM) (cap v hN) := by
    intro b; rw [← cap_iso v E (isRankOneSchemeModule_pullback f hM) hN]
    exact (pull_cap f t v ec (pureDimension_openOverField f t) hM b).symm
  intro z
  obtain ⟨y,hy⟩ := (pull_iso_bijective f t v ec).2 z
  obtain ⟨a,ha⟩ := hs y
  refine ⟨a,?_⟩
  rw [← hy,← ha]
  change ∑ b : Fin (r+1), (cap v hN)^[r-b.val] (pull (f ≫ π) s v ev hσ (a b)) =
    G (∑ b : Fin (r+1), (cap t hM)^[r-b.val] (pull π s t e hr (a b)))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [(H.iterate_right (r-b.val)) _]
  apply congrArg _
  exact (pull_comp f π s t e v ec hr (pureDimension_openOverField f t) (a b)).symm

end Graded
universe u
variable (n : ℕ) (k : Type u) [Field k] {T X U : Scheme.{u}} (π : T ⟶ X) [IsProper π] [Flat π]
  (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] (M : T.Modules) (j : U ⟶ X) [LocallyOfFiniteType j]
  [IsSeparated (j ≫ s)] [_root_.AlgebraicGeometry.IsNoetherian U] [_root_.AlgebraicGeometry.IsNoetherian (pullback π j : Scheme.{u})]

theorem HasPolarizedChart.surjective (H : HasPolarizedChart n k π s M j) (hM : IsRankOneSchemeModule M)
    (hr : FibersOfPureDimension (pullback.snd π j) n) :
    Function.Surjective (Graded.expansion (pullback.snd π j) (j ≫ s) (pullback.snd π j ≫ j ≫ s) rfl hr
      (isRankOneSchemeModule_pullback (pullback.fst π j) hM)) := by
  obtain ⟨e,he,⟨hL⟩⟩ := H.restriction n k π s M j
  have := noetherianOverField (baseStructure (StandardFlag.Index n) k (j ≫ s))
  exact Graded.expansion_iso_surjective (overProjection (StandardFlag.Index n) k (j ≫ s)) (j ≫ s)
    (baseStructure (StandardFlag.Index n) k (j ≫ s)) rfl (StandardFlag.pure k (j ≫ s) n)
    (relativeTwist_rankOne (StandardFlag.Index n) k (j ≫ s)) e.hom _ he _ rfl hr
    (isRankOneSchemeModule_pullback _ hM) hL (StandardFlag.intrinsicExpansion_surjective k (j ≫ s) n)

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveSpace
