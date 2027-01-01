/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveSheafTower
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorSheafChowChern

/-! # Integral Chow retractions for projective towers

The inverse on the image is an honest additive map. At each
projective stage it is integration of the top power of the first
Chern class of the positive twist, not a choice of coordinates. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization
open Relative ProjectiveSpace
universe u
variable {K : Type u} [Field K] {T X : Scheme.{u}} {π : T ⟶ X} {d : ℕ}
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem ProjectiveSheafTower.proper (H : ProjectiveSheafTower π d)
    (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s] : IsProper π := by
  induction H with
  | iso => infer_instance
  | bundle E n he => exact ((isPolarizedBundle E n he s).proper_flat n K _ s _).1
  | @comp T Y X f g v r F G ihf ihg =>
    have := ihg s
    have := ihf (g ≫ s)
    infer_instance

theorem ProjectiveSheafTower.geometry (H : ProjectiveSheafTower π d)
    (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s] :
    letI := H.proper s
    IsProper π ∧ Flat π ∧ FibersOfPureDimension π d := by
  induction H with
  | iso f =>
    let := noetherianOverField s
    let := noetherianOverField (f ≫ s)
    exact ⟨inferInstance,inferInstance,pureDimension_openOverField f s⟩
  | bundle E n he =>
    let h := isPolarizedBundle E n he s
    obtain ⟨h₁,h₂⟩ := h.proper_flat n K _ s _
    exact ⟨h₁,h₂,polarized_pureDimension n K _ s _ h⟩
  | @comp T Y X f g v r F G ihf ihg =>
    obtain ⟨hg₁,hg₂,hg⟩ := ihg s
    obtain ⟨hf₁,hf₂,hf⟩ := ihf (g ≫ s)
    exact ⟨inferInstance,inferInstance,FibersOfPureDimension.comp f g hg hf⟩

/-- A left inverse on all Chow degrees together. -/
def ChowPullRetracts (π : T ⟶ X) [IsProper π] [Flat π] (s : X ⟶ Spec (.of K))
    [LocallyOfFiniteType s] [QuasiCompact s] (t : T ⟶ Spec (.of K))
    [LocallyOfFiniteType t] [QuasiCompact t] (e : π ≫ s=t) (hr : FibersOfPureDimension π d) : Prop :=
  letI := noetherianOverField s
  letI := noetherianOverField t
  ∃ R : Graded.Family t →+ Graded.Family s, Function.LeftInverse R (Graded.pull π s t e hr)

theorem ProjectiveSheafTower.chowRetracts (H : ProjectiveSheafTower π d)
    (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
    (t : T ⟶ Spec (.of K)) [LocallyOfFiniteType t] [QuasiCompact t] [IsSeparated t]
    (e : π ≫ s=t) :
    letI : IsProper π := (H.geometry s).1
    letI : Flat π := (H.geometry s).2.1
    ChowPullRetracts π s t e (H.geometry s).2.2 := by
  induction H with
  | iso f =>
    let := noetherianOverField s
    let := noetherianOverField t
    exact ⟨Graded.push f s t e, Graded.push_pull_iso f s t e⟩
  | bundle E n he =>
    subst t
    let h := isPolarizedBundle E n he s
    let p := projection E (n+1) he
    let : IsProper p := (h.proper_flat n K _ s _).1
    let : Flat p := (h.proper_flat n K _ s _).2
    let := noetherianOverField s
    let := noetherianOverField (p ≫ s)
    let l := h.rankOne n K p s _
    let hr := polarized_pureDimension n K p s _ h
    let C := Graded.cap (p ≫ s) l
    let A : Graded.Family (p ≫ s) →+ Graded.Family (p ≫ s) :=
      { toFun := C^[n], map_zero' := iterate_map_zero C n, map_add' := iterate_map_add C n }
    let R := (Graded.push p s (p ≫ s) rfl).comp A
    refine ⟨R, fun a ↦ ?_⟩
    change Graded.integrate p s (p ≫ s) rfl hr l n a = a
    simpa using projective_moment_normalization n K p s l hr h n (le_refl n) a
  | @comp T Y X f g v r F G ihf ihg =>
    obtain ⟨hg₁,hg₂,hg⟩ := G.geometry s
    let y := g ≫ s
    obtain ⟨hf₁,hf₂,hf⟩ := F.geometry y
    let := noetherianOverField s
    let := noetherianOverField y
    let := noetherianOverField t
    have et : f ≫ y=t := (Category.assoc f g s).symm.trans e
    obtain ⟨A,hA⟩ := ihg s y rfl
    obtain ⟨B,hB⟩ := ihf y t et
    refine ⟨A.comp B, fun a ↦ ?_⟩
    change A (B (Graded.pull (f ≫ g) s t e _ a)) = a
    rw [← Graded.pull_comp f g s y rfl t et hg hf, hB, hA]
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization
