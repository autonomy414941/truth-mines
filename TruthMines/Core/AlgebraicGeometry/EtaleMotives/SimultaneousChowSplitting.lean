/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FamilyFlagTower

/-! # The simultaneous integral Chow splitting principle

Stacks Project 42.43.1 (02UL), geometric filtration and Chow clauses over
a field. A *single* iterated tower of genuine projective bundles works for
the family and for every separated finite-type test scheme, without a flatness
hypothesis on the test morphism. The grading shift is the total fiber dimension.
The theorem does not purport to construct the bivariant Chow ring.
-/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization
open Relative ProjectiveSpace
universe u v
variable {K : Type u} [Field K]
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem single_pull {T X : Scheme.{u}} (f : T ⟶ X) [IsProper f] [Flat f]
    (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s] [QuasiCompact s]
    (t : T ⟶ Spec (.of K)) [LocallyOfFiniteType t] [QuasiCompact t] (e : f ≫ s = t)
    {d : ℕ} (h : FibersOfPureDimension f d) (j : ℤ) (a : fieldChow s j) :
    letI := noetherianOverField s
    letI := noetherianOverField t
    Graded.single t (j+d) (fieldFlatChowPull f s t e h j (j+d) rfl a) =
      Graded.pull f s t e h (Graded.single s j a) := by
  let := noetherianOverField s
  let := noetherianOverField t
  funext i
  by_cases hi : i = j+d
  · subst i
    rw [Graded.pull_apply f s t e h _ j rfl]
    simp [Graded.single]
  · have hi' : i-(d:ℤ) ≠ j := by omega
    rw [Graded.pull_apply f s t e h i (i-d) (by omega)]
    change Pi.single (j+d) _ i = fieldFlatChowPull _ _ _ _ _ _ _ _ (Pi.single j a (i-d))
    rw [Pi.single_eq_of_ne hi,Pi.single_eq_of_ne hi',map_zero]

/-- The degreewise additive retraction, for the literal flat pullback on
ordinary integral Chow groups (including negative or empty degrees). -/
theorem ProjectiveSheafTower.homogeneousRetracts {T X : Scheme.{u}} {f : T ⟶ X} {d : ℕ}
    (H : ProjectiveSheafTower f d) (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
    (j : ℤ) :
    letI : IsProper f := (H.geometry s).1
    letI : Flat f := (H.geometry s).2.1
    letI := noetherianOverField s
    letI := noetherianOverField (f ≫ s)
    ∃ R : fieldChow (f ≫ s) (j+d) →+ fieldChow s j,
      Function.LeftInverse R (fieldFlatChowPull f s (f ≫ s) rfl (H.geometry s).2.2 j (j+d) rfl) := by
  let : IsProper f := (H.geometry s).1
  let : Flat f := (H.geometry s).2.1
  let := noetherianOverField s
  let := noetherianOverField (f ≫ s)
  obtain ⟨R,hr⟩ := H.chowRetracts s (f ≫ s) rfl
  refine ⟨(Pi.evalAddMonoidHom _ j).comp (R.comp (Graded.single (f ≫ s) (j+d))),fun a ↦ ?_⟩
  change R (Graded.single (f ≫ s) _ _) j = a
  rw [single_pull,hr]
  exact Pi.single_eq_same j a

/-- One iterated projective scheme for every sheaf in a finite collection;
the projection after *every* change of base has split injective Chow pullback.
The morphism f may be arbitrary. -/
theorem simultaneous_chow_splitting {X : Scheme.{u}} (s : X ⟶ Spec (.of K))
    [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
    {ι : Type v} [Finite ι] (E : ι → X.Modules) (r : ι → ℕ) (he : ∀ i, HasLocalFrames (E i) (r i)) :
    ∃ (T : Scheme.{u}) (π : T ⟶ X) (d : ℕ) (H : ProjectiveSheafTower π d),
      (∀ i, HasLineFiltration (r i) ((Scheme.Modules.pullback π).obj (E i))) ∧
      ∀ {Y : Scheme.{u}} (f : Y ⟶ X) (t : Y ⟶ Spec (.of K)) [LocallyOfFiniteType t]
        [QuasiCompact t] [IsSeparated t] (_w : f ≫ s = t) (j : ℤ),
        let p := pullback.snd π f
        let B := H.baseChange (IsPullback.of_hasPullback π f)
        letI : IsProper p := (B.geometry t).1
        letI : Flat p := (B.geometry t).2.1
        letI := noetherianOverField t
        letI := noetherianOverField (p ≫ t)
        ∃ R : fieldChow (p ≫ t) (j+d) →+ fieldChow t j,
          Function.LeftInverse R (fieldFlatChowPull p t _ rfl (B.geometry t).2.2 j (j+d) rfl) := by
  classical
  let := Fintype.ofFinite ι
  let b := Fintype.equivFin ι
  obtain ⟨T,p,d,H,hT⟩ := exists_familyFlagTower_fin (Fintype.card ι) s
    (fun i ↦ E (b.symm i)) (fun i ↦ r (b.symm i)) (fun i ↦ he _)
  refine ⟨T,p,d,H,(fun i ↦ by simpa using hT (b i)),?_⟩
  intro Y f t _ _ _ _ j
  exact (H.baseChange (IsPullback.of_hasPullback p f)).homogeneousRetracts t j

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization
