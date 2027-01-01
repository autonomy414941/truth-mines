/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.RefinedProductCentre
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.RegularTestChange
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ExteriorProperPush

/-! # Proper covariance of refined intersections in both supports
The map on the target is the actual map of scheme-theoretic fibre products. -/
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.SmoothDiagonal
open ChowPush ChangeAmbient
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {k : Type u} [Field k] {X Y Z Y' Z' : Scheme.{u}} (s : X ⟶ Spec (.of k))
variable (f : Y ⟶ X) (g : Z ⟶ X) (f' : Y' ⟶ X) (g' : Z' ⟶ X)
variable (i : Y' ⟶ Y) (j : Z' ⟶ Z) (ei : f' = i ≫ f) (ej : g' = j ≫ g)
variable [IsSeparated s]
local notation "α" => (Eq.trans (congrArg (· ≫ s) ei) (Category.assoc i f s))
local notation "β" => (Eq.trans (congrArg (· ≫ s) ej) (Category.assoc j g s))
local notation "B" => pullback f g
local notation "B'" => pullback f' g'
local notation "T" => pullback (f ≫ s) (g ≫ s)
local notation "T'" => pullback (f' ≫ s) (g' ≫ s)
local notation "bs" => pullback.fst f g ≫ f ≫ s
local notation "bs'" => pullback.fst f' g' ≫ f' ≫ s
local notation "ts" => pullback.fst (f ≫ s) (g ≫ s) ≫ f ≫ s
local notation "ts'" => pullback.fst (f' ≫ s) (g' ≫ s) ≫ f' ≫ s
local notation "mm" => pairTest s f g
local notation "mm'" => pairTest s f' g'
local notation "I" => Scheme.Hom.ker (pullback.diagonal s)
local notation "C" => Scheme.IdealSheafData.comap (I) (mm)
local notation "C'" => Scheme.IdealSheafData.comap (I) (mm')
local notation "ii" => Scheme.IdealSheafData.subschemeι (C)
local notation "ii'" => Scheme.IdealSheafData.subschemeι (C')

local notation "w" => pullback.map f' g' f g i j (𝟙 _) (Eq.trans (Category.comp_id _) ei) (Eq.trans (Category.comp_id _) ej)
local notation "v" => pullback.map (f' ≫ s) (g' ≫ s) (f ≫ s) (g ≫ s) i j (𝟙 _)
  (Eq.trans (Category.comp_id _) (α)) (Eq.trans (Category.comp_id _) (β))
local notation "e" => pairCenterIso s f g
local notation "e'" => pairCenterIso s f' g'
local notation "l" => Iso.hom (e') ≫ (w) ≫ Iso.inv (e)

omit [IsSeparated s] in
theorem supportProductMap_over : (w) ≫ (bs) = (bs') := by
  rw [← Category.assoc,pullback.lift_fst,Category.assoc,← Category.assoc i f s,←ei]
omit [IsSeparated s] in
theorem ambientProductMap_over : (v) ≫ (ts) = (ts') := by
  rw [←Category.assoc,pullback.lift_fst,Category.assoc,←(α)]
omit [IsSeparated s] in
theorem pairTest_productMap : (v) ≫ (mm) = (mm') := by
  apply pullback.hom_ext <;> simp [pairTest,pullback.map,ei,ej]
theorem pairCenter_productMap : (l) ≫ (ii) = (ii') ≫ (v) := by
  have h₁ : (e).inv ≫ (ii) ≫ pullback.fst (f ≫ s) (g ≫ s) = pullback.fst f g := by
    rw [←pairCenterIso_fst,Iso.inv_hom_id_assoc]
  have h₂ : (e).inv ≫ (ii) ≫ pullback.snd (f ≫ s) (g ≫ s) = pullback.snd f g := by
    rw [←pairCenterIso_snd,Iso.inv_hom_id_assoc]
  apply pullback.hom_ext
  · simp only [Category.assoc,h₁,pullback.lift_fst,pairCenterIso_fst_assoc,pullback.map]
  · simp only [Category.assoc,h₂,pullback.lift_snd,pairCenterIso_snd_assoc,pullback.map]

variable (d : ℕ) [SmoothOfRelativeDimension d s] [LocallyOfFiniteType s] [QuasiCompact s]
variable [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
variable [LocallyOfFiniteType g] [QuasiCompact g] [IsSeparated g]
variable [LocallyOfFiniteType f'] [QuasiCompact f'] [IsSeparated f']
variable [LocallyOfFiniteType g'] [QuasiCompact g'] [IsSeparated g']
variable [IsProper i] [IsProper j]

/-- Proper covariance in both supports of Fulton's refined intersection.
The formula holds integrally, including for singular or nonreduced test schemes. -/
theorem refinedIntersection_proper (p q : ℤ) :
    letI := noetherianOverField (f' ≫ s)
    letI := noetherianOverField (g' ≫ s)
    letI := noetherianOverField (f ≫ s)
    letI := noetherianOverField (g ≫ s)
    letI := noetherianOverField (bs)
    letI := noetherianOverField (bs')
    have : IsProper (w) := MorphismProperty.pullbackMap (P:=(@IsProper : MorphismProperty Scheme.{u}))
      (inferInstanceAs (IsProper i)) (inferInstanceAs (IsProper j)) ei ej
    ∀ (a : ChowGroup (.ofField (f' ≫ s)) p) (b : ChowGroup (.ofField (g' ≫ s)) q),
    properChowPushOver (w) (bs) (bs') (supportProductMap_over s f g f' g' i j ei ej) (p+q-d)
       (refinedIntersection s f' g' d p q a b) =
      refinedIntersection s f g d p q
        (properChowPushOver i (f ≫ s) (f' ≫ s) (α).symm p a)
        (properChowPushOver j (g ≫ s) (g' ≫ s) (β).symm q b) := by
  let := noetherianOverField (f' ≫ s)
  let := noetherianOverField (g' ≫ s)
  let := noetherianOverField (f ≫ s)
  let := noetherianOverField (g ≫ s)
  let := noetherianOverField (ts)
  let := noetherianOverField (ts')
  let := noetherianOverField (bs)
  let := noetherianOverField (bs')
  let := noetherian_of_immersion (ii)
  let := noetherian_of_immersion (ii')
  have : IsProper (v) := MorphismProperty.pullbackMap (P:=(@IsProper : MorphismProperty Scheme.{u}))
    (inferInstanceAs (IsProper i)) (inferInstanceAs (IsProper j)) (α) (β)
  have : IsProper (w) := MorphismProperty.pullbackMap (P:=(@IsProper : MorphismProperty Scheme.{u}))
    (inferInstanceAs (IsProper i)) (inferInstanceAs (IsProper j)) ei ej
  dsimp only
  intro a b
  have sq : (e').hom ≫ (w) = (l) ≫ (e).hom := by simp
  have H := proper_gysinOnAt_models (v) (mm) (mm') (pairTest_productMap s f g f' g' i j ei ej)
    (I) (C) (C') rfl rfl d (locallyRegularSequence_diagonal s d) (ts) (ts')
    (ambientProductMap_over s f g f' g' i j ei ej) (bs') (bs) (e') (e) (pairCenterIso_over s f' g')
    (pairCenterIso_over s f g) (w) (supportProductMap_over s f g f' g' i j ei ej) (l)
    (pairCenter_productMap s f g f' g' i j ei ej) sq (p+q-d) (p+q) (by omega)
    (chowExterior (f' ≫ s) (g' ≫ s) p q a b)
  have E := chowExterior_proper_push (f' ≫ s) (g' ≫ s) (f ≫ s) (g ≫ s) i j (α) (β) p q a b
  exact H.trans (congrArg (fun c ↦ properChowPushOver (e).hom (bs) ((ii) ≫ (ts))
    (pairCenterIso_over s f g) (p+q-d) (gysinOnAt (mm) (I) (C) rfl d
      (locallyRegularSequence_diagonal s d) (ts) (p+q-d) (p+q) (by omega) c)) E)
end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.SmoothDiagonal
