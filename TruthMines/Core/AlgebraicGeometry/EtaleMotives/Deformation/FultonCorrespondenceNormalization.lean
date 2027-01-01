/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.FultonCorrespondence
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.IntersectionPush
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.SmoothChowUnit

/-! # Normalization of Fulton correspondence action on graphs

The actual graph of a morphism acts by proper pushforward, after the
canonical identification of the integer degree. In particular the diagonal
acts as the identity. Fulton, Intersection Theory, second edition,
Proposition 16.1.2(c), the graph pushforward part. -/

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.SmoothDiagonal
open NormalDeformation NormalDeformation.ChangeAmbient ChowPush
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {k : Type u} [Field k] {X Y : Scheme.{u}}

private theorem push_structureTransport
    (i : X ⟶ Y) [IsProper i]
    (t : Y ⟶ Spec (.of k)) [LocallyOfFiniteType t]
    (s s' : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] [LocallyOfFiniteType s']
    [_root_.AlgebraicGeometry.IsNoetherian X] [_root_.AlgebraicGeometry.IsNoetherian Y]
    (e : s=s') (ei : i≫t=s) (ei' : i≫t=s') (q : ℤ)
    (z : ChowGroup (.ofField s) q) :
    properChowPushOver i t s' ei' q (chowStructureTransport s s' e q z) =
      properChowPushOver i t s ei q z := by
  subst s'
  unfold chowStructureTransport
  rw [properChowPush_id s q]
  rfl

variable (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k))
    [IsProper sX] [IsProper sY]
    (h : X ⟶ Y) (eh : h≫sY=sX)

abbrev correspondenceGraph : X ⟶ pullback sX sY :=
  pullback.lift (𝟙 X) h ((Category.id_comp sX).trans eh.symm)

omit [IsProper sX] [IsProper sY] in
theorem correspondenceGraph_over : correspondenceGraph sX sY h eh ≫ prodStructureMorphism sX sY=sX := by
  simp [prodStructureMorphism,correspondenceGraph]

instance correspondenceGraph_isProper : IsProper (correspondenceGraph sX sY h eh) :=
  (IsProper.comp_iff (f:=correspondenceGraph sX sY h eh) (g:=prodStructureMorphism sX sY)).mp
    (by rw [correspondenceGraph_over]; infer_instance)

/-- The push of the fundamental class along the actual graph morphism. -/
def chowGraphClass (d : ℕ) [SmoothOfRelativeDimension d sX] :
    letI := noetherianOverField sX
    letI := noetherianOverField (prodStructureMorphism sX sY)
    ChowGroup (.ofField (prodStructureMorphism sX sY)) d :=
  letI := noetherianOverField sX
  letI := noetherianOverField (prodStructureMorphism sX sY)
  properChowPushOver (correspondenceGraph sX sY h eh) (prodStructureMorphism sX sY) sX
    (correspondenceGraph_over sX sY h eh) d (smoothFundamentalClass sX d)

/-- Graph action is the actual proper map applied to the geometric
intersection with the unit. This is in the displayed output degree,
before identifying `d+q-d=q`. -/
private theorem chowGraphAction_intersection (d : ℕ) [SmoothOfRelativeDimension d sX]
    [IsProper h] (q : ℤ) :
    letI := noetherianOverField sX
    letI := noetherianOverField sY
    letI := noetherianOverField (prodStructureMorphism sX sY)
    ∀ z : ChowGroup (.ofField sX) q,
    chowCorrespondenceAction sX sY d d q (chowGraphClass sX sY h eh d) z =
      properChowPushOver h sY sX eh ((d:ℤ)+q-d)
        (intersection sX d d q (smoothFundamentalClass sX d) z) := by
  let := noetherianOverField sX
  let := noetherianOverField sY
  let := noetherianOverField (prodStructureMorphism sX sY)
  let f := pullback.fst sX sY
  let g : X ⟶ X := 𝟙 X
  let i := correspondenceGraph sX sY h eh
  let t := g≫sX
  let b := pullback.fst f g≫f≫sX
  let c := pullback.fst g g≫g≫sX
  let out := pullback.fst f g≫pullback.snd sX sY
  let m := pullback.fst g g≫g
  have ei : g=i≫f := by simp [g,i,f,correspondenceGraph]
  have ej : g=(𝟙 X)≫g := (Category.id_comp _).symm
  have et : t=sX := Category.id_comp _
  have eout : out≫sY=b := by
    dsimp only [out,b,f]
    rw [Category.assoc,←pullback.condition (f:=sX) (g:=sY)]
  let v := pullback.map g g f g i (𝟙 X) (𝟙 X)
    ((Category.comp_id _).trans ei) ((Category.comp_id _).trans ej)
  have hv : IsProper v := MorphismProperty.pullbackMap (P:=(@IsProper : MorphismProperty Scheme.{u}))
    (inferInstanceAs (IsProper i)) (inferInstanceAs (IsProper (𝟙 X))) ei ej
  have hvb : v≫b=c := supportProductMap_over sX f g g g i (𝟙 X) ei ej
  have em : m≫sX=c := Category.assoc _ _ _
  have esq : v≫out=m≫h := by
    dsimp only [v,out,m]
    rw [←Category.assoc,pullback.lift_fst,Category.assoc]
    simp [i,correspondenceGraph,g]
  let := noetherianOverField t
  let := noetherianOverField b
  let := noetherianOverField c
  intro z
  let a := chowStructureTransport sX t et.symm d (smoothFundamentalClass sX d)
  let w := chowStructureTransport sX t et.symm q z
  have ha : properChowPushOver i (f≫sX) t
      ((congrArg (·≫sX) ei).trans (Category.assoc _ _ _)).symm d a =
      chowGraphClass sX sY h eh d :=
    push_structureTransport i (f≫sX) sX t et.symm (correspondenceGraph_over sX sY h eh) _ d _
  have hw : properChowPushOver (𝟙 X) t t
      ((congrArg (·≫sX) ej).trans (Category.assoc _ _ _)).symm q w = w :=
    DFunLike.congr_fun (properChowPush_id t q) w
  have H := refinedIntersection_proper sX f g g g i (𝟙 X) ei ej d d q a w
  change properChowPushOver v b c hvb ((d:ℤ)+q-d) (refinedIntersection sX g g d d q a w) =
      refinedIntersection sX f g d d q _ _ at H
  rw [ha,hw] at H
  unfold chowCorrespondenceAction
  change properChowPushOver out sY b eout ((d:ℤ)+q-d)
      (refinedIntersection sX f g d d q (chowGraphClass sX sY h eh d) w) = _
  rw [←H]
  have E := DFunLike.congr_fun (properSquare v out m h esq c b sX sY hvb eout em eh
    ((d:ℤ)+q-d)) (refinedIntersection sX g g d d q a w)
  change _ = properChowPushOver h sY sX eh ((d:ℤ)+q-d)
    (properChowPushOver m sX c em ((d:ℤ)+q-d) (refinedIntersection sX g g d d q a w)) at E
  refine E.trans ?_
  have A := refinedIntersection_push_to_ambient sX g g d d q a w
  change properChowPushOver m sX c em ((d:ℤ)+q-d) (refinedIntersection sX g g d d q a w) =
    intersection sX d d q (properChowPush g sX d a) (properChowPush g sX q w) at A
  rw [A]
  have ha' : properChowPush g sX d a = smoothFundamentalClass sX d := by
    exact (push_structureTransport g sX sX t et.symm et rfl d _).trans
      (DFunLike.congr_fun (properChowPush_id sX d) _)
  have hw' : properChowPush g sX q w = z := by
    exact (push_structureTransport g sX sX t et.symm et rfl q _).trans
      (DFunLike.congr_fun (properChowPush_id sX q) _)
  rw [ha',hw']

private theorem cast_intersectionAt (d : ℕ) [SmoothOfRelativeDimension d sX]
    [_root_.AlgebraicGeometry.IsNoetherian X]
    (p q r n : ℤ) (e : n=p+q) (hr : p+q-d=r)
    (a : ChowGroup (.ofField sX) p) (b : ChowGroup (.ofField sX) q) :
    cast (congrArg (ChowGroup (.ofField sX)) hr) (intersection sX d p q a b) =
      intersectionAt sX d p q r n e (by omega) a b := by
  subst n
  subst r
  rfl

private theorem cast_properPush
    [IsProper h] [_root_.AlgebraicGeometry.IsNoetherian X] [_root_.AlgebraicGeometry.IsNoetherian Y]
    (p q : ℤ) (e : p=q) (z : ChowGroup (.ofField sX) p) :
    cast (congrArg (ChowGroup (.ofField sY)) e) (properChowPushOver h sY sX eh p z) =
      properChowPushOver h sY sX eh q (cast (congrArg (ChowGroup (.ofField sX)) e) z) := by
  subst q
  rfl

/-- The graph of any morphism of proper schemes over the base field, with
smooth source of relative dimension `d`, acts by genuine proper pushforward on
all integral Chow groups. The only transport is the integer equality
`d+q-d=q`. -/
theorem chowGraphAction (d : ℕ) [SmoothOfRelativeDimension d sX]
    (q : ℤ) :
    letI : IsProper h := (IsProper.comp_iff (f:=h) (g:=sY)).mp (by rw [eh]; infer_instance)
    letI := noetherianOverField sX
    letI := noetherianOverField sY
    letI := noetherianOverField (prodStructureMorphism sX sY)
    ∀ z : ChowGroup (.ofField sX) q,
    cast (congrArg (ChowGroup (.ofField sY)) (show (d:ℤ)+q-d=q by omega))
      (chowCorrespondenceAction sX sY d d q (chowGraphClass sX sY h eh d) z) =
        properChowPushOver h sY sX eh q z := by
  let : IsProper h := (IsProper.comp_iff (f:=h) (g:=sY)).mp (by rw [eh]; infer_instance)
  let := noetherianOverField sX
  let := noetherianOverField sY
  let := noetherianOverField (prodStructureMorphism sX sY)
  intro z
  rw [chowGraphAction_intersection, cast_properPush]
  apply congrArg (properChowPushOver h sY sX eh q)
  exact (cast_intersectionAt sX d d q q (q+d) (by omega) (by omega)
    (smoothFundamentalClass sX d) z).trans (intersection_left_unit sX d q z)
  all_goals omega

/-- The diagonal acts as the identity in every integral Chow degree. -/
theorem chowDiagonalAction (d : ℕ) [SmoothOfRelativeDimension d sX] (q : ℤ) :
    letI := noetherianOverField sX
    letI := noetherianOverField (prodStructureMorphism sX sX)
    ∀ z : ChowGroup (.ofField sX) q,
    cast (congrArg (ChowGroup (.ofField sX)) (show (d:ℤ)+q-d=q by omega))
      (chowCorrespondenceAction sX sX d d q
        (chowGraphClass sX sX (𝟙 X) (Category.id_comp sX) d) z) = z := by
  let := noetherianOverField sX
  let := noetherianOverField (prodStructureMorphism sX sX)
  intro z
  exact (chowGraphAction sX sX (𝟙 X) (Category.id_comp sX) d q z).trans
    (DFunLike.congr_fun (properChowPush_id sX q) z)

private theorem rationalTransport_tmul [_root_.AlgebraicGeometry.IsNoetherian X]
    (p q : ℤ) (e : p=q) (z : ChowGroup (.ofField sX) p) :
    rationalChowIndexTransport sX p q e ((1 : ℚ) ⊗ₜ[ℤ] z) =
      (1 : ℚ) ⊗ₜ[ℤ] (cast (congrArg (ChowGroup (.ofField sX)) e) z) := by
  subst q
  unfold rationalChowIndexTransport
  rfl

/-- The genuine rational graph action is rationalized proper pushforward.
This proves the normalization on every rational class, not only on
representatives of the integral Chow group. -/
theorem rationalGraphAction (d : ℕ) [SmoothOfRelativeDimension d sX]
    (q : ℤ) :
    letI : IsProper h := (IsProper.comp_iff (f:=h) (g:=sY)).mp (by rw [eh]; infer_instance)
    letI := noetherianOverField sX
    letI := noetherianOverField sY
    letI := noetherianOverField (prodStructureMorphism sX sY)
    (rationalChowIndexTransport sY ((d:ℤ)+q-d) q (by omega)).comp
      (rationalCorrespondenceAction sX sY d d q
        ((1 : ℚ) ⊗ₜ[ℤ] chowGraphClass sX sY h eh d)) =
      ratMap (properChowPushOver h sY sX eh q) := by
  let : IsProper h := (IsProper.comp_iff (f:=h) (g:=sY)).mp (by rw [eh]; infer_instance)
  let := noetherianOverField sX
  let := noetherianOverField sY
  let := noetherianOverField (prodStructureMorphism sX sY)
  apply ratMap_ext_one
  intro z
  rw [LinearMap.comp_apply]
  unfold rationalCorrespondenceAction
  rw [ratBilinear_tmul, one_mul, rationalTransport_tmul]
  rw [chowGraphAction]
  simp [ratMap]

/-- The rational diagonal correspondence is the identity linear map. -/
theorem rationalDiagonalAction (d : ℕ) [SmoothOfRelativeDimension d sX] (q : ℤ) :
    letI := noetherianOverField sX
    letI := noetherianOverField (prodStructureMorphism sX sX)
    (rationalChowIndexTransport sX ((d:ℤ)+q-d) q (by omega)).comp
      (rationalCorrespondenceAction sX sX d d q
        ((1 : ℚ) ⊗ₜ[ℤ] chowGraphClass sX sX (𝟙 X) (Category.id_comp sX) d)) =
      LinearMap.id := by
  let := noetherianOverField sX
  let := noetherianOverField (prodStructureMorphism sX sX)
  rw [rationalGraphAction, properChowPush_id]
  apply ratMap_ext_one
  intro z
  simp [ratMap]

end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.SmoothDiagonal
