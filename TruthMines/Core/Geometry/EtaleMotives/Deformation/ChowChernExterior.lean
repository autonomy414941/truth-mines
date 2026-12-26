/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.ChowChernInDegrees
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.ExteriorGysinCovariance
/-! # Exterior products and integral Chern operations
First treat an integral right support via the actual flat projection, then
push its fundamental class through its reduced closed immersion. This retains
inseparable multiplicities and does not assume the product is integral. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.Geometry.EtaleMotives.NormalDeformation.ChernAction
open Projectivization Projectivization.Relative ProjectiveSpace ChowPush
@[expose] public noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {k : Type u} [Field k] {X Y B : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) (t : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s] [AlgebraicGeometry.IsNoetherian X]
    [LocallyOfFiniteType t] [QuasiCompact t] [IsSeparated t] [AlgebraicGeometry.IsNoetherian Y]
    (E : X.Modules) (d : ℕ) (h : HasLocalFrames E d)
local notation "j" => pullback.fst s t
local notation "tP" => (j) ≫ s
local notation "EP" => (Scheme.Modules.pullback (j)).obj E
local notation "hP" => HasLocalFrames.pullback (j) h
local instance productNoeth : AlgebraicGeometry.IsNoetherian (pullback s t) := noetherianOverField (tP)

private theorem integralExterior_chern [IsIntegral Y] (i : ℕ) (p : ℤ) (x : fieldChow s (p+i)) :
    let q : ℤ := genericFieldDimension t
    let y := integralFundamentalClass (.ofField t) q rfl
    chernAt (EP) (tP) d (hP) i (p+q) ((p+i)+q) (by omega)
      (exteriorAtField s t (p+i) q ((p+i)+q) rfl x y) =
      exteriorAtField s t p q (p+q) rfl (chernAt E s d h i p (p+i) rfl x) y := by
  dsimp only
  rw [integralExterior_fieldFlat,integralExterior_fieldFlat]
  exact (chernAt_flat (j) E (tP) s rfl d h (integral_projection_pure s t) i p (p+i)
    (p+(genericFieldDimension t:ℤ)) ((p+i)+(genericFieldDimension t:ℤ)) rfl (by omega) rfl rfl x).symm

variable (l : B ⟶ Y) [IsProper l] [AlgebraicGeometry.IsNoetherian B]
attribute [local instance] rightMap_proper
local notation "tB" => l ≫ t
local notation "jB" => pullback.fst s (tB)
local notation "m" => exteriorRightMap t l s
local instance sourceProductNoeth : AlgebraicGeometry.IsNoetherian (pullback s (tB)) :=
  noetherianOverField ((jB)≫s)

private theorem properExterior_chern [IsIntegral B] (i : ℕ) (p : ℤ) (x : fieldChow s (p+i)) :
    let q : ℤ := genericFieldDimension (tB)
    let v := integralFundamentalClass (.ofField (tB)) q rfl
    let y := properChowPush l t q v
    chernAt (EP) (tP) d (hP) i (p+q) ((p+i)+q) (by omega)
      (exteriorAtField s t (p+i) q ((p+i)+q) rfl x y) =
      exteriorAtField s t p q (p+q) rfl (chernAt E s d h i p (p+i) rfl x) y := by
  let q : ℤ := genericFieldDimension (tB)
  let v := integralFundamentalClass (.ofField (tB)) q rfl
  let z := exteriorAtField s (tB) (p+i) q ((p+i)+q) rfl x v
  let eb : (Scheme.Modules.pullback (m)).obj (EP) ≅ (Scheme.Modules.pullback (jB)).obj E :=
    ((Scheme.Modules.pullbackComp (m) (j)).app E) ≪≫ eqToIso
      (congrArg (fun a ↦ (Scheme.Modules.pullback a).obj E) (rightMap_fst t l s))
  have a₁ := exteriorAt_right_proper t l s (p+i) q ((p+i)+q) rfl x v
  have a₂ := chernAt_proper (m) (EP) ((jB)≫s) (tP) (rightMap_field t l s) d (hP) i
    (p+q) ((p+i)+q) (by omega) z
  have a₃ := chernAt_iso ((Scheme.Modules.pullback (m)).obj (EP)) ((jB)≫s) d
    (HasLocalFrames.pullback (m) (hP)) _ (HasLocalFrames.pullback (jB) h) eb i
    (p+q) ((p+i)+q) (by omega) z
  have a₄ := integralExterior_chern s (tB) E d h i p x
  have a₅ := exteriorAt_right_proper t l s p q (p+q) rfl (chernAt E s d h i p (p+i) rfl x) v
  dsimp only
  rw [←a₁,←a₂,a₃]
  exact (congrArg (properChowPushOver (m) (tP) ((jB)≫s) (rightMap_field t l s) (p+q)) a₄).trans a₅

/-- The geometric operator on the first factor acts on all exterior products.
All groups have integral coefficients. -/
theorem chowChern_exterior (i : ℕ) (p q : ℤ) (x : fieldChow s (p+i)) (y : fieldChow t q) :
    chernAt (EP) (tP) d (hP) i (p+q) ((p+i)+q) (by omega) (chowExterior s t (p+i) q x y) =
      chowExterior s t p q (chernAt E s d h i p (p+i) rfl x) y := by
  let C := chernAt (EP) (tP) d (hP) i (p+q) ((p+i)+q) (by omega)
  let F := C.comp (chowExterior s t (p+i) q x)
  let G := chowExterior s t p q (chernAt E s d h i p (p+i) rfl x)
  have H : F=G := by
    apply ChowGroup.hom_ext
    intro c
    refine DFunLike.congr_fun (degreeHom_ext_on_points (.ofField t) q
      (F.comp (QuotientAddGroup.mk' _)) (G.comp (QuotientAddGroup.mk' _)) ?_) c
    intro w hw
    let W := pointClosure Y w
    have e : (genericFieldDimension (W.inclusion≫t):ℤ) = q := by
      change (CycleDimensionFunction.ofField (W.inclusion≫t)).dim (genericPoint W.carrier) = q
      rw [←ofField_onClosed W.inclusion t]
      change (CycleDimensionFunction.ofField t).dim ((pointClosure Y w).inclusion (genericPoint _)) = _
      rwa [pointClosure_generic]
    have e' := pushPointClosure t w q hw
    cases e
    simp only [F,G,C,AddMonoidHom.comp_apply]
    rw [←e']
    exact properExterior_chern s t E d h W.inclusion i p x
  exact DFunLike.congr_fun H y
end
end TruthMines.Core.Geometry.EtaleMotives.NormalDeformation.ChernAction
