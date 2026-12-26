/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.ChowChernExterior
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.SmoothChowRing
/-! # Chern classes multiply in the actual smooth Chow ring
Capping the fundamental class gives the ordinary Chow class of a bundle.
Its geometric diagonal product with any cycle is the corresponding integral
Chern action on that cycle. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.Geometry.EtaleMotives.NormalDeformation.ChernAction
open ChangeAmbient Projectivization Projectivization.Relative ProjectiveSpace ChowPush
@[expose] public noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] NormalDeformation.centerNoetherian
universe u
variable {k : Type u} [Field k] {X Y : Scheme.{u}}
theorem gysinOn_chern (f : Y ⟶ X) (I : X.IdealSheafData) (J : Y.IdealSheafData) (e : J=I.comap f)
    (r : ℕ) (hr : LocallyRegularSequence I r) (s : Y ⟶ Spec (.of k))
    [AlgebraicGeometry.IsNoetherian Y] [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
    (E : Y.Modules) (d : ℕ) (h : HasLocalFrames E d) (i : ℕ) (p n : ℤ) (hn : n=(p+i)+r)
    (x : fieldChow s n) :
    gysinOnAt f I J e r hr s p (p+r) rfl (chernAt E s d h i (p+r) n (by omega) x) =
      chernAt ((Scheme.Modules.pullback J.subschemeι).obj E) (J.subschemeι ≫ s) d
        (HasLocalFrames.pullback J.subschemeι h) i p (p+i) rfl
        (gysinOnAt f I J e r hr s (p+i) n hn x) := by
  subst J
  subst n
  exact refinedGysin_chowChern f I r hr s E d h i p x

/-- Transport the result of the refined operator through a proper center map
whose pullback bundle is the restriction of the test bundle. -/
theorem pushedGysin_chern {V : Scheme.{u}} (f : Y ⟶ X) (I : X.IdealSheafData)
    (J : Y.IdealSheafData) (e : J = I.comap f) (r : ℕ) (hr : LocallyRegularSequence I r)
    (s : Y ⟶ Spec (.of k)) (t : V ⟶ Spec (.of k)) (a : J.subscheme ⟶ V)
    [IsProper a] (ha : a≫t=J.subschemeι≫s)
    [AlgebraicGeometry.IsNoetherian Y] [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
    [AlgebraicGeometry.IsNoetherian V] [LocallyOfFiniteType t] [QuasiCompact t] [IsSeparated t]
    (E : Y.Modules) (F : V.Modules) (d : ℕ) (h : HasLocalFrames E d) (hF : HasLocalFrames F d)
    (iso : (Scheme.Modules.pullback J.subschemeι).obj E ≅ (Scheme.Modules.pullback a).obj F)
    (i : ℕ) (p n : ℤ) (hn : n=(p+i)+r) (x : fieldChow s n) :
    properChowPushOver a t (J.subschemeι≫s) ha p
      (gysinOnAt f I J e r hr s p (p+r) rfl (chernAt E s d h i (p+r) n (by omega) x)) =
    chernAt F t d hF i p (p+i) rfl
      (properChowPushOver a t (J.subschemeι≫s) ha (p+i) (gysinOnAt f I J e r hr s (p+i) n hn x)) := by
  let y := gysinOnAt f I J e r hr s (p+i) n hn x
  have H := gysinOn_chern f I J e r hr s E d h i p n hn x
  have C := chernAt_iso _ (J.subschemeι≫s) d (HasLocalFrames.pullback J.subschemeι h)
    _ (HasLocalFrames.pullback a hF) iso i p (p+i) rfl y
  exact (congrArg (properChowPushOver a t (J.subschemeι≫s) ha p) (H.trans C)).trans
    (chernAt_proper a F (J.subschemeι≫s) t ha d hF i p (p+i) rfl y)

theorem pushedGysin_pulled_chern {V : Scheme.{u}} (f : Y ⟶ X) (I : X.IdealSheafData)
    (J : Y.IdealSheafData) (e : J = I.comap f) (r : ℕ) (hr : LocallyRegularSequence I r)
    (s : Y ⟶ Spec (.of k)) (t : V ⟶ Spec (.of k)) (a : J.subscheme ⟶ V)
    [IsProper a] (ha : a≫t=J.subschemeι≫s) (π : Y ⟶ V) (hπ : J.subschemeι ≫ π = a)
    [AlgebraicGeometry.IsNoetherian Y] [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
    [AlgebraicGeometry.IsNoetherian V] [LocallyOfFiniteType t] [QuasiCompact t] [IsSeparated t]
    (F : V.Modules) (d : ℕ) (h : HasLocalFrames F d) (i : ℕ) (p n : ℤ) (hn : n=(p+i)+r)
    (A : fieldChow s (p+r) →+ fieldChow t p) (B : fieldChow s n →+ fieldChow t (p+i))
    (hA : A = (properChowPushOver a t (J.subschemeι≫s) ha p).comp
      (gysinOnAt f I J e r hr s p (p+r) rfl))
    (hB : B = (properChowPushOver a t (J.subschemeι≫s) ha (p+i)).comp
      (gysinOnAt f I J e r hr s (p+i) n hn)) (x : fieldChow s n) :
    A (chernAt ((Scheme.Modules.pullback π).obj F) s d (HasLocalFrames.pullback π h) i (p+r) n (by omega) x) =
      chernAt F t d h i p (p+i) rfl (B x) := by
  subst A
  subst B
  let ei := ((Scheme.Modules.pullbackComp J.subschemeι π).app F) ≪≫
    eqToIso (congrArg (fun z ↦ (Scheme.Modules.pullback z).obj F) hπ)
  exact pushedGysin_chern f I J e r hr s t a ha _ F d (HasLocalFrames.pullback π h) h ei i p n hn x

section
variable {V T : Scheme.{u}} (a : V ⟶ T) [IsClosedImmersion a] (π : T ⟶ V) (ha : a ≫ π = 𝟙 V)
    (t : V ⟶ Spec (.of k)) (d : ℕ) (hr : LocallyRegularSequence a.ker d)
    [AlgebraicGeometry.IsNoetherian T] [AlgebraicGeometry.IsNoetherian V]
    [LocallyOfFiniteType t] [QuasiCompact t] [IsSeparated t]
    [LocallyOfFiniteType (π≫t)] [QuasiCompact (π≫t)] [IsSeparated (π≫t)]

include ha
theorem sectionImage_retraction : a.ker.subschemeι ≫ π = inv a.toImage := by
  change a.imageι ≫ π = _
  apply (cancel_epi a.toImage).mp
  rw [← Category.assoc, a.toImage_imageι, IsIso.hom_inv_id, ha]

theorem sectionImage_over : inv a.toImage ≫ t = a.ker.subschemeι ≫ (π≫t) := by
  rw [←sectionImage_retraction a π ha, Category.assoc]

theorem sectionGysin_chern (E : V.Modules) (b : ℕ) (h : HasLocalFrames E b)
    (i : ℕ) (p n : ℤ) (hn : n=(p+i)+d)
    (A : fieldChow (π≫t) (p+d) →+ fieldChow t p)
    (B : fieldChow (π≫t) n →+ fieldChow t (p+i))
    (hA : A = (properChowPushOver (inv a.toImage) t _ (sectionImage_over a π ha t) p).comp
      (gysinOnAt (𝟙 T) a.ker a.ker (Scheme.IdealSheafData.comap_id a.ker).symm d hr (π≫t) p (p+d) rfl))
    (hB : B = (properChowPushOver (inv a.toImage) t _ (sectionImage_over a π ha t) (p+i)).comp
      (gysinOnAt (𝟙 T) a.ker a.ker (Scheme.IdealSheafData.comap_id a.ker).symm d hr (π≫t) (p+i) n hn))
    (x : fieldChow (π≫t) n) :
    A (chernAt ((Scheme.Modules.pullback π).obj E) (π≫t) b (HasLocalFrames.pullback π h)
       i (p+d) n (by omega) x) = chernAt E t b h i p (p+i) rfl (B x) :=
    pushedGysin_pulled_chern (𝟙 T) a.ker a.ker (Scheme.IdealSheafData.comap_id a.ker).symm d hr
      (π≫t) t (inv a.toImage) (sectionImage_over a π ha t) π (sectionImage_retraction a π ha)
      E b h i p n hn A B hA hB x
/-- The Gysin map through the image of a regular closed section, returned
to the original source of the section using its canonical image isomorphism. -/
def sectionPull (p n : ℤ) (hn : n=p+d) : fieldChow (π≫t) n →+ fieldChow t p :=
  (properChowPushOver (inv a.toImage) t _ (sectionImage_over a π ha t) p).comp
    (gysinOnAt (𝟙 T) a.ker a.ker (Scheme.IdealSheafData.comap_id a.ker).symm d hr (π≫t) p n hn)

private theorem sectionPull_formula (p n : ℤ) (hn : n=p+d) :
    sectionPull a π ha t d hr p n hn =
      (properChowPushOver (inv a.toImage) t _ (sectionImage_over a π ha t) p).comp
      (gysinOnAt (𝟙 T) a.ker a.ker (Scheme.IdealSheafData.comap_id a.ker).symm d hr (π≫t) p n hn) :=
  rfl

theorem sectionPull_chern (E : V.Modules) (b : ℕ) (h : HasLocalFrames E b)
    (i : ℕ) (p n : ℤ) (hn : n=(p+i)+d) (x : fieldChow (π≫t) n) :
    sectionPull a π ha t d hr p (p+d) rfl
      (chernAt ((Scheme.Modules.pullback π).obj E) (π≫t) b (HasLocalFrames.pullback π h)
       i (p+d) n (by omega) x) =
    chernAt E t b h i p (p+i) rfl (sectionPull a π ha t d hr (p+i) n hn x) :=
  sectionGysin_chern a π ha t d hr E b h i p n hn
    (sectionPull a π ha t d hr p (p+d) rfl) (sectionPull a π ha t d hr (p+i) n hn)
    (sectionPull_formula a π ha t d hr p (p+d) rfl) (sectionPull_formula a π ha t d hr (p+i) n hn) x

private theorem sectionPull_chern_of_eq (E : V.Modules) (b : ℕ) (h : HasLocalFrames E b)
    (i : ℕ) (p n : ℤ) (hn : n=(p+i)+d)
    (A : fieldChow (π≫t) (p+d) →+ fieldChow t p)
    (B : fieldChow (π≫t) n →+ fieldChow t (p+i))
    (ha' : A = sectionPull a π ha t d hr p (p+d) rfl)
    (hb' : B = sectionPull a π ha t d hr (p+i) n hn)
    (x : fieldChow (π≫t) n) :
    A (chernAt ((Scheme.Modules.pullback π).obj E) (π≫t) b (HasLocalFrames.pullback π h)
      i (p+d) n (by omega) x) = chernAt E t b h i p (p+i) rfl (B x) :=
  sectionGysin_chern a π ha t d hr E b h i p n hn A B
    (ha'.trans (sectionPull_formula a π ha t d hr p (p+d) rfl))
    (hb'.trans (sectionPull_formula a π ha t d hr (p+i) n hn)) x

end

end
end TruthMines.Core.Geometry.EtaleMotives.NormalDeformation.ChernAction

namespace TruthMines.Core.Geometry.EtaleMotives.NormalDeformation.SmoothDiagonal
open ChangeAmbient ChernAction Projectivization Projectivization.Relative ChowPush
@[expose] public noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) (d : ℕ)
    [SmoothOfRelativeDimension d s] [IsSeparated s] [LocallyOfFiniteType s] [QuasiCompact s]
    [AlgebraicGeometry.IsNoetherian X] (E : X.Modules) (b : ℕ) (h : HasLocalFrames E b)
local notation "j" => pullback.fst s s
local notation "t" => (j) ≫ s
private noncomputable def normalizedDiagonal {K : Type u} [Field K] {Z : Scheme.{u}}
    (z : Z ⟶ Spec (.of K)) : Z ⟶ pullback z z := pullback.diagonal z
local notation "Δ" => normalizedDiagonal s
local notation "I" => Scheme.Hom.ker (Δ)
local notation "uZ" => (I).subschemeι ≫ (t)
local notation "v" => inv (Δ).toImage
local notation "EP" => (Scheme.Modules.pullback (j)).obj E
local notation "hP" => HasLocalFrames.pullback (j) h
attribute [local instance] squareNoetherian NormalDeformation.centerNoetherian

private theorem diagClosed {K : Type u} [Field K] {Z : Scheme.{u}} (z : Z ⟶ Spec (.of K)) [IsSeparated z] :
    IsClosedImmersion (normalizedDiagonal z) := by
  unfold normalizedDiagonal
  infer_instance
private theorem squareFinite {K : Type u} [Field K] {Z : Scheme.{u}} (z : Z ⟶ Spec (.of K)) [LocallyOfFiniteType z] :
    LocallyOfFiniteType (pullback.fst z z ≫ z) := inferInstance
private theorem squareCompact {K : Type u} [Field K] {Z : Scheme.{u}} (z : Z ⟶ Spec (.of K)) [QuasiCompact z] :
    QuasiCompact (pullback.fst z z ≫ z) := inferInstance
private theorem squareSeparated {K : Type u} [Field K] {Z : Scheme.{u}} (z : Z ⟶ Spec (.of K)) [IsSeparated z] :
    IsSeparated (pullback.fst z z ≫ z) := inferInstance
attribute [local instance 2000] diagClosed squareFinite squareCompact squareSeparated
private theorem first_retracts_diagonal : (Δ) ≫ (j) = 𝟙 X := by
  unfold normalizedDiagonal
  exact pullback.diagonal_fst s



private theorem normalized_regular : LocallyRegularSequence (I) d := by
  unfold normalizedDiagonal
  exact locallyRegularSequence_diagonal s d

private theorem diagonalPull_eq_section (p n : ℤ) (hn : n=p+d) :
    diagonalPull s d p n hn = sectionPull (T := pullback s s) (V := X) (Δ) (j) (first_retracts_diagonal s) s d (normalized_regular s d) p n hn :=
  rfl

set_option maxHeartbeats 600000 in
theorem diagonalPull_chern (i : ℕ) (p n : ℤ) (hn : n=(p+i)+d) (x : fieldChow (t) n) :
    diagonalPull s d p (p+d) rfl (chernAt (EP) (t) b (hP) i (p+d) n (by omega) x) =
      chernAt E s b h i p (p+i) rfl (diagonalPull s d (p+i) n hn x) := by
  exact sectionPull_chern_of_eq (T := pullback s s) (V := X) (Δ) (j) (first_retracts_diagonal s)
    s d (normalized_regular s d) E b h i p n hn
    (diagonalPull s d p (p+d) rfl) (diagonalPull s d (p+i) n hn)
    (diagonalPull_eq_section s d p (p+d) rfl) (diagonalPull_eq_section s d (p+i) n hn) x

private theorem exterior_chern_at (i : ℕ) (p a q z w : ℤ) (ha : a=p+i) (hz : z=p+q)
    (hw : w=a+q) (x : fieldChow s a) (y : fieldChow s q) :
    chernAt (EP) (t) b (hP) i z w (by omega) (exteriorAt s a q w hw x y) =
      exteriorAt s p q z hz (chernAt E s b h i p a ha x) y := by
  subst a
  subst z
  subst w
  exact chowChern_exterior s s E b h i p q x y

set_option maxHeartbeats 600000 in
/-- The same identity before specializing the first factor to [X]. -/
theorem intersection_chern_left (i : ℕ) (p a q l u : ℤ) (ha : a=p+i) (hu : u=l+i)
    (he : l+d=p+q) (x : fieldChow s a) (y : fieldChow s q) :
    intersectionAt s d p q l (l+d) he rfl (chernAt E s b h i p a ha x) y =
      chernAt E s b h i l u hu (intersectionAt s d a q u (u+d) (by omega) rfl x y) := by
  subst u
  change diagonalPull s d l (l+d) rfl (exteriorAt s p q (l+d) he (chernAt E s b h i p a ha x) y) = _
  have A := exterior_chern_at s E b h i p a q (l+d) ((l+i)+d) ha he (by omega) x y
  exact (congrArg (diagonalPull s d l (l+d) rfl) A.symm).trans
    (diagonalPull_chern s d E b h i l ((l+i)+d) rfl _)

/-- The class in codimension i obtained by capping the fundamental cycle. -/
def geometricChernClass (i : ℕ) : codimensionGroup s d i :=
  chernAt E s b h i ((d:ℤ)-i) d (by omega) (smoothFundamentalClass s d)

set_option maxHeartbeats 600000 in
/-- Intersection with the geometric Chern class is the original operation
on arbitrary cycles, not just on smooth or geometrically integral supports. -/
theorem intersection_geometricChern (i : ℕ) (p q : ℤ) (hq : q=p+i) (y : fieldChow s q) :
    intersectionAt s d ((d:ℤ)-i) q p (p+d) (by omega) rfl (geometricChernClass s d E b h i) y =
      chernAt E s b h i p q hq y := by
  unfold geometricChernClass
  exact (intersection_chern_left s d E b h i ((d:ℤ)-i) d q p q (by omega) hq (by omega)
    (smoothFundamentalClass s d) y).trans
      (congrArg (chernAt E s b h i p q hq) (intersection_left_unit s d q y))

/-- In the integral direct sum ring multiplication by cᵢ(E) literally
acts by the i-th Chern operator on each homogeneous summand. -/
theorem chowRing_chern_mul (i : ℕ) (z : ℤ) (y : codimensionGroup s d z) :
    DirectSum.of (codimensionGroup s d) (i:ℤ) (geometricChernClass s d E b h i) *
      DirectSum.of (codimensionGroup s d) z y =
    DirectSum.of (codimensionGroup s d) ((i:ℤ)+z)
      (chernAt E s b h i ((d:ℤ)-(i+z)) ((d:ℤ)-z) (by omega) y) := by
  rw [chowRing_of_mul]
  exact congrArg (DirectSum.of (codimensionGroup s d) ((i:ℤ)+z))
    (intersection_geometricChern s d E b h i ((d:ℤ)-(i+z)) ((d:ℤ)-z) (by omega) y)

end
end TruthMines.Core.Geometry.EtaleMotives.NormalDeformation.SmoothDiagonal
