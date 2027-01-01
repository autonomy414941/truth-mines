/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.GysinBundleTest
/-! # Refined Gysin commutes with the geometric top Chern operator -/
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.ChernAction
open ChangeAmbient ChowPush Projectivization VectorTotalSpace
@[expose] public noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {X Y : Scheme.{u}} (f : Y ⟶ X) (I : X.IdealSheafData) (E : Y.Modules)
    (d : ℕ) (hE : HasLocalFrames E d)
local notation "J" => I.comap f
local notation "j" => (J).subschemeι
local notation "H" => HasLocalFrames.pullback j hE
local notation "F" => (Scheme.Modules.pullback j).obj E
local notation "π" => VectorTotalSpace.projection E d hE
local notation "π'" => VectorTotalSpace.projection (F) d (H)


local notation "z" => affineZero E d hE
local notation "z'" => affineZero (F) d (H)
variable {k : Type u} [Field k] (s : Y ⟶ Spec (.of k)) [_root_.AlgebraicGeometry.IsNoetherian Y]
  [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
variable (r : ℕ) (hr : LocallyRegularSequence I r)
attribute [local instance] NormalDeformation.centerNoetherian NormalDeformation.bundleNoetherian
local notation "sW" => j ≫ s
local notation "sV" => (π) ≫ s
local notation "sV'" => (π') ≫ j ≫ s
open Projectivization.Relative
/-- Compatible presentation of the *existing* highest Chern operator. -/
def topAt {T : Scheme.{u}} (G : T.Modules) (a : T ⟶ Spec (.of k))
    [LocallyOfFiniteType a] [QuasiCompact a] [IsSeparated a]
    (d : ℕ) (h : HasLocalFrames G d) (p n : ℤ) (e : n=p+d) (x : fieldChow a n) :
    fieldChow a p :=
  cast (congrArg (fieldChow a) (show n-d=p by omega)) (Projectivization.Relative.chowChern G a d h d n x)

theorem zeroPush_topAt {T : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian T]
    (G : T.Modules) (a : T ⟶ Spec (.of k)) [LocallyOfFiniteType a] [QuasiCompact a] [IsSeparated a]
    (d : ℕ) (h : HasLocalFrames G d) (p n : ℤ) (e : n=p+d) (x : fieldChow a n) :
    properChowPushOver (affineZero G d h) (VectorTotalSpace.projection G d h ≫ a) a
       (by simp only [affineZero_over_assoc,Category.id_comp]) n x =
     ((-1:ℤ)^d) • fieldFlatChowPull (VectorTotalSpace.projection G d h) a _ rfl (pureFibers G d h)
         p n e (topAt G a d h p n e x) := by
  have ep : p=n-d := by omega
  subst p
  exact affineZero_push_chow G a d h n x

private theorem sign_injective (A : Type*) [AddCommGroup A] (m : ℕ) :
    Function.Injective (((-1:ℤ)^m) • · : A → A) := by
  intro x y h
  have hh := congrArg (((-1:ℤ)^m) • · : A → A) h
  simpa only [smul_smul,←mul_pow,neg_one_mul,neg_neg,one_pow,one_smul] using hh

private theorem compareSigned {A C D : Type*} [AddCommGroup A] [AddCommGroup C] [AddCommGroup D]
    (B : A →+ D) (G : C →+ D) (x y : A) (q zz : C) (v : D) (d : ℕ) (inj : Function.Injective B)
    (flat : B x = G q) (src : zz=((-1:ℤ)^d) • q) (zero : v=G zz) (dst : v=((-1:ℤ)^d) • B y) : x=y := by
  apply inj
  apply sign_injective _ d
  calc
    ((-1:ℤ)^d) • B x = ((-1:ℤ)^d) • G q := congrArg _ flat
    _ = G (((-1:ℤ)^d) • q) := (map_zsmul G _ _).symm
    _ = G zz := congrArg G src.symm
    _ = v := zero.symm
    _ = _ := dst

set_option maxHeartbeats 500000 in
theorem refinedGysin_topChern (p : ℤ) (a : fieldChow s ((p+d)+r)) :
    refinedGysin f I r hr s p (topAt E s d hE (p+r) ((p+d)+r) (by omega) a) =
    topAt (F) (sW) d (H) p (p+d) rfl (refinedGysin f I r hr s (p+d) a) := by
  let x := topAt E s d hE (p+r) ((p+d)+r) (by omega) a
  let y := refinedGysin f I r hr s (p+d) a
  let G := totalTestGysin f I E d hE s r hr (p+d) ((p+d)+r) rfl
  let Q := fieldFlatChowPull (π) s _ rfl (pureFibers E d hE) (p+r) ((p+d)+r) (by omega)
  let B := fieldFlatChowPull (π') (sW) _ rfl (pureFibers (F) d (H)) p (p+d) rfl
  let Z := properChowPushOver (z) (sV) s (by simp only [affineZero_over_assoc,Category.id_comp]) ((p+d)+r)
  let Z' := properChowPushOver (z') (sV') (sW) (by simp only [affineZero_over_assoc,Category.id_comp]) (p+d)
  exact compareSigned B G _ _ (Q x) (Z a) (Z' y) d
    (fieldFlat_bundle_injective (s:=sW) (d:=d) (F) (H) p (p+d) rfl)
    (totalTestGysin_flat f I E d hE s r hr p x).symm
    (zeroPush_topAt E s d hE (p+r) ((p+d)+r) (by omega) a)
    (totalTestGysin_zero f I E d hE s r hr (p+d) a)
    (zeroPush_topAt (F) (sW) d (H) p (p+d) rfl y)

end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.ChernAction
