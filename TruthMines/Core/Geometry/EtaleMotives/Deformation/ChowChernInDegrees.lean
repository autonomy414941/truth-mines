/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.GysinChernOperators
public import TruthMines.Core.Geometry.EtaleMotives.ChowChernSheafIsomorphism
/-! # Geometric Chern actions with explicit source and target degrees
For applying the operations to a product, all dimensions are displayed so
that comparisons of the two orders of subtraction do not transport cycles. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.Geometry.EtaleMotives.NormalDeformation.ChernAction
open Projectivization Projectivization.Relative ProjectiveSpace ChowPush
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {k : Type u} [Field k] {U V : Scheme.{u}}
    (f : U ⟶ V) (E : V.Modules) (s : U ⟶ Spec (.of k)) (t : V ⟶ Spec (.of k)) (e : f≫t=s)
    [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
    [LocallyOfFiniteType t] [QuasiCompact t] [IsSeparated t] (d : ℕ) (h : HasLocalFrames E d)

theorem chernAt_iso [AlgebraicGeometry.IsNoetherian V] (F : V.Modules) (hF : HasLocalFrames F d) (a : E≅F) (i : ℕ)
    (p n : ℤ) (hn : n=p+i) (x : fieldChow t n) :
    chernAt E t d h i p n hn x = chernAt F t d hF i p n hn x := by
  let u := Graded.single t n x
  have hu : u n = x := Pi.single_eq_same n x
  rw [←hu,chernAt_evaluate E t d h i p n hn u,chernAt_evaluate F t d hF i p n hn u,
    chowChernFamily_iso t d h hF a i]

/-- On a line sheaf the first degree operation is the actual Cartier action
constructed using rational equivalence, with its ordinary sign. -/
theorem chernAt_line [AlgebraicGeometry.IsNoetherian V] (M : V.Modules) (hM : IsRankOneSchemeModule M)
    (p : ℤ) (x : fieldChow t (p+1)) :
    chernAt M t 1 ((hasLocalFrames_one M).mpr hM) 1 p (p+1) (by simp) x =
      separatedChowCap t p hM x := by
  let a := Graded.single t (p+1) x
  have ha : a (p+1)=x := Pi.single_eq_same _ _
  rw [←ha,chernAt_evaluate M t 1 ((hasLocalFrames_one M).mpr hM) 1 p (p+1) (by simp) a,
    chowChernFamily_line]
  rfl

theorem chernAt_proper [IsProper f] [AlgebraicGeometry.IsNoetherian U] [AlgebraicGeometry.IsNoetherian V]
    (i : ℕ) (p n : ℤ) (hn : n=p+i) (x : fieldChow s n) :
    properChowPushOver f t s e p (chernAt ((Scheme.Modules.pullback f).obj E) s d
      (HasLocalFrames.pullback f h) i p n hn x) =
      chernAt E t d h i p n hn (properChowPushOver f t s e n x) := by
  have hpn : p=n-i := by omega
  subst p
  exact chowChern_proper f E s t e d h i n x

theorem chernAt_flat [LocallyOfFiniteType f] [QuasiCompact f] [Flat f]
    [AlgebraicGeometry.IsNoetherian U] [AlgebraicGeometry.IsNoetherian V]
    {v : ℕ} (hv : FibersOfPureDimension f v) (i : ℕ) (p n a b : ℤ)
    (hn : n=p+i) (hb : b=a+i) (ha : a=p+v) (hbb : b=n+v) (x : fieldChow t n) :
    fieldFlatChowPull f t s e hv p a ha (chernAt E t d h i p n hn x) =
      chernAt ((Scheme.Modules.pullback f).obj E) s d (HasLocalFrames.pullback f h) i a b hb
        (fieldFlatChowPull f t s e hv n b hbb x) := by
  have hpn : p=n-i := by omega
  have hab : a=b-i := by omega
  subst p
  subst a
  exact chowChern_flat f E s t e d h hv i n b hbb x
end
end TruthMines.Core.Geometry.EtaleMotives.NormalDeformation.ChernAction
