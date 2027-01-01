/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.ExcessIntersection
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.ProperRefinedGysin

/-! # Refined Gysin on an identified Cartesian test
The base structure maps and closed schemes are stated explicitly. The
two rules are exact transports of proper covariance and zero excess. -/
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.ChangeAmbient
open ChowPush
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {k : Type u} [Field k] {X Y Z : Scheme.{u}}
attribute [local instance] NormalDeformation.centerNoetherian
variable (g : Z ⟶ Y) (f : Y ⟶ X) (v : Z ⟶ X) (wv : g ≫ f = v)
  (I : X.IdealSheafData) (J : Y.IdealSheafData) (L : Z.IdealSheafData)
  (eJ : J = I.comap f) (eL : L = J.comap g) (ev : L = I.comap v)
  (n : ℕ) (hI : LocallyRegularSequence I n) (hJ : LocallyRegularSequence J n)

private theorem gysinOn_heq {a b : Z ⟶ X} (hab : a=b)
    {I₁ I₂ : X.IdealSheafData} (hi : I₁=I₂)
    {L₁ L₂ : Z.IdealSheafData} (hl : L₁=L₂)
    (e₁ : L₁=I₁.comap a) (e₂ : L₂=I₂.comap b) (r : ℕ)
    (h₁ : LocallyRegularSequence I₁ r) (h₂ : LocallyRegularSequence I₂ r)
    (s : Z ⟶ Spec (.of k)) [_root_.AlgebraicGeometry.IsNoetherian Z]
    [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
    (p : ℤ) (v : ChowGroup (.ofField s) (p+r)) :
    HEq (gysinOn a I₁ L₁ e₁ r h₁ s p v) (gysinOn b I₂ L₂ e₂ r h₂ s p v) := by
  cases hab
  cases hi
  cases hl
  rfl

include wv eJ in
/-- A closed test centre of the expected codimension gives the same
refined operator, with the two target Chow groups literally identical. -/
theorem gysinOn_sameCodim (s : Z ⟶ Spec (.of k))
    [_root_.AlgebraicGeometry.IsNoetherian Z] [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
    (p : ℤ) (a : ChowGroup (.ofField s) (p+n)) :
    gysinOn v I L ev n hI s p a = gysinOn g J L eL n hJ s p a := by
  let H : LocallyRegularSequence (I.comap f) n := eJ ▸ hJ
  have hl : L=(I.comap f).comap g := eL.trans (congrArg (fun P : Y.IdealSheafData ↦ P.comap g) eJ)
  have l := gysinOn_heq wv.symm (rfl : I=I) hl ev (I.comap_comp g f).symm n hI hI s p a
  have r := gysinOn_heq (rfl : g=g) eJ.symm hl.symm rfl eL n H hJ s p a
  have c := excessIntersection_sameCodimension g f I n H s hI p a
  exact eq_of_heq (l.trans ((heq_of_eq c).trans r))

include wv in
/-- Covariance with the actual identification of the centre map and of
both ambient structure maps, rather than definitional equalities. -/
theorem proper_gysinOn [IsProper g] [_root_.AlgebraicGeometry.IsNoetherian Z] [_root_.AlgebraicGeometry.IsNoetherian Y]
    (s : Y ⟶ Spec (.of k)) [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
    (t : Z ⟶ Spec (.of k)) [LocallyOfFiniteType t] [QuasiCompact t] [IsSeparated t]
    (wt : g ≫ s = t) (i : L.subscheme ⟶ J.subscheme) [IsProper i]
    (w : i ≫ J.subschemeι = L.subschemeι ≫ g)
    (wi : i ≫ J.subschemeι ≫ s = L.subschemeι ≫ t)
    (p : ℤ) (a : ChowGroup (.ofField t) (p+n)) :
    properChowPushOver i (J.subschemeι ≫ s) (L.subschemeι ≫ t) wi p
        (gysinOn v I L ev n hI t p a) =
      gysinOn f I J eJ n hI s p (properChowPushOver g s t wt (p+n) a) := by
  subst v
  subst t
  subst L
  subst J
  have eq : i = testCenterMap g f I :=
    (cancel_mono _).mp (w.trans (testCenter_ambient g f I).symm)
  subst i
  exact refinedGysin_proper g f I n hI s p a


include wv in
/-- The same covariance after identifying both test centres with their geometric
models, in arbitrary compatible degrees. -/
theorem proper_gysinOnAt_models [IsProper g] [_root_.AlgebraicGeometry.IsNoetherian Z] [_root_.AlgebraicGeometry.IsNoetherian Y]
    (s : Y ⟶ Spec (.of k)) [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
    (t : Z ⟶ Spec (.of k)) [LocallyOfFiniteType t] [QuasiCompact t] [IsSeparated t]
    (wt : g ≫ s = t) {C D : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian C] [_root_.AlgebraicGeometry.IsNoetherian D]
    (a : C ⟶ Spec (.of k)) (b : D ⟶ Spec (.of k)) [LocallyOfFiniteType a] [LocallyOfFiniteType b]
    (e : L.subscheme ≅ C) (e' : J.subscheme ≅ D)
    (ha : e.hom ≫ a = L.subschemeι ≫ t) (hb : e'.hom ≫ b = J.subschemeι ≫ s)
    (m : C ⟶ D) [IsProper m] (hm : m ≫ b = a)
    (i : L.subscheme ⟶ J.subscheme) [IsProper i]
    (w : i ≫ J.subschemeι = L.subschemeι ≫ g) (sq : e.hom ≫ m = i ≫ e'.hom)
    (p q : ℤ) (eq : q=p+n) (z : ChowGroup (.ofField t) q) :
    properChowPushOver m b a hm p
      (properChowPushOver e.hom a _ ha p (gysinOnAt v I L ev n hI t p q eq z)) =
      properChowPushOver e'.hom b _ hb p
        (gysinOnAt f I J eJ n hI s p q eq (properChowPushOver g s t wt q z)) := by
  subst q
  have hi : i ≫ J.subschemeι ≫ s = L.subschemeι ≫ t := by
    rw [← Category.assoc,w,Category.assoc,wt]
  have tr := properSquare e.hom m i e'.hom sq _ a _ b ha hm hi hb p
  have gu := proper_gysinOn g f v wv I J L eJ ev n hI s t wt i w hi p z
  exact (DFunLike.congr_fun tr (gysinOn v I L ev n hI t p z)).trans
    (congrArg (properChowPushOver e'.hom b _ hb p) gu)

section Fixed
variable (b : X ⟶ X) [IsProper b] (I : X.IdealSheafData) (hb : I = I.comap b)
    (fixed : I.subschemeι ≫ b = I.subschemeι) (d : ℕ) (hr : LocallyRegularSequence I d)
    (s : X ⟶ Spec (.of k)) [_root_.AlgebraicGeometry.IsNoetherian X]
    [LocallyOfFiniteType s] [IsSeparated s] [QuasiCompact s] (w : b ≫ s = s)
include hb fixed in
/-- A proper endomorphism which preserves the centre scheme-theoretically
and fixes it pointwise as a scheme morphism does not change ordinary Gysin. -/
theorem gysinOn_fixedAmbient (p : ℤ) (a : ChowGroup (.ofField s) (p+d)) :
    gysinOn (𝟙 X) I I I.comap_id.symm d hr s p (properChowPushOver b s s w (p+d) a) =
      gysinOn (𝟙 X) I I I.comap_id.symm d hr s p a := by
  have c := proper_gysinOn b (𝟙 X) b (Category.comp_id b) I I I I.comap_id.symm hb d hr s s w
    (𝟙 I.subscheme) ((Category.id_comp _).trans fixed.symm) (Category.id_comp _) p a
  have r := gysinOn_sameCodim (𝟙 X) b b (Category.id_comp b) I I I hb I.comap_id.symm hb
    d hr hr s p a
  have z := DFunLike.congr_fun (properChowPush_id (I.subschemeι ≫ s) p) (gysinOn b I I hb d hr s p a)
  exact c.symm.trans (z.trans r)

include hb fixed in
theorem gysinOnAt_fixedAmbient (p q : ℤ) (e : q=p+d) (a : ChowGroup (.ofField s) q) :
    gysinOnAt (𝟙 X) I I I.comap_id.symm d hr s p q e (properChowPushOver b s s w q a) =
      gysinOnAt (𝟙 X) I I I.comap_id.symm d hr s p q e a := by
  subst q
  exact gysinOn_fixedAmbient b I hb fixed d hr s w p a
end Fixed

end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.ChangeAmbient
