/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.HomogeneousChowCharacter

/-! # Proper and flat functoriality on the individual Chow groups

Scalar extension of the integral projection formulas commutes with the
factorial normalization, including in positive characteristic of the scheme. -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization.Relative
open ProjectiveSpace TensorChangeBase
universe u
variable {K : Type u} [Field K] {X Y : Scheme.{u}}
  (f : Y ⟶ X) (s : X ⟶ Spec (.of K)) (t : Y ⟶ Spec (.of K))
  [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
  [LocallyOfFiniteType t] [QuasiCompact t] [IsSeparated t]
  (e : f ≫ s=t) (E : X.Modules) (r : ℕ) (h : HasLocalFrames E r)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

local notation "QCH(" s ")" => (@ChowPush.RationalChowGroup _ (noetherianOverField s) (CycleDimensionFunction.ofField s))

private theorem normalize_square {A B C D : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
    (u : A →+ B) (v : C →+ D) (a : A →+ C) (b : B →+ D)
    (h : ∀ x, b (u x)=v (a x)) (c : ℚ) (x : TensorProduct ℤ ℚ A) :
    b.toIntLinearMap.baseChange ℚ ((c • u.toIntLinearMap.baseChange ℚ) x) =
      (c • v.toIntLinearMap.baseChange ℚ) (a.toIntLinearMap.baseChange ℚ x) := by
  induction x using TensorProduct.inductionOn with
  | tmul q x =>
    simp only [LinearMap.smul_apply,map_smul,LinearMap.baseChange_tmul,AddMonoidHom.coe_toIntLinearMap,h]
  | add _ _ ha hb => simp only [map_add,ha,hb]

/-- The projection formula for the rational character, at each ordinary dimension. -/
theorem chowCharacterAt_proper [IsProper f] (i : ℕ) (p : ℤ) (x : QCH(t) p) :
    letI := noetherianOverField s
    letI := noetherianOverField t
    ChowPush.ratMap (ChowPush.properChowPushOver f s t e (p-i))
      (chowCharacterAt t ((Scheme.Modules.pullback f).obj E) r (h.pullback f) i p x) =
      chowCharacterAt s E r h i p (ChowPush.ratMap (ChowPush.properChowPushOver f s t e p) x) := by
  have := noetherianOverField s
  have := noetherianOverField t
  apply normalize_square
  intro a
  let v := Graded.single t p a
  have hv : v p=a := Pi.single_eq_same p a
  let P := Graded.push f s t e
  rw [← hv,chowNewtonAt_evaluate]
  change P (chowNewton t _ _ _ i v) (p-i) = chowNewtonAt s E r h i p (P v p)
  rw [chowNewtonAt_evaluate]
  exact congrFun (chowNewton_proper s f t e E r h i v) _

omit [IsSeparated s] [IsSeparated t] in
private theorem gradedPull_eval [LocallyOfFiniteType f] [QuasiCompact f] [Flat f] {v : ℕ}
    (hv : FibersOfPureDimension f v) (p q : ℤ) (eq : q=p+v) (a : fieldChowFamily s) :
    letI := noetherianOverField s
    letI := noetherianOverField t
    Graded.pull f s t e hv a q = fieldFlatChowPull f s t e hv p q eq (a p) := by
  have h : p=q-v := by omega
  subst p
  rfl

/-- A flat map of pure relative dimension v raises the input and output
dimensions by v. No pullback on Chow is asserted for arbitrary morphisms. -/
theorem chowCharacterAt_flat [LocallyOfFiniteType f] [QuasiCompact f] [Flat f]
    {v : ℕ} (hv : FibersOfPureDimension f v) (i : ℕ) (p q : ℤ) (eq : q=p+v) (x : QCH(s) p) :
    letI := noetherianOverField s
    letI := noetherianOverField t
    ChowPush.ratMap (fieldFlatChowPull f s t e hv (p-i) (q-i) (by omega))
      (chowCharacterAt s E r h i p x) =
    chowCharacterAt t ((Scheme.Modules.pullback f).obj E) r (h.pullback f) i q
      (ChowPush.ratMap (fieldFlatChowPull f s t e hv p q eq) x) := by
  have := noetherianOverField s
  have := noetherianOverField t
  apply normalize_square
  intro a
  let z := Graded.single s p a
  have hz : z p=a := Pi.single_eq_same p a
  let P := Graded.pull f s t e hv
  rw [← hz,chowNewtonAt_evaluate,← gradedPull_eval f s t e hv (p-i) (q-i),
    ← gradedPull_eval f s t e hv p q eq z,chowNewtonAt_evaluate]
  exact congrFun (chowNewton_flat s f t e E r h hv i z) _
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization.Relative
