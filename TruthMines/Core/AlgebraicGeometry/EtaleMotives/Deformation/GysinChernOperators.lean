/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.GysinChernTransport
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.HigherChowChernClasses
/-! # Refined Gysin maps commute with all Chern classes
This is Fulton's *Intersection Theory*, second edition, §6.3, Proposition 6.3:
the bundle is on the test scheme, and its restriction is on the inverse-image center.
The comparison on projective families uses the intrinsic positive twisting
sheaf and the genuine Cartesian isomorphism of projectivizations. It does
not require a regular embedding after base change. -/
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.ChernAction
open Projectivization Projectivization.Relative ProjectiveSpace ChangeAmbient
@[expose] public noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {k : Type u} [Field k] {X Y : Scheme.{u}} (f : Y ⟶ X) (I : X.IdealSheafData)
    (r : ℕ) (hr : LocallyRegularSequence I r) (s : Y ⟶ Spec (.of k))
    [_root_.AlgebraicGeometry.IsNoetherian Y] [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
local notation "j" => (I.comap f).subschemeι
attribute [local instance] NormalDeformation.centerNoetherian

/-- Naturality of every Chern operation for refined pullback along a
regular immersion, on the actual scheme-theoretic inverse image. -/
theorem gysinFamily_chowChern (E : Y.Modules) (d : ℕ) (h : HasLocalFrames E d) (i : ℕ)
    (a : fieldChowFamily s) :
    gysinFamily f I r hr s (chowChernFamily E s d h i a) =
      chowChernFamily ((Scheme.Modules.pullback j).obj E) (j ≫ s) d (HasLocalFrames.pullback j h) i
        (gysinFamily f I r hr s a) := by
  cases i with
  | zero => simp only [chowChernFamily_zero,AddMonoidHom.id_apply]
  | succ m =>
    by_cases hm : m+1 ≤ d
    · cases d with
      | zero => omega
      | succ n =>
        have : Y.IsSeparated := ⟨by rw [← terminal.comp_from s]; infer_instance⟩
        have : (I.comap f).subscheme.IsSeparated := ⟨by rw [← terminal.comp_from (j ≫ s)]; infer_instance⟩
        let F := (Scheme.Modules.pullback j).obj E
        let hF := HasLocalFrames.pullback j h
        let π := projection E (n+1) h
        let ρ := projection F (n+1) hF
        let H := isPolarizedBundle E n h s
        let H' := isPolarizedBundle F n hF (j ≫ s)
        have : IsProper π := (H.proper_flat n k π s _).1
        have : Flat π := (H.proper_flat n k π s _).2
        have : IsProper ρ := (H'.proper_flat n k ρ (j ≫ s) _).1
        have : Flat ρ := (H'.proper_flat n k ρ (j ≫ s) _).2
        let := noetherianOverField (π ≫ s)
        let := noetherianOverField (ρ ≫ j ≫ s)
        let b := ChangeBase.map j E (n+1) h
        let sq := ChangeBase.cartesian j E (n+1) h
        let z : Fin (n+1) := ⟨m,by omega⟩
        change gysinFamily f I r hr s (chowChernFamily E s (n+1) h (z.val+1) a) =
          chowChernFamily F (j ≫ s) (n+1) hF (z.val+1) _
        simp only [chowChernFamily_succ]
        exact ChowChern.positive_transport π ρ s (j ≫ s) H H' (gysinFamily f I r hr s)
          (modelFamily f I r hr s π ρ b sq)
          (modelFamily_pull f I r hr s π ρ b sq (polarized_pureDimension n k π s _ H)
            (polarized_pureDimension n k ρ (j ≫ s) _ H'))
          (modelFamily_cap f I r hr s π ρ b sq (H.rankOne n k π s _) (H'.rankOne n k ρ (j ≫ s) _)
            (ChangeBase.positiveTwistIso j E (n+1) h)) z a
    · rw [chowChernFamily_above_rank E s d h (by omega),chowChernFamily_above_rank
            ((Scheme.Modules.pullback j).obj E) (j ≫ s) d (HasLocalFrames.pullback j h) (by omega)]
      simp
/-- A displayed-degree form of the existing integral Chern action.
The argument giving equality of dimensions only transports the result. -/
def chernAt {T : Scheme.{u}} (E : T.Modules) (t : T ⟶ Spec (.of k))
    [LocallyOfFiniteType t] [QuasiCompact t] [IsSeparated t] (d : ℕ) (h : HasLocalFrames E d)
    (i : ℕ) (p n : ℤ) (hn : n=p+i) : fieldChow t n →+ fieldChow t p := by
  have hp : p=n-i := by omega
  subst p
  exact chowChern E t d h i n

theorem chernAt_evaluate {T : Scheme.{u}} (E : T.Modules) (t : T ⟶ Spec (.of k))
    [LocallyOfFiniteType t] [QuasiCompact t] [IsSeparated t] (d : ℕ) (h : HasLocalFrames E d)
    (i : ℕ) (p n : ℤ) (hn : n=p+i) (x : fieldChowFamily t) :
    chernAt E t d h i p n hn (x n) = chowChernFamily E t d h i x p := by
  have hp : p=n-i := by omega
  subst p
  exact chowChern_evaluate E t d h i n x

/-- Single-cycle, degree-explicit form: no polarization, pullback bundle
comparison, or Cartesian square is assumed separately. -/
theorem refinedGysin_chowChern (E : Y.Modules) (d : ℕ) (h : HasLocalFrames E d)
    (i : ℕ) (p : ℤ) (x : fieldChow s ((p+i)+r)) :
    refinedGysin f I r hr s p (chernAt E s d h i (p+r) ((p+i)+r) (by omega) x) =
    chernAt ((Scheme.Modules.pullback j).obj E) (j ≫ s) d (HasLocalFrames.pullback j h) i p (p+i) rfl
      (refinedGysin f I r hr s (p+i) x) := by
  let a := Graded.single s ((p+i)+r) x
  have e := congrFun (gysinFamily_chowChern f I r hr s E d h i a) p
  change refinedGysin f I r hr s p (chowChernFamily E s d h i a (p+r)) = _ at e
  rw [← chernAt_evaluate E s d h i (p+r) ((p+i)+r) (by omega) a,
    ← chernAt_evaluate _ (j ≫ s) d (HasLocalFrames.pullback j h) i p (p+i) rfl
      (gysinFamily f I r hr s a)] at e
  have ha : a ((p+i)+r)=x := Pi.single_eq_same _ _
  change refinedGysin f I r hr s p (chernAt E s d h i (p+r) ((p+i)+r) _ (a _)) =
    chernAt _ (j ≫ s) d _ i p (p+i) rfl (refinedGysin f I r hr s (p+i) (a _)) at e
  simpa only [ha] using e

end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.ChernAction
