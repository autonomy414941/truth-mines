/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.UniversalQuotientBaseChange
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorSheafChowChern
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowChernNaturality

/-! # Proper and flat functoriality of higher Chern-class operations on integral Chow groups

The scheme fiber square, its global positive twist, and every relative
dimension assertion on the upper horizontal arrow are constructed, not
assumptions on the caller. Stacks, Intersection Theory, 42.38.4–5.
-/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization.Relative
open ProjectiveSpace
universe u
variable {K : Type u} [Field K] {X Y : Scheme.{u}} (f : X ⟶ Y) (E : Y.Modules)
  (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
  (t : Y ⟶ Spec (.of K)) [LocallyOfFiniteType t] [QuasiCompact t] [IsSeparated t]
  (e : f ≫ t = s) (d : ℕ) (h : HasLocalFrames E d)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem chowChernFamily_proper [IsProper f] (i : ℕ) (a : fieldChowFamily s) :
    letI := noetherianOverField s
    letI := noetherianOverField t
    Graded.push f t s e (chowChernFamily ((Scheme.Modules.pullback f).obj E) s d (HasLocalFrames.pullback f h) i a) =
      chowChernFamily E t d h i (Graded.push f t s e a) := by
  let := noetherianOverField s
  let := noetherianOverField t
  cases i with
  | zero => simp only [chowChernFamily_zero,AddMonoidHom.id_apply]
  | succ j =>
    by_cases hj : j+1 ≤ d
    · cases d with
      | zero => omega
      | succ n =>
        have : X.IsSeparated := ⟨by rw [←terminal.comp_from s]; infer_instance⟩
        have : Y.IsSeparated := ⟨by rw [←terminal.comp_from t]; infer_instance⟩
        let z : Fin (n+1) := ⟨j,by omega⟩
        let π := projection ((Scheme.Modules.pullback f).obj E) (n+1) (HasLocalFrames.pullback f h)
        let ρ := projection E (n+1) h
        let H := isPolarizedBundle ((Scheme.Modules.pullback f).obj E) n (HasLocalFrames.pullback f h) s
        let G := isPolarizedBundle E n h t
        have : IsProper π := (H.proper_flat n K π s _).1
        have : Flat π := (H.proper_flat n K π s _).2
        have : IsProper ρ := (G.proper_flat n K ρ t _).1
        have : Flat ρ := (G.proper_flat n K ρ t _).2
        let := noetherianOverField (π ≫ s)
        let := noetherianOverField (ρ ≫ t)
        let l := ChangeBase.map f E (n+1) h
        have sq := ChangeBase.cartesian f E (n+1) h
        have : IsProper l := MorphismProperty.of_isPullback sq.flip (inferInstance : IsProper f)
        change Graded.push f t s e (chowChernFamily ((Scheme.Modules.pullback f).obj E) s (n+1) (HasLocalFrames.pullback f h) (z.val+1) a) =
          chowChernFamily E t (n+1) h (z.val+1) _
        simp only [chowChernFamily_succ]
        exact ChowChern.positive_proper π ρ s t H G f l sq e (ChangeBase.positiveTwistIso f E (n+1) h) z a
    · rw [chowChernFamily_above_rank ((Scheme.Modules.pullback f).obj E) s d (HasLocalFrames.pullback f h) (by omega),chowChernFamily_above_rank E t d h (by omega)]
      simp

theorem chowChernFamily_flat [LocallyOfFiniteType f] [QuasiCompact f] [Flat f]
    {v : ℕ} (hv : FibersOfPureDimension f v) (i : ℕ) (a : fieldChowFamily t) :
    letI := noetherianOverField s
    letI := noetherianOverField t
    Graded.pull f t s e hv (chowChernFamily E t d h i a) =
      chowChernFamily ((Scheme.Modules.pullback f).obj E) s d (HasLocalFrames.pullback f h) i (Graded.pull f t s e hv a) := by
  let := noetherianOverField s
  let := noetherianOverField t
  cases i with
  | zero => simp only [chowChernFamily_zero,AddMonoidHom.id_apply]
  | succ j =>
    by_cases hj : j+1 ≤ d
    · cases d with
      | zero => omega
      | succ n =>
        have : X.IsSeparated := ⟨by rw [←terminal.comp_from s]; infer_instance⟩
        have : Y.IsSeparated := ⟨by rw [←terminal.comp_from t]; infer_instance⟩
        let z : Fin (n+1) := ⟨j,by omega⟩
        let π := projection E (n+1) h
        let ρ := projection ((Scheme.Modules.pullback f).obj E) (n+1) (HasLocalFrames.pullback f h)
        let H := isPolarizedBundle E n h t
        let G := isPolarizedBundle ((Scheme.Modules.pullback f).obj E) n (HasLocalFrames.pullback f h) s
        have : IsProper π := (H.proper_flat n K π t _).1
        have : Flat π := (H.proper_flat n K π t _).2
        have : IsProper ρ := (G.proper_flat n K ρ s _).1
        have : Flat ρ := (G.proper_flat n K ρ s _).2
        let := noetherianOverField (π ≫ t)
        let := noetherianOverField (ρ ≫ s)
        let l := ChangeBase.map f E (n+1) h
        have sq := ChangeBase.cartesian f E (n+1) h
        have : LocallyOfFiniteType l := MorphismProperty.of_isPullback sq.flip (inferInstance : LocallyOfFiniteType f)
        have : QuasiCompact l := MorphismProperty.of_isPullback sq.flip (inferInstance : QuasiCompact f)
        have : Flat l := MorphismProperty.of_isPullback sq.flip (inferInstance : Flat f)
        change Graded.pull f t s e hv (chowChernFamily E t (n+1) h (z.val+1) a) =
          chowChernFamily ((Scheme.Modules.pullback f).obj E) s (n+1) (HasLocalFrames.pullback f h) (z.val+1) _
        simp only [chowChernFamily_succ]
        exact ChowChern.positive_flat π ρ t s H G f l sq e hv (ChowPush.pureDimension_of_cartesian sq.flip hv)
          (ChangeBase.positiveTwistIso f E (n+1) h) z a
    · rw [chowChernFamily_above_rank E t d h (by omega),chowChernFamily_above_rank ((Scheme.Modules.pullback f).obj E) s d (HasLocalFrames.pullback f h) (by omega)]
      simp

/-- Single-degree, integral projection formula. No comparison square or
polarization identification is a parameter. -/
theorem chowChern_proper [IsProper f] (i : ℕ) (p : ℤ) (a : fieldChow s p) :
    letI := noetherianOverField s
    letI := noetherianOverField t
    ChowPush.properChowPushOver f t s e (p-i) (chowChern ((Scheme.Modules.pullback f).obj E) s d
      (HasLocalFrames.pullback f h) i p a) = chowChern E t d h i p (ChowPush.properChowPushOver f t s e p a) := by
  let := noetherianOverField s
  let := noetherianOverField t
  let g := Graded.single s p a
  have H := congrFun (chowChernFamily_proper f E s t e d h i g) (p-i)
  change ChowPush.properChowPushOver f t s e (p-i) (chowChernFamily _ s d _ i g (p-i)) =
    chowChernFamily E t d h i (Graded.push f t s e g) (p-i) at H
  rw [←chowChern_evaluate _ s d _ i p g, ←chowChern_evaluate E t d h i p (Graded.push f t s e g)] at H
  have hgp : g p = a := Pi.single_eq_same p a
  change ChowPush.properChowPushOver f t s e (p-i) (chowChern _ s d _ i p (g p)) =
    chowChern E t d h i p (ChowPush.properChowPushOver f t s e p (g p)) at H
  simpa only [hgp] using H

/-- Single-degree flat base-change formula for arbitrary pure relative dimension. -/
theorem chowChern_flat [LocallyOfFiniteType f] [QuasiCompact f] [Flat f]
    {v : ℕ} (hv : FibersOfPureDimension f v) (i : ℕ) (p q : ℤ) (hq : q=p+v) (a : fieldChow t p) :
    letI := noetherianOverField s
    letI := noetherianOverField t
    fieldFlatChowPull f t s e hv (p-i) (q-i) (by omega) (chowChern E t d h i p a) =
      chowChern ((Scheme.Modules.pullback f).obj E) s d (HasLocalFrames.pullback f h) i q
        (fieldFlatChowPull f t s e hv p q hq a) := by
  let := noetherianOverField s
  let := noetherianOverField t
  let g := Graded.single t p a
  have H := congrFun (chowChernFamily_flat f E s t e d h hv i g) (q-i)
  rw [Graded.pull_apply f t s e hv (q-i) (p-i) (by omega),
    ←chowChern_evaluate E t d h i p g,
    ←chowChern_evaluate _ s d _ i q (Graded.pull f t s e hv g),
    Graded.pull_apply f t s e hv q p hq] at H
  have hgp : g p = a := Pi.single_eq_same p a
  simpa only [hgp] using H

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization.Relative
