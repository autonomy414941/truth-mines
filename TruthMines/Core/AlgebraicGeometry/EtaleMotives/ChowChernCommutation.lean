/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.HigherChowChernClasses
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.SeparatedChernCommutation

/-! # Commuting integral Chern operations on Chow homology

The hyperplane relation and its unique coefficients transport a commuting
operator. In particular all the Chern operations of two different vector
sheaves commute; neither sheaf is required to split globally. -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Function
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization.Relative
open ProjectiveSpace
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}}
  (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem lineFamily_comm {M N : X.Modules}
    (hM : IsRankOneSchemeModule M) (hN : IsRankOneSchemeModule N) :
    letI := noetherianOverField s
    Function.Commute (Graded.cap s hN : fieldChowFamily s → fieldChowFamily s)
      (Graded.cap s hM) := by
  let := noetherianOverField s
  intro a
  funext k
  exact DFunLike.congr_fun (ChowPush.separatedChowCap_comm s k hM hN) (a ((k+1)+1))

/-- A line cap commutes with every Chern operation of a vector sheaf. -/
theorem lineCap_chowChernFamily (E : X.Modules) (d : ℕ) (h : HasLocalFrames E d)
    {L : X.Modules} (hL : IsRankOneSchemeModule L) (j : ℕ) (a : fieldChowFamily s) :
    letI := noetherianOverField s
    Graded.cap s hL (chowChernFamily E s d h j a) = chowChernFamily E s d h j (Graded.cap s hL a) := by
  let := noetherianOverField s
  cases j with
  | zero => simp
  | succ j =>
    by_cases hj : j < d
    · cases d with
      | zero => omega
      | succ n =>
        let z : Fin (n+1) := ⟨j,hj⟩
        let π := projection E (n+1) h
        let H := isPolarizedBundle E n h s
        have : IsProper π := (H.proper_flat n K _ s _).1
        have : Flat π := (H.proper_flat n K _ s _).2
        let := noetherianOverField (π ≫ s)
        let hM := H.rankOne n K π s _
        let hL' := isRankOneSchemeModule_pullback π hL
        change Graded.cap s hL (chowChernFamily E s (n+1) h (z.val+1) a) =
          chowChernFamily E s (n+1) h (z.val+1) _
        simp only [chowChernFamily_succ]
        apply ChowChern.positive_transport π π s s H H _ (Graded.cap (π ≫ s) hL') ?_ ?_ z a
        · intro b
          exact Graded.pull_cap π s (π ≫ s) rfl (polarized_pureDimension n K π s _ H) hL b
        · exact lineFamily_comm (π ≫ s) hM hL'
    · rw [chowChernFamily_above_rank E s d h (by omega)]
      simp

/-- Chern operations of two arbitrary finite locally free sheaves commute on
ordinary integral Chow homology in all orders. -/
theorem chowChernFamily_comm (E F : X.Modules) (e d : ℕ)
    (he : HasLocalFrames E e) (hf : HasLocalFrames F d)
    (i j : ℕ) (a : fieldChowFamily s) :
    chowChernFamily E s e he i (chowChernFamily F s d hf j a) =
      chowChernFamily F s d hf j (chowChernFamily E s e he i a) := by
  let := noetherianOverField s
  cases j with
  | zero => simp
  | succ j =>
    by_cases hj : j < d
    · cases d with
      | zero => omega
      | succ n =>
        let z : Fin (n+1) := ⟨j,hj⟩
        let π := projection F (n+1) hf
        let H := isPolarizedBundle F n hf s
        have : IsProper π := (H.proper_flat n K _ s _).1
        have : Flat π := (H.proper_flat n K _ s _).2
        let := noetherianOverField (π ≫ s)
        let E' := (Scheme.Modules.pullback π).obj E
        let he' := HasLocalFrames.pullback π he
        let hL := H.rankOne n K π s _
        change chowChernFamily E s e he i (chowChernFamily F s (n+1) hf (z.val+1) a) =
          chowChernFamily F s (n+1) hf (z.val+1) _
        simp only [chowChernFamily_succ]
        apply ChowChern.positive_transport π π s s H H _ (chowChernFamily E' (π ≫ s) e he' i) ?_ ?_ z a
        · intro b
          exact (chowChernFamily_flat π E (π ≫ s) s rfl e he (polarized_pureDimension n K π s _ H) i b).symm
        · intro b
          exact (lineCap_chowChernFamily (π ≫ s) E' e he' hL i b).symm
    · rw [chowChernFamily_above_rank F s d hf (by omega)]
      simp
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization.Relative
