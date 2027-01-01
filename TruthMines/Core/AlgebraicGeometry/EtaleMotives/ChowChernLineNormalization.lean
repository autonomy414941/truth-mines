/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.RankOneProjectiveQuotient
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorSheafChowChern

/-! # Agreement of Grothendieck's higher Chern construction with Cartier cap

In rank one the signed projective relation has exactly one term. The
genuine tautological quotient is then the pulled line itself, so uniqueness
in the relation recovers the classical Cartier operation with positive sign.
-/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization.Relative
open ProjectiveSpace
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}} (E : X.Modules) (h : HasLocalFrames E 1)
  (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Stacks 42.37.2: for a line bundle, our first Chern class acts by the
existing integral Cartier intersection on every Chow dimension. -/
theorem chowChernFamily_line :
    letI := noetherianOverField s
    chowChernFamily E s 1 h 1 = Graded.cap s ((hasLocalFrames_one E).mp h) := by
  let := noetherianOverField s
  have : X.IsSeparated := ⟨by rw [←terminal.comp_from s]; infer_instance⟩
  let π := projection E 1 h
  let L := twist E 1 h 1
  let hE := (hasLocalFrames_one E).mp h
  let H := isPolarizedBundle E 0 h s
  have : IsProper π := (H.proper_flat 0 K π s L).1
  have : Flat π := (H.proper_flat 0 K π s L).2
  let := noetherianOverField (π ≫ s)
  let hr := polarized_pureDimension 0 K π s L H
  let hL := H.rankOne 0 K π s L
  let F := Graded.pull π s (π ≫ s) rfl hr
  let C := Graded.cap (π ≫ s) hL
  have heq := Graded.cap_iso (π ≫ s) (asIso (tautologicalQuotient E 1 h))
    (isRankOneSchemeModule_pullback π hE) hL
  apply AddMonoidHom.ext; intro a
  let z : Fin 1 := 0
  have HH : (∑ j : Fin 1, C^[0-j.val] (F (((-1:ℤ)^j.val) • (Graded.cap s hE a)))) = C^[0+1] (F a) := by
    simp only [Fin.sum_univ_one,Fin.val_zero,Nat.zero_sub,Function.iterate_zero_apply,pow_zero,
      one_smul]
    exact (Graded.pull_cap π s (π ≫ s) rfl hr hE a).symm.trans
      (congrArg (fun g ↦ g (F a)) heq)
  have eq := congrFun (ChowChern.grothendieck_unique π s H a (fun _ ↦ Graded.cap s hE a) HH) z
  change ChowChern.positive π s H z a = Graded.cap s hE a
  exact eq.symm

/-- In an individual Chow group the degree-one operator of a line bundle
is precisely Cartier intersection, with only the canonical degree transport. -/
theorem chowChern_line_apply (p : ℤ) (a : fieldChow s p) :
    letI := noetherianOverField s
    chowChern E s 1 h 1 p a = separatedChowCap s (p-1) ((hasLocalFrames_one E).mp h)
      (cast (congrArg (fieldChow s) (show p = (p-1)+1 by omega)) a) := by
  let := noetherianOverField s
  let g := Graded.single s p a
  have hs (q : ℤ) (e : p = q) : g q = cast (congrArg (fieldChow s) e) a := by
    subst q
    exact Pi.single_eq_same p a
  have H := congrFun (congrArg (fun F : fieldChowFamily s →+ fieldChowFamily s ↦ F g)
    (chowChernFamily_line E h s)) (p-1)
  change chowChernFamily E s 1 h 1 g (p-1) = separatedChowCap s (p-1) _ (g ((p-1)+1)) at H
  change chowChernFamily E s 1 h 1 g (p-1) = _
  exact H.trans (congrArg _ (hs ((p-1)+1) (by omega)))

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization.Relative
