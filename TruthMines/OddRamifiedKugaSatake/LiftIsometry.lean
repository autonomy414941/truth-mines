module

public import TruthMines.OddRamifiedKugaSatake.Reparametrize
public import TruthMines.OddRamifiedKugaSatake.HodgeEntries

/-!
# Rational isometries of the weight-one spaces

The map induced on the rational even algebra realizes to the map
induced by the real isometry. Preservation of the oriented volume
therefore gives Hodge maps in both directions.
-/

@[expose] public section
noncomputable section

namespace TruthMines.OddRamifiedKugaSatake

namespace KS

open CliffordAlgebra
open scoped TensorProduct

variable {V : Type*} [AddCommGroup V] [Module ℚ V]


namespace Descent

variable {W : Type*} [AddCommGroup W] [Module ℚ W]
  {q : QuadraticForm ℚ V} {r : QuadraticForm ℚ W}
  {P : Frame (realForm q)} {T : Frame (realForm r)}


theorem realize_isometry (f : q.IsometryEquiv r) (c : even q) :
    Spin.evenEquiv (realLift f) (realize q c) = realize r (Spin.evenEquiv f c) := by
  have e : ((Spin.evenEquiv (realLift f)).toAlgHom.restrictScalars ℚ).comp (realize q) =
      (realize r).comp (Spin.evenEquiv f).toAlgHom := by
    ext x y : 4
    change Spin.evenEquiv (realLift f) (realize q ((even.ι q).bilin x y)) =
      realize r (Spin.evenEquiv f ((even.ι q).bilin x y))
    rw [realize_pair, Spin.evenEquiv_ι, Spin.evenEquiv_ι, realLift_inc, realLift_inc, realize_pair]
  exact DFunLike.congr_fun e c

def forward (f : q.IsometryEquiv r)
    (h : Spin.evenEquiv (realLift f) P.volume = T.volume) : HodgeHom P T where
  rational := (Spin.evenEquiv f).toLinearMap
  realMap := (Spin.evenEquiv (realLift f)).toLinearMap
  agrees := realize_isometry f
  intertwines c := by
    change Spin.evenEquiv (realLift f) (P.volume * c) =
      T.volume * Spin.evenEquiv (realLift f) c
    rw [map_mul, h]

def inverse (f : q.IsometryEquiv r)
    (h : Spin.evenEquiv (realLift f) P.volume = T.volume) : HodgeHom T P where
  rational := (Spin.evenEquiv f).symm.toLinearMap
  realMap := (Spin.evenEquiv (realLift f)).symm.toLinearMap
  agrees c := by
    apply (Spin.evenEquiv (realLift f)).injective
    change Spin.evenEquiv (realLift f) ((Spin.evenEquiv (realLift f)).symm (realize r c)) =
      Spin.evenEquiv (realLift f) (realize q ((Spin.evenEquiv f).symm c))
    rw [AlgEquiv.apply_symm_apply, realize_isometry, AlgEquiv.apply_symm_apply]
  intertwines c := by
    change (Spin.evenEquiv (realLift f)).symm (T.volume * c) =
      P.volume * (Spin.evenEquiv (realLift f)).symm c
    rw [map_mul, ← h, AlgEquiv.symm_apply_apply]

variable {X : Type*} [AddCommGroup X] [Module ℚ X]
  {s : QuadraticForm ℚ X} {B : Frame (realForm s)}

def compose (L : HodgeHom T B) (F : HodgeHom P T) : HodgeHom P B where
  rational := L.rational.comp F.rational
  realMap := L.realMap.comp F.realMap
  agrees c := by rw [LinearMap.comp_apply, LinearMap.comp_apply, F.agrees, L.agrees]
  intertwines c := by rw [LinearMap.comp_apply, LinearMap.comp_apply, F.intertwines, L.intertwines]

theorem project_hom (F : HodgeHom P T) (φ : Coeff) (x : even (realForm q)) :
    project r φ (F.realMap x) = F.rational (project q φ x) := by
  induction x using induction_even with
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | pure a c => rw [map_smul, F.agrees, project_pure, project_pure, map_smul]

theorem hom_commutes (F : HodgeHom P T) : Commutes P T F.rational := by
  intro φ c
  have h := congrArg (project r φ) (F.intertwines (realize q c))
  rw [project_hom, Frame.J_apply, Frame.J_apply, F.agrees, project_right, project_right] at h
  exact h
end Descent

end KS

end TruthMines.OddRamifiedKugaSatake
