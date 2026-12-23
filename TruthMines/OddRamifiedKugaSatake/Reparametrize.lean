module

public import TruthMines.OddRamifiedKugaSatake.OneTerm

/-!
# Polarization pullback and the single-term obstruction after reparametrization

Pull the target form back by any rational linear equivalence. A
one-term identity for the reparametrized tensor forces that very
equivalence to be a similarity.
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

def pull (r : QuadraticForm ℚ W) (f : V ≃ₗ[ℚ] W) :
    (r.comp f.toLinearMap).IsometryEquiv r where
  __ := f
  map_app' _ := rfl

theorem real_isometry_value (f : q.IsometryEquiv r) (x : Space V) :
    realForm r ((LinearEquiv.baseChange ℚ ℝ V W f.toLinearEquiv) x) = realForm q x := by
  have e : (realForm r).comp ((LinearEquiv.baseChange ℚ ℝ V W f.toLinearEquiv)).toLinearMap = realForm q := by
    apply baseChange_ext
    intro v
    change realForm r ((LinearEquiv.baseChange ℚ ℝ V W f.toLinearEquiv) (1 ⊗ₜ[ℚ] v)) = realForm q (inc v)
    rw [LinearEquiv.baseChange_tmul]
    change realForm r (inc (f v)) = realForm q (inc v)
    rw [realForm_inc, realForm_inc, f.map_app]
  exact DFunLike.congr_fun e x

def realLift (f : q.IsometryEquiv r) : (realForm q).IsometryEquiv (realForm r) where
  __ := (LinearEquiv.baseChange ℚ ℝ V W f.toLinearEquiv)
  map_app' := real_isometry_value f

theorem realLift_inc (f : q.IsometryEquiv r) (v : V) :
    realLift f (inc v) = inc (f v) :=
  LinearEquiv.baseChange_tmul ℚ ℝ V W (e := f.toLinearEquiv) 1 v

theorem isometry_tensor (f : q.IsometryEquiv r) (d : W) (x : V) (c : even q) :
    Spin.kappa q (f.symm d) x c = (Spin.evenEquiv f).symm
      (Spin.kappa r d (f x) (Spin.evenEquiv f c)) := by
  have he := Spin.natural f (f.symm d) x c
  rw [f.apply_symm_apply, Spin.evenEquiv_symm] at he
  exact he.symm

/-- Even an arbitrary rational change of vector input cannot make one
term sufficient unless the two rational forms are similar. -/
theorem reparametrized [FiniteDimensional ℚ V] (f : V ≃ₗ[ℚ] W)
    (g : (realForm q).IsometryEquiv (realForm r)) {e : V} {d : W}
    (he : q e ≠ 0) (hd : r d ≠ 0) (L : even r →ₗ[ℚ] even q) (F : even q →ₗ[ℚ] even r)
    (h : ∀ x c, Spin.kappa q e x c = L (Spin.kappa r d (f x) (F c))) :
    ∃ a : ℚ, a ≠ 0 ∧ ∀ x, r (f x) = a * q x := by
  let i := pull r f
  let G := Spin.evenEquiv i
  have hd' : r.comp f.toLinearMap (i.symm d) ≠ 0 := by
    rw [← i.map_app, i.apply_symm_apply]
    exact hd
  have hm : OneTerm e (i.symm d) (L.comp G.toLinearMap)
      (G.symm.toLinearMap.comp F) := by
    intro x c
    change Spin.kappa q e x c = L (G (Spin.kappa _ _ _ (G.symm (F c))))
    rw [isometry_tensor]
    change Spin.kappa q e x c =
      L (G (G.symm (Spin.kappa r d (f x) (G (G.symm (F c))))))
    rw [AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, h]
  exact hm.proportional he hd' (g.trans (realLift i).symm)

end Descent

end KS

end TruthMines.OddRamifiedKugaSatake
