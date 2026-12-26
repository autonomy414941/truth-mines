module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
A split pair of rectangular matrices can be completed to a change
of basis. This serves both to align the layers and to cut away the
unused subspace at the apex.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical
namespace TruthMines.Results.MycielskiHaemers

open Matrix

variable {K : Type*} [Field K] {A B : Type} [Fintype A] [Fintype B]
  [DecidableEq A] [DecidableEq B]

theorem complete_pair (X : Matrix B A K) (Y : Matrix A B K) (h : Y * X = 1) :
    ∃ (U : Matrix B (Fin (Fintype.card B - Fintype.card A)) K)
      (W : Matrix (Fin (Fintype.card B - Fintype.card A)) B K),
      Y * U = 0 ∧ W * X = 0 ∧ W * U = 1 ∧ X * Y + U * W = 1 := by
  let x := toLin' X
  let y := toLin' Y
  have inv : ∀ a, y (x a) = a := by
    intro a
    change (y ∘ₗ x) a = a
    rw [show y ∘ₗ x = LinearMap.id from by
      unfold y x
      rw [← toLin'_mul, h, toLin'_one]]
    rfl
  have sur : Function.Surjective y := fun a => ⟨x a, inv a⟩
  let C := Fin (Fintype.card B - Fintype.card A)
  have hc : Module.finrank K (LinearMap.ker y) = Module.finrank K (C → K) := by
    have e := LinearMap.finrank_range_add_finrank_ker y
    rw [LinearMap.range_eq_top.mpr sur, finrank_top, Module.finrank_pi, Module.finrank_pi] at e
    rw [Module.finrank_pi, Fintype.card_fin]
    omega
  let f := LinearEquiv.ofFinrankEq _ _ hc
  let p := (LinearMap.id - x ∘ₗ y).codRestrict (LinearMap.ker y) (by
    intro b
    simp [LinearMap.mem_ker, inv])
  let u := (LinearMap.ker y).subtype ∘ₗ f.symm.toLinearMap
  let w := f.toLinearMap ∘ₗ p
  refine ⟨LinearMap.toMatrix' u, LinearMap.toMatrix' w, ?_, ?_, ?_, ?_⟩
  · apply toLin'.injective
    rw [toLin'_mul, toLin'_toMatrix', map_zero]
    exact LinearMap.ext fun c => (f.symm c).property
  · apply toLin'.injective
    rw [toLin'_mul, toLin'_toMatrix', map_zero]
    refine LinearMap.ext fun a => show f (p (x a)) = 0 from ?_
    have pe : p (x a) = 0 := Subtype.ext (by simp [p, inv])
    rw [pe, map_zero]
  · apply toLin'.injective
    rw [toLin'_mul, toLin'_toMatrix', toLin'_toMatrix', toLin'_one]
    refine LinearMap.ext fun c => ?_
    have pe : p (u c) = f.symm c := by
      have hy : y (f.symm c).val = 0 := (f.symm c).property
      apply Subtype.ext
      change (f.symm c).val - x (y (f.symm c).val) = (f.symm c).val
      rw [hy, map_zero, sub_zero]
    change f (p (u c)) = c
    rw [pe, LinearEquiv.apply_symm_apply]
  · apply toLin'.injective
    rw [map_add, toLin'_mul, toLin'_mul, toLin'_toMatrix', toLin'_toMatrix', toLin'_one]
    refine LinearMap.ext fun b => ?_
    change x (y b) + (f.symm (f (p b))).val = b
    rw [LinearEquiv.symm_apply_apply]
    change x (y b) + (b - x (y b)) = b
    exact add_sub_cancel _ _

/-- Align one pair with another. The adjugate keeps the rest of the
construction polynomial in the entries of the change of basis. -/
theorem align (X : Matrix B A K) (Y : Matrix A B K) (h : Y * X = 1)
    (I : Matrix B A K) (P : Matrix A B K) (h' : P * I = 1) :
    ∃ M : Matrix B B K, M.det ≠ 0 ∧ M * X = I ∧ Y * M.adjugate = M.det • P := by
  obtain ⟨U, W, h₁, h₂, _, h₄⟩ := complete_pair X Y h
  obtain ⟨U', W', h₁', h₂', h₃', _⟩ := complete_pair I P h'
  let M := I * Y + U' * W
  have pm : P * M = Y := by
    simp [M, Matrix.mul_add, ← Matrix.mul_assoc, h', h₁']
  have wm : W' * M = W := by
    simp [M, Matrix.mul_add, ← Matrix.mul_assoc, h₂', h₃']
  have left : (X * P + U * W') * M = 1 := by
    rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, pm, wm, h₄]
  have det := congrArg Matrix.det left
  rw [Matrix.det_mul, Matrix.det_one] at det
  refine ⟨M, right_ne_zero_of_mul_eq_one det, ?_, ?_⟩
  · simp [M, Matrix.add_mul, Matrix.mul_assoc, h, h₂]
  · rw [← pm, Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one]

end TruthMines.Results.MycielskiHaemers
