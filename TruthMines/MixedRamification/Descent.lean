module

public import TruthMines.MixedRamification.Rigidity

/-!
# Rational descent from the distinguished place

The scalar is recovered in the quadratic field from a single rational
coordinate, and equality at that place descends on a rational basis.
-/

@[expose] public section

namespace TruthMines.MixedRamification

noncomputable section

open KS
open scoped TensorProduct

namespace Family

def coord (i : Fin 6) : RV →ₗ[ℝ] ℝ :=
  (TensorProduct.AlgebraTensorModule.rid ℚ ℝ ℝ).toLinearMap.comp
    ((LinearMap.proj i : Six →ₗ[ℚ] ℚ).baseChange ℝ)

theorem coord_tmul (i : Fin 6) (a : ℝ) (v : Six) :
    coord i (a ⊗ₜ[ℚ] v) = (v i : ℝ) * a := by
  rw [coord, LinearMap.comp_apply, LinearMap.baseChange_tmul, LinearMap.proj_apply,
    LinearEquiv.coe_coe, TensorProduct.AlgebraTensorModule.rid_tmul, Rat.smul_def]

theorem coord_action (f : Module.End ℚ Six) (i : Fin 6) (x : Six) :
    coord i (f.baseChange ℝ (project x)) =
      (f x i : ℝ) * t + (f (sqrtFive x) i : ℝ) := by
  rw [project, map_add, map_add, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
    coord_tmul, coord_tmul, mul_one]

theorem descent_zero {f : Module.End ℚ Six} {x : Six}
    (h : f.baseChange ℝ (project x) = 0) : f x = 0 ∧ f (sqrtFive x) = 0 := by
  have he (i : Fin 6) : f x i = 0 ∧ f (sqrtFive x) i = 0 := by
    have e := coord_action f i x
    rw [h, map_zero] at e
    have ht : Irrational t := by
      simpa only [t, Nat.cast_ofNat] using Nat.Prime.irrational_sqrt (by decide : Nat.Prime 5)
    have hi : f x i = 0 := by
      by_contra hn
      apply ht.ne_rat (- f (sqrtFive x) i / f x i)
      rw [Rat.cast_div, Rat.cast_neg, eq_div_iff (Rat.cast_ne_zero.mpr hn), mul_comm]
      exact eq_neg_of_add_eq_zero_left e.symm
    rw [hi, Rat.cast_zero, zero_mul, zero_add] at e
    exact ⟨hi, Rat.cast_eq_zero.mp e.symm⟩
  exact ⟨funext fun i => (he i).1, funext fun i => (he i).2⟩

def InField (f : Module.End ℚ Six) : Prop :=
  ∃ a b : ℚ, ∀ x : Six, f x = a • x + b • sqrtFive x

theorem scalar_descent {f : Module.End ℚ Six} {u : ℝ}
    (hx : f.baseChange ℝ (project axis) = u • project axis)
    (hy : f.baseChange ℝ (project row) = u • project row)
    (hz : f.baseChange ℝ (project column) = u • project column) : InField f := by
  let a : ℚ := f (sqrtFive axis) 1 / 2
  let b : ℚ := f axis 1 / 2
  have hu : u = (a : ℝ) + (b : ℝ)*t := by
    have e := coord_action f 1 axis
    rw [hx, map_smul, smul_eq_mul, project, map_add, coord_tmul, coord_tmul] at e
    have h₁ : axis 1 = 0 := rfl
    have h₂ : sqrtFive axis 1 = 2 := by rw [sqrt_axis]; rfl
    rw [h₁, h₂] at e
    unfold a b
    push_cast at e ⊢
    linarith
  let g : Module.End ℚ Six := a • LinearMap.id + b • sqrtFive
  have ha (x : Six) : g x = a • x + b • sqrtFive x := rfl
  have hg (x : Six) : g.baseChange ℝ (project x) = u • project x := by
    rw [baseChange_lincomb ha, project_eigen, smul_smul, ← add_smul, hu]
  have he {x : Six} (e : f.baseChange ℝ (project x) = u • project x) :
      f x = g x ∧ f (sqrtFive x) = g (sqrtFive x) := by
    have h : (f - g).baseChange ℝ (project x) = 0 := by
      have he : (f - g).baseChange ℝ (project x) =
          f.baseChange ℝ (project x) - g.baseChange ℝ (project x) := by
        simp only [project, map_add, LinearMap.baseChange_tmul, LinearMap.sub_apply,
          TensorProduct.tmul_sub]
        abel
      rw [he, e, hg, sub_self]
    obtain ⟨hi,hj⟩ := descent_zero h
    exact ⟨sub_eq_zero.mp hi, sub_eq_zero.mp hj⟩
  obtain ⟨e₁,e₂⟩ := he hx
  obtain ⟨e₃,e₄⟩ := he hy
  obtain ⟨e₅,e₆⟩ := he hz
  refine ⟨a,b,fun x => ?_⟩
  rw [← ha, coordinates x]
  simp only [map_add, map_smul, e₁,e₂,e₃,e₄,e₅,e₆]

end Family

end

end TruthMines.MixedRamification
