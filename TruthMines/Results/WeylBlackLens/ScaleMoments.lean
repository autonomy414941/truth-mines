module

public import TruthMines.Results.WeylBlackLens.MassScale
public import TruthMines.Results.WeylBlackLens.Moments
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Asymptotic terms in mass-normalized units
-/

@[expose] public section

namespace TruthMines.Results.WeylBlackLens

noncomputable section

open Set Filter Topology
open scoped Matrix Matrix.Norms.Frobenius
open Matrix
open TruthMines.Results.VacuumLens

namespace Exterior

variable {w : Weyl} {c : Line} {e : Rods}

theorem infinity (h : Exterior w c e) (d : End) (i j : Fin 3) :
    Tendsto (fun x => spectral c e d x i j - affine (d.chain e).offset x i j)
      atTop (𝓝 0) := by
  have h₀ := divide_growth (f := fun x => spectral c e d x 0 0 - 1) (h.mass d)
  have h₁ := divide_growth (f := fun x => spectral c e d x 0 1) (h.spin_free d)
  have hf : Tendsto (fun x => spectral c e d x 1 1 - ((d.chain e).offset-x))
      atTop (𝓝 0) := by
    have ht := (h.free_limit d).sub_const (d.chain e).offset
    rw [sub_self] at ht
    exact ht.congr fun x => by ring
  fin_cases i <;> fin_cases j <;> simp [affine]
  · exact h₀
  · exact h₁
  · exact h.axis_zero d 0
  · exact h.transpose_limit d h₁
  · exact hf
  · exact h.axis_zero d 1
  · exact h.transpose_limit d (h.axis_zero d 0)
  · exact h.transpose_limit d (h.axis_zero d 1)
  · exact h.axis_zero d 2

end Exterior

namespace MassScale

variable (s : MassScale) {F : ℝ → Mat} {α : ℝ}

theorem affine_scale (a x : ℝ) :
    s.applyScale (affine a (s.up x)) = affine (s.down a) x := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [applyScale,factor,affine,up,down,μ]
  field_simp [s.pos.ne']

theorem infinity (h : ∀ i j, Tendsto (fun x => F x i j - affine α x i j) atTop (𝓝 0))
    (i j : Fin 3) :
    Tendsto (fun x => s.profile F x i j - affine (s.down α) x i j) atTop (𝓝 0) := by
  have ht := ((h i j).comp s.far).const_mul (s.factor i * s.factor j)
  rw [mul_zero] at ht
  apply ht.congr
  intro x
  rw [← s.affine_scale,Function.comp_apply,mul_sub]
  rfl

theorem mass (h : Tendsto (fun x => x*(F x 0 0-1)) atTop (𝓝 (-s.μ))) :
    Tendsto (fun x => x*(s.profile F x 0 0-1)) atTop (𝓝 (-1)) := by
  have ht := (h.comp s.far).div_const s.μ
  rw [neg_div,div_self s.positive.ne'] at ht
  apply ht.congr
  intro x
  simp [profile,applyScale,factor]
  rw [mul_div_right_comm,show s.up x / s.μ = x from s.down_up x]

theorem spin_free (h : Tendsto (fun x => x*F x 0 1) atTop (𝓝 α)) :
    Tendsto (fun x => x*s.profile F x 0 1) atTop (𝓝 (α/s.r^3)) := by
  apply ((h.comp s.far).div_const (s.r^3)).congr
  intro x
  simp [profile,applyScale,factor,up,μ]
  field_simp [s.pos.ne']

theorem spin_axis (h : Tendsto (fun x => x^2*F x 0 2) atTop (𝓝 α)) :
    Tendsto (fun x => x^2*s.profile F x 0 2) atTop (𝓝 (α/s.r^3)) := by
  apply ((h.comp s.far).div_const (s.r^3)).congr
  intro x
  simp [profile,applyScale,factor,up,μ]
  field_simp [s.pos.ne']

theorem axis (h : Tendsto (fun x => x*F x 2 2) atTop (𝓝 1)) :
    Tendsto (fun x => x*s.profile F x 2 2) atTop (𝓝 1) := by
  apply (h.comp s.far).congr
  intro x
  simp [profile,applyScale,factor,up,μ]
  ring

end MassScale

end

end TruthMines.Results.WeylBlackLens
