module

public import TruthMines.Results.FiveBody.Tides
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Derivatives along trajectories

The binary velocity is the relative velocity. In particular the
kinetic coefficient is the reduced mass divided by two.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

lemma norm_deriv {f : ℝ → Space} {v : Space} {t : ℝ} (hf : HasDerivAt f v t)
    (ht : f t ≠ 0) : HasDerivAt (fun s => ‖f s‖) (⟪f t,v⟫/‖f t‖) t := by
  have hn := norm_pos_iff.mpr ht
  have h := hf.norm_sq.sqrt (by positivity)
  simp only [Real.sqrt_sq (norm_nonneg _)] at h
  convert h using 1
  field_simp

lemma newton_deriv {f : ℝ → Space} {v : Space} {t : ℝ} (hf : HasDerivAt f v t)
    (ht : f t ≠ 0) : HasDerivAt (fun s => newton (f s)) ⟪grav (f t),v⟫ t := by
  have hn := norm_pos_iff.mpr ht
  have h := ((norm_deriv hf ht).inv hn.ne').neg
  simp only [newton,grav,one_div,real_inner_smul_left]
  convert h using 1
  field_simp

namespace PairMass
variable (m : PairMass)

def energy (x v : Space) : ℝ := (m.μ/2) * ‖v‖^2 + (m.a*m.b)*newton x

def acceleration (x f : Space) : Space := -(m.total • grav x) + f

lemma energy_deriv {x v : ℝ → Space} {f : Space} {t : ℝ} (hx : HasDerivAt x (v t) t)
    (hv : HasDerivAt v (m.acceleration (x t) f) t) (hn : x t ≠ 0) :
    HasDerivAt (fun s => m.energy (x s) (v s)) (m.μ * ⟪f,v t⟫) t := by
  have h := (hv.norm_sq.const_mul (m.μ/2)).add ((newton_deriv hx hn).const_mul (m.a*m.b))
  unfold energy
  convert h using 1
  rw [acceleration, inner_add_right, inner_neg_right,real_inner_smul_right,
    real_inner_comm (grav (x t)) (v t), real_inner_comm f (v t), ← m.reduced]
  ring

lemma correction_deriv {x y : ℝ → Space} {v u : Space} {t : ℝ}
    (hx : HasDerivAt x v t) (hy : HasDerivAt y u t)
    (hn : y t ≠ 0) (hxy : ‖x t‖ ≤ ‖y t‖/2) :
    HasDerivAt (fun s => m.correction (x s) (y s))
      (⟪m.residual (x t) (y t),u⟫ - m.μ * ⟪m.perturbation (x t) (y t),v⟫) t := by
  have h₀ := newton_deriv hy hn
  have h₁ := newton_deriv (hy.add (hx.const_smul m.l))
    (perturb_nonzero hn ((m.left_norm _).trans hxy))
  have h₂ := newton_deriv (hy.add (hx.const_smul m.r))
    (perturb_nonzero hn ((m.right_norm _).trans hxy))
  have h := ((h₁.sub h₀).const_mul m.a).add ((h₂.sub h₀).const_mul m.b)
  unfold correction
  convert h using 1
  simp only [residual,perturbation,Pi.add_apply,Pi.smul_apply,inner_add_left,inner_sub_left,
    inner_add_right,real_inner_smul_left,real_inner_smul_right]
  linear_combination -⟪grav (y t + m.l • x t),v⟫ * m.l_mul -
    ⟪grav (y t + m.r • x t),v⟫ * m.r_mul

end PairMass
end TruthMines.FiveBody
