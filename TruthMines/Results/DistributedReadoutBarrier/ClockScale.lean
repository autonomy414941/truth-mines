module
public import TruthMines.Results.DistributedReadoutBarrier.Statement.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FieldSimp
/-! Matching the level conductance to the normalized rejection on a single edge. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section


namespace Clock

variable {α : Type} [Fintype α] {d t : ℕ} {z : ℝ} {s : ℕ → ℝ}

public theorem scaled_norm (a : ℝ) (x : α → ℂ) :
    vectorNormSq ((a:ℂ) • x) = a^2 * vectorNormSq x := by
  simp only [vectorNormSq,Pi.smul_apply,smul_eq_mul,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,mul_pow,sq_abs,mul_sum]

public theorem scaled_test (a b : ℝ) (x y : α → ℂ) :
    test a b ((a:ℂ) • x) ((b:ℂ) • y) = ((a*b)^2 / (a^2+b^2)) * vectorNormSq (y-x) := by
  have he : (a:ℂ) • (b:ℂ) • y - (b:ℂ) • (a:ℂ) • x = ((a*b:ℝ):ℂ) • (y-x) := by
    rw [Complex.ofReal_mul,smul_sub,smul_smul,smul_smul,mul_comm (b:ℂ)]
  rw [test,he,scaled_norm]
  ring

private theorem denominator (s : ℕ → ℝ) :
    resistance d (levelMass d s) t =
      let m := (d.choose t:ℝ) * ((d-t:ℕ):ℝ)
      (d:ℝ)/(m*(s t)^2) + (d:ℝ)/(m*(s (t+1))^2) := by
  have hc : (d.choose t:ℝ) * ((d-t:ℕ):ℝ) =
      (d.choose (t+1):ℝ)*((t:ℝ)+1) := by exact_mod_cast (Nat.choose_succ_right_eq d t).symm
  dsimp only [resistance,levelMass]
  rw [mul_left_comm _ (_:ℝ) ((s t)^2),← mul_assoc _ _ ((s t)^2),
    ← mul_assoc _ _ ((s (t+1))^2),mul_comm ((t:ℝ)+1),← hc]

public theorem conductance (ht : t < d) (hw : profile d z s) (m : ℝ) :
    m / (d.choose t * ((d-t:ℕ):ℝ)) / resistance d (levelMass d s) t =
      ((s t*s (t+1))^2 / ((s t)^2+(s (t+1))^2) * m) / d := by
  have h1 := hw.1 t ht.le
  have h2 := hw.1 (t+1) ht
  have h3 := Nat.choose_pos ht.le
  have h4 : 0 < d-t := by omega
  have hd : 0 < d := by omega
  rw [denominator]
  dsimp
  field_simp
  ring

end Clock

end
end TruthMines.Results.DistributedReadoutBarrier
