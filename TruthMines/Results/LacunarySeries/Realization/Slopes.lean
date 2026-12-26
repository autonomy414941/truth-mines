module

public import TruthMines.Results.LacunarySeries.Realization.Coefficients

/-!
# Reduction of the slopes

Prefixes up to the preceding position differ from the final values by
exponentially small quantities. Thus the residue of `M b^(-k)` is a
nonzero complex constant on each input subsequence. This is stronger
than convergence and lets us use polynomial independence in the residue
field.
-/

@[expose] public section
noncomputable section

namespace TruthMines.LacunarySeries.Realization

open Filter
open scoped Classical Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι]

open TruthMines.Core.NumberTheory
open Arith Transcendence.CurvePeriods

variable {b : ℕ} {c : Finset ι → ℕ} {ν : ℕ → ι}
variable {A : Coding b c ν} {i : ι} {s : Scale}

namespace Sample

variable (h : Sample A i s)
include h

theorem cut (n : ℕ) : A.hadamard_N.cut (1 / 2 * s.t n) = n := by
  rw [h.time]
  refine le_antisymm (le_of_not_gt fun hlt => ?_) (le_of_not_gt fun hlt => ?_)
  · have hh := A.hadamard_N.lt_cut.mp hlt
    linarith [show (0 : ℝ) < A.N n from Nat.cast_pos.mpr (A.N_pos n)]
  · have hh := A.hadamard_N.gap hlt
    exact (lt_irrefl _ (A.hadamard_N.lt_cut.mpr (by linarith : (_ : ℝ) ≤ 1 / 2 * A.N n)))

theorem red_prefix (j : ι) : Slow s (fun n => (A.X n j : ℂ)) ∧
    s.red (fun n => (A.X n j : ℂ)) = algebraMap ℂ s.Residue (A.values j) := by
  obtain ⟨d,hd⟩ := (digit_small ν A.N (some j)).geometric A.hadamard_N
    (point_ne A.base) (norm_point A.base)
  have hR : (0 : ℝ) < 1 / 2 := by norm_num
  have hp := mul_pos hd.pos hR
  apply Scale.red_limit (half_pos hp)
  have ha := (approximates_const s _ 1).add
    (hd.approximate A.hadamard_N hR (half_lt_self hp) s)
  simpa only [Coding.values,Coding.F,series,Coding.support,A.prefix_eq,
    Hadamard.prefix,h.cut,map_sum,map_mul,map_pow,Pi.add_def] using ha

theorem red_slope :
    s.red (fun n => (A.M n : ℂ)) * s.red A.multiplier =
      algebraMap ℂ s.Residue (slope c i A.values) := by
  let x (j : ι) : s.slowAlgebra := ⟨_,(h.red_prefix j).1⟩
  let y := slope c i x
  have hy (n : ℕ) : y.val n = Complex.ofReal (slope c i (A.X n)) := by
    let ψ := (Pi.evalRingHom (fun _ : ℕ => ℂ) n).comp s.slowAlgebra.val.toRingHom
    exact (map_slope ψ c i x).trans (map_slope Complex.ofRealHom c i (A.X n)).symm
  have hx (j : ι) : Ideal.Quotient.mk s.maximal (x j) =
      algebraMap ℂ s.Residue (A.values j) :=
    (Scale.red_of_slow (h.red_prefix j).1).symm.trans (h.red_prefix j).2
  rw [← Scale.red_mul h.slow_M slow_multiplier]
  have he : (fun n => (A.M n : ℂ)) * A.multiplier =ᶠ[s.along] y.val := by
    have hb : (0 : ℝ) < b := Nat.cast_pos.mpr (Nat.zero_lt_of_lt A.base)
    filter_upwards [h.row] with n hn
    rw [Pi.mul_apply,hy,Coding.multiplier,point,map_inv₀,map_natCast]
    have hM := congrArg Complex.ofReal (A.code n)
    push_cast at hM
    rw [hM,hn,inv_pow,mul_right_comm,mul_inv_cancel₀ (by
      exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (by have := A.base; omega))),one_mul]
  rw [Scale.red_congr (h.slow_M.mul slow_multiplier) (show Slow s y.val from y.property) he,
    Scale.red_of_slow (show Slow s y.val from y.property)]
  change Ideal.Quotient.mk s.maximal (slope c i x) = _
  rw [map_slope,map_slope]
  simp only [hx]

theorem slope_ne : slope c i A.values ≠ 0 := by
  intro hz
  have he := h.red_slope
  rw [hz,map_zero,← Scale.red_mul h.slow_M slow_multiplier] at he
  refine Scale.red_ne_zero (h.slow_M.mul slow_multiplier) ?_ he
  filter_upwards with n
  have hb : (0 : ℝ) < b := Nat.cast_pos.mpr (Nat.zero_lt_of_lt A.base)
  simp only [Pi.mul_apply,Coding.multiplier,point,map_inv₀,map_natCast,norm_div,
    norm_pow,Complex.norm_natCast,inv_pow,← div_eq_mul_inv]
  rw [le_div_iff₀ (by positivity),one_mul]
  exact_mod_cast A.growth n

end Sample

end TruthMines.LacunarySeries.Realization
