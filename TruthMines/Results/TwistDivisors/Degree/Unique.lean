module

public import TruthMines.Results.TwistDivisors.Degree.Growth

/-! # Uniqueness of the degree and choice of an even pole bound -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.TwistDivisors.Selberg.Continuation

open TruthMines.Results.HybridDensity
open Complex Filter Set Topology
open scoped ComplexConjugate

variable {f : Coeff} (D : Continuation f) (hf : Euler f)

include hf in
lemma left_nonzero {x : ℝ} (hx : x < 0) :
    ∀ᶠ t in high, D.u (pt x t) ≠ 0 := by
  filter_upwards [high_ne D.positive D.P x] with t ht
  have h₀ : (pt x t).re < 0 := by rwa [pt_re]
  have he : D.ε ≠ 0 := norm_pos_iff.mp (by rw [D.unit];exact one_pos)
  have hp := pow_ne_zero D.m (off_one (by linarith : (pt x t).re ≠ 1))
  have hs := hf.nonzero (s := 1-conj (pt x t)) (by rw [sub_re,one_re,conj_re];linarith)
  intro h
  have hi := D.left_id h₀
  rw [h,zero_mul] at hi
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero he hp) (by simpa using hs)) ht hi.symm

lemma match_poles (E : Continuation f) (z : ℂ) :
    (z-1)^E.m * D.u z = (z-1)^D.m * E.u z := by
  refine congrFun (identity (u := fun s : ℂ => (s-1)^E.m * D.u s)
    (v := fun s : ℂ => (s-1)^D.m * E.u s)
    (((differentiable_id.sub_const _).pow _).mul D.entire)
    (((differentiable_id.sub_const _).pow _).mul E.entire) ?_) z
  intro s hs
  rw [(D.series s hs).2,(E.series s hs).2,mul_left_comm]

include hf in
lemma combined_rate (m : ℕ) :
    Rate (fun t => logNorm ((pt (-1) t - 1)^m * D.u (pt (-1) t)))
      ((m:ℝ) + D.m + 3*mass D.P) := by
  have hx : (-1 : ℝ) < 0 := by norm_num
  refine ((line_minus (-1) m).add (D.left_rate hf hx)).congr ?_ (by ring)
  filter_upwards [D.left_nonzero hf hx] with t ht
  rw [logNorm_mul (pow_ne_zero _ (off_one (by norm_num : (pt (-1) t).re ≠ 1))) ht]

include hf in
theorem unique (E : Continuation f) : mass D.P = mass E.P := by
  have h := D.combined_rate hf E.m
  simp_rw [D.match_poles E] at h
  linarith [h.unique (E.combined_rate hf D.m)]

lemma finite_power (m : ℕ) : FiniteOrder (fun s : ℂ => (s-1)^m) := by
  refine ⟨1,m,one_pos,fun s => ?_⟩
  rw [norm_pow,one_mul]
  have hn := norm_sub_le s 1
  rw [norm_one,add_comm] at hn
  exact (pow_le_pow_left₀ (norm_nonneg _) hn m).trans (by linarith [Real.add_one_le_exp ((1+‖s‖)^m)])

def doubled : Continuation f where
  u s := (s-1)^D.m * D.u s
  m := D.m+D.m
  Q := D.Q
  P := D.P
  ε := D.ε
  positive := D.positive
  unit := D.unit
  entire := ((differentiable_id.sub_const _).pow _).mul D.entire
  order := (finite_power D.m).mul D.order
  series s hs := ⟨D.converges s hs,by rw [(D.series s hs).2,pow_add,mul_assoc]⟩
  equation s := by
    rw [map_mul,map_pow,map_sub,map_sub,map_one,conj_conj,
      show 1-s-1 = -s by ring,pow_add,pow_add]
    linear_combination (-s)^D.m * (s-1)^D.m * D.equation s

end TruthMines.Results.TwistDivisors.Selberg.Continuation
