/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.ZeroBlock.Affine

/-!
# Slopes of the truncated geometric sums
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.ZeroBlock

open Finset ClassicalLengths SecondOrder
noncomputable section

variable {k z n i j m r h a b : ℕ} {d t u x y s c g : ℝ}
variable {D : ℕ → ℕ}

private lemma power_secant (ht : 0 ≤ t) (ht' : t ≤ 3/5)
    (hu : 0 ≤ u) (hu' : u ≤ 3/5) (i : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ c ≤ ((i:ℝ)+1)*(3/5:ℝ)^i ∧ u^(i+1)-t^(i+1) = c*(u-t) := by
  induction i with
  | zero => exact ⟨1,by norm_num,by norm_num,by simp⟩
  | succ i ih =>
    obtain ⟨c,hc,hc',he⟩ := ih
    refine ⟨u*c+t^(i+1),by positivity,?_,?_⟩
    · rw [Nat.cast_succ,pow_succ (3/5:ℝ)]
      have hh := pow_le_pow_left₀ ht ht' (i+1)
      rw [pow_succ (3/5:ℝ)] at hh
      linarith only [hh,mul_le_mul hu' hc' hc (by norm_num)]
    rw [pow_succ u (i+1),pow_succ t (i+1)]
    linarith only [congrArg (fun x => u*x) he]

private lemma small_secant (hz : 20 ≤ z) : ((z:ℝ)+1)*(3/5:ℝ)^z ≤ 1/100 := by
  induction z,hz using Nat.le_induction with
  | base => norm_num
  | succ z hz ih =>
    have hh : (20:ℝ) ≤ z := by exact_mod_cast hz
    rw [Nat.cast_succ,pow_succ]
    linarith only [ih,mul_le_mul_of_nonneg_right hh (show 0 ≤ (3/5:ℝ)^z by positivity),
      show 0 ≤ (3/5:ℝ)^z by positivity]

namespace Family
variable (p : Family z k d t)
include p

lemma slopes (hu : 2*u=1+y) (h0 : 0 ≤ u) (h1 : u ≤ 51/100) :
    ∃ g s : ℝ, 0 ≤ g ∧ g ≤ 1/100 ∧ -(z:ℝ)-1 ≤ s ∧ s ≤ 2-(z:ℝ) ∧
      u^(z+1) = d+g*(y-d) ∧ height z u y = 1-z*d+s*(y-d) := by
  obtain ⟨c,hc,hc',he⟩ := power_secant p.t_pos.le (by linarith [p.t_hi]) h0 (by linarith) z
  have hh := hc'.trans (small_secant (by have := p.large; omega : 20 ≤ z))
  let g := c/2
  have hgl : 0 ≤ g := by unfold g; linarith
  have hgu : g ≤ 1/100 := by unfold g; linarith
  have hg : u^(z+1) = d+g*(y-d) := by
    rw [p.root] at he
    unfold g
    linarith only [he,congrArg (fun x => c*x) hu,congrArg (fun x => c*x) p.eq]
  let a := (1-u*g)/(1-u)
  have he' : (1-u)*a = 1-u*g := mul_div_cancel₀ _ (by linarith : 1-u ≠ 0)
  have hs : 0 ≤ a := by
    have := mul_le_mul h1 hgu hgl (by norm_num)
    exact div_nonneg (by linarith) (by linarith)
  have hs' : a ≤ 3 := (div_le_iff₀ (by linarith : 0 < 1-u)).mpr
    (by linarith [mul_nonneg h0 hgl])
  refine ⟨g,a-(z+1),hgl,hgu,by linarith,by linarith,hg,?_⟩
  unfold height
  have hb := geom_sum u (z+1)
  rw [pow_succ u (z+1),hg] at hb
  apply mul_left_cancel₀ (by linarith : 1-u ≠ 0)
  linarith only [hb,hu,
    congrArg (fun x => x*(y-d)) he']

end Family

end

end TruthMines.NonOverlappingCodes.ZeroBlock
