module

public import TruthMines.Results.CircularTheta.Interpolate
public import TruthMines.Results.CircularTheta.KernelBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section

open Finset Real
open scoped Classical
namespace TruthMines.Results.CircularTheta

/-!
## A lower estimate from the last moment on the left

If qP = pQ + 1, the term at frequency q−1 in the comparison identity
lands precisely on the last nonzero moment of the neighbor.
-/

namespace Grid
variable (g G : Grid)

theorem μ_le_one : g.μ 0 ≤ 1 := by
  have ht := single_le_sum (f := fun i : ℕ => g.μ i)
    (fun i _ => g.μ_nonneg i) (mem_range.mpr g.hq)
  simpa only [Nat.cast_zero, g.μ_sum] using ht

def scale : ℝ := g.μ 1 * (S g.q 1 ^ 2 / π^2)

theorem scale_pos : 0 < g.scale := by
  have hh := S_pos (by decide : (0 : ℤ)<1) (by have := g.large; omega : (1 : ℤ) < g.q)
  exact mul_pos g.μ_one_pos (by positivity)

theorem left_μ (h : (g.q : ℤ)*G.p = (g.p : ℤ)*G.q + 1) :
    g.scale * (G.d (G.p-1) / G.mass) ≤ G.μ 0 - g.μ 0 := by
  have hv : g.p * G.q ≤ G.p * g.q := by
    rw [mul_comm G.p]; exact_mod_cast (show (g.p : ℤ)*G.q ≤ (g.q : ℤ)*G.p by omega)
  let k := g.q - 1
  have hq := g.large
  have hk : (k : ℤ) = (g.q : ℤ) - 1 := by dsimp [k]; omega
  have hk' : (k : ℤ) ≡ -1 [ZMOD g.q] := by rw [hk, sub_eq_add_neg]; simp
  have hμ : g.μ k = g.μ 1 := by rw [g.μ_congr hk', g.μ_neg]
  have hm : (G.p : ℤ)*k ≡ -((G.p : ℤ)-1) [ZMOD G.q] := by
    rw [hk, mul_sub, mul_one, mul_comm, h]
    simp [sub_eq_add_neg, add_assoc]
  have he : S g.q 1 ^ 2 / π^2 * (G.d (G.p-1) / G.mass) ≤ g.mix G k := by
    have hu := U_lower g.hq G.hq (k := k) (by rw [abs_le]; omega)
    rw [hk, S_reflect g.hq] at hu
    rw [← hk] at hu
    have hr := single_le_sum (f := fun b : ℕ =>
        U g.q G.q (k+b*g.q) * G.M (G.p*(k+b*g.q)))
      (fun _ _ => mul_nonneg (U_nonneg _ _ _) (G.M_nonneg _)) (mem_range.mpr G.hq)
    simp only [Nat.cast_zero, zero_mul, add_zero] at hr
    apply le_trans _ hr
    rw [G.M_congr hm, G.M_neg, ← G.lastMoment]
    exact mul_le_mul_of_nonneg_right hu (G.M_nonneg _)
  let f (i : ℕ) := g.μ i * g.mix G i
  have hs : ({0,k} : Finset ℕ) ⊆ range g.q := by
    intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rw [mem_range]; omega
  have ht := sum_le_sum_of_subset_of_nonneg (f := f) hs
    (fun _ _ _ => mul_nonneg (g.μ_nonneg _) (g.mix_nonneg G _))
  rw [sum_insert (by simp; omega), sum_singleton] at ht
  simp only [f, Nat.cast_zero, mix_zero, mul_one, g.compare G hv] at ht
  unfold scale
  rw [mul_assoc, ← hμ]
  exact le_sub_iff_add_le'.mpr
    ((add_le_add_right (mul_le_mul_of_nonneg_left he (g.μ_nonneg k)) _).trans ht)

theorem left_theta (h : (g.q : ℤ)*G.p = (g.p : ℤ)*G.q + 1) :
    g.scale * (G.d (G.p-1) / G.mass) ≤ theta g.p g.q - theta G.p G.q := by
  have hv := g.left_μ G h
  have hp := g.scale_pos
  have hd := G.d_pos (j := G.p-1) (by have := G.hp; omega)
  have hm := G.mass_pos
  rw [g.theta_value, G.theta_value,
    div_sub_div _ _ g.μ_zero_pos.ne' G.μ_zero_pos.ne', one_mul, mul_one,
    le_div_iff₀ (mul_pos g.μ_zero_pos G.μ_zero_pos)]
  exact (mul_le_of_le_one_right (by positivity)
    ((mul_le_of_le_one_left G.μ_zero_pos.le g.μ_le_one).trans G.μ_le_one)).trans hv

end Grid

end TruthMines.Results.CircularTheta
