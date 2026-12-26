module

public import TruthMines.Results.CircularTheta.Neighbor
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
## An upper estimate from the first moment on the right

In the reverse comparison the nearest representative of each nonzero
residue on the support has vanishing moment. We only pay for the
remaining Fejér weights, controlled by the first moment deficit.
-/

namespace Grid
variable (g G : Grid)

theorem right_zero (h : (g.q : ℤ)*G.p + 1 = (g.p : ℤ)*G.q)
    {k : ℤ} (hk : k ≠ 0) (hk' : 2*|k| ≤ (G.q : ℤ)) (ht : G.μ k ≠ 0) :
    g.M (g.p*k) = 0 := by
  let r := ((G.p : ℤ)*k) % G.q
  let m := ((G.p : ℤ)*k) / G.q
  let z := (g.p : ℤ)*k - g.q*m
  have ha := G.large
  have hab : -(G.q : ℤ) + 1 < k ∧ k < (G.q : ℤ) - 1 := by
    have := neg_le_abs k
    have := le_abs_self k
    omega
  have hn : k % G.q ≠ 0 := by
    intro he
    have hh := Int.emod_add_mul_ediv k G.q
    rw [he, zero_add] at hh
    rcases lt_trichotomy (k / G.q) 0 with hl|he|hg
    · have h₁ := mul_le_mul_of_nonneg_left (show k / G.q ≤ -1 by omega) G.hq'.le
      rw [mul_neg_one] at h₁
      omega
    · rw [he, mul_zero] at hh; omega
    · have h₁ := mul_le_mul_of_nonneg_left (show 1 ≤ k / G.q by omega) G.hq'.le
      rw [mul_one] at h₁
      omega
  have hs : (G.p : ℤ) ≤ r ∧ r ≤ (G.q : ℤ) - G.p := G.μ_support hn ht
  have he : z * G.q = g.q*r + k := by
    have hh : r + G.q*m = (G.p : ℤ) * k := Int.emod_add_mul_ediv _ _
    dsimp [z]
    linear_combination -(k*h) - g.q * hh
  have hl : (g.p : ℤ) ≤ z := by
    by_contra! hlt
    have hh := mul_le_mul_of_nonneg_right (show z + 1 ≤ (g.p : ℤ) by omega) G.hq'.le
    have hh' := mul_le_mul_of_nonneg_left hs.1 g.hq'.le
    nlinarith
  have hu : z ≤ (g.q : ℤ)-g.p := by
    by_contra! hgt
    have hh := mul_le_mul_of_nonneg_right (show (g.q : ℤ)-g.p + 1 ≤ z by omega) G.hq'.le
    have hh' := mul_le_mul_of_nonneg_left hs.2 g.hq'.le
    nlinarith
  have hz : z ≡ (g.p : ℤ)*k [ZMOD g.q] := by simp [z]
  rw [← g.M_congr hz, g.M_vanish hl hu]

theorem mix_off {k : ℤ} {b : ℕ} (hb : b ∈ range G.q)
    (hz : G.M (G.p*(k+b*g.q)) = 0) :
    g.mix G k ≤ 1 - U g.q G.q (k+b*g.q) := by
  have hf := single_le_sum (f := fun t : ℕ =>
    U g.q G.q (k+t*g.q) - U g.q G.q (k+t*g.q) * G.M (G.p*(k+t*g.q)))
    (fun t _ => sub_nonneg.mpr (mul_le_of_le_one_right (U_nonneg _ _ _) (G.M_le _))) hb
  rw [hz, mul_zero, sub_zero, sum_sub_distrib, U_total g.hq G.hq] at hf
  exact le_sub_comm.mp hf

theorem right_mix (h : (g.q : ℤ)*G.p + 1 = (g.p : ℤ)*G.q)
    {k : ℕ} (hk : k ∈ range G.q) (hk₀ : k ≠ 0) (ht : G.μ k ≠ 0) :
    G.mix g k ≤ π^2 * (1-W G.q k) := by
  rw [mem_range] at hk
  by_cases hc : 2*k ≤ G.q
  · have hh : 2*|(k : ℤ)| ≤ (G.q : ℤ) := by rw [abs_of_nonneg (by omega)]; omega
    have hz := g.right_zero G h (by omega) hh ht
    have hb : (0 : ℕ) ∈ range g.q := mem_range.mpr g.hq
    have he := G.mix_off g (k := k) hb (by simpa using hz)
    simp only [Nat.cast_zero, zero_mul, add_zero] at he
    exact he.trans (U_error G.hq g.hq hh)
  let r := (k : ℤ) - G.q
  have hq := g.hq
  have hh : 2*|r| ≤ (G.q : ℤ) := by rw [abs_of_neg (by dsimp [r]; omega)]; dsimp [r]; omega
  have hr : r ≡ (k : ℤ) [ZMOD G.q] := by simp [r]
  have hz := g.right_zero G h (by dsimp [r]; omega) hh (by rwa [G.μ_congr hr])
  let b := g.q-1
  let n := (k : ℤ) + b*G.q
  have hn : n = r + (G.q : ℤ)*g.q := by
    dsimp [n,r,b]; rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
  have hm : r ≡ n [ZMOD g.q] := by rw [hn]; simp
  have hb : b ∈ range g.q := mem_range.mpr (by dsimp [b]; omega)
  rw [g.M_congr (hm.mul_left g.p)] at hz
  have he := G.mix_off g (k := k) hb hz
  have hw : r ≡ n [ZMOD ↑(G.q*g.q)] := by rw [hn, Nat.cast_mul]; simp
  rw [← U_congr G.hq g.hq hw] at he
  rw [← W_congr G.hq hr]
  exact he.trans (U_error G.hq g.hq hh)

theorem right_μ (h : (g.q : ℤ)*G.p + 1 = (g.p : ℤ)*G.q) :
    g.μ 0 - G.μ 0 ≤ π^2 * (1 / G.mass) := by
  have hv : G.p * g.q ≤ g.p * G.q := by
    rw [mul_comm G.p]; exact_mod_cast (show (g.q : ℤ)*G.p ≤ (g.p : ℤ)*G.q by omega)
  rw [← G.compare g hv, ← G.firstMoment]
  conv_rhs => arg 2; lhs; rw [← G.μ_sum]
  unfold M moment
  rw [← sum_sub_distrib, mul_sum]
  have he : ∑ k ∈ range G.q, (if k = 0 then G.μ 0 else 0) = G.μ 0 := by
    simp [G.hq]
  conv_lhs => rhs; rw [← he]
  rw [← sum_sub_distrib]
  apply sum_le_sum
  intro k hk
  by_cases hk₀ : k = 0
  · subst k; simp [mix_zero]
  rw [ite_eq_right hk₀, sub_zero]
  by_cases ht : G.μ k = 0
  · simp [ht]
  apply (mul_le_mul_of_nonneg_left (g.right_mix G h hk hk₀ ht) (G.μ_nonneg k)).trans_eq
  rw [mul_left_comm, mul_sub (G.μ k), mul_one, one_mul]

def base : Grid where
  p := 1
  q := g.q + 1
  u := 1
  hp := by decide
  sep := by have := g.large; omega
  inv := by simp

def coefficient : ℝ := π^2 / (G.μ 0 * G.base.μ 0)

theorem coefficient_pos : 0 < g.coefficient :=
  div_pos (by positivity) (mul_pos g.μ_zero_pos g.base.μ_zero_pos)

theorem right_theta (h : (g.q : ℤ)*G.p + 1 = (g.p : ℤ)*G.q) :
    theta G.p G.q - theta g.p g.q ≤ g.coefficient / G.mass := by
  have haz : g.base.p * G.q ≤ G.p * g.base.q := by
    change 1 * G.q ≤ G.p * (g.q + 1)
    rw [one_mul, mul_add, mul_one, mul_comm G.p]
    have hm := mul_le_mul_of_nonneg_right (by have := g.hp; omega : (1 : ℤ) ≤ g.p) G.hq'.le
    rw [one_mul] at hm
    have := G.hp
    exact_mod_cast (show (G.q : ℤ) ≤ (g.q : ℤ)*G.p + G.p by omega)
  have he := g.base.μ_mono G haz
  rw [G.theta_value, g.theta_value, div_sub_div _ _ G.μ_zero_pos.ne' g.μ_zero_pos.ne',
    one_mul, mul_one, div_le_iff₀ (mul_pos G.μ_zero_pos g.μ_zero_pos)]
  apply (g.right_μ G h).trans
  have hc := g.coefficient_pos
  have hm := G.mass_pos
  have hg := g.μ_zero_pos
  have hb := g.base.μ_zero_pos
  calc
    _ = g.coefficient / G.mass * (g.base.μ 0 * g.μ 0) := by
      unfold coefficient; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he hg.le) (by positivity)

end Grid

end TruthMines.Results.CircularTheta
