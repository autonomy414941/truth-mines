module

public import TruthMines.Results.CircularTheta.Fejer
public import TruthMines.Results.CircularTheta.Program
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
## Comparison on a common refinement

Mix the large-grid moments over each congruence class of the small grid.
Modulation of the Fejér kernel and orthogonality eliminate every nonzero
frequency of the large grid on its support. The remaining zero-frequency
contribution gives the exact comparison formula.
-/

namespace Grid
variable (g G : Grid)

def interp (a k : ℤ) := ∑ b ∈ range G.q,
  U g.q G.q (k+b*g.q) * W G.q (a*(k+b*g.q))

theorem interp_congr {a a' : ℤ} (h : a ≡ a' [ZMOD G.q]) (k : ℤ) :
    g.interp G a k = g.interp G a' k := by
  apply sum_congr rfl
  intro b _
  rw [W_congr G.hq (h.mul_right (k+b*g.q : ℤ))]

theorem interp_zero (k : ℤ) : g.interp G 0 k = 1 := by
  simp only [interp, zero_mul, W_zero, mul_one, U_total g.hq G.hq]

def freq (t k : ℤ) : ℝ :=
  if t % G.q = 0 then (G.q : ℝ) * W g.q (t/G.q*k) else 0

theorem interpolate (a k : ℤ) :
    g.interp G a k =
      (∑ i ∈ range G.q, ∑ j ∈ range G.q, g.freq G (g.q*a+i-j) k) / G.q^2 := by
  unfold interp freq
  simp_rw [U_modulate g.hq]
  rw [← sum_div, sum_comm]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  simp_rw [phase_sum g.hq G.hq]

theorem freq_zero (h : g.p * G.q ≤ G.p * g.q) {a : ℤ}
    (ha : (G.p : ℤ) ≤ a) (ha' : a ≤ (G.q : ℤ)-G.p)
    {i j : ℕ} (hi : i ∈ range G.q) (hj : j ∈ range G.q) :
    ∑ k ∈ range g.q, g.μ k * g.freq G (g.q*a+i-j) k = 0 := by
  rw [mem_range] at hi hj
  let t := (g.q : ℤ)*a+i-j
  by_cases hz : t % G.q = 0
  · have hm := Int.ediv_mul_cancel
      (show (G.q : ℤ) ∣ t from Int.dvd_of_emod_eq_zero hz)
    have h' : (g.p : ℤ) * G.q ≤ (G.p : ℤ) * g.q := by exact_mod_cast h
    have hl : (g.p : ℤ) ≤ t / G.q := by
      by_contra! hlt
      have hh := mul_le_mul_of_nonneg_right (show t / G.q + 1 ≤ (g.p : ℤ) by omega)
        G.hq'.le
      have hh' := mul_le_mul_of_nonneg_left ha g.hq'.le
      dsimp [t] at *
      nlinarith
    have hu : t / G.q ≤ (g.q : ℤ)-g.p := by
      by_contra! hgt
      have hh := mul_le_mul_of_nonneg_right (show (g.q : ℤ)-g.p + 1 ≤ t / G.q by omega)
        G.hq'.le
      have hh' := mul_le_mul_of_nonneg_left ha' g.hq'.le
      dsimp [t] at *
      nlinarith
    have hz' := g.M_vanish hl hu
    change (∑ k ∈ range g.q, g.μ k * g.freq G t k) = _
    simp only [freq, hz, ↓reduceIte]
    conv_lhs => arg 2; ext; rw [mul_left_comm]
    rw [← mul_sum, show (∑ k ∈ range g.q, g.μ k * W g.q (t / G.q * k)) = 0 from hz',
      mul_zero]
  · change (∑ k ∈ range g.q, g.μ k * g.freq G t k) = _
    simp [freq,hz]

theorem interp_zero_sum (h : g.p * G.q ≤ G.p * g.q) {a : ℤ}
    (ha : (G.p : ℤ) ≤ a) (ha' : a ≤ (G.q : ℤ)-G.p) :
    ∑ k ∈ range g.q, g.μ k * g.interp G a k = 0 := by
  simp only [interpolate, ← mul_div_assoc, mul_sum, ← sum_div]
  rw [sum_comm, sum_eq_zero, zero_div]
  intro i hi
  rw [sum_comm]
  exact sum_eq_zero (fun j hj => g.freq_zero G h ha ha' hi hj)

def mix (k : ℤ) := ∑ b ∈ range G.q,
  U g.q G.q (k+b*g.q) * G.M (G.p*(k+b*g.q))

theorem mix_nonneg (k : ℤ) : 0 ≤ g.mix G k :=
  sum_nonneg (fun _ _ => mul_nonneg (U_nonneg _ _ _) (G.M_nonneg _))

theorem mix_le (k : ℤ) : g.mix G k ≤ 1 := by
  unfold mix
  conv_rhs => rw [← U_total g.hq G.hq k]
  exact sum_le_sum (fun _ _ => mul_le_of_le_one_right (U_nonneg _ _ _) (G.M_le _))

theorem mix_zero : g.mix G 0 = 1 := by
  apply le_antisymm (g.mix_le G _)
  have ht := single_le_sum
    (f := fun b : ℕ => U g.q G.q (0+b*g.q) * G.M (G.p*(0+b*g.q)))
    (fun _ _ => mul_nonneg (U_nonneg _ _ _) (G.M_nonneg _)) (mem_range.mpr G.hq)
  simpa only [mix, Nat.cast_zero, zero_mul, add_zero, U_zero g.q G.hq, mul_zero, M_zero, one_mul]
    using ht

theorem mix_repr (k : ℤ) :
    g.mix G k = ∑ r ∈ range G.q, G.μ r * g.interp G (G.p*r) k := by
  unfold mix M moment interp
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  apply sum_congr rfl
  intro b _
  rw [mul_right_comm (G.p : ℤ) _ (r : ℤ), mul_left_comm]

theorem compare (h : g.p * G.q ≤ G.p * g.q) :
    ∑ k ∈ range g.q, g.μ k * g.mix G k = G.μ 0 := by
  simp only [mix_repr, mul_sum]
  rw [sum_comm, sum_eq_single_of_mem 0 (mem_range.mpr G.hq)]
  · simp only [Nat.cast_zero, mul_zero, interp_zero, mul_one, ← sum_mul, μ_sum, one_mul]
  intro r hr hr₀
  by_cases hμ : G.μ r = 0
  · simp [hμ]
  have hr' : (r : ℤ) % G.q ≠ 0 := by
    rw [mem_range] at hr
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  obtain ⟨hl,hu⟩ := G.μ_support hr' hμ
  simp_rw [g.interp_congr G (Int.mod_modEq ((G.p : ℤ)*r) G.q).symm]
  conv_lhs => arg 2; ext; rw [mul_left_comm]
  rw [← mul_sum, g.interp_zero_sum G h hl hu, mul_zero]

theorem μ_mono (h : g.p * G.q ≤ G.p * g.q) : g.μ 0 ≤ G.μ 0 := by
  rw [← g.compare G h]
  have ht := single_le_sum (f := fun k : ℕ => g.μ k * g.mix G k)
    (fun _ _ => mul_nonneg (g.μ_nonneg _) (g.mix_nonneg G _)) (mem_range.mpr g.hq)
  simpa only [Nat.cast_zero, mix_zero, mul_one] using ht

theorem theta_anti (h : g.p * G.q ≤ G.p * g.q) :
    theta G.p G.q ≤ theta g.p g.q := by
  rw [g.theta_value, G.theta_value]
  exact one_div_le_one_div_of_le g.μ_zero_pos (g.μ_mono G h)

end Grid

end TruthMines.Results.CircularTheta
