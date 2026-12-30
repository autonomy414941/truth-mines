module
public import WCCResearch.ClockBudget

/-!
# Packing and proper-time comparisons at contacts

The factor m represents the two-thirds power of the number of equal
small balls in the geometric argument. The proof uses a single scale
of positive remaining time with the future endpoint approached.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

open Set Filter Topology
namespace TruthMines.Results.WeakCosmicCensorship.Weighted.Flow

theorem contact_packing {m r t L : ℝ} (hr : 0 < r) (ht : 10*r ≤ t) (hL : 10*r ≤ L)
    (hc : m*L/(r*(r+L)) ≤ 1/t + 1/r) :
    m ≤ 121/100 := by
  have hp : 0 < t := by linarith
  have hq : 0 < L := by linarith
  have h : m*L*t ≤ (r+t)*(r+L) := by
    field_simp at hc
    linarith
  apply le_of_mul_le_mul_right _ (mul_pos hq hp)
  calc
    _ = m*L*t := by ring
    _ ≤ _ := h
    _ ≤ (11/10*t)*(11/10*L) := by gcongr <;> linarith
    _ = _ := by ring

theorem one_contact {m r t L : ℝ} {n : ℕ} (hr : 0 < r) (ht : 10*r ≤ t)
    (hL : 10*r ≤ L) (hm : m^3 = (n : ℝ)^2)
    (hc : m*L/(r*(r+L)) ≤ 1/t + 1/r) : n ≤ 1 := by
  by_contra hn
  have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
  have hu : m^3 ≤ (121/100 : ℝ)^3 :=
    Odd.strictMono_pow (by decide : Odd 3) |>.monotone (contact_packing hr ht hL hc)
  rw [hm] at hu
  linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hn' 2]

theorem proper_time_shape {θ θ₀ I a b L τ : ℝ} (hL : 0 < L)
    (ht : b ≤ τ) (hi : I = θ₀-θ) (hu : θ₀ ≤ 3/a)
    (hl : -(3/(τ+L-b)) ≤ θ) : I ≤ 3/a+3/L := by
  have h : 3/(τ+L-b) ≤ 3/L := by gcongr; linarith
  linarith

/-- The inverse estimate at two maximizing graph points. -/
theorem slope_inverse {u v C c : ℝ} (hv : 0 ≤ v)
    (hC : 0 ≤ C) (hc : 0 < c) (hh : c*u^2 ≤ C*v^2+C*v*u) :
    u ≤ (1+2*C/c)*v := by
  by_cases h : u ≤ v
  · refine h.trans ?_
    rw [add_mul,one_mul]
    exact le_add_of_nonneg_right (by positivity)
  have h' : v < u := lt_of_not_ge h
  have hp : 0 < u := hv.trans_lt h'
  have hk : c*u ≤ 2*C*v := by
    apply le_of_mul_le_mul_right _ hp
    have hl : C*v^2 ≤ C*v*u := by rw [sq,← mul_assoc]; gcongr
    linarith
  have hf : u ≤ (2*C/c)*v := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    linarith
  rw [add_mul, one_mul]
  exact hf.trans (le_add_of_nonneg_left hv)


end TruthMines.Results.WeakCosmicCensorship.Weighted.Flow
