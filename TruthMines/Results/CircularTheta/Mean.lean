module

public import TruthMines.Results.CircularTheta.ProductBounds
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
## The mean of the products vanishes

At most 2L phases lie within L of either endpoint. Outside these
exceptions, the product bound contains a factor of at least L².
We can first choose L and then take Q large.
-/

namespace Grid

def total (g G : Grid) := ∑ j ∈ range G.p, g.product G j

namespace Near
variable {g G : Grid} (h : g.Near G)
include h

theorem phase_pos {j : ℕ} (hj : j < G.p) : 0 < g.phase G (j+1) := by
  rcases Nat.eq_or_lt_of_le (show j+1 ≤ G.p from hj) with he|hl
  · rw [he]
    have := h.last_phase
    have := G.large
    omega
  · exact zero_lt_one.trans (h.inside (by omega) hl).1

theorem distinct {i j : ℕ} (hi : i < G.p) (hj : j < G.p)
    (he : g.phase G (i+1) = g.phase G (j+1)) : i = j := by
  have hm : (g.q : ℤ)*↑(i+1 : ℕ) ≡ (g.q : ℤ)*↑(j+1 : ℕ) [ZMOD G.q] := he
  have hu : G.u * ↑(i+1 : ℕ) ≡ G.u * ↑(j+1 : ℕ) [ZMOD G.q] := by
    rcases h.direction with h|h
    · rw [h]; exact hm
    · rw [h, neg_mul, neg_mul]; exact hm.neg
  have hh := ((G.cancel _).symm.trans (hu.mul_left G.p)).trans (G.cancel _)
  have := G.sep
  have := modEq_small hh (by omega) (by omega) (by omega) (by omega)
  omega

theorem exceptional (L : ℕ) :
    #{j ∈ range G.p | g.phase G (j+1) < L ∨ (G.q : ℤ)-g.phase G (j+1) < L} ≤ 2*L := by
  let f (r : ℤ) := if r < L then r.toNat else ((L : ℤ)+G.q-r).toNat
  rw [← card_range (2*L)]
  apply card_le_card_of_injOn (fun j => f (g.phase G (j+1)))
  · intro j hj
    rw [mem_coe, mem_filter] at hj
    have := g.phase_mem G (j+1)
    rw [mem_coe, mem_range]
    dsimp only [f]; split_ifs <;> omega
  · intro i hi j hj he
    rw [mem_coe, mem_filter, mem_range] at hi hj
    apply h.distinct hi.1 hj.1
    have := g.phase_mem G (i+1)
    have := g.phase_mem G (j+1)
    dsimp only [f] at he
    split_ifs at he <;> omega

theorem bounded {j : ℕ} (hj : j < G.p) : g.product G j ≤ g.budget := by
  have hh := energy_one (h.phase_pos hj) (g.phase_mem G (j+1)).2
  have ht := h.bound hj
  have hp := g.product_pos G hj
  rcases le_total (g.product G j) 1 with hl|hl
  · exact hl.trans g.budget_one
  exact (le_self_pow₀ hl g.hq.ne').trans
    ((le_mul_of_one_le_right (pow_nonneg hp.le _) hh).trans ht)

theorem last_lower : 1 / g.budget ≤ g.product G (G.p-1) := by
  have hh := h.last_bound
  have hb := g.budget_one
  have hp := g.product_pos (G := G) (j := G.p-1) (by have := G.hp; omega)
  rw [div_le_iff₀ (zero_lt_one.trans_le hb)]
  rcases le_total (g.product G (G.p-1)) 1 with hl|hl
  · have hu := pow_le_pow_of_le_one hp.le hl (show 1 ≤ g.q from g.hq)
    rw [pow_one] at hu
    exact hh.trans (mul_le_mul_of_nonneg_right hu (zero_le_one.trans hb))
  exact one_le_mul_of_one_le_of_one_le hl hb

theorem sum_bound {ε : ℝ} (hε : 0 < ε) {L : ℕ} (hL : 0 < L)
    (hsmall : g.budget ≤ ε^g.q * (L : ℝ)^2) :
    g.total G ≤ G.p * ε + (2*L : ℕ) * g.budget := by
  let bad (j : ℕ) := g.phase G (j+1) < L ∨ (G.q : ℤ)-g.phase G (j+1) < L
  have hh (j : ℕ) (hj : j ∈ range G.p) :
      g.product G j ≤ ε + if bad j then g.budget else 0 := by
    rw [mem_range] at hj
    split_ifs with hbad
    · exact (h.bounded hj).trans (le_add_of_nonneg_left hε.le)
    rw [add_zero]
    have hl := not_or.mp hbad
    have ht := scaled_lower (h.phase_pos hj) (g.phase_mem G (j+1)).2 L
      (by exact_mod_cast not_lt.mp hl.1) (by exact_mod_cast not_lt.mp hl.2)
    have he : (L : ℝ)^2 ≤ energy G.q (g.phase G (j+1)) :=
      pow_le_pow_left₀ (by positivity) ht _
    apply le_of_pow_le_pow_left₀ g.hq.ne' hε.le
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (L : ℝ)^2)
    exact (mul_le_mul_of_nonneg_left he (pow_nonneg (g.product_pos G hj).le _)).trans
      ((h.bound hj).trans hsmall)
  apply (sum_le_sum hh).trans
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, card_range, nsmul_eq_mul, nsmul_eq_mul]
  exact add_le_add_right
    (mul_le_mul_of_nonneg_right (by exact_mod_cast h.exceptional L)
      (zero_le_one.trans g.budget_one)) _

end Near

/-- Uniform in the choice of neighbor on either side. -/
theorem small_mean (g : Grid) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ G : Grid, g.Near G → N ≤ G.q → g.total G ≤ ε * G.q := by
  have he : 0 < ε / 2 := by positivity
  obtain ⟨L,hL⟩ := exists_nat_gt (g.budget / (ε/2)^g.q + 1)
  have hp : 0 < g.budget := zero_lt_one.trans_le g.budget_one
  have ht : 1 < (L : ℝ) := lt_of_le_of_lt (le_add_of_nonneg_left (by positivity)) hL
  have hL₀ : 0 < L := by exact_mod_cast (zero_lt_one.trans ht)
  have hs : g.budget ≤ (ε/2)^g.q * (L : ℝ)^2 := by
    rw [mul_comm, ← div_le_iff₀ (by positivity)]
    exact (show g.budget / (ε/2)^g.q ≤ (L : ℝ) by linarith).trans (le_self_pow₀ ht.le (by decide))
  obtain ⟨N,hN⟩ := exists_nat_gt (↑(2*L : ℕ) * g.budget / (ε/2))
  refine ⟨N, fun G h hn => (h.sum_bound he hL₀ hs).trans ?_⟩
  have hu : ↑(2*L : ℕ) * g.budget ≤ (G.q : ℝ) * (ε/2) := by
    rw [← div_le_iff₀ he]
    exact hN.le.trans (by exact_mod_cast hn)
  have hs' : (G.p : ℝ) ≤ G.q := by exact_mod_cast (show G.p ≤ G.q by have := G.sep; omega)
  linarith [mul_le_mul_of_nonneg_right hs' he.le]

end Grid

end TruthMines.Results.CircularTheta
