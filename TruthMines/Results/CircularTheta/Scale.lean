module

public import TruthMines.Results.CircularTheta.Rates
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
## Squeezing between neighbors

For a target distance t we can take a neighbor with Qt in any prescribed
interval [B,2B] of positive scale. This lets the one-sided rates control
all sufficiently close rational arguments.
-/

namespace Grid
variable (g G : Grid)

def arg : ℝ := (g.q : ℝ)/g.p

theorem mono (h : g.arg ≤ G.arg) : theta g.p g.q ≤ theta G.p G.q := by
  have hp : (0 : ℝ) < g.p := by exact_mod_cast g.hp
  have hP : (0 : ℝ) < G.p := by exact_mod_cast G.hp
  rw [arg, arg, div_le_div_iff₀ hp hP, mul_comm, mul_comm (G.q : ℝ)] at h
  exact G.theta_anti g (by exact_mod_cast h)

theorem at_scale (N : ℕ) {B : ℝ} (hB : 0 < B) (e : ℤ) (he : e = 1 ∨ e = -1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ →
      ∃ G : Grid, g.q < G.q ∧ N ≤ G.q ∧ G.u = e * (g.q : ℤ) ∧
        (g.q : ℤ)*G.p = (g.p : ℤ)*G.q + e ∧ B ≤ G.q*t ∧ G.q*t ≤ 2*B := by
  let D : ℝ := N + g.q + 1
  have hD : 0 < D := by unfold D; positivity
  refine ⟨B/D, div_pos hB hD, fun t ht hδ => ?_⟩
  have h₀ : D*t < B := by rw [mul_comm]; exact (lt_div_iff₀ hD).mp hδ
  obtain ⟨n,hn,hn'⟩ : ∃ n : ℕ, B/t < n ∧ (n : ℝ) ≤ B/t + 1 := by
    have hex := exists_nat_gt (B/t)
    let n := Nat.find hex
    have hh : B/t < n := Nat.find_spec hex
    refine ⟨n, hh, ?_⟩
    have hpos : 0 < n := by exact_mod_cast (lt_trans (div_pos hB ht) hh)
    have hmin : ¬ B/t < ((n-1 : ℕ) : ℝ) := Nat.find_min hex (show n-1 < n by omega)
    rw [Nat.cast_sub hpos, Nat.cast_one] at hmin
    linarith
  rw [div_lt_iff₀ ht] at hn
  have hg := g.large
  have hdn : D < n := lt_of_mul_lt_mul_right (h₀.trans hn) ht.le
  have hnn : N + g.q + 1 < n := by unfold D at hdn; exact_mod_cast hdn
  obtain ⟨G,hl,hu,hu',hd⟩ := g.neighbor n (by omega) e he
  refine ⟨G, by omega, by omega, hu', hd, ?_, ?_⟩
  · exact hn.le.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hl) ht.le)
  · have hh : (G.q : ℝ) < B/t + D := by
      have hh : (G.q : ℝ) < n + (g.q : ℝ) := by exact_mod_cast hu
      unfold D; linarith [show (0 : ℝ) ≤ N by positivity]
    have hy := mul_lt_mul_of_pos_right hh ht
    rw [add_mul, div_mul_cancel₀ _ ht.ne'] at hy
    linarith

theorem arg_left (h : (g.q : ℤ)*G.p = (g.p : ℤ)*G.q + 1) :
    g.arg - G.arg ≤ (g.q : ℝ) / G.q := by
  have hp : (0 : ℝ) < g.p := by exact_mod_cast g.hp
  have hP : (0 : ℝ) < G.p := by exact_mod_cast G.hp
  have hQ : (0 : ℝ) < G.q := by exact_mod_cast G.hq
  have h' : (g.q : ℝ)*G.p = (g.p : ℝ)*G.q + 1 := by exact_mod_cast h
  rw [arg, arg, div_sub_div _ _ hp.ne' hP.ne', h', add_sub_cancel_left,
      div_le_div_iff₀ (mul_pos hp hP) hQ, one_mul]
  have hl : (G.q : ℝ) ≤ (g.p : ℝ)*G.q := le_mul_of_one_le_left hQ.le (by exact_mod_cast g.hp)
  have ht := le_mul_of_one_le_left (by positivity : 0 ≤ (g.q : ℝ)*G.p)
    (show (1 : ℝ) ≤ g.p by exact_mod_cast g.hp)
  nlinarith only [hl,h',ht]

theorem arg_right (h : (g.q : ℤ)*G.p + 1 = (g.p : ℤ)*G.q) :
    (1 / (g.p : ℝ)) / G.q ≤ G.arg - g.arg := by
  have hp : (0 : ℝ) < g.p := by exact_mod_cast g.hp
  have hP : (0 : ℝ) < G.p := by exact_mod_cast G.hp
  have hQ : (0 : ℝ) < G.q := by exact_mod_cast G.hq
  have h' : (g.q : ℝ)*G.p + 1 = (g.p : ℝ)*G.q := by exact_mod_cast h
  rw [arg, arg, div_sub_div _ _ hP.ne' hp.ne', mul_comm (G.q : ℝ), ← h',
      mul_comm (G.p : ℝ) (g.q : ℝ), add_sub_cancel_left, ← div_mul_eq_div_div,
      mul_comm (G.p : ℝ) (g.p : ℝ)]
  have hs : (G.p : ℝ) ≤ G.q := by exact_mod_cast (show G.p ≤ G.q by have := G.sep; omega)
  exact one_div_le_one_div_of_le (mul_pos hp hP) (mul_le_mul_of_nonneg_left hs hp.le)

end Grid

end TruthMines.Results.CircularTheta
