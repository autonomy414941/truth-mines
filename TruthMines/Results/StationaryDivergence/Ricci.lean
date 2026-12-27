module

public import TruthMines.Results.StationaryDivergence.Statement.Symbol
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The Ricci symbol, infinitesimal coordinates and sign conventions. -/
@[expose] public noncomputable section
open Finset
namespace TruthMines.Results.StationaryDivergence

variable (k l u v : Cov) (h : Two)

theorem pair_comm : pair k l = pair l k := by
  unfold pair
  apply sum_congr rfl
  intro i _
  ring

theorem pair_add : pair k (l + u) = pair k l + pair k u := by
  simp [pair, mul_add, sum_add_distrib]

theorem pair_smul (c : ℝ) : pair k (c • l) = c * pair k l := by
  unfold pair
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem pair_add_left : pair (k + l) u = pair k u + pair l u := by
  rw [pair_comm, pair_add, pair_comm u k, pair_comm u l]

theorem pair_smul_left (c : ℝ) : pair (c • k) l = c * pair k l := by
  rw [pair_comm, pair_smul, pair_comm]

theorem gauge_symm : symmetric (gauge k u) := by
  intro i j
  simp only [gauge, add_comm]

theorem tr_gauge : tr (gauge k u) = 2 * pair k u := by
  unfold tr pair gauge
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  ring

theorem row_gauge : row l (gauge k u) = pair l k • u + pair l u • k := by
  funext j
  simp only [pair, row, gauge, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_mul,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

theorem ric_formula (hs : symmetric h) (i j : I) :
    2 * ric k h i j =
      gauge k (waveGauge k h) i j - pair k k * h i j := by
  unfold ric TruthMines.Core.Geometry.Lorentzian.Coordinate.ricci
  simp only [connVar, gauge, waveGauge, row, tr, pair, mul_sub,
    mul_sum, sum_mul, div_eq_mul_inv, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  rw [hs j i, hs a i, hs a j]
  ring

theorem ric_add (a b : Two) : ric k (a + b) = ric k a + ric k b := by
  funext i j
  simp only [ric, TruthMines.Core.Geometry.Lorentzian.Coordinate.ricci, connVar, Pi.add_apply,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  ring

theorem gauge_zero : ric k (gauge k u) = 0 := by
  funext i j
  have h := ric_formula k _ (gauge_symm k u) i j
  simp only [gauge, waveGauge, row_gauge, tr_gauge, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul] at h
  change ric k (gauge k u) i j = 0
  linarith

end TruthMines.Results.StationaryDivergence
