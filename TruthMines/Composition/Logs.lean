module

public import TruthMines.Composition.Factorial
public import TruthMines.Sandglass.Log

/-!
# Rational log certificates and a uniform factorial error for the comparison at h = 2q
-/

@[expose] public section

noncomputable section

namespace TruthMines.Composition

open Finset Function Real
open scoped Classical

open EvenSums

open Sandglass.Grid

theorem ln2_upper : log 2 ≤ 0.6932 := by
  have hh := log_upper (n := 2) (d := 1) (x := 693200000) (by decide +kernel)
  norm_num [Sandglass.Grid.val, Sandglass.Grid.scale] at hh ⊢
  exact hh

theorem ln6_upper : log 6 ≤ 1.792 := by
  have hh := log_upper (n := 6) (d := 1) (x := 1792000000) (by decide +kernel)
  norm_num [Sandglass.Grid.val, Sandglass.Grid.scale] at hh ⊢
  exact hh

theorem ln5_lower : 1.6094 ≤ log 5 := by
  have hh := log_lower (n := 5) (d := 1) (x := 1609400000) (by decide +kernel)
  norm_num [Sandglass.Grid.val, Sandglass.Grid.scale] at hh ⊢
  exact hh

theorem ln20_lower : 2.995 ≤ log 20 := by
  have hh := log_lower (n := 20) (d := 1) (x := 2995000000) (by decide +kernel)
  norm_num [Sandglass.Grid.val, Sandglass.Grid.scale] at hh ⊢
  exact hh

theorem lnSmall_lower : 1.203 ≤ log (10/3) := by
  have hh := log_lower (n := 10) (d := 3) (x := 1203000000) (by decide +kernel)
  norm_num [Sandglass.Grid.val, Sandglass.Grid.scale] at hh ⊢
  exact hh

theorem lnLarge_lower : 0.794 ≤ log (250/113) := by
  have hh := log_lower (n := 250) (d := 113) (x := 794000000) (by decide +kernel)
  norm_num [Sandglass.Grid.val, Sandglass.Grid.scale] at hh ⊢
  exact hh

theorem lnBessel_upper : log (171/10) ≤ 2.84 := by
  have hh := log_upper (n := 171) (d := 10) (x := 2840000000) (by decide +kernel)
  norm_num [Sandglass.Grid.val, Sandglass.Grid.scale] at hh ⊢
  exact hh

theorem lnTheta_upper : log (5851/1000) ≤ 1.767 := by
  have hh := log_upper (n := 5851) (d := 1000) (x := 1767000000) (by decide +kernel)
  norm_num [Sandglass.Grid.val, Sandglass.Grid.scale] at hh ⊢
  exact hh

theorem lnBound_upper : log 20000 ≤ 10 := by
  have hh := log_upper (n := 20000) (d := 1) (x := 10000000000) (by decide +kernel)
  norm_num [Sandglass.Grid.val, Sandglass.Grid.scale] at hh ⊢
  exact hh

theorem log_cost {n q : ℕ} (hq : 10000 ≤ q) (hn : 1 ≤ n) (hu : n ≤ 2*q) :
    lf n ≤ n*log n - n + 0.0012*q := by
  have hq' : (10000:ℝ) ≤ q := by exact_mod_cast hq
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hu' : (n:ℝ) ≤ 2*q := by exact_mod_cast hu
  have hh := log_ratio (by norm_num : (0:ℝ)<20000) hn'
  linarith [lnBound_upper,(factorial_bounds n hn).2]

theorem partial_cost {n q : ℕ} {a c : ℝ} (hq : 10000 ≤ q) (hn : 1 ≤ n) (hu : n ≤ 2*q)
    (ha : 0 < a) (hc : c ≤ log a) (h : a*n ≤ q) :
    lf n ≤ n*log q - n - c*n + 0.0012*q := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hh := log_le_log (mul_pos ha hp) h
  rw [log_mul ha.ne' hp.ne'] at hh
  have he : c+log n ≤ log q := by linarith
  linarith [mul_le_mul_of_nonneg_left he hp.le,log_cost hq hn hu]

end TruthMines.Composition
