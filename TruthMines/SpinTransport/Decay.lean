import TruthMines.SpinTransport.Bulk
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Summability of the bulk correlation at each fixed time

The same comparison argument applies with zero initial pairing until the
enlarged word support meets the other site. In particular all moments used
in the displacement sums below converge absolutely.
-/

open Filter Topology Real
noncomputable section
namespace TruthMines.SpinTransport
open Axis

variable {n p m j k R : ℕ} {A B : Chain n} {t : ℝ}

private lemma far (h : Linked n n p p m k A B) (hl : R ≤ p) (hr : p+m+R ≤ n)
    (hj : j < n) (ho : j+R < p ∨ p+m+R ≤ j) (ht : 0 ≤ t) :
    |pair (flow (generator n) t A) (spin n z j)| ≤ barrier R k t := by
  induction R generalizing p m k A B t with
  | zero =>
    refine (pair_le _ _).trans ((le_trans ?_ (by norm_num : (1:ℝ) ≤ 2)).trans
      (barrier_trivial (by simp)))
    rw [size_flow (generator_adj n), size_unit h.units.1, spin_size, mul_one]
  | succ R ih =>
    obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show p ≠ 0 by omega)
    let D (s : ℝ) (X : Chain n) := pair (flow (generator n) s X) (spin n z j)
    apply barrier_step (f := fun s => D s A)
      (g := fun s => D s (rate (generator n) A)) ht
    · refine (pair_le _ _).trans ?_
      rw [size_flow (generator_adj n), size_unit h.units.1, spin_size]
      norm_num
    · simp only [D, flow_zero, h.outside z hj (by omega)]
    · intro s
      exact pair_deriv _ _ _ _
    · intro s hs
      apply h.estimate (by omega) (by omega) (fun X _ => D s X)
      · intro X Y Z W
        simp only [D, flow, mul_add, add_mul, pair_add_l]
      · intro X Y hxy
        exact ih hxy (by omega) (by omega) (by omega) hs.1.le

private lemma remote (ht : 0 ≤ t) {i j : ℕ} (h : i+R < j ∨ j+R < i) :
    |bulk t i j| ≤ barrier R 1 t := by
  apply le_of_tendsto (bulk_limit ht i j).abs
  filter_upwards [eventually_ge_atTop (R+i+j+1)] with N hN
  exact far (.atom (n' := 3*N) (p' := N+i) z 0 (by decide : 0 < 1))
    (by omega) (by omega) (by omega) (by omega) ht

/-- Sum of the correlations at opposite displacements, counting zero once. -/
def shell (t : ℝ) (d : ℕ) :=
  if d = 0 then bulk t 0 0 else bulk t d 0 + bulk t 0 d

private lemma shell_bound (ht : 0 ≤ t) (d : ℕ) :
    |shell t (d+1)| ≤ 2*barrier d 1 t := by
  rw [shell, ite_eq_right (by omega), two_mul]
  exact (abs_add_le ..).trans (add_le_add (remote ht (by omega)) (remote ht (by omega)))

private lemma geom (t : ℝ) :
    ∃ r C : ℝ, 0 < r ∧ r < 1 ∧ 0 < C ∧ ∀ d : ℕ, 2 * barrier d 1 t = C * r^d := by
  unfold barrier
  generalize he : exp _ = b
  have hb : 0 < b := he ▸ exp_pos _
  refine ⟨exp (-b),4*exp 1,exp_pos _, exp_lt_one_iff.mpr (by linarith),by positivity,?_⟩
  intro d
  rw [← exp_nat_mul, Nat.cast_one, sub_eq_add_neg, ← mul_neg, exp_add]
  ring

theorem shell_summable (ht : 0 ≤ t) (k : ℕ) :
    Summable fun d : ℕ => (d:ℝ)^k * |shell t d| := by
  obtain ⟨r,C,hr,hr',hC,hg⟩ := geom t
  have hs := (summable_pow_mul_geometric_of_norm_lt_one k
    (show ‖r‖ < 1 by rw [Real.norm_eq_abs, abs_of_pos hr]; exact hr')).mul_left (C/r)
  apply (summable_nat_add_iff 1).mp
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_ ((summable_nat_add_iff 1).mpr hs)
  intro d
  have he := (shell_bound ht d).trans_eq (hg d)
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ ((d+1:ℕ):ℝ)^k)).trans_eq ?_
  rw [pow_succ]
  field_simp

end TruthMines.SpinTransport
