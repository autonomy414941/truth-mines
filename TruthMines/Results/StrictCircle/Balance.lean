module

public import TruthMines.Core.Combinatorics.PentagonKernel
public import TruthMines.Results.StrictCircle.Fiber
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Balance the three changes of measure by a logarithmic
form of Hölder's inequality. No prefactor is lost in taking sums. -/

@[expose] public noncomputable section

open scoped Classical
open Finset TruthMines.Core.LinearAlgebra.PSDProducts TruthMines.Core.Combinatorics.Pentagon TruthMines.Core.Combinatorics.PentagonKernel TruthMines.Results.FractionalSpectrum Real Matrix
namespace TruthMines.Results.StrictCircle

variable {n m : ℕ} {u : ℝ} {I : Type} [Fintype I]

private def logWeight (A B : Mat I) : ℝ :=
  ∑ i, ∑ j, A i j * log (B i j)

private theorem test_sum {A B : Mat I} (ha : ∀ i j, 0 ≤ A i j) (hb : ∀ i j, 0 ≤ B i j)
    (supp : ∀ i j, 0 < A i j → 0 < B i j) (pa : 0 < total A) (pb : 0 < total B) :
    logWeight A B ≤ logWeight A A + total A * (log (total B) - log (total A)) := by
  let c := total A / total B
  have hc : 0 < c := div_pos pa pb
  have q (i j) : A i j * log (B i j) ≤ A i j * log (A i j) -
      A i j * log c - A i j + c * B i j := by
    rcases (ha i j).eq_or_lt with e|e
    · simp [← e,mul_nonneg hc.le (hb i j)]
    have b := supp i j e
    have t := (sq_nonneg _).trans (loss_lower e.le (mul_pos hc b))
    rw [loss,log_mul hc.ne' b.ne'] at t
    linarith
  have t := sum_le_sum (s := univ) (fun i _ => sum_le_sum (s := univ) (fun j _ => q i j))
  simp only [sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum] at t
  change logWeight A B ≤ logWeight A A - total A * log c - total A + c * total B at t
  rw [show c * total B = total A from div_mul_cancel₀ _ pb.ne',
    show log c = log (total A) - log (total B) from log_div pa.ne' pb.ne'] at t
  linarith

private theorem logs {T X Y Z : Mat I}
    (ht : ∀ i j, 0 ≤ T i j) (hx : ∀ i j, 0 ≤ X i j)
    (hy : ∀ i j, 0 ≤ Y i j) (hz : ∀ i j, 0 ≤ Z i j)
    (pt : 0 < total T) (px : 0 < total X) (py : 0 < total Y) (pz : 0 < total Z)
    (s : ∀ i j, 0 < T i j → 0 < X i j ∧ 0 < Y i j ∧ 0 < Z i j)
    (bal : ∀ i j, 0 < T i j → T i j ^ (2*m+1) = (X i j * Y i j)^m * Z i j) :
    (2*(m:ℝ)+1) * log (total T) ≤
      m * (log (total X) + log (total Y)) + log (total Z) := by
  have p (i j) : (2*(m:ℝ)+1) * (T i j * log (T i j)) =
      m * (T i j * log (X i j) + T i j * log (Y i j)) + T i j * log (Z i j) := by
    rcases (ht i j).eq_or_lt with e|e
    · simp [← e]
    obtain ⟨a,b,c⟩ := s i j e
    have q := congrArg log (bal i j e)
    rw [log_pow,log_mul (by positivity) c.ne',log_pow,log_mul a.ne' b.ne'] at q
    push_cast at q
    linarith only [congrArg (fun x => T i j * x) q]
  have q : (2*(m:ℝ)+1) * logWeight T T =
      m * (logWeight T X + logWeight T Y) + logWeight T Z := by
    unfold logWeight
    simp only [← sum_add_distrib,mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => p i j
  have x := test_sum ht hx (fun i j e => (s i j e).1) pt px
  have y := test_sum ht hy (fun i j e => (s i j e).2.1) pt py
  have z := test_sum ht hz (fun i j e => (s i j e).2.2) pt pz
  apply (mul_le_mul_iff_right₀ pt).mp
  linarith only [q,z,mul_le_mul_of_nonneg_left (add_le_add x y) (Nat.cast_nonneg m)]

theorem total_pos [Nonempty I] {A : Mat I} (ha : ∀ i j, 0 ≤ A i j)
    (diag : ∀ i, A i i = 1) : 0 < total A := by
  exact sum_pos (fun i _ => sum_pos' (fun _ _ => ha _ _)
    ⟨i,mem_univ _,(diag i).symm ▸ zero_lt_one⟩) univ_nonempty

namespace Block

variable [Nonempty I] (B : Block I n)

theorem K_pos {z : ℝ} (hz : 0 ≤ z) : 0 < total (B.K z) :=
  total_pos (B.K_nn hz) (B.K_diag _)

theorem X_pos (hu : 0 < u) : 0 < total (B.Xtilt u) :=
  total_pos (B.X_nn hu) (by intro i; simp [Xtilt,K_diag,tilt])

theorem Z_pos : 0 < total B.Z :=
  total_pos B.Z_nn (by intro i; simp [Z,linked,Close,tilt])

theorem balance (hu : 0 < u) (hm : u^m = 1/beta) :
    (2*(m:ℝ)+1) * log (total (B.K beta)) ≤
      m * (log (total (B.Xtilt u)) + log (total (B.K (beta/u)))) + log (total B.Z) := by
  have hz := div_pos beta_pos hu
  refine logs (B.K_nn beta_pos.le) (B.X_nn hu) (B.K_nn hz.le) B.Z_nn
    (B.K_pos beta_pos.le) (B.X_pos hu) (B.K_pos hz.le) B.Z_pos ?_ ?_
  · intro i j h
    have p := B.K_support h.ne'
    rw [K_on _ p, Xtilt, Z,of_apply,of_apply,ite_eq_left p]
    exact ⟨mul_pos h (tilt_pos hu _ _),tilt_pos hz _ _,tilt_pos beta_pos _ _⟩
  intro i j h
  have p := B.K_support h.ne'
  have e : tilt u (B.src i) (B.src j)^m * tilt beta (B.src i) (B.src j) = 1 := by
    rw [← tilt_pow,← tilt_mul,hm,div_mul_cancel₀ _ beta_pos.ne',tilt_one]
  have w : B.K (beta/u) i j ^ m = B.K beta i j ^m * B.K beta i j := by
    have t : (beta/u)^m = beta^m*beta := by rw [div_pow,hm]; field_simp
    rw [B.K_on p, B.K_on p, ← tilt_pow, t, tilt_mul, tilt_pow]
  simp only [Xtilt, Z,of_apply,ite_eq_left p,mul_pow,w]
  conv_lhs => rw [← mul_one ((B.K beta i j)^(2*m+1)), ← e]
  ring

end Block

end TruthMines.Results.StrictCircle
