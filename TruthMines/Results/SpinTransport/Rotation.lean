module

public import TruthMines.Results.SpinTransport.Comparison

/-!
# Rotation symmetry

A global cyclic rotation of the three coordinate axes commutes with the
Hamiltonian. Thus the finite-volume spin correlation is identical in each
of the three directions.
-/

open Matrix Finset Complex
open scoped Matrix.Norms.Frobenius
@[expose] public noncomputable section
namespace TruthMines.Results.SpinTransport
open Axis

private def rot : Op (Fin 2) := !![(1-I)/2, (-1-I)/2; (1-I)/2, (1+I)/2]

private lemma rot_unit : rotᴴ * rot = 1 ∧ rot * rotᴴ = 1 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [rot, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> norm_num <;> norm_num [map_ofNat]

private lemma rot_cycle (a : Axis) : rot * pauli a = pauli a.succ * rot := by
  cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [rot, pauli, Core.LinearAlgebra.pauliMatrix, Axis.succ, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> norm_num <;> abel

private def turn (n : ℕ) := word n (fun _ => rot)

private lemma turn_unit (n : ℕ) : (turn n)ᴴ * turn n = 1 ∧ turn n * (turn n)ᴴ = 1 := by
  simp only [turn, word_adj, word_mul, rot_unit.1, rot_unit.2, word_one, and_self]

private lemma turn_spin (n : ℕ) (a : Axis) (i : ℕ) :
    turn n * spin n a i = spin n a.succ i * turn n := by
  rw [turn, spin, spin, word_mul, word_mul]
  congr 1
  funext k
  by_cases hk : k = i <;> simp [letter, hk, rot_cycle]

private lemma turn_commutes (n : ℕ) : Commute (turn n) (generator n) := by
  change turn n * generator n = generator n * turn n
  rw [generator, mul_sum, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  have h (a : Axis) : turn n * (spin n a i * spin n a (i+1)) =
      (spin n a.succ i * spin n a.succ (i+1)) * turn n := by
    rw [← Matrix.mul_assoc, turn_spin, Matrix.mul_assoc, turn_spin, Matrix.mul_assoc]
  simp only [bond, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, h, Axis.succ]
  congr 1
  abel

private lemma turn_flow (n : ℕ) (t : ℝ) :
    flow (generator n) t (turn n) = turn n := by
  have he : Commute (turn n) (t • generator n) := (turn_commutes n).smul_right t
  rw [flow, ← he.exp_right.eq, Matrix.mul_assoc, exp_cancel, mul_one]

private lemma turn_corr (n : ℕ) (a : Axis) (t : ℝ) (i j : ℕ) :
    corr n a t i j = corr n a.succ t i j := by
  have h (X Y : Chain n) : pair X Y = pair (turn n * X) (turn n * Y) := by
    rw [pair_left, ← Matrix.mul_assoc, (turn_unit n).1, one_mul]
  rw [corr, h, turn_spin n a j, ← turn_flow n t, ← flow_mul, turn_spin n a i, flow_mul,
    turn_flow, pair_right, Matrix.mul_assoc, (turn_unit n).2, mul_one, corr]

theorem corr_z (n : ℕ) (a : Axis) (t : ℝ) (i j : ℕ) :
    corr n a t i j = corr n z t i j := by
  cases a with
  | x => exact (turn_corr n x t i j).trans (turn_corr n y t i j)
  | y => exact turn_corr n y t i j
  | z => rfl

end TruthMines.Results.SpinTransport
