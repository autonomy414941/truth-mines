import TruthMines.SpinTransport.Pauli
import TruthMines.SpinTransport.Flow

/-!
# Current and contact identities for the XXX Hamiltonian

The Hamiltonian is one half the sum of nearest-neighbor Pauli dot products,
with open ends. Time units differ from the spin-operator convention by two.
-/

open Matrix Finset Complex
noncomputable section
namespace TruthMines.SpinTransport
open Axis

def bond (n i : ℕ) : Chain n :=
  (I/2) • (spin n x i * spin n x (i+1) + spin n y i * spin n y (i+1) +
    spin n z i * spin n z (i+1))

/-- The skew-adjoint generator iH for the open chain. -/
def generator (n : ℕ) := ∑ i ∈ range (n-1), bond n i

def current (n : ℕ) (a : Axis) (i : ℕ) : Chain n :=
  spin n a.succ i * spin n a.pred (i+1) - spin n a.pred i * spin n a.succ (i+1)

theorem generator_adj (n : ℕ) : (generator n)ᴴ = -generator n := by
  rw [generator, conjTranspose_sum, ← Finset.sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  have h (a : Axis) : (spin n a i * spin n a (i+1))ᴴ = spin n a i * spin n a (i+1) := by
    rw [conjTranspose_mul, spin_adj, spin_adj, spin_comm n a a (by omega : i+1 ≠ i)]
  simp [bond, h, neg_div]
  abel

private lemma bond_eq (n : ℕ) (a : Axis) (i : ℕ) : bond n i =
    (I/2) • (spin n a i * spin n a (i+1) + spin n a.succ i * spin n a.succ (i+1) +
      spin n a.pred i * spin n a.pred (i+1)) := by
  unfold bond
  congr 1
  cases a <;> simp only [Axis.succ, Axis.pred] <;> abel

variable {n i j : ℕ}

private lemma bond_factor (A B : Chain n) :
    rate ((I/2) • A) B = (I/2) • (A*B - B*A) := by simp [rate, smul_sub]

private lemma bond_scalar (A B : Chain n) :
    (I/2) • (-(I • A) + I • B - (I • A + -(I • B))) = A-B := by
  have he : (I/2) • (I • A) = ((-1/2 : ℂ) • A) := by
    rw [smul_smul, div_mul_eq_mul_div, I_mul_I]
  have he' : (I/2) • (I • B) = ((-1/2 : ℂ) • B) := by
    rw [smul_smul, div_mul_eq_mul_div, I_mul_I]
  rw [smul_sub, smul_add, smul_add, smul_neg, smul_neg, he, he']
  module

private lemma reverse_prev (a : Axis) (hi : i < n) :
    spin n a i * spin n a.pred i = -(I • spin n a.succ i) := by
  simpa using spin_reverse a.pred hi

private lemma cycle_prev (a : Axis) (hi : i < n) :
    spin n a.pred i * spin n a i = I • spin n a.succ i := by
  simpa using spin_cycle a.pred hi

theorem bond_left (a : Axis) (hi : i < n) :
    rate (bond n i) (spin n a i) = -current n a i := by
  have h (b : Axis) : spin n b i * spin n b (i+1) * spin n a i =
      spin n b i * spin n a i * spin n b (i+1) := by
    rw [Matrix.mul_assoc, spin_comm n b a (by omega : i+1 ≠ i), ← Matrix.mul_assoc]
  rw [bond_eq n a, bond_factor]
  simp only [add_mul, mul_add, h, ← Matrix.mul_assoc (spin n a i), spin_reverse a hi,
    spin_cycle a hi, cycle_prev a hi, reverse_prev a hi, neg_mul, smul_mul_assoc]
  rw [show ∀ A B C D E : Chain n, A+B+C-(A+D+E) = B+C-(D+E) from fun _ _ _ _ _ => by abel,
      bond_scalar, current]
  abel

theorem bond_right (a : Axis) (hi : i+1 < n) :
    rate (bond n i) (spin n a (i+1)) = current n a i := by
  have h (b : Axis) : spin n a (i+1) * (spin n b i * spin n b (i+1)) =
      spin n b i * (spin n a (i+1) * spin n b (i+1)) := by
    rw [← Matrix.mul_assoc, spin_comm n a b (by omega : i+1 ≠ i), Matrix.mul_assoc]
  rw [bond_eq n a, bond_factor]
  simp only [add_mul, mul_add, h, Matrix.mul_assoc, spin_reverse a hi,
    spin_cycle a hi, cycle_prev a hi, reverse_prev a hi, mul_neg, mul_smul_comm]
  rw [show ∀ A B C D E : Chain n, A+B+C-(A+D+E) = B+C-(D+E) from fun _ _ _ _ _ => by abel,
      bond_scalar]
  rfl

theorem contact (a : Axis) (hi : i+1 < n) :
    -current n a i * spin n a.succ (i+1) + spin n a i * current n a.succ i =
      spin n a.pred i - spin n a.pred (i+1) := by
  have hi' : i < n := by omega
  unfold current
  rw [neg_mul, sub_mul, mul_sub, Matrix.mul_assoc, Matrix.mul_assoc,
    ← Matrix.mul_assoc (spin n a i), ← Matrix.mul_assoc (spin n a i)]
  simp only [Axis.succ_succ, Axis.succ_pred, spin_sq, one_mul, mul_one, reverse_prev a hi',
    show spin n a.pred (i+1) * spin n a.succ (i+1) = -(I • spin n a (i+1)) by
      simpa using spin_reverse a.succ hi, mul_neg, neg_mul, smul_mul_assoc, mul_smul_comm]
  abel

private lemma bond_far (a : Axis) (h₁ : i ≠ j) (h₂ : i+1 ≠ j) :
    rate (bond n i) (spin n a j) = 0 := by
  have h (b : Axis) : spin n b i * spin n b (i+1) * spin n a j =
      spin n a j * (spin n b i * spin n b (i+1)) := by
    rw [Matrix.mul_assoc, spin_comm n b a h₂, ← Matrix.mul_assoc,
      spin_comm n b a h₁, Matrix.mul_assoc]
  rw [bond, bond_factor]
  simp only [add_mul, mul_add, h, sub_self, smul_zero]

/-- The exact lattice continuity equation, at any interior site. -/
theorem continuity_eq (a : Axis) (hi : i+2 < n) :
    rate (generator n) (spin n a (i+1)) = current n a i - current n a (i+1) := by
  rw [generator, rate_sum_left]
  have hm : i ∈ range (n-1) := mem_range.mpr (by omega)
  have hm' : i+1 ∈ (range (n-1)).erase i := mem_erase.mpr
    ⟨by omega, mem_range.mpr (by omega)⟩
  rw [← add_sum_erase _ _ hm, ← add_sum_erase _ _ hm', bond_right a (by omega),
    bond_left a (by omega)]
  have he : (∑ j ∈ ((range (n-1)).erase i).erase (i+1),
      rate (bond n j) (spin n a (i+1))) = 0 := by
    apply sum_eq_zero
    intro j hj
    simp only [mem_erase] at hj
    exact bond_far a hj.1 (by omega)
  rw [he, add_zero, sub_eq_add_neg]

end TruthMines.SpinTransport
