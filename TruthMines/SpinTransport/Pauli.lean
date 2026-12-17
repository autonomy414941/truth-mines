import TruthMines.SpinTransport.Hilbert
import Mathlib.Tactic.FinCases

/-!
# Spin one half in the product basis

Every site carries an actual two-dimensional complex spin space. We use Pauli
normalization so each of the three spin components has squared tracial norm one.
-/

open Matrix Finset Complex
noncomputable section
namespace TruthMines.SpinTransport

inductive Axis where
  | x | y | z
  deriving DecidableEq

open Axis

def Axis.succ : Axis → Axis | x => y | y => z | z => x
def Axis.pred : Axis → Axis | x => z | y => x | z => y

@[simp] theorem Axis.succ_succ (a : Axis) : a.succ.succ = a.pred := by cases a <;> rfl
@[simp] theorem Axis.pred_pred (a : Axis) : a.pred.pred = a.succ := by cases a <;> rfl
@[simp] theorem Axis.succ_pred (a : Axis) : a.succ.pred = a := by cases a <;> rfl
@[simp] theorem Axis.pred_succ (a : Axis) : a.pred.succ = a := by cases a <;> rfl

def pauli : Axis → Op (Fin 2)
  | x => !![0, 1; 1, 0]
  | y => !![0, -I; I, 0]
  | z => !![1, 0; 0, -1]

theorem pauli_adj (a : Axis) : (pauli a)ᴴ = pauli a := by
  cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauli]

theorem pauli_tr (a : Axis) : (pauli a).trace = 0 := by
  cases a <;> simp [pauli, Matrix.trace, Fin.sum_univ_two]

theorem pauli_sq (a : Axis) : pauli a * pauli a = 1 := by
  cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauli, Matrix.mul_apply, Fin.sum_univ_two]

theorem pauli_cycle (a : Axis) : pauli a * pauli a.succ = I • pauli a.pred := by
  cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauli, Axis.succ, Axis.pred, Matrix.mul_apply, Fin.sum_univ_two]

abbrev Chain (n : ℕ) := Op (Fin n → Fin 2)

def word (n : ℕ) (f : ℕ → Op (Fin 2)) : Chain n :=
  Matrix.of fun s t => ∏ i : Fin n, f i (s i) (t i)

theorem word_mul (n : ℕ) (f g : ℕ → Op (Fin 2)) :
    word n f * word n g = word n (fun i => f i * g i) := by
  ext s t
  simp only [word, Matrix.mul_apply, Matrix.of_apply, ← prod_mul_distrib]
  exact (Fintype.prod_sum (κ := fun _ => Fin 2) (fun i : Fin n => fun j =>
    f i (s i) j * g i j (t i))).symm

theorem word_adj (n : ℕ) (f : ℕ → Op (Fin 2)) :
    (word n f)ᴴ = word n (fun i => (f i)ᴴ) := by
  ext s t
  simp [word]

theorem word_trace (n : ℕ) (f : ℕ → Op (Fin 2)) :
    (word n f).trace = ∏ i : Fin n, (f i).trace := by
  simp only [word, Matrix.trace, diag_apply, of_apply]
  exact (Fintype.prod_sum (κ := fun _ => Fin 2)
    (fun i : Fin n => fun j => f i j j)).symm

theorem word_orth {n i : ℕ} (hi : i < n) {f g : ℕ → Op (Fin 2)}
    (ht : ((f i)ᴴ * g i).trace = 0) : pair (word n f) (word n g) = 0 := by
  unfold pair TruthMines.Core.hsInner
  rw [word_adj, word_mul, word_trace, prod_eq_zero (mem_univ (⟨i,hi⟩ : Fin n)) ht]
  simp

theorem word_one (n : ℕ) : word n (fun _ => 1) = 1 := by
  ext s t
  simp [word, Matrix.one_apply, prod_boole, funext_iff]

def letter (a : Axis) (i j : ℕ) : Op (Fin 2) := if j = i then pauli a else 1

def spin (n : ℕ) (a : Axis) (i : ℕ) : Chain n := word n (letter a i)

variable {n i j : ℕ}

theorem spin_adj (n : ℕ) (a : Axis) (i : ℕ) : (spin n a i)ᴴ = spin n a i := by
  rw [spin, word_adj]
  congr 1
  funext k
  simp [letter, apply_ite (fun x : Op (Fin 2) => xᴴ), pauli_adj]

theorem spin_sq (n : ℕ) (a : Axis) (i : ℕ) : spin n a i * spin n a i = 1 := by
  rw [spin, word_mul, ← word_one n]
  congr 1
  funext k
  by_cases hk : k = i <;> simp [letter, hk, pauli_sq]

theorem spin_comm (n : ℕ) (a b : Axis) (h : i ≠ j) :
    spin n a i * spin n b j = spin n b j * spin n a i := by
  rw [spin, spin, word_mul, word_mul]
  congr 1
  funext k
  by_cases hk : k = i
  · subst k
    simp [letter, h]
  · simp [letter, hk]

theorem spin_cycle (a : Axis) (hi : i < n) :
    spin n a i * spin n a.succ i = I • spin n a.pred i := by
  rw [spin, spin, spin, word_mul]
  ext s t
  simp only [word, of_apply, Matrix.smul_apply, smul_eq_mul]
  let k : Fin n := ⟨i,hi⟩
  rw [← mul_prod_erase _ _ (mem_univ k), ← mul_prod_erase _ (fun j : Fin n =>
    letter a.pred i j (s j) (t j)) (mem_univ k)]
  have he : letter a i k * letter a.succ i k = I • letter a.pred i k := by
    simp [letter, k, pauli_cycle]
  rw [he, Matrix.smul_apply, smul_eq_mul, mul_assoc]
  congr 2
  apply prod_congr rfl
  intro l hl
  have hn : l.val ≠ i := fun h => (mem_erase.mp hl).1 (Fin.ext h : l = k)
  simp [letter, hn]

theorem spin_reverse (a : Axis) (hi : i < n) :
    spin n a.succ i * spin n a i = -(I • spin n a.pred i) := by
  have he := congrArg Matrix.conjTranspose (spin_cycle a hi)
  simpa only [conjTranspose_mul, spin_adj, conjTranspose_smul, Complex.star_def,
    Complex.conj_I, neg_smul] using he

theorem spin_unit (n : ℕ) (a : Axis) (i : ℕ) :
    (spin n a i)ᴴ * spin n a i = 1 := by rw [spin_adj, spin_sq]

theorem spin_size (n : ℕ) (a : Axis) (i : ℕ) : size (spin n a i) = 1 :=
  size_unit (spin_unit n a i)

theorem spin_orth (a : Axis) (hi : i < n) (hne : i ≠ j) :
    pair (spin n a i) (spin n a j) = 0 := by
  apply word_orth hi
  simp [letter, hne, pauli_tr, pauli_adj]

end TruthMines.SpinTransport
