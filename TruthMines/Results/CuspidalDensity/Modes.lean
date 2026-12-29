module

public import TruthMines.Results.CuspidalDensity.Statement.Modes
public import Mathlib.Data.Finsupp.Antidiagonal
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Data.Nat.Choose.Sum

/-! # Convolution of exponential weights on the mode space -/

@[expose] public noncomputable section

namespace TruthMines.Results.CuspidalDensity

open Finset Complex
open scoped ComplexConjugate

theorem Scale.size_pos (q : Scale) (a : Mode) : 0 < q.size a := by
  rcases eq_or_ne a 0 with h|h
  · simp [h,q.unit]
  exact lt_trans Nat.zero_lt_one (q.large a h)

theorem Scale.size_cast (q : Scale) (a : Mode) : 0 < (q.size a : ℝ) := by
  exact_mod_cast q.size_pos a

theorem Scale.ne (q : Scale) (a : Mode) : (q.size a : ℂ) ≠ 0 := by
  exact_mod_cast (q.size_pos a).ne'

@[simp] theorem degree_zero : degree 0 = 0 := by simp [degree]

theorem degree_add (a b : Mode) : degree (a+b) = degree a + degree b :=
  Finsupp.sum_add_index' (by simp) (by simp)

@[simp] theorem degree_single (i k : ℕ) : degree (Finsupp.single i k) = k :=
  Finsupp.sum_single_index (by simp)

theorem degree_ne {a : Mode} (ha : a ≠ 0) : degree a ≠ 0 := by
  induction a using Finsupp.induction with
  | zero => contradiction
  | single_add i k a _ hk _ =>
    rw [degree_add, degree_single]
    omega

@[simp] theorem monomial_zero (u : ℕ → ℂ) : monomial u 0 = 1 := by simp [monomial]

theorem monomial_add (u : ℕ → ℂ) (a b : Mode) :
    monomial u (a+b) = monomial u a * monomial u b :=
  Finsupp.prod_add_index' (by simp) (fun _ _ _ => pow_add _ _ _)

theorem size_power (q : Scale) (s : ℂ) (a b : Mode) :
    (q.size (a+b) : ℂ) ^ s = (q.size a : ℂ) ^ s * (q.size b : ℂ) ^ s := by
  rw [q.mul,Nat.cast_mul]
  simpa using Complex.mul_cpow_ofReal_nonneg (q.size_cast a).le (q.size_cast b).le s

@[simp] theorem mass_zero : mass 0 = 1 := by simp [mass]

theorem mass_pos (a : Mode) : 0 < mass a := by
  unfold mass Finsupp.prod
  exact Finset.prod_pos fun i _ => inv_pos.mpr (by exact_mod_cast Nat.factorial_pos (a i))

theorem mass_split {a : Mode} {i : ℕ} (ha : a i = 0) (k : ℕ) :
    mass (Finsupp.single i k + a) = (k.factorial:ℝ)⁻¹ * mass a := by
  have hd : Disjoint (Finsupp.single i k).support a.support :=
    Disjoint.mono_left Finsupp.support_single_subset (by simp [ha])
  rw [mass, Finsupp.prod_add_index_of_disjoint hd, Finsupp.prod_single_index (by simp)]
  rfl

theorem mode_split {a : Mode} {i : ℕ} (hi : a i = 0) (k : ℕ) (f : Mode × Mode → ℝ) :
    (∑ p ∈ antidiagonal (Finsupp.single i k + a), f p) =
    ∑ t ∈ antidiagonal k, ∑ p ∈ antidiagonal a,
      f (Finsupp.single i t.1 + p.1, Finsupp.single i t.2 + p.2) := by
  have he : a.erase i = a := by ext j; by_cases h : j = i <;> simp [h,hi]
  have hz (p : Mode × Mode) (hp : p ∈ antidiagonal a) : p.1 i = 0 ∧ p.2 i = 0 := by
    rw [← Nat.add_eq_zero_iff, ← Finsupp.add_apply, mem_antidiagonal.mp hp, hi]
  rw [← sum_product']
  refine (sum_bij' (fun x _ =>
      (Finsupp.single i x.1.1 + x.2.1, Finsupp.single i x.1.2 + x.2.2))
      (fun (p : Mode × Mode) _ => ((p.1 i,p.2 i), (p.1.erase i,p.2.erase i))) ?_ ?_ ?_ ?_ ?_).symm
  · intro x hx
    obtain ⟨ht,hp⟩ := mem_product.mp hx
    rw [mem_antidiagonal]
    dsimp
    rw [add_add_add_comm, ← Finsupp.single_add, mem_antidiagonal.mp ht, mem_antidiagonal.mp hp]
  · intro p hp
    rw [mem_product, mem_antidiagonal, mem_antidiagonal]
    dsimp
    rw [← Finsupp.add_apply, ← Finsupp.erase_add, mem_antidiagonal.mp hp,
      Finsupp.erase_add, Finsupp.erase_single, he]
    simp [hi]
  · rintro ⟨⟨b,c⟩,p⟩ h
    obtain ⟨h1,h2⟩ := hz p (mem_product.mp h).2
    simp [Finsupp.erase_add, h1,h2]
  · intro p _
    simp [Finsupp.single_add_erase]
  · intros; rfl

theorem single_mass_sum (x y : ℝ) (k : ℕ) :
    (∑ t ∈ antidiagonal k, (t.1.factorial:ℝ)⁻¹ * (t.2.factorial:ℝ)⁻¹ *
      (x ^ t.1 * y ^ t.2)) = (k.factorial:ℝ)⁻¹ * (x+y)^k := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, add_pow, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have he : (k.choose j:ℝ) * j.factorial * (k-j).factorial = k.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (mem_range_succ_iff.mp hj)
  have hj' : 0 < (j.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos j
  have hk : 0 < (k.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hd : 0 < ((k-j).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos (k-j)
  dsimp only
  field_simp
  linear_combination -x^j * y^(k-j) * he

theorem mode_mass_sum (x y : ℝ) (a : Mode) :
    (∑ p ∈ antidiagonal a, mass p.1 * mass p.2 *
      (x ^ degree p.1 * y ^ degree p.2)) = mass a * (x+y)^degree a := by
  induction a using Finsupp.induction with
  | zero => simp
  | single_add i k a hi _ ih =>
    have ha := Finsupp.notMem_support_iff.mp hi
    rw [mode_split ha, mass_split ha, degree_add, degree_single, pow_add, mul_mul_mul_comm,
      ← single_mass_sum, ← ih, sum_mul]
    refine sum_congr rfl fun t ht => ?_
    rw [mul_sum]
    refine sum_congr rfl fun p hp => ?_
    have hz : p.1 i = 0 ∧ p.2 i = 0 := by
      rw [← Nat.add_eq_zero_iff, ← Finsupp.add_apply, mem_antidiagonal.mp hp, ha]
    rw [mass_split hz.1, mass_split hz.2, degree_add, degree_add, degree_single, degree_single,
      pow_add, pow_add]
    ring

end TruthMines.Results.CuspidalDensity
