module

public import TruthMines.Results.CrossPolytopePacking.Gegenbauer
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Sym.Card
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Algebra.Polynomial.Degree.Operations

/-!
# Rank costs of polynomial tests

A degree k polynomial in the inner product factors through the monomials of
degree at most k. Keeping the factorization also lets us multiply several
tests and multiply their dimension bounds.
-/

@[expose] public noncomputable section

open Finset Matrix Polynomial
open scoped Classical

namespace TruthMines.Results.CrossPolytopePacking

variable {α ι : Type} {D E : ℕ}

def Factors (f : α → α → ℝ) (D : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (a b : α → I → ℝ), Fintype.card I ≤ D ∧
    ∀ x y, f x y = ∑ i, a x i * b y i

lemma Factors.mul {f g : α → α → ℝ} (hf : Factors f D) (hg : Factors g E) :
    Factors (fun x y => f x y * g x y) (D * E) := by
  obtain ⟨I, hi, a, b, hc, h⟩ := hf
  obtain ⟨J, hj, u, v, hd, l⟩ := hg
  refine ⟨I × J, inferInstance, fun x i => a x i.1 * u x i.2,
    fun y i => b y i.1 * v y i.2, ?_, ?_⟩
  · rw [Fintype.card_prod]
    exact Nat.mul_le_mul hc hd
  · intro x y
    dsimp only
    rw [h, l, Fintype.sum_prod_type, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring

lemma Factors.rank_le [Fintype α] {f : α → α → ℝ} (hf : Factors f D) :
    (Matrix.of f).rank ≤ D := by
  obtain ⟨I, hi, a, b, hc, h⟩ := hf
  have e : Matrix.of f = Matrix.of a * (Matrix.of b)ᵀ := by
    ext x y
    exact h x y
  rw [e]
  exact (rank_mul_le_left ..).trans ((rank_le_card_width _).trans hc)

abbrev Monomials (ι : Type) (k : ℕ) := Σ j : Fin (k + 1), Sym ι j.val

lemma monomials_card [Fintype ι] (hn : 0 < Fintype.card ι) (k : ℕ) :
    Fintype.card (Monomials ι k) = (Fintype.card ι + k).choose k := by
  unfold Monomials
  rw [Fintype.card_sigma]
  simp only [Sym.card_sym_eq_multichoose, Nat.multichoose_eq]
  rw [Fin.sum_univ_eq_sum_range (fun j => (Fintype.card ι + j - 1).choose j)]
  generalize he : Fintype.card ι = n at *
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp_rw [show ∀ j, n + 1 + j - 1 = j + n by intro j; omega,
    show ∀ j, (j + n).choose j = (j + n).choose n by
      intro j; rw [← Nat.choose_symm (Nat.le_add_right j n), Nat.add_sub_cancel_left]]
  rw [Nat.sum_range_add_choose, show n + 1 + k = k + n + 1 by omega,
    Nat.add_assoc, ← Nat.choose_symm (Nat.le_add_right k (n + 1))]
  simp

lemma factors_poly [Fintype ι] (v : α → ι → ℝ) (hn : 0 < Fintype.card ι)
    (p : ℝ[X]) {k : ℕ} (hp : p.natDegree ≤ k) :
    Factors (fun x y => p.eval (inner (v x) (v y))) ((Fintype.card ι + k).choose k) := by
  let a := fun x (j : Monomials ι k) =>
    p.coeff j.1.val * (j.2.val.countPerms : ℝ) * (j.2.val.map (v x)).prod
  let b := fun y (j : Monomials ι k) => (j.2.val.map (v y)).prod
  refine ⟨Monomials ι k, inferInstance, a, b, (monomials_card hn k).le, ?_⟩
  intro x y
  dsimp only
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hp), ← Fin.sum_univ_eq_sum_range, Fintype.sum_sigma]
  refine sum_congr rfl fun j _ => ?_
  unfold inner
  rw [Finset.sum_pow, sym_univ, mul_sum]
  exact sum_congr rfl fun z _ => by simp only [Multiset.prod_map_mul, a, b, mul_assoc]

private lemma nonzero_cauchy [Fintype α] (v : α → ℝ) :
    (∑ i, v i) ^ 2 ≤ Fintype.card {i // v i ≠ 0} * ∑ i, (v i)^2 := by
  let Z := {i // v i ≠ 0}
  have eq (m : ℕ) (hm : m ≠ 0) : ∑ i : Z, v i.val^m = ∑ i, v i^m := by
    refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ (fun _ => rfl)
    intro i hi
    have h : v i = 0 := by
      by_contra he
      exact hi ⟨⟨i, he⟩, rfl⟩
    rw [h, zero_pow hm]
  have e := eq 1 one_ne_zero
  simp only [pow_one] at e
  rw [← e, ← eq 2 (by decide)]
  simpa only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one] using
    sum_mul_sq_le_sq_mul_sq univ (fun _ : Z => (1 : ℝ)) (fun i => v i.val)

lemma trace_sq_le [Fintype α] {A : Matrix α α ℝ} (h : A.IsHermitian) :
    A.trace ^ 2 ≤ A.rank * ∑ i, ∑ j, (A i j)^2 := by
  have key : (A * A).trace = ∑ i, (h.eigenvalues i)^2 := by
    calc
      _ = ((Unitary.conjStarAlgAut ℝ (Matrix α α ℝ)) h.eigenvectorUnitary
          (diagonal (RCLike.ofReal ∘ h.eigenvalues) *
            diagonal (RCLike.ofReal ∘ h.eigenvalues))).trace := by
        rw [map_mul, ← h.spectral_theorem]
      _ = _ := by
        rw [Unitary.conjStarAlgAut_apply, trace_mul_cycle, Unitary.coe_star_mul_self, one_mul,
          diagonal_mul_diagonal, trace_diagonal]
        simp [sq]
  have e : (A * A).trace = ∑ i, ∑ j, (A i j)^2 := by
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    have hj : A j i = A i j := by simpa using h.apply i j
    dsimp only
    rw [hj, sq]
  rw [← e, key, h.rank_eq_card_non_zero_eigs, h.trace_eq_sum_eigenvalues]
  simpa using nonzero_cauchy h.eigenvalues

end TruthMines.Results.CrossPolytopePacking
