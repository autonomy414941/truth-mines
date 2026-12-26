module

public import TruthMines.Results.CyclicCover.Cycles
public import TruthMines.Results.CyclicCover.Orbit
public import TruthMines.Results.CyclicCover.Statement

/-! The tensor is defined over F by expanding products in an F-basis of K.
After base change, the orbit maps turn each output block into L monomials. -/

@[expose] public section

namespace TruthMines.Results.CyclicCover
open Finset Module
noncomputable section

variable {F K C : Type} [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K]
  [Field C] [Algebra F C] {s n L : ℕ}

def factor (b : Basis (Fin L) F K) (e : Edge s n L) (i : Fin s) (j : Input L) : K :=
  if j.1 = e.val i then shift F (twist e i) (b j.2) else 0

def tensor (s n : ℕ) (b : Basis (Fin L) F K) :
    Output s n L → (Fin s → Input L) → F :=
  fun o j => b.repr (∏ i, factor b o.1 i (j i)) o.2

omit [Fintype K] in
private theorem unpack (b : Basis (Fin L) F K) (φ : K →ₐ[F] C) (t : ℕ) (z : K) :
    (∑ j, φ (shift F t (b j)) * algebraMap F C (b.repr z j)) = φ (shift F t z) := by
  have hh := congrArg (fun u => φ (shift F t u)) (b.sum_repr z)
  simpa only [Algebra.smul_def, map_sum, map_mul, AlgHom.commutes,
    mul_comm (algebraMap F C _)] using hh

omit [Fintype K] in
private theorem factor_sum (b : Basis (Fin L) F K) (φ : K →ₐ[F] C)
    (e : Edge s n L) (t : ℕ) (i : Fin s) (x : Input L → C) :
    (∑ j, φ (shift F t (factor b e i j)) * x j) =
      orbit b φ (fun j => x (e.val i,j)) (t + twist e i) := by
  rw [Fintype.sum_prod_type, sum_eq_single (e.val i)]
  · simp [factor, orbit, shift_add]
  · intro j _ hj
    simp [factor, hj]
  · simp

omit [Fintype K] in
theorem split_product (b : Basis (Fin L) F K) (φ : K →ₐ[F] C)
    (x : Fin s → Input L → C) (e : Edge s n L) (t : ℕ) :
    orbit b φ (fun j => contract (extend C (tensor s n b)) x (e,j)) t =
      ∏ i, orbit b φ (fun j => x i (e.val i,j)) (t + twist e i) := by
  simp only [orbit, contract, extend, tensor, mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul, unpack, map_prod, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : Fin s => Input L)
    (fun i j => φ (shift F t (factor b e i j)) * x i j)]
  exact prod_congr rfl fun i _ => factor_sum b φ e t i (x i)

end
end TruthMines.Results.CyclicCover
