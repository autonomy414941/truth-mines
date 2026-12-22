module

public import TruthMines.Core.NumberTheory.Automorphic.LocalGL
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Iwasawa decomposition for GL(n)

The integral pivot, row swap and elementary row clearing in the proof are the
matrix version of making the first column primitive and splitting off its
lattice line. See Satake, *Theory of spherical functions on reductive algebraic
groups over p-adic fields*, §8.2, for the classical lattice argument.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.NumberTheory.Automorphic

open Matrix

variable {F : Type*} [Field F]

private theorem exists_integral_pivot (O : ValuationSubring F)
    {n : ℕ} (x : Fin (n + 1) → F) (h : ∃ i, x i ≠ 0) :
    ∃ j, x j ≠ 0 ∧ ∀ i, x i / x j ∈ O := by
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ
    (fun j => O.valuation (x j)) Finset.univ_nonempty
  have hp : x j ≠ 0 := by
    intro h0
    obtain ⟨i, hi⟩ := h
    have he := hj i (Finset.mem_univ i)
    simp [h0, hi] at he
  refine ⟨j, hp, fun i => ?_⟩
  apply O.mem_of_valuation_le_one
  rw [map_div₀]
  exact
    (div_le_one₀ (pos_iff_ne_zero.mpr ((map_ne_zero O.valuation).2 hp))).2
      (hj i (Finset.mem_univ i))

private def swapFirst {R : Type*} [CommRing R] {n : ℕ} (j : Fin (n + 1)) :
    GeneralLinearGroup (Fin (n + 1)) R :=
  let σ := Equiv.swap 0 j
  ⟨σ.permMatrix R, (σ⁻¹).permMatrix R,
    by rw [← Matrix.permMatrix_mul]; simp,
    by rw [← Matrix.permMatrix_mul]; simp⟩

private theorem coe_map_swapFirst (O : ValuationSubring F) {n : ℕ} (j : Fin (n + 1)) :
    (GeneralLinearGroup.map O.toSubring.subtype (swapFirst (R := O) j) :
      Matrix (Fin (n + 1)) (Fin (n + 1)) F) =
      (Equiv.swap 0 j).permMatrix F := by
  ext i l
  change O.toSubring.subtype (((Equiv.swap 0 j).permMatrix O) i l) =
    ((Equiv.swap 0 j).permMatrix F) i l
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix]

private theorem permMatrix_mul_apply {R : Type*} [CommRing R] {n : ℕ}
    (σ : Equiv.Perm (Fin (n + 1))) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (i j : Fin (n + 1)) :
    (σ.permMatrix R * A) i j = A (σ i) j := by
  change (σ.permMatrix R *ᵥ (fun k => A k j)) i = A (σ i) j
  rw [Matrix.permMatrix_mulVec]
  rfl

/-- The elementary correction supported in column zero, off the diagonal. -/
private def colCorrection {R : Type*} [Zero R] {n : ℕ} (c : Fin n → R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  fun i j => if j = 0 then Fin.cases 0 c i else 0

private theorem colCorrection_mul_self {R : Type*} [Semiring R] {n : ℕ}
    (c : Fin n → R) : colCorrection c * colCorrection c = 0 := by
  ext i j
  simp [Matrix.mul_apply, colCorrection]

private def clearColumn {R : Type*} [CommRing R] {n : ℕ} (c : Fin n → R) :
    GeneralLinearGroup (Fin (n + 1)) R := by
  let E := colCorrection c
  have h : E * E = 0 := colCorrection_mul_self c
  exact ⟨1 - E, 1 + E,
    by rw [sub_mul, one_mul, mul_add, mul_one, h, add_zero, add_sub_cancel_right],
    by rw [add_mul, one_mul, mul_sub, mul_one, h, sub_zero, sub_add_cancel]⟩

private theorem coe_map_clearColumn (O : ValuationSubring F) {n : ℕ} (c : Fin n → O) :
    (GeneralLinearGroup.map O.toSubring.subtype (clearColumn c) :
      Matrix (Fin (n + 1)) (Fin (n + 1)) F) =
      1 - colCorrection (fun i => (c i : F)) := by
  ext i j
  change O.toSubring.subtype ((1 - colCorrection c) i j) =
    (1 - colCorrection (fun i => (c i : F))) i j
  cases i using Fin.cases <;> by_cases hj : j = 0 <;>
    simp [Matrix.sub_apply, Matrix.one_apply, colCorrection, hj]

private theorem clear_first_column (O : ValuationSubring F) {n : ℕ}
    (g : GeneralLinearGroup (Fin (n + 1)) F) :
    ∃ k : GeneralLinearGroup (Fin (n + 1)) O,
      ∀ i : Fin n, (GeneralLinearGroup.map O.toSubring.subtype k * g) i.succ 0 = 0 := by
  have h : ∃ i : Fin (n + 1), g i 0 ≠ 0 := by
    by_contra! hz
    apply GeneralLinearGroup.det_ne_zero g
    rw [Matrix.det_succ_column_zero]
    simp [hz]
  obtain ⟨j, hp, hj⟩ := exists_integral_pivot O (fun i => g i 0) h
  let b := GeneralLinearGroup.map O.toSubring.subtype (swapFirst (R := O) j) * g
  have hb (i : Fin (n + 1)) : b i 0 = g ((Equiv.swap 0 j) i) 0 := by
    change (((↑(GeneralLinearGroup.map O.toSubring.subtype (swapFirst (R := O) j)) :
      Matrix (Fin (n + 1)) (Fin (n + 1)) F) * (↑g : Matrix (Fin (n + 1)) (Fin (n + 1)) F) :
      Matrix (Fin (n + 1)) (Fin (n + 1)) F) i 0) = _
    rw [coe_map_swapFirst, permMatrix_mul_apply]
  have hb0 : b 0 0 = g j 0 := by simp [hb]
  have hb_ne : b 0 0 ≠ 0 := hb0 ▸ hp
  let c (i : Fin n) : O := ⟨b i.succ 0 / b 0 0, by
    rw [hb i.succ, hb0]
    exact hj _⟩
  refine ⟨clearColumn c * swapFirst (R := O) j, fun i => ?_⟩
  rw [map_mul, mul_assoc]
  change ((↑(GeneralLinearGroup.map O.toSubring.subtype (clearColumn c)) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) F) * (↑b : Matrix (Fin (n + 1)) (Fin (n + 1)) F) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) F) i.succ 0 = 0
  rw [coe_map_clearColumn, sub_mul, one_mul]
  simp [Matrix.mul_apply, colCorrection, c, div_mul_cancel₀ _ hb_ne]


private def liftOne {R : Type*} [Zero R] [One R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  fun i j => Fin.cases (Fin.cases 1 (fun _ => 0) j)
    (fun i => Fin.cases 0 (A i) j) i

private def liftOneHom {R : Type*} [Semiring R] (n : ℕ) :
    Matrix (Fin n) (Fin n) R →* Matrix (Fin (n + 1)) (Fin (n + 1)) R where
  toFun := liftOne
  map_one' := by
    ext i j
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => simp [liftOne]
      | succ j => simp [liftOne, Matrix.one_apply, (Fin.succ_ne_zero j).symm]
    | succ i =>
      cases j using Fin.cases <;> simp [liftOne, Matrix.one_apply]
  map_mul' A B := by
    ext i j
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [liftOne, Matrix.mul_apply, Fin.sum_univ_succ]

private theorem coe_map_liftOne (O : ValuationSubring F) {n : ℕ}
    (k : GeneralLinearGroup (Fin n) O) :
    (GeneralLinearGroup.map O.toSubring.subtype (Units.map (liftOneHom n) k) :
      Matrix (Fin (n + 1)) (Fin (n + 1)) F) =
      liftOne (GeneralLinearGroup.map O.toSubring.subtype k : Matrix (Fin n) (Fin n) F) := by
  ext i j
  change O.toSubring.subtype (liftOne (k : Matrix (Fin n) (Fin n) O) i j) =
    liftOne (GeneralLinearGroup.map O.toSubring.subtype k :
      Matrix (Fin n) (Fin n) F) i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [liftOne]

private theorem left_triangular (O : ValuationSubring F) (n : ℕ)
    (g : GeneralLinearGroup (Fin n) F) :
    ∃ k : GeneralLinearGroup (Fin n) O,
      ((GeneralLinearGroup.map O.toSubring.subtype k * g : GeneralLinearGroup (Fin n) F) :
        Matrix (Fin n) (Fin n) F).IsUpperTriangular := by
  induction n with
  | zero =>
    exact ⟨1, fun {i} => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨k, hk⟩ := clear_first_column O g
    let B := GeneralLinearGroup.map O.toSubring.subtype k * g
    let C := (B : Matrix (Fin (n + 1)) (Fin (n + 1)) F).submatrix Fin.succ Fin.succ
    have hd : C.det ≠ 0 := by
      intro hC
      apply GeneralLinearGroup.det_ne_zero B
      rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
      have hzero : ∀ i : Fin n, B i.succ 0 = 0 := hk
      simp [hzero, C, hC]
    let D := GeneralLinearGroup.mkOfDetNeZero C hd
    obtain ⟨k₀, hk₀⟩ := ih D
    refine ⟨Units.map (liftOneHom n) k₀ * k, ?_⟩
    rw [map_mul, mul_assoc]
    let L : Matrix (Fin n) (Fin n) F := ↑(GeneralLinearGroup.map O.toSubring.subtype k₀)
    change (((GeneralLinearGroup.map O.toSubring.subtype (Units.map (liftOneHom n) k₀)) :
      Matrix (Fin (n + 1)) (Fin (n + 1)) F) *
      (B : Matrix (Fin (n + 1)) (Fin (n + 1)) F)).IsUpperTriangular
    rw [coe_map_liftOne]
    intro i j hij
    cases i using Fin.cases with
    | zero => exact (not_lt_of_ge (Fin.zero_le j) hij).elim
    | succ i =>
      cases j using Fin.cases with
      | zero =>
        have hzero : ∀ l : Fin n, B l.succ 0 = 0 := hk
        simp [Matrix.mul_apply, Fin.sum_univ_succ, liftOne, hzero]
      | succ j =>
        have hb : ((L * C) i j) = 0 :=
          hk₀ (Fin.succ_lt_succ_iff.mp hij)
        simpa [L, Matrix.mul_apply, Fin.sum_univ_succ, liftOne, C] using hb

/-- An invertible upper triangular matrix belongs to the standard Borel. -/
theorem mem_upperBorel_of_triangular {n : ℕ} (b : GeneralLinearGroup (Fin n) F)
    (h : (b : Matrix (Fin n) (Fin n) F).IsUpperTriangular) :
    b ∈ upperBorel n := by
  refine ⟨h, ?_⟩
  have : Invertible (b : Matrix (Fin n) (Fin n) F) := b.isUnit.invertible
  change ((b⁻¹ : GeneralLinearGroup (Fin n) F) : Matrix (Fin n) (Fin n) F).IsUpperTriangular
  rw [← Ring.inverse_unit b, ← Matrix.nonsing_inv_eq_ringInverse]
  exact Matrix.blockTriangular_inv_of_blockTriangular h

/-- Iwasawa decomposition of the general linear group over a valued field. -/
theorem iwasawaDecomposition (O : ValuationSubring F) (n : ℕ) :
    IwasawaDecomposition n O := by
  intro g
  obtain ⟨k, hk⟩ := left_triangular O n g⁻¹
  let b := GeneralLinearGroup.map O.toSubring.subtype k * g⁻¹
  have hb : b ∈ upperBorel n := mem_upperBorel_of_triangular b hk
  exact ⟨b⁻¹, (upperBorel n).inv_mem hb, k, by simp [b, mul_assoc]⟩

open NumberField
open TruthMines.Core.NumberTheory.Arith

/-- Iwasawa at a finite place of a number field, with the same integer subgroup
as in the adelic evaluation interface. -/
theorem finitePlace_iwasawa {K : Type*} [Field K] [NumberField K] (n : ℕ)
    (v : FinPlace K) (g : FinitePlaceGL n v) :
    ∃ b ∈ upperBorel n, ∃ k ∈ finitePlaceIntegralSubgroup n v, g = b * k := by
  let O := Local.integers (Place.fin v).Completion
  obtain ⟨b, hb, k, hg⟩ := iwasawaDecomposition O n g
  exact ⟨b, hb, GeneralLinearGroup.map O.toSubring.subtype k, ⟨k, rfl⟩, hg⟩

end TruthMines.Core.NumberTheory.Automorphic
