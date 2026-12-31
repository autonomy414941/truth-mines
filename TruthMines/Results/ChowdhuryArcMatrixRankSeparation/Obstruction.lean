module

public import TruthMines.Results.ChowdhuryArcMatrixRankSeparation.Frobenius
public import TruthMines.Results.ChowdhuryArcMatrixRankSeparation.Interpolation
public import TruthMines.Results.ChowdhuryArcMatrixRankSeparation.Normalization
public import TruthMines.Results.ChowdhuryArcMatrixRankSeparation.Pairing
public import TruthMines.Results.ChowdhuryArcMatrixRankSeparation.Specialization
import Mathlib.Tactic.Ring

/-! # The two obstructions above Fan's upper endpoint -/

@[expose] public section

open Finset Matrix Polynomial TruthMines.Core.LinearAlgebra.ArcMatrix

namespace TruthMines.Results.ChowdhuryArcMatrixRankSeparation

variable {F : Type*} [Field F] {m b e : ℕ}

theorem chart_unit_not_mem {x y s t : Fin m → F} (hparam : DistinctParameters x y)
    (hs : ∀ i, s i ≠ 0)
    (hchart : ∀ i j, x i * y j - x j * y i = s i * s j * (t i - t j))
    (C₀ : Row m b) (w : Finset (Fin m) → F) (hw : w C₀.val ≠ 0)
    (hmom : ∀ (j : Fin (e+1)) (S : Finset (Fin m)), S.card + 1 = b →
      ∑ i ∈ univ \ S, t i ^ j.val * w (insert i S) = 0) :
    Pi.single C₀ 1 ∉ Set.range (chowdhury (rectVandermonde x y (b+1)) e).mulVec := by
  classical
  let M := chowdhury (rectVandermonde x y (b+1)) e
  apply unit_not_mem_of_annihilates M (fun C ↦ w C.val / rowFactor x y s C e) _ (div_ne_zero hw
    (rowFactor_ne_zero hparam hs C₀ e))
  intro d
  let S := d.val.2
  let f := nodePolynomial t d.val.1
  have hdeg : f.natDegree ≤ e := (nodePolynomial_degree _ _).trans d.property.1.le
  have hzero := polynomial_moments (fun j ↦ hmom j S d.property.2.1) f hdeg
  calc
    _ = ∑ i ∈ Sᶜ, colFactor s t d * (w (insert i S) * f.eval (t i)) := by
      apply sum_rows_insert S d.property.2.1
      · intro C hC
        simp [M, chowdhury, show ¬ d.val.2 ⊆ C.val from hC]
      · intro i hi
        let C : Row m b := ⟨insert i S, (card_insert_of_notMem hi).trans d.property.2.1⟩
        change w C.val / rowFactor x y s C e * M C d = _
        have hentry := chowdhury_insert hchart d i hi
        change M C d = _ at hentry
        rw [hentry]
        change w (insert i S) / rowFactor x y s C e *
          (rowFactor x y s C e * colFactor s t d * f.eval (t i)) = _
        field_simp [rowFactor_ne_zero hparam hs C e]
    _ = 0 := by rw [← mul_sum, hzero, mul_zero]

theorem affine_unit_not_mem {t : Fin m → F} (ht : Function.Injective t)
    (C₀ : Row m b) (w : Finset (Fin m) → F) (hw : w C₀.val ≠ 0)
    (hmom : ∀ (j : Fin (e+1)) (S : Finset (Fin m)), S.card + 1 = b →
      ∑ i ∈ univ \ S, t i ^ j.val * w (insert i S) = 0) :
    Pi.single C₀ 1 ∉ Set.range (chowdhury (rectVandermonde t 1 (b+1)) e).mulVec :=
  chart_unit_not_mem (s := fun _ ↦ 1) (t := t)
    (fun ⦃i j⦄ hij ↦ by simpa using sub_ne_zero.mpr (ht.ne hij.symm))
    (fun _ ↦ one_ne_zero) (fun _ _ ↦ by simp) C₀ w hw hmom

private theorem moment_obstruction {p : ℕ} [Fact p.Prime] [CharP F p]
    {t : Fin m → F} (ht : Function.Injective t) (hb : 1 ≤ b) (hbm : b ≤ m)
    (hgap : b + e + min (b-1) ((e+1)*(p-2)) < m) :
    ∃ w : Finset (Fin m) → F, (∃ C, C.card = b ∧ w C ≠ 0) ∧
      ∀ (j : Fin (e+1)) (S : Finset (Fin m)), S.card + 1 = b →
        ∑ i ∈ univ \ S, t i ^ j.val * w (insert i S) = 0 := by
  classical
  by_cases hlen : 2*b+e ≤ m
  · obtain ⟨C, _, hC⟩ := exists_subset_card_eq (s := (univ : Finset (Fin m)))
      (n := b) (by simpa using hbm)
    refine ⟨interpolationWeight t, ⟨C, hC, interpolationWeight_ne_zero ht C⟩, ?_⟩
    intro j S hS
    have hj := j.isLt
    have hdeg : ((X : F[X]) ^ j.val).natDegree + 2 * S.card + 2 ≤ m := by
      rw [natDegree_X_pow]
      omega
    change ∑ i ∈ Sᶜ, t i ^ j.val * interpolationWeight t (insert i S) = 0
    simpa only [eval_pow, eval_X, mul_comm] using interpolationWeight_annihilates ht S (X ^ j.val) hdeg
  · apply frobenius_left_kernel (p := p) (fun j i ↦ t i ^ j.val) hbm
    have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
    have heq : (e+1)*(p-1) = (e+1)*(p-2) + (e+1) := by
      rw [show p-1 = (p-2)+1 by omega, Nat.mul_add, Nat.mul_one]
    omega

theorem chart_missing_unit {p : ℕ} [Fact p.Prime] [CharP F p]
    {x y s t : Fin m → F} (hparam : DistinctParameters x y) (hs : ∀ i, s i ≠ 0)
    (hchart : ∀ i j, x i*y j - x j*y i = s i*s j*(t i-t j))
    (ht : Function.Injective t) (hb : 1 ≤ b) (hbm : b ≤ m)
    (hgap : b+e+min (b-1) ((e+1)*(p-2)) < m) :
    ∃ C : Row m b, Pi.single C 1 ∉ Set.range (chowdhury (rectVandermonde x y (b+1)) e).mulVec := by
  obtain ⟨w, ⟨C, hC, hw⟩, h⟩ := moment_obstruction ht hb hbm hgap
  exact ⟨⟨C,hC⟩, chart_unit_not_mem hparam hs hchart ⟨C,hC⟩ w hw h⟩

/-- Above the upper endpoint there is a single arc over a finite extension on which
every standard coordinate vector fails the column-space test. -/
theorem exists_finite_arc_no_unit (p m b e : ℕ) [Fact p.Prime] (hb : 1 ≤ b) (hbm : b+1 ≤ m)
    (hgap : b+e+min (b-1) ((e+1)*(p-2)) < m) :
    ∃ L : IntermediateField (ZMod p) (AlgebraicClosure (ZMod p)), Finite L ∧
      ∃ t : Fin m → L, Function.Injective t ∧ IsArc (rectVandermonde t 1 (b+1)) ∧
        ∀ C : Row m b, Pi.single C 1 ∉ Set.range (chowdhury (rectVandermonde t 1 (b+1)) e).mulVec := by
  obtain ⟨L, hL, t, ht, h⟩ := exists_finite_obstruction_of_generic p m b e
    (moment_obstruction (genericNodes_injective p m) hb (by omega) hgap)
  refine ⟨L, hL, t, ht, normalRationalCurve_isArc hbm (fun ⦃i j⦄ hij ↦ ?_), fun C ↦ ?_⟩
  · simpa using sub_ne_zero.mpr (ht.ne hij.symm)
  · obtain ⟨w, hw, hk⟩ := h C.val C.property
    exact affine_unit_not_mem ht C w hw hk

end TruthMines.Results.ChowdhuryArcMatrixRankSeparation
