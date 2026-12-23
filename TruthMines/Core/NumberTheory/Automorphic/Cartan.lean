module

public import TruthMines.Core.NumberTheory.Automorphic.LocalGL
public import TruthMines.Core.LinearAlgebra.GeneralLinear.Bruhat
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Cartan decomposition for GL(n) over a valuation subring

Every invertible matrix over a field with a valuation subring `O` is a product
`k₁ * diag(d) * k₂` with `k₁, k₂` integral and diagonal entries ordered so
that `d j / d i ∈ O` for `i ≤ j` (the dominant ordering). For a local field
with uniformizer `ϖ` this says each double coset of `GL_n(O)` has a diagonal
representative `diag(ϖ ^ a₀, …, ϖ ^ aₙ₋₁)` with `a₀ ≤ … ≤ aₙ₋₁` up to integral
units on the diagonal (increasing in valuation exponents, i.e., antidominant as
a cocharacter for the upper-triangular `upperBorel`, opposite to the decreasing
convention of Ludwig–Merten); see Satake, *Theory of spherical functions on
reductive algebraic groups over p-adic fields*, §8. The proof instantiates the
shared elimination framework of
`TruthMines.Core.LinearAlgebra.GeneralLinear.Bruhat` with the valuation as
pivot weight and then orders the resulting diagonal by valuation. Uniqueness
of the dominant diagonal is not asserted here.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.NumberTheory.Automorphic

open Matrix
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.LinearAlgebra.GeneralLinear.Elimination

variable {F : Type*} [Field F] {n : ℕ} (O : ValuationSubring F)

/-- **Cartan decomposition** for `GL_n` over a valuation subring, with the
diagonal representative in dominant order: `d j / d i ∈ O` for `i ≤ j`. -/
theorem cartanDecomposition (g : GeneralLinearGroup (Fin n) F) :
    ∃ k₁ k₂ : GeneralLinearGroup (Fin n) O, ∃ d : Fin n → Fˣ,
      (∀ i j : Fin n, i ≤ j → (d j : F) / (d i : F) ∈ O) ∧
        g = GeneralLinearGroup.map O.toSubring.subtype k₁ * Gn.diag d *
          GeneralLinearGroup.map O.toSubring.subtype k₂ := by
  obtain ⟨x, hx, y, hy, a, w, hg⟩ := (pivotable_valuation O).decomp g
  set a₁ := a ∘ w with ha₁
  set σ := Tuple.sort (fun i => OrderDual.toDual (O.valuation (a₁ i : F))) with hσ
  set d := a₁ ∘ σ with hd
  have hsort : ∀ i j : Fin n, i ≤ j →
      O.valuation (d j : F) ≤ O.valuation (d i : F) := fun i j hij =>
    Tuple.monotone_sort (fun i => OrderDual.toDual (O.valuation (a₁ i : F))) hij
  have hconj : Gn.perm F σ.symm * Gn.diag a₁ * (Gn.perm F σ.symm)⁻¹ = Gn.diag d := by
    rw [Gn.perm_mul_diag_mul_perm_inv]
    simp [hd]
  have hdiag : Gn.diag a₁ =
      (Gn.perm F σ.symm)⁻¹ * Gn.diag d * Gn.perm F σ.symm := by
    calc Gn.diag a₁
        = (Gn.perm F σ.symm)⁻¹ *
            (Gn.perm F σ.symm * Gn.diag a₁ * (Gn.perm F σ.symm)⁻¹) *
            Gn.perm F σ.symm := by group
      _ = (Gn.perm F σ.symm)⁻¹ * Gn.diag d * Gn.perm F σ.symm := by rw [hconj]
  have hx' : x * Gn.perm F w * (Gn.perm F σ.symm)⁻¹ ∈ (Gn.map O.subtype).range :=
    (Gn.map O.subtype).range.mul_mem
      ((Gn.map O.subtype).range.mul_mem hx (Gn.perm_mem_range_map O.subtype w))
      ((Gn.map O.subtype).range.inv_mem (Gn.perm_mem_range_map O.subtype σ.symm))
  have hy' : Gn.perm F σ.symm * y ∈ (Gn.map O.subtype).range :=
    (Gn.map O.subtype).range.mul_mem (Gn.perm_mem_range_map O.subtype σ.symm) hy
  have hg' : g = (x * Gn.perm F w * (Gn.perm F σ.symm)⁻¹) * Gn.diag d *
      (Gn.perm F σ.symm * y) := by
    rw [hg, mul_assoc x (Gn.diag a) (Gn.perm F w), Gn.diag_mul_perm, ← ha₁, hdiag]
    simp only [mul_assoc]
  obtain ⟨k₁, hk₁⟩ := hx'
  obtain ⟨k₂, hk₂⟩ := hy'
  refine ⟨k₁, k₂, d, fun i j hij =>
    div_mem_of_valuation_le O (Units.ne_zero _) (hsort i j hij), ?_⟩
  rw [hg', ← hk₁, ← hk₂]
  rfl

open NumberField
open TruthMines.Core.NumberTheory.Arith

/-- Cartan decomposition at a finite place of a number field, with the same
integer subgroup as in the adelic evaluation interface and a dominantly ordered
diagonal representative for the valuation of the local integer ring.
Here `Local.integers (Place.fin v).Completion` is definitionally the same
subring as `(Place.fin v).subring` used in `finitePlaceIntegralSubgroup`. -/
theorem finitePlace_cartan {K : Type*} [Field K] [NumberField K] (n : ℕ)
    (v : FinPlace K) (g : FinitePlaceGL n v) :
    ∃ k₁ ∈ finitePlaceIntegralSubgroup n v, ∃ k₂ ∈ finitePlaceIntegralSubgroup n v,
      ∃ d : Fin n → (Place.fin v).Completionˣ,
        (∀ i j : Fin n, i ≤ j →
          (d j : (Place.fin v).Completion) / (d i : (Place.fin v).Completion) ∈
            Local.integers (Place.fin v).Completion) ∧
          g = k₁ * Gn.diag d * k₂ := by
  let O := Local.integers (Place.fin v).Completion
  obtain ⟨k₁, k₂, d, hd, hg⟩ := cartanDecomposition O g
  exact ⟨GeneralLinearGroup.map O.toSubring.subtype k₁, ⟨k₁, rfl⟩,
    GeneralLinearGroup.map O.toSubring.subtype k₂, ⟨k₂, rfl⟩, d, hd, hg⟩

end TruthMines.Core.NumberTheory.Automorphic
