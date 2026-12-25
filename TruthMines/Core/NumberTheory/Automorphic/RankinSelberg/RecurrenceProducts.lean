/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Algebra.LinearRecurrence
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.RingTheory.Finiteness.Subalgebra
public import TruthMines.Core.LinearAlgebra.PolynomialIntertwining

/-!
# A uniform recurrence for products of sequences

Applied in each simple-root and central direction of the paired
Whittaker series, the polynomial here depends only on the initial
two recurrence laws, not on their solutions.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.RankinSelberg

open TruthMines.Core.LinearAlgebra

variable (k : Type*) [Field k]

/-- Translation by one in the usual sequence algebra. -/
def sequenceShiftAlg : (ℕ → k) →ₐ[k] (ℕ → k) where
  toFun f n := f (n + 1)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

variable {k}

/-- Forward shift preserves the Mathlib solution space of a recurrence. -/
theorem sequenceShift_mem_solutionSpace (E : LinearRecurrence k) {u : ℕ → k}
    (hu : u ∈ E.solSpace) : sequenceShiftAlg k u ∈ E.solSpace := by
  intro n
  change u (n + E.order + 1) = ∑ i : Fin E.order, E.coeffs i * u (n + i.val + 1)
  simpa only [Nat.add_right_comm] using hu (n + 1)

/-- A single monic shift polynomial annihilates every pointwise product
of solutions of the given two recurrence laws. -/
theorem exists_monic_for_pointwise_product (E F : LinearRecurrence k) :
    ∃ P : Polynomial k, P.Monic ∧
      ∀ (u v : ℕ → k), E.IsSolution u → F.IsSolution v →
        Polynomial.aeval (sequenceShiftAlg k).toLinearMap P (u * v) = 0 := by
  let S := E.solSpace * F.solSpace
  let T := (sequenceShiftAlg k).toLinearMap
  have hS : S ≤ S.comap T := by
    apply Submodule.mul_le.2
    intro u hu v hv
    change sequenceShiftAlg k (u * v) ∈ S
    rw [map_mul]
    exact Submodule.mul_mem_mul (sequenceShift_mem_solutionSpace E hu)
      (sequenceShift_mem_solutionSpace F hv)
  let _ : Module.Finite k ↥S := Module.Finite.iff_fg.2
    ((Module.Finite.iff_fg.1 (Module.Finite.of_basis E.basis)).mul
      (Module.Finite.iff_fg.1 (Module.Finite.of_basis F.basis)))
  let T' : Module.End k ↥S := (T ∘ₗ S.subtype).codRestrict S fun x => hS x.property
  refine ⟨T'.charpoly, T'.charpoly_monic, fun u v hu hv => ?_⟩
  let x : ↥S := ⟨u * v, Submodule.mul_mem_mul hu hv⟩
  have h := map_aeval_apply_of_intertwines T' T S.subtype (fun _ => rfl) T'.charpoly x
  rw [LinearMap.aeval_self_charpoly, LinearMap.zero_apply, map_zero] at h
  exact h.symm

end TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
