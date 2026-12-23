module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# The fixed-vector span for cyclic semilinear descent

An additive semilinear map with a cyclic cocycle condition has a
spanning set of fixed vectors. The averaging argument tests all
scalar multiples before using Artin independence, so it does not
divide by the cycle length (even in residue characteristic).
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace TruthMines.Core.NumberTheory.Automorphic.Shintani

variable {k L V : Type*} [Field k] [Field L] [Algebra k L]
variable [AddCommGroup V] [Module L V]

/-- Fixed vectors span over the larger field when the scalar automorphism
has distinct powers through the given cycle and the semilinear action
satisfies the cycle relation. -/
theorem span_fixed_eq_top_of_cyclic_semilinear
    (σ : L ≃ₐ[k] L) (T : V →+ V) (d : ℕ) (hd : 0 < d)
    (hDistinct : Function.Injective (fun i : Fin d ↦ σ ^ i.val))
    (hT : ∀ (c : L) (v : V), T (c • v) = σ c • T v)
    (hTd : ∀ v : V, (T : V → V)^[d] v = v) :
    Submodule.span L {v : V | T v = v} = ⊤ := by
  classical
  let W := Submodule.span L {v : V | T v = v}
  let A : V → V := fun v ↦ ∑ i : Fin d, (T : V → V)^[i.val] v
  have hA (v : V) : T (A v) = A v := by
    dsimp only [A]
    rw [map_sum]
    simp_rw [← Function.iterate_succ_apply']
    have hL : (∑ i : Fin d, (T : V → V)^[i.val.succ] v) =
        ∑ i ∈ Finset.range d, (T : V → V)^[i.succ] v :=
      Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ (T : V → V)^[i.succ] v) d
    have hR : (∑ i : Fin d, (T : V → V)^[i.val] v) =
        ∑ i ∈ Finset.range d, (T : V → V)^[i] v :=
      Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ (T : V → V)^[i] v) d
    rw [hL, hR]
    apply add_right_cancel (b := v)
    calc
      (∑ i ∈ Finset.range d, (T : V → V)^[i + 1] v) + v =
          ∑ i ∈ Finset.range (d + 1), (T : V → V)^[i] v := by
        simp only [Finset.sum_range_succ', Function.iterate_zero_apply]
      _ = (∑ i ∈ Finset.range d, (T : V → V)^[i] v) + v := by
        rw [Finset.sum_range_succ, hTd]
  have hIt (i : ℕ) (c : L) (v : V) :
      (T : V → V)^[i] (c • v) = (σ ^ i) c • (T : V → V)^[i] v := by
    induction i with
    | zero => simp
    | succ i hi =>
      simp only [AlgEquiv.coe_pow, Function.iterate_succ_apply', hi, hT]
  let α : Fin d → (L →* L) := fun i ↦ (σ ^ i.val).toAlgHom.toMonoidHom
  have hα : Function.Injective α := by
    intro i j h
    apply hDistinct
    ext z
    exact DFunLike.congr_fun h z
  have hli : LinearIndependent L (fun i : Fin d ↦ (α i : L → L)) :=
    (linearIndependent_monoidHom L L).comp α hα
  change W = ⊤
  apply Submodule.dualAnnihilator_eq_bot_iff.mp
  rw [Submodule.eq_bot_iff]
  intro J hJ
  ext v
  have hz (c : L) : J (A (c • v)) = 0 :=
    (Submodule.mem_dualAnnihilator J).mp hJ _ (Submodule.subset_span (hA (c • v)))
  let C : Fin d → L := fun i ↦ J ((T : V → V)^[i.val] v)
  have hc : (∑ i : Fin d, C i • (α i : L → L)) = 0 := by
    funext c
    have hh := hz c
    simp only [A, map_sum, hIt, map_smul, smul_eq_mul] at hh
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, C]
    change (∑ i : Fin d, J ((T : V → V)^[i.val] v) * (σ ^ i.val) c) = 0
    simpa only [mul_comm] using hh
  have hZero := Fintype.linearIndependent_iff.mp hli C hc (⟨0, hd⟩ : Fin d)
  simpa only [C, Function.iterate_zero_apply, LinearMap.zero_apply] using hZero

/-- The corresponding span result for the actual generator of an
arbitrary finite-field extension, including cycle-length divisibility
by the characteristic. -/
theorem span_fixed_eq_top_of_finiteField_frobenius
    [Fintype k] [Finite L] (T : V →+ V)
    (hT : ∀ (c : L) (v : V), T (c • v) = FiniteField.frobeniusAlgEquivOfAlgebraic k L c • T v)
    (hTd : ∀ v : V, (T : V → V)^[Module.finrank k L] v = v) :
    Submodule.span L {v : V | T v = v} = ⊤ :=
  span_fixed_eq_top_of_cyclic_semilinear (FiniteField.frobeniusAlgEquivOfAlgebraic k L)
    T (Module.finrank k L) Module.finrank_pos
    (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow k L).injective hT hTd

end TruthMines.Core.NumberTheory.Automorphic.Shintani
