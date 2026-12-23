module

public import Mathlib.RingTheory.AdicCompletion.Basic

/-!
# Adic estimates for the simultaneous equations

All ideals here belong to the commutative parameter ring. The
cochains form a possibly noncommutative and infinitely generated
algebra over this ring.
-/

@[expose] public section
noncomputable section

namespace TruthMines.HodgeChernLifting

variable {A M N R : Type*} [CommRing A]
variable [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
variable [Ring R] [Algebra A R]

/-- Cochains with coefficients in I. -/
abbrev thick (M : Type*) [AddCommGroup M] [Module A M] (I : Ideal A) : Submodule A M :=
  I • (⊤ : Submodule A M)

variable {I J : Ideal A}

theorem thick_mono (h : I ≤ J) : thick M I ≤ thick M J :=
  Submodule.smul_mono h le_rfl

theorem thick_map (f : M →ₗ[A] N) {x : M} (hx : x ∈ thick M I) : f x ∈ thick N I := by
  refine Submodule.smul_induction_on hx (fun r hr y _ => ?_) (fun a b ha hb => ?_)
  · rw [map_smul]
    exact Submodule.smul_mem_smul hr Submodule.mem_top
  · rw [map_add]
    exact (thick N I).add_mem ha hb

theorem thick_coeff (f : M →ₗ[A] A) {x : M} (hx : x ∈ thick M I) : f x ∈ I := by
  have h := thick_map f hx
  rwa [thick, Ideal.smul_eq_mul, Ideal.mul_top] at h

theorem thick_gain (f : M →ₗ[A] N) (hf : ∀ y, f y ∈ thick N J)
    {x : M} (hx : x ∈ thick M I) : f x ∈ thick N (I*J) := by
  rw [thick, Submodule.mul_smul]
  refine Submodule.smul_induction_on hx (fun r hr y _ => ?_) (fun a b ha hb => ?_)
  · rw [map_smul]
    exact Submodule.smul_mem_smul hr (hf y)
  · rw [map_add]
    exact Submodule.add_mem _ ha hb

theorem thick_mul {x y : R} (hx : x ∈ thick R I) (hy : y ∈ thick R J) :
    x * y ∈ thick R (I*J) := by
  refine thick_gain (LinearMap.mulRight A y) (fun z => ?_) hx
  exact thick_map (LinearMap.mulLeft A z) hy

@[simp] theorem thick_zero_pow (I : Ideal A) : thick M (I^0) = ⊤ := by
  rw [pow_zero, thick]
  exact top_unique (fun x _ => by
    simpa only [one_smul] using
      (Submodule.smul_mem_smul (show (1 : A) ∈ (1 : Ideal A) by simp)
        (show x ∈ (⊤ : Submodule A M) from Submodule.mem_top)))

end TruthMines.HodgeChernLifting
