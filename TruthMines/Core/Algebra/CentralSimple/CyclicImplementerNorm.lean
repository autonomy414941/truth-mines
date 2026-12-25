/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Algebra.CentralSimple.CyclicFactorSet
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.Tactic.NoncommRing

/-!
# Power and norm identities for cyclic implementing units

For an actual field embedding and implementing unit, powers implement
the powers of the field automorphism. Changing the implementing
generator by a nonzero field coefficient changes the degree power
by its genuine field norm. This gives the precise norm equivalence
criterion for cyclic algebras.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace TruthMines.Core.Algebra.CentralSimple.CrossedProduct

universe u
variable {K L A : Type u} [Field K] [Field L] [Algebra K L]
  [Ring A] [Algebra K A]
variable (j : L →ₐ[K] A) (σ : Gal(L/K)) (w : A)
variable (ht : ∀ b : L, w*j b = j (σ b)*w)

include ht in
/-- A power of an implementing element implements the same power of
the actual Galois automorphism. -/
theorem implementing_pow_twists (m : ℕ) (b : L) :
    w^m * j b = j ((σ^m) b) * w^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ' w,pow_succ' σ,AlgEquiv.mul_apply]
    calc
      _ = w * (w^m * j b) := by simp only [mul_assoc]
      _ = w * (j ((σ^m) b) * w^m) := by rw [ih]
      _ = _ := by rw [← mul_assoc,ht,mul_assoc]

include ht in
/-- The precise noncommutative power formula for a changed
implementing generator. -/
theorem implementing_mul_pow (b : L) (m : ℕ) :
    (j b*w)^m = j (∏ i ∈ Finset.range m, (σ^i) b) * w^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ,ih,Finset.prod_range_succ,map_mul,pow_succ]
    calc
      _ = j (∏ i ∈ Finset.range m, (σ^i) b) * (w^m * j b) * w := by noncomm_ring
      _ = _ := by rw [implementing_pow_twists j σ w ht m b]; noncomm_ring

section Finite
variable [FiniteDimensional K L] [IsGalois K L]
local instance cyclicImplementerNormLocal1 : Fintype Gal(L/K) := Fintype.ofFinite _
local instance cyclicImplementerNormLocal2 : DecidableEq Gal(L/K) := Classical.decEq _
variable (hσ : ∀ g : Gal(L/K), g ∈ Subgroup.zpowers σ)

include hσ in
/-- The product along all actual generator powers is the genuine
determinant norm of the finite cyclic field extension. -/
theorem cyclicNormProduct (b : L) :
    (∏ i ∈ Finset.range (orderOf σ), (σ^i) b) = algebraMap K L (Algebra.norm K b) := by
  let : Fintype Gal(L/K) := AlgEquiv.fintype K L
  rw [Algebra.norm_eq_prod_automorphisms,← Fin.prod_univ_eq_prod_range]
  exact Fintype.prod_equiv (cyclicPowerEquiv σ hσ)
    (fun i : Fin (orderOf σ) => (σ^(i:ℕ)) b) (fun g : Gal(L/K) => g b) (fun i => rfl)

include ht hσ in
/-- Replacing the implementing generator by a field multiple changes
its degree power by the genuine field norm. -/
theorem implementing_mul_pow_order (b : L) :
    (j b*w)^(orderOf σ) = j (algebraMap K L (Algebra.norm K b)) * w^(orderOf σ) := by
  rw [implementing_mul_pow j σ w ht,cyclicNormProduct σ hσ]

/-- The actual field norm on units. -/
abbrev normUnitHom (K L : Type u) [Field K] [Field L] [Algebra K L] :
    Lˣ →* Kˣ := Units.map (Algebra.norm K)

end Finite

section Family
variable [FiniteDimensional K L]
local instance cyclicImplementerNormLocal3 : Fintype Gal(L/K) := Fintype.ofFinite _
local instance cyclicImplementerNormLocal4 : DecidableEq Gal(L/K) := Classical.decEq _
variable (hσ : ∀ g : Gal(L/K), g ∈ Subgroup.zpowers σ)
variable (v : Aˣ)

/-- The implementing family obtained from the actual powers of
the specified single implementing unit. -/
def cyclicImplementingFamily (g : Gal(L/K)) : Aˣ := v ^ cyclicExponent σ hσ g

theorem cyclicImplementingFamily_twists
    (hv : ∀ b : L, (v:A)*j b = j (σ b)*(v:A)) (g : Gal(L/K)) (b : L) :
    (cyclicImplementingFamily σ hσ v g : A) * j b =
      j (g b) * (cyclicImplementingFamily σ hσ v g : A) := by
  change ((v:A)^cyclicExponent σ hσ g) * j b = j (g b) * ((v:A)^cyclicExponent σ hσ g)
  rw [implementing_pow_twists j σ (v:A) hv,cyclicExponent_pow]

theorem cyclicImplementingFamily_mul (a : Kˣ)
    (hv : (v:A)^(orderOf σ) = j (algebraMap K L (a:K))) (g h : Gal(L/K)) :
    (cyclicImplementingFamily σ hσ v g : A) * (cyclicImplementingFamily σ hσ v h : A) =
      j (factor (cyclicFactorSet σ hσ a) g h) * (cyclicImplementingFamily σ hσ v (g*h) : A) := by
  change (v:A)^cyclicExponent σ hσ g * (v:A)^cyclicExponent σ hσ h =
    j (factor (cyclicFactorSet σ hσ a) g h) * (v:A)^cyclicExponent σ hσ (g*h)
  rw [← pow_add,← cyclicCarry_add σ hσ g h,pow_add,pow_mul,hv,← map_pow,cyclicFactorSet_factor]

end Family

end TruthMines.Core.Algebra.CentralSimple.CrossedProduct
