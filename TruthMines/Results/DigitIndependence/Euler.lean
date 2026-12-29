module

public import Mathlib.RingTheory.HahnSeries.Summable
public import Mathlib.FieldTheory.Differential.Basic
public import Mathlib.Basic.Real.Basic

/-!
# Euler differentiation of Hahn series with real exponents

The diagonal operator multiplies the coefficient of degree t by t.
It preserves the finite sums of monomials, and hence also the
fraction field of those sums.
-/

@[expose] public section
noncomputable section

namespace TruthMines.DigitIndependence.Series

open HahnSeries
open scoped Classical

variable {K : Type} [Field K] [Algebra ℝ K]

/-- The extension of T d/dT to Hahn series. -/
def euler : K⟦ℝ⟧ →ₗ[K] K⟦ℝ⟧ where
  toFun x := ⟨fun t => algebraMap ℝ K t * x.coeff t,
    x.isPWO_support.mono fun _ ht => right_ne_zero_of_mul ht⟩
  map_add' x y := by
    ext t
    simp only [coeff_add, mul_add]
  map_smul' c x := by
    ext t
    simp only [coeff_smul, RingHom.id_apply, smul_eq_mul]
    ring

theorem coeff_euler (x : K⟦ℝ⟧) (t : ℝ) :
    (euler x).coeff t = algebraMap ℝ K t * x.coeff t := rfl

theorem euler_support (x : K⟦ℝ⟧) : (euler x).support ⊆ x.support :=
  fun _ ht => right_ne_zero_of_mul ht

theorem euler_mul (x y : K⟦ℝ⟧) :
    euler (x*y) = euler x * y + x * euler y := by
  ext t
  rw [coeff_euler, coeff_mul, coeff_add, coeff_mul_left' x.isPWO_support (euler_support x),
    coeff_mul_right' y.isPWO_support (euler_support y), Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ij hij => ?_
  rw [coeff_euler, coeff_euler, ← (Finset.mem_antidiagonal.mp hij).2.2, map_add]
  ring

def eulerD : Derivation K K⟦ℝ⟧ K⟦ℝ⟧ :=
  Derivation.mk' euler fun x y => by rw [euler_mul, smul_eq_mul, smul_eq_mul, add_comm, mul_comm y]

scoped instance : Differential K⟦ℝ⟧ := ⟨eulerD.restrictScalars ℤ⟩

scoped instance [CharZero K] : CharZero K⟦ℝ⟧ where
  cast_injective m n h := by
    apply Nat.cast_injective (R := K)
    apply (algebraMap K K⟦ℝ⟧).injective
    rwa [map_natCast, map_natCast]

/-- Laurent polynomials with arbitrary real exponents. -/
def finiteSums (K : Type) [Field K] : Subalgebra K K⟦ℝ⟧ where
  carrier := {x | x.support.Finite}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' {x y} hx hy := (Set.Finite.union hx hy).subset (support_add_subset x y)
  mul_mem' {x y} hx hy := (Set.Finite.add hx hy).subset support_mul_subset
  algebraMap_mem' c := by
    rw [HahnSeries.algebraMap_apply]
    exact (Set.finite_singleton _).subset support_single_subset

theorem euler_finite {x : K⟦ℝ⟧} (hx : x ∈ finiteSums K) :
    euler x ∈ finiteSums K :=
  Set.Finite.subset hx (euler_support x)

end TruthMines.DigitIndependence.Series
