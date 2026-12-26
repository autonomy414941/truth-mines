/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.FieldTheory.RationalFunction.ConstantGalois
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Algebra.Group.Equiv.TypeTags

/-!
# Finite divisors of rational functions

Over an algebraically closed field the nonzero rational functions are
the direct product of the constant units and the free abelian group of
finite divisors. The splitting takes a point to its actual monic linear
factor. We use the canonical coprime numerator and monic denominator
of Mathlib's rational function.
-/

@[expose] public noncomputable section

open Polynomial
open scoped RatFunc
namespace TruthMines.Core.FieldTheory.RationalFunction

universe u
variable {K : Type u} [Field K]

/-- The order at the finite point a, with zeros positive. -/
def orderAt (a : K) (x : (RatFunc K)ˣ) : ℤ :=
  (rootMultiplicity a (x.val.num) : ℤ) - rootMultiplicity a (x.val.denom)

@[simp] theorem orderAt_one (a : K) : orderAt a (1 : (RatFunc K)ˣ) = 0 := by
  simp only [orderAt, Units.val_one, RatFunc.num_one, RatFunc.denom_one, sub_self]

theorem orderAt_mul (a : K) (x y : (RatFunc K)ˣ) :
    orderAt a (x * y) = orderAt a x + orderAt a y := by
  have h := congrArg (rootMultiplicity a) (RatFunc.num_denom_mul x.val y.val)
  have hx := RatFunc.num_ne_zero x.ne_zero
  have hy := RatFunc.num_ne_zero y.ne_zero
  have hz := RatFunc.num_ne_zero (mul_ne_zero x.ne_zero y.ne_zero)
  have dx := RatFunc.denom_ne_zero x.val
  have dy := RatFunc.denom_ne_zero y.val
  have dz := RatFunc.denom_ne_zero (x.val * y.val)
  rw [rootMultiplicity_mul (mul_ne_zero hz (mul_ne_zero dx dy)),
    rootMultiplicity_mul (mul_ne_zero dx dy),
    rootMultiplicity_mul (mul_ne_zero (mul_ne_zero hx hy) dz),
    rootMultiplicity_mul (mul_ne_zero hx hy)] at h
  simp only [orderAt, Units.val_mul]
  omega

/-- The finite divisor of a rational function, with finite support
coming from the actual numerator and denominator roots. -/
def finiteDivisor (x : (RatFunc K)ˣ) : K →₀ ℤ := by
  classical
  refine Finsupp.onFinset (x.val.num.roots.toFinset ∪ x.val.denom.roots.toFinset)
    (fun a => orderAt a x) ?_
  intro a ha
  by_contra hn
  simp only [Finset.mem_union, Multiset.mem_toFinset, not_or] at hn
  apply ha
  rw [orderAt, ← count_roots, ← count_roots, Multiset.count_eq_zero_of_notMem hn.1,
    Multiset.count_eq_zero_of_notMem hn.2]
  simp

@[simp] theorem finiteDivisor_apply (x : (RatFunc K)ˣ) (a : K) :
    finiteDivisor x a = orderAt a x := rfl

@[simp] theorem finiteDivisor_mul (x y : (RatFunc K)ˣ) :
    finiteDivisor (x * y) = finiteDivisor x + finiteDivisor y := by
  ext a
  exact orderAt_mul a x y

@[simp] theorem finiteDivisor_one : finiteDivisor (1 : (RatFunc K)ˣ) = 0 := by
  ext a
  exact orderAt_one a

/-- The leading coefficient after writing the denominator monic. -/
def leadingUnit (x : (RatFunc K)ˣ) : Kˣ :=
  Units.mk0 x.val.num.leadingCoeff
    (leadingCoeff_ne_zero.mpr (RatFunc.num_ne_zero x.ne_zero))

@[simp] theorem leadingUnit_mul (x y : (RatFunc K)ˣ) :
    leadingUnit (x * y) = leadingUnit x * leadingUnit y := by
  apply Units.ext
  have h := congrArg leadingCoeff (RatFunc.num_denom_mul x.val y.val)
  simp only [leadingCoeff_mul, (RatFunc.monic_denom _).leadingCoeff, mul_one] at h
  exact h

@[simp] theorem leadingUnit_one : leadingUnit (1 : (RatFunc K)ˣ) = 1 := by
  apply Units.ext
  simp [leadingUnit, RatFunc.num_one]

/-- The actual coefficient-and-divisor homomorphism. -/
def divisorHom : (RatFunc K)ˣ →* Kˣ × Multiplicative (K →₀ ℤ) where
  toFun x := (leadingUnit x, Multiplicative.ofAdd (finiteDivisor x))
  map_one' := by ext <;> simp
  map_mul' x y := by
    exact Prod.ext (leadingUnit_mul x y) (congrArg Multiplicative.ofAdd (finiteDivisor_mul x y))

/-- Embed constant units by the actual constant-field map. -/
def constantUnit (x : Kˣ) : (RatFunc K)ˣ := Units.map (algebraMap K (RatFunc K)) x

/-- The unit represented by the monic linear polynomial X-a. -/
def linearUnit (a : K) : (RatFunc K)ˣ :=
  Units.mk0 (algebraMap K[X] (RatFunc K) (X - C a))
    (RatFunc.algebraMap_ne_zero (X_sub_C_ne_zero a))

@[simp] theorem divisorHom_constant (x : Kˣ) : divisorHom (constantUnit x) = (x,1) := by
  have h : (constantUnit x).val = algebraMap K[X] (RatFunc K) (C x.val) := by
    rw [Polynomial.C_eq_algebraMap, ← IsScalarTower.algebraMap_apply]
    rfl
  apply Prod.ext
  · apply Units.ext
    simp [divisorHom, leadingUnit,h]
  · apply Multiplicative.toAdd.injective
    change finiteDivisor (constantUnit x) = 0
    ext a
    rw [finiteDivisor_apply, orderAt, h, RatFunc.num_algebraMap, RatFunc.denom_algebraMap]
    rw [← C_1, rootMultiplicity_C, rootMultiplicity_C]
    rfl

@[simp] theorem divisorHom_linear (a : K) :
    divisorHom (linearUnit a) = (1,Multiplicative.ofAdd (Finsupp.single a 1)) := by
  classical
  have h : (linearUnit a).val = algebraMap K[X] (RatFunc K) (X - C a) := rfl
  apply Prod.ext
  · apply Units.ext
    change (leadingUnit (linearUnit a)).val = 1
    change (linearUnit a).val.num.leadingCoeff = 1
    rw [h, RatFunc.num_algebraMap]
    exact (monic_X_sub_C a).leadingCoeff
  · apply Multiplicative.toAdd.injective
    change finiteDivisor (linearUnit a) = Finsupp.single a 1
    ext b
    rw [finiteDivisor_apply, orderAt, h, RatFunc.num_algebraMap, RatFunc.denom_algebraMap]
    rw [show rootMultiplicity b (1 : K[X]) = 0 by rw [← C_1, rootMultiplicity_C]]
    simp [rootMultiplicity_X_sub_C, Finsupp.single_apply, eq_comm]

theorem divisorHom_surjective : Function.Surjective (divisorHom (K := K)) := by
  have he (d : K →₀ ℤ) : ∃ x : (RatFunc K)ˣ, divisorHom x = (1, Multiplicative.ofAdd d) := by
    classical
    induction d using Finsupp.induction with
    | zero => exact ⟨1, by rw [map_one]; rfl⟩
    | single_add a n d ha hn ih =>
      obtain ⟨x,hx⟩ := ih
      refine ⟨linearUnit a ^ n * x, ?_⟩
      rw [map_mul, map_zpow, divisorHom_linear, hx]
      apply Prod.ext
      · simp
      · apply Multiplicative.toAdd.injective
        change n • Finsupp.single a 1 + d = Finsupp.single a n + d
        rw [Finsupp.smul_single, zsmul_eq_mul, mul_one]
        rfl
  rintro ⟨c,d⟩
  obtain ⟨x,hx⟩ := he (Multiplicative.toAdd d)
  exact ⟨constantUnit c * x, by rw [map_mul, divisorHom_constant, hx]; simp⟩

theorem divisorHom_injective [IsAlgClosed K] : Function.Injective (divisorHom (K := K)) := by
  apply (injective_iff_map_eq_one divisorHom).mpr
  intro x hx
  have hc : x.val.num.leadingCoeff = 1 := by
    exact congrArg (fun p : Kˣ × Multiplicative (K →₀ ℤ) => p.1.val) hx
  have hd : finiteDivisor x = 0 :=
    congrArg (fun p : Kˣ × Multiplicative (K →₀ ℤ) => Multiplicative.toAdd p.2) hx
  have hroots : x.val.num.roots = x.val.denom.roots := by
    classical
    apply Multiset.ext.mpr
    intro a
    have hh : orderAt a x = 0 := by simpa using DFunLike.congr_fun hd a
    simp only [orderAt] at hh
    rw [count_roots, count_roots]
    omega
  have hpoly : x.val.num = x.val.denom := by
    rw [(IsAlgClosed.splits x.val.num).eq_prod_roots,
      (IsAlgClosed.splits x.val.denom).eq_prod_roots, hc,
      (RatFunc.monic_denom _).leadingCoeff, hroots]
  apply Units.ext
  change x.val = 1
  rw [← RatFunc.num_div_denom x.val, hpoly, div_self (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero x.val))]

/-- The nonzero rational functions over algebraically closed constants
are the actual constant units times the free abelian group of finite
divisors. -/
def divisorEquiv [IsAlgClosed K] : (RatFunc K)ˣ ≃* Kˣ × Multiplicative (K →₀ ℤ) :=
  MulEquiv.ofBijective divisorHom ⟨divisorHom_injective, divisorHom_surjective⟩

end TruthMines.Core.FieldTheory.RationalFunction
