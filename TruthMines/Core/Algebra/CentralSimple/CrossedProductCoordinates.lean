/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
public import Mathlib.LinearAlgebra.Matrix.StdBasis
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Crossed-product multiplication in the regular matrix representation

Use the actual unit-valued group cohomology cocycles of a finite Galois
extension. The matrices below are left multiplication in the right
field basis indexed by the Galois group. Cocycle values need not be
normalized, so the identity basis vector is rescaled appropriately.
-/

@[expose] public noncomputable section

open scoped BigOperators
open CategoryTheory Rep groupCohomology

namespace TruthMines.Core.Algebra.CentralSimple.CrossedProduct

universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L]

/-- The native unit representation, with its integer scalars lifted to
match the universe of the Galois group in group cohomology. -/
def factorRep (K L : Type u) [Field K] [Field L] [Algebra K L] :
    Rep (ULift.{u} ℤ) (Gal(L/K)) :=
  Rep.of (X := Additive Lˣ) {
    toFun g := {
      toFun := (Rep.ofAlgebraAutOnUnits K L).ρ g
      map_add' := (Rep.ofAlgebraAutOnUnits K L).ρ g |>.map_add
      map_smul' r a := ((Rep.ofAlgebraAutOnUnits K L).ρ g).map_smul r.down a }
    map_one' := by
      apply LinearMap.ext
      intro a
      exact congrArg (fun f : Module.End ℤ (Additive Lˣ) => f a)
        ((Rep.ofAlgebraAutOnUnits K L).ρ.map_one)
    map_mul' g h := by
      apply LinearMap.ext
      intro a
      exact congrArg (fun f : Module.End ℤ (Additive Lˣ) => f a)
        ((Rep.ofAlgebraAutOnUnits K L).ρ.map_mul g h) }

/-- The native inhomogeneous 2-cocycles with coefficients in the
Galois representation on multiplicative field units. -/
abbrev FactorSet (K L : Type u) [Field K] [Field L] [Algebra K L] : Type u :=
  ↥(cocycles₂ (factorRep K L))

/-- The value of a native factor set as a field element. -/
def factor (z : FactorSet K L) (g h : Gal(L/K)) : L := (z (g,h)).toMul.val

@[simp] theorem factor_ne_zero (z : FactorSet K L) (g h : Gal(L/K)) :
    factor z g h ≠ 0 := Units.ne_zero _

theorem factor_mul (z : FactorSet K L) (g h j : Gal(L/K)) :
    factor z g h * factor z (g*h) j = g (factor z h j) * factor z g (h*j) := by
  have hh := (mem_cocycles₂_iff _).1 z.2 g h j
  have hm := congrArg (fun x : Additive Lˣ => x.toMul.val) hh
  change factor z (g*h) j * factor z g h = g (factor z h j) * factor z g (h*j) at hm
  simpa only [mul_comm (factor z (g*h) j) (factor z g h)] using hm

theorem factor_one_left (z : FactorSet K L) (g : Gal(L/K)) :
    factor z 1 g = factor z 1 1 :=
  congrArg (fun x : Additive Lˣ => x.toMul.val) (cocycles₂_map_one_fst z g)

theorem factor_one_right (z : FactorSet K L) (g : Gal(L/K)) :
    factor z g 1 = g (factor z 1 1) :=
  congrArg (fun x : Additive Lˣ => x.toMul.val) (cocycles₂_map_one_snd z g)


/-- Coordinates of left multiplication by the formal sum of the
basis elements with given coefficients on the left. -/
def matrixOf (z : FactorSet K L) : (Gal(L/K) → L) →ₗ[K] Matrix (Gal(L/K)) (Gal(L/K)) L where
  toFun x i j := i⁻¹ (x (i*j⁻¹) * factor z (i*j⁻¹) j)
  map_add' x y := by
    ext i j
    change i⁻¹ ((x (i*j⁻¹) + y (i*j⁻¹)) * _) = _
    rw [add_mul,map_add]
    rfl
  map_smul' a x := by
    ext i j
    simp only [Pi.smul_apply, RingHom.id_apply, Algebra.smul_def]
    rw [mul_assoc,map_mul,AlgEquiv.commutes]
    change _ = a • i⁻¹ (x (i*j⁻¹) * factor z (i*j⁻¹) j)
    rw [Algebra.smul_def]

@[simp] theorem matrixOf_apply (z : FactorSet K L) (x : Gal(L/K) → L) (i j : Gal(L/K)) :
    matrixOf z x i j = i⁻¹ (x (i*j⁻¹) * factor z (i*j⁻¹) j) := rfl

/-- The regular matrix representation is faithful: column 1
recovers every coefficient. -/
theorem matrixOf_injective (z : FactorSet K L) : Function.Injective (matrixOf z) := by
  intro x y h
  funext i
  have h' := congrArg (fun m : Matrix (Gal(L/K)) (Gal(L/K)) L => m i 1) h
  simp only [matrixOf_apply,inv_one,mul_one] at h'
  have h'' := (i⁻¹).injective h'
  exact mul_right_cancel₀ (factor_ne_zero z i 1) h''

local instance : DecidableEq Gal(L/K) := Classical.decEq _

/-- Regular matrix of the single homogeneous term a u_g. -/
def monoMatrix (z : FactorSet K L) (g : Gal(L/K)) (a : L) :
    Matrix (Gal(L/K)) (Gal(L/K)) L := matrixOf z (Pi.single g a)

@[simp] theorem monoMatrix_apply (z : FactorSet K L) (g : Gal(L/K)) (a : L)
    (i j : Gal(L/K)) : monoMatrix z g a i j =
      if i = g*j then i⁻¹ (a * factor z g j) else 0 := by
  rw [monoMatrix,matrixOf_apply]
  by_cases h : i = g*j
  · subst i
    simp
  · have h' : i*j⁻¹ ≠ g := by
      intro hh
      apply h
      rw [← hh]
      simp
    simp [h,h',Pi.single_eq_of_ne]

variable [FiniteDimensional K L]
local instance : Fintype Gal(L/K) := Fintype.ofFinite _

/-- The defining multiplication table of the crossed product. -/
theorem monoMatrix_mul (z : FactorSet K L) (g h : Gal(L/K)) (a b : L) :
    monoMatrix z g a * monoMatrix z h b =
      monoMatrix z (g*h) (a * g b * factor z g h) := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (h*j)]
  · rw [monoMatrix_apply, monoMatrix_apply, ite_eq_left rfl, monoMatrix_apply]
    by_cases hi : i = (g*h)*j
    · subst i
      rw [ite_eq_left (by simp [mul_assoc]),ite_eq_left rfl]
      let k := h*j
      let t := (g*h)*j
      change t⁻¹ (a * factor z g k) * k⁻¹ (b * factor z h j) =
        t⁻¹ (a * g b * factor z g h * factor z (g*h) j)
      apply t.injective
      rw [map_mul,← AlgEquiv.mul_apply,← AlgEquiv.mul_apply,← AlgEquiv.mul_apply]
      simp only [mul_inv_cancel,AlgEquiv.one_apply]
      have htk : t*k⁻¹ = g := by dsimp [t,k]; group
      rw [htk]
      change a * factor z g k * g (b * factor z h j) =
        a * g b * factor z g h * factor z (g*h) j
      rw [map_mul, mul_assoc (a * g b), factor_mul]
      dsimp [k]
      ring
    · have hi' : i ≠ g*(h*j) := by simpa [mul_assoc] using hi
      rw [ite_eq_right hi',ite_eq_right hi,zero_mul]
  · intro k hk hne
    rw [monoMatrix_apply z h b k j, ite_eq_right hne, mul_zero]
  · simp

end TruthMines.Core.Algebra.CentralSimple.CrossedProduct
