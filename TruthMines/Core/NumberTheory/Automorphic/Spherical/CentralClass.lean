/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Spherical.LocalModel

/-!
# The invertible central Cartan generator

The volume-one double-coset operator attached to a scalar translate is the
actual translation intertwiner, not an assumed invertible symbol.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Spherical

open CompactOpenHecke
open TruthMines.Core.NumberTheory.Arith TruthMines.Core.LinearAlgebra.GeneralLinear
open scoped BigOperators

noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

def constantCartanWeight (n : ℕ) (m : ℤ) : AscendingWeight n :=
  ⟨fun _ => m,fun _ _ _ => le_rfl⟩

private theorem constantDiagonal_mem_center (v : FinPlace K) (m : ℤ) :
    uniformizerDiagonal v (constantCartanWeight n m).val ∈
      Submonoid.center (FinitePlaceGL n v) := by
  rw [Submonoid.mem_center_iff]
  intro g
  apply Units.ext
  change g.val * (uniformizerDiagonal v (constantCartanWeight n m).val).val =
      (uniformizerDiagonal v (constantCartanWeight n m).val).val * g.val
  rw [uniformizerDiagonal_matrix]
  ext i j
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
  exact mul_comm _ _

private theorem constantDoubleCosetSupport (v : FinPlace K) (m : ℤ) :
    doubleCosetSupport (Hyperspecial n v) (uniformizerDiagonal v (constantCartanWeight n m).val) =
      {QuotientGroup.mk (uniformizerDiagonal v (constantCartanWeight n m).val)} := by
  let a := uniformizerDiagonal v (constantCartanWeight n m).val
  let H := Hyperspecial n v
  ext c
  change c ∈ doubleCosetSupport H a ↔ c ∈ ({QuotientGroup.mk a} : Set (FinitePlaceGL n v ⧸ H))
  rw [Set.mem_singleton_iff]
  constructor
  · rintro ⟨g,hg,rfl⟩
    obtain ⟨u,hu,w,hw,rfl⟩ := DoubleCoset.mem_doubleCoset.mp hg
    rw [Submonoid.mem_center_iff.mp (constantDiagonal_mem_center (n := n) v m) u,mul_assoc]
    symm
    apply QuotientGroup.eq.mpr
    change a⁻¹ * (a * (u * w)) ∈ H
    rw [inv_mul_cancel_left]
    exact H.mul_mem hu hw
  · rintro rfl
    exact ⟨a,DoubleCoset.mem_doubleCoset_self H H a,rfl⟩

private theorem cartanOperator_constant_eq (v : FinPlace K) (m : ℤ) :
    cartanOperator v (constantCartanWeight n m) =
      MulOpposite.op (Representation.IntertwiningMap.centralMul
        (cosetRepresentation ℂ (Hyperspecial n v))
        (uniformizerDiagonal v (constantCartanWeight n m).val)
        (constantDiagonal_mem_center (n := n) v m)) := by
  classical
  let H := Hyperspecial n v
  let a := uniformizerDiagonal v (constantCartanWeight n m).val
  let hF := sphericalCosetSupport_finite v a
  have hs : hF.toFinset = {QuotientGroup.mk a} := by
    ext c
    simp only [Set.Finite.mem_toFinset,Finset.mem_singleton]
    change c ∈ doubleCosetSupport H a ↔ _
    rw [constantDoubleCosetSupport,Set.mem_singleton_iff]
  apply symbol_injective H
  apply Subtype.ext
  change (evaluateIntertwiner H (cosetRepresentation ℂ H)
    (orbitIntertwiner H (cosetRepresentation ℂ H)
      (doubleCosetOperator H a hF (cosetRepresentation ℂ H)
        ⟨cyclicDelta ℂ H,cyclicDelta_invariant H⟩))).val =
          cosetRepresentation ℂ H a (cyclicDelta ℂ H)
  rw [evaluate_orbit]
  calc
    _ = ∑ c ∈ hF.toFinset, (MonoidAlgebra.single c 1 : MonoidAlgebra ℂ (FinitePlaceGL n v ⧸ H)) :=
      trueDoubleCoset_delta (R := ℂ) H a hF
    _ = MonoidAlgebra.single (QuotientGroup.mk a) 1 := by rw [hs,Finset.sum_singleton]
    _ = _ := by
      rw [cyclicDelta,Representation.ofMulAction_single]
      have hq : a • (QuotientGroup.mk (1 : FinitePlaceGL n v) : FinitePlaceGL n v ⧸ H) =
          QuotientGroup.mk a := by
        change QuotientGroup.mk (a*1) = QuotientGroup.mk a
        rw [mul_one]
      rw [hq]

theorem cartanOperator_constant_zero (v : FinPlace K) :
    cartanOperator v (constantCartanWeight n 0) = 1 := by
  rw [cartanOperator_constant_eq]
  apply MulOpposite.unop_injective
  apply Representation.IntertwiningMap.ext
  change cosetRepresentation ℂ (Hyperspecial n v)
    (uniformizerDiagonal v (constantCartanWeight n 0).val) = 1
  have h : uniformizerDiagonal v (constantCartanWeight n 0).val = 1 := by
    change Gn.diag (fun _ : Fin n => v.uniformizer^(0:ℤ)) = 1
    have h0 : (fun _ : Fin n => v.uniformizer^(0:ℤ)) =
        (1 : Fin n → (Place.fin v).Completionˣ) := funext (fun _ => zpow_zero _)
    rw [h0,map_one]
  rw [h,map_one]

theorem cartanOperator_constant_add (v : FinPlace K) (m k : ℤ) :
    cartanOperator v (constantCartanWeight n m) * cartanOperator v (constantCartanWeight n k) =
      cartanOperator v (constantCartanWeight n (m+k)) := by
  simp only [cartanOperator_constant_eq]
  apply MulOpposite.unop_injective
  apply Representation.IntertwiningMap.ext
  change cosetRepresentation ℂ (Hyperspecial n v)
      (uniformizerDiagonal v (constantCartanWeight n k).val) *
    cosetRepresentation ℂ (Hyperspecial n v)
      (uniformizerDiagonal v (constantCartanWeight n m).val) =
    cosetRepresentation ℂ (Hyperspecial n v)
      (uniformizerDiagonal v (constantCartanWeight n (m+k)).val)
  rw [← map_mul,add_comm m k]
  exact congrArg (cosetRepresentation ℂ (Hyperspecial n v))
    (uniformizerDiagonal_add v (fun _ : Fin n => k) (fun _ => m)).symm

def constantCartanHom (n : ℕ) (v : FinPlace K) : Multiplicative ℤ →* LocalHecke n v where
  toFun m := cartanOperator v (constantCartanWeight n m.toAdd)
  map_one' := cartanOperator_constant_zero v
  map_mul' m k := (cartanOperator_constant_add v m.toAdd k.toAdd).symm

def constantCartanUnit (n : ℕ) (v : FinPlace K) (m : ℤ) : (LocalHecke n v)ˣ :=
  (constantCartanHom n v).toHomUnits (Multiplicative.ofAdd m)

@[simp] theorem constantCartanUnit_val (v : FinPlace K) (m : ℤ) :
    (constantCartanUnit n v m).val = cartanOperator v (constantCartanWeight n m) := rfl

end

end TruthMines.Core.NumberTheory.Automorphic.Spherical
