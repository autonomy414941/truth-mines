/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.FieldTheory.RationalFunction.DivisorGalois
public import Mathlib.FieldTheory.RatFunc.Valuation
public import Mathlib.LinearAlgebra.Finsupp.LSum

/-! On the projective line, the valuation at infinity is the negative
sum of all the finite geometric orders. We use Mathlib's true rational
function degree and valuation. -/

@[expose] public noncomputable section

open CategoryTheory Rep
open scoped RatFunc
open Polynomial
open TruthMines.Core.Algebra.CentralSimple.CrossedProduct

namespace TruthMines.Core.FieldTheory.RationalFunction

set_option backward.isDefEq.respectTransparency false
variable {K L : Type} [Field K] [Field L] [Algebra K L] [IsGalois K L]

/-- The actual sum of a finite divisor's integer coefficients. -/
def divisorDegree : (L →₀ ℤ) →ₗ[ULift.{0} ℤ] ℤ :=
  Finsupp.lsum ℤ (fun _ => LinearMap.id)

@[simp] theorem divisorDegree_single (a : L) (n : ℤ) :
    divisorDegree (Finsupp.single a n) = n := Finsupp.lsum_single _ _ _ _

/-- The actual integer order at infinity of a rational function unit. -/
def orderInfinity : Additive (RatFunc L)ˣ →+ ℤ where
  toFun x := - x.toMul.val.intDegree
  map_zero' := by change - (RatFunc.intDegree (1 : RatFunc L)) = 0; simp
  map_add' x y := by
    change - RatFunc.intDegree (x.toMul.val*y.toMul.val) =
      - RatFunc.intDegree x.toMul.val + - RatFunc.intDegree y.toMul.val
    rw [RatFunc.intDegree_mul x.toMul.ne_zero y.toMul.ne_zero, neg_add]

local instance : DecidableEq (RatFunc L) := Classical.decEq _

theorem orderInfinity_valuation (x : (RatFunc L)ˣ) :
    RatFunc.inftyValuation L x.val = WithZero.exp (-orderInfinity (Additive.ofMul x)) := by
  rw [RatFunc.inftyValuation_apply,RatFunc.inftyValuationDef]
  simp [x.ne_zero,orderInfinity]

@[simp] theorem orderInfinity_constant (a : Lˣ) :
    orderInfinity (Additive.ofMul (constantUnit a)) = 0 := by
  have he : (constantUnit a).val = algebraMap L[X] (RatFunc L) (C a.val) := by
    rw [C_eq_algebraMap,← IsScalarTower.algebraMap_apply]; rfl
  change - RatFunc.intDegree (constantUnit a).val = 0
  rw [he, RatFunc.intDegree_polynomial]; simp

@[simp] theorem orderInfinity_linear (a : L) :
    orderInfinity (Additive.ofMul (linearUnit a)) = -1 := by
  change - RatFunc.intDegree (algebraMap L[X] (RatFunc L) (X-C a)) = -1
  rw [RatFunc.intDegree_polynomial, natDegree_X_sub_C]; rfl

/-- The finite divisor and infinity valuation satisfy the actual
degree-zero identity for every nonzero rational function over
algebraically closed constants. -/
theorem orderInfinity_eq_neg_degree [IsAlgClosed L] (x : (RatFunc L)ˣ) :
    orderInfinity (Additive.ofMul x) = - divisorDegree (finiteDivisor x) := by
  classical
  have he (d : L →₀ ℤ) : ∃ y : (RatFunc L)ˣ,
      divisorHom y = (1,Multiplicative.ofAdd d) ∧
      orderInfinity (Additive.ofMul y) = -divisorDegree d := by
    induction d using Finsupp.induction with
    | zero => exact ⟨1, by simp; rfl, by simp⟩
    | single_add a n d ha hn ih =>
      obtain ⟨y,hy,hy'⟩ := ih
      refine ⟨linearUnit a ^ n * y,?_ ,?_⟩
      · rw [map_mul,map_zpow,divisorHom_linear,hy]
        apply Prod.ext
        · simp
        · apply Multiplicative.toAdd.injective
          change n • Finsupp.single a 1 + d = Finsupp.single a n + d
          rw [Finsupp.smul_single,zsmul_eq_mul,mul_one]
          rfl
      · change orderInfinity (n • Additive.ofMul (linearUnit a) + Additive.ofMul y) = _
        rw [map_add,map_zsmul,orderInfinity_linear,hy',map_add,divisorDegree_single]
        simp [add_comm]
  obtain ⟨y,hy,hy'⟩ := he (finiteDivisor x)
  have hx : x = constantUnit (leadingUnit x) * y := by
    apply divisorHom_injective
    rw [map_mul,divisorHom_constant,hy]
    simp [divisorHom]
  calc
    _ = orderInfinity (Additive.ofMul (constantUnit (leadingUnit x)) + Additive.ofMul y) :=
      congrArg (fun z => orderInfinity (Additive.ofMul z)) hx
    _ = _ := by rw [map_add,orderInfinity_constant,zero_add,hy']

/-- The sum of finite divisor coefficients is invariant under the
actual Galois permutation action. -/
def divisorDegreeRep : divisorRep K L ⟶ Rep.trivial (ULift.{0} ℤ) (Gal(L/K)) ℤ :=
  Rep.ofHom ⟨divisorDegree,fun g => by
    apply LinearMap.ext
    intro d
    change divisorDegree ((divisorRep K L).ρ g d) = divisorDegree d
    classical
    induction d using Finsupp.induction with
    | zero => simp
    | single_add a n d ha hn ih =>
      have h : (show L →₀ ℤ from (divisorRep K L).ρ g (Finsupp.single a n)) =
          Finsupp.single (g a) n := by
        ext b
        obtain ⟨c,rfl⟩ := g.surjective b
        rw [divisorRep_apply]
        simp [Finsupp.single_apply,g.injective.eq_iff]
      change (divisorRep K L).ρ g (Finsupp.single a n) = Finsupp.single (g a) n at h
      rw [map_add,map_add,map_add,h,divisorDegree_single,divisorDegree_single,ih]⟩

end TruthMines.Core.FieldTheory.RationalFunction
