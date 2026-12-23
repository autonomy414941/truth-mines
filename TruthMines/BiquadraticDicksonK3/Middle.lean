module

public import TruthMines.BiquadraticDicksonK3.Reciprocal
public import TruthMines.BiquadraticDicksonK3.Ratios
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The field in the middle of the product quotient

Adjoining the signed discriminant to the rational ratios gives
a quadratic field over `K(z,s)`, explicitly embedded in the product.
-/

@[expose] public section
noncomputable section

namespace TruthMines.BiquadraticDicksonK3

open Polynomial

namespace Parameters

variable {K : Type*} [Field K] [CharZero K] (p : Parameters K)

theorem b_ne : p.b ≠ 0 :=
  div_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero (pow_ne_zero _ p.a_ne) p.u_ne))
    (mul_ne_zero p.one_t p.one_u)

def horizontal : RatFunc K :=
  RatFunc.C p.b * (RatFunc.X ^ 8 + (RatFunc.X ^ 8)⁻¹) + RatFunc.C p.c

theorem horizontal_ne (c : K) : p.horizontal ≠ RatFunc.C c := by
  intro he
  let f : K[X] := C p.b * ((X ^ 8) ^ 2 + 1) + (C p.c - C c) * X ^ 8
  have e : f = 0 := by
    apply RatFunc.algebraMap_injective K
    simp only [f, map_add, map_mul, map_sub, map_pow, map_one, map_zero, RatFunc.algebraMap_X,
      RatFunc.algebraMap_C]
    rw [← he, horizontal]
    field_simp [RatFunc.X_ne_zero]
    ring
  have h := congrArg (eval 0) e
  simp [f, p.b_ne] at h

theorem horizontal_square_ne : p.horizontal ^ 2 ≠ 4 := by
  intro e
  have eq : p.horizontal ^ 2 = 2 ^ 2 := by rw [e]; norm_num
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with h|h
  · apply p.horizontal_ne 2
    rw [h, map_ofNat]
  · apply p.horizontal_ne (-2)
    rw [h, map_neg, map_ofNat]

def discriminantPolynomial : (Base K)[X] :=
  X ^ 2 - C (reciprocal (RatFunc.C p.horizontal) RatFunc.X)

abbrev Middle := AdjoinRoot p.discriminantPolynomial

instance : Fact (Irreducible p.discriminantPolynomial) :=
  ⟨reciprocal_irreducible p.horizontal p.horizontal_square_ne⟩

def baseIntoMiddle : Base K →+* p.Middle := AdjoinRoot.of p.discriminantPolynomial

def signed : p.Middle := AdjoinRoot.root p.discriminantPolynomial

theorem horizontal_image :
    p.ratioMap.hom (RatFunc.C p.horizontal) =
      p.const p.b * d4 (p.generic.r - 2) + p.const p.c := by
  rw [horizontal, map_add RatFunc.C, map_mul RatFunc.C, map_add RatFunc.C,
    map_inv₀ RatFunc.C, map_pow RatFunc.C]
  change p.ratioMap.hom (Base.ground p.b * ((Base.first : Base K) ^ 8 + ((Base.first : Base K) ^ 8)⁻¹) +
    Base.ground p.c) = _
  rw [map_add, map_mul, map_add, map_inv₀, map_pow, PairMap.constants, PairMap.constants,
    PairMap.first, Source.r, Source.q, dickson_four p.generic.z_ne]

theorem vanishing :
    p.discriminantPolynomial.eval₂ p.ratioMap.hom p.generic.W = 0 := by
  rw [discriminantPolynomial, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, reciprocal, map_add,
    map_add, map_mul, map_pow, map_pow, map_one, p.horizontal_image, sub_eq_zero]
  change p.generic.W ^ 2 = (p.ratioMap.hom Base.second ^ 10) ^ 2 +
    (p.const p.b * d4 (p.generic.r - 2) + p.const p.c) * p.ratioMap.hom Base.second ^ 10 + 1
  rw [PairMap.second]
  simpa only [map_b, map_c] using p.generic.intermediate

def middleMap : p.Middle →+* p.Product := AdjoinRoot.lift p.ratioMap.hom p.generic.W p.vanishing

theorem middle_base (x : Base K) : p.middleMap (p.baseIntoMiddle x) = p.ratioMap.hom x :=
  AdjoinRoot.lift_of p.vanishing

theorem middle_root : p.middleMap p.signed = p.generic.W := AdjoinRoot.lift_root p.vanishing

theorem middle_comp : p.middleMap.comp p.baseIntoMiddle = p.ratioMap.hom :=
  RingHom.ext p.middle_base

end Parameters


end TruthMines.BiquadraticDicksonK3
