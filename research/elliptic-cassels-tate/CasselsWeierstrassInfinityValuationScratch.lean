import CasselsWeierstrassGenericPointScratch
import Mathlib.RingTheory.Valuation.ExtendToLocalization

set_option autoImplicit false
noncomputable section

namespace CasselsWeierstrassInfinityValuationScratch

open WeierstrassCurve Affine Polynomial
open CasselsWeierstrassGenericPointScratch
open scoped nonZeroDivisors WithZero Polynomial.Bivariate

variable {F : Type} [Field F] (W : WeierstrassCurve.Affine F)
local notation "Crd" => W.CoordinateRing
local notation "L" => W.FunctionField

private def dmap : WithBot ℕ → ℤᵐ⁰ :=
  WithBot.map (fun n => Multiplicative.ofAdd (n : ℤ))

private theorem dmap_bot : dmap ⊥ = 0 := rfl

private theorem dmap_coe (n : ℕ) : dmap ↑n = WithZero.exp (n : ℤ) := rfl

private theorem dmap_mono : Monotone dmap := by
  intro x y h
  cases x with
  | bot => rw [dmap_bot]; exact zero_le
  | coe x =>
    cases y with
    | bot => exact (WithBot.not_coe_le_bot x h).elim
    | coe y =>
      change WithZero.exp (x : ℤ) ≤ WithZero.exp (y : ℤ)
      exact WithZero.exp_le_exp.mpr (Int.ofNat_le.mpr (WithBot.coe_le_coe.mp h))

private theorem dmap_add (x y : WithBot ℕ) : dmap (x+y) = dmap x * dmap y := by
  cases x <;> cases y <;>
    simp only [WithBot.bot_add,WithBot.add_bot,← WithBot.coe_add,dmap_bot,zero_mul,mul_zero]
  rename_i x y
  change WithZero.exp (((x+y : ℕ) : ℤ)) = WithZero.exp (x : ℤ) * WithZero.exp (y : ℤ)
  rw [Nat.cast_add,WithZero.exp_add]

private def normDegree (z : Crd) : WithBot ℕ :=
  (Algebra.norm F[X] z).degree

private theorem normDegree_add_le (a b : Crd) :
    normDegree W (a+b) ≤ max (normDegree W a) (normDegree W b) := by
  let p := fun d : WithBot ℕ => d+d
  let q := fun d : WithBot ℕ => d+d+3
  have hp : Monotone p := fun _ _ h => add_le_add h h
  have hq : Monotone q := fun _ _ h => add_le_add (add_le_add h h) le_rfl
  obtain ⟨a₀,a₁,rfl⟩ := CoordinateRing.exists_smul_basis_eq a
  obtain ⟨b₀,b₁,rfl⟩ := CoordinateRing.exists_smul_basis_eq b
  have hab : (a₀ • (1 : Crd) + a₁ • CoordinateRing.mk W Y) +
      (b₀ • (1 : Crd) + b₁ • CoordinateRing.mk W Y) =
      (a₀+b₀) • (1 : Crd) + (a₁+b₁) • CoordinateRing.mk W Y := by
    simp only [add_smul]
    abel
  rw [hab]
  simp only [normDegree,CoordinateRing.degree_norm_smul_basis,two_nsmul]
  change max (p (a₀+b₀).degree) (q (a₁+b₁).degree) ≤
    max (max (p a₀.degree) (q a₁.degree)) (max (p b₀.degree) (q b₁.degree))
  calc
    _ ≤ max (p (max a₀.degree b₀.degree)) (q (max a₁.degree b₁.degree)) :=
      max_le_max (hp (degree_add_le _ _)) (hq (degree_add_le _ _))
    _ = _ := by rw [hp.map_max,hq.map_max]; ac_rfl

private theorem normDegree_ne_bot (z : Crd) (hz : z ≠ 0) :
    normDegree W z ≠ ⊥ := by
  obtain ⟨p,q,rfl⟩ := CoordinateRing.exists_smul_basis_eq z
  by_contra hd
  rw [normDegree,CoordinateRing.degree_norm_smul_basis] at hd
  simp only [two_nsmul] at hd
  have hp : p.degree = ⊥ := by
    by_contra hn
    obtain ⟨k,hk⟩ := WithBot.ne_bot_iff_exists.mp hn
    have hl := le_max_left (p.degree+p.degree) (q.degree+q.degree+3)
    rw [hd,← hk,← WithBot.coe_add] at hl
    exact WithBot.not_coe_le_bot _ hl
  have hq : q.degree = ⊥ := by
    by_contra hn
    obtain ⟨k,hk⟩ := WithBot.ne_bot_iff_exists.mp hn
    have hl := le_max_right (p.degree+p.degree) (q.degree+q.degree+3)
    rw [hd,← hk,← WithBot.coe_add] at hl
    exact WithBot.not_coe_le_bot (k+k+3) (show (↑(k+k+3) : WithBot ℕ) ≤ ⊥ from hl)
  rw [Polynomial.degree_eq_bot.mp hp,Polynomial.degree_eq_bot.mp hq,zero_smul,zero_smul,zero_add] at hz
  exact hz rfl

/-- The valuation at the omitted origin restricted to the affine
coordinate ring. Its exponent is the degree of the native quadratic
norm to the x-line, including for long Weierstrass equations. -/
def coordinateInfinityValuation : Valuation Crd ℤᵐ⁰ where
  toFun z := dmap (normDegree W z)
  map_zero' := by
    rw [normDegree,show (0 : Crd) = (0 : F[X]) • 1 + (0 : F[X]) • CoordinateRing.mk W Y by simp,
      CoordinateRing.degree_norm_smul_basis]
    simp [dmap] <;> rfl
  map_one' := by rw [normDegree,map_one,degree_one]; rfl
  map_mul' a b := by rw [normDegree,normDegree,normDegree,map_mul,Polynomial.degree_mul,dmap_add]
  map_add_le_max' a b :=
    (dmap_mono (normDegree_add_le W a b)).trans_eq dmap_mono.map_max

/-- The actual rational function valuation, without choosing numerator
and denominator in the definition. -/
def infinityValuation : Valuation L ℤᵐ⁰ :=
  (coordinateInfinityValuation W).extendToLocalization (fun z hz => by
    change dmap (normDegree W z) ≠ 0
    obtain ⟨n,hn⟩ := WithBot.ne_bot_iff_exists.mp
      (normDegree_ne_bot W z (nonZeroDivisors.coe_ne_zero ⟨z,hz⟩))
    rw [← hn]
    exact WithZero.exp_ne_zero) L

private theorem infinity_of_coord (z : Crd) :
    infinityValuation W (algebraMap Crd L z) = dmap (normDegree W z) :=
  Valuation.extendToLocalization_apply_map_apply ..

/-- On a nonzero affine function, the exponent at the omitted point
is the degree of its genuine quadratic norm polynomial. -/
theorem infinity_coordinate_eq_exp_natDegree (z : Crd) (hz : z ≠ 0) :
    infinityValuation W (algebraMap Crd L z) =
      WithZero.exp (((Algebra.norm F[X] z).natDegree : ℕ) : ℤ) := by
  have h : Algebra.norm F[X] z ≠ 0 := by
    intro hn
    exact normDegree_ne_bot W z hz (by simp [normDegree, hn])
  rw [infinity_of_coord,normDegree,Polynomial.degree_eq_natDegree h,dmap_coe]

@[simp]
theorem infinity_genericX : infinityValuation W (genericX W) = WithZero.exp (2 : ℤ) := by
  rw [genericX,infinity_of_coord,normDegree,
    show (algebraMap F[X] Crd X) = (X : F[X]) • (1 : Crd) + (0 : F[X]) • CoordinateRing.mk W Y by
      rw [zero_smul,add_zero,Algebra.smul_def,mul_one],CoordinateRing.degree_norm_smul_basis]
  simp [dmap] <;> rfl

@[simp]
theorem infinity_genericY : infinityValuation W (genericY W) = WithZero.exp (3 : ℤ) := by
  rw [genericY,infinity_of_coord,normDegree,
    show AdjoinRoot.root W.polynomial = (0 : F[X]) • (1 : Crd) + (1 : F[X]) • CoordinateRing.mk W Y by
      simp,CoordinateRing.degree_norm_smul_basis]
  simp [dmap] <;> rfl

@[simp]
theorem infinity_constant {a : F} (ha : a ≠ 0) :
    infinityValuation W (algebraMap F L a) = 1 := by
  rw [IsScalarTower.algebraMap_apply F Crd L,infinity_of_coord,normDegree,
    show (algebraMap F Crd a) = (C a) • (1 : Crd) +
        (0 : F[X]) • CoordinateRing.mk W Y by
      rw [zero_smul,add_zero,Algebra.smul_def,mul_one,
        IsScalarTower.algebraMap_apply F F[X] Crd]; rfl,
    CoordinateRing.degree_norm_smul_basis]
  simp [dmap,ha] <;> rfl

theorem infinity_constant_le_one (a : F) :
    infinityValuation W (algebraMap F L a) ≤ 1 := by
  by_cases ha : a = 0
  · simp [ha]
  · rw [infinity_constant W ha]

@[simp]
theorem infinity_parameter : infinityValuation W (genericX W / genericY W) = WithZero.exp (-1 : ℤ) := by
  rw [map_div₀,infinity_genericX,infinity_genericY,← WithZero.exp_sub]
  rfl

#print axioms coordinateInfinityValuation
#print axioms infinityValuation
#print axioms infinity_parameter

end CasselsWeierstrassInfinityValuationScratch
