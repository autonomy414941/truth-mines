import CasselsWeierstrassTranslationScratch
import CasselsWeierstrassInfinityValuationScratch
import CasselsWeierstrassSecantDivisorScratch

set_option autoImplicit false
noncomputable section

namespace CasselsWeierstrassTranslationResidueScratch

open WeierstrassCurve Affine Polynomial
open CasselsWeierstrassGenericPointScratch CasselsWeierstrassTranslationScratch
open CasselsWeierstrassInfinityValuationScratch CasselsWeierstrassSecantDivisorScratch
open scoped Classical WithZero

variable {F : Type} [Field F] (W : WeierstrassCurve.Affine F)
local notation "L" => W.FunctionField

private theorem exp_neg_one_lt_one : WithZero.exp (-1 : ℤ) < 1 := by
  rw [← WithZero.exp_zero]
  exact WithZero.exp_lt_exp.mpr (by decide)

private theorem one_le_exp_one : 1 ≤ WithZero.exp (1 : ℤ) := by
  rw [← WithZero.exp_zero]
  exact WithZero.exp_le_exp.mpr (by decide)

private theorem one_lt_exp_two : 1 < WithZero.exp (2 : ℤ) := by
  rw [← WithZero.exp_zero]
  exact WithZero.exp_lt_exp.mpr (by decide)

private theorem one_lt_exp_three : 1 < WithZero.exp (3 : ℤ) := by
  rw [← WithZero.exp_zero]
  exact WithZero.exp_lt_exp.mpr (by decide)

private theorem valuedSecant_coordinates_residue {T : Type} [Field T]
    (V : WeierstrassCurve.Affine T) (v : Valuation T ℤᵐ⁰)
    {a' b' x y : T} (hEq : V.Equation a' b') (hxy : V.Equation x y)
    (hx : v x = WithZero.exp (2 : ℤ)) (hy : v y = WithZero.exp (3 : ℤ))
    (ha : v a' ≤ 1) (hb : v b' ≤ 1)
    (hA : v (2*b'+V.a₁*a'+V.a₃) ≤ 1)
    (hB : v (3*a'^2+2*V.a₂*a'+V.a₄-V.a₁*b') ≤ 1)
    (hC : v (V.a₂+3*a') ≤ 1) (hD : v V.a₁ ≤ 1) :
    let s := (y-b')/(x-a')
    v (V.addX a' x s-a') < 1 ∧ v (V.addY a' x b' s-b') < 1 := by
  let s := (y-b')/(x-a')
  let A := 2*b'+V.a₁*a'+V.a₃
  let B := 3*a'^2+2*V.a₂*a'+V.a₄-V.a₁*b'
  let u := V.addX a' x s-a'
  let z := V.addY a' x b' s-b'
  have hxa : v (x-a') = WithZero.exp (2 : ℤ) := by
    have hh : v a' < v x := by rw [hx]; exact ha.trans_lt one_lt_exp_two
    exact (v.map_sub_eq_of_lt_left hh).trans hx
  have hyb : v (y-b') = WithZero.exp (3 : ℤ) := by
    have hh : v b' < v y := by rw [hy]; exact hb.trans_lt one_lt_exp_three
    exact (v.map_sub_eq_of_lt_left hh).trans hy
  have hn : x ≠ a' := by
    intro he
    rw [he,sub_self,map_zero] at hxa
    exact WithZero.exp_ne_zero hxa.symm
  have hs : v s = WithZero.exp (1 : ℤ) := by
    change v ((y-b')/(x-a')) = _
    rw [map_div₀,hyb,hxa,← WithZero.exp_sub]
    rfl
  have he : u = (B-A*s)/(x-a') ∧
      z = (A*(u+V.a₂+3*a')-B*(s+V.a₁))/(x-a') :=
    secant_coordinate_differences V hEq hxy hn
  have hu : v u ≤ WithZero.exp (-1 : ℤ) := by
    rw [he.1,map_div₀,hxa]
    calc
      _ ≤ WithZero.exp (1 : ℤ) / WithZero.exp (2 : ℤ) := by
        apply div_le_div_of_nonneg_right _ zero_le
        apply (v.map_sub _ _).trans (max_le (hB.trans one_le_exp_one) ?_)
        rw [map_mul,hs]
        exact mul_le_of_le_one_left zero_le hA
      _ = _ := by rw [← WithZero.exp_sub]; rfl
  have huu : v (u+V.a₂+3*a') ≤ 1 := by
    rw [add_assoc]
    exact (v.map_add _ _).trans (max_le (hu.trans exp_neg_one_lt_one.le) hC)
  have hsu : v (s+V.a₁) ≤ WithZero.exp (1 : ℤ) :=
    (v.map_add _ _).trans (max_le hs.le (hD.trans one_le_exp_one))
  have hz : v z ≤ WithZero.exp (-1 : ℤ) := by
    rw [he.2,map_div₀,hxa]
    calc
      _ ≤ WithZero.exp (1 : ℤ) / WithZero.exp (2 : ℤ) := by
        apply div_le_div_of_nonneg_right _ zero_le
        apply (v.map_sub _ _).trans (max_le ?_ ?_)
        · rw [map_mul]
          exact (mul_le_one₀ hA zero_le huu).trans one_le_exp_one
        · rw [map_mul]
          exact (mul_le_mul_of_nonneg_left hsu zero_le).trans (mul_le_of_le_one_left zero_le hB)
      _ = _ := by rw [← WithZero.exp_sub]; rfl
  exact ⟨hu.trans_lt exp_neg_one_lt_one,hz.trans_lt exp_neg_one_lt_one⟩


private theorem coefficient_B_map (a b : F) :
    algebraMap F L (3*a^2+2*W.a₂*a+W.a₄-W.a₁*b) =
      3*(algebraMap F L a)^2+2*(W.baseChange L).a₂*(algebraMap F L a)+
        (W.baseChange L).a₄-(W.baseChange L).a₁*(algebraMap F L b) := by
  simp only [map_sub,map_add,map_mul,map_pow,map_ofNat]
  rfl

/-- In the genuine curve function field, both translated affine
coordinates have the expected residue at the origin valuation. -/
theorem genericSecant_coordinates_residue {a b : F} (hab : W.Nonsingular a b) :
    let a' := algebraMap F L a
    let b' := algebraMap F L b
    let s := (genericY W-b')/(genericX W-a')
    infinityValuation W ((W.baseChange L).addX a' (genericX W) s-a') < 1 ∧
      infinityValuation W ((W.baseChange L).addY a' (genericX W) b' s-b') < 1 := by
  let a' := algebraMap F L a
  let b' := algebraMap F L b
  have hEq : (W.baseChange L).Equation a' b' :=
    (W.map_equation (RingHom.injective (algebraMap F L)) a b).2 hab.1
  refine valuedSecant_coordinates_residue (W.baseChange L) (infinityValuation W)
    hEq (generic_equation W) (infinity_genericX W) (infinity_genericY W)
    (infinity_constant_le_one W a) (infinity_constant_le_one W b) ?_ ?_ ?_
    (infinity_constant_le_one W W.a₁)
  · simpa only [a',b',WeierstrassCurve.baseChange,WeierstrassCurve.map,map_ofNat,
      map_mul,map_add] using infinity_constant_le_one W (2*b+W.a₁*a+W.a₃)
  · change infinityValuation W (3*(algebraMap F L a)^2+
        2*(W.baseChange L).a₂*(algebraMap F L a)+
        (W.baseChange L).a₄-(W.baseChange L).a₁*(algebraMap F L b)) ≤ 1
    rw [← coefficient_B_map W a b]
    exact infinity_constant_le_one W _
  · simpa only [a',WeierstrassCurve.baseChange,WeierstrassCurve.map,map_ofNat,map_add,map_mul]
      using infinity_constant_le_one W (W.a₂+3*a)

#print axioms genericSecant_coordinates_residue

end CasselsWeierstrassTranslationResidueScratch
