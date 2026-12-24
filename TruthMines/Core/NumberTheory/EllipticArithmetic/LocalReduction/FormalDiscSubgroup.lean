module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction.AffineTranslation
public import TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction.GaugeMeasure
public import TruthMines.Core.NumberTheory.EllipticArithmetic.AffinePointBaseChange
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The native identity reduction subgroup and isometric descent

An integral smooth affine residue disk is exactly a translate of the
identity residue disk. Over the completed algebraic closure two elementary
vertical fibers provide an auxiliary smooth point. Descending the resulting
group law and parameter isometry covers every prime, even when the original
residue field has no smooth affine point.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction

section ActualFiber
open WeierstrassCurve Set IsLocalRing
open TruthMines.Core.NumberTheory.Arith.Local
  (integers mem_integers residue_eq_iff_norm residue_eq_zero_iff_norm)

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

local notation "O" => integers K

/-- This local form of the affine fiber also makes sense in the nondiscrete
completed algebraic closure used just for the auxiliary smooth point. -/
def nativeAffineResidueDisk (W : WeierstrassCurve K) (X Y : O) :
    Set W.toAffine.Point :=
  {Q | ∃ x y : O, ∃ h : W.toAffine.Nonsingular (x : K) (y : K),
    Q = Affine.Point.some (x : K) (y : K) h ∧
    residue O x = residue O X ∧ residue O y = residue O Y}

def nativeAffineParameter (W : WeierstrassCurve K) (useX : Bool) :
    W.toAffine.Point → K
  | .zero => 0
  | .some x y _ => if useX then x else y

def affineComplementaryUnit (W : WeierstrassCurve K) (x y : K) (useX : Bool) : Prop :=
  if useX then ‖affineGradientY W x y‖ = 1 else ‖affineGradientX W x y‖ = 1

omit [CompleteSpace K] in
theorem valuationInteger_norm_eq_one_iff_residue_ne_zero (v : O) :
    ‖(v : K)‖ = 1 ↔ residue O v ≠ 0 := by
  rw [← not_iff_not, not_ne_iff, residue_eq_zero_iff_norm]
  exact ⟨lt_of_le_of_ne (mem_integers.mp v.property), ne_of_lt⟩

omit [CompleteSpace K] in
theorem affineComplementaryUnit_iff (W : WeierstrassCurve K) [W.IsIntegral O]
    (X Y : O) (useX : Bool) :
    let V := (W.integralModel O).map (residue O)
    affineComplementaryUnit W (X : K) (Y : K) useX ↔
      (if useX then affineGradientY V (residue O X) (residue O Y) ≠ 0
        else affineGradientX V (residue O X) (residue O Y) ≠ 0) := by
  let V := W.integralModel O
  let f := algebraMap O K
  have hW : V.map f = W := baseChange_integralModel_eq O W
  cases useX
  · simp only [affineComplementaryUnit, Bool.false_eq_true, ite_false]
    change ‖affineGradientX W (f X) (f Y)‖ = 1 ↔
      affineGradientX (V.map (residue O)) (residue O X) (residue O Y) ≠ 0
    rw [← hW]
    rw [← affineGradientX_map f V X Y, ← affineGradientX_map (residue O) V X Y]
    exact valuationInteger_norm_eq_one_iff_residue_ne_zero _
  · simp only [affineComplementaryUnit, ite_true]
    change ‖affineGradientY W (f X) (f Y)‖ = 1 ↔
      affineGradientY (V.map (residue O)) (residue O X) (residue O Y) ≠ 0
    rw [← hW]
    rw [← affineGradientY_map f V X Y, ← affineGradientY_map (residue O) V X Y]
    exact valuationInteger_norm_eq_one_iff_residue_ne_zero _

omit [CompleteSpace K] in
private theorem nativeAffineResidueDisk_eq (W : WeierstrassCurve K) {X Y U V : O}
    (hx : residue O U = residue O X) (hy : residue O V = residue O Y) :
    nativeAffineResidueDisk W U V = nativeAffineResidueDisk W X Y := by
  ext P
  simp only [nativeAffineResidueDisk, mem_ofPred_eq, hx, hy]

private theorem nativeAffineParameter_injectiveOn (W : WeierstrassCurve K) [W.IsIntegral O]
    (X Y : O) (hP : W.toAffine.Nonsingular (X : K) (Y : K)) (useX : Bool)
    (hu : affineComplementaryUnit W (X : K) (Y : K) useX) :
    InjOn (nativeAffineParameter W useX) (nativeAffineResidueDisk W X Y) := by
  let V := W.integralModel O
  have hE := (nativeIntegralAffineEquation_iff W X Y).mpr hP.1
  have hred : (V.map (residue O)).toAffine.Equation (residue O X) (residue O Y) := by
    rw [← affineError_zero_iff, ← affineError_map]
    rw [(affineError_zero_iff _ _ _).mpr hE, map_zero]
  have hunit := (affineComplementaryUnit_iff W X Y useX).mp hu
  rintro Q ⟨x, y, hQ, rfl, hx, hy⟩ R ⟨u, v, hR, rfl, hu', hv⟩ hparam
  have hQe := (nativeIntegralAffineEquation_iff W x y).mpr hQ.1
  have hRe := (nativeIntegralAffineEquation_iff W u v).mpr hR.1
  cases useX
  · have e : y = v := Subtype.ext (by simpa only [nativeAffineParameter, Bool.false_eq_true,
      ite_false] using hparam)
    subst v
    simp only [Bool.false_eq_true, ite_false] at hunit
    obtain ⟨a, ha, huniq⟩ := affineSmooth_chartX V hred hunit y hy
    have e : x = u := (huniq x ⟨hx, hQe⟩).trans (huniq u ⟨hu', hRe⟩).symm
    subst u
    rfl
  · have e : x = u := Subtype.ext (by simpa only [nativeAffineParameter, ite_true] using hparam)
    subst u
    simp only [ite_true] at hunit
    obtain ⟨a, ha, huniq⟩ := affineSmooth_chartY V hred hunit x hx
    have e : y = v := (huniq y ⟨hy, hQe⟩).trans (huniq v ⟨hv, hRe⟩).symm
    subst v
    rfl

omit [CompleteSpace K] in
theorem formalParameter_small (W : WeierstrassCurve K) [W.IsIntegral O]
    {P : W.toAffine.Point} (h : nativeProjectiveSpecializesInfinity W P) : ‖nativeZ W P‖ < 1 :=
  (nativeChart_small_fixed W ((nativeProjectiveSpecializesInfinity_iff W P).mp h)).1

omit [CompleteSpace K] in
private theorem integral_of_norm_sub_lt {x : K} (X : O) (hx : ‖x - (X : K)‖ < 1) :
    ∃ X' : O, (X' : K) = x ∧ residue O X' = residue O X := by
  have hi : ‖x‖ ≤ 1 := by
    rw [← sub_add_cancel x (X : K)]
    exact add_norm_bound hx.le (mem_integers.mp X.property)
  let Y : O := ⟨x, mem_integers.mpr hi⟩
  exact ⟨Y, rfl, residue_eq_iff_norm.mpr hx⟩

theorem nativeTranslate_identity_to_affineResidue (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsIntegral O] [DecidableEq K] (X Y : O)
    (hP : W.toAffine.Nonsingular (X : K) (Y : K)) (useX : Bool)
    (hu : affineComplementaryUnit W (X : K) (Y : K) useX) :
    let P := Affine.Point.some (X : K) (Y : K) hP
    (∀ Q, nativeProjectiveSpecializesInfinity W Q → P + Q ∈ nativeAffineResidueDisk W X Y) ∧
    (∀ R ∈ nativeAffineResidueDisk W X Y, ∃ Q, nativeProjectiveSpecializesInfinity W Q ∧ P + Q = R) ∧
    (∀ Q R, nativeProjectiveSpecializesInfinity W Q → nativeProjectiveSpecializesInfinity W R →
      ‖nativeAffineParameter W useX (P + Q) - nativeAffineParameter W useX (P + R)‖ =
        ‖nativeZ W Q - nativeZ W R‖) := by
  let P := Affine.Point.some (X : K) (Y : K) hP
  obtain ⟨f, g, f₀, g₀, hfiber, hsum, hfy, hgx⟩ :=
    exists_nativeAffineTranslateFormalDisc W (mem_integers.mp X.property)
      (mem_integers.mp Y.property) hP
  have himage (Q : W.toAffine.Point) (hq : nativeProjectiveSpecializesInfinity W Q) :
      P + Q ∈ nativeAffineResidueDisk W X Y := by
    have ht := formalParameter_small W hq
    have nb := hfiber _ ht
    obtain ⟨hA, hA', hAr⟩ := integral_of_norm_sub_lt X (nb.1.trans_lt ht)
    obtain ⟨hB, hB', hBr⟩ := integral_of_norm_sub_lt Y (nb.2.trans_lt ht)
    obtain ⟨hS, he⟩ := hsum Q hq
    refine ⟨hA, hB, ?_, ?_, hAr, hBr⟩
    · rwa [hA', hB']
    · simpa only [hA', hB'] using he
  have hcoord (Q : W.toAffine.Point) (hq : nativeProjectiveSpecializesInfinity W Q) :
      nativeAffineParameter W useX (P + Q) =
        if useX then f (nativeZ W Q) else g (nativeZ W Q) := by
    obtain ⟨he, hEq⟩ := hsum Q hq
    rw [hEq]
    rfl
  refine ⟨himage, ?_, ?_⟩
  · rintro R ⟨U, V, hR, he, hUr, hVr⟩
    have hU := residue_eq_iff_norm.mp hUr
    have hV := residue_eq_iff_norm.mp hVr
    change ‖(U : K) - (X : K)‖ < 1 at hU
    change ‖(V : K) - (Y : K)‖ < 1 at hV
    have hex : ∃ Q, nativeProjectiveSpecializesInfinity W Q ∧
        (if useX then f (nativeZ W Q) else g (nativeZ W Q)) =
          (if useX then (U : K) else (V : K)) := by
      cases useX
      · exact (hgx hu).2 V hV
      · exact (hfy hu).2 U hU
    obtain ⟨Q, hQ, hQcoord⟩ := hex
    refine ⟨Q, hQ, nativeAffineParameter_injectiveOn W X Y hP useX hu (himage Q hQ)
      ⟨U, V, hR, he, hUr, hVr⟩ ?_⟩
    rw [hcoord Q hQ, he]
    exact hQcoord
  · intro Q R hQ hR
    rw [hcoord Q hQ, hcoord R hR]
    cases useX
    · exact (hgx hu).1 _ _ (formalParameter_small W hQ) (formalParameter_small W hR)
    · exact (hfy hu).1 _ _ (formalParameter_small W hQ) (formalParameter_small W hR)

end ActualFiber


section IdentityAction
open WeierstrassCurve Set IsLocalRing
open TruthMines.Core.NumberTheory.Arith.Local (integers)

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

local notation "O" => integers K

private theorem formalDisc_add_isometry_of_smoothAffine (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsIntegral O] [DecidableEq K] (X Y : O)
    (hP : W.toAffine.Nonsingular (X : K) (Y : K)) (useX : Bool)
    (hu : affineComplementaryUnit W (X : K) (Y : K) useX) :
    (∀ A B : W.toAffine.Point, nativeProjectiveSpecializesInfinity W A →
      nativeProjectiveSpecializesInfinity W B → nativeProjectiveSpecializesInfinity W (A + B)) ∧
    (∀ A : W.toAffine.Point, nativeProjectiveSpecializesInfinity W A →
      nativeProjectiveSpecializesInfinity W (-A)) ∧
    (∀ T A B : W.toAffine.Point, nativeProjectiveSpecializesInfinity W T →
      nativeProjectiveSpecializesInfinity W A → nativeProjectiveSpecializesInfinity W B →
      ‖nativeZ W (T + A) - nativeZ W (T + B)‖ = ‖nativeZ W A - nativeZ W B‖) := by
  let P := Affine.Point.some (X : K) (Y : K) hP
  let D := nativeAffineResidueDisk W X Y
  let F := nativeProjectiveSpecializesInfinity W
  have hPmem : P ∈ D := ⟨X,Y,hP,rfl,rfl,rfl⟩
  obtain ⟨hinto, honto, hiso⟩ := nativeTranslate_identity_to_affineResidue W X Y hP useX hu
  have hacts (S : W.toAffine.Point) (hS : S ∈ D) :
      (∀ A : W.toAffine.Point, F A → S + A ∈ D) ∧
      (∀ R ∈ D, ∃ A : W.toAffine.Point, F A ∧ S + A = R) ∧
      (∀ A B : W.toAffine.Point, F A → F B →
        ‖nativeAffineParameter W useX (S + A) - nativeAffineParameter W useX (S + B)‖ =
          ‖nativeZ W A - nativeZ W B‖) := by
    obtain ⟨U, V, hR, hv, hU, hV⟩ := hS
    have hu' := (affineComplementaryUnit_iff W X Y useX).mp hu
    have hUV : affineComplementaryUnit W (U : K) (V : K) useX := by
      apply (affineComplementaryUnit_iff W U V useX).mpr
      simpa only [hU, hV] using hu'
    have hD : nativeAffineResidueDisk W U V = D := nativeAffineResidueDisk_eq W hU hV
    rw [hv]
    simpa only [hD] using nativeTranslate_identity_to_affineResidue W U V hR useX hUV
  have hclosed (A B : W.toAffine.Point) (ha : F A) (hb : F B) : F (A + B) := by
    have hm : P + A ∈ D := hinto A ha
    have hm' : P + (A + B) ∈ D := by
      rw [← add_assoc]
      exact (hacts (P + A) hm).1 B hb
    obtain ⟨R, hR, he⟩ := honto (P + (A + B)) hm'
    have he' : R = A + B := add_left_cancel he
    exact he' ▸ hR
  refine ⟨hclosed, ?_, ?_⟩
  · intro A hA
    obtain ⟨B, hB, he⟩ := (hacts (P + A) (hinto A hA)).2.1 P hPmem
    have he' : P + (A + B) = P + 0 := by rwa [← add_assoc, add_zero]
    have hB' : B = -A := eq_neg_of_add_eq_zero_left (by
      rw [add_comm]
      exact add_left_cancel he')
    exact hB' ▸ hB
  · intro T A B hT hA hB
    have h := hiso (T + A) (T + B) (hclosed T A hT hA) (hclosed T B hT hB)
    rw [← add_assoc, ← add_assoc] at h
    exact h.symm.trans ((hacts (P + T) (hinto T hT)).2.2 A B hA hB)

end IdentityAction


section AuxiliarySmooth
open WeierstrassCurve
open TruthMines.Core.NumberTheory.Arith.Local (integers mem_integers norm_coe_le_one)

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
local notation "O" => integers K

private theorem integral_verticalPoint [IsAlgClosed K] [CharZero K]
    (V : WeierstrassCurve O) (X : O) :
    ∃ Y : O, (V.map (algebraMap O K)).toAffine.Equation (X : K) (Y : K) := by
  let a : O := V.a₁ * X + V.a₃
  let b : O := X ^ 3 + V.a₂ * X ^ 2 + V.a₄ * X + V.a₆
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq ((a : K) ^ 2 + 4 * (b : K))
    (show 0 < (2 : ℕ) by decide)
  let y := (s - (a : K)) / 2
  have hy : y ^ 2 + (a : K) * y = (b : K) := by
    dsimp only [y]
    field_simp
    linear_combination hs
  have hiy : ‖y‖ ≤ 1 := by
    by_contra! hn
    have hm := norm_coe_le_one a
    have hb := norm_coe_le_one b
    have h₁ : ‖(a : K) * y‖ ≤ ‖y‖ := by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) hm
    have h₂ : ‖(b : K)‖ ≤ ‖y‖ := hb.trans hn.le
    have h : ‖y ^ 2‖ ≤ ‖y‖ := by
      rw [show y ^ 2 = (b : K) - (a : K) * y by linear_combination hy, sub_eq_add_neg]
      apply add_norm_bound h₂
      simpa only [norm_neg] using h₁
    rw [norm_pow, pow_two] at h
    nlinarith
  refine ⟨⟨y, mem_integers.mpr hiy⟩, (affineError_zero_iff _ _ _).mp ?_⟩
  change affineError (V.map (algebraMap O K)) (X : K) y = 0
  simp only [affineError, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]
  change y^2 + (V.a₁ : K)*(X : K)*y + (V.a₃ : K)*y -
    ((X : K)^3 + (V.a₂ : K)*(X : K)^2 + (V.a₄ : K)*(X : K) + (V.a₆ : K)) = 0
  have ha : (a : K) = (V.a₁ : K) * (X : K) + (V.a₃ : K) := rfl
  have hb : (b : K) = (X : K)^3 + (V.a₂ : K)*(X : K)^2 + (V.a₄ : K)*(X : K) + (V.a₆ : K) := rfl
  rw [ha, hb] at hy
  exact by linear_combination hy

private theorem gradient_norm_bounds (V : WeierstrassCurve O) (x y : O) :
    ‖affineGradientX (V.map (algebraMap O K)) (x : K) (y : K)‖ ≤ 1 ∧
    ‖affineGradientY (V.map (algebraMap O K)) (x : K) (y : K)‖ ≤ 1 := by
  constructor
  · exact (le_of_eq (congrArg norm (affineGradientX_map (algebraMap O K) V x y).symm)).trans
      (norm_coe_le_one (affineGradientX V x y))
  · exact (le_of_eq (congrArg norm (affineGradientY_map (algebraMap O K) V x y).symm)).trans
      (norm_coe_le_one (affineGradientY V x y))

theorem exists_integral_smooth_affinePoint_of_algClosed [IsAlgClosed K] [CharZero K]
    (V : WeierstrassCurve O) :
    let W := V.map (algebraMap O K)
    ∃ x y : O, W.toAffine.Equation (x : K) (y : K) ∧
      (‖affineGradientX W (x : K) (y : K)‖ = 1 ∨
        ‖affineGradientY W (x : K) (y : K)‖ = 1) := by
  let W := V.map (algebraMap O K)
  obtain ⟨Y₀, h₀⟩ := integral_verticalPoint V 0
  obtain ⟨Y₁, h₁⟩ := integral_verticalPoint V 1
  change W.toAffine.Equation (0 : K) (Y₀ : K) at h₀
  change W.toAffine.Equation (1 : K) (Y₁ : K) at h₁
  by_cases H₀ : ‖affineGradientX W 0 (Y₀ : K)‖ = 1 ∨ ‖affineGradientY W 0 (Y₀ : K)‖ = 1
  · exact ⟨0,Y₀,h₀,H₀⟩
  by_cases H₁ : ‖affineGradientX W 1 (Y₁ : K)‖ = 1 ∨ ‖affineGradientY W 1 (Y₁ : K)‖ = 1
  · exact ⟨1,Y₁,h₁,H₁⟩
  exfalso
  push Not at H₀ H₁
  obtain ⟨B₀,C₀⟩ := gradient_norm_bounds V 0 Y₀
  obtain ⟨B₁,C₁⟩ := gradient_norm_bounds V 1 Y₁
  let m : O := Y₁ - Y₀
  let x₀ := affineGradientX W 0 (Y₀ : K)
  let y₀ := affineGradientY W 0 (Y₀ : K)
  let x₁ := affineGradientX W 1 (Y₁ : K)
  let y₁ := affineGradientY W 1 (Y₁ : K)
  have hb₀ : ‖x₀‖ < 1 := lt_of_le_of_ne B₀ H₀.1
  have hc₀ : ‖y₀‖ < 1 := lt_of_le_of_ne C₀ H₀.2
  have hb₁ : ‖x₁‖ < 1 := lt_of_le_of_ne B₁ H₁.1
  have hc₁ : ‖y₁‖ < 1 := lt_of_le_of_ne C₁ H₁.2
  have hm₀ : ‖(m : K) * y₀‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_coe_le_one m)).trans_lt hc₀
  have hm₁ : ‖(m : K) * y₁‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_coe_le_one m)).trans_lt hc₁
  have add_norm_lt {a b : K} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : ‖a + b‖ < 1 :=
    (IsUltrametricDist.norm_add_le_max a b).trans_lt (max_lt ha hb)
  have h := add_norm_lt (add_norm_lt hb₀ hm₀) (add_norm_lt hb₁ hm₁)
  have he : x₀ + (m : K) * y₀ + (x₁ + (m : K) * y₁) = -1 := by
    have H₀' := (affineError_zero_iff W 0 _).mpr h₀
    have H₁' := (affineError_zero_iff W 1 _).mpr h₁
    unfold affineError at H₀' H₁'
    dsimp only [x₀,y₀,x₁,y₁,affineGradientX,affineGradientY]
    rw [show (m : K) = (Y₁ : K) - (Y₀ : K) from rfl]
    linear_combination 2 * H₁' - 2 * H₀'
  rw [he, norm_neg, norm_one] at h
  exact (lt_irrefl _ h)

end AuxiliarySmooth


section PAdicIdentityAction
open WeierstrassCurve
open scoped Padic Classical
open TruthMines.Core.NumberTheory.Arith.Local (integers mem_integers)

/-- An isometric ring homomorphism between ultrametric fields preserves `WeierstrassCurve.IsIntegral`
on the unit-ball valuation subring `integers`. -/
theorem isIntegral_baseChange_of_isometry
    {K F : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [NontriviallyNormedField F] [IsUltrametricDist F]
    (f : K →+* F) (hnorm : ∀ x, ‖f x‖ = ‖x‖) (W : WeierstrassCurve K)
    [W.IsIntegral (integers K)] :
    letI : Algebra K F := f.toAlgebra
    (W.baseChange F).IsIntegral (integers F) := by
  let : Algebra K F := f.toAlgebra
  have lift_coeff (x : K) (hx : ‖x‖ ≤ 1) : ∃ r : integers F, algebraMap (integers F) F r = f x :=
    ⟨⟨f x, mem_integers.mpr ((hnorm x).trans_le hx)⟩, rfl⟩
  have hW := normIntegral_of_isIntegral W
  exact isIntegral_of_exists_lift (integers F)
    (lift_coeff W.a₁ hW.norm_a₁) (lift_coeff W.a₂ hW.norm_a₂)
    (lift_coeff W.a₃ hW.norm_a₃) (lift_coeff W.a₄ hW.norm_a₄)
    (lift_coeff W.a₆ hW.norm_a₆)

/-- Identity-fiber specialization is preserved and reflected under base change along any
isometric ring homomorphism between ultrametric fields. -/
theorem nativeProjectiveSpecializesInfinity_baseChange_iff
    {K F : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [DecidableEq K]
    [NontriviallyNormedField F] [IsUltrametricDist F] [DecidableEq F]
    (f : K →+* F) (hnorm : ∀ x, ‖f x‖ = ‖x‖) (W : WeierstrassCurve K)
    (A : W.toAffine.Point) :
    letI : Algebra K F := f.toAlgebra
    nativeProjectiveSpecializesInfinity (W.baseChange F) (baseChangePointHom F W A) ↔
      nativeProjectiveSpecializesInfinity W A := by
  let : Algebra K F := f.toAlgebra
  rw [nativeProjectiveSpecializesInfinity_iff, nativeProjectiveSpecializesInfinity_iff]
  cases A with
  | zero =>
    change nativeReducesInfinity (W.baseChange F) (baseChangePointHom F W 0) ↔
      nativeReducesInfinity W 0
    rw [map_zero]
    rfl
  | some x y ha =>
    obtain ⟨ha', hφ⟩ := baseChangePointHom_some F W ha
    rw [hφ]
    calc
      _ ↔ (1 < ‖f y‖ ∧ ‖f x‖ < ‖f y‖) := reduces_infinity_affine_iff
      _ ↔ (1 < ‖y‖ ∧ ‖x‖ < ‖y‖) := by rw [hnorm x, hnorm y]
      _ ↔ _ := reduces_infinity_affine_iff.symm

/-- The formal parameter `z = -x / y` commutes with base change along a field homomorphism. -/
theorem nativeZ_baseChangePointHom
    {K F : Type*} [NontriviallyNormedField K] [DecidableEq K]
    [NontriviallyNormedField F] [DecidableEq F]
    (f : K →+* F) (W : WeierstrassCurve K) (A : W.toAffine.Point) :
    letI : Algebra K F := f.toAlgebra
    nativeZ (W.baseChange F) (baseChangePointHom F W A) = f (nativeZ W A) := by
  let : Algebra K F := f.toAlgebra
  cases A with
  | zero =>
    change nativeZ (W.baseChange F) (baseChangePointHom F W 0) = f (nativeZ W 0)
    rw [map_zero]
    exact (map_zero f).symm
  | some x y ha =>
    obtain ⟨ha', hφ⟩ := baseChangePointHom_some F W ha
    rw [hφ]
    change -(f x / f y) = f (-(x / y))
    rw [map_neg, map_div₀]

/-- The native formal disc over a field with an isometric embedding into an
algebraically closed complete field of characteristic zero. -/
theorem nativeFormalDisc_add_isometry_of_algClosed
    {K F : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] [CharZero F]
    (f : K →+* F) (hnorm : ∀ x, ‖f x‖ = ‖x‖) (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsIntegral (integers K)] :
    (∀ A B : W.toAffine.Point, nativeProjectiveSpecializesInfinity W A →
      nativeProjectiveSpecializesInfinity W B → nativeProjectiveSpecializesInfinity W (A + B)) ∧
    (∀ A : W.toAffine.Point, nativeProjectiveSpecializesInfinity W A →
      nativeProjectiveSpecializesInfinity W (-A)) ∧
    (∀ T A B : W.toAffine.Point, nativeProjectiveSpecializesInfinity W T →
      nativeProjectiveSpecializesInfinity W A → nativeProjectiveSpecializesInfinity W B →
      ‖nativeZ W (T + A) - nativeZ W (T + B)‖ = ‖nativeZ W A - nativeZ W B‖) := by
  classical
  let : Algebra K F := f.toAlgebra
  let V := W.baseChange F
  have : V.IsElliptic := by
    dsimp only [V]
    infer_instance
  let φ : W.toAffine.Point →+ V.toAffine.Point := baseChangePointHom F W
  let O := integers F
  have : V.IsIntegral O := isIntegral_baseChange_of_isometry f hnorm W
  let V₀ := V.integralModel O
  have hV : V₀.map (algebraMap O F) = V := baseChange_integralModel_eq O V
  obtain ⟨X,Y,hQ,hU⟩ := exists_integral_smooth_affinePoint_of_algClosed V₀
  rw [hV] at hQ hU
  have hn := (V.toAffine.equation_iff_nonsingular).mp hQ
  have hu : ∃ useX : Bool, affineComplementaryUnit V (X : F) (Y : F) useX := by
    rcases hU with hx | hy
    · exact ⟨false,hx⟩
    · exact ⟨true,hy⟩
  obtain ⟨useX,hu⟩ := hu
  have h := formalDisc_add_isometry_of_smoothAffine V X Y hn useX hu
  have hcompat (A : W.toAffine.Point) : nativeProjectiveSpecializesInfinity V (φ A) ↔
      nativeProjectiveSpecializesInfinity W A :=
    nativeProjectiveSpecializesInfinity_baseChange_iff f hnorm W A
  have hparam (A : W.toAffine.Point) : nativeZ V (φ A) = f (nativeZ W A) :=
    nativeZ_baseChangePointHom f W A
  refine ⟨?_, ?_, ?_⟩
  · intro A B hA hB
    apply (hcompat (A + B)).mp
    rw [map_add]
    exact h.1 _ _ ((hcompat A).mpr hA) ((hcompat B).mpr hB)
  · intro A hA
    apply (hcompat (-A)).mp
    rw [map_neg]
    exact h.2.1 _ ((hcompat A).mpr hA)
  · intro T A B hT hA hB
    have hm := h.2.2 (φ T) (φ A) (φ B)
      ((hcompat T).mpr hT) ((hcompat A).mpr hA) ((hcompat B).mpr hB)
    simpa only [← map_add, hparam, ← map_sub, hnorm] using hm

/-- The actual identity residue disk, descended along the same point map
used for translation isometry. The embedding is used only to prove closure;
the carrier is the intrinsic projective identity-specialization predicate. -/
def nativeFormalDisc_of_algClosed
    {K F : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] [CharZero F]
    (f : K →+* F) (hfn : ∀ x, ‖f x‖ = ‖x‖) (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsIntegral (integers K)] : AddSubgroup W.toAffine.Point where
  carrier := {P | nativeProjectiveSpecializesInfinity W P}
  zero_mem' := trivial
  add_mem' := (nativeFormalDisc_add_isometry_of_algClosed f hfn W).1 _ _
  neg_mem' := (nativeFormalDisc_add_isometry_of_algClosed f hfn W).2.1 _

variable (p : ℕ) [Fact p.Prime]

def padicNativeFormalDisc (W : WeierstrassCurve ℚ_[p])
    [W.IsElliptic] [W.IsIntegral (integers ℚ_[p])] : AddSubgroup W.toAffine.Point :=
  nativeFormalDisc_of_algClosed (algebraMap ℚ_[p] ℂ_[p]) (PadicComplex.norm_extends' p) W

end PAdicIdentityAction

end TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction
