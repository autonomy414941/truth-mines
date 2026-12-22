module
public import TruthMines.Core.NumberTheory.Arith.Local.Basic
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Ring.Ultra
public import Mathlib.Topology.Algebra.Valued.NormedValued
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The formal residue chart of a Weierstrass curve

For an integral Weierstrass equation over a complete nonarchimedean field,
the projective chart at infinity is the open unit disk in `t = -x/y`, with
`w = -1/y` given by the unique small solution to the Weierstrass equation.
Its invariant differential has unit density in this chart; the two
affine presentations agree on their domains, including in residue
characteristics 2 and 3. See Silverman, *The Arithmetic of Elliptic Curves*,
III.1, IV.1 and VII.2.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction

open WeierstrassCurve Filter Set Metric
open TruthMines.Core.NumberTheory.Arith.Local
  (integers mem_integers residue_eq_zero_iff_norm isUnit_iff_norm)
open scoped Topology Classical

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

structure NormIntegral (W : WeierstrassCurve K) : Prop where
  norm_a₁ : ‖W.a₁‖ ≤ 1
  norm_a₂ : ‖W.a₂‖ ≤ 1
  norm_a₃ : ‖W.a₃‖ ≤ 1
  norm_a₄ : ‖W.a₄‖ ≤ 1
  norm_a₆ : ‖W.a₆‖ ≤ 1

def fwLin (W : WeierstrassCurve K) (t : K) : K := W.a₁ * t + W.a₂ * t^2

def fwQuad (W : WeierstrassCurve K) (t : K) : K := W.a₃ + W.a₄ * t

def fw (W : WeierstrassCurve K) (t w : K) : K :=
  t^3 + fwLin W t * w + fwQuad W t * w^2 + W.a₆ * w^3

def fwJacobian (W : WeierstrassCurve K) (t w : K) : K :=
  1 - (fwLin W t + 2 * fwQuad W t * w + 3 * W.a₆ * w^2)

omit [CompleteSpace K] in
theorem add_norm_bound {x y : K} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖x + y‖ ≤ r :=
  (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)

omit [CompleteSpace K] in
private theorem add_norm_lt {x y : K} {r : ℝ} (hx : ‖x‖ < r) (hy : ‖y‖ < r) :
    ‖x + y‖ < r :=
  (IsUltrametricDist.norm_add_le_max x y).trans_lt (max_lt hx hy)

omit [CompleteSpace K] in
private theorem norm_one_sub_of_small {x : K} (hx : ‖x‖ < 1) : ‖1 - x‖ = 1 := by
  have h₀ : ‖(1 : K)‖ ≤ (1 : ℝ) := by simp
  have h₁ : ‖1 - x‖ ≤ (1 : ℝ) := by
    rw [sub_eq_add_neg]
    exact add_norm_bound h₀ ((norm_neg _).trans_le hx.le)
  refine le_antisymm h₁ (le_of_not_gt fun hlt ↦ ?_)
  have h : ‖(1 : K) - x + x‖ < 1 := add_norm_lt hlt hx
  rw [sub_add_cancel, norm_one] at h
  exact (lt_irrefl (1 : ℝ)) h

omit [CompleteSpace K] in
private theorem norm_fwLin_le (W : WeierstrassCurve K) (hW : NormIntegral W) {t : K}
    (ht : ‖t‖ ≤ 1) : ‖fwLin W t‖ ≤ ‖t‖ := by
  apply add_norm_bound
  · rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hW.norm_a₁
  · rw [norm_mul, norm_pow, pow_two]
    exact (mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hW.norm_a₂).trans
      (mul_le_of_le_one_right (norm_nonneg _) ht)

omit [CompleteSpace K] in
private theorem norm_fwQuad_le (W : WeierstrassCurve K) (hW : NormIntegral W) {t : K}
    (ht : ‖t‖ ≤ 1) : ‖fwQuad W t‖ ≤ 1 := by
  refine add_norm_bound hW.norm_a₃ ?_
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hW.norm_a₄).trans ht

omit [CompleteSpace K] in
/-- In the chart at infinity, the denominator of the smooth invariant-density
coefficient is a unit throughout the entire open unit bidisc. -/
theorem formalJacobian_norm (W : WeierstrassCurve K) (hW : NormIntegral W)
    {t w : K} (ht : ‖t‖ < 1) (hw : ‖w‖ < 1) : ‖fwJacobian W t w‖ = 1 := by
  apply norm_one_sub_of_small
  refine add_norm_lt (add_norm_lt ((norm_fwLin_le W hW ht.le).trans_lt ht) ?_) ?_
  · rw [norm_mul, norm_mul]
    have htwo : ‖(2 : K)‖ ≤ 1 := by simpa using IsUltrametricDist.norm_natCast_le_one K 2
    have hcoef : ‖(2 : K)‖ * ‖fwQuad W t‖ ≤ 1 :=
      (mul_le_of_le_one_left (norm_nonneg _) htwo).trans (norm_fwQuad_le W hW ht.le)
    exact (mul_le_of_le_one_left (norm_nonneg _) hcoef).trans_lt hw
  · rw [norm_mul, norm_mul, norm_pow]
    have hthree : ‖(3 : K)‖ ≤ 1 := by simpa using IsUltrametricDist.norm_natCast_le_one K 3
    have hcoef : ‖(3 : K)‖ * ‖W.a₆‖ ≤ 1 :=
      (mul_le_of_le_one_left (norm_nonneg _) hthree).trans hW.norm_a₆
    exact (mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) hcoef).trans_lt
      (pow_lt_one₀ (norm_nonneg _) hw (by decide))

omit [CompleteSpace K] in
private theorem formalW_norm (W : WeierstrassCurve K) (hW : NormIntegral W) {t w : K}
    (ht : ‖t‖ < 1) (hw : ‖w‖ < 1) (hq : fw W t w = w) : ‖w‖ = ‖t‖^3 := by
  have hsmall : ‖fwLin W t + fwQuad W t * w + W.a₆ * w^2‖ < 1 := by
    refine add_norm_lt (add_norm_lt ((norm_fwLin_le W hW ht.le).trans_lt ht) ?_) ?_
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (norm_fwQuad_le W hW ht.le)).trans_lt hw
    · rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) hW.norm_a₆).trans_lt
        (pow_lt_one₀ (norm_nonneg _) hw (by decide))
  have heq : (1 - (fwLin W t + fwQuad W t * w + W.a₆ * w^2)) * w = t^3 := by
    unfold fw at hq
    linear_combination -hq
  rw [← norm_pow, ← heq, norm_mul, norm_one_sub_of_small hsmall, one_mul]

omit [CompleteSpace K] in
theorem norm_sq_gap {x y : K} {R : ℝ} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ‖x^2 - y^2‖ ≤ R * ‖x - y‖ := by
  rw [show x^2-y^2=(x+y)*(x-y) by ring, norm_mul]
  exact mul_le_mul_of_nonneg_right (add_norm_bound hx hy) (norm_nonneg _)

omit [CompleteSpace K] in
theorem norm_cube_gap {x y : K} {R : ℝ} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ‖x^3 - y^3‖ ≤ R^2 * ‖x - y‖ := by
  rw [show x^3-y^3=(x^2+x*y+y^2)*(x-y) by ring, norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  refine add_norm_bound (add_norm_bound ?_ ?_) ?_
  · simp only [pow_two, norm_mul]
    exact mul_le_mul hx hx (norm_nonneg _) ((norm_nonneg _).trans hx)
  · rw [norm_mul, pow_two]
    exact mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx)
  · simp only [pow_two, norm_mul]
    exact mul_le_mul hy hy (norm_nonneg _) ((norm_nonneg _).trans hy)

omit [CompleteSpace K] in
private theorem formalW_contract (W : WeierstrassCurve K) (hW : NormIntegral W) {t x y : K}
    (ht : ‖t‖ ≤ 1) (hx : ‖x‖ ≤ ‖t‖^3) (hy : ‖y‖ ≤ ‖t‖^3) :
    ‖fw W t x - fw W t y‖ ≤ ‖t‖ * ‖x-y‖ := by
  let r := ‖t‖
  have hr : 0 ≤ r := norm_nonneg t
  have hr₁ : r ≤ 1 := ht
  have hr₃ : r^3 ≤ r := by
    calc
      r^3 = r * r^2 := by ring
      _ ≤ r := mul_le_of_le_one_right hr (pow_le_one₀ hr hr₁)
  have hr₆ : (r^3)^2 ≤ r := ((by
    rw [pow_two]
    exact mul_le_of_le_one_right (pow_nonneg hr _) (hr₃.trans hr₁)) : (r^3)^2 ≤ r^3).trans hr₃
  rw [show fw W t x-fw W t y =
    fwLin W t*(x-y) + fwQuad W t*(x^2-y^2) + W.a₆*(x^3-y^3) by unfold fw; ring]
  refine add_norm_bound (add_norm_bound ?_ ?_) ?_
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_fwLin_le W hW ht) (norm_nonneg _)
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_fwQuad_le W hW ht)).trans
      ((norm_sq_gap hx hy).trans (mul_le_mul_of_nonneg_right hr₃ (norm_nonneg _)))
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hW.norm_a₆).trans
      ((norm_cube_gap hx hy).trans (mul_le_mul_of_nonneg_right hr₆ (norm_nonneg _)))

/-- Every parameter in the formal disk determines precisely one point of
the actual projective Weierstrass equation with both chart coordinates small. -/
theorem formalW_existsUnique (W : WeierstrassCurve K) (hW : NormIntegral W) {t : K}
    (ht : ‖t‖ < 1) : ∃! w : K, ‖w‖ < 1 ∧ fw W t w = w := by
  let r := ‖t‖
  let B : Set K := { w | ‖w‖ ≤ r^3 }
  have hr : 0 ≤ r := norm_nonneg t
  have hR : r^3 < 1 := pow_lt_one₀ hr ht (by decide)
  have hzero : (0 : K) ∈ B := by simpa [B] using pow_nonneg hr 3
  have hBc : IsClosed B := isClosed_le continuous_norm continuous_const
  let _ : CompleteSpace B := hBc.completeSpace_coe
  let _ : Nonempty B := ⟨⟨0,hzero⟩⟩
  have hF : MapsTo (fw W t) B B := by
    intro w hw
    have hw' : ‖w‖ ≤ r^3 := hw
    have h : ‖fw W t w - fw W t 0‖ ≤ r^3 := by
      refine (formalW_contract W hW ht.le hw' hzero).trans ?_
      rw [sub_zero]
      exact (mul_le_of_le_one_left (norm_nonneg w) ht.le).trans hw'
    change ‖fw W t w‖ ≤ r^3
    have h0 : ‖fw W t 0‖ ≤ r^3 := by simp [fw, r, norm_pow]
    simpa only [sub_add_cancel] using add_norm_bound h h0
  let f : B → B := hF.restrict (fw W t) B B
  have hC : ContractingWith ⟨r,hr⟩ f := by
    refine ⟨ht, LipschitzWith.of_dist_le_mul (fun x y ↦ ?_)⟩
    change dist (fw W t x.val) (fw W t y.val) ≤ r * dist (x.val) (y.val)
    simpa only [dist_eq_norm] using formalW_contract W hW ht.le x.property y.property
  let w := ContractingWith.fixedPoint f hC
  have hwe : fw W t w.val = w.val :=
    congrArg Subtype.val (ContractingWith.fixedPoint_isFixedPt hC)
  refine ⟨w.val, ⟨w.property.trans_lt hR,hwe⟩, ?_⟩
  rintro y ⟨hy, hye⟩
  have hyn : ‖y‖ ≤ r^3 := (formalW_norm W hW ht hy hye).le
  have h := formalW_contract W hW ht.le hyn w.property
  rw [hye,hwe] at h
  by_contra hne
  have dpos : 0 < ‖y-w.val‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  exact (not_lt_of_ge h) (mul_lt_of_lt_one_left dpos ht)


omit [IsUltrametricDist K] [CompleteSpace K] in
/-- A finite native affine point specializes to infinity in projective
coordinates exactly when its Y coordinate can be normalized to a unit
and the other two coordinates are in the maximal ideal. -/
theorem reduces_infinity_affine_iff {x y : K} :
    (∃ u : K, ‖u*x‖ < 1 ∧ ‖u*y‖ = 1 ∧ ‖u‖ < 1) ↔ 1 < ‖y‖ ∧ ‖x‖ < ‖y‖ := by
  constructor
  · rintro ⟨u,hux,huy,hu⟩
    rw [norm_mul] at hux huy
    have hu0 : 0 < ‖u‖ := by
      by_contra! h
      have hu' := le_antisymm h (norm_nonneg u)
      rw [hu',zero_mul] at huy
      exact zero_ne_one huy
    exact ⟨(mul_lt_mul_iff_of_pos_left hu0).mp (by rw [mul_one,huy]; exact hu),
      (mul_lt_mul_iff_of_pos_left hu0).mp (huy.symm ▸ hux)⟩
  · rintro ⟨hy,hxy⟩
    have hy0 : 0 < ‖y‖ := zero_lt_one.trans hy
    refine ⟨y⁻¹, ?_, ?_, ?_⟩
    · rw [norm_mul,norm_inv, mul_comm, ← div_eq_mul_inv]
      exact (div_lt_one hy0).mpr hxy
    · rw [norm_mul,norm_inv, inv_mul_cancel₀ hy0.ne']
    · rw [norm_inv, inv_eq_one_div]
      exact (div_lt_one hy0).mpr hy

def nativeReducesInfinity (W : WeierstrassCurve K) : W.toAffine.Point → Prop
  | .zero => True
  | .some x y _ => ∃ u : K, ‖u*x‖ < 1 ∧ ‖u*y‖ = 1 ∧ ‖u‖ < 1

def nativeZ (W : WeierstrassCurve K) : W.toAffine.Point → K
  | .zero => 0
  | .some x y _ => -(x / y)

def nativeW (W : WeierstrassCurve K) : W.toAffine.Point → K
  | .zero => 0
  | .some _ y _ => -(y⁻¹)

omit [IsUltrametricDist K] [CompleteSpace K] in
/-- The ordinary projective chart at infinity rewrites the affine
Weierstrass equation as the fixed-point equation in its coordinates. -/
theorem nativeEquation_chart_iff (W : WeierstrassCurve K) {t w : K} (hw : w ≠ 0) :
    W.toAffine.Equation (t/w) (-(w⁻¹)) ↔ fw W t w = w := by
  rw [Affine.equation_iff']
  have hmul : w^3 * ((-(w⁻¹))^2 + W.a₁*(t/w)*(-(w⁻¹)) + W.a₃*(-(w⁻¹)) -
      ((t/w)^3 + W.a₂*(t/w)^2 + W.a₄*(t/w)+ W.a₆)) = w - fw W t w := by
    unfold fw fwLin fwQuad
    field_simp [hw]; ring
  constructor
  · intro h
    have hh : w - fw W t w = 0 := by rw [← hmul,h,mul_zero]
    exact (sub_eq_zero.mp hh).symm
  · intro h
    exact (mul_eq_zero.mp (by rw [hmul,h,sub_self])).resolve_left (pow_ne_zero 3 hw)

omit [IsUltrametricDist K] [CompleteSpace K] in
private theorem infinity_coords_recover {x y : K} (hy : y ≠ 0) :
    (-(x/y))/(-(y⁻¹))=x ∧ -((-(y⁻¹))⁻¹)=y := by
  constructor
  · field_simp [hy]
  · simp

omit [IsUltrametricDist K] [CompleteSpace K] in
theorem nativeChart_small_fixed (W : WeierstrassCurve K) {P : W.toAffine.Point}
    (hP : nativeReducesInfinity W P) :
    ‖nativeZ W P‖ < 1 ∧ ‖nativeW W P‖ < 1 ∧ fw W (nativeZ W P) (nativeW W P) = nativeW W P := by
  cases P with
  | zero => simp [nativeZ,nativeW,fw,fwLin,fwQuad]
  | some x y hNS =>
    have hy : 1 < ‖y‖ ∧ ‖x‖ < ‖y‖ := reduces_infinity_affine_iff.mp hP
    have hy₀ : 0 < ‖y‖ := zero_lt_one.trans hy.1
    have hy' : y ≠ 0 := norm_pos_iff.mp hy₀
    have hw' : -(y⁻¹) ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hy')
    have hxw := infinity_coords_recover (x := x) hy'
    refine ⟨?_, ?_, ?_⟩
    · change ‖-(x/y)‖ < 1
      rw [norm_neg,norm_div]
      exact (div_lt_one hy₀).mpr hy.2
    · change ‖-(y⁻¹)‖ < 1
      rw [norm_neg,norm_inv,inv_eq_one_div]
      exact (div_lt_one hy₀).mpr hy.1
    · change fw W (-(x/y)) (-(y⁻¹)) = -(y⁻¹)
      apply (nativeEquation_chart_iff W hw').mp
      rw [hxw.1,hxw.2]
      exact ((Affine.nonsingular_iff' (W := W.toAffine) x y).mp hNS).1


omit [CompleteSpace K] in
/-- On the open infinity chart the norm of the second coordinate is the
cube of the norm of the formal parameter. -/
theorem nativeW_norm_of_reducesInfinity (W : WeierstrassCurve K) (hW : NormIntegral W)
    {P : W.toAffine.Point} (hP : nativeReducesInfinity W P) :
    ‖nativeW W P‖ = ‖nativeZ W P‖ ^ 3 := by
  obtain ⟨hz, hw, hfix⟩ := nativeChart_small_fixed W hP
  exact formalW_norm W hW hz hw hfix

omit [IsUltrametricDist K] [CompleteSpace K] in
private theorem nativeChart_pair_inj (W : WeierstrassCurve K) {P Q : W.toAffine.Point}
    (hP : nativeReducesInfinity W P) (hQ : nativeReducesInfinity W Q)
    (hz : nativeZ W P = nativeZ W Q) (hw : nativeW W P = nativeW W Q) : P = Q := by
  cases P with
  | zero =>
    cases Q with
    | zero => rfl
    | some x y h =>
      have hy : y ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans
        (reduces_infinity_affine_iff.mp hQ).1)
      change 0 = -(y⁻¹) at hw
      exact (neg_ne_zero.mpr (inv_ne_zero hy) hw.symm).elim
  | some x y h =>
    have hy : y ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans
      (reduces_infinity_affine_iff.mp hP).1)
    cases Q with
    | zero =>
      change -(y⁻¹) = 0 at hw
      exact (neg_ne_zero.mpr (inv_ne_zero hy) hw).elim
    | some x' y' h' =>
      change -(y⁻¹) = -(y'⁻¹) at hw
      have heqy : y=y' := inv_injective (neg_injective hw)
      subst y'
      change -(x/y)=-(x'/y) at hz
      have heqx : x=x' := calc
        x = (x/y)*y := (div_mul_cancel₀ _ hy).symm
        _ = (x'/y)*y := congrArg (· * y) (neg_injective hz)
        _ = x' := div_mul_cancel₀ _ hy
      subst x'
      rfl

/-- The open formal disk parametrizes the actual native points that reduce
to infinity under the projective unit-coordinate normalization. -/
private theorem existsUnique_nativePoint_of_formal_parameter (W : WeierstrassCurve K)
    [W.IsElliptic] (hW : NormIntegral W) {t : K} (ht : ‖t‖ < 1) :
    ∃! P : W.toAffine.Point, nativeReducesInfinity W P ∧ nativeZ W P = t := by
  obtain ⟨w, ⟨hw,hq⟩, huniq⟩ := formalW_existsUnique W hW ht
  have hp : ∃ P : W.toAffine.Point, nativeReducesInfinity W P ∧ nativeZ W P=t ∧ nativeW W P=w := by
    by_cases hw0 : w = 0
    · have ht3 : t^3 = 0 := by simpa [hw0, fw] using hq
      have ht0 : t = 0 := by by_contra ht'; exact pow_ne_zero 3 ht' ht3
      exact ⟨.zero, trivial, ht0.symm, hw0.symm⟩
    · let P : W.toAffine.Point := .some (t/w) (-(w⁻¹))
        (W.toAffine.equation_iff_nonsingular.mp ((nativeEquation_chart_iff W hw0).mpr hq))
      have hwp : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      refine ⟨P, ?_, ?_, ?_⟩
      · dsimp only [P,nativeReducesInfinity]
        apply reduces_infinity_affine_iff.mpr
        rw [norm_div,norm_neg,norm_inv,inv_eq_one_div]
        exact ⟨(one_lt_div hwp).mpr hw, (div_lt_div_iff_of_pos_right hwp).mpr ht⟩
      · change -((t/w)/(-(w⁻¹)))=t
        field_simp [hw0]
      · change -((-(w⁻¹))⁻¹)=w
        simp
  obtain ⟨P, hP, hz, hwp⟩ := hp
  refine ⟨P, ⟨hP,hz⟩, ?_⟩
  rintro Q ⟨hQ,hzq⟩
  apply nativeChart_pair_inj W hQ hP (hzq.trans hz.symm)
  have hQ' := nativeChart_small_fixed W hQ
  have hh : nativeW W Q = w :=
    huniq _ ⟨hQ'.2.1, by rw [← hzq]; exact hQ'.2.2⟩
  exact hh.trans hwp.symm

def affineGradientY {A : Type*} [CommRing A] (W : WeierstrassCurve A) (x y : A) : A := 2*y+W.a₁*x+W.a₃

def affineGradientX {A : Type*} [CommRing A] (W : WeierstrassCurve A) (x y : A) : A :=
  W.a₁*y-(3*x^2+2*W.a₂*x+W.a₄)

omit [IsUltrametricDist K] [CompleteSpace K] in
/-- Under x=t/w and y=-1/w, the projective chart gradient identifies the
invariant differential denominator without dividing by 2 or 3. -/
private theorem formalJacobian_as_affine_gradient (W : WeierstrassCurve K) {t w : K}
    (hw : w ≠ 0) (hcurve : fw W t w = w) :
    fwJacobian W t w =
      w * (affineGradientY W (t/w) (-(w⁻¹)) - t * affineGradientX W (t/w) (-(w⁻¹))) := by
  have hpoly : fwJacobian W t w * w -
      (w * (affineGradientY W (t/w) (-(w⁻¹)) - t * affineGradientX W (t/w) (-(w⁻¹)))) * w
      = -3 * (fw W t w - w) := by
    unfold fwJacobian affineGradientY affineGradientX fw fwLin fwQuad
    field_simp [hw]; ring
  rw [hcurve,sub_self,mul_zero] at hpoly
  exact mul_right_cancel₀ hw (sub_eq_zero.mp hpoly)

def formalDiscW (W : WeierstrassCurve K) (hW : NormIntegral W) (t : K) : K :=
  if ht : ‖t‖ < 1 then (formalW_existsUnique W hW ht).exists.choose else 0

theorem formalDiscW_spec (W : WeierstrassCurve K) (hW : NormIntegral W)
    {t : K} (ht : ‖t‖ < 1) :
    ‖formalDiscW W hW t‖ < 1 ∧ fw W t (formalDiscW W hW t) = formalDiscW W hW t := by
  simp only [formalDiscW, dite_eq_left ht]
  exact (formalW_existsUnique W hW ht).exists.choose_spec

/-- The t partial of w - RHS in the projective chart Y = -1. -/
def fwParamPartial (W : WeierstrassCurve K) (t w : K) : K :=
  -(3*t^2 + W.a₁*w + 2*W.a₂*t*w + W.a₄*w^2)

omit [IsUltrametricDist K] [CompleteSpace K] in
private theorem formalParamPartial_as_affine_gradient (W : WeierstrassCurve K)
    {t w : K} (hw : w ≠ 0) :
    fwParamPartial W t w = w^2 * affineGradientX W (t/w) (-(w⁻¹)) := by
  unfold fwParamPartial affineGradientX
  field_simp [hw]; ring

omit [IsUltrametricDist K] [CompleteSpace K] in
/-- Both presentations of the affine differential have the same regular
projective representative dt / (∂(w-RHS)/∂w), including in characteristic 2 and 3. -/
private theorem formalDifferential_compat (W : WeierstrassCurve K)
    {t w dt dw : K} (hw : w ≠ 0) (hcurve : fw W t w = w)
    (htan : fwParamPartial W t w * dt + fwJacobian W t w * dw = 0) :
    fwJacobian W t w * (dt / w - t * dw / w^2) =
        affineGradientY W (t/w) (-(w⁻¹)) * dt ∧
    fwJacobian W t w * (dw / w^2) =
        -affineGradientX W (t/w) (-(w⁻¹)) * dt := by
  let a := affineGradientX W (t/w) (-(w⁻¹))
  let b := affineGradientY W (t/w) (-(w⁻¹))
  rw [formalParamPartial_as_affine_gradient W hw] at htan
  change w^2 * a * dt + fwJacobian W t w * dw = 0 at htan
  have hj : fwJacobian W t w = w * (b - t * a) :=
    formalJacobian_as_affine_gradient W hw hcurve
  change fwJacobian W t w * (dt / w - t * dw / w^2) = b * dt ∧
    fwJacobian W t w * (dw / w^2) = -a * dt
  constructor
  · rw [hj] at htan ⊢
    have ht' : w * a * dt + (b - t * a) * dw = 0 := by
      apply mul_left_cancel₀ hw
      rw [mul_zero]
      linear_combination htan
    field_simp [hw]
    linear_combination -t * ht'
  · field_simp [hw]
    linear_combination htan


private def fwDifferenceDenom (W : WeierstrassCurve K) (t u v : K) : K :=
  1 - (fwLin W t + fwQuad W t * (u+v) + W.a₆ * (u^2+u*v+v^2))

private def fwDifferenceNumer (W : WeierstrassCurve K) (s t u : K) : K :=
  s^2 + s*t + t^2 + W.a₁*u + W.a₂*(s+t)*u + W.a₄*u^2

omit [IsUltrametricDist K] [CompleteSpace K] in
private theorem fwDifference_eq (W : WeierstrassCurve K) {s t u v : K}
    (hu : fw W s u = u) (hv : fw W t v = v) :
    (u-v) * fwDifferenceDenom W t u v = (s-t) * fwDifferenceNumer W s t u := by
  unfold fwDifferenceDenom fwDifferenceNumer fw fwLin fwQuad at *
  linear_combination -hu + hv

omit [IsUltrametricDist K] [CompleteSpace K] in
private theorem norm_mul_lt_one_of_small {x y : K} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    ‖x*y‖ < 1 := by
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hx.le).trans_lt hy

omit [IsUltrametricDist K] [CompleteSpace K] in
private theorem norm_mul_le_one_of_le {x y : K} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖x*y‖ ≤ 1 := by
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans hy

omit [CompleteSpace K] in
private theorem fwDifferenceDenom_norm (W : WeierstrassCurve K) (hW : NormIntegral W)
    {t u v : K} (ht : ‖t‖ < 1) (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) :
    ‖fwDifferenceDenom W t u v‖ = 1 := by
  apply norm_one_sub_of_small
  refine add_norm_lt (add_norm_lt ((norm_fwLin_le W hW ht.le).trans_lt ht) ?_) ?_
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_fwQuad_le W hW ht.le)).trans_lt
      (add_norm_lt hu hv)
  · have hsq {x : K} (hx : ‖x‖ < 1) : ‖x^2‖ < 1 := by
      simpa [pow_two] using norm_mul_lt_one_of_small hx hx
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hW.norm_a₆).trans_lt
      (add_norm_lt (add_norm_lt (hsq hu) (norm_mul_lt_one_of_small hu hv)) (hsq hv))

omit [CompleteSpace K] in
private theorem fwDifferenceNumer_norm (W : WeierstrassCurve K) (hW : NormIntegral W)
    {s t u : K} (hs : ‖s‖ < 1) (ht : ‖t‖ < 1) (hu : ‖u‖ < 1) :
    ‖fwDifferenceNumer W s t u‖ ≤ 1 := by
  have hsq {x : K} (hx : ‖x‖ ≤ 1) : ‖x^2‖ ≤ 1 := by
    simpa [pow_two] using norm_mul_le_one_of_le hx hx
  unfold fwDifferenceNumer
  refine add_norm_bound (add_norm_bound (add_norm_bound (add_norm_bound (add_norm_bound
    (hsq hs.le) (norm_mul_le_one_of_le hs.le ht.le)) (hsq ht.le))
    (norm_mul_le_one_of_le hW.norm_a₁ hu.le)) ?_) ?_
  · exact norm_mul_le_one_of_le (norm_mul_le_one_of_le hW.norm_a₂
      (add_norm_bound hs.le ht.le)) hu.le
  · exact norm_mul_le_one_of_le hW.norm_a₄ (hsq hu.le)

private theorem formalDiscW_lipschitz (W : WeierstrassCurve K) (hW : NormIntegral W) :
    LipschitzOnWith 1 (formalDiscW W hW) ({t | ‖t‖ < 1} : Set K) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro s hs t ht
  have hu := formalDiscW_spec W hW hs
  have hv := formalDiscW_spec W hW ht
  have he := congrArg (fun x : K => ‖x‖) (fwDifference_eq W hu.2 hv.2)
  change ‖(formalDiscW W hW s - formalDiscW W hW t) *
    fwDifferenceDenom W t (formalDiscW W hW s) (formalDiscW W hW t)‖ =
    ‖(s - t) * fwDifferenceNumer W s t (formalDiscW W hW s)‖ at he
  rw [norm_mul, norm_mul, fwDifferenceDenom_norm W hW ht hu.1 hv.1, mul_one] at he
  simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using
    he.trans_le (mul_le_of_le_one_right (norm_nonneg _) (fwDifferenceNumer_norm W hW hs ht hu.1))

/-- The chosen solution is differentiable on the open disk, with the
derivative of the actual graph, not a formal-series proxy. -/
theorem formalDiscW_hasDerivAt (W : WeierstrassCurve K) (hW : NormIntegral W)
    {t : K} (ht : ‖t‖ < 1) :
    HasDerivAt (formalDiscW W hW)
      (-fwParamPartial W t (formalDiscW W hW t) / fwJacobian W t (formalDiscW W hW t)) t := by
  let f := formalDiscW W hW
  let D : Set K := {x | ‖x‖ < 1}
  have hD : IsOpen D := isOpen_lt continuous_norm continuous_const
  have htD : t ∈ D := ht
  have hD_nhds : D ∈ 𝓝 t := hD.mem_nhds htD
  have hc : ContinuousAt f t :=
    ((formalDiscW_lipschitz W hW).continuousOn t htD).continuousAt hD_nhds
  have huv := formalDiscW_spec W hW ht
  have hn : ContinuousAt (fun s => fwDifferenceNumer W s t (f s)) t := by
    unfold fwDifferenceNumer
    fun_prop
  have hd : ContinuousAt (fun s => fwDifferenceDenom W t (f s) (f t)) t := by
    unfold fwDifferenceDenom
    fun_prop
  have hn' : fwDifferenceNumer W t t (f t) = -fwParamPartial W t (f t) := by
    unfold fwDifferenceNumer fwParamPartial
    ring
  have hj : fwDifferenceDenom W t (f t) (f t) = fwJacobian W t (f t) := by
    unfold fwDifferenceDenom fwJacobian
    ring
  have hz : fwDifferenceDenom W t (f t) (f t) ≠ 0 := by
    apply norm_pos_iff.mp
    rw [fwDifferenceDenom_norm W hW ht huv.1 huv.1]
    exact zero_lt_one
  have hlim : Tendsto (fun s => fwDifferenceNumer W s t (f s) /
    fwDifferenceDenom W t (f s) (f t)) (𝓝 t)
    (𝓝 (fwDifferenceNumer W t t (f t) / fwDifferenceDenom W t (f t) (f t))) :=
    (hn.div hd hz).tendsto
  rw [hn', hj] at hlim
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply (hlim.mono_left nhdsWithin_le_nhds).congr'
  have hEv : ∀ᶠ s in 𝓝[≠] t, s ∈ D :=
    (show 𝓝[≠] t ≤ 𝓝 t from nhdsWithin_le_nhds) hD_nhds
  filter_upwards [hEv, (self_mem_nhdsWithin : {t}ᶜ ∈ 𝓝[≠] t)] with s hs hst
  change ‖s‖ < 1 at hs
  have hst' : s ≠ t := by simpa using hst
  have hus := formalDiscW_spec W hW hs
  have hzd : fwDifferenceDenom W t (f s) (f t) ≠ 0 := by
    apply norm_pos_iff.mp
    rw [fwDifferenceDenom_norm W hW ht hus.1 huv.1]
    exact zero_lt_one
  rw [slope_def_field]
  field_simp [sub_ne_zero.mpr hst', hzd]
  simpa only [mul_comm] using (fwDifference_eq W hus.2 huv.2).symm


/-- On the punctured infinity disk the regular differential is the
pullback of the original invariant differential in either affine presentation. -/
theorem nativeAffineChart_hasDerivAt (W : WeierstrassCurve K) (hW : NormIntegral W)
    {t : K} (ht : ‖t‖ < 1) (htn : t ≠ 0) :
    ∃ dx dy : K,
      HasDerivAt (fun u => u / formalDiscW W hW u) dx t ∧
      HasDerivAt (fun u => -((formalDiscW W hW u)⁻¹)) dy t ∧
      fwJacobian W t (formalDiscW W hW t) * dx =
        affineGradientY W (t / formalDiscW W hW t) (-(formalDiscW W hW t)⁻¹) ∧
      fwJacobian W t (formalDiscW W hW t) * dy =
        -affineGradientX W (t / formalDiscW W hW t) (-(formalDiscW W hW t)⁻¹) := by
  let f := formalDiscW W hW
  let w := f t
  let J := fwJacobian W t w
  let dw := -fwParamPartial W t w / J
  have hs := formalDiscW_spec W hW ht
  have hw : w ≠ 0 := by
    apply norm_pos_iff.mp
    change 0 < ‖formalDiscW W hW t‖
    rw [formalW_norm W hW ht hs.1 hs.2]
    exact pow_pos (norm_pos_iff.mpr htn) _
  have hJ : J ≠ 0 := by
    apply norm_pos_iff.mp
    change 0 < ‖fwJacobian W t (formalDiscW W hW t)‖
    rw [formalJacobian_norm W hW ht hs.1]
    exact zero_lt_one
  have hf : HasDerivAt f dw t := formalDiscW_hasDerivAt W hW ht
  obtain ⟨hx,hy⟩ := formalDifferential_compat W hw hs.2 (dt := 1) (dw := dw) (by
    change fwParamPartial W t w * 1 + J * (-fwParamPartial W t w / J) = 0
    field_simp [hJ]
    ring)
  refine ⟨1/w-t*dw/w^2, dw/w^2, ?_, ?_, ?_, ?_⟩
  · have hd := (hasDerivAt_id t).div hf hw
    convert hd using 1
    · rfl
    · change 1/w-t*dw/w^2 = (1*w - t*dw)/w^2
      field_simp [hw]
  · have hd := (hf.inv hw).neg
    convert hd using 1
    change dw/w^2 = -((-dw)/w^2)
    ring
  · simpa only [mul_one] using hx
  · simpa only [mul_one] using hy

section NativeResidue

open IsLocalRing

local notation "O" => integers K

/-- Genuine projective reduction to [0:1:0], expressed in the existing
valuation subring and its actual residue field. -/
def nativeProjectiveSpecializesInfinity (W : WeierstrassCurve K) : W.toAffine.Point → Prop
  | .zero => True
  | .some x y _ =>
    ∃ (u : K) (X Y Z : O),
      (X : K) = u*x ∧ (Y : K) = u*y ∧ (Z : K) = u ∧
      residue O X=0 ∧ residue O Y≠0 ∧ residue O Z=0

omit [CompleteSpace K] in
theorem nativeProjectiveSpecializesInfinity_iff (W : WeierstrassCurve K)
    (P : W.toAffine.Point) :
    nativeProjectiveSpecializesInfinity W P ↔ nativeReducesInfinity W P := by
  cases P with
  | zero => rfl
  | some x y h =>
    constructor
    · rintro ⟨u,X,Y,Z,hX,hY,hZ,hx,hy,hz⟩
      have hYnorm : ‖(Y : K)‖ = 1 :=
        le_antisymm (mem_integers.mp Y.property)
          (le_of_not_gt fun hh ↦ hy ((residue_eq_zero_iff_norm (x := Y)).mpr hh))
      exact ⟨u, (by rw [← hX]; exact (residue_eq_zero_iff_norm (x := X)).mp hx),
        (by rwa [← hY]), (by rw [← hZ]; exact (residue_eq_zero_iff_norm (x := Z)).mp hz)⟩
    · rintro ⟨u, hx, hy, hz⟩
      let X : O := ⟨u*x, mem_integers.mpr hx.le⟩
      let Y : O := ⟨u*y, mem_integers.mpr hy.le⟩
      let Z : O := ⟨u, mem_integers.mpr hz.le⟩
      refine ⟨u,X,Y,Z,rfl,rfl,rfl,(residue_eq_zero_iff_norm (x := X)).mpr hx, ?_,
        (residue_eq_zero_iff_norm (x := Z)).mpr hz⟩
      intro h0
      exact (not_lt_of_ge hy.ge) ((residue_eq_zero_iff_norm (x := Y)).mp h0)

private theorem existsUnique_nativeSpecializationKernel_parameter (W : WeierstrassCurve K)
    [W.IsElliptic] (hW : NormIntegral W) {t : K} (ht : ‖t‖ < 1) :
    ∃! P : W.toAffine.Point, nativeProjectiveSpecializesInfinity W P ∧ nativeZ W P = t := by
  simp only [nativeProjectiveSpecializesInfinity_iff]
  exact existsUnique_nativePoint_of_formal_parameter W hW ht


omit [CompleteSpace K] in
theorem normIntegral_of_isIntegral (W : WeierstrassCurve K)
    [WeierstrassCurve.IsIntegral O W] : NormIntegral W := by
  constructor
  · rw [← WeierstrassCurve.integralModel_a₁_eq O W]
    exact mem_integers.mp (W.integralModel O).a₁.property
  · rw [← WeierstrassCurve.integralModel_a₂_eq O W]
    exact mem_integers.mp (W.integralModel O).a₂.property
  · rw [← WeierstrassCurve.integralModel_a₃_eq O W]
    exact mem_integers.mp (W.integralModel O).a₃.property
  · rw [← WeierstrassCurve.integralModel_a₄_eq O W]
    exact mem_integers.mp (W.integralModel O).a₄.property
  · rw [← WeierstrassCurve.integralModel_a₆_eq O W]
    exact mem_integers.mp (W.integralModel O).a₆.property

theorem nativeSpecializationKernel_parameter (W : WeierstrassCurve K)
    [W.IsElliptic] [WeierstrassCurve.IsIntegral O W] (t : O)
    (ht : t ∈ maximalIdeal O) :
    ∃! P : W.toAffine.Point, nativeProjectiveSpecializesInfinity W P ∧ nativeZ W P = (t : K) :=
  existsUnique_nativeSpecializationKernel_parameter W (normIntegral_of_isIntegral W)
    ((residue_eq_zero_iff_norm (x := t)).mp ((IsLocalRing.residue_eq_zero_iff t).mpr ht))

end NativeResidue

end TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction
