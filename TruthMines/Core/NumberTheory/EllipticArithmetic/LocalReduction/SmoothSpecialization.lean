module
public import TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction.InfinityChart
import TruthMines.Core.NumberTheory.Arith.Local.Adic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Smooth projective specialization on native Weierstrass points

Specialization is defined using primitive homogeneous coordinates on the
native Mathlib points. In either affine chart a unit partial derivative
lifts a smooth residue point uniquely once the other coordinate is fixed.
This gives a surjection onto the smooth points of the minimal reduction,
with the chart at infinity describing its identity fiber. The domain here
is a set of points, not a separately postulated group.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction

open WeierstrassCurve Filter Set Metric
open TruthMines.Core.NumberTheory.Arith.Local
  (integers mem_integers exists_simple_lift eq_of_simple)
open scoped Topology Classical

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

section NativeResidue

open IsLocalRing Polynomial

local notation "O" => integers K

def affineError {A : Type*} [CommRing A] (V : WeierstrassCurve A) (x y : A) : A :=
  y^2+V.a₁*x*y+V.a₃*y - (x^3+V.a₂*x^2+V.a₄*x+V.a₆)

theorem affineError_zero_iff {A : Type*} [CommRing A] (V : WeierstrassCurve A) (x y : A) :
    affineError V x y = 0 ↔ V.toAffine.Equation x y :=
  (V.toAffine.equation_iff' x y).symm

omit [CompleteSpace K] in
/-- In an integral Weierstrass equation, an integral affine x-coordinate
forces the y-coordinate to be integral, regardless of residue characteristic. -/
theorem norm_y_le_one_of_integral_x (W : WeierstrassCurve K) (hW : NormIntegral W)
    {x y : K} (hP : W.toAffine.Equation x y) (hx : ‖x‖ ≤ 1) : ‖y‖ ≤ 1 := by
  have hEq := (affineError_zero_iff W x y).mpr hP
  have eq : y^2 + (W.a₁*x + W.a₃)*y = x^3 + (W.a₂*x^2 + W.a₄*x + W.a₆) := by
    unfold affineError at hEq
    linear_combination hEq
  by_contra! hy
  have hcoef : ‖W.a₁*x + W.a₃‖ ≤ 1 := add_norm_bound
    (by rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hW.norm_a₁).trans hx) hW.norm_a₃
  have hsmall : ‖(W.a₁*x + W.a₃)*y‖ < ‖y^2‖ := by
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_left (norm_nonneg _) hcoef).trans_lt (by nlinarith)
  have hb : ‖y^2 + (W.a₁*x + W.a₃)*y‖ = ‖y‖ ^ 2 := by
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hsmall.ne.symm,
      max_eq_left hsmall.le, norm_pow]
  have hR : ‖x^3 + (W.a₂*x^2 + W.a₄*x + W.a₆)‖ ≤ 1 := by
    apply add_norm_bound (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx)
    apply add_norm_bound _ hW.norm_a₆
    apply add_norm_bound
    · rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_left (by positivity) hW.norm_a₂).trans (pow_le_one₀ (norm_nonneg _) hx)
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hW.norm_a₄).trans hx
  rw [← eq, hb] at hR
  nlinarith

theorem affineError_map {A B : Type*} [CommRing A] [CommRing B] (g : A →+* B)
    (V : WeierstrassCurve A) (x y : A) :
    g (affineError V x y) = affineError (V.map g) (g x) (g y) := by simp [affineError]

theorem affineGradientX_map {A B : Type*} [CommRing A] [CommRing B] (g : A →+* B)
    (V : WeierstrassCurve A) (x y : A) :
    g (affineGradientX V x y) = affineGradientX (V.map g) (g x) (g y) := by
  simp [affineGradientX, show g (3 : A) = 3 from map_natCast g 3,
    show g (2 : A) = 2 from map_natCast g 2]

theorem affineGradientY_map {A B : Type*} [CommRing A] [CommRing B] (g : A →+* B)
    (V : WeierstrassCurve A) (x y : A) :
    g (affineGradientY V x y) = affineGradientY (V.map g) (g x) (g y) := by
  simp [affineGradientY, show g (2 : A) = 2 from map_natCast g 2]


/-- This packages the two existing Core Hensel lemmas in the form used
by the coordinate charts. Its proof performs no independent lifting. -/
private theorem existsUnique_monic_simple_lift {R : Type*} [CommRing R] [HenselianLocalRing R]
    {f : Polynomial R} (hf : f.Monic) (r : ResidueField R) (hroot : aeval r f = 0)
    (hnz : aeval r f.derivative ≠ 0) : ∃! z : R, residue R z = r ∧ f.eval z = 0 := by
  obtain ⟨z,hz,hr⟩ := exists_simple_lift hf r hroot hnz
  have hunit : IsUnit (f.derivative.eval z) := by
    apply (residue_ne_zero_iff_isUnit _).mp
    rw [← eval₂_at_apply, hr]
    exact hnz
  exact ⟨z,⟨hr,hz⟩, fun y hy =>
    (eq_of_simple hz hy.2 (hr.trans hy.1.symm) hunit).symm⟩

/-- The Y-unramified residue disk is parameterized by the exact X residue
fiber. Both the equation and the residue constraints are native. -/
theorem affineSmooth_chartY (V : WeierstrassCurve O) {xbar ybar : ResidueField O}
    (he : (V.map (residue O)).toAffine.Equation xbar ybar)
    (hg : affineGradientY (V.map (residue O)) xbar ybar ≠ 0) (x : O) (hx : residue O x = xbar) :
    ∃! y : O, residue O y = ybar ∧ V.toAffine.Equation x y := by
  let f : Polynomial O := X^2 + (C (V.a₁*x + V.a₃)*X + C (-(x^3+V.a₂*x^2+V.a₄*x+V.a₆)))
  have hf : f.Monic := by
    dsimp only [f]
    apply monic_X_pow_add
    compute_degree!
  have hroot : aeval ybar f = 0 := by
    change f.eval₂ (residue O) ybar = 0
    calc
      _ = affineError (V.map (residue O)) xbar ybar := by simp [f,affineError,hx,eval₂_pow]; ring
      _ = 0 := (affineError_zero_iff _ _ _).mpr he
  have hnz : aeval ybar f.derivative ≠ 0 := by
    change f.derivative.eval₂ (residue O) ybar ≠ 0
    have hder : f.derivative.eval₂ (residue O) ybar =
        affineGradientY (V.map (residue O)) xbar ybar := by
      simp [f, affineGradientY, hx, derivative_pow, map_ofNat]; ring
    rwa [hder]
  have heval (y : O) : f.eval y = 0 ↔ V.toAffine.Equation x y := by
    rw [← affineError_zero_iff]
    have hv : f.eval y = affineError V x y := by simp [f,affineError]; ring
    rw [hv]
  obtain ⟨z,hz,huniq⟩ := existsUnique_monic_simple_lift hf ybar hroot hnz
  exact ⟨z,⟨hz.1,(heval z).mp hz.2⟩, fun y hy =>
    huniq y ⟨hy.1,(heval y).mpr hy.2⟩⟩

/-- The X-unramified residue disk is parameterized by the exact Y residue
fiber, so vertical tangent charts and residue characteristics 2 and 3
are included. -/
theorem affineSmooth_chartX (V : WeierstrassCurve O) {xbar ybar : ResidueField O}
    (he : (V.map (residue O)).toAffine.Equation xbar ybar)
    (hg : affineGradientX (V.map (residue O)) xbar ybar ≠ 0) (y : O) (hy : residue O y = ybar) :
    ∃! x : O, residue O x = xbar ∧ V.toAffine.Equation x y := by
  let f : Polynomial O := X^3 + (C V.a₂ * X^2 + C (V.a₄ - V.a₁*y)*X + C (V.a₆ - y^2 - V.a₃*y))
  have hf : f.Monic := by
    dsimp only [f]
    apply monic_X_pow_add
    compute_degree!
  have hroot : aeval xbar f = 0 := by
    change f.eval₂ (residue O) xbar = 0
    calc
      _ = -affineError (V.map (residue O)) xbar ybar := by simp [f,affineError,hy,eval₂_pow]; ring
      _ = 0 := by rw [(affineError_zero_iff _ _ _).mpr he, neg_zero]
  have hnz : aeval xbar f.derivative ≠ 0 := by
    change f.derivative.eval₂ (residue O) xbar ≠ 0
    have hder : f.derivative.eval₂ (residue O) xbar =
        -affineGradientX (V.map (residue O)) xbar ybar := by
      simp [f, affineGradientX, hy, derivative_pow, eval₂_pow, map_ofNat]; ring
    rw [hder]
    exact neg_ne_zero.mpr hg
  have heval (x : O) : f.eval x = 0 ↔ V.toAffine.Equation x y := by
    rw [← affineError_zero_iff]
    have hv : f.eval x = -affineError V x y := by simp [f,affineError]; ring
    rw [hv,neg_eq_zero]
  obtain ⟨z,hz,huniq⟩ := existsUnique_monic_simple_lift hf xbar hroot hnz
  exact ⟨z,⟨hz.1,(heval z).mp hz.2⟩, fun x hx =>
    huniq x ⟨hx.1,(heval x).mpr hx.2⟩⟩

omit [CompleteSpace K] in
theorem nativePoint_nonsingular_of_integral_equation (W : WeierstrassCurve K)
    [W.IsElliptic] [WeierstrassCurve.IsIntegral O W] {x y : O}
    (he : (W.integralModel O).toAffine.Equation x y) :
    W.toAffine.Nonsingular (x : K) (y : K) := by
  apply (W.toAffine.equation_iff_nonsingular).mp
  apply (affineError_zero_iff W _ _).mp
  have hh := congrArg (algebraMap O K) ((affineError_zero_iff (W.integralModel O) x y).mpr he)
  rw [map_zero, affineError_map] at hh
  have hW : (W.integralModel O).map (algebraMap O K) = W := baseChange_integralModel_eq O W
  rwa [hW] at hh

section SmoothSpecialization

variable [IsDiscreteValuationRing (integers K)]

/-- Projective specialization to an actual smooth point of the chosen
minimal reduction, allowing all reduction types. -/
def nativeSmoothSpecializes (W : WeierstrassCurve K) [W.IsMinimal O] :
    W.toAffine.Point → (W.reduction O).toAffine.Point → Prop
  | .zero, .zero => True
  | .zero, .some _ _ _ => False
  | .some x y h, .zero => nativeProjectiveSpecializesInfinity W (.some x y h)
  | .some x y _, .some xbar ybar _ =>
      ∃ X Y : O, (X : K) = x ∧ (Y : K) = y ∧ residue O X = xbar ∧ residue O Y = ybar

theorem nativeSmoothSpecializes_surjective (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsMinimal O] (Q : (W.reduction O).toAffine.Point) :
    ∃ P : W.toAffine.Point, nativeSmoothSpecializes W P Q := by
  cases Q with
  | zero => exact ⟨.zero,trivial⟩
  | some xbar ybar h =>
    let V := W.integralModel O
    have h' : (V.map (residue O)).toAffine.Nonsingular xbar ybar := h
    have hh := ((V.map (residue O)).toAffine.nonsingular_iff' xbar ybar).mp h'
    rcases hh.2 with hx | hy
    · obtain ⟨Y,hY⟩ := IsLocalRing.residue_surjective (R := O) ybar
      obtain ⟨X,hX,_⟩ := affineSmooth_chartX V hh.1 hx Y hY
      exact ⟨.some X Y (nativePoint_nonsingular_of_integral_equation W hX.2),
        X,Y,rfl,rfl,hX.1,hY⟩
    · obtain ⟨X,hX⟩ := IsLocalRing.residue_surjective (R := O) xbar
      obtain ⟨Y,hY,_⟩ := affineSmooth_chartY V hh.1 hy X hX
      exact ⟨.some X Y (nativePoint_nonsingular_of_integral_equation W hY.2),
        X,Y,rfl,rfl,hX,hY.1⟩

omit [CompleteSpace K] [IsDiscreteValuationRing (integers K)] in
private theorem not_specializesInfinity_of_ordinate_integral (W : WeierstrassCurve K)
    {x y : K} (h : W.toAffine.Nonsingular x y) (hy : ‖y‖ ≤ 1) :
    ¬nativeProjectiveSpecializesInfinity W (.some x y h) := by
  intro h'
  have hp := (nativeProjectiveSpecializesInfinity_iff W (.some x y h)).mp h'
  exact (not_lt_of_ge hy) ((reduces_infinity_affine_iff (x := x) (y := y)).mp hp).1

omit [CompleteSpace K] in
theorem nativeSmoothSpecializes_unique (W : WeierstrassCurve K) [W.IsMinimal O]
    {P : W.toAffine.Point} {Q₁ Q₂ : (W.reduction O).toAffine.Point}
    (h₁ : nativeSmoothSpecializes W P Q₁) (h₂ : nativeSmoothSpecializes W P Q₂) : Q₁ = Q₂ := by
  cases P with
  | zero =>
    cases Q₁ <;> cases Q₂ <;> simp_all [nativeSmoothSpecializes]
  | some x y h =>
    cases Q₁ with
    | zero =>
      cases Q₂ with
      | zero => rfl
      | some vx vy _ =>
        obtain ⟨_, Y, _, hY, _, _⟩ := h₂
        exact (not_specializesInfinity_of_ordinate_integral W h
          (hY ▸ mem_integers.mp Y.property) h₁).elim
    | some ux uy hu =>
      obtain ⟨X, Y, hX, hY, hrX, hrY⟩ := h₁
      cases Q₂ with
      | zero =>
        exact (not_specializesInfinity_of_ordinate_integral W h
          (hY ▸ mem_integers.mp Y.property) h₂).elim
      | some vx vy hv =>
        obtain ⟨X', Y', hX', hY', hrX', hrY'⟩ := h₂
        have hXX : X = X' := Subtype.ext (hX.trans hX'.symm)
        have hYY : Y = Y' := Subtype.ext (hY.trans hY'.symm)
        have hx : ux = vx := hrX.symm.trans ((congrArg (residue O) hXX).trans hrX')
        have hy : uy = vy := hrY.symm.trans ((congrArg (residue O) hYY).trans hrY')
        cases hx
        cases hy
        rfl

/-- The domain consists of the actual elliptic points whose projective
specialization is smooth; no group structure is postulated here. -/
def NativeSmoothDomain (W : WeierstrassCurve K) [W.IsMinimal O] :=
  { P : W.toAffine.Point // ∃ Q, nativeSmoothSpecializes W P Q }

def nativeSmoothReduction (W : WeierstrassCurve K) [W.IsMinimal O]
    (P : NativeSmoothDomain W) : (W.reduction O).toAffine.Point :=
  P.property.choose

theorem nativeSmoothReduction_surjective (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsMinimal O] : Function.Surjective (nativeSmoothReduction W) := by
  intro Q
  obtain ⟨P,hP⟩ := nativeSmoothSpecializes_surjective W Q
  let T : NativeSmoothDomain W := ⟨P,⟨Q,hP⟩⟩
  exact ⟨T, nativeSmoothSpecializes_unique W T.property.choose_spec hP⟩

omit [CompleteSpace K] in
theorem nativeSmoothReduction_eq_zero_iff (W : WeierstrassCurve K)
    [W.IsMinimal O] (P : NativeSmoothDomain W) :
    nativeSmoothReduction W P = 0 ↔ nativeProjectiveSpecializesInfinity W P.val := by
  have he : nativeSmoothSpecializes W P.val (nativeSmoothReduction W P) :=
    P.property.choose_spec
  have hdef : nativeSmoothSpecializes W P.val 0 ↔ nativeProjectiveSpecializesInfinity W P.val := by
    cases P.val <;> rfl
  rw [← hdef]
  exact ⟨fun h ↦ h ▸ he, nativeSmoothSpecializes_unique W he⟩

end SmoothSpecialization

end NativeResidue

end TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction
