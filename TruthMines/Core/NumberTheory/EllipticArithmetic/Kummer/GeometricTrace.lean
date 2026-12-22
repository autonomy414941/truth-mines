module

public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Tactic.Ring


/-!
# Laurent-series affine charts for geometric multiplication

Use the cusp as the reduction of a parameter-rescaled Weierstrass model.
The lifted point has well-defined, nonvertical affine charts for all its positive multiples.
-/

open scoped PowerSeries LaurentSeries
open PowerSeries WeierstrassCurve.Affine

namespace TruthMines.Core.NumberTheory.EllipticArithmetic

noncomputable section

variable {F : Type*} [Field F]

private abbrev toLaurent : F⟦X⟧ →+* F⸨X⸩ := algebraMap _ _
private abbrev toResidue : F⟦X⟧ →+* F := PowerSeries.constantCoeff

private theorem toLaurent_injective : Function.Injective (toLaurent (F:=F)) :=
  HahnSeries.ofPowerSeries_injective

private theorem quotient_lift (a b : F⟦X⟧) (hb : toResidue b ≠ 0) :
    ∃ q : F⟦X⟧, toLaurent q = toLaurent a / toLaurent b ∧
      toResidue q = toResidue a / toResidue b := by
  obtain ⟨u,rfl⟩ := PowerSeries.isUnit_iff_constantCoeff.2 (isUnit_iff_ne_zero.2 hb)
  let q := a * (↑u⁻¹ : F⟦X⟧)
  have hq : q*(u : F⟦X⟧)=a := by simp [q, mul_assoc]
  have hL : (toLaurent (u : F⟦X⟧)) ≠ 0 := by
    intro h
    exact u.ne_zero (toLaurent_injective (h.trans (map_zero toLaurent).symm))
  exact ⟨q, (eq_div_iff hL).2 (by simpa only [map_mul] using congrArg toLaurent hq),
    (eq_div_iff hb).2 (by simpa only [map_mul] using congrArg toResidue hq)⟩

variable [DecidableEq F] [DecidableEq F⸨X⸩] (W : WeierstrassCurve.Affine F⟦X⟧)

theorem integral_secant (x₁ x₂ y₁ y₂ : F⟦X⟧) (h : toResidue x₁ ≠ toResidue x₂) :
    ∃ s : F⟦X⟧,
      toLaurent s = (W.map toLaurent).slope (toLaurent x₁) (toLaurent x₂)
        (toLaurent y₁) (toLaurent y₂) ∧
      toResidue s = (W.map toResidue).slope (toResidue x₁) (toResidue x₂)
        (toResidue y₁) (toResidue y₂) := by
  have hx : x₁ ≠ x₂ := fun he => h (congrArg toResidue he)
  rw [slope_of_X_ne (toLaurent_injective.ne hx), slope_of_X_ne h]
  have hd : toResidue (x₁-x₂) ≠ 0 := by rw [map_sub,sub_ne_zero]; exact h
  obtain ⟨s,hl,hr⟩ := quotient_lift (y₁-y₂) (x₁-x₂) hd
  exact ⟨s, by simpa only [map_sub] using hl, by simpa only [map_sub] using hr⟩

theorem integral_tangent (x y : F⟦X⟧)
    (h : toResidue y ≠ (W.map toResidue).negY (toResidue x) (toResidue y)) :
    ∃ s : F⟦X⟧,
      toLaurent s = (W.map toLaurent).slope (toLaurent x) (toLaurent x)
        (toLaurent y) (toLaurent y) ∧
      toResidue s = (W.map toResidue).slope (toResidue x) (toResidue x)
        (toResidue y) (toResidue y) := by
  have hy : y ≠ W.negY x y := by
    intro he
    apply h
    rw [WeierstrassCurve.Affine.map_negY, ← he]
  have hL : toLaurent y ≠ (W.map toLaurent).negY (toLaurent x) (toLaurent y) := by
    rw [WeierstrassCurve.Affine.map_negY]
    exact toLaurent_injective.ne hy
  rw [slope_of_Y_ne rfl hL, slope_of_Y_ne rfl h]
  have hd : toResidue (y-W.negY x y) ≠ 0 := by
    rw [map_sub, ← WeierstrassCurve.Affine.map_negY, sub_ne_zero]
    exact h
  obtain ⟨s,hl,hr⟩ := quotient_lift (3*x^2+2*W.a₂*x+W.a₄-W.a₁*y) (y-W.negY x y) hd
  refine ⟨s, ?_, ?_⟩
  · rw [WeierstrassCurve.Affine.map_negY]
    simpa only [map_sub, map_add, map_mul, map_pow, map_ofNat, WeierstrassCurve.map_a₂,
      WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₁] using hl
  · rw [WeierstrassCurve.Affine.map_negY]
    simpa only [map_sub, map_add, map_mul, map_pow, map_ofNat, WeierstrassCurve.map_a₂,
      WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₁] using hr



structure IntegralAffinePoint (W : WeierstrassCurve.Affine F⟦X⟧) where
  x : F⟦X⟧
  y : F⟦X⟧
  nonsingular : W.Nonsingular x y
  residue_nonsingular : (W.map toResidue).Nonsingular (toResidue x) (toResidue y)

namespace IntegralAffinePoint

variable {W}

omit [DecidableEq F] [DecidableEq F⸨X⸩] in
theorem laurent_nonsingular (P : IntegralAffinePoint W) :
    (W.map toLaurent).Nonsingular (toLaurent P.x) (toLaurent P.y) :=
  (W.map_nonsingular toLaurent_injective P.x P.y).2 P.nonsingular

def laurentPoint (P : IntegralAffinePoint W) : (W.map toLaurent).Point :=
  .some _ _ P.laurent_nonsingular

def residuePoint (P : IntegralAffinePoint W) : (W.map toResidue).Point :=
  .some _ _ P.residue_nonsingular

end IntegralAffinePoint

private theorem integral_add_of_lifted_slope (P Q : IntegralAffinePoint W) (s : F⟦X⟧)
    (sL : toLaurent s = (W.map toLaurent).slope (toLaurent P.x) (toLaurent Q.x)
      (toLaurent P.y) (toLaurent Q.y))
    (sR : toResidue s = (W.map toResidue).slope (toResidue P.x) (toResidue Q.x)
      (toResidue P.y) (toResidue Q.y))
    (hL : ¬(toLaurent P.x = toLaurent Q.x ∧
      toLaurent P.y = (W.map toLaurent).negY (toLaurent Q.x) (toLaurent Q.y)))
    (hR : ¬(toResidue P.x = toResidue Q.x ∧
      toResidue P.y = (W.map toResidue).negY (toResidue Q.x) (toResidue Q.y))) :
    ∃ T : IntegralAffinePoint W, T.laurentPoint = P.laurentPoint + Q.laurentPoint ∧
      T.residuePoint = P.residuePoint + Q.residuePoint := by
  let x := W.addX P.x Q.x s
  let y := W.addY P.x Q.x P.y s
  have hLx : (W.map toLaurent).addX (toLaurent P.x) (toLaurent Q.x)
      ((W.map toLaurent).slope (toLaurent P.x) (toLaurent Q.x)
        (toLaurent P.y) (toLaurent Q.y)) = toLaurent x := by
    rw [← sL, map_addX]
  have hLy : (W.map toLaurent).addY (toLaurent P.x) (toLaurent Q.x) (toLaurent P.y)
      ((W.map toLaurent).slope (toLaurent P.x) (toLaurent Q.x)
        (toLaurent P.y) (toLaurent Q.y)) = toLaurent y := by
    rw [← sL, map_addY]
  have hRx : (W.map toResidue).addX (toResidue P.x) (toResidue Q.x)
      ((W.map toResidue).slope (toResidue P.x) (toResidue Q.x)
        (toResidue P.y) (toResidue Q.y)) = toResidue x := by
    rw [← sR, map_addX]
  have hRy : (W.map toResidue).addY (toResidue P.x) (toResidue Q.x) (toResidue P.y)
      ((W.map toResidue).slope (toResidue P.x) (toResidue Q.x)
        (toResidue P.y) (toResidue Q.y)) = toResidue y := by
    rw [← sR, map_addY]
  have hnL : (W.map toLaurent).Nonsingular (toLaurent x) (toLaurent y) := by
    rw [← hLx, ← hLy]
    exact nonsingular_add P.laurent_nonsingular Q.laurent_nonsingular hL
  have hnR : (W.map toResidue).Nonsingular (toResidue x) (toResidue y) := by
    rw [← hRx, ← hRy]
    exact nonsingular_add P.residue_nonsingular Q.residue_nonsingular hR
  refine ⟨⟨x, y, (W.map_nonsingular toLaurent_injective x y).1 hnL, hnR⟩, ?_, ?_⟩
  · change Point.some _ _ _ = Point.some _ _ _ + Point.some _ _ _
    rw [Point.add_some hL, Point.some.injEq]
    exact ⟨hLx.symm,hLy.symm⟩
  · change Point.some _ _ _ = Point.some _ _ _ + Point.some _ _ _
    rw [Point.add_some hR, Point.some.injEq]
    exact ⟨hRx.symm,hRy.symm⟩

theorem integral_add_secant (P Q : IntegralAffinePoint W) (h : toResidue P.x ≠ toResidue Q.x) :
    ∃ T : IntegralAffinePoint W, T.laurentPoint = P.laurentPoint + Q.laurentPoint ∧
      T.residuePoint = P.residuePoint + Q.residuePoint := by
  obtain ⟨s,hL,hR⟩ := integral_secant W P.x Q.x P.y Q.y h
  have hx : P.x ≠ Q.x := fun e => h (congrArg toResidue e)
  exact integral_add_of_lifted_slope W P Q s hL hR
    (fun he => hx (toLaurent_injective he.1)) (fun he => h he.1)

theorem integral_add_tangent (P : IntegralAffinePoint W)
    (h : toResidue P.y ≠ (W.map toResidue).negY (toResidue P.x) (toResidue P.y)) :
    ∃ T : IntegralAffinePoint W, T.laurentPoint = P.laurentPoint + P.laurentPoint ∧
      T.residuePoint = P.residuePoint + P.residuePoint := by
  obtain ⟨s,hL,hR⟩ := integral_tangent W P.x P.y h
  refine integral_add_of_lifted_slope W P P s hL hR ?_ (fun he => h he.2)
  intro he
  apply h
  rw [map_negY] at he
  rw [map_negY]
  exact congrArg toResidue (toLaurent_injective he.2)


end

end TruthMines.Core.NumberTheory.EllipticArithmetic

namespace TruthMines.Core.NumberTheory.EllipticArithmetic

open WeierstrassCurve.Affine

variable {F : Type*} [Field F] [CharZero F] [DecidableEq F]

private def cusp : WeierstrassCurve.Affine F := ⟨0,0,0,0,0⟩

omit [DecidableEq F] in
private theorem cusp_ns (u : F) (hu : u ≠ 0) :
    (cusp (F:=F)).Nonsingular (1/u^2) (1/u^3) := by
  rw [nonsingular_iff', equation_iff']
  constructor
  · simp only [cusp, zero_mul, add_zero]
    field_simp [hu]
    simp
  · right
    simpa only [cusp, zero_mul, add_zero] using
      mul_ne_zero (two_ne_zero (α:=F)) (div_ne_zero one_ne_zero (pow_ne_zero _ hu))

private def cuspPoint (u : F) (hu : u ≠ 0) : (cusp (F:=F)).Point :=
  Point.some _ _ (cusp_ns u hu)

private theorem cusp_double :
    cuspPoint (1 : F) one_ne_zero + cuspPoint 1 one_ne_zero = cuspPoint 2 two_ne_zero := by
  have hY : (1/(1:F)^3) ≠ (cusp (F:=F)).negY (1/1^2) (1/1^3) := by
    norm_num [cusp, negY]
  unfold cuspPoint
  rw [Point.add_of_Y_ne hY, Point.some.injEq, slope_of_Y_ne rfl hY]
  norm_num [cusp, addX, addY, negAddY, negY]

private theorem cusp_add_one (u : F) (hu : u ≠ 0) (hm : u ≠ 1) (hp : u+1 ≠ 0) :
    cuspPoint u hu + cuspPoint 1 one_ne_zero = cuspPoint (u+1) hp := by
  have hsq : u^2 - 1 ≠ 0 := by
    rw [show u^2-1 = (u-1)*(u+1) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr hm) hp
  have hx : 1/u^2 ≠ 1/(1:F)^2 := by
    intro h
    field_simp [hu] at h
    exact hsq (sub_eq_zero.mpr h.symm)
  have hS : (cusp (F:=F)).slope (1/u^2) (1/1^2) (1/u^3) (1/1^3) =
      (u^2+u+1)/(u*(u+1)) := by
    rw [slope_of_X_ne hx]
    apply (div_eq_iff (sub_ne_zero.mpr hx)).2
    field_simp [hu,hp]
    ring
  unfold cuspPoint
  rw [Point.add_some (fun hxy => hx hxy.1), Point.some.injEq, hS]
  simp only [cusp, addX, addY, negAddY, negY, zero_mul, sub_zero, add_zero, one_pow, div_one]
  constructor <;> field_simp [hu,hp] <;> ring

end TruthMines.Core.NumberTheory.EllipticArithmetic

open scoped PowerSeries LaurentSeries

namespace TruthMines.Core.NumberTheory.EllipticArithmetic

open WeierstrassCurve.Affine

noncomputable section

variable {F : Type*} [Field F] [CharZero F] [DecidableEq F] [DecidableEq F⸨X⸩]

private def cuspPointCongr {U V : WeierstrassCurve.Affine F}
    (h : U=V) : U.Point ≃+ V.Point := by
  subst V
  exact AddEquiv.refl _

omit [CharZero F] [DecidableEq F⸨X⸩] in
private theorem cuspPointCongr_some {U V : WeierstrassCurve.Affine F}
    (h : U=V) {x y : F} (e : U.Nonsingular x y) :
    cuspPointCongr h (Point.some x y e) = Point.some x y (h ▸ e) := by
  subst V
  rfl

theorem integral_multiples_with_cusp_residue
    {W : WeierstrassCurve.Affine F⟦X⟧} (hW : W.map toResidue = cusp)
    (P : IntegralAffinePoint W)
    (hx : toResidue P.x=1) (hy : toResidue P.y=1) (n : ℕ) (hn : n ≠ 0) :
    ∃ T : IntegralAffinePoint W, T.laurentPoint = n • P.laurentPoint ∧
      cuspPointCongr hW T.residuePoint = cuspPoint (n : F) (Nat.cast_ne_zero.mpr hn) := by
  have hP : cuspPointCongr hW P.residuePoint = cuspPoint 1 one_ne_zero := by
    rw [IntegralAffinePoint.residuePoint, cuspPointCongr_some, cuspPoint, Point.some.injEq]
    simpa using And.intro hx hy
  induction n with
  | zero => exact (hn rfl).elim
  | succ n ih =>
    by_cases h0 : n = 0
    · subst n
      exact ⟨P, by simp, by simpa using hP⟩
    · by_cases h1 : n = 1
      · subst n
        have h : toResidue P.y ≠ (W.map toResidue).negY (toResidue P.x) (toResidue P.y) := by
          rw [hx,hy,hW]
          norm_num [cusp,negY]
        obtain ⟨T,hL,hR⟩ := integral_add_tangent W P h
        refine ⟨T,?_,?_⟩
        · simpa only [Nat.reduceAdd, two_nsmul] using hL
        · rw [hR,map_add,hP,cusp_double]
          rfl
      · obtain ⟨T,hTL,hTR⟩ := ih h0
        have hxT : toResidue T.x = 1/(n:F)^2 := by
          rw [IntegralAffinePoint.residuePoint, cuspPointCongr_some, cuspPoint, Point.some.injEq] at hTR
          exact hTR.1
        have hnF : (n:F) ≠ 0 := Nat.cast_ne_zero.mpr h0
        have hnp : (n:F)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
        have hn1 : (n:F) ≠ 1 := by exact_mod_cast h1
        have hsec : toResidue T.x ≠ toResidue P.x := by
          rw [hxT,hx]
          intro e
          field_simp [hnF] at e
          have he : (n:F)^2-1 = ((n:F)-1)*((n:F)+1) := by ring
          exact (mul_ne_zero (sub_ne_zero.mpr hn1) hnp) (he ▸ sub_eq_zero.mpr e.symm)
        obtain ⟨R,hL,hR⟩ := integral_add_secant W T P hsec
        refine ⟨R,?_,?_⟩
        · rw [hL,hTL,succ_nsmul]
        · rw [hR,map_add,hTR,hP]
          simpa only [Nat.cast_succ] using (cusp_add_one (n:F) hnF hn1 hnp)


end

end TruthMines.Core.NumberTheory.EllipticArithmetic


open scoped PowerSeries

namespace TruthMines.Core.NumberTheory.EllipticArithmetic

open PowerSeries

variable {F : Type*} [Field F] [CharZero F]

private noncomputable def rootCoeff (f : F⟦X⟧) : (n : ℕ) → F
  | 0 => 1
  | 1 => coeff 1 f / 2
  | n+2 =>
    (coeff (n+2) f -
      ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal n).attach,
        rootCoeff f (p.val.1+1) * rootCoeff f (p.val.2+1)) / 2
termination_by n => n
decreasing_by
  all_goals
    have hp := Finset.HasAntidiagonal.mem_antidiagonal.mp p.prop
    omega

theorem exists_square_root_constantCoeff_eq_one (f : F⟦X⟧) (h : constantCoeff f = 1) :
    ∃ g : F⟦X⟧, constantCoeff g = 1 ∧ g*g = f := by
  refine ⟨PowerSeries.mk (rootCoeff f), ?_, ?_⟩
  · rw [← coeff_zero_eq_constantCoeff, coeff_mk, rootCoeff.eq_1]
  · ext n
    match n with
    | 0 =>
        rw [coeff_mul]
        simp [coeff_mk, rootCoeff.eq_1,
          coeff_zero_eq_constantCoeff, h]
    | 1 =>
        rw [coeff_mul, Finset.Nat.sum_antidiagonal_succ]
        have h1 : rootCoeff f 1 = coeff 1 f / 2 := rootCoeff.eq_2 f
        simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, coeff_mk, rootCoeff.eq_1,
          Nat.zero_add, h1, one_mul, mul_one]
        ring
    | n+2 =>
        rw [coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ']
        simp only [coeff_mk, rootCoeff.eq_1, one_mul, mul_one]
        have hs :
            (∑ p ∈ (Finset.HasAntidiagonal.antidiagonal n).attach,
              rootCoeff f (p.val.1+1) * rootCoeff f (p.val.2+1)) =
            ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, rootCoeff f (p.1+1) * rootCoeff f (p.2+1) :=
          Finset.sum_attach (Finset.HasAntidiagonal.antidiagonal n)
            (fun p : ℕ × ℕ => rootCoeff f (p.1+1) * rootCoeff f (p.2+1))
        rw [rootCoeff.eq_3 f n, hs]
        ring


end TruthMines.Core.NumberTheory.EllipticArithmetic


open WeierstrassCurve.Affine

namespace TruthMines.Core.NumberTheory.EllipticArithmetic

variable {F : Type*} [Field F] (W : WeierstrassCurve.Affine F) (u : F)

private def scaled : WeierstrassCurve.Affine F :=
  ⟨u*W.a₁,u^2*W.a₂,u^3*W.a₃,u^4*W.a₄,u^6*W.a₆⟩

private theorem scaled_equation (hu : u ≠ 0) (x y : F) :
    (scaled W u).Equation (u^2*x) (u^3*y) ↔ W.Equation x y := by
  rw [(scaled W u).equation_iff', W.equation_iff']
  have hh :
      (u^3*y)^2 + (scaled W u).a₁ * (u^2*x) * (u^3*y) + (scaled W u).a₃ * (u^3*y) -
        ((u^2*x)^3 + (scaled W u).a₂ * (u^2*x)^2 + (scaled W u).a₄ * (u^2*x) +
          (scaled W u).a₆) =
      u^6 * (y^2 + W.a₁*x*y + W.a₃*y - (x^3 + W.a₂*x^2 + W.a₄*x + W.a₆)) := by
    simp only [scaled]
    ring
  rw [hh]
  simp [pow_ne_zero _ hu]

private theorem scaled_nonsingular (hu : u ≠ 0) (x y : F) :
    (scaled W u).Nonsingular (u^2*x) (u^3*y) ↔ W.Nonsingular x y := by
  rw [(scaled W u).nonsingular_iff', W.nonsingular_iff', scaled_equation W u hu]
  have hx : (scaled W u).a₁ * (u^3*y) -
    (3 * (u^2*x)^2 + 2 * (scaled W u).a₂ * (u^2*x) + (scaled W u).a₄) =
      u^4 * (W.a₁*y - (3*x^2 + 2*W.a₂*x + W.a₄)) := by simp only [scaled]; ring
  have hy : 2 * (u^3*y) + (scaled W u).a₁ * (u^2*x) + (scaled W u).a₃ =
      u^3 * (2*y + W.a₁*x + W.a₃) := by simp only [scaled]; ring
  rw [hx,hy]
  simp [pow_ne_zero _ hu]

private theorem scaled_negY (x y : F) :
    (scaled W u).negY (u^2*x) (u^3*y) = u^3*W.negY x y := by
  simp only [negY, scaled]
  ring

private theorem pow_mul_inj (hu : u ≠ 0) (a b : F) (n : ℕ) :
    u^n*a = u^n*b ↔ a = b :=
  ⟨mul_left_cancel₀ (pow_ne_zero _ hu), congrArg (u^n * ·)⟩

variable [DecidableEq F]

private theorem scaled_slope (hu : u ≠ 0) (x₁ x₂ y₁ y₂ : F) :
    (scaled W u).slope (u^2*x₁) (u^2*x₂) (u^3*y₁) (u^3*y₂) =
      u * W.slope x₁ x₂ y₁ y₂ := by
  by_cases hx : x₁ = x₂
  · have hx' := (pow_mul_inj u hu x₁ x₂ 2).2 hx
    by_cases hy : y₁ = W.negY x₂ y₂
    · have hy' : u^3*y₁ = (scaled W u).negY (u^2*x₂) (u^3*y₂) := by
        rw [scaled_negY,hy]
      rw [(scaled W u).slope_of_Y_eq hx' hy', W.slope_of_Y_eq hx hy, mul_zero]
    · have hy' : u^3*y₁ ≠ (scaled W u).negY (u^2*x₂) (u^3*y₂) := by
        rw [scaled_negY]
        exact (pow_mul_inj u hu y₁ (W.negY x₂ y₂) 3).not.2 hy
      rw [(scaled W u).slope_of_Y_ne hx' hy', W.slope_of_Y_ne hx hy, scaled_negY]
      have h1 : 3*(u^2*x₁)^2 + 2*(scaled W u).a₂*(u^2*x₁) + (scaled W u).a₄ -
          (scaled W u).a₁*(u^3*y₁) =
        u^3*(u*(3*x₁^2 + 2*W.a₂*x₁ + W.a₄ - W.a₁*y₁)) := by simp only [scaled]; ring
      have h2 : u^3*y₁ - u^3*W.negY x₁ y₁ = u^3*(y₁-W.negY x₁ y₁) := by ring
      rw [h1,h2,mul_div_mul_left _ _ (pow_ne_zero _ hu),mul_div_assoc]
  · have hx' := (pow_mul_inj u hu x₁ x₂ 2).not.2 hx
    rw [(scaled W u).slope_of_X_ne hx', W.slope_of_X_ne hx]
    have h1 : u^3*y₁ - u^3*y₂ = u^2*(u*(y₁-y₂)) := by ring
    have h2 : u^2*x₁ - u^2*x₂ = u^2*(x₁-x₂) := by ring
    rw [h1,h2,mul_div_mul_left _ _ (pow_ne_zero _ hu),mul_div_assoc]

omit [DecidableEq F] in
private theorem scaled_addX (x₁ x₂ ℓ : F) :
    (scaled W u).addX (u^2*x₁) (u^2*x₂) (u*ℓ) = u^2*W.addX x₁ x₂ ℓ := by
  simp only [addX,scaled]
  ring

omit [DecidableEq F] in
private theorem scaled_negAddY (x₁ x₂ y₁ ℓ : F) :
    (scaled W u).negAddY (u^2*x₁) (u^2*x₂) (u^3*y₁) (u*ℓ) =
      u^3*W.negAddY x₁ x₂ y₁ ℓ := by
  simp only [negAddY,scaled_addX]
  ring

omit [DecidableEq F] in
private theorem scaled_addY (x₁ x₂ y₁ ℓ : F) :
    (scaled W u).addY (u^2*x₁) (u^2*x₂) (u^3*y₁) (u*ℓ) = u^3*W.addY x₁ x₂ y₁ ℓ := by
  rw [addY,scaled_addX,scaled_negAddY,scaled_negY,addY]

private def scalePointFun (hu : u ≠ 0) : W.Point → (scaled W u).Point
  | .zero => .zero
  | .some x y h => .some _ _ ((scaled_nonsingular W u hu x y).2 h)

private theorem scalePoint_add (hu : u ≠ 0) (P Q : W.Point) :
    scalePointFun W u hu (P+Q) = scalePointFun W u hu P + scalePointFun W u hu Q := by
  cases P with
  | zero => simp [scalePointFun, ← Point.zero_def]
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero => simp [scalePointFun, ← Point.zero_def]
    | some x₂ y₂ h₂ =>
      by_cases hxy : x₁ = x₂ ∧ y₁ = W.negY x₂ y₂
      · rw [Point.add_of_Y_eq hxy.1 hxy.2]
        change 0 = Point.some _ _ _ + Point.some _ _ _
        apply Eq.symm
        apply Point.add_of_Y_eq
        · rw [hxy.1]
        · rw [scaled_negY, hxy.2]
      · rw [Point.add_some hxy]
        have hxy' : ¬ (u^2*x₁ = u^2*x₂ ∧ u^3*y₁ =
            (scaled W u).negY (u^2*x₂) (u^3*y₂)) := by
          rw [scaled_negY, pow_mul_inj u hu, pow_mul_inj u hu]
          exact hxy
        change Point.some _ _ _ = Point.some _ _ _ + Point.some _ _ _
        rw [Point.add_some hxy', Point.some.injEq]
        rw [scaled_slope W u hu, scaled_addX, scaled_addY]
        exact ⟨rfl,rfl⟩

def scalePoint (hu : u ≠ 0) : W.Point →+ (scaled W u).Point where
  toFun := scalePointFun W u hu
  map_zero' := rfl
  map_add' := scalePoint_add W u hu

theorem scalePoint_injective (hu : u ≠ 0) : Function.Injective (scalePoint W u hu) := by
  intro P Q he
  cases P with
  | zero =>
      cases Q with
      | zero => rfl
      | some x y h =>
          change Point.zero = Point.some _ _ _ at he
          cases he
  | some x₁ y₁ h₁ =>
      cases Q with
      | zero =>
          change Point.some _ _ _ = Point.zero at he
          cases he
      | some x₂ y₂ h₂ =>
          change Point.some (u^2*x₁) (u^3*y₁) _ = Point.some (u^2*x₂) (u^3*y₂) _ at he
          rw [Point.some.injEq, pow_mul_inj u hu, pow_mul_inj u hu] at he
          rw [Point.some.injEq]
          exact he

theorem scalePoint_surjective (hu : u ≠ 0) : Function.Surjective (scalePoint W u hu) := by
  intro Q
  cases Q with
  | zero => exact ⟨0,rfl⟩
  | some x y h =>
      let a := x/u^2
      let b := y/u^3
      have ha : u^2*a = x := by
        dsimp [a]
        field_simp [hu]
      have hb : u^3*b = y := by
        dsimp [b]
        field_simp [hu]
      have hn : (scaled W u).Nonsingular (u^2*a) (u^3*b) := by simpa only [ha,hb] using h
      refine ⟨Point.some a b ((scaled_nonsingular W u hu a b).1 hn), ?_⟩
      change Point.some (u^2*a) (u^3*b) _ = Point.some x y h
      rw [Point.some.injEq]
      exact ⟨ha,hb⟩

noncomputable def scalePointEquiv (hu : u ≠ 0) : W.Point ≃+ (scaled W u).Point :=
  AddEquiv.ofBijective (scalePoint W u hu) ⟨scalePoint_injective W u hu, scalePoint_surjective W u hu⟩


end TruthMines.Core.NumberTheory.EllipticArithmetic


open scoped PowerSeries LaurentSeries
open PowerSeries WeierstrassCurve.Affine

namespace TruthMines.Core.NumberTheory.EllipticArithmetic

noncomputable section

variable {F : Type*} [Field F] [CharZero F] [DecidableEq F] [DecidableEq F⸨X⸩]

private abbrev constLaurent : F →+* F⸨X⸩ := toLaurent.comp PowerSeries.C

private def seriesModel (W : WeierstrassCurve.Affine F) : WeierstrassCurve.Affine F⟦X⟧ :=
  ⟨C W.a₁ * X, C W.a₂ * X^2, C W.a₃ * X^3, C W.a₄ * X^4, C W.a₆ * X^6⟩

omit [CharZero F] [DecidableEq F] [DecidableEq F⸨X⸩] in
private theorem seriesModel_residue (W : WeierstrassCurve.Affine F) :
    (seriesModel W).map toResidue = cusp := by
  ext <;> simp [seriesModel,cusp,toResidue]

omit [CharZero F] [DecidableEq F] [DecidableEq F⸨X⸩] in
private theorem seriesModel_laurent (W : WeierstrassCurve.Affine F) :
    scaled (W.map constLaurent) (toLaurent (X : F⟦X⟧)) = (seriesModel W).map toLaurent := by
  ext <;> simp [scaled,seriesModel,constLaurent,mul_comm]

omit [DecidableEq F] [DecidableEq F⸨X⸩] in
private theorem exists_seriesPoint (W : WeierstrassCurve.Affine F) :
    ∃ P : IntegralAffinePoint (seriesModel W), toResidue P.x=1 ∧ toResidue P.y=1 := by
  let U := seriesModel W
  let b := U.a₁+U.a₃
  let d := C ((2:F)⁻¹)*b
  let k := 1+U.a₂+U.a₄+U.a₆
  have hd : (2:F⟦X⟧)*d = b := by
    change (2:F⟦X⟧)*(C ((2:F)⁻¹)*b)=b
    rw [← mul_assoc, ← map_ofNat C 2, ← map_mul, mul_inv_cancel₀ two_ne_zero, map_one, one_mul]
  have resd : constantCoeff d = 0 := by simp [d,b,U,seriesModel]
  have resk : constantCoeff k = 1 := by simp [k,U,seriesModel]
  have hh : constantCoeff (k+d^2) = 1 := by simp [resd,resk]
  obtain ⟨g, hg, hs⟩ := exists_square_root_constantCoeff_eq_one (k+d^2) hh
  let y := g-d
  have hy : constantCoeff y = 1 := by simp [y,hg,resd]
  have he : U.Equation 1 y := by
    rw [equation_iff']
    simp only [mul_one,one_pow]
    rw [add_assoc (y^2), ← add_mul]
    change y^2+b*y-k=0
    rw [← hd]
    calc
      y^2+2*d*y-k = g*g-(k+d^2) := by dsimp [y]; ring
      _ = 0 := sub_eq_zero.2 hs
  have hN : U.Nonsingular 1 y := by
    rw [nonsingular_iff']
    refine ⟨he,Or.inr ?_⟩
    intro hz
    have t := congrArg (constantCoeff : F⟦X⟧ →+* F) hz
    simp [U,seriesModel,hy] at t
    rw [map_ofNat] at t
    exact (two_ne_zero (α := F)) t
  have hR : (U.map toResidue).Nonsingular (toResidue 1) (toResidue y) := by
    change ((seriesModel W).map toResidue).Nonsingular (toResidue 1) (toResidue y)
    rw [seriesModel_residue, show toResidue y=1 from hy,map_one]
    simpa using (cusp_ns (1:F) one_ne_zero)
  exact ⟨⟨1,y,hN,hR⟩,map_one _,hy⟩

private theorem exists_laurent_affine_trace (W : WeierstrassCurve.Affine F) :
    ∃ (x y : ℕ → F⸨X⸩)
      (h : ∀ m, (W.map constLaurent).Nonsingular (x m) (y m)),
      (∀ m, Point.some (x m) (y m) (h m) =
        (m+1) • Point.some (x 0) (y 0) (h 0)) ∧
      y 0 ≠ (W.map constLaurent).negY (x 0) (y 0) ∧
      (∀ m, m ≠ 0 → x m ≠ x 0) ∧
      (∀ m (a : F), x m ≠ constLaurent a) := by
  let U := W.map constLaurent
  let S := seriesModel W
  have hSW : S.map toResidue = cusp := seriesModel_residue W
  obtain ⟨P,hx,hy⟩ := exists_seriesPoint W
  have htrace (m : ℕ) := integral_multiples_with_cusp_residue hSW P hx hy (m+1)
    (Nat.succ_ne_zero m)
  choose T hTL hTR using htrace
  have hres (m : ℕ) :
      toResidue (T m).x = 1/((m+1:ℕ):F)^2 ∧ toResidue (T m).y = 1/((m+1:ℕ):F)^3 := by
    have H := hTR m
    rw [IntegralAffinePoint.residuePoint,cuspPointCongr_some,cuspPoint,Point.some.injEq] at H
    exact H
  let t := toLaurent (X : F⟦X⟧)
  have ht : t ≠ 0 := fun e => X_ne_zero (toLaurent_injective (e.trans (map_zero toLaurent).symm))
  let x (m : ℕ) := toLaurent (T m).x/t^2
  let y (m : ℕ) := toLaurent (T m).y/t^3
  have hxs (m : ℕ) : t^2*x m = toLaurent (T m).x := by dsimp [x]; field_simp [ht]
  have hys (m : ℕ) : t^3*y m = toLaurent (T m).y := by dsimp [y]; field_simp [ht]
  have hns (m : ℕ) : U.Nonsingular (x m) (y m) := by
    apply (scaled_nonsingular U t ht _ _).1
    rw [hxs,hys,seriesModel_laurent]
    exact (T m).laurent_nonsingular
  let e := (scalePointEquiv U t ht).trans (cuspPointCongr (seriesModel_laurent W))
  have he (m : ℕ) : e (Point.some (x m) (y m) (hns m)) = (T m).laurentPoint := by
    change cuspPointCongr (seriesModel_laurent W) (Point.some (t^2*x m) (t^3*y m) _) =
      Point.some (toLaurent (T m).x) (toLaurent (T m).y) _
    rw [cuspPointCongr_some, Point.some.injEq]
    exact ⟨hxs m,hys m⟩
  refine ⟨x,y,hns,?_,?_,?_,?_⟩
  · intro m
    apply e.injective
    rw [map_nsmul,he,he,hTL,hTL,zero_add,one_nsmul]
  · intro heq
    have heq' : toLaurent (T 0).y =
        (S.map toLaurent).negY (toLaurent (T 0).x) (toLaurent (T 0).y) := by
      rw [← hxs,← hys,← seriesModel_laurent,scaled_negY]
      exact congrArg (fun z => t^3*z) heq
    rw [map_negY] at heq'
    have heq'' := congrArg toResidue (toLaurent_injective heq')
    rw [← map_negY,hSW,(hres 0).1,(hres 0).2] at heq''
    norm_num [cusp,negY] at heq''
  · intro m hm heq
    have hc : toLaurent (T m).x = toLaurent (T 0).x := by rw [← hxs,← hxs,heq]
    have hR := congrArg toResidue (toLaurent_injective hc)
    rw [(hres m).1,(hres 0).1] at hR
    norm_num only [Nat.zero_add, Nat.cast_one, Nat.cast_add, one_pow, div_one] at hR
    have hp : (↑m : F)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    have he2 : ((↑m:F)+1)^2 = 1 := by
      simpa only [one_mul] using ((div_eq_iff (pow_ne_zero 2 hp)).mp hR).symm
    have hm' : (↑m : F) ≠ 0 := Nat.cast_ne_zero.mpr hm
    have hm2 : (↑m : F)+2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (m+1)
    have hh : ((↑m:F)+1)^2 - 1 = (↑m:F)*((↑m:F)+2) := by ring
    exact (mul_ne_zero hm' hm2) (hh ▸ sub_eq_zero.mpr he2)
  · intro m a heq
    have hz : (T m).x = X^2*C a := by
      apply toLaurent_injective
      rw [map_mul,map_pow,← hxs,heq]
      rfl
    have hm : (((m+1:ℕ):F)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hzero := congrArg toResidue hz
    rw [(hres m).1] at hzero
    have hRight : toResidue (X^2*C a) = 0 := by simp [toResidue]
    rw [hRight] at hzero
    exact (div_ne_zero one_ne_zero (pow_ne_zero _ hm)) hzero

omit [CharZero F] [DecidableEq F] [DecidableEq F⸨X⸩] in
private theorem constLaurent_eq_algebraMap :
    constLaurent (F := F) = algebraMap F F⸨X⸩ := by
  apply RingHom.ext
  intro a
  change toLaurent (PowerSeries.C a) = algebraMap F F⸨X⸩ a
  rw [LaurentSeries.algebraMap_apply]
  exact HahnSeries.ofPowerSeries_C a

@[expose] public section

/-- One Laurent point supplies finite nonvertical charts for all positive
multiples of a characteristic-zero Weierstrass curve. Their abscissae are
not constants. -/
theorem exists_laurent_multiplication_trace (W : WeierstrassCurve.Affine F) :
    ∃ (x y : ℕ → F⸨X⸩)
      (h : ∀ m, (W.map (algebraMap F F⸨X⸩)).Nonsingular (x m) (y m)),
      (∀ m, Point.some (x m) (y m) (h m) =
        (m+1) • Point.some (x 0) (y 0) (h 0)) ∧
      y 0 ≠ (W.map (algebraMap F F⸨X⸩)).negY (x 0) (y 0) ∧
      (∀ m, m ≠ 0 → x m ≠ x 0) ∧
      (∀ m (a : F), x m ≠ algebraMap F F⸨X⸩ a) := by
  have h := exists_laurent_affine_trace W
  simp only [constLaurent_eq_algebraMap] at h
  exact h

end

end

end TruthMines.Core.NumberTheory.EllipticArithmetic
