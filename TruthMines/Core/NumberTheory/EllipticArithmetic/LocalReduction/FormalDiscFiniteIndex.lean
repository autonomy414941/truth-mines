module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction.FormalDiscSubgroup
public import Mathlib.GroupTheory.Index
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite index of the actual identity reduction subgroup

Integral affine points form a compact set. The coset of each point contains
an affine neighborhood, including at a singular residue point, because close
distinct points have a large secant slope after negating one of them. The
remaining points are in the identity residue disk.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction

section LargeSlope
open WeierstrassCurve Set
open scoped Classical

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]

private theorem norm_eq_of_sub_lt {x y : K} (h : ‖x - y‖ < ‖y‖) : ‖x‖ = ‖y‖ := by
  apply le_antisymm
  · simpa only [sub_add_cancel] using add_norm_bound h.le (le_refl ‖y‖)
  · by_contra h'
    have hx : ‖x‖ < ‖y‖ := lt_of_not_ge h'
    have hy : ‖y - x‖ < ‖y‖ := by rw [norm_sub_rev]; exact h
    have hz := (IsUltrametricDist.norm_add_le_max (y - x) x).trans_lt (max_lt hy hx)
    exact (lt_irrefl ‖y‖) (by simpa only [sub_add_cancel] using hz)

private theorem norm_add_lt_of_lt {u v : K} {R : ℝ}
    (hu : ‖u‖ < R) (hv : ‖v‖ < R) : ‖u + v‖ < R :=
  (IsUltrametricDist.norm_add_le_max u v).trans_lt (max_lt hu hv)

private theorem norm_sub_lt_of_lt {u v : K} {R : ℝ}
    (hu : ‖u‖ < R) (hv : ‖v‖ < R) : ‖u - v‖ < R := by
  rw [sub_eq_add_neg]
  exact norm_add_lt_of_lt hu (by simpa only [norm_neg] using hv)

private theorem norm_sub_bound {u v : K} {R : ℝ}
    (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) : ‖u - v‖ ≤ R := by
  rw [sub_eq_add_neg]
  exact add_norm_bound hu (by simpa only [norm_neg] using hv)

private theorem norm_le_one_of_near {u v : K}
    (hu : ‖u - v‖ < 1) (hv : ‖v‖ ≤ 1) : ‖u‖ ≤ 1 := by
  rw [← sub_add_cancel u v]
  exact add_norm_bound hu.le hv

private theorem norm_add_eq_of_right_smaller {u v : K}
    (h : ‖v‖ < ‖u‖) : ‖u + v‖ = ‖u‖ := by
  apply norm_eq_of_sub_lt (x := u + v)
  simpa only [show u + v - u = v by abel] using h

private theorem affine_add_specializesInfinity_of_large_slope (W : WeierstrassCurve K)
    (hW : NormIntegral W) {x₁ y₁ x₂ y₂ : K}
    (h₁ : W.toAffine.Nonsingular x₁ y₁) (h₂ : W.toAffine.Nonsingular x₂ y₂)
    (hx₁ : ‖x₁‖ ≤ 1) (hy₁ : ‖y₁‖ ≤ 1) (hx₂ : ‖x₂‖ ≤ 1)
    (hX : x₁ ≠ x₂) (hL : 1 < ‖W.toAffine.slope x₁ x₂ y₁ y₂‖) :
    nativeProjectiveSpecializesInfinity W (Affine.Point.some x₁ y₁ h₁ + Affine.Point.some x₂ y₂ h₂) := by
  let L := W.toAffine.slope x₁ x₂ y₁ y₂
  let X := W.toAffine.addX x₁ x₂ L
  let Y := W.toAffine.addY x₁ x₂ y₁ L
  have hpos : 0 < ‖L‖ := zero_lt_one.trans hL
  have hs : ‖L‖ < ‖L‖ ^ 2 := by nlinarith
  have hs' : ‖L‖ ^ 2 < ‖L‖ * ‖L‖ ^ 2 := by
    exact lt_mul_of_one_lt_left (by positivity) hL
  have ha : ‖W.a₁ * L‖ ≤ ‖L‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_left hpos.le hW.norm_a₁
  have hErrX : ‖W.a₁ * L - W.a₂ - x₁ - x₂‖ ≤ ‖L‖ :=
    norm_sub_bound (norm_sub_bound (norm_sub_bound ha (hW.norm_a₂.trans hL.le))
      (hx₁.trans hL.le)) (hx₂.trans hL.le)
  have hXn : ‖X‖ = ‖L‖ ^ 2 := by
    have eq : X = L^2 + (W.a₁ * L - W.a₂ - x₁ - x₂) := by
      dsimp only [X, Affine.addX]
      ring
    rw [eq, norm_add_eq_of_right_smaller, norm_pow]
    exact hErrX.trans_lt (by rwa [norm_pow])
  have hErrY₁ : ‖L*x₁‖ ≤ ‖L‖ ^ 2 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right hpos.le hx₁).trans hs.le
  have hErrY₂ : ‖W.a₁*X‖ ≤ ‖L‖ ^ 2 := by
    rw [norm_mul, hXn]
    exact mul_le_of_le_one_left (sq_nonneg _) hW.norm_a₁
  have hErrY : ‖L*x₁ - y₁ - W.a₁*X - W.a₃‖ ≤ ‖L‖ ^ 2 :=
    norm_sub_bound (norm_sub_bound
      (norm_sub_bound hErrY₁ (hy₁.trans (hL.trans hs).le)) hErrY₂) (hW.norm_a₃.trans (hL.trans hs).le)
  have hYn : ‖Y‖ = ‖L‖ * ‖L‖ ^ 2 := by
    have eq : Y = -(L*X) + (L*x₁ - y₁ - W.a₁*X - W.a₃) := by
      dsimp only [Y, Affine.addY, Affine.negY, Affine.negAddY, X]
      ring
    rw [eq, norm_add_eq_of_right_smaller, norm_neg, norm_mul, hXn]
    exact hErrY.trans_lt (by rwa [norm_neg, norm_mul, hXn])
  rw [Affine.Point.add_some (fun h => hX h.1)]
  apply (nativeProjectiveSpecializesInfinity_iff W _).mpr
  exact reduces_infinity_affine_iff.mpr ⟨by rw [hYn]; exact hL.trans (hs.trans hs'),
    by rw [hXn,hYn]; exact hs'⟩

private theorem nativeAffine_nonintegral_to_infinity (W : WeierstrassCurve K)
    (hW : NormIntegral W) {x y : K} (hP : W.toAffine.Nonsingular x y) :
    (‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1) ∨
      nativeProjectiveSpecializesInfinity W (Affine.Point.some x y hP) := by
  have hEq := (affineError_zero_iff W x y).mpr hP.1
  have eq : y^2 + (W.a₁*x + W.a₃)*y = x^3 + (W.a₂*x^2 + W.a₄*x + W.a₆) := by
    unfold affineError at hEq
    linear_combination hEq
  by_cases hx : ‖x‖ ≤ 1
  · left
    refine ⟨hx, ?_⟩
    by_contra! hy
    have hcoef : ‖W.a₁*x + W.a₃‖ ≤ 1 := add_norm_bound
      (by rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hW.norm_a₁).trans hx) hW.norm_a₃
    have hL : ‖(W.a₁*x + W.a₃)*y‖ ≤ ‖y‖ := by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) hcoef
    have hy₂ : ‖y‖ < ‖y‖ ^ 2 := by nlinarith
    have hb : ‖y^2 + (W.a₁*x + W.a₃)*y‖ = ‖y‖ ^ 2 :=
      (norm_add_eq_of_right_smaller (by rw [norm_pow]; exact hL.trans_lt hy₂)).trans (norm_pow _ _)
    have hR : ‖x^3 + (W.a₂*x^2 + W.a₄*x + W.a₆)‖ ≤ 1 := by
      apply add_norm_bound (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx)
      apply add_norm_bound _ hW.norm_a₆
      apply add_norm_bound
      · rw [norm_mul, norm_pow]
        exact (mul_le_of_le_one_left (by positivity) hW.norm_a₂).trans (pow_le_one₀ (norm_nonneg _) hx)
      · rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) hW.norm_a₄).trans hx
    rw [← eq, hb] at hR
    exact (not_lt_of_ge hR) (hy.trans hy₂)
  · have hx₀ : 1 < ‖x‖ := lt_of_not_ge hx
    have xp : 0 < ‖x‖ := zero_lt_one.trans hx₀
    have hx₂ : ‖x‖ ≤ ‖x‖ ^ 2 := by nlinarith
    have hx₃ : ‖x‖ ^ 2 < ‖x‖ ^ 3 := by
      rw [pow_succ]
      exact lt_mul_of_one_lt_right (by positivity) hx₀
    have hR₀ : ‖W.a₂*x^2 + W.a₄*x + W.a₆‖ ≤ ‖x‖ ^ 2 := by
      apply add_norm_bound _ (hW.norm_a₆.trans (hx₀.le.trans hx₂))
      apply add_norm_bound
      · rw [norm_mul, norm_pow]
        exact mul_le_of_le_one_left (by positivity) hW.norm_a₂
      · rw [norm_mul]
        exact (mul_le_of_le_one_left xp.le hW.norm_a₄).trans hx₂
    have hR : ‖x^3 + (W.a₂*x^2 + W.a₄*x + W.a₆)‖ = ‖x‖ ^ 3 :=
      (norm_add_eq_of_right_smaller (by rw [norm_pow]; exact hR₀.trans_lt hx₃)).trans (norm_pow _ _)
    have hxy : ‖x‖ < ‖y‖ := by
      by_contra! h
      have hL : ‖y^2 + (W.a₁*x + W.a₃)*y‖ ≤ ‖x‖ ^ 2 := by
        apply add_norm_bound (by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h _)
        have hcoef : ‖W.a₁*x + W.a₃‖ ≤ ‖x‖ := add_norm_bound
          (by rw [norm_mul]; exact mul_le_of_le_one_left xp.le hW.norm_a₁)
          (hW.norm_a₃.trans hx₀.le)
        rw [norm_mul, pow_two]
        exact mul_le_mul hcoef h (norm_nonneg _) xp.le
      rw [eq,hR] at hL
      exact (not_lt_of_ge hL) hx₃
    right
    exact (nativeProjectiveSpecializesInfinity_iff W _).mpr
      (reduces_infinity_affine_iff.mpr ⟨hx₀.trans hxy,hxy⟩)

end LargeSlope


section LocalCoset
open WeierstrassCurve Set
open scoped Classical

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]

private theorem nativeAffine_negY_norm (W : WeierstrassCurve K) (hW : NormIntegral W)
    {x y : K} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖W.toAffine.negY x y‖ ≤ 1 := by
  unfold Affine.negY
  apply norm_sub_bound _ hW.norm_a₃
  apply norm_sub_bound (by rwa [norm_neg])
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hW.norm_a₁).trans hx

/-- Close integral affine points lie in the same coset of the identity
residue disk, including when their reduced point is singular. -/
private theorem nativeIntegralAffine_locally_in_infinity_coset (W : WeierstrassCurve K)
    (hW : NormIntegral W) {x y : K} (hP : W.toAffine.Nonsingular x y)
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ∃ r : ℝ, 0 < r ∧ ∀ {u v : K} (hQ : W.toAffine.Nonsingular u v),
      ‖u - x‖ < r → ‖v - y‖ < r →
      nativeProjectiveSpecializesInfinity W
        (Affine.Point.some u v hQ + (-Affine.Point.some x y hP)) := by
  let d := y - W.toAffine.negY x y
  let a := affineGradientX W x y
  let r := if d = 0 then min 1 ‖a‖ else min 1 ‖d‖
  have hh := (W.toAffine.nonsingular_iff' _ _).mp hP
  have hd (hd₀ : d = 0) : affineGradientY W x y = 0 := by
    rw [show affineGradientY W x y = d by unfold d Affine.negY affineGradientY; ring, hd₀]
  have hr : 0 < r := by
    dsimp only [r]
    split
    · rename_i hd₀
      exact lt_min zero_lt_one (norm_pos_iff.mpr (hh.2.resolve_right
        (show ¬affineGradientY W x y ≠ 0 from not_ne_iff.mpr (hd hd₀))))
    · rename_i hdn
      exact lt_min zero_lt_one (norm_pos_iff.mpr hdn)
  have hr₁ : r ≤ 1 := by
    dsimp only [r]
    split <;> exact min_le_left _ _
  refine ⟨r,hr, ?_⟩
  intro u v hQ hu hv
  have hu₁ := norm_le_one_of_near (hu.trans_le hr₁) hx
  have hv₁ := norm_le_one_of_near (hv.trans_le hr₁) hy
  by_cases hux : u = x
  · have hvy : v = y := by
      rcases Affine.Y_eq_of_X_eq hQ.1 hP.1 hux with he | he
      · exact he
      by_cases hd₀ : d = 0
      · exact he.trans (sub_eq_zero.mp hd₀).symm
      · have hrd : r ≤ ‖d‖ := by rw [show r = min 1 ‖d‖ from ite_eq_right hd₀]; exact min_le_right _ _
        have hV : ‖v - y‖ = ‖d‖ := by rw [he, show W.toAffine.negY x y - y = -d by dsimp [d]; ring, norm_neg]
        exact (not_lt_of_ge hrd (hV ▸ hv)).elim
    subst u
    subst v
    simp only [add_neg_cancel]
    exact trivial
  · have hgap : ‖u - x‖ < ‖v - W.toAffine.negY x y‖ := by
      by_cases hd₀ : d = 0
      · have hra : r ≤ ‖a‖ := by rw [show r = min 1 ‖a‖ from ite_eq_left hd₀]; exact min_le_right _ _
        let A := W.a₁*y - (u^2 + u*x + x^2) - W.a₂*(u+x) - W.a₄
        let B := v + y + W.a₁*u + W.a₃
        have hA : ‖A‖ = ‖a‖ := by
          apply norm_eq_of_sub_lt
          have E : A - a = -(u-x) * (u + x + x + W.a₂) := by
            dsimp only [A,a,affineGradientX]
            ring
          rw [E,norm_mul,norm_neg]
          exact (mul_le_of_le_one_right (norm_nonneg _) (add_norm_bound
            (add_norm_bound (add_norm_bound hu₁ hx) hx) hW.norm_a₂)).trans_lt (hu.trans_le hra)
        have hB : ‖B‖ < ‖a‖ := by
          have E : B = (v-y) + W.a₁*(u-x) + d := by
            dsimp only [B,d,Affine.negY]
            ring
          rw [E, hd₀, add_zero]
          apply norm_add_lt_of_lt (hv.trans_le hra)
          rw [norm_mul]
          exact (mul_le_of_le_one_left (norm_nonneg _) hW.norm_a₁).trans_lt (hu.trans_le hra)
        have hEq₁ := (affineError_zero_iff W u v).mpr hQ.1
        have hEq₂ := (affineError_zero_iff W x y).mpr hP.1
        have hdiff : A*(u-x) = -(B*(v-y)) := by
          dsimp only [A,B]
          unfold affineError at hEq₁ hEq₂
          linear_combination hEq₁ - hEq₂
        have hprod := congrArg norm hdiff
        rw [norm_mul, norm_neg, norm_mul] at hprod
        have hN : W.toAffine.negY x y = y := (sub_eq_zero.mp hd₀).symm
        rw [hN]
        by_contra! hle
        have hbad : ‖B‖ * ‖v-y‖ < ‖A‖ * ‖u-x‖ := by
          refine (mul_le_mul_of_nonneg_left hle (norm_nonneg _)).trans_lt ?_
          rw [hA]
          exact mul_lt_mul_of_pos_right hB (norm_pos_iff.mpr (sub_ne_zero.mpr hux))
        exact (not_lt_of_ge hprod.le) hbad
      · have hrd : r ≤ ‖d‖ := by rw [show r = min 1 ‖d‖ from ite_eq_right hd₀]; exact min_le_right _ _
        have hE : ‖v - W.toAffine.negY x y‖ = ‖d‖ := by
          apply norm_eq_of_sub_lt
          rw [show v - W.toAffine.negY x y - d = v-y by dsimp only [d]; ring]
          exact hv.trans_le hrd
        exact (hu.trans_le hrd).trans_eq hE.symm
    have hs : 1 < ‖W.toAffine.slope u x v (W.toAffine.negY x y)‖ := by
      rw [Affine.slope_of_X_ne hux, norm_div]
      exact (one_lt_div (norm_pos_iff.mpr (sub_ne_zero.mpr hux))).mpr hgap
    rw [Affine.Point.neg_some]
    exact affine_add_specializesInfinity_of_large_slope W hW hQ _ hu₁ hv₁ hx hux hs

end LocalCoset


section PadicFiniteIndex
open WeierstrassCurve Set
open scoped Classical Padic
open TruthMines.Core.NumberTheory.Arith.Local (integers)

variable (p : ℕ) [Fact p.Prime]

/-- The native identity residue disk has finite index in the full group
of rational p-adic points. Compactness is needed only for the closed
bounded affine integral locus; every nonintegral point is already in the
identity residue disk. -/
theorem padicNativeFormalDisc_finiteQuotient (W : WeierstrassCurve ℚ_[p])
    [W.IsElliptic] [W.IsIntegral (integers ℚ_[p])] :
    Finite (W.toAffine.Point ⧸ padicNativeFormalDisc p W) := by
  let K := ℚ_[p]
  let H := padicNativeFormalDisc p W
  let C : Set (K × K) :=
    {z | W.toAffine.Equation z.1 z.2 ∧ ‖z.1‖ ≤ 1 ∧ ‖z.2‖ ≤ 1}
  let P (z : C) : W.toAffine.Point := .some z.val.1 z.val.2
    ((W.toAffine.equation_iff_nonsingular).mp z.property.1)
  have hclosed : IsClosed {z : K × K | W.toAffine.Equation z.1 z.2} := by
    simp_rw [← affineError_zero_iff, affineError]
    exact isClosed_eq (by fun_prop) continuous_const
  have hC : IsCompact C := by
    have h := (isCompact_closedBall (0 : K) 1).prod (isCompact_closedBall (0 : K) 1)
    have h₂ := h.inter_right hclosed
    convert h₂ using 1
    ext z
    simp only [C, mem_ofPred_eq, mem_inter_iff, mem_prod, Metric.mem_closedBall, dist_zero_right]
    tauto
  have hW := normIntegral_of_isIntegral W
  have hu (z : C) : ∃ r : ℝ, 0 < r ∧ ∀ t : C, dist t.val z.val < r →
      P t - P z ∈ H := by
    have hz := (W.toAffine.equation_iff_nonsingular).mp z.property.1
    obtain ⟨r,hr,hact⟩ := nativeIntegralAffine_locally_in_infinity_coset W hW hz
      z.property.2.1 z.property.2.2
    refine ⟨r,hr,?_⟩
    intro t ht
    rw [Prod.dist_eq, max_lt_iff] at ht
    exact hact ((W.toAffine.equation_iff_nonsingular).mp t.property.1)
      (calc ‖(t.val.1 : ℚ_[p]) - (z.val.1 : ℚ_[p])‖ = dist t.val.1 z.val.1 :=
              (dist_eq_norm (_ : ℚ_[p]) (_ : ℚ_[p])).symm
            _ < r := ht.1)
      (calc ‖(t.val.2 : ℚ_[p]) - (z.val.2 : ℚ_[p])‖ = dist t.val.2 z.val.2 :=
              (dist_eq_norm (_ : ℚ_[p]) (_ : ℚ_[p])).symm
            _ < r := ht.2)
  choose radii hpositive hact using hu
  let U (z : C) := Metric.ball z.val (radii z)
  obtain ⟨S,hS⟩ := hC.elim_finite_subcover U (fun _ => Metric.isOpen_ball) (by
    intro x hx
    exact Set.mem_iUnion.mpr ⟨⟨x,hx⟩,Metric.mem_ball_self (hpositive ⟨x,hx⟩)⟩)
  let f : W.toAffine.Point →+ (W.toAffine.Point ⧸ H) := QuotientAddGroup.mk' H
  let T : Finset (W.toAffine.Point ⧸ H) := insert 0 (S.image (f ∘ P))
  have hmem (x : W.toAffine.Point) : f x ∈ T := by
    cases x with
    | zero =>
      rw [show (Affine.Point.zero : W.toAffine.Point) = 0 from rfl, map_zero]
      exact Finset.mem_insert_self _ _
    | some a b ha =>
      rcases nativeAffine_nonintegral_to_infinity W hW ha with hh | hh
      · let z : C := ⟨(a,b),ha.1,hh.1,hh.2⟩
        obtain ⟨t,ht,hd⟩ := Set.mem_iUnion₂.mp (hS z.property)
        have hq := hact t z hd
        have he : f (P z) = f (P t) := QuotientAddGroup.eq_iff_sub_mem.mpr hq
        change f (P z) ∈ T
        rw [he]
        exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem (f ∘ P) ht)
      · have hq : f (Affine.Point.some a b ha) = f 0 :=
          QuotientAddGroup.eq_iff_sub_mem.mpr (by rw [sub_zero]; exact hh)
        rw [hq, map_zero]
        exact Finset.mem_insert_self _ _
  have hAll : (Set.univ : Set (W.toAffine.Point ⧸ H)) ⊆ (T : Set _) := by
    intro q _
    refine Quotient.inductionOn' q ?_
    exact hmem
  exact Set.finite_univ_iff.mp ((T.finite_toSet).subset hAll)

end PadicFiniteIndex

end TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction
