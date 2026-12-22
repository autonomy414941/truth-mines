module
public import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.LocalMinimalPolynomials
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.FieldTheory.Perfect
import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms

/-!
# Local Euler factors and smooth reduction mass

For an elliptic curve over the fraction field of a DVR with finite residue field of
cardinality `q`, the local polynomial at `q⁻¹` is the cardinality of the smooth
part of the actual reduced minimal Weierstrass curve divided by `q`. This is the
finite-residue factor in the local Tamagawa measure, separate from the index of
the nonsingular-reduction subgroup of the local point group.

The singular count uses the tangent directions from the singular point
(Silverman, *The Arithmetic of Elliptic Curves*, III.2.5) and the same split
test as the existing local polynomial. No residue characteristics are excluded.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.RationalEuler

open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical

variable {F : Type*} [Field F]

private def singularOriginCurve (a b : F) : WeierstrassCurve F := ⟨a, b, 0, 0, 0⟩

private def tangentValue (a b t : F) : F := t ^ 2 + a * t - b

private theorem singularOriginCurve_equation (a b x y : F) :
    (singularOriginCurve a b).toAffine.Equation x y ↔
      y ^ 2 + a * x * y = x ^ 3 + b * x ^ 2 := by
  rw [Affine.equation_iff]
  simp [singularOriginCurve]

private theorem nonsingular_singularOriginCurve (a b x y : F) :
    (singularOriginCurve a b).toAffine.Nonsingular x y ↔
      (y ^ 2 + a * x * y = x ^ 3 + b * x ^ 2) ∧ x ≠ 0 := by
  rw [Affine.nonsingular_iff', singularOriginCurve_equation]
  simp only [singularOriginCurve, toAffine, add_zero]
  constructor
  · rintro ⟨he, hn⟩
    refine ⟨he, ?_⟩
    intro hx
    subst x
    have hy : y ^ 2 = 0 := by simpa using he
    have hy0 : y = 0 := by
      by_contra hy0
      exact pow_ne_zero 2 hy0 hy
    subst y
    simp at hn
  · rintro ⟨he, hx⟩
    refine ⟨he, ?_⟩
    by_contra! hn
    obtain ⟨hdx, hdy⟩ := hn
    have hx0 : x ^ 3 = 0 := by
      linear_combination 2 * (sub_eq_zero.mpr he) - x * hdx - y * hdy
    exact pow_ne_zero 3 hx hx0

private theorem normalizedSlope_eq_x (a b x y : F) (h :
    (singularOriginCurve a b).toAffine.Nonsingular x y) :
    tangentValue a b (y / x) = x := by
  let t := y / x
  have ⟨he, hx⟩ := (nonsingular_singularOriginCurve a b x y).mp h
  have ht : t * x = y := div_mul_cancel₀ _ hx
  rw [← ht] at he
  change tangentValue a b t = x
  apply mul_left_cancel₀ (pow_ne_zero 2 hx)
  unfold tangentValue
  linear_combination he

/-- The genuine smooth point set of a Weierstrass cubic with its singularity at the origin
is the slope line minus the tangent directions, together with the point at infinity. -/
private def normalizedSingularPointEquivSlopes (a b : F) :
    (singularOriginCurve a b).toAffine.Point ≃ Option {t : F // tangentValue a b t ≠ 0} := by
  let e : {xy : F × F // (singularOriginCurve a b).toAffine.Nonsingular xy.1 xy.2} ≃
      {t : F // tangentValue a b t ≠ 0} :=
    { toFun := fun p ↦ ⟨p.1.2 / p.1.1, by
        rw [normalizedSlope_eq_x a b _ _ p.2]
        exact ((nonsingular_singularOriginCurve a b _ _).mp p.2).2⟩
      invFun := fun t ↦ ⟨(tangentValue a b t, t * tangentValue a b t),
        (nonsingular_singularOriginCurve a b _ _).mpr ⟨by
          unfold tangentValue
          ring, t.2⟩⟩
      left_inv := by
        intro p
        have h := normalizedSlope_eq_x a b _ _ p.2
        have hX := ((nonsingular_singularOriginCurve a b _ _).mp p.2).2
        apply Subtype.ext
        apply Prod.ext
        · exact h
        · dsimp
          rw [h, div_mul_cancel₀ _ hX]
      right_inv := by
        intro t
        apply Subtype.ext
        exact mul_div_cancel_right₀ _ t.2 }
  exact (nonsingularPointEquiv (singularOriginCurve a b).toAffine).trans (Equiv.optionCongr e)

/-- Counting the smooth point set by the removed tangent roots, without splitting assumptions
and in every residue characteristic. -/
private theorem card_normalizedSingularPoint_add_tangentRoots [Finite F] (a b : F) :
    Nat.card (singularOriginCurve a b).toAffine.Point +
      Nat.card {t : F // tangentValue a b t = 0} = Nat.card F + 1 := by
  classical
  let e := normalizedSingularPointEquivSlopes a b
  rw [Nat.card_congr e]
  have hopt : Nat.card (Option {t : F // tangentValue a b t ≠ 0}) =
      Nat.card {t : F // tangentValue a b t ≠ 0} + 1 := by
    have := Fintype.ofFinite {t : F // tangentValue a b t ≠ 0}
    simp only [Nat.card_eq_fintype_card, Fintype.card_option]
  rw [hopt]
  have hsplit := Nat.card_congr (Equiv.sumCompl (fun t : F ↦ tangentValue a b t = 0))
  rw [Nat.card_sum] at hsplit
  change Nat.card {t : F // tangentValue a b t = 0} +
    Nat.card {t : F // tangentValue a b t ≠ 0} = Nat.card F at hsplit
  omega

private theorem prime_power_surj_of_natCast_eq_zero [Finite F] {p : ℕ}
    (hp : p.Prime) (hzero : (p : F) = 0) :
    Function.Surjective (fun x : F ↦ x ^ p) := by
  have : CharP F p := (CharP.charP_iff_prime_eq_zero (R := F) hp).mpr hzero
  have : Fact p.Prime := ⟨hp⟩
  exact surjective_frobenius F p

private theorem tangent_roots_eq_pair {a b t : F} (ht : tangentValue a b t = 0) :
    ({x : F | tangentValue a b x = 0} : Set F) = {t, -a - t} := by
  ext x
  have hfactor : tangentValue a b x = (x - t) * (x - (-a - t)) := by
    unfold tangentValue at *
    linear_combination ht
  simp [hfactor, mul_eq_zero, sub_eq_zero]

private theorem tangent_discr_eq_zero_of_double {a b t : F} (ht : tangentValue a b t = 0)
    (heq : -a - t = t) : a ^ 2 + 4 * b = 0 := by
  have ha : a = -2 * t := by linear_combination -heq
  rw [ha] at ht ⊢
  unfold tangentValue at ht
  linear_combination -4 * ht

private theorem tangent_exists_double_of_discr_eq_zero [Finite F] {a b : F}
    (hd : a ^ 2 + 4 * b = 0) : ∃ t, tangentValue a b t = 0 ∧ -a - t = t := by
  by_cases h2 : (2 : F) = 0
  · have ha2 : a ^ 2 = 0 := by linear_combination hd - 2 * b * h2
    have ha : a = 0 := by by_contra h; exact pow_ne_zero 2 h ha2
    obtain ⟨t, ht⟩ := prime_power_surj_of_natCast_eq_zero Nat.prime_two h2 b
    refine ⟨t, ?_, ?_⟩
    · change t ^ 2 = b at ht
      simp [tangentValue, ha, ht]
    · rw [ha]
      linear_combination -t * h2
  · refine ⟨-a / 2, ?_, ?_⟩
    · unfold tangentValue
      field_simp
      linear_combination -hd
    · field_simp
      ring

private theorem card_singular_tangent_roots [Finite F] (a b : F) :
    Nat.card {t : F // tangentValue a b t = 0} =
      if a ^ 2 + 4 * b = 0 then 1
      else if ∃ t, tangentValue a b t = 0 then 2 else 0 := by
  classical
  change Nat.card (({t : F | tangentValue a b t = 0} : Set F)) = _
  rw [Nat.card_coe_set_eq]
  by_cases hd : a ^ 2 + 4 * b = 0
  · obtain ⟨t, ht, hdouble⟩ := tangent_exists_double_of_discr_eq_zero hd
    rw [ite_eq_left hd, tangent_roots_eq_pair ht, hdouble, Set.pair_eq_singleton, Set.ncard_singleton]
  · rw [ite_eq_right hd]
    by_cases hex : ∃ t, tangentValue a b t = 0
    · obtain ⟨t, ht⟩ := hex
      rw [ite_eq_left ⟨t, ht⟩, tangent_roots_eq_pair ht]
      exact Set.ncard_pair fun h ↦ hd (tangent_discr_eq_zero_of_double ht h.symm)
    · have hs : ({t : F | tangentValue a b t = 0} : Set F) = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        exact fun t ht ↦ hex ⟨t, ht⟩
      rw [ite_eq_right hex, hs, Set.ncard_empty]

private def singularShift (x y : F) : VariableChange F := ⟨1, x, 0, y⟩

private theorem singularPoint_of_charNeTwoNF (V : WeierstrassCurve F)
    [V.IsCharNeTwoNF] (x : F) (heq : x ^ 3 + V.a₂ * x ^ 2 + V.a₄ * x + V.a₆ = 0)
    (hdx : 3 * x ^ 2 + 2 * V.a₂ * x + V.a₄ = 0) :
    V.toAffine.Equation x 0 ∧ ¬ V.toAffine.Nonsingular x 0 := by
  have hE : V.toAffine.Equation x 0 := by
    rw [Affine.equation_iff]
    simpa using heq.symm
  refine ⟨hE, ?_⟩
  rw [Affine.nonsingular_iff']
  simp [hdx]

private theorem exists_affine_singular_of_discr_eq_zero [Finite F]
    (V : WeierstrassCurve F) (hΔ : V.Δ = 0) :
    ∃ x y, V.toAffine.Equation x y ∧ ¬ V.toAffine.Nonsingular x y := by
  have sendBack (T : VariableChange F) (x y : F)
      (h : (T • V).toAffine.Equation x y ∧ ¬ (T • V).toAffine.Nonsingular x y) :
      ∃ x y, V.toAffine.Equation x y ∧ ¬ V.toAffine.Nonsingular x y := by
    rw [variableChange_equation_iff, variableChange_nonsingular_iff] at h
    exact ⟨variableChangeX T x, variableChangeY T x y, h⟩
  have htranslated (T : VariableChange F) : (T • V).Δ = 0 := by
    rw [variableChange_Δ,hΔ,mul_zero]
  by_cases htwo : (2 : F) = 0
  · have : CharP F 2 := (CharP.charP_iff_prime_eq_zero (R := F) Nat.prime_two).mpr htwo
    by_cases ha : V.a₁ = 0
    · have ha3pow : V.a₃ ^ 4 = 0 := by simpa [V.Δ_of_char_two, ha] using hΔ
      have ha₃ : V.a₃ = 0 := by by_contra hn; exact pow_ne_zero 4 hn ha3pow
      obtain ⟨x, hx⟩ := prime_power_surj_of_natCast_eq_zero Nat.prime_two htwo V.a₄
      obtain ⟨y, hy⟩ := prime_power_surj_of_natCast_eq_zero Nat.prime_two htwo
        (x ^ 3 + V.a₂ * x ^ 2 + V.a₄ * x + V.a₆)
      change x ^ 2 = V.a₄ at hx
      change y ^ 2 = x ^ 3 + V.a₂ * x ^ 2 + V.a₄ * x + V.a₆ at hy
      refine ⟨x, y, (Affine.equation_iff (W := V.toAffine) x y).mpr
        (by simpa [ha, ha₃] using hy), ?_⟩
      rw [Affine.nonsingular_iff']
      rintro ⟨_, hd | hd⟩
      · apply hd
        have hD : 3 * x ^ 2 + 2 * V.a₂ * x + V.a₄ = 0 := by
          linear_combination 3 * hx + (2 * V.a₄ + V.a₂ * x) * htwo
        change V.a₁ * y - (3 * x ^ 2 + 2 * V.a₂ * x + V.a₄) = 0
        rw [ha, hD, zero_mul, sub_zero]
      · apply hd
        change 2 * y + V.a₁ * x + V.a₃ = 0
        simp [htwo, ha, ha₃]
    · let x := -V.a₃ / V.a₁
      let y := (V.a₄ + 3 * x ^ 2) / V.a₁
      let T := singularShift x y
      let W := T • V
      have hx : x * V.a₁ = -V.a₃ := div_mul_cancel₀ _ ha
      have hy : y * V.a₁ = V.a₄ + 3 * x ^ 2 := div_mul_cancel₀ _ ha
      have hw₁ : W.a₁ = V.a₁ := by
        simp [W,T,singularShift,variableChange_a₁]
      have hw₃ : W.a₃ = 0 := by
        simp [W,T,singularShift,variableChange_a₃,htwo,hx]
      have hw₄ : W.a₄ = 0 := by
        simp [W,T,singularShift,variableChange_a₄,htwo,hy]
      have hprod : V.a₁ ^ 4 * (V.a₁ ^ 2 * W.a₆) = 0 := by
        have hWΔ : W.Δ = 0 := htranslated T
        simpa [W.Δ_of_char_two, W.b₈_of_char_two, hw₁, hw₃, hw₄] using hWΔ
      have hw₆ : W.a₆ = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left (pow_ne_zero 4 ha))).resolve_left
          (pow_ne_zero 2 ha)
      exact sendBack T 0 0 (by
        change W.toAffine.Equation 0 0 ∧ ¬ W.toAffine.Nonsingular 0 0
        simp [Affine.nonsingular_zero,hw₃,hw₄,hw₆])
  · have : Invertible (2 : F) := invertibleOfNonzero htwo
    by_cases hthree : (3 : F) = 0
    · have : CharP F 3 := (CharP.charP_iff_prime_eq_zero (R := F) Nat.prime_three).mpr hthree
      let T := V.toCharNeTwoNF
      let W := T • V
      let A := W.a₂
      let B := W.a₄
      let C := W.a₆
      have : W.IsCharNeTwoNF := V.toCharNeTwoNF_spec
      have hd' : -(A ^ 2) * (A * C - B ^ 2) - 8 * (-B) ^ 3 = 0 := by
        have hWΔ : W.Δ = 0 := htranslated T
        rw [W.Δ_of_char_three, W.b₂_of_char_three, W.b₄_of_char_three,
          W.b₈_of_char_three] at hWΔ
        simpa [A, B, C] using hWΔ
      have hd : A ^ 2 * B ^ 2 - A ^ 3 * C - B ^ 3 = 0 := by
        linear_combination hd' - 3 * B ^ 3 * hthree
      by_cases hA : A = 0
      · have hB3 : B ^ 3 = 0 := by simpa [hA] using hd
        have hB : B = 0 := by by_contra hn; exact pow_ne_zero 3 hn hB3
        obtain ⟨r, hr⟩ := prime_power_surj_of_natCast_eq_zero Nat.prime_three hthree (-C)
        change r ^ 3 = -C at hr
        exact sendBack T r 0 (singularPoint_of_charNeTwoNF W r
          (by change r ^ 3 + A * r ^ 2 + B * r + C = 0; simp [hA,hB,hr])
          (by change 3 * r ^ 2 + 2 * A * r + B = 0; simp [hthree,hA,hB]))
      · let r := B / A
        have hAr : A * r = B := by rw [mul_comm]; exact div_mul_cancel₀ _ hA
        apply sendBack T r 0
        refine singularPoint_of_charNeTwoNF W r ?_ ?_
        · change r ^ 3 + A * r ^ 2 + B * r + C = 0
          dsimp [r]
          field_simp [hA]
          linear_combination -hd + A ^ 2 * B ^ 2 * hthree
        · change 3 * r ^ 2 + 2 * A * r + B = 0
          linear_combination 2 * hAr + (r ^ 2 + B) * hthree
    · have : Invertible (3 : F) := invertibleOfNonzero hthree
      let T := V.toShortNF
      let W := T • V
      let A := W.a₄
      let B := W.a₆
      have : W.IsShortNF := V.toShortNF_spec
      have hd' : -8 * (2 * A) ^ 3 - 27 * (4 * B) ^ 2 = 0 := by
        simpa [WeierstrassCurve.Δ, b₂, b₄, b₆, W.a₁_of_isShortNF,
          W.a₂_of_isShortNF, W.a₃_of_isShortNF] using htranslated T
      have h16 : (16 : F) ≠ 0 := by
        exact ne_of_eq_of_ne (show (16 : F) = 2 ^ 4 by norm_num) (pow_ne_zero 4 htwo)
      have hd : 4 * A ^ 3 + 27 * B ^ 2 = 0 := by
        apply (mul_eq_zero.mp ?_).resolve_left h16
        linear_combination -hd'
      by_cases hA : A = 0
      · have h27 : (27 : F) ≠ 0 := by
          exact ne_of_eq_of_ne (show (27 : F) = 3 ^ 3 by norm_num) (pow_ne_zero 3 hthree)
        have hB2 : B ^ 2 = 0 := (mul_eq_zero.mp (by simpa [hA] using hd)).resolve_left h27
        have hB : B = 0 := by by_contra hn; exact pow_ne_zero 2 hn hB2
        exact sendBack T 0 0 (singularPoint_of_charNeTwoNF W 0
          (by change (0 : F)^3 + W.a₂ * 0^2 + A * 0 + B = 0; simp [hB])
          (by change 3 * (0 : F)^2 + 2 * W.a₂ * 0 + A = 0; simp [hA]))
      · let r := -3 * B / (2 * A)
        have hD : 3 * r ^ 2 + A = 0 := by
          dsimp [r]
          field_simp [htwo,hA]
          linear_combination hd
        have hAB : 2 * A * r = -3 * B := by
          dsimp [r]
          field_simp [htwo,hA]
        exact sendBack T r 0 (singularPoint_of_charNeTwoNF W r
          (by
            rw [W.a₂_of_isShortNF]
            change r ^ 3 + 0 * r ^ 2 + A * r + B = 0
            apply (mul_eq_zero.mp ?_).resolve_left hthree
            linear_combination r * hD + hAB)
          (by simp [← (show A = W.a₄ by rfl), hD]))

open Polynomial

private theorem localNodeConstant_shift (V : WeierstrassCurve F) (x y : F) :
    localNodeConstant (singularShift x y • V) = localNodeConstant V := by
  simp only [localNodeConstant, singularShift, variableChange_c₄, variableChange_a₂, variableChange_b₂,
    variableChange_b₄, variableChange_b₆, inv_one, Units.val_one, one_pow, one_mul]
  unfold WeierstrassCurve.c₄
  ring

private theorem nodePolynomial_shift (V : WeierstrassCurve F) (x y : F) :
    localNodePolynomial (singularShift x y • V) = localNodePolynomial V := by
  rw [localNodePolynomial, localNodeConstant_shift, localNodePolynomial]
  simp [singularShift, variableChange_c₄, variableChange_a₁]

private theorem isOrigin_of_singular {V : WeierstrassCurve F} {x y : F}
    (hE : V.toAffine.Equation x y) (hNS : ¬ V.toAffine.Nonsingular x y) :
    singularShift x y • V = singularOriginCurve (singularShift x y • V).a₁
      (singularShift x y • V).a₂ := by
  let W := singularShift x y • V
  have he : W.a₆ = 0 :=
    Affine.equation_zero.mp ((Affine.equation_iff_variableChange (W := V.toAffine) x y).mp hE)
  have hn : ¬ (W.a₃ ≠ 0 ∨ W.a₄ ≠ 0) := by
    have h' : ¬ W.toAffine.Nonsingular 0 0 :=
      fun hh ↦ hNS ((Affine.nonsingular_iff_variableChange x y).mpr hh)
    simpa only [Affine.nonsingular_zero, he, true_and] using h'
  have ha₃ : W.a₃ = 0 := by by_contra h; exact hn (Or.inl h)
  have ha₄ : W.a₄ = 0 := by by_contra h; exact hn (Or.inr h)
  change W = singularOriginCurve W.a₁ W.a₂
  exact WeierstrassCurve.ext rfl rfl ha₃ ha₄ he

private theorem origin_c₄ (a b : F) : (singularOriginCurve a b).c₄ = (a ^ 2 + 4 * b) ^ 2 := by
  simp [singularOriginCurve, WeierstrassCurve.c₄, b₂, b₄]

private theorem nodePolynomial_splits_origin {a b : F} (hc : (singularOriginCurve a b).c₄ ≠ 0) :
    (localNodePolynomial (singularOriginCurve a b)).Splits ↔ ∃ t, tangentValue a b t = 0 := by
  change (C (singularOriginCurve a b).c₄ * X ^ 2 +
      C ((singularOriginCurve a b).a₁ * (singularOriginCurve a b).c₄) * X -
      C (localNodeConstant (singularOriginCurve a b))).Splits ↔ _
  rw [quadratic_splits_iff_exists_root hc]
  have hconst : localNodeConstant (singularOriginCurve a b) = b * (singularOriginCurve a b).c₄ := by
    simp [localNodeConstant, singularOriginCurve, b₄, b₆]
  rw [hconst]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, (mul_eq_zero.mp ?_).resolve_left hc⟩
    change (singularOriginCurve a b).c₄ * t ^ 2 + a * (singularOriginCurve a b).c₄ * t -
      b * (singularOriginCurve a b).c₄ = 0 at ht
    unfold tangentValue
    linear_combination ht
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    change (singularOriginCurve a b).c₄ * t ^ 2 + a * (singularOriginCurve a b).c₄ * t -
      b * (singularOriginCurve a b).c₄ = 0
    unfold tangentValue at ht
    linear_combination (singularOriginCurve a b).c₄ * ht

/-- For every singular Weierstrass cubic over a finite field, the full nonsingular
point count depends on the splitting of the genuine node and includes the point at infinity. -/
private theorem card_smooth_singularWeierstrass [Finite F]
    (V : WeierstrassCurve F) (hΔ : V.Δ = 0) :
    (Nat.card V.toAffine.Point : ℤ) =
      if V.c₄ = 0 then (Nat.card F : ℤ)
      else if (localNodePolynomial V).Splits then Nat.card F - 1 else Nat.card F + 1 := by
  obtain ⟨x, y, hE, hNS⟩ := exists_affine_singular_of_discr_eq_zero V hΔ
  let T := singularShift x y
  let a := (T • V).a₁
  let b := (T • V).a₂
  have hT : T • V = singularOriginCurve a b := isOrigin_of_singular hE hNS
  have hc4 : (singularOriginCurve a b).c₄ = V.c₄ := by
    rw [← hT]
    simp [T, singularShift, variableChange_c₄]
  have hN : localNodePolynomial (singularOriginCurve a b) = localNodePolynomial V := by
    rw [← hT, nodePolynomial_shift]
  have hcard : Nat.card (singularOriginCurve a b).toAffine.Point = Nat.card V.toAffine.Point := by
    rw [← hT]
    exact Nat.card_congr (variableChangeAffinePointEquiv T V)
  have hp := card_normalizedSingularPoint_add_tangentRoots a b
  have hr := card_singular_tangent_roots a b
  rw [← hcard, ← hc4, ← hN]
  by_cases hd : a ^ 2 + 4 * b = 0
  · rw [ite_eq_left hd] at hr
    rw [ite_eq_left (by simp [origin_c₄, hd])]
    omega
  · have hd' : (singularOriginCurve a b).c₄ ≠ 0 := by
      rw [origin_c₄]
      exact pow_ne_zero 2 hd
    rw [ite_eq_right hd] at hr
    rw [ite_eq_right hd', nodePolynomial_splits_origin hd']
    by_cases hex : ∃ t, tangentValue a b t = 0
    · rw [ite_eq_left hex] at hr ⊢
      omega
    · rw [ite_eq_right hex] at hr ⊢
      omega

section LocalEuler

open IsLocalRing IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
variable [Finite (ResidueField R)]

omit [Finite (ResidueField R)] in
private theorem red_mult_iff {W : WeierstrassCurve K} [W.IsMinimal R]
    (hd : (W.reduction R).Δ = 0) :
    W.HasMultiplicativeReduction R ↔ (W.reduction R).c₄ ≠ 0 := by
  let v := valuation K (IsDiscreteValuationRing.maximalIdeal R)
  let I := W.integralModel R
  have hval (z : R) : v (algebraMap R K z) < 1 ↔ residue R z = 0 :=
    (valuation_lt_one_iff_mem (IsDiscreteValuationRing.maximalIdeal R) z).trans
      (residue_eq_zero_iff z).symm
  have hval1 (z : R) : v (algebraMap R K z) = 1 ↔ residue R z ≠ 0 := by
    have hle : v (algebraMap R K z) ≤ 1 :=
      valuation_le_one (IsDiscreteValuationRing.maximalIdeal R) z
    exact ⟨fun he hn ↦ ((hval z).mpr hn).ne he,
      fun hn ↦ le_antisymm hle (le_of_not_gt fun hl ↦ hn ((hval z).mp hl))⟩
  have hd' : residue R I.Δ = 0 := by
    change ((integralModel R W).map (residue R)).Δ = 0 at hd
    rwa [map_Δ] at hd
  have hbad : v W.Δ < 1 := by
    rw [← integralModel_Δ_eq R W]
    exact (hval I.Δ).mpr hd'
  have hc4 : v W.c₄ = 1 ↔ (W.reduction R).c₄ ≠ 0 := by
    rw [← integralModel_c₄_eq R W]
    change v (algebraMap R K I.c₄) = 1 ↔ (I.map (residue R)).c₄ ≠ 0
    rw [map_c₄]
    exact hval1 I.c₄
  exact ⟨fun h ↦ hc4.mp h.multiplicativeReduction, fun h ↦
    ⟨hbad, hc4.mpr h⟩⟩

/-- Nonsingular-reduction mass factor: the actual local Euler polynomial at the inverse residue
cardinality counts the actual smooth reduction points divided by that cardinality. This is
the geometric factor in the normalized local Tamagawa measure, not the component-group index. -/
theorem localEulerPolynomial_inverse_card_eq_smooth_mass_of_isMinimal
    (W : WeierstrassCurve K) [W.IsMinimal R] (hΔ : W.Δ ≠ 0) :
    let q : ℚ := Nat.card (ResidueField R)
    (W.localPolynomial R).eval₂ (Int.castRingHom ℚ) q⁻¹ =
      (Nat.card (W.reduction R).toAffine.Point : ℚ) / q := by
  let q : ℚ := Nat.card (ResidueField R)
  let V := W.reduction R
  have hq : q ≠ 0 := by
    change (Nat.card (ResidueField R) : ℚ) ≠ 0
    exact_mod_cast (Nat.card_pos (α := ResidueField R)).ne'
  change (W.localPolynomial R).eval₂ (Int.castRingHom ℚ) q⁻¹ =
    (Nat.card V.toAffine.Point : ℚ) / q
  rw [dvr_localPolynomial_eq_of_isMinimal R W hΔ]
  by_cases hg : W.HasGoodReduction R
  · rw [ite_eq_left hg]
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_pow, Polynomial.eval₂_C, Polynomial.eval₂_X, Polynomial.eval₂_one]
    change 1 - ((↑(Nat.card (ResidueField R)) + 1 - ↑(Nat.card V.toAffine.Point) : ℤ) : ℚ) * q⁻¹ +
      ((↑(Nat.card (ResidueField R)) : ℤ) : ℚ) * q⁻¹ ^ 2 = (Nat.card V.toAffine.Point : ℚ) / q
    push_cast
    change 1 - (q + 1 - (Nat.card V.toAffine.Point : ℚ)) * q⁻¹ + q * (q⁻¹) ^ 2 =
      (Nat.card V.toAffine.Point : ℚ) / q
    field_simp
    ring
  · rw [ite_eq_right hg]
    have hd : V.Δ = 0 := by
      by_contra hn
      exact hg ((hasGoodReduction_iff_isElliptic_reduction R).mpr
        (V.isElliptic_iff.mpr (isUnit_iff_ne_zero.mpr hn)))
    have hm := red_mult_iff R hd
    have hcount := card_smooth_singularWeierstrass V hd
    by_cases hmul : W.HasMultiplicativeReduction R
    · have hs := hasSplitMultiplicativeReduction_iff_nodePolynomial_splits R hmul
      rw [ite_eq_right (hm.mp hmul), ← hs] at hcount
      by_cases hsplit : W.HasSplitMultiplicativeReduction R
      · rw [ite_eq_left hsplit] at hcount ⊢
        have hcQ : (Nat.card V.toAffine.Point : ℚ) = q - 1 := by
          dsimp [q]
          exact_mod_cast hcount
        rw [hcQ]
        simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_one]
        field_simp
      · rw [ite_eq_right hsplit, ite_eq_left hmul]
        rw [ite_eq_right hsplit] at hcount
        have hcQ : (Nat.card V.toAffine.Point : ℚ) = q + 1 := by
          dsimp [q]
          exact_mod_cast hcount
        rw [hcQ]
        simp only [Polynomial.eval₂_add, Polynomial.eval₂_X, Polynomial.eval₂_one]
        field_simp
    · have hsplit : ¬ W.HasSplitMultiplicativeReduction R :=
        fun h ↦ hmul h.toHasMultiplicativeReduction
      have hc4 : V.c₄ = 0 := by by_contra h; exact hmul (hm.mpr h)
      rw [ite_eq_right hsplit, ite_eq_right hmul, Polynomial.eval₂_one]
      rw [ite_eq_left hc4] at hcount
      have hcQ : (Nat.card V.toAffine.Point : ℚ) = q := by
        dsimp [q]
        exact_mod_cast hcount
      rw [hcQ, div_self hq]

/-- The same identity for the minimal model chosen by Mathlib over the local ring. -/
theorem localEulerPolynomial_inverse_card_eq_smooth_mass
    (W : WeierstrassCurve K) (hΔ : W.Δ ≠ 0) :
    let q : ℚ := Nat.card (ResidueField R)
    (W.localPolynomial R).eval₂ (Int.castRingHom ℚ) q⁻¹ =
      (Nat.card ((W.minimal R).reduction R).toAffine.Point : ℚ) / q := by
  dsimp only
  let T := (W.exists_isMinimal R).choose
  have hmodel : W.minimal R = T • W := rfl
  have hne : (W.minimal R).Δ ≠ 0 := by
    rw [hmodel, variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero 12 (Units.ne_zero _)) hΔ
  have heq : (W.minimal R).localPolynomial R = W.localPolynomial R :=
    dvr_localPolynomial_variableChange R W hΔ T
  rw [← heq]
  exact localEulerPolynomial_inverse_card_eq_smooth_mass_of_isMinimal R _ hne

end LocalEuler

end TruthMines.Core.NumberTheory.EllipticArithmetic.RationalEuler
