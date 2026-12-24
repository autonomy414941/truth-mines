module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction.FormalDiscSubgroup
import all TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction.AffineTranslation

/-!
# Prime-to-`p` torsion in the identity disc and the inertia action

Let `W` be an integral Weierstrass equation over a nonarchimedean field. On the identity residue
disc `E₁` the formal parameter `z = -x/y` is additive to first order:
`‖z(A + B) - z(A) - z(B)‖ ≤ max(‖z(A)‖, ‖z(B)‖)²`. Hence `E₁` has no nonzero point killed by an
integer `m` of norm one, that is, prime to the residue characteristic.

Under good reduction (integral coefficients and unit discriminant) this gives the form of the
injectivity of reduction on prime-to-`p` torsion that is used in Galois cohomology. Let `g` be an
isometric automorphism that fixes the coefficients and acts trivially on the residue field. If
`m • (g P - P) = 0` with `‖m‖ = 1`, then `g P = P`. In particular `g` fixes every point of order
prime to the residue characteristic.

## Main statements

* `norm_nativeZ_add_sub_le`: first-order additivity of the formal parameter on `E₁`.
* `eq_zero_of_nsmul_eq_zero_of_specializesInfinity`: over a complete algebraically closed field of
  characteristic zero, a point of `E₁` killed by an integer of norm one is zero.
* `specializesInfinity_of_one_lt_norm`: on an integral equation, a point with nonintegral
  abscissa lies in `E₁`.
* `map_eq_self_of_nsmul_sub_eq_zero`: under good reduction, a residually trivial isometric
  automorphism `g` with `m • (g P - P) = 0`, `‖m‖ = 1`, fixes `P`.
* `map_eq_self_of_nsmul_eq_zero`: such an automorphism fixes the points killed by `m`.

## Proof

Translate the identity disc by an integral affine point `P` with a unit partial derivative.
Core's secant formulas write a coordinate of `P + A` as `c + z(A) S(z(A))`, where `S` is
integral and Lipschitz and `S(0)` is the unit partial derivative. Comparing `P + (A + B)` with
`(P + A) + B` gives the first-order estimate. If `m • A = 0` and `A ≠ 0`, induction gives
`‖z(m • A) - m z(A)‖ ≤ ‖z(A)‖² < ‖z(A)‖ = ‖m z(A)‖`, which contradicts `z(0) = 0`.

For the inertia statement, map to a complete algebraically closed field. If `P` is integral, then
`g P` lies in the residue disc of `P`. Good reduction makes a partial derivative at `P` a unit, so
the translation by `P` carries `E₁` onto this residue disc and `g P - P ∈ E₁`. Otherwise both
`P` and `g P` lie in `E₁`.

## References

* J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., Proposition IV.3.2(b),
  Proposition VII.3.1 and Proposition VII.4.1.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction

open WeierstrassCurve IsLocalRing
open TruthMines.Core.NumberTheory.Arith.Local (integers mem_integers residue_eq_iff_norm)
open scoped Classical WeierstrassCurve.Affine

section FirstOrder

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]

/-- The ultrametric bookkeeping behind the first-order estimate. -/
private theorem norm_sub_sub_le_of_steps {d t s u S₁ S₂ S₃ : K} (hd : ‖d‖ = 1)
    (hM1 : max ‖t‖ ‖s‖ ≤ 1) (hu : ‖u‖ < 1) (h : u * S₁ = t * S₂ + s * S₃)
    (h₁ : ‖S₁ - d‖ ≤ ‖u‖) (h₂ : ‖S₂ - d‖ ≤ ‖t‖) (h₃ : ‖S₃ - d‖ ≤ max ‖t‖ ‖s‖) :
    ‖u - t - s‖ ≤ max ‖t‖ ‖s‖ ^ 2 := by
  have ht : ‖t‖ ≤ max ‖t‖ ‖s‖ := le_max_left _ _
  have hs : ‖s‖ ≤ max ‖t‖ ‖s‖ := le_max_right _ _
  have hM : 0 ≤ max ‖t‖ ‖s‖ := (norm_nonneg t).trans ht
  have hS (S : K) (r : ℝ) (hr : r ≤ 1) (hS : ‖S - d‖ ≤ r) : ‖S‖ ≤ 1 := by
    rw [← sub_add_cancel S d]
    exact add_norm_bound (hS.trans hr) hd.le
  have hS₁ : ‖S₁‖ = 1 := by
    have hlt : ‖S₁ - d‖ < ‖d‖ := by rw [hd]; exact h₁.trans_lt hu
    have h' := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne
    rwa [sub_add_cancel, max_eq_right hlt.le, hd] at h'
  have huM : ‖u‖ ≤ max ‖t‖ ‖s‖ := by
    by_contra! hlt
    have h2 : ‖t * S₂ + s * S₃‖ ≤ max ‖t‖ ‖s‖ := by
      apply add_norm_bound
      · rw [norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) (hS S₂ _ (ht.trans hM1) h₂)).trans ht
      · rw [norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) (hS S₃ _ hM1 h₃)).trans hs
    rw [← h, norm_mul, hS₁, mul_one] at h2
    exact (not_le.mpr hlt) h2
  have he : (u - t - s) * d = t * (S₂ - d) + s * (S₃ - d) - u * (S₁ - d) := by
    linear_combination h
  have hb : ‖t * (S₂ - d) + s * (S₃ - d) - u * (S₁ - d)‖ ≤ max ‖t‖ ‖s‖ ^ 2 := by
    rw [sub_eq_add_neg]
    refine add_norm_bound (add_norm_bound ?_ ?_) ?_
    · rw [norm_mul, sq]
      exact mul_le_mul ht (h₂.trans ht) (norm_nonneg _) hM
    · rw [norm_mul, sq]
      exact mul_le_mul hs h₃ (norm_nonneg _) hM
    · rw [norm_neg, norm_mul, sq]
      exact mul_le_mul huM (h₁.trans huM) (norm_nonneg _) hM
  rwa [← he, norm_mul, hd, mul_one] at hb

variable [CompleteSpace K]

local notation "O" => integers K

/-- The coordinates of the translate of an identity-disc point by an integral affine point, with
the first-order behaviour of the two secant steps. -/
private theorem add_coordinates (W : WeierstrassCurve K) [W.IsElliptic] [W.IsIntegral O]
    {x y : K} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hP : W.toAffine.Nonsingular x y)
    {Q : W.toAffine.Point} (hQ : nativeProjectiveSpecializesInfinity W Q) :
    ∃ S T : K, ‖S‖ ≤ 1 ∧ ‖T‖ ≤ 1 ∧ ‖S - affineGradientY W x y‖ ≤ ‖nativeZ W Q‖ ∧
      ‖T + affineGradientX W x y‖ ≤ ‖nativeZ W Q‖ ∧
      ∃ hR : W.toAffine.Nonsingular (x + nativeZ W Q * S) (y + nativeZ W Q * T),
        Affine.Point.some x y hP + Q = Affine.Point.some _ _ hR := by
  let hW := normIntegral_of_isIntegral W
  have hQs : ‖nativeZ W Q‖ < 1 :=
    (nativeChart_small_fixed W ((nativeProjectiveSpecializesInfinity_iff W Q).mp hQ)).1
  obtain ⟨hX, hY⟩ := secantSteps_integralLip W hW hx hy (formalDiscUnit_integralLip W hW)
  obtain ⟨hX0, hY0⟩ := translatedSteps_at_zero W x y
  have h0 : (0 : K) ∈ SmallDisc := show ‖(0 : K)‖ < 1 by simp
  have eX := hX.norm_diff _ hQs 0 h0
  have eY := hY.norm_diff _ hQs 0 h0
  simp only [formalDiscUnit_zero, sub_zero, hX0, hY0] at eX eY
  obtain ⟨hR, hEq⟩ := native_add_formal_unit_coordinates W hW hx hP Q hQ
  refine ⟨translatedXStep W x y (nativeZ W Q) (formalDiscUnit W hW (nativeZ W Q)),
    translatedYStep W x y (nativeZ W Q) (formalDiscUnit W hW (nativeZ W Q)),
    hX.norm_le _ hQs, hY.norm_le _ hQs, ?_, ?_, hR, hEq⟩
  · simpa only [affineGradientY] using eX
  · rw [show ∀ c : K, c + affineGradientX W x y =
      c - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) from fun c ↦ by
        unfold affineGradientX; ring]
    exact eY

/-- **First-order additivity of the formal parameter.** Suppose the integral Weierstrass equation
`W` has an integral affine point with a unit partial derivative. On the identity residue disc
`z(A + B) ≡ z(A) + z(B)` modulo the square of the larger of `‖z(A)‖` and `‖z(B)‖`. -/
theorem norm_nativeZ_add_sub_le (W : WeierstrassCurve K) [W.IsElliptic] [W.IsIntegral O]
    {x y : K} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hP : W.toAffine.Nonsingular x y)
    (hgrad : ‖affineGradientX W x y‖ = 1 ∨ ‖affineGradientY W x y‖ = 1)
    {A B : W.toAffine.Point} (hA : nativeProjectiveSpecializesInfinity W A)
    (hB : nativeProjectiveSpecializesInfinity W B)
    (hAB : nativeProjectiveSpecializesInfinity W (A + B)) :
    ‖nativeZ W (A + B) - nativeZ W A - nativeZ W B‖ ≤
      max ‖nativeZ W A‖ ‖nativeZ W B‖ ^ 2 := by
  have small {Q : W.toAffine.Point} (hQ : nativeProjectiveSpecializesInfinity W Q) :
      ‖nativeZ W Q‖ < 1 :=
    (nativeChart_small_fixed W ((nativeProjectiveSpecializesInfinity_iff W Q).mp hQ)).1
  have ht := small hA
  have hu := small hAB
  have hM1 : max ‖nativeZ W A‖ ‖nativeZ W B‖ ≤ 1 := max_le ht.le (small hB).le
  obtain ⟨S₂, T₂, hS₂, hT₂, hdS₂, hdT₂, hR, hPA⟩ := add_coordinates W hx hy hP hA
  have hsx : ‖nativeZ W A * S₂‖ ≤ ‖nativeZ W A‖ := by
    rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) hS₂
  have hsy : ‖nativeZ W A * T₂‖ ≤ ‖nativeZ W A‖ := by
    rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) hT₂
  have hx' : ‖x + nativeZ W A * S₂‖ ≤ 1 := add_norm_bound hx (hsx.trans ht.le)
  have hy' : ‖y + nativeZ W A * T₂‖ ≤ 1 := add_norm_bound hy (hsy.trans ht.le)
  obtain ⟨S₃, T₃, -, -, hdS₃, hdT₃, hR', hPAB⟩ := add_coordinates W hx' hy' hR hB
  obtain ⟨S₁, T₁, -, -, hdS₁, hdT₁, hR'', hPAB'⟩ := add_coordinates W hx hy hP hAB
  have heq : Affine.Point.some x y hP + (A + B) =
      Affine.Point.some _ _ hR + B := by rw [← add_assoc, hPA]
  rw [hPAB', hPAB, Affine.Point.some.injEq] at heq
  obtain ⟨hXe, hYe⟩ := heq
  have hcoef {c : K} (hc : ‖c‖ ≤ 1) : ‖c * nativeZ W A‖ ≤ max ‖nativeZ W A‖ ‖nativeZ W B‖ := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans (le_max_left _ _)
  have hW := normIntegral_of_isIntegral W
  have h2 : ‖(2 : K)‖ ≤ 1 := by simpa using IsUltrametricDist.norm_natCast_le_one K 2
  have h3 : ‖(3 : K)‖ ≤ 1 := by simpa using IsUltrametricDist.norm_natCast_le_one K 3
  have hmul {a b : K} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a * b‖ ≤ 1 := by
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans hb
  rcases hgrad with hgX | hgY
  · refine norm_sub_sub_le_of_steps (d := -affineGradientX W x y) (S₁ := T₁) (S₂ := T₂)
      (S₃ := T₃) (by rw [norm_neg, hgX]) hM1 hu (by linear_combination hYe)
      (by rwa [sub_neg_eq_add]) (by rwa [sub_neg_eq_add]) ?_
    have e : T₃ - -affineGradientX W x y =
        (T₃ + affineGradientX W (x + nativeZ W A * S₂) (y + nativeZ W A * T₂)) +
          (S₂ * (3 * (x + (x + nativeZ W A * S₂)) + 2 * W.a₂) - W.a₁ * T₂) * nativeZ W A := by
      unfold affineGradientX; ring
    rw [e]
    refine add_norm_bound (hdT₃.trans (le_max_right _ _)) (hcoef ?_)
    rw [sub_eq_add_neg]
    refine add_norm_bound (hmul hS₂ (add_norm_bound (hmul h3 (add_norm_bound hx hx'))
      (hmul h2 hW.norm_a₂))) ?_
    rw [norm_neg]; exact hmul hW.norm_a₁ hT₂
  · refine norm_sub_sub_le_of_steps (d := affineGradientY W x y) (S₁ := S₁) (S₂ := S₂)
      (S₃ := S₃) hgY hM1 hu (by linear_combination hXe) hdS₁ hdS₂ ?_
    have e : S₃ - affineGradientY W x y =
        (S₃ - affineGradientY W (x + nativeZ W A * S₂) (y + nativeZ W A * T₂)) +
          (2 * T₂ + W.a₁ * S₂) * nativeZ W A := by
      unfold affineGradientY; ring
    rw [e]
    exact add_norm_bound (hdS₃.trans (le_max_right _ _))
      (hcoef (add_norm_bound (hmul h2 hT₂) (hmul hW.norm_a₁ hS₂)))

end FirstOrder

section Torsion

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]

/-- On an integral Weierstrass equation, a point with nonintegral abscissa specializes to the
point at infinity. -/
theorem specializesInfinity_of_one_lt_norm (W : WeierstrassCurve K) (hW : NormIntegral W)
    {x y : K} (h : W.toAffine.Nonsingular x y) (hx : 1 < ‖x‖) :
    nativeProjectiveSpecializesInfinity W (.some x y h) := by
  rw [nativeProjectiveSpecializesInfinity_iff]
  apply reduces_infinity_affine_iff.mpr
  have hEq := (affineError_zero_iff W x y).mpr h.1
  have eq : y ^ 2 + (W.a₁ * x + W.a₃) * y = x ^ 3 + (W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) := by
    unfold affineError at hEq
    linear_combination hEq
  have hx1 : ‖x‖ ≤ ‖x‖ ^ 2 := le_self_pow₀ hx.le two_ne_zero
  have hlow : ‖W.a₂ * x ^ 2 + W.a₄ * x + W.a₆‖ ≤ ‖x‖ ^ 2 := by
    refine add_norm_bound (add_norm_bound ?_ ?_) (hW.norm_a₆.trans (one_le_pow₀ hx.le))
    · rw [norm_mul, norm_pow]; exact mul_le_of_le_one_left (by positivity) hW.norm_a₂
    · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hW.norm_a₄).trans hx1
  have hlt : ‖W.a₂ * x ^ 2 + W.a₄ * x + W.a₆‖ < ‖x ^ 3‖ := by
    rw [norm_pow]
    exact hlow.trans_lt (pow_lt_pow_right₀ hx (by decide))
  have hR : ‖x ^ 3 + (W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)‖ = ‖x‖ ^ 3 := by
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', max_eq_left hlt.le, norm_pow]
  have hxy : ‖x‖ < ‖y‖ := by
    by_contra! hle
    have hc : ‖W.a₁ * x + W.a₃‖ ≤ ‖x‖ := add_norm_bound
      (by rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) hW.norm_a₁)
      (hW.norm_a₃.trans hx.le)
    have hL : ‖y ^ 2 + (W.a₁ * x + W.a₃) * y‖ ≤ ‖x‖ ^ 2 := by
      apply add_norm_bound
      · rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hle 2
      · rw [norm_mul, sq]; exact mul_le_mul hc hle (norm_nonneg _) (norm_nonneg _)
    rw [eq, hR] at hL
    exact (not_le.mpr (pow_lt_pow_right₀ hx (by decide : 2 < 3))) hL
  exact ⟨hx.trans hxy, hxy⟩

local notation "O" => integers K

/-- Good reduction makes a partial derivative a unit at every integral affine point. -/
private theorem exists_complementaryUnit_of_norm_Δ (W : WeierstrassCurve K) [W.IsIntegral O]
    (hΔ : ‖W.Δ‖ = 1) (X Y : O) (hE : W.toAffine.Equation (X : K) (Y : K)) :
    ∃ useX : Bool, affineComplementaryUnit W (X : K) (Y : K) useX := by
  let V := (W.integralModel O).map (residue O)
  have hΔV : V.Δ ≠ 0 := by
    rw [map_Δ]
    apply (valuationInteger_norm_eq_one_iff_residue_ne_zero _).mp
    rw [← integralModel_Δ_eq O W] at hΔ
    exact hΔ
  have hred : V.toAffine.Equation (residue O X) (residue O Y) := by
    have hE' := (nativeIntegralAffineEquation_iff W X Y).mpr hE
    rw [← affineError_zero_iff, ← affineError_map]
    rw [(affineError_zero_iff _ _ _).mpr hE', map_zero]
  have hns := ((V.toAffine.nonsingular_iff' _ _).mp
    ((V.toAffine.equation_iff_nonsingular_of_Δ_ne_zero hΔV).mp hred)).2
  rcases hns with h | h
  · exact ⟨false, (affineComplementaryUnit_iff W X Y false).mpr h⟩
  · exact ⟨true, (affineComplementaryUnit_iff W X Y true).mpr h⟩

variable [CompleteSpace K] [IsAlgClosed K] [CharZero K]

/-- **No prime-to-`p` torsion in the identity disc.** Over a complete algebraically closed field of
characteristic zero, a point of the identity residue disc of an integral equation that is killed
by an integer of norm one is zero. -/
theorem eq_zero_of_nsmul_eq_zero_of_specializesInfinity (W : WeierstrassCurve K) [W.IsElliptic]
    [W.IsIntegral O] {A : W.toAffine.Point} (hA : nativeProjectiveSpecializesInfinity W A)
    {m : ℕ} (hm : ‖(m : K)‖ = 1) (h : m • A = 0) : A = 0 := by
  have hV : (W.integralModel O).map (algebraMap O K) = W := baseChange_integralModel_eq O W
  obtain ⟨X, Y, hQ, hgrad⟩ := exists_integral_smooth_affinePoint_of_algClosed (W.integralModel O)
  rw [hV] at hQ hgrad
  have hn := (W.toAffine.equation_iff_nonsingular).mp hQ
  have hX : ‖(X : K)‖ ≤ 1 := mem_integers.mp X.property
  have hY : ‖(Y : K)‖ ≤ 1 := mem_integers.mp Y.property
  have hcl := (nativeFormalDisc_add_isometry_of_algClosed (RingHom.id K) (fun _ ↦ rfl) W).1
  have hz0 : nativeZ W (0 : W.toAffine.Point) = 0 := rfl
  by_contra hA0
  have hz : nativeZ W A ≠ 0 := by
    intro hz
    have hT : (0 : O) ∈ maximalIdeal O := zero_mem _
    exact hA0 ((nativeSpecializationKernel_parameter W 0 hT).unique ⟨hA, by simpa using hz⟩
      ⟨trivial, by simpa using hz0⟩)
  have hr0 : 0 < ‖nativeZ W A‖ := norm_pos_iff.mpr hz
  have hr1 : ‖nativeZ W A‖ < 1 :=
    (nativeChart_small_fixed W ((nativeProjectiveSpecializesInfinity_iff W A).mp hA)).1
  have hsq : ‖nativeZ W A‖ ^ 2 ≤ ‖nativeZ W A‖ := pow_le_of_le_one hr0.le hr1.le two_ne_zero
  have key : ∀ k : ℕ, nativeProjectiveSpecializesInfinity W (k • A) ∧
      ‖nativeZ W (k • A) - k * nativeZ W A‖ ≤ ‖nativeZ W A‖ ^ 2 ∧
      ‖nativeZ W (k • A)‖ ≤ ‖nativeZ W A‖ := by
    intro k
    induction k with
    | zero =>
      rw [zero_nsmul, hz0]
      refine ⟨trivial, ?_, ?_⟩
      · simp only [Nat.cast_zero, zero_mul, sub_zero, norm_zero]
        positivity
      · rw [norm_zero]
        exact hr0.le
    | succ k ih =>
      obtain ⟨hk, hk₁, hk₂⟩ := ih
      rw [succ_nsmul]
      have hF := hcl _ _ hk hA
      have hc := (norm_nativeZ_add_sub_le W hX hY hn hgrad hk hA hF).trans
        (pow_le_pow_left₀ (le_max_of_le_left (norm_nonneg _)) (max_le hk₂ le_rfl) 2)
      have h1 : ‖nativeZ W (k • A + A) - ((k + 1 : ℕ) : K) * nativeZ W A‖ ≤
          ‖nativeZ W A‖ ^ 2 := by
        rw [show nativeZ W (k • A + A) - ((k + 1 : ℕ) : K) * nativeZ W A =
            (nativeZ W (k • A + A) - nativeZ W (k • A) - nativeZ W A) +
              (nativeZ W (k • A) - k * nativeZ W A) by push_cast; ring]
        exact add_norm_bound hc hk₁
      refine ⟨hF, h1, ?_⟩
      rw [← sub_add_cancel (nativeZ W (k • A + A)) (((k + 1 : ℕ) : K) * nativeZ W A)]
      refine add_norm_bound (h1.trans hsq) ?_
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one K _)
  obtain ⟨-, hm₁, -⟩ := key m
  rw [h, hz0, zero_sub, norm_neg, norm_mul, hm, one_mul] at hm₁
  have hlt : ‖nativeZ W A‖ ^ 2 < ‖nativeZ W A‖ := by
    rw [sq]
    exact mul_lt_of_lt_one_right hr0 hr1
  exact (not_le.mpr hlt) hm₁

/-- Two points in the same residue class whose difference is killed by an integer of norm one are
equal, under good reduction. -/
private theorem eq_of_nsmul_sub_eq_zero_of_sameResidue (V : WeierstrassCurve K) [V.IsElliptic]
    [V.IsIntegral O] (hΔ : ‖V.Δ‖ = 1) {m : ℕ} (hm : ‖(m : K)‖ = 1) {x₁ y₁ x₂ y₂ : K}
    (h₁ : V.toAffine.Nonsingular x₁ y₁) (h₂ : V.toAffine.Nonsingular x₂ y₂)
    (hc : (‖x₂‖ ≤ 1 ∧ ‖x₁ - x₂‖ < 1 ∧ ‖y₁ - y₂‖ < 1) ∨ (1 < ‖x₁‖ ∧ 1 < ‖x₂‖))
    (h : m • (Affine.Point.some x₁ y₁ h₁ - Affine.Point.some x₂ y₂ h₂) = 0) :
    Affine.Point.some x₁ y₁ h₁ = Affine.Point.some x₂ y₂ h₂ := by
  have hW := normIntegral_of_isIntegral V
  rw [← sub_eq_zero]
  refine eq_zero_of_nsmul_eq_zero_of_specializesInfinity V ?_ hm h
  rcases hc with ⟨hx, hxx, hyy⟩ | ⟨hx₁, hx₂⟩
  · have hy : ‖y₂‖ ≤ 1 := norm_y_le_one_of_integral_x V hW h₂.1 hx
    let X : O := ⟨x₂, mem_integers.mpr hx⟩
    let Y : O := ⟨y₂, mem_integers.mpr hy⟩
    obtain ⟨useX, hu⟩ := exists_complementaryUnit_of_norm_Δ V hΔ X Y h₂.1
    have hmem : Affine.Point.some x₁ y₁ h₁ ∈ nativeAffineResidueDisk V X Y := by
      refine ⟨⟨x₁, mem_integers.mpr ?_⟩, ⟨y₁, mem_integers.mpr ?_⟩, h₁, rfl,
        residue_eq_iff_norm.mpr hxx, residue_eq_iff_norm.mpr hyy⟩
      · rw [← sub_add_cancel x₁ x₂]
        exact add_norm_bound hxx.le hx
      · rw [← sub_add_cancel y₁ y₂]
        exact add_norm_bound hyy.le hy
    obtain ⟨Q, hQ, hPQ⟩ := (nativeTranslate_identity_to_affineResidue V X Y h₂ useX hu).2.1 _ hmem
    have hdiff : Affine.Point.some x₁ y₁ h₁ - Affine.Point.some x₂ y₂ h₂ = Q := by
      rw [← hPQ]
      exact add_sub_cancel_left _ _
    rw [hdiff]
    exact hQ
  · have hcl := nativeFormalDisc_add_isometry_of_algClosed (RingHom.id K) (fun _ ↦ rfl) V
    rw [sub_eq_add_neg]
    exact hcl.1 _ _ (specializesInfinity_of_one_lt_norm V hW h₁ hx₁)
      (hcl.2.1 _ (specializesInfinity_of_one_lt_norm V hW h₂ hx₂))

end Torsion

section Inertia

variable {R K F : Type*} [Field R] [NontriviallyNormedField K] [IsUltrametricDist K] [Algebra R K]
  [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] [CharZero F]

/-- **Inertia and prime-to-`p` torsion under good reduction.** Let `W` be an elliptic curve over
`R` whose equation has integral coefficients and unit discriminant over the nonarchimedean field
`K`. Let `g` be an isometric `R`-automorphism of `K` that acts trivially on the residue field. If
`m • (g P - P) = 0` for an integer `m` of norm one, then `g P = P`. The field `K` need not be
complete; an isometric embedding into a complete algebraically closed field of characteristic
zero is used. -/
theorem map_eq_self_of_nsmul_sub_eq_zero (f : K →+* F) (hf : ∀ x, ‖f x‖ = ‖x‖)
    (W : WeierstrassCurve R) [W.IsElliptic] [(W.baseChange K).IsIntegral (integers K)]
    (hΔ : ‖algebraMap R K W.Δ‖ = 1) (g : K →ₐ[R] K) (hg : ∀ x, ‖g x‖ = ‖x‖)
    (hres : ∀ x, ‖x‖ ≤ 1 → ‖g x - x‖ < 1) {m : ℕ} (hm : ‖(m : K)‖ = 1)
    {P : (W.toAffine⁄K).Point} (hP : m • (Affine.Point.map g P - P) = 0) :
    Affine.Point.map g P = P := by
  let : Algebra K F := f.toAlgebra
  let : Algebra R F := ((algebraMap K F).comp (algebraMap R K)).toAlgebra
  have : IsScalarTower R K F := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let ψ : K →ₐ[R] F := IsScalarTower.toAlgHom R K F
  let V := W.baseChange F
  have : V.IsElliptic := inferInstanceAs (W.map (algebraMap R F)).IsElliptic
  have hWK := normIntegral_of_isIntegral (W.baseChange K)
  have lift (a : R) (ha : ‖algebraMap R K a‖ ≤ 1) :
      ∃ r : integers F, algebraMap (integers F) F r = algebraMap R F a :=
    ⟨⟨algebraMap R F a, mem_integers.mpr ((hf _).trans_le ha)⟩, rfl⟩
  have : V.IsIntegral (integers F) :=
    isIntegral_of_exists_lift (integers F) (lift _ hWK.norm_a₁) (lift _ hWK.norm_a₂)
      (lift _ hWK.norm_a₃) (lift _ hWK.norm_a₄) (lift _ hWK.norm_a₆)
  have hΔV : ‖V.Δ‖ = 1 := by
    rw [show V.Δ = f (algebraMap R K W.Δ) from map_Δ _ _, hf]
    exact hΔ
  have hmF : ‖(m : F)‖ = 1 := by rw [← map_natCast f m, hf, hm]
  have hψ (a : K) : ‖ψ a‖ = ‖a‖ := hf a
  cases P with
  | zero => rfl
  | some x y h =>
    have h1 : m • (Affine.Point.map ψ (Affine.Point.map g (.some x y h)) -
        Affine.Point.map ψ (.some x y h)) = 0 := by
      rw [← map_sub, ← map_nsmul, hP, map_zero]
    rw [Affine.Point.map_some, Affine.Point.map_some, Affine.Point.map_some] at h1
    have hc : (‖ψ x‖ ≤ 1 ∧ ‖ψ (g x) - ψ x‖ < 1 ∧ ‖ψ (g y) - ψ y‖ < 1) ∨
        (1 < ‖ψ (g x)‖ ∧ 1 < ‖ψ x‖) := by
      by_cases hx : ‖x‖ ≤ 1
      · have hy : ‖y‖ ≤ 1 := norm_y_le_one_of_integral_x (W.baseChange K) hWK h.1 hx
        left
        refine ⟨(hψ x).trans_le hx, ?_, ?_⟩
        · rw [← map_sub, hψ]; exact hres x hx
        · rw [← map_sub, hψ]; exact hres y hy
      · right
        push Not at hx
        exact ⟨by rw [hψ, hg]; exact hx, by rw [hψ]; exact hx⟩
    have h2 := eq_of_nsmul_sub_eq_zero_of_sameResidue V hΔV hmF _ _ hc h1
    apply Affine.Point.map_injective (W' := W.toAffine) ψ
    rw [Affine.Point.map_some, Affine.Point.map_some, Affine.Point.map_some]
    exact h2

/-- **Points of order prime to `p` are unramified.** Under good reduction, an isometric
`R`-automorphism of `K` acting trivially on the residue field fixes every point killed by an
integer of norm one. -/
theorem map_eq_self_of_nsmul_eq_zero (f : K →+* F) (hf : ∀ x, ‖f x‖ = ‖x‖)
    (W : WeierstrassCurve R) [W.IsElliptic] [(W.baseChange K).IsIntegral (integers K)]
    (hΔ : ‖algebraMap R K W.Δ‖ = 1) (g : K →ₐ[R] K) (hg : ∀ x, ‖g x‖ = ‖x‖)
    (hres : ∀ x, ‖x‖ ≤ 1 → ‖g x - x‖ < 1) {m : ℕ} (hm : ‖(m : K)‖ = 1)
    {P : (W.toAffine⁄K).Point} (hP : m • P = 0) : Affine.Point.map g P = P :=
  map_eq_self_of_nsmul_sub_eq_zero f hf W hΔ g hg hres hm
    (by rw [nsmul_sub, ← map_nsmul, hP, map_zero, sub_zero])

end Inertia

end TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction
