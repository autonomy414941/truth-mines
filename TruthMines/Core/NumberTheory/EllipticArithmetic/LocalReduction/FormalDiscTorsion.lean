module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction.FormalDiscFiniteIndex
import all TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction.AffineTranslation

/-!
# Prime-to-`p` torsion in the identity disc and the inertia action

Let `W` be an integral Weierstrass equation over a complete nonarchimedean field `K`, and suppose
that `W` has an integral affine point over `K` at which a partial derivative is a unit. On the
identity residue disc `E₁` the formal parameter `z = -x/y` is then additive to first order: if `A`,
`B` and `A + B` lie in `E₁`, then `‖z(A + B) - z(A) - z(B)‖ ≤ max(‖z(A)‖, ‖z(B)‖)²`. Over a
complete algebraically closed field of characteristic zero such a point always exists, and `E₁`
has no nonzero point killed by an integer `m` of norm one, that is, prime to the residue
characteristic.

Under good reduction (integral coefficients and unit discriminant) this gives the form of the
injectivity of reduction on prime-to-`p` torsion that is used in Galois cohomology. Let `K` be a
nonarchimedean field with an isometric embedding into a complete algebraically closed field of
characteristic zero, and let `g` be an isometric automorphism of `K` that fixes the coefficients
and acts trivially on the residue field. If `m • (g P - P) = 0` with `‖m‖ = 1`, then `g P = P`. In
particular `g` fixes every point of order prime to the residue characteristic.

## Main statements

* `norm_nativeZ_add_sub_le`: first-order additivity of the formal parameter on `E₁`, given an
  integral affine point with a unit partial derivative over the complete field `K`.
* `nativeFormalDisc_add_approx_of_algClosed`, `nativeFormalDisc_nsmul_approx_of_algClosed`:
  first-order additivity and `n`-fold multiplication approximations for the formal parameter on
  `E₁` via an isometric embedding into a complete algebraically closed field.
* `eq_zero_of_nsmul_eq_zero_of_specializesInfinity`: over a complete algebraically closed field of
  characteristic zero, a point of `E₁` killed by an integer of norm one is zero.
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
`P` and `g P` lie in `E₁` (`nativeAffine_nonintegral_to_infinity`).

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

/-- First-order additivity of the formal parameter `z = -x/y` on the identity residue disc
of an integral Weierstrass equation over any nonarchimedean field `K` embedding isometrically
into a complete algebraically closed characteristic-zero field `F`. -/
theorem nativeFormalDisc_add_approx_of_algClosed
    {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F]
    [CompleteSpace F] [IsAlgClosed F] [CharZero F]
    (f : K →+* F) (hnorm : ∀ x, ‖f x‖ = ‖x‖) (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsIntegral O]
    {A B : W.toAffine.Point}
    (hA : nativeProjectiveSpecializesInfinity W A)
    (hB : nativeProjectiveSpecializesInfinity W B) :
    ‖nativeZ W (A + B) - (nativeZ W A + nativeZ W B)‖ ≤
      max ‖nativeZ W A‖ ‖nativeZ W B‖ ^ 2 := by
  classical
  let _ : Algebra K F := f.toAlgebra
  let V := W.baseChange F
  have _ : V.IsElliptic := by dsimp [V]; infer_instance
  let φ : W.toAffine.Point →+ V.toAffine.Point := baseChangePointHom F W
  let OF := integers F
  have _ : V.IsIntegral OF := isIntegral_baseChange_of_isometry f hnorm W
  have hV : (V.integralModel OF).map (algebraMap OF F) = V := baseChange_integralModel_eq OF V
  obtain ⟨X₀, Y₀, hEq₀, hgrad₀⟩ :=
    exists_integral_smooth_affinePoint_of_algClosed (V.integralModel OF)
  rw [hV] at hEq₀ hgrad₀
  have hP₀ : V.toAffine.Nonsingular (X₀ : F) (Y₀ : F) :=
    V.toAffine.equation_iff_nonsingular.mp hEq₀
  have hcompat (P : W.toAffine.Point) :
      nativeProjectiveSpecializesInfinity W P → nativeProjectiveSpecializesInfinity V (φ P) :=
    (nativeProjectiveSpecializesInfinity_baseChange_iff f hnorm W P).mpr
  have hparam (P : W.toAffine.Point) : nativeZ V (φ P) = f (nativeZ W P) :=
    nativeZ_baseChangePointHom f W P
  have hAB : nativeProjectiveSpecializesInfinity W (A + B) :=
    (nativeFormalDisc_add_isometry_of_algClosed f hnorm W).1 A B hA hB
  have hcompatAB : nativeProjectiveSpecializesInfinity V (φ A + φ B) := by
    rw [← map_add]
    exact hcompat (A + B) hAB
  have hq := norm_nativeZ_add_sub_le V (mem_integers.mp X₀.property)
    (mem_integers.mp Y₀.property) hP₀ hgrad₀ (hcompat A hA) (hcompat B hB) hcompatAB
  rw [sub_sub] at hq
  rw [← map_add φ A B, hparam, hparam, hparam, ← map_add f, ← map_sub f,
    hnorm, hnorm, hnorm] at hq
  exact hq

/-- Formal-parameter `[n]`-multiplication estimate on the identity residue disc:
`‖z(n • A) - n · z(A)‖ ≤ ‖z(A)‖²` and `‖z(n • A)‖ ≤ ‖z(A)‖`. -/
theorem nativeFormalDisc_nsmul_approx_of_algClosed
    {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F]
    [CompleteSpace F] [IsAlgClosed F] [CharZero F]
    (f : K →+* F) (hnorm : ∀ x, ‖f x‖ = ‖x‖) (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsIntegral O]
    (n : ℕ) {A : W.toAffine.Point} (hA : nativeProjectiveSpecializesInfinity W A) :
    ‖nativeZ W (n • A) - (n : K) * nativeZ W A‖ ≤ ‖nativeZ W A‖ ^ 2 ∧
      ‖nativeZ W (n • A)‖ ≤ ‖nativeZ W A‖ := by
  let E₁ := nativeFormalDisc_of_algClosed f hnorm W
  have hAmem : A ∈ E₁ := hA
  induction n with
  | zero =>
    simp [nativeZ]
  | succ m ihm =>
    rcases ihm with ⟨hquad_m, hnorm_m⟩
    have hm_mem : m • A ∈ E₁ := E₁.nsmul_mem hAmem m
    have hstep := nativeFormalDisc_add_approx_of_algClosed f hnorm W hm_mem hA
    rw [max_eq_right hnorm_m] at hstep
    have hquad_succ :
        ‖nativeZ W ((m + 1) • A) - ((m + 1 : ℕ) : K) * nativeZ W A‖ ≤ ‖nativeZ W A‖ ^ 2 := by
      rw [succ_nsmul, Nat.cast_add, Nat.cast_one]
      rw [show nativeZ W (m • A + A) - ((m : K) + 1) * nativeZ W A =
          (nativeZ W (m • A + A) - (nativeZ W (m • A) + nativeZ W A)) +
            (nativeZ W (m • A) - (m : K) * nativeZ W A) by ring]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hstep hquad_m)
    refine ⟨hquad_succ, ?_⟩
    have hiso : ‖nativeZ W (m • A + A) - nativeZ W (m • A + 0)‖ =
        ‖nativeZ W A - nativeZ W 0‖ :=
      (nativeFormalDisc_add_isometry_of_algClosed f hnorm W).2.2 (m • A) A 0 hm_mem hA trivial
    rw [add_zero, show nativeZ W 0 = 0 from rfl, sub_zero] at hiso
    rw [succ_nsmul, show nativeZ W (m • A + A) =
        (nativeZ W (m • A + A) - nativeZ W (m • A)) + nativeZ W (m • A) by ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ hnorm_m)
    exact hiso.le

variable [CompleteSpace K] [IsAlgClosed K] [CharZero K]

/-- **No prime-to-`p` torsion in the identity disc.** Over a complete algebraically closed field of
characteristic zero, a point of the identity residue disc of an integral equation that is killed
by an integer of norm one is zero. -/
theorem eq_zero_of_nsmul_eq_zero_of_specializesInfinity (W : WeierstrassCurve K) [W.IsElliptic]
    [W.IsIntegral O] {A : W.toAffine.Point} (hA : nativeProjectiveSpecializesInfinity W A)
    {m : ℕ} (hm : ‖(m : K)‖ = 1) (h : m • A = 0) : A = 0 := by
  have hz0 : nativeZ W (0 : W.toAffine.Point) = 0 := rfl
  by_contra hA0
  have hz : nativeZ W A ≠ 0 := by
    intro hz
    have hT : (0 : O) ∈ maximalIdeal O := zero_mem _
    exact hA0 ((nativeSpecializationKernel_parameter W 0 hT).unique ⟨hA, by simpa using hz⟩
      ⟨trivial, by simpa using hz0⟩)
  have hr0 : 0 < ‖nativeZ W A‖ := norm_pos_iff.mpr hz
  have hr1 : ‖nativeZ W A‖ < 1 := formalParameter_small W hA
  have hm₁ := (nativeFormalDisc_nsmul_approx_of_algClosed (RingHom.id K) (fun _ ↦ rfl) W m hA).1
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
    exact hcl.1 _ _ ((nativeAffine_nonintegral_to_infinity V hW h₁).resolve_left
        fun hi ↦ not_le_of_gt hx₁ hi.1)
      (hcl.2.1 _ ((nativeAffine_nonintegral_to_infinity V hW h₂).resolve_left
        fun hi ↦ not_le_of_gt hx₂ hi.1))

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
