module

public import TruthMines.CyclicCubicTwoPartBsd.NumberFieldTamagawaAndTorsion
public import TruthMines.CyclicCubicTwoPartBsd.X024QuaternionHeckeAndEuler
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.AddSubMap
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.RatFunc.Degree
public import Mathlib.NumberTheory.LSeries.Convolution
public import Mathlib.NumberTheory.LSeries.Deriv
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm

/-!
# Characteristic-Free Hasse Bound, `{3 / 2 < s.re}` Twisted `LSeries` Analyticity, Adic-Completion Euler Factors, and the `X₀(24)^{(q)}` Quadratic-Twist `L`-Function Identity

Establishes (`0 sorry`):
1. `hasse_bound_finiteField` over arbitrary finite fields `𝔽_q` (`((q + 1 - #W₀(𝔽_q))² ≤ 4 q)`),
   `abs_LFunction_le_card_divisors_mul_sqrt`, and `{3 / 2 < s.re}` absolute convergence and complex
   analyticity of `LSeries (fun n ↦ c n * (W.LFunction n : ℂ))` for every bounded twist `‖c n‖ ≤ 1`;
2. equivalence of `IsGlobalMinimalModel` (`ℤ_[p]`) and `IsNumberFieldGlobalMinimalModel` (`𝓞 ℚ`),
   together with complete `WeierstrassCurve.LFunction` evaluation across good, additive, and
   multiplicative primes;
3. `x024AlgCurve_LFunction_characterization`, `x024AlgCurve_eight_dvd_and_hasseCoeff`, and the
   exact quadratic-twist `L`-function identity
   `(x024Twist q).LFunction n = legendreSym q (n : ℤ) * x024Curve.LFunction n` across all `n : ℕ`
   for every prime `q` with `q % 24 = 5`.
-/

@[expose] public section

noncomputable section

open Filter Topology Polynomial Matrix NumberField
open WeierstrassCurve WeierstrassCurve.Affine
open IsDiscreteValuationRing IsLocalRing IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open WithZero Multiplicative
open scoped Classical BigOperators

namespace TruthMines.CyclicCubicTwoPartBsd

/-! ## Section 0: Rational `ℤ_[p]` Global Minimal Model Helper Predicates and Aliases -/

/-- A rational Weierstrass curve `W_min : WeierstrassCurve ℚ` is a global minimal model over `ℤ`
if it is `ℤ`-integral and its base change to `ℚ_[p]` is `ℤ_[p]`-minimal at every rational prime `p`. -/
def IsGlobalMinimalModel (W_min : WeierstrassCurve ℚ) : Prop :=
  WeierstrassCurve.IsIntegral ℤ W_min ∧
    ∀ (p : ℕ) [Fact p.Prime], WeierstrassCurve.IsMinimal ℤ_[p] (W_min.baseChange ℚ_[p])

abbrev x024AlgCurve : WeierstrassCurve ℚ := x024Curve
abbrev x024AlgTwist (q : ℕ) : WeierstrassCurve ℚ := x024Twist q

theorem x024AlgTwist_Δ (q : ℕ) : (x024AlgTwist q).Δ = 2304 * (q : ℚ) ^ 6 :=
  x024Twist_Δ q

theorem x024AlgTwist_c₄ (q : ℕ) : (x024AlgTwist q).c₄ = 208 * (q : ℚ) ^ 2 := by
  simp only [x024AlgTwist, x024Twist, cubicTwoTorsionCurve, WeierstrassCurve.c₄,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  ring

theorem padic_exists_int_lift_iff_norm_le_one (p : ℕ) [Fact p.Prime] (z : ℚ_[p]) :
    (∃ z₀ : ℤ_[p], (z₀ : ℚ_[p]) = z) ↔ ‖z‖ ≤ 1 :=
  ⟨fun ⟨z₀, hz₀⟩ ↦ hz₀ ▸ z₀.2, fun hz ↦ ⟨⟨z, hz⟩, rfl⟩⟩

section AdicCompletionResidue

/-- `Northcott` property for residue-field cardinalities across `p : HeightOneSpectrum (𝓞 K)`. -/
theorem northcott_card_residueField_adicCompletionIntegers
    (K : Type*) [Field K] [NumberField K] :
    Northcott (fun p : HeightOneSpectrum (𝓞 K) ↦
      Nat.card (IsLocalRing.ResidueField (p.adicCompletionIntegers K))) where
  finite_le B := by
    have : Infinite (𝓞 K) := Module.Free.infinite ℤ (𝓞 K)
    simpa only [card_residueField_adicCompletionIntegers_eq_absNorm] using
      Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le (S := 𝓞 K) B

/-- Over `ℚ`, every `v : HeightOneSpectrum (𝓞 ℚ)` has prime absolute ideal norm. -/
theorem prime_absNorm_heightOneSpectrum_rat (v : HeightOneSpectrum (𝓞 ℚ)) :
    v.asIdeal.absNorm.Prime := by
  have _ : v.asIdeal.IsMaximal := v.isMaximal
  obtain ⟨p, k, hk_pos, hp_mem, hp_prime, hnorm⟩ :=
    Ideal.exists_prime_and_absNorm_eq_pow v.asIdeal
  have hle : Ideal.span {(p : 𝓞 ℚ)} ≤ v.asIdeal :=
    (Ideal.span_singleton_le_iff_mem v.asIdeal).mpr hp_mem
  have hdvd : v.asIdeal.absNorm ∣ (Ideal.span {(p : 𝓞 ℚ)}).absNorm :=
    Ideal.absNorm_dvd_absNorm_of_le hle
  rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, Module.finrank_self, pow_one, hnorm] at hdvd
  have hk1 : k = 1 := by
    rcases (Nat.dvd_prime hp_prime).mp hdvd with h_one | h_eq
    · exfalso
      exact (ne_of_gt (one_lt_pow₀ hp_prime.one_lt hk_pos.ne')) h_one
    · exact Nat.pow_right_injective hp_prime.one_lt (h_eq.trans (pow_one p).symm)
  simpa [hnorm, hk1] using hp_prime

/-- Over `ℚ`, `v ↦ v.asIdeal.absNorm` on `HeightOneSpectrum (𝓞 ℚ)` is injective. -/
theorem absNorm_heightOneSpectrum_rat_injective :
    Function.Injective (fun v : HeightOneSpectrum (𝓞 ℚ) ↦ v.asIdeal.absNorm) := by
  intro v₁ v₂ hEq
  dsimp only at hEq
  have hp₁ : v₁.asIdeal.absNorm.Prime := prime_absNorm_heightOneSpectrum_rat v₁
  have hp₂ : v₂.asIdeal.absNorm.Prime := prime_absNorm_heightOneSpectrum_rat v₂
  have hcomap₁ := Ideal.span_singleton_absNorm hp₁
  have hcomap₂ := Ideal.span_singleton_absNorm hp₂
  rw [hEq] at hcomap₁
  have hcomap_eq :
      v₁.asIdeal.comap (algebraMap ℤ (𝓞 ℚ)) = v₂.asIdeal.comap (algebraMap ℤ (𝓞 ℚ)) :=
    hcomap₁.symm.trans hcomap₂
  have hsurj : Function.Surjective (algebraMap ℤ (𝓞 ℚ)) := by
    intro x
    refine ⟨Rat.ringOfIntegersEquiv x, ?_⟩
    apply Rat.ringOfIntegersEquiv.injective
    simp
  ext x
  obtain ⟨z, rfl⟩ := hsurj x
  exact Ideal.ext_iff.mp hcomap_eq z

end AdicCompletionResidue

/-! ## Section 6: Characteristic-Free Hasse Bound Over Arbitrary Finite Fields `𝔽_q` -/

section HasseBoundFiniteField

/-- Auxiliary polynomial `A(X) = a₁ X + a₃ ∈ F[X]` of a Weierstrass curve `W₀ : WeierstrassCurve F`. -/
private noncomputable def weierstrassPolyA {F : Type*} [Field F] (W₀ : WeierstrassCurve F) : F[X] :=
  C W₀.a₁ * Polynomial.X + C W₀.a₃

/-- Auxiliary polynomial `B(X) = X³ + a₂ X² + a₄ X + a₆ ∈ F[X]` of `W₀ : WeierstrassCurve F`. -/
private noncomputable def weierstrassPolyB {F : Type*} [Field F] (W₀ : WeierstrassCurve F) : F[X] :=
  Polynomial.X ^ 3 + C W₀.a₂ * Polynomial.X ^ 2 + C W₀.a₄ * Polynomial.X + C W₀.a₆

private lemma natDegree_weierstrassPolyA_le {F : Type*} [Field F] (W₀ : WeierstrassCurve F) :
    (weierstrassPolyA W₀).natDegree ≤ 1 := by
  unfold weierstrassPolyA
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
  exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)

private lemma natDegree_weierstrassPolyB {F : Type*} [Field F] (W₀ : WeierstrassCurve F) :
    (weierstrassPolyB W₀).natDegree = 3 := by
  unfold weierstrassPolyB
  have hlt1 : (C W₀.a₂ * Polynomial.X ^ 2 + C W₀.a₄ * Polynomial.X + C W₀.a₆).natDegree < 3 := by
    refine (Polynomial.natDegree_add_le _ _).trans_lt (max_lt ?_ (by simp))
    refine (Polynomial.natDegree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · have h2 := Polynomial.natDegree_C_mul_le W₀.a₂ (Polynomial.X ^ 2)
      rw [Polynomial.natDegree_X_pow] at h2; omega
    · have h1 := Polynomial.natDegree_C_mul_le W₀.a₄ Polynomial.X
      rw [Polynomial.natDegree_X] at h1; omega
  have hdegX3 : (Polynomial.X ^ 3 : F[X]).natDegree = 3 := Polynomial.natDegree_X_pow 3
  rw [add_assoc, add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
  · exact hdegX3
  · rw [hdegX3]
    simpa only [add_assoc] using hlt1

private lemma weierstrassPolyB_ne_zero {F : Type*} [Field F] (W₀ : WeierstrassCurve F) :
    weierstrassPolyB W₀ ≠ 0 := by
  intro h0
  have := natDegree_weierstrassPolyB W₀
  rw [h0, Polynomial.natDegree_zero] at this
  omega

private noncomputable def weierstrassRatA {F : Type*} [Field F] (W₀ : WeierstrassCurve F) :
    RatFunc F :=
  algebraMap F[X] (RatFunc F) (weierstrassPolyA W₀)

private noncomputable def weierstrassRatB {F : Type*} [Field F] (W₀ : WeierstrassCurve F) :
    RatFunc F :=
  algebraMap F[X] (RatFunc F) (weierstrassPolyB W₀)

private lemma intDegree_weierstrassRatA_le {F : Type*} [Field F] (W₀ : WeierstrassCurve F) :
    (weierstrassRatA W₀).intDegree ≤ 1 := by
  rw [weierstrassRatA, RatFunc.intDegree_polynomial]
  exact_mod_cast natDegree_weierstrassPolyA_le W₀

private lemma intDegree_weierstrassRatB {F : Type*} [Field F] (W₀ : WeierstrassCurve F) :
    (weierstrassRatB W₀).intDegree = 3 := by
  rw [weierstrassRatB, RatFunc.intDegree_polynomial, natDegree_weierstrassPolyB]
  rfl

private lemma weierstrassRatB_ne_zero {F : Type*} [Field F] (W₀ : WeierstrassCurve F) :
    weierstrassRatB W₀ ≠ 0 :=
  (RatFunc.algebraMap_ne_zero (weierstrassPolyB_ne_zero W₀))

/-- If `x, y : RatFunc F` are nonzero with `x.intDegree ≠ y.intDegree`, then `x + y ≠ 0` and
`(x + y).intDegree = max x.intDegree y.intDegree`. -/
private lemma ratFunc_intDegree_add_of_ne {F : Type*} [Field F] {x y : RatFunc F}
    (hx : x ≠ 0) (hy : y ≠ 0) (hne : x.intDegree ≠ y.intDegree) :
    x + y ≠ 0 ∧ (x + y).intDegree = max x.intDegree y.intDegree := by
  have hsum : x + y ≠ 0 := by
    intro h0
    have hxy : x = -y := eq_neg_of_add_eq_zero_left h0
    rw [hxy, RatFunc.intDegree_neg] at hne
    exact hne rfl
  refine ⟨hsum, le_antisymm (RatFunc.intDegree_add_le hy hsum) ?_⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [max_eq_right hlt.le]
    have hy_eq : y = (x + y) + (-x) := by ring
    have hle := RatFunc.intDegree_add_le (x := x + y) (y := -x) (neg_ne_zero.mpr hx) (by rwa [← hy_eq])
    rw [ ← hy_eq, RatFunc.intDegree_neg] at hle
    rcases max_choice (x + y).intDegree x.intDegree with h1 | h2
    · rwa [h1] at hle
    · rw [h2] at hle; omega
  · rw [max_eq_left hgt.le]
    have hx_eq : x = (x + y) + (-y) := by ring
    have hle := RatFunc.intDegree_add_le (x := x + y) (y := -y) (neg_ne_zero.mpr hy) (by rwa [← hx_eq])
    rw [← hx_eq, RatFunc.intDegree_neg] at hle
    rcases max_choice (x + y).intDegree y.intDegree with h1 | h2
    · rwa [h1] at hle
    · rw [h2] at hle; omega

/-- Explicit function field `K_{W₀} = F(X)[Y] / (Y² + A(X) Y - B(X))` of a Weierstrass curve
`W₀ : WeierstrassCurve F`, represented directly as `u + v Y` (`u, v : RatFunc F`). -/
@[ext]
private structure WeierstrassFuncField {F : Type*} [Field F] (W₀ : WeierstrassCurve F) where
  u : RatFunc F
  v : RatFunc F

namespace WeierstrassFuncField

variable {F : Type*} [Field F] {W₀ : WeierstrassCurve F}

private instance : Zero (WeierstrassFuncField W₀) := ⟨⟨0, 0⟩⟩
private instance : One (WeierstrassFuncField W₀) := ⟨⟨1, 0⟩⟩
private instance : Add (WeierstrassFuncField W₀) := ⟨fun z₁ z₂ ↦ ⟨z₁.u + z₂.u, z₁.v + z₂.v⟩⟩
private instance : Neg (WeierstrassFuncField W₀) := ⟨fun z ↦ ⟨-z.u, -z.v⟩⟩
private instance : Sub (WeierstrassFuncField W₀) := ⟨fun z₁ z₂ ↦ ⟨z₁.u - z₂.u, z₁.v - z₂.v⟩⟩

private instance : Mul (WeierstrassFuncField W₀) :=
  ⟨fun z₁ z₂ ↦
    ⟨z₁.u * z₂.u + z₁.v * z₂.v * weierstrassRatB W₀,
     z₁.u * z₂.v + z₁.v * z₂.u - z₁.v * z₂.v * weierstrassRatA W₀⟩⟩

@[simp] private lemma zero_u : (0 : WeierstrassFuncField W₀).u = 0 := rfl
@[simp] private lemma zero_v : (0 : WeierstrassFuncField W₀).v = 0 := rfl
@[simp] private lemma one_u : (1 : WeierstrassFuncField W₀).u = 1 := rfl
@[simp] private lemma one_v : (1 : WeierstrassFuncField W₀).v = 0 := rfl
@[simp] private lemma add_u (z₁ z₂ : WeierstrassFuncField W₀) : (z₁ + z₂).u = z₁.u + z₂.u := rfl
@[simp] private lemma add_v (z₁ z₂ : WeierstrassFuncField W₀) : (z₁ + z₂).v = z₁.v + z₂.v := rfl
@[simp] private lemma neg_u (z : WeierstrassFuncField W₀) : (-z).u = -z.u := rfl
@[simp] private lemma neg_v (z : WeierstrassFuncField W₀) : (-z).v = -z.v := rfl
@[simp] private lemma sub_u (z₁ z₂ : WeierstrassFuncField W₀) : (z₁ - z₂).u = z₁.u - z₂.u := rfl
@[simp] private lemma sub_v (z₁ z₂ : WeierstrassFuncField W₀) : (z₁ - z₂).v = z₁.v - z₂.v := rfl
@[simp] private lemma mul_u (z₁ z₂ : WeierstrassFuncField W₀) :
    (z₁ * z₂).u = z₁.u * z₂.u + z₁.v * z₂.v * weierstrassRatB W₀ := rfl
@[simp] private lemma mul_v (z₁ z₂ : WeierstrassFuncField W₀) :
    (z₁ * z₂).v = z₁.u * z₂.v + z₁.v * z₂.u - z₁.v * z₂.v * weierstrassRatA W₀ := rfl

private instance instCommRing : CommRing (WeierstrassFuncField W₀) where
  add := (· + ·)
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero := 0
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  neg := Neg.neg
  sub := Sub.sub
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp [add_comm]
  mul := (· * ·)
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_assoc a b c := by ext <;> simp <;> ring
  one := 1
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring

/-- Quadratic norm `N_{K_{W₀}/F(X)}(u + v Y) = u² - u v A(X) - v² B(X)`. -/
private noncomputable def funcNorm (z : WeierstrassFuncField W₀) : RatFunc F :=
  z.u ^ 2 - z.u * z.v * weierstrassRatA W₀ - z.v ^ 2 * weierstrassRatB W₀

private lemma funcNorm_mul (z₁ z₂ : WeierstrassFuncField W₀) :
    funcNorm (z₁ * z₂) = funcNorm z₁ * funcNorm z₂ := by
  unfold funcNorm
  simp only [mul_u, mul_v]
  ring

/-- Degree formula for `funcNorm z` (`z ≠ 0`), proving simultaneously that `funcNorm z ≠ 0` and
giving exact degree control on `u_q, v_q` in `Y^q = u_q + v_q Y`. -/
private lemma funcNorm_ne_zero_and_intDegree {z : WeierstrassFuncField W₀} (hz : z ≠ 0) :
    funcNorm z ≠ 0 ∧
      (z.u ≠ 0 → 2 * z.u.intDegree ≤ (funcNorm z).intDegree) ∧
      (z.v ≠ 0 → 2 * z.v.intDegree + 3 ≤ (funcNorm z).intDegree) := by
  by_cases hv : z.v = 0
  · have hu : z.u ≠ 0 := fun hu ↦ hz (by ext <;> simp [hu, hv])
    have hnorm : funcNorm z = z.u ^ 2 := by simp [funcNorm, hv]
    have hne : funcNorm z ≠ 0 := hnorm ▸ pow_ne_zero 2 hu
    have hdeg : (funcNorm z).intDegree = 2 * z.u.intDegree := by
      rw [hnorm, sq, RatFunc.intDegree_mul hu hu]
      ring
    exact ⟨hne, fun _ ↦ hdeg.symm.le, fun h ↦ (h hv).elim⟩
  · by_cases hu : z.u = 0
    · have hnorm : funcNorm z = -(z.v ^ 2 * weierstrassRatB W₀) := by
        unfold funcNorm; simp [hu]
      have hv2 : z.v ^ 2 ≠ 0 := pow_ne_zero 2 hv
      have hB : weierstrassRatB W₀ ≠ 0 := weierstrassRatB_ne_zero W₀
      have hne : funcNorm z ≠ 0 := hnorm ▸ neg_ne_zero.mpr (mul_ne_zero hv2 hB)
      have hdeg : (funcNorm z).intDegree = 2 * z.v.intDegree + 3 := by
        rw [hnorm, RatFunc.intDegree_neg, RatFunc.intDegree_mul hv2 hB, sq,
          RatFunc.intDegree_mul hv hv, intDegree_weierstrassRatB]
        ring
      exact ⟨hne, fun h ↦ (h hu).elim, fun _ ↦ hdeg.symm.le⟩
    · have hu2 : z.u ^ 2 ≠ 0 := pow_ne_zero 2 hu
      have hv2B : -(z.v ^ 2 * weierstrassRatB W₀) ≠ 0 :=
        neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 hv) (weierstrassRatB_ne_zero W₀))
      have hdeg_u2 : (z.u ^ 2).intDegree = 2 * z.u.intDegree := by
        rw [sq, RatFunc.intDegree_mul hu hu]; ring
      have hdeg_v2B : (-(z.v ^ 2 * weierstrassRatB W₀)).intDegree = 2 * z.v.intDegree + 3 := by
        rw [RatFunc.intDegree_neg, RatFunc.intDegree_mul (pow_ne_zero 2 hv)
          (weierstrassRatB_ne_zero W₀), sq, RatFunc.intDegree_mul hv hv,
          intDegree_weierstrassRatB]
        ring
      have hne_deg1 : (z.u ^ 2).intDegree ≠ (-(z.v ^ 2 * weierstrassRatB W₀)).intDegree := by
        rw [hdeg_u2, hdeg_v2B]; omega
      obtain ⟨hmain_ne, hmain_deg⟩ := ratFunc_intDegree_add_of_ne hu2 hv2B hne_deg1
      let mainTerm := z.u ^ 2 + -(z.v ^ 2 * weierstrassRatB W₀)
      let crossTerm := -(z.u * z.v * weierstrassRatA W₀)
      have hnorm_eq : funcNorm z = mainTerm + crossTerm := by
        dsimp [funcNorm, mainTerm, crossTerm]; ring
      by_cases hcross : crossTerm = 0
      · rw [hnorm_eq, hcross, add_zero]
        refine ⟨hmain_ne, fun _ ↦ ?_, fun _ ↦ ?_⟩
        · rw [hmain_deg, hdeg_u2]; exact le_max_left _ _
        · rw [hmain_deg, hdeg_v2B]; exact le_max_right _ _
      · have hA_ne : weierstrassRatA W₀ ≠ 0 := by
          intro hA0
          apply hcross
          dsimp [crossTerm]; simp [hA0]
        have hdeg_cross : crossTerm.intDegree ≤ z.u.intDegree + z.v.intDegree + 1 := by
          dsimp [crossTerm]
          rw [RatFunc.intDegree_neg, RatFunc.intDegree_mul (mul_ne_zero hu hv) hA_ne,
            RatFunc.intDegree_mul hu hv]
          have := intDegree_weierstrassRatA_le W₀
          omega
        have hlt_main : crossTerm.intDegree < mainTerm.intDegree := by
          dsimp [mainTerm]
          rw [hmain_deg, hdeg_u2, hdeg_v2B]
          omega
        obtain ⟨htot_ne, htot_deg⟩ :=
          ratFunc_intDegree_add_of_ne hmain_ne hcross (ne_of_gt hlt_main)
        rw [max_eq_left hlt_main.le] at htot_deg
        rw [hnorm_eq]
        refine ⟨htot_ne, fun _ ↦ ?_, fun _ ↦ ?_⟩
        · rw [htot_deg, hmain_deg, hdeg_u2]; exact le_max_left _ _
        · rw [htot_deg, hmain_deg, hdeg_v2B]; exact le_max_right _ _

private instance instInv : Inv (WeierstrassFuncField W₀) :=
  ⟨fun z ↦ ⟨(z.u - z.v * weierstrassRatA W₀) / funcNorm z, -z.v / funcNorm z⟩⟩

private instance instField : Field (WeierstrassFuncField W₀) where
  exists_pair_ne := ⟨0, 1, fun h ↦ zero_ne_one (congrArg WeierstrassFuncField.u h)⟩
  mul_inv_cancel z hz := by
    have hnorm : funcNorm z ≠ 0 := (funcNorm_ne_zero_and_intDegree hz).1
    ext
    · change z.u * ((z.u - z.v * weierstrassRatA W₀) / funcNorm z) +
        z.v * (-z.v / funcNorm z) * weierstrassRatB W₀ = 1
      have hnum : z.u * (z.u - z.v * weierstrassRatA W₀) +
          z.v * (-z.v) * weierstrassRatB W₀ = funcNorm z := by
        unfold funcNorm; ring
      calc z.u * ((z.u - z.v * weierstrassRatA W₀) / funcNorm z) +
            z.v * (-z.v / funcNorm z) * weierstrassRatB W₀
          = (z.u * (z.u - z.v * weierstrassRatA W₀) +
              z.v * (-z.v) * weierstrassRatB W₀) / funcNorm z := by ring
        _ = funcNorm z / funcNorm z := by rw [hnum]
        _ = 1 := div_self hnorm
    · change z.u * (-z.v / funcNorm z) +
        z.v * ((z.u - z.v * weierstrassRatA W₀) / funcNorm z) -
        z.v * (-z.v / funcNorm z) * weierstrassRatA W₀ = 0
      ring
  inv_zero := by
    change WeierstrassFuncField.mk ((0 - 0 * weierstrassRatA W₀) / funcNorm 0) (-0 / funcNorm 0) =
      ⟨0, 0⟩
    simp
  qsmul := _
  nnqsmul := _

/-- Embedding `RatFunc F →+* WeierstrassFuncField W₀` (`r ↦ r + 0 · Y`). -/
private noncomputable def ofRatFunc : RatFunc F →+* WeierstrassFuncField W₀ where
  toFun r := ⟨r, 0⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := by ext <;> simp
  map_mul' _ _ := by ext <;> simp

private instance instAlgebraF : Algebra F (WeierstrassFuncField W₀) :=
  RingHom.toAlgebra (ofRatFunc.comp (algebraMap F (RatFunc F)))

@[simp]
private lemma algebraMap_F_apply (c : F) :
    algebraMap F (WeierstrassFuncField W₀) c = ⟨algebraMap F (RatFunc F) c, 0⟩ := rfl

/-- Hyperelliptic involution `σ : u + v Y ↦ (u - v A(X)) - v Y` as an `F`-algebra automorphism. -/
private noncomputable def hyperInvolution :
    WeierstrassFuncField W₀ ≃ₐ[F] WeierstrassFuncField W₀ where
  toFun z := ⟨z.u - z.v * weierstrassRatA W₀, -z.v⟩
  invFun z := ⟨z.u - z.v * weierstrassRatA W₀, -z.v⟩
  left_inv z := by ext <;> simp
  right_inv z := by ext <;> simp
  map_mul' z₁ z₂ := by ext <;> simp <;> ring
  map_add' z₁ z₂ := by ext <;> simp <;> ring
  commutes' c := by ext <;> simp

/-- In **every** characteristic (including `char F = 2`), `[W₀.IsElliptic]` implies that either
`(2 : F) ≠ 0` or `weierstrassRatA W₀ ≠ 0`. -/
private lemma two_ne_zero_or_ratA_ne_zero [W₀.IsElliptic] :
    (2 : F) ≠ 0 ∨ weierstrassRatA W₀ ≠ 0 := by
  by_contra! h
  rcases h with ⟨h2, hA⟩
  have hpolyA : weierstrassPolyA W₀ = 0 :=
    (map_eq_zero_iff (algebraMap F[X] (RatFunc F)) (RatFunc.algebraMap_injective F)).mp hA
  have ha₁ : W₀.a₁ = 0 := by
    have := congrArg (fun p : F[X] ↦ p.coeff 1) hpolyA
    simpa [weierstrassPolyA] using this
  have ha₃ : W₀.a₃ = 0 := by
    have := congrArg (fun p : F[X] ↦ p.coeff 0) hpolyA
    simpa [weierstrassPolyA] using this
  have h4 : (4 : F) = 0 := by
    have : (4 : F) = 2 * 2 := by norm_num
    rw [this, h2, mul_zero]
  have hb₂ : W₀.b₂ = 0 := by simp [WeierstrassCurve.b₂, ha₁, h4]
  have hb₄ : W₀.b₄ = 0 := by simp [WeierstrassCurve.b₄, ha₁, ha₃, h2]
  have hb₆ : W₀.b₆ = 0 := by simp [WeierstrassCurve.b₆, ha₃, h4]
  have hΔ0 : W₀.Δ = 0 := by simp [WeierstrassCurve.Δ, hb₂, hb₄, hb₆]
  exact W₀.Δ'.ne_zero (W₀.coe_Δ' ▸ hΔ0)

/-- The fixed subfield of `hyperInvolution` on `WeierstrassFuncField W₀` (`[W₀.IsElliptic]`) is
precisely `ofRatFunc '' univ` (`z.v = 0`). -/
private lemma hyperInvolution_eq_self_iff [W₀.IsElliptic] (z : WeierstrassFuncField W₀) :
    hyperInvolution z = z ↔ z.v = 0 := by
  constructor
  · intro h
    have hu : z.u - z.v * weierstrassRatA W₀ = z.u := congrArg WeierstrassFuncField.u h
    have hv : -z.v = z.v := congrArg WeierstrassFuncField.v h
    rcases two_ne_zero_or_ratA_ne_zero (W₀ := W₀) with h2 | hA
    · have h2r : (2 : RatFunc F) ≠ 0 := by
        intro h0
        apply h2
        have hmap : algebraMap F (RatFunc F) 2 = algebraMap F (RatFunc F) 0 := by
          simpa only [map_ofNat, map_zero] using h0
        exact (algebraMap F (RatFunc F)).injective hmap
      have h2v : (2 : RatFunc F) * z.v = 0 := by
        have : z.v + z.v = 0 := eq_neg_iff_add_eq_zero.mp hv.symm
        simpa [two_mul] using this
      exact (mul_eq_zero.mp h2v).resolve_left h2r
    · have hvA : z.v * weierstrassRatA W₀ = 0 := sub_eq_self.mp hu
      exact (mul_eq_zero.mp hvA).resolve_right hA
  · intro hv
    ext <;> simp [hyperInvolution, hv]

end WeierstrassFuncField

/-! ### Exact Projective `F[X]` Height and Parallelogram Law on `σ`-Anti-Invariant Points -/

/-- A polynomial triple `v : Fin 3 → F[X]` is Bézout-primitive if `1` lies in the ideal generated
by `v 0, v 1, v 2`. -/
private def IsPrimitiveTriple {F : Type*} [Field F] (v : Fin 3 → F[X]) : Prop :=
  ∃ a : Fin 3 → F[X], a 0 * v 0 + a 1 * v 1 + a 2 * v 2 = 1

/-- Symmetric-product triple `![p₁ q₁, p₁ q₀ + p₀ q₁, p₀ q₀]` of two coprime pairs `(p₁, p₀)` and
`(q₁, q₀)` in `F[X]` is Bézout-primitive. -/
private lemma isPrimitiveTriple_sym2 {F : Type*} [Field F] {p₁ p₀ q₁ q₀ : F[X]}
    (hp : IsCoprime p₁ p₀) (hq : IsCoprime q₁ q₀) :
    IsPrimitiveTriple ![p₁ * q₁, p₁ * q₀ + p₀ * q₁, p₀ * q₀] := by
  rcases hp with ⟨u₁, u₀, hu⟩
  rcases hq with ⟨w₁, w₀, hw⟩
  let c₁ := u₁ ^ 3 * p₁ + 3 * u₁ ^ 2 * u₀ * p₀
  let c₀ := 3 * u₁ * u₀ ^ 2 * p₁ + u₀ ^ 3 * p₀
  refine ⟨![c₁ * (p₁ * w₁ - p₀ * w₀), c₁ * (p₁ * w₀) + c₀ * (p₀ * w₁),
    c₀ * (p₀ * w₀ - p₁ * w₁)], ?_⟩
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  calc c₁ * (p₁ * w₁ - p₀ * w₀) * (p₁ * q₁) +
        (c₁ * (p₁ * w₀) + c₀ * (p₀ * w₁)) * (p₁ * q₀ + p₀ * q₁) +
        c₀ * (p₀ * w₀ - p₁ * w₁) * (p₀ * q₀)
      = (c₁ * p₁ ^ 2 + c₀ * p₀ ^ 2) * (w₁ * q₁ + w₀ * q₀) := by ring
    _ = (u₁ * p₁ + u₀ * p₀) ^ 3 * (w₁ * q₁ + w₀ * q₀) := by
        dsimp [c₁, c₀]; ring
    _ = 1 := by rw [hu, hw]; ring

/-- If `v : Fin 3 → F[X]` is Bézout-primitive, then `1` is an `F[X]`-linear combination of the
fourth powers `(v 0)^4, (v 1)^4, (v 2)^4`. -/
private lemma exists_pow4_comb_of_isPrimitiveTriple {F : Type*} [Field F] {v : Fin 3 → F[X]}
    (hv : IsPrimitiveTriple v) :
    ∃ b : Fin 3 → F[X], b 0 * v 0 ^ 4 + b 1 * v 1 ^ 4 + b 2 * v 2 ^ 4 = 1 := by
  rcases hv with ⟨a, ha⟩
  let x := a 0 * v 0
  let y := a 1 * v 1
  let z := a 2 * v 2
  let s := y + z
  have hxs : x + s = 1 := by
    dsimp [x, y, z, s]
    rw [← add_assoc]
    exact ha
  let P_x := x ^ 6 + 10 * x ^ 5 * s + 45 * x ^ 4 * s ^ 2 + 120 * x ^ 3 * s ^ 3 +
    210 * x ^ 2 * s ^ 4 + 252 * x * s ^ 5 + 210 * s ^ 6
  let Q_s := 120 * x ^ 3 + 45 * x ^ 2 * s + 10 * x * s ^ 2 + s ^ 3
  let R_y := y ^ 3 + 7 * y ^ 2 * z + 21 * y * z ^ 2 + 35 * z ^ 3
  let R_z := 35 * y ^ 3 + 21 * y ^ 2 * z + 7 * y * z ^ 2 + z ^ 3
  refine ⟨![P_x * a 0 ^ 4, Q_s * R_y * a 1 ^ 4, Q_s * R_z * a 2 ^ 4], ?_⟩
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  have hs7 : s ^ 7 = R_y * y ^ 4 + R_z * z ^ 4 := by dsimp [s, R_y, R_z]; ring
  have hxs10 : (x + s) ^ 10 = P_x * x ^ 4 + Q_s * s ^ 7 := by dsimp [P_x, Q_s]; ring
  calc P_x * a 0 ^ 4 * v 0 ^ 4 + Q_s * R_y * a 1 ^ 4 * v 1 ^ 4 + Q_s * R_z * a 2 ^ 4 * v 2 ^ 4
      = P_x * x ^ 4 + Q_s * (R_y * y ^ 4 + R_z * z ^ 4) := by dsimp [x, y, z]; ring
    _ = P_x * x ^ 4 + Q_s * s ^ 7 := by rw [← hs7]
    _ = (x + s) ^ 10 := hxs10.symm
    _ = 1 := by rw [hxs, one_pow]

/-- Algebraic helper avoiding any unfolding of `MvPolynomial.eval` inside `ring`. -/
private lemma linear_comb_three_eq_one {R : Type*} [CommRing R]
    (b : Fin 3 → R) (c : Fin 3 → Fin 3 → R) (M : Fin 3 → R) (v4 : Fin 3 → R)
    (h0 : c 0 0 * M 0 + c 0 1 * M 1 + c 0 2 * M 2 = v4 0)
    (h1 : c 1 0 * M 0 + c 1 1 * M 1 + c 1 2 * M 2 = v4 1)
    (h2 : c 2 0 * M 0 + c 2 1 * M 1 + c 2 2 * M 2 = v4 2)
    (hb : b 0 * v4 0 + b 1 * v4 1 + b 2 * v4 2 = 1) :
    (b 0 * c 0 0 + b 1 * c 1 0 + b 2 * c 2 0) * M 0 +
      (b 0 * c 0 1 + b 1 * c 1 1 + b 2 * c 2 1) * M 1 +
      (b 0 * c 0 2 + b 1 * c 1 2 + b 2 * c 2 2) * M 2 = 1 := by
  calc (b 0 * c 0 0 + b 1 * c 1 0 + b 2 * c 2 0) * M 0 +
        (b 0 * c 0 1 + b 1 * c 1 1 + b 2 * c 2 1) * M 1 +
        (b 0 * c 0 2 + b 1 * c 1 2 + b 2 * c 2 2) * M 2
      = b 0 * (c 0 0 * M 0 + c 0 1 * M 1 + c 0 2 * M 2) +
        b 1 * (c 1 0 * M 0 + c 1 1 * M 1 + c 1 2 * M 2) +
        b 2 * (c 2 0 * M 0 + c 2 1 * M 1 + c 2 2 * M 2) := by ring
    _ = b 0 * v4 0 + b 1 * v4 1 + b 2 * v4 2 := by rw [h0, h1, h2]
    _ = 1 := hb

/-- Applying `addSubMap (W₀.map Polynomial.C)` to a Bézout-primitive triple `v : Fin 3 → F[X]`
preserves Bézout-primitivity. -/
private lemma isPrimitiveTriple_addSubMap {F : Type*} [Field F] (W₀ : WeierstrassCurve F)
    [W₀.IsElliptic] {v : Fin 3 → F[X]} (hv : IsPrimitiveTriple v) :
    IsPrimitiveTriple (fun j ↦
      (WeierstrassCurve.addSubMap (W₀.map (Polynomial.C : F →+* F[X])) j).eval v) := by
  obtain ⟨b, hb⟩ := exists_pow4_comb_of_isPrimitiveTriple hv
  let W_P := W₀.map (Polynomial.C : F →+* F[X])
  let c : Fin 3 → Fin 3 → F[X] := fun i j ↦
    (MvPolynomial.C (↑W_P.Δ'⁻¹ : F[X]) * WeierstrassCurve.addSubMapCoeff W_P (i, j)).eval v
  let M : Fin 3 → F[X] := fun j ↦ (WeierstrassCurve.addSubMap W_P j).eval v
  have hcond : ∀ i : Fin 3, c i 0 * M 0 + c i 1 * M 1 + c i 2 * M 2 = v i ^ 4 := by
    intro i
    simpa only [Fin.sum_univ_three] using WeierstrassCurve.addSubMapCoeff_condition W_P v i
  exact ⟨fun j ↦ b 0 * c 0 j + b 1 * c 1 j + b 2 * c 2 j,
    linear_comb_three_eq_one b c M (fun i ↦ v i ^ 4) (hcond 0) (hcond 1) (hcond 2) hb⟩

/-- Maximum `WithBot ℕ` polynomial degree of a triple `v : Fin 3 → F[X]`. -/
private def tripleDegree {F : Type*} [Field F] (v : Fin 3 → F[X]) : WithBot ℕ :=
  max (v 0).degree (max (v 1).degree (v 2).degree)

private lemma degree_le_tripleDegree {F : Type*} [Field F] (v : Fin 3 → F[X]) (i : Fin 3) :
    (v i).degree ≤ tripleDegree v := by
  fin_cases i
  · exact le_max_left _ _
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

private lemma degree_C_mul_le' {F : Type*} [Field F] (c : F) (p : F[X]) :
    (C c * p).degree ≤ p.degree := by
  refine (Polynomial.degree_mul_le (C c) p).trans ?_
  simpa using add_le_add_left Polynomial.degree_C_le p.degree

private lemma degree_C_mul_mul_le {F : Type*} [Field F] (c : F) (p q : F[X]) {d : WithBot ℕ}
    (hp : p.degree ≤ d) (hq : q.degree ≤ d) :
    (C c * p * q).degree ≤ d + d := by
  refine (Polynomial.degree_mul_le (C c * p) q).trans ?_
  exact add_le_add ((degree_C_mul_le' c p).trans hp) hq

private lemma degree_sq_le_two {F : Type*} [Field F] (p : F[X]) {d : WithBot ℕ}
    (hp : p.degree ≤ d) :
    (p ^ 2).degree ≤ d + d := by
  rw [sq, Polynomial.degree_mul]
  exact add_le_add hp hp

private lemma degree_sub_le_of_le {F : Type*} [Field F] {p q : F[X]} {d : WithBot ℕ}
    (hp : p.degree ≤ d) (hq : q.degree ≤ d) :
    (p - q).degree ≤ d :=
  (Polynomial.degree_sub_le p q).trans (max_le hp hq)

/-- Degree bound on `Φ.eval w` for any homogeneous degree-`2` polynomial `Φ : MvPolynomial (Fin 3) F[X]`. -/
private lemma degree_eval_homogeneous_two_le {F : Type*} [Field F]
    (Φ : MvPolynomial (Fin 3) F[X]) (hΦ : Φ.IsHomogeneous 2)
    (w : Fin 3 → F[X]) (D : ℕ) (hw : ∀ k : Fin 3, (w k).degree ≤ (D : WithBot ℕ)) :
    (Φ.eval w).degree ≤
      (((Φ.support.sup fun s ↦ (Φ.coeff s).natDegree) + 2 * D : ℕ) : WithBot ℕ) := by
  let KΦ := Φ.support.sup fun s ↦ (Φ.coeff s).natDegree
  rw [MvPolynomial.eval_eq']
  refine (Polynomial.degree_sum_le Φ.support _).trans ?_
  rw [Finset.sup_le_iff]
  intro s hs
  refine (Polynomial.degree_mul_le _ _).trans ?_
  have hcoeff : (Φ.coeff s).degree ≤ (KΦ : WithBot ℕ) :=
    Polynomial.degree_le_natDegree.trans
      (WithBot.coe_le_coe.mpr (Finset.le_sup (f := fun t ↦ (Φ.coeff t).natDegree) hs))
  have hprod : (∏ i : Fin 3, (w i) ^ (s i)).degree ≤ ((2 * D : ℕ) : WithBot ℕ) := by
    have hdeg_s : ∑ i : Fin 3, s i = 2 := by
      have hws := hΦ (MvPolynomial.mem_support_iff.mp hs)
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hws
    rw [Fin.prod_univ_three]
    have hpow_le : ∀ i : Fin 3, ((w i) ^ (s i)).degree ≤ ((s i * D : ℕ) : WithBot ℕ) := by
      intro i
      induction s i with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, Polynomial.degree_mul]
        refine (add_le_add ih (hw i)).trans ?_
        change ((m * D + D : ℕ) : WithBot ℕ) ≤ (( (m + 1) * D : ℕ) : WithBot ℕ)
        exact WithBot.coe_le_coe.mpr (by nlinarith)
    refine ((Polynomial.degree_mul_le _ _).trans
      (add_le_add ((Polynomial.degree_mul_le _ _).trans
        (add_le_add (hpow_le 0) (hpow_le 1))) (hpow_le 2))).trans ?_
    rw [Fin.sum_univ_three] at hdeg_s
    change ((s 0 * D + s 1 * D + s 2 * D : ℕ) : WithBot ℕ) ≤ ((2 * D : ℕ) : WithBot ℕ)
    exact WithBot.coe_le_coe.mpr (by nlinarith)
  exact (add_le_add hcoeff hprod).trans (le_of_eq rfl)

/-- Exact degree doubling `tripleDegree (addSubMap v) = tripleDegree v + tripleDegree v` on `F[X]³`. -/
private lemma tripleDegree_addSubMap {F : Type*} [Field F] (W₀ : WeierstrassCurve F)
    [W₀.IsElliptic] (v : Fin 3 → F[X]) (hv : v ≠ 0) :
    tripleDegree (fun j ↦
      (WeierstrassCurve.addSubMap (W₀.map (Polynomial.C : F →+* F[X])) j).eval v) =
      tripleDegree v + tripleDegree v := by
  let W_P := W₀.map (Polynomial.C : F →+* F[X])
  let M : Fin 3 → F[X] := fun j ↦ (WeierstrassCurve.addSubMap W_P j).eval v
  let d := tripleDegree v
  have hd0 : (v 0).degree ≤ d := degree_le_tripleDegree v 0
  have hd1 : (v 1).degree ≤ d := degree_le_tripleDegree v 1
  have hd2 : (v 2).degree ≤ d := degree_le_tripleDegree v 2
  have hsq0 := degree_sq_le_two _ hd0
  have hsq1 := degree_sq_le_two _ hd1
  have hsq2 := degree_sq_le_two _ hd2
  have hCsq : ∀ (a : F) (p : F[X]), p.degree ≤ d + d → (C a * p).degree ≤ d + d :=
    fun a _ hp ↦ (degree_C_mul_le' a _).trans hp
  have hadd_le : ∀ {p q : F[X]}, p.degree ≤ d + d → q.degree ≤ d + d → (p + q).degree ≤ d + d :=
    fun hp hq ↦ (Polynomial.degree_add_le _ _).trans (max_le hp hq)
  have hM_le : ∀ j : Fin 3, (M j).degree ≤ d + d := by
    intro j
    dsimp [M, W_P]
    fin_cases j <;>
      simp only [WeierstrassCurve.addSubMap, Fin.isValue, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one,
        MvPolynomial.eval_C, MvPolynomial.eval_X,
        map_sub, map_add, map_mul, map_pow, map_ofNat,
        WeierstrassCurve.map_b₂, WeierstrassCurve.map_b₄,
        WeierstrassCurve.map_b₆, WeierstrassCurve.map_b₈]
    · exact degree_sub_le_of_le
        (degree_sub_le_of_le
          (degree_sub_le_of_le hsq0 (degree_C_mul_mul_le _ _ _ hd0 hd2))
          (degree_C_mul_mul_le _ _ _ hd1 hd2))
        (hCsq W₀.b₈ _ hsq2)
    · refine hadd_le (hadd_le (hadd_le ?_ (degree_C_mul_mul_le _ _ _ hd0 hd2))
        (degree_C_mul_mul_le _ _ _ hd1 hd2)) (hCsq W₀.b₆ _ hsq2)
      have h2 : (2 : F[X]) * v 1 * v 0 = C (2 : F) * v 1 * v 0 := by
        rw [map_ofNat Polynomial.C 2]
      rw [h2]
      exact degree_C_mul_mul_le (2 : F) _ _ hd1 hd0
    · refine degree_sub_le_of_le hsq1 ?_
      have h4 : (4 : F[X]) * v 0 * v 2 = C (4 : F) * v 0 * v 2 := by
        rw [map_ofNat Polynomial.C 4]
      rw [h4]
      exact degree_C_mul_mul_le (4 : F) _ _ hd0 hd2
  have htripleM_le : tripleDegree M ≤ d + d :=
    max_le (hM_le 0) (max_le (hM_le 1) (hM_le 2))
  have hd_ne_bot : d ≠ ⊥ := by
    intro hbot
    apply hv
    ext i : 1
    have hi : (v i).degree ≤ ⊥ := hbot ▸ degree_le_tripleDegree v i
    exact Polynomial.degree_eq_bot.mp (le_bot_iff.mp hi)
  obtain ⟨n, hn⟩ := WithBot.ne_bot_iff_exists.mp hd_ne_bot
  have hex : ∃ i : Fin 3, (v i).degree = (n : WithBot ℕ) := by
    have hmax := hn.symm
    dsimp [d, tripleDegree] at hmax
    rcases max_choice (v 0).degree (max (v 1).degree (v 2).degree) with h0 | h12
    · exact ⟨0, h0.symm.trans hmax⟩
    · rcases max_choice (v 1).degree (v 2).degree with h1 | h2
      · exact ⟨1, h1.symm.trans (h12.symm.trans hmax)⟩
      · exact ⟨2, h2.symm.trans (h12.symm.trans hmax)⟩
  obtain ⟨i₀, hi₀⟩ := hex
  let Φ : Fin 3 → MvPolynomial (Fin 3) F[X] := fun j ↦
    MvPolynomial.C (↑W_P.Δ'⁻¹ : F[X]) * WeierstrassCurve.addSubMapCoeff W_P (i₀, j)
  have hΦ_hom : ∀ j : Fin 3, (Φ j).IsHomogeneous 2 := by
    intro j
    simpa only [zero_add] using (MvPolynomial.isHomogeneous_C _ (↑W_P.Δ'⁻¹ : F[X])).mul
      (WeierstrassCurve.isHomogeneous_addSubMapCoeff W_P (i₀, j))
  let K₀ : ℕ := Finset.univ.sup fun j : Fin 3 ↦
    (Φ j).support.sup fun s ↦ ((Φ j).coeff s).natDegree
  let N : ℕ := K₀ + 1
  have hN_pos : 0 < N := Nat.succ_pos K₀
  let ψ : F[X] →+* F[X] := Polynomial.eval₂RingHom Polynomial.C (Polynomial.X ^ N)
  have hψ_C : ∀ c : F, ψ (C c) = C c := fun c ↦ Polynomial.eval₂_C _ _
  have hψ_deg_le : ∀ {p : F[X]} {B : ℕ}, p.degree ≤ (B : WithBot ℕ) →
      (ψ p).degree ≤ ((B * N : ℕ) : WithBot ℕ) := by
    intro p B hp
    by_cases hp0 : p = 0
    · simp [hp0]
    · have hp_deg := hp
      rw [Polynomial.degree_eq_natDegree hp0] at hp_deg
      have hp_nat : p.natDegree ≤ B := WithBot.coe_le_coe.mp hp_deg
      have hcomp : ψ p = p.comp (Polynomial.X ^ N) := rfl
      rw [hcomp]
      refine Polynomial.degree_le_natDegree.trans ?_
      rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_pow]
      exact WithBot.coe_le_coe.mpr (Nat.mul_le_mul_right N hp_nat)
  let w : Fin 3 → F[X] := fun k ↦ ψ (v k)
  have hw_le : ∀ k : Fin 3, (w k).degree ≤ ((n * N : ℕ) : WithBot ℕ) := by
    intro k
    have hk : (v k).degree ≤ d := degree_le_tripleDegree v k
    rw [← hn] at hk
    exact hψ_deg_le hk
  have hM_comp : ∀ j : Fin 3, (WeierstrassCurve.addSubMap W_P j).eval w = ψ (M j) := by
    intro j
    dsimp [M, W_P, w]
    fin_cases j <;>
      simp only [WeierstrassCurve.addSubMap, Fin.isValue, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one,
        MvPolynomial.eval_C, MvPolynomial.eval_X,
        WeierstrassCurve.map_b₂, WeierstrassCurve.map_b₄,
        WeierstrassCurve.map_b₆, WeierstrassCurve.map_b₈,
        map_sub, map_add, map_mul, map_pow, map_ofNat, hψ_C]
  have hw_i0_ne : w i₀ ≠ 0 := by
    have hvi0_ne : v i₀ ≠ 0 := fun h0 ↦ by simp [h0] at hi₀
    dsimp [w, ψ]
    change (v i₀).comp (Polynomial.X ^ N) ≠ 0
    intro hcomp0
    rcases eq_or_ne (v i₀).natDegree 0 with hdeg0 | hdeg_pos
    · obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hdeg0
      have hc_ne : c ≠ 0 := fun hc0 ↦ hvi0_ne (hc ▸ hc0 ▸ Polynomial.C_0)
      rw [← hc, Polynomial.C_comp] at hcomp0
      exact hc_ne (Polynomial.C_eq_zero.mp hcomp0)
    · have hdeg_c : ((v i₀).comp (Polynomial.X ^ N)).natDegree = (v i₀).natDegree * N := by
        rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_pow]
      rw [hcomp0, Polynomial.natDegree_zero] at hdeg_c
      exact (Nat.mul_ne_zero hdeg_pos hN_pos.ne') hdeg_c.symm
  have hw_i0_deg : ((w i₀) ^ 4).degree = ((4 * (n * N) : ℕ) : WithBot ℕ) := by
    have hvi0_ne : v i₀ ≠ 0 := fun h0 ↦ by simp [h0] at hi₀
    have hvi0_nat : (v i₀).natDegree = n :=
      WithBot.coe_inj.mp ((Polynomial.degree_eq_natDegree hvi0_ne).symm.trans hi₀)
    have hw_nat : (w i₀).natDegree = n * N := by
      change ((v i₀).comp (Polynomial.X ^ N)).natDegree = n * N
      rw [Polynomial.natDegree_comp, hvi0_nat, Polynomial.natDegree_X_pow]
    have hw_deg : (w i₀).degree = ((n * N : ℕ) : WithBot ℕ) := by
      rw [Polynomial.degree_eq_natDegree hw_i0_ne, hw_nat]
    have h4mul : (w i₀) ^ 4 = (w i₀ * w i₀) * (w i₀ * w i₀) := by ring
    have hsq_deg : (w i₀ * w i₀).degree = ((n * N + n * N : ℕ) : WithBot ℕ) := by
      rw [Polynomial.degree_mul, hw_deg, ← Nat.cast_add]
    rw [h4mul, Polynomial.degree_mul, hsq_deg, ← Nat.cast_add]
    exact congrArg Nat.cast (by omega : (n * N + n * N) + (n * N + n * N) = 4 * (n * N))
  have hcond_w := WeierstrassCurve.addSubMapCoeff_condition W_P w i₀
  have hM_ne_bot : tripleDegree M ≠ ⊥ := by
    intro hMbot
    have hM0 : ∀ j : Fin 3, M j = 0 := fun j ↦
      Polynomial.degree_eq_bot.mp (le_bot_iff.mp (hMbot ▸ degree_le_tripleDegree M j))
    have hsum0 : (w i₀) ^ 4 = 0 := by
      rw [← hcond_w, Fin.sum_univ_three, hM_comp 0, hM_comp 1, hM_comp 2,
        hM0 0, hM0 1, hM0 2, map_zero, mul_zero, mul_zero, mul_zero, add_zero, add_zero]
    exact hw_i0_ne (eq_zero_of_pow_eq_zero hsum0)
  obtain ⟨m, hm⟩ := WithBot.ne_bot_iff_exists.mp hM_ne_bot
  have h_upper : m ≤ n + n := by
    have hle := htripleM_le
    rw [← hm, ← hn] at hle
    exact WithBot.coe_le_coe.mp hle
  have h_lower : n + n ≤ m := by
    have hterm_w : ∀ j : Fin 3,
        ((Φ j).eval w * (WeierstrassCurve.addSubMap W_P j).eval w).degree ≤
          ((K₀ + 2 * (n * N) + m * N : ℕ) : WithBot ℕ) := by
      intro j
      rw [hM_comp j]
      refine (Polynomial.degree_mul_le _ _).trans ?_
      have h1 := degree_eval_homogeneous_two_le (Φ j) (hΦ_hom j) w (n * N) hw_le
      have hK_le : ((Φ j).support.sup fun s ↦ ((Φ j).coeff s).natDegree) ≤ K₀ :=
        Finset.le_sup (f := fun t : Fin 3 ↦
          (Φ t).support.sup fun s ↦ ((Φ t).coeff s).natDegree) (Finset.mem_univ j)
      have h1' : ((Φ j).eval w).degree ≤ ((K₀ + 2 * (n * N) : ℕ) : WithBot ℕ) :=
        h1.trans (WithBot.coe_le_coe.mpr (Nat.add_le_add_right hK_le _))
      have hMj_le : (M j).degree ≤ (m : WithBot ℕ) := by
        have hle := degree_le_tripleDegree M j
        rwa [← hm] at hle
      exact (add_le_add h1' (hψ_deg_le hMj_le)).trans (le_of_eq rfl)
    have hrhs_le : ((w i₀) ^ 4).degree ≤ ((K₀ + 2 * (n * N) + m * N : ℕ) : WithBot ℕ) := by
      rw [← hcond_w, Fin.sum_univ_three]
      exact (Polynomial.degree_add_le _ _).trans (max_le
        ((Polynomial.degree_add_le _ _).trans (max_le (hterm_w 0) (hterm_w 1))) (hterm_w 2))
    rw [hw_i0_deg] at hrhs_le
    have hnat_ineq : 4 * (n * N) ≤ K₀ + 2 * (n * N) + m * N := WithBot.coe_le_coe.mp hrhs_le
    have hmul_lt : (n + n) * N < (m + 1) * N := by
      dsimp [N] at hnat_ineq ⊢
      nlinarith
    have hlt_m1 : n + n < m + 1 := Nat.lt_of_mul_lt_mul_right hmul_lt
    omega
  have hmn : m = n + n := le_antisymm h_upper h_lower
  change tripleDegree M = d + d
  rw [← hm, ← hn, hmn]
  rfl

/-- Helper: strict addition of `WithBot ℕ` degrees when the two right-hand bounds are `≠ ⊥`. -/
private lemma withBot_add_lt_add {a₁ b₁ a₂ b₂ : WithBot ℕ}
    (ha : a₁ < b₁) (hb : a₂ < b₂) : a₁ + a₂ < b₁ + b₂ := by
  have hb1 : b₁ ≠ ⊥ := fun h ↦ not_lt_bot (h ▸ ha)
  have hb2 : b₂ ≠ ⊥ := fun h ↦ not_lt_bot (h ▸ hb)
  obtain ⟨nb1, hnb1⟩ := WithBot.ne_bot_iff_exists.mp hb1
  obtain ⟨nb2, hnb2⟩ := WithBot.ne_bot_iff_exists.mp hb2
  rw [← hnb1] at ha ⊢
  rw [← hnb2] at hb ⊢
  cases a₁ with
  | bot => exact WithBot.bot_lt_coe (nb1 + nb2)
  | coe na1 =>
    cases a₂ with
    | bot => exact WithBot.bot_lt_coe (nb1 + nb2)
    | coe na2 =>
      exact WithBot.coe_lt_coe.mpr
        (Nat.add_lt_add (WithBot.coe_lt_coe.mp ha) (WithBot.coe_lt_coe.mp hb))

/-- Degree of the symmetric-product triple `![p₁ q₁, p₁ q₀ + p₀ q₁, p₀ q₀]` equals
`max p₁.degree p₀.degree + max q₁.degree q₀.degree`. -/
private lemma tripleDegree_sym2 {F : Type*} [Field F] {p₁ p₀ q₁ q₀ : F[X]} :
    tripleDegree ![p₁ * q₁, p₁ * q₀ + p₀ * q₁, p₀ * q₀] =
      max p₁.degree p₀.degree + max q₁.degree q₀.degree := by
  let dp := max p₁.degree p₀.degree
  let dq := max q₁.degree q₀.degree
  have h0 : (p₁ * q₁).degree ≤ dp + dq := by
    rw [Polynomial.degree_mul]; exact add_le_add (le_max_left _ _) (le_max_left _ _)
  have h2 : (p₀ * q₀).degree ≤ dp + dq := by
    rw [Polynomial.degree_mul]; exact add_le_add (le_max_right _ _) (le_max_right _ _)
  have h1 : (p₁ * q₀ + p₀ * q₁).degree ≤ dp + dq := by
    refine (Polynomial.degree_add_le _ _).trans (max_le ?_ ?_)
    · rw [Polynomial.degree_mul]; exact add_le_add (le_max_left _ _) (le_max_right _ _)
    · rw [Polynomial.degree_mul]; exact add_le_add (le_max_right _ _) (le_max_left _ _)
  refine le_antisymm (max_le h0 (max_le h1 h2)) ?_
  change dp + dq ≤ _
  rcases le_or_gt p₁.degree p₀.degree with hp | hp
  · have hdp : dp = p₀.degree := max_eq_right hp
    rcases le_or_gt q₁.degree q₀.degree with hq | hq
    · have hdq : dq = q₀.degree := max_eq_right hq
      rw [hdp, hdq, ← Polynomial.degree_mul]
      exact degree_le_tripleDegree ![p₁ * q₁, p₁ * q₀ + p₀ * q₁, p₀ * q₀] 2
    · have hdq : dq = q₁.degree := max_eq_left hq.le
      rcases eq_or_lt_of_le hp with hp_eq | hp_lt
      · rw [hdp, hdq, ← hp_eq, ← Polynomial.degree_mul]
        exact degree_le_tripleDegree ![p₁ * q₁, p₁ * q₀ + p₀ * q₁, p₀ * q₀] 0
      · have hlt : (p₁ * q₀).degree < (p₀ * q₁).degree := by
          rw [Polynomial.degree_mul, Polynomial.degree_mul]
          exact withBot_add_lt_add hp_lt hq
        have hdeg1 : (p₁ * q₀ + p₀ * q₁).degree = (p₀ * q₁).degree :=
          Polynomial.degree_add_eq_right_of_degree_lt hlt
        rw [hdp, hdq, ← Polynomial.degree_mul, ← hdeg1]
        exact degree_le_tripleDegree ![p₁ * q₁, p₁ * q₀ + p₀ * q₁, p₀ * q₀] 1
  · have hdp : dp = p₁.degree := max_eq_left hp.le
    rcases le_or_gt q₀.degree q₁.degree with hq | hq
    · have hdq : dq = q₁.degree := max_eq_left hq
      rw [hdp, hdq, ← Polynomial.degree_mul]
      exact degree_le_tripleDegree ![p₁ * q₁, p₁ * q₀ + p₀ * q₁, p₀ * q₀] 0
    · have hdq : dq = q₀.degree := max_eq_right hq.le
      have hlt : (p₀ * q₁).degree < (p₁ * q₀).degree := by
        rw [Polynomial.degree_mul, Polynomial.degree_mul]
        exact withBot_add_lt_add hp hq
      have hdeg1 : (p₁ * q₀ + p₀ * q₁).degree = (p₁ * q₀).degree :=
        Polynomial.degree_add_eq_left_of_degree_lt hlt
      rw [hdp, hdq, ← Polynomial.degree_mul, ← hdeg1]
      exact degree_le_tripleDegree ![p₁ * q₁, p₁ * q₀ + p₀ * q₁, p₀ * q₀] 1

/-- Two Bézout-primitive triples in `F[X]³` that are projectively proportional over `RatFunc F`
have equal `tripleDegree`. -/
private lemma tripleDegree_eq_of_isPrimitiveTriple_of_smul {F : Type*} [Field F]
    {S M : Fin 3 → F[X]} (hS : IsPrimitiveTriple S) (hM : IsPrimitiveTriple M)
    {t : RatFunc F} (ht : t ≠ 0)
    (heq : ∀ j : Fin 3, t * algebraMap F[X] (RatFunc F) (S j) =
      algebraMap F[X] (RatFunc F) (M j)) :
    tripleDegree S = tripleDegree M := by
  let f := t.num
  let g := t.denom
  have hf_ne : f ≠ 0 := (RatFunc.num_ne_zero ht)
  have hg_ne : g ≠ 0 := t.denom_ne_zero
  have hfg : ∀ j : Fin 3, f * S j = g * M j := by
    intro j
    have hj := heq j
    rw [← RatFunc.num_div_denom t, div_mul_eq_mul_div,
      div_eq_iff (RatFunc.algebraMap_ne_zero hg_ne)] at hj
    rw [← map_mul, ← map_mul, mul_comm (M j) g] at hj
    exact RatFunc.algebraMap_injective F hj
  rcases hS with ⟨c, hc⟩
  rcases hM with ⟨b, hb⟩
  have hg_dvd_f : g ∣ f := by
    refine ⟨c 0 * M 0 + c 1 * M 1 + c 2 * M 2, ?_⟩
    calc f = f * (c 0 * S 0 + c 1 * S 1 + c 2 * S 2) := by rw [hc, mul_one]
      _ = c 0 * (f * S 0) + c 1 * (f * S 1) + c 2 * (f * S 2) := by ring
      _ = c 0 * (g * M 0) + c 1 * (g * M 1) + c 2 * (g * M 2) := by rw [hfg 0, hfg 1, hfg 2]
      _ = g * (c 0 * M 0 + c 1 * M 1 + c 2 * M 2) := by ring
  have hf_dvd_g : f ∣ g := by
    refine ⟨b 0 * S 0 + b 1 * S 1 + b 2 * S 2, ?_⟩
    calc g = g * (b 0 * M 0 + b 1 * M 1 + b 2 * M 2) := by rw [hb, mul_one]
      _ = b 0 * (g * M 0) + b 1 * (g * M 1) + b 2 * (g * M 2) := by ring
      _ = b 0 * (f * S 0) + b 1 * (f * S 1) + b 2 * (f * S 2) := by rw [hfg 0, hfg 1, hfg 2]
      _ = f * (b 0 * S 0 + b 1 * S 1 + b 2 * S 2) := by ring
  have hdeg_fg : f.degree = g.degree :=
    le_antisymm (Polynomial.degree_le_of_dvd hf_dvd_g hg_ne)
      (Polynomial.degree_le_of_dvd hg_dvd_f hf_ne)
  have hdeg_each : ∀ j : Fin 3, (S j).degree = (M j).degree := by
    intro j
    have hj := congrArg Polynomial.degree (hfg j)
    rw [Polynomial.degree_mul, Polynomial.degree_mul, hdeg_fg] at hj
    by_cases hSj : S j = 0
    · have hMj : M j = 0 := by
        have := hfg j; rw [hSj, mul_zero] at this
        exact (mul_eq_zero.mp this.symm).resolve_left hg_ne
      simp [hSj, hMj]
    · have hMj : M j ≠ 0 := by
        intro h0; have := hfg j; rw [h0, mul_zero] at this
        exact hSj ((mul_eq_zero.mp this).resolve_left hf_ne)
      rw [Polynomial.degree_eq_natDegree hg_ne] at hj
      rw [Polynomial.degree_eq_natDegree hSj, Polynomial.degree_eq_natDegree hMj] at hj ⊢
      have hnat : g.natDegree + (S j).natDegree = g.natDegree + (M j).natDegree :=
        WithBot.coe_inj.mp hj
      exact WithBot.coe_inj.mpr (Nat.add_left_cancel hnat)
  simp only [tripleDegree, hdeg_each 0, hdeg_each 1, hdeg_each 2]

/-- A point `P` on `W₀.toAffine.baseChange (WeierstrassFuncField W₀)` is `σ`-anti-invariant if
the hyperelliptic involution maps `P` to `-P`. -/
private def IsAntiInvPoint {F : Type*} [Field F] {W₀ : WeierstrassCurve F}
    (P : (W₀.toAffine.baseChange (WeierstrassFuncField W₀)).Point) : Prop :=
  Point.map (W' := W₀.toAffine) WeierstrassFuncField.hyperInvolution.toAlgHom P = -P

private lemma isAntiInvPoint_zero {F : Type*} [Field F] {W₀ : WeierstrassCurve F} :
    IsAntiInvPoint (W₀ := W₀) 0 := by
  simp [IsAntiInvPoint]

private lemma isAntiInvPoint_neg {F : Type*} [Field F] {W₀ : WeierstrassCurve F}
    {P : (W₀.toAffine.baseChange (WeierstrassFuncField W₀)).Point} (hP : IsAntiInvPoint P) :
    IsAntiInvPoint (-P) := by
  unfold IsAntiInvPoint at hP ⊢
  rw [map_neg, hP]

private lemma isAntiInvPoint_add {F : Type*} [Field F] {W₀ : WeierstrassCurve F}
    {P Q : (W₀.toAffine.baseChange (WeierstrassFuncField W₀)).Point}
    (hP : IsAntiInvPoint P) (hQ : IsAntiInvPoint Q) :
    IsAntiInvPoint (P + Q) := by
  unfold IsAntiInvPoint at hP hQ ⊢
  rw [map_add, hP, hQ, neg_add]

private lemma isAntiInvPoint_sub {F : Type*} [Field F] {W₀ : WeierstrassCurve F}
    {P Q : (W₀.toAffine.baseChange (WeierstrassFuncField W₀)).Point}
    (hP : IsAntiInvPoint P) (hQ : IsAntiInvPoint Q) :
    IsAntiInvPoint (P - Q) := by
  rw [sub_eq_add_neg]
  exact isAntiInvPoint_add hP (isAntiInvPoint_neg hQ)

private lemma isAntiInvPoint_zsmul {F : Type*} [Field F] {W₀ : WeierstrassCurve F}
    {P : (W₀.toAffine.baseChange (WeierstrassFuncField W₀)).Point}
    (hP : IsAntiInvPoint P) (m : ℤ) :
    IsAntiInvPoint (m • P) := by
  unfold IsAntiInvPoint at hP ⊢
  rw [map_zsmul, hP, zsmul_neg]

private lemma x_v_eq_zero_of_isAntiInvPoint {F : Type*} [Field F] {W₀ : WeierstrassCurve F}
    [W₀.IsElliptic] {x y : WeierstrassFuncField W₀}
    {h : (W₀.toAffine.baseChange (WeierstrassFuncField W₀)).Nonsingular x y}
    (hP : IsAntiInvPoint (Point.some x y h)) :
    x.v = 0 := by
  unfold IsAntiInvPoint at hP
  change Point.some (WeierstrassFuncField.hyperInvolution x)
    (WeierstrassFuncField.hyperInvolution y) _ = Point.some x _ _ at hP
  have hx : WeierstrassFuncField.hyperInvolution x = x := (Point.some.inj hP).1
  exact (WeierstrassFuncField.hyperInvolution_eq_self_iff x).mp hx

/-- Coprime homogeneous polynomial pair `(p₁, p₀) ∈ F[X] × F[X]` of a point on `W₀(K_{W₀})`. -/
private noncomputable def pointPolyPair {F : Type*} [Field F] {W₀ : WeierstrassCurve F}
    (P : (W₀.toAffine.baseChange (WeierstrassFuncField W₀)).Point) : F[X] × F[X] :=
  match P with
  | 0 => (1, 0)
  | Point.some x _ _ => (x.u.num, x.u.denom)

/-- Naive projective `F[X]` height `H(P) ∈ ℕ` on `W₀(K_{W₀})`. -/
private noncomputable def projHeight {F : Type*} [Field F] {W₀ : WeierstrassCurve F}
    (P : (W₀.toAffine.baseChange (WeierstrassFuncField W₀)).Point) : ℕ :=
  match P with
  | 0 => 0
  | Point.some x _ _ => max x.u.num.natDegree x.u.denom.natDegree

@[simp]
private lemma projHeight_zero {F : Type*} [Field F] {W₀ : WeierstrassCurve F} :
    projHeight (0 : (W₀.toAffine.baseChange (WeierstrassFuncField W₀)).Point) = 0 := rfl

@[simp]
private lemma projHeight_neg {F : Type*} [Field F] {W₀ : WeierstrassCurve F}
    (P : (W₀.toAffine.baseChange (WeierstrassFuncField W₀)).Point) :
    projHeight (-P) = projHeight P := by
  rcases P with _ | ⟨x, y, h⟩ <;> rfl

private lemma isCoprime_pointPolyPair {F : Type*} [Field F] {W₀ : WeierstrassCurve F}
    (P : (W₀.toAffine.baseChange (WeierstrassFuncField W₀)).Point) :
    IsCoprime (pointPolyPair P).1 (pointPolyPair P).2 := by
  rcases P with _ | ⟨x, y, h⟩
  · exact isCoprime_one_left
  · exact x.u.isCoprime_num_denom

private lemma max_degree_pointPolyPair {F : Type*} [Field F] {W₀ : WeierstrassCurve F}
    (P : (W₀.toAffine.baseChange (WeierstrassFuncField W₀)).Point) :
    max (pointPolyPair P).1.degree (pointPolyPair P).2.degree = ((projHeight P : ℕ) : WithBot ℕ) := by
  rcases P with _ | ⟨x, y, h⟩
  · simp [pointPolyPair, projHeight]
  · dsimp [pointPolyPair, projHeight]
    have hd : x.u.denom ≠ 0 := x.u.denom_ne_zero
    rw [Polynomial.degree_eq_natDegree hd]
    by_cases hn : x.u.num = 0
    · simp [hn]
    · rw [Polynomial.degree_eq_natDegree hn]
      exact (WithBot.coe_max x.u.num.natDegree x.u.denom.natDegree).symm

/-- For a `σ`-anti-invariant point `P`, `(pointPolyPair P)` scales `P.xRep` by a nonzero element
of `RatFunc F`. -/
private lemma exists_ratFunc_smul_xRep_of_isAntiInvPoint {F : Type*} [Field F]
    {W₀ : WeierstrassCurve F} [W₀.IsElliptic]
    {P : (W₀.toAffine.baseChange (WeierstrassFuncField W₀)).Point} (hP : IsAntiInvPoint P) :
    ∃ d : RatFunc F, d ≠ 0 ∧
      ∀ i : Fin 2, WeierstrassFuncField.ofRatFunc d * P.xRep i =
        WeierstrassFuncField.ofRatFunc (algebraMap F[X] (RatFunc F)
          (if i = 0 then (pointPolyPair P).1 else (pointPolyPair P).2)) := by
  rcases P with _ | ⟨x, y, h⟩
  · refine ⟨1, one_ne_zero, fun i ↦ ?_⟩
    fin_cases i <;> simp [pointPolyPair, Point.xRep]
  · have hxv : x.v = 0 := x_v_eq_zero_of_isAntiInvPoint hP
    have hx_eq : x = WeierstrassFuncField.ofRatFunc x.u := by
      ext <;> simp [WeierstrassFuncField.ofRatFunc, hxv]
    have hd_ne : algebraMap F[X] (RatFunc F) x.u.denom ≠ 0 :=
      RatFunc.algebraMap_ne_zero x.u.denom_ne_zero
    refine ⟨algebraMap F[X] (RatFunc F) x.u.denom, hd_ne, fun i ↦ ?_⟩
    fin_cases i
    · dsimp [pointPolyPair, Point.xRep]
      rw [hx_eq, ← map_mul]
      congr 1
      calc algebraMap F[X] (RatFunc F) x.u.denom * x.u
          = algebraMap F[X] (RatFunc F) x.u.denom *
              (algebraMap F[X] (RatFunc F) x.u.num /
                algebraMap F[X] (RatFunc F) x.u.denom) := by
              rw [RatFunc.num_div_denom]
        _ = algebraMap F[X] (RatFunc F) x.u.num := mul_div_cancel₀ _ hd_ne
    · simp [pointPolyPair, Point.xRep]

/-- **Exact Parallelogram Law for `projHeight`** on `σ`-anti-invariant points of `W₀(K_{W₀})`
(characteristic-free, zero error constant):
`projHeight (P + Q) + projHeight (P - Q) = 2 * projHeight P + 2 * projHeight Q`. -/
private lemma projHeight_parallelogram {F : Type*} [Field F] {W₀ : WeierstrassCurve F}
    [W₀.IsElliptic] {P Q : (W₀.toAffine.baseChange (WeierstrassFuncField W₀)).Point}
    (hP : IsAntiInvPoint P) (hQ : IsAntiInvPoint Q) :
    projHeight (P + Q) + projHeight (P - Q) = 2 * projHeight P + 2 * projHeight Q := by
  have hAdd : IsAntiInvPoint (P + Q) := isAntiInvPoint_add hP hQ
  have hSub : IsAntiInvPoint (P - Q) := isAntiInvPoint_sub hP hQ
  obtain ⟨dP, hdP_ne, hdP⟩ := exists_ratFunc_smul_xRep_of_isAntiInvPoint hP
  obtain ⟨dQ, hdQ_ne, hdQ⟩ := exists_ratFunc_smul_xRep_of_isAntiInvPoint hQ
  obtain ⟨dA, hdA_ne, hdA⟩ := exists_ratFunc_smul_xRep_of_isAntiInvPoint hAdd
  obtain ⟨dS, hdS_ne, hdS⟩ := exists_ratFunc_smul_xRep_of_isAntiInvPoint hSub
  let p₁ := (pointPolyPair P).1; let p₀ := (pointPolyPair P).2
  let q₁ := (pointPolyPair Q).1; let q₀ := (pointPolyPair Q).2
  let a₁ := (pointPolyPair (P + Q)).1; let a₀ := (pointPolyPair (P + Q)).2
  let s₁ := (pointPolyPair (P - Q)).1; let s₀ := (pointPolyPair (P - Q)).2
  let V_PQ : Fin 3 → F[X] := ![p₁ * q₁, p₁ * q₀ + p₀ * q₁, p₀ * q₀]
  let V_AS : Fin 3 → F[X] := ![a₁ * s₁, a₁ * s₀ + a₀ * s₁, a₀ * s₀]
  let W_P := W₀.map (Polynomial.C : F →+* F[X])
  let M_PQ : Fin 3 → F[X] := fun j ↦ (WeierstrassCurve.addSubMap W_P j).eval V_PQ
  have hPrim_VPQ : IsPrimitiveTriple V_PQ :=
    isPrimitiveTriple_sym2 (isCoprime_pointPolyPair P) (isCoprime_pointPolyPair Q)
  have hPrim_VAS : IsPrimitiveTriple V_AS :=
    isPrimitiveTriple_sym2 (isCoprime_pointPolyPair (P + Q)) (isCoprime_pointPolyPair (P - Q))
  have hPrim_MPQ : IsPrimitiveTriple M_PQ := isPrimitiveTriple_addSubMap W₀ hPrim_VPQ
  have hVPQ_ne : V_PQ ≠ 0 := by
    intro h0
    rcases hPrim_VPQ with ⟨c, hc⟩
    rw [h0] at hc
    simp at hc
  let φ : F[X] →+* WeierstrassFuncField W₀ :=
    WeierstrassFuncField.ofRatFunc.comp (algebraMap F[X] (RatFunc F))
  have hsym_PQ : ∀ j : Fin 3,
      WeierstrassFuncField.ofRatFunc (dP * dQ) * P.sym2x Q j = φ (V_PQ j) := by
    intro j
    have hP0 : WeierstrassFuncField.ofRatFunc dP * P.xRep 0 = φ p₁ := by
      simpa [p₁, φ] using hdP 0
    have hP1 : WeierstrassFuncField.ofRatFunc dP * P.xRep 1 = φ p₀ := by
      simpa [p₀, φ] using hdP 1
    have hQ0 : WeierstrassFuncField.ofRatFunc dQ * Q.xRep 0 = φ q₁ := by
      simpa [q₁, φ] using hdQ 0
    have hQ1 : WeierstrassFuncField.ofRatFunc dQ * Q.xRep 1 = φ q₀ := by
      simpa [q₀, φ] using hdQ 1
    rw [Point.sym2x_eq, map_mul]
    fin_cases j <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, V_PQ, map_mul, map_add]
    · calc WeierstrassFuncField.ofRatFunc dP * WeierstrassFuncField.ofRatFunc dQ *
            (P.xRep 0 * Q.xRep 0)
          = (WeierstrassFuncField.ofRatFunc dP * P.xRep 0) *
              (WeierstrassFuncField.ofRatFunc dQ * Q.xRep 0) := by ring
        _ = φ p₁ * φ q₁ := by rw [hP0, hQ0]
    · calc WeierstrassFuncField.ofRatFunc dP * WeierstrassFuncField.ofRatFunc dQ *
            (P.xRep 0 * Q.xRep 1 + P.xRep 1 * Q.xRep 0)
          = (WeierstrassFuncField.ofRatFunc dP * P.xRep 0) *
              (WeierstrassFuncField.ofRatFunc dQ * Q.xRep 1) +
            (WeierstrassFuncField.ofRatFunc dP * P.xRep 1) *
              (WeierstrassFuncField.ofRatFunc dQ * Q.xRep 0) := by ring
        _ = φ p₁ * φ q₀ + φ p₀ * φ q₁ := by rw [hP0, hQ1, hP1, hQ0]
    · calc WeierstrassFuncField.ofRatFunc dP * WeierstrassFuncField.ofRatFunc dQ *
            (P.xRep 1 * Q.xRep 1)
          = (WeierstrassFuncField.ofRatFunc dP * P.xRep 1) *
              (WeierstrassFuncField.ofRatFunc dQ * Q.xRep 1) := by ring
        _ = φ p₀ * φ q₀ := by rw [hP1, hQ1]
  have hsym_AS : ∀ j : Fin 3,
      WeierstrassFuncField.ofRatFunc (dA * dS) * (P + Q).sym2x (P - Q) j = φ (V_AS j) := by
    intro j
    have hA0 : WeierstrassFuncField.ofRatFunc dA * (P + Q).xRep 0 = φ a₁ := by
      simpa [a₁, φ] using hdA 0
    have hA1 : WeierstrassFuncField.ofRatFunc dA * (P + Q).xRep 1 = φ a₀ := by
      simpa [a₀, φ] using hdA 1
    have hS0 : WeierstrassFuncField.ofRatFunc dS * (P - Q).xRep 0 = φ s₁ := by
      simpa [s₁, φ] using hdS 0
    have hS1 : WeierstrassFuncField.ofRatFunc dS * (P - Q).xRep 1 = φ s₀ := by
      simpa [s₀, φ] using hdS 1
    rw [Point.sym2x_eq, map_mul]
    fin_cases j <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, V_AS, map_mul, map_add]
    · calc WeierstrassFuncField.ofRatFunc dA * WeierstrassFuncField.ofRatFunc dS *
            ((P + Q).xRep 0 * (P - Q).xRep 0)
          = (WeierstrassFuncField.ofRatFunc dA * (P + Q).xRep 0) *
              (WeierstrassFuncField.ofRatFunc dS * (P - Q).xRep 0) := by ring
        _ = φ a₁ * φ s₁ := by rw [hA0, hS0]
    · calc WeierstrassFuncField.ofRatFunc dA * WeierstrassFuncField.ofRatFunc dS *
            ((P + Q).xRep 0 * (P - Q).xRep 1 + (P + Q).xRep 1 * (P - Q).xRep 0)
          = (WeierstrassFuncField.ofRatFunc dA * (P + Q).xRep 0) *
              (WeierstrassFuncField.ofRatFunc dS * (P - Q).xRep 1) +
            (WeierstrassFuncField.ofRatFunc dA * (P + Q).xRep 1) *
              (WeierstrassFuncField.ofRatFunc dS * (P - Q).xRep 0) := by ring
        _ = φ a₁ * φ s₀ + φ a₀ * φ s₁ := by rw [hA0, hS1, hA1, hS0]
    · calc WeierstrassFuncField.ofRatFunc dA * WeierstrassFuncField.ofRatFunc dS *
            ((P + Q).xRep 1 * (P - Q).xRep 1)
          = (WeierstrassFuncField.ofRatFunc dA * (P + Q).xRep 1) *
              (WeierstrassFuncField.ofRatFunc dS * (P - Q).xRep 1) := by ring
        _ = φ a₀ * φ s₀ := by rw [hA1, hS1]
  have hM_scale : ∀ j : Fin 3,
      WeierstrassFuncField.ofRatFunc ((dP * dQ) ^ 2) *
        (WeierstrassCurve.addSubMap (W₀.toAffine.baseChange (WeierstrassFuncField W₀)) j).eval
          (P.sym2x Q) = φ (M_PQ j) := by
    intro j
    have h0 := hsym_PQ 0; have h1 := hsym_PQ 1; have h2 := hsym_PQ 2
    have hφC : ∀ c : F, φ (C c) = algebraMap F (WeierstrassFuncField W₀) c := fun _ ↦ rfl
    have hb₂ : (W₀.toAffine.baseChange (WeierstrassFuncField W₀)).b₂ =
        algebraMap F (WeierstrassFuncField W₀) W₀.b₂ :=
      WeierstrassCurve.map_b₂ W₀ (algebraMap F (WeierstrassFuncField W₀))
    have hb₄ : (W₀.toAffine.baseChange (WeierstrassFuncField W₀)).b₄ =
        algebraMap F (WeierstrassFuncField W₀) W₀.b₄ :=
      WeierstrassCurve.map_b₄ W₀ (algebraMap F (WeierstrassFuncField W₀))
    have hb₆ : (W₀.toAffine.baseChange (WeierstrassFuncField W₀)).b₆ =
        algebraMap F (WeierstrassFuncField W₀) W₀.b₆ :=
      WeierstrassCurve.map_b₆ W₀ (algebraMap F (WeierstrassFuncField W₀))
    have hb₈ : (W₀.toAffine.baseChange (WeierstrassFuncField W₀)).b₈ =
        algebraMap F (WeierstrassFuncField W₀) W₀.b₈ :=
      WeierstrassCurve.map_b₈ W₀ (algebraMap F (WeierstrassFuncField W₀))
    dsimp [M_PQ, W_P]
    fin_cases j <;>
      simp only [WeierstrassCurve.addSubMap, Fin.isValue, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one,
        MvPolynomial.eval_C, MvPolynomial.eval_X,
        WeierstrassCurve.map_b₂, WeierstrassCurve.map_b₄,
        WeierstrassCurve.map_b₆, WeierstrassCurve.map_b₈,
        hb₂, hb₄, hb₆, hb₈, map_sub, map_add, map_mul, map_pow, map_ofNat, hφC]
    · rw [← h0, ← h1, ← h2, map_mul]; ring
    · rw [← h0, ← h1, ← h2, map_mul]; ring
    · rw [← h0, ← h1, ← h2, map_mul]; ring
  obtain ⟨tK, htK_ne, htK_eq⟩ := Point.sym2x_add_sub_eq_addSubMap_sym2x P Q
  have hrelK : ∀ j : Fin 3,
      tK * WeierstrassFuncField.ofRatFunc ((dP * dQ) ^ 2 / (dA * dS)) * φ (V_AS j) =
        φ (M_PQ j) := by
    intro j
    have hj := congrFun htK_eq j
    dsimp only [Pi.smul_apply, smul_eq_mul] at hj
    have hdAS_ne : WeierstrassFuncField.ofRatFunc (W₀ := W₀) (dA * dS) ≠ 0 := by
      intro h0
      exact mul_ne_zero hdA_ne hdS_ne (congrArg WeierstrassFuncField.u h0)
    rw [← hM_scale j, ← hj, ← hsym_AS j]
    rw [map_div₀]
    field_simp [hdAS_ne]
  have hex_j : ∃ j₀ : Fin 3, φ (V_AS j₀) ≠ 0 := by
    by_contra! hall
    rcases hPrim_VAS with ⟨c, hc⟩
    have := congrArg φ hc
    simp only [map_add, map_mul, map_one, hall 0, hall 1, hall 2, mul_zero, add_zero] at this
    exact zero_ne_one this
  obtain ⟨j₀, hj₀⟩ := hex_j
  let scaleK := tK * WeierstrassFuncField.ofRatFunc ((dP * dQ) ^ 2 / (dA * dS))
  have hscaleK_ne : scaleK ≠ 0 := by
    dsimp [scaleK]
    refine mul_ne_zero htK_ne ?_
    intro h0
    have hdiv0 : (dP * dQ) ^ 2 / (dA * dS) = 0 := congrArg WeierstrassFuncField.u h0
    exact div_ne_zero (pow_ne_zero 2 (mul_ne_zero hdP_ne hdQ_ne))
      (mul_ne_zero hdA_ne hdS_ne) hdiv0
  have hscaleK_eq : scaleK = φ (M_PQ j₀) / φ (V_AS j₀) :=
    eq_div_of_mul_eq hj₀ (hrelK j₀)
  have hscaleK_v : scaleK.v = 0 := by
    rw [hscaleK_eq]
    dsimp [φ]
    rw [← map_div₀]
    rfl
  have hscaleK_rf : scaleK = WeierstrassFuncField.ofRatFunc scaleK.u := by
    ext <;> simp [WeierstrassFuncField.ofRatFunc, hscaleK_v]
  have hscale_u_ne : scaleK.u ≠ 0 := fun hu ↦ hscaleK_ne (by rw [hscaleK_rf, hu, map_zero])
  have hrel_rf : ∀ j : Fin 3,
      scaleK.u * algebraMap F[X] (RatFunc F) (V_AS j) =
        algebraMap F[X] (RatFunc F) (M_PQ j) := by
    intro j
    have hj := hrelK j
    change scaleK * φ (V_AS j) = φ (M_PQ j) at hj
    rw [hscaleK_rf] at hj
    dsimp [φ] at hj
    rw [← map_mul] at hj
    exact congrArg WeierstrassFuncField.u hj
  have hdeg_eq : tripleDegree V_AS = tripleDegree M_PQ :=
    tripleDegree_eq_of_isPrimitiveTriple_of_smul hPrim_VAS hPrim_MPQ hscale_u_ne hrel_rf
  rw [tripleDegree_sym2, max_degree_pointPolyPair (P + Q), max_degree_pointPolyPair (P - Q),
    tripleDegree_addSubMap W₀ V_PQ hVPQ_ne, tripleDegree_sym2,
    max_degree_pointPolyPair P, max_degree_pointPolyPair Q] at hdeg_eq
  have hnat : projHeight (P + Q) + projHeight (P - Q) =
      (projHeight P + projHeight Q) + (projHeight P + projHeight Q) :=
    WithBot.coe_inj.mp hdeg_eq
  omega

/-- **Exact Quadratic Height Formula on `σ`-Anti-Invariant Points**:
For any `P, Q` with `IsAntiInvPoint P` and `IsAntiInvPoint Q` and any `m, n : ℤ`,
`(projHeight (m • P + n • Q) : ℤ) =
  m ^ 2 * projHeight P + m * n * ((projHeight (P + Q) : ℤ) - projHeight P - projHeight Q) +
  n ^ 2 * projHeight Q`. -/
private lemma projHeight_quadratic {F : Type*} [Field F] {W₀ : WeierstrassCurve F}
    [W₀.IsElliptic] {P Q : (W₀.toAffine.baseChange (WeierstrassFuncField W₀)).Point}
    (hP : IsAntiInvPoint P) (hQ : IsAntiInvPoint Q) (m n : ℤ) :
    (projHeight (m • P + n • Q) : ℤ) =
      m ^ 2 * (projHeight P : ℤ) +
        m * n * ((projHeight (P + Q) : ℤ) - (projHeight P : ℤ) - (projHeight Q : ℤ)) +
        n ^ 2 * (projHeight Q : ℤ) := by
  have hshift_nat : ∀ {R S : (W₀.toAffine.baseChange (WeierstrassFuncField W₀)).Point},
      IsAntiInvPoint R → IsAntiInvPoint S → ∀ k : ℕ,
      (projHeight (k • R + S) : ℤ) =
        (k : ℤ) ^ 2 * (projHeight R : ℤ) +
          (k : ℤ) * ((projHeight (R + S) : ℤ) - (projHeight R : ℤ) - (projHeight S : ℤ)) +
          (projHeight S : ℤ) := by
    intro R S hR hS k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      rcases k with _ | _ | k
      · simp
      · simp; ring
      · have hk0 := ih k (by omega)
        have hk1 := ih (k + 1) (by omega)
        have hRk1 : IsAntiInvPoint ((k + 1) • R) := by
          rw [← natCast_zsmul]
          exact isAntiInvPoint_zsmul hR (k + 1 : ℕ)
        have hpar := projHeight_parallelogram (isAntiInvPoint_add hRk1 hS) hR
        have hadd1 : ((k + 1) • R + S) + R = (k + 1 + 1) • R + S := by
          rw [add_assoc ((k + 1) • R) S R, add_comm S R, ← add_assoc, ← succ_nsmul]
        have hsub1 : ((k + 1) • R + S) - R = k • R + S := by
          rw [succ_nsmul, add_assoc, add_comm R S, ← add_assoc, add_sub_cancel_right]
        rw [hadd1, hsub1] at hpar
        have hparZ : (projHeight ((k + 1 + 1) • R + S) : ℤ) +
            (projHeight (k • R + S) : ℤ) =
            2 * (projHeight ((k + 1) • R + S) : ℤ) + 2 * (projHeight R : ℤ) := by
          exact_mod_cast hpar
        push_cast at hk1 hparZ ⊢
        linarith
  have hshift_int : ∀ {R S : (W₀.toAffine.baseChange (WeierstrassFuncField W₀)).Point},
      IsAntiInvPoint R → IsAntiInvPoint S → ∀ a : ℤ,
      (projHeight (a • R + S) : ℤ) =
        a ^ 2 * (projHeight R : ℤ) +
          a * ((projHeight (R + S) : ℤ) - (projHeight R : ℤ) - (projHeight S : ℤ)) +
          (projHeight S : ℤ) := by
    intro R S hR hS a
    rcases Int.eq_nat_or_neg a with ⟨k, rfl | rfl⟩
    · rw [natCast_zsmul]
      exact hshift_nat hR hS k
    · have hneg := hshift_nat (isAntiInvPoint_neg hR) hS k
      have hsmul : k • (-R) = (-(k : ℤ)) • R := by
        rw [← natCast_zsmul, zsmul_neg, ← neg_zsmul]
      have hparRS : (projHeight (-R + S) : ℤ) =
          2 * (projHeight R : ℤ) + 2 * (projHeight S : ℤ) - (projHeight (R + S) : ℤ) := by
        have hp := projHeight_parallelogram hS hR
        have hs1 : S + R = R + S := add_comm S R
        have hs2 : S - R = -R + S := by rw [sub_eq_add_neg, add_comm]
        rw [hs1, hs2] at hp
        have hpZ : (projHeight (R + S) : ℤ) + (projHeight (-R + S) : ℤ) =
            2 * (projHeight S : ℤ) + 2 * (projHeight R : ℤ) := by exact_mod_cast hp
        linarith
      rw [hsmul, projHeight_neg R, hparRS] at hneg
      linarith
  have h_nQ : (projHeight (n • Q) : ℤ) = n ^ 2 * (projHeight Q : ℤ) := by
    have h0 := hshift_int hQ isAntiInvPoint_zero n
    simpa using h0
  have h_PnQ : (projHeight (P + n • Q) : ℤ) =
      n ^ 2 * (projHeight Q : ℤ) +
        n * ((projHeight (P + Q) : ℤ) - (projHeight P : ℤ) - (projHeight Q : ℤ)) +
        (projHeight P : ℤ) := by
    have h1 := hshift_int hQ hP n
    rw [add_comm (n • Q) P, add_comm Q P] at h1
    linarith
  have hmain := hshift_int hP (isAntiInvPoint_zsmul hQ n) m
  rw [h_nQ, h_PnQ] at hmain
  ring_nf at hmain ⊢
  exact hmain

/-! ### Integral Polynomial Coordinate Ring `F[X][Y] / (Y² + A(X) Y - B(X))` and Frobenius Sum -/

/-- Integral coordinate ring `R_{W₀} = F[X][Y] / (Y² + A(X) Y - B(X))` inside
`WeierstrassFuncField W₀`. -/
@[ext]
private structure WeierstrassPolyRing {F : Type*} [Field F] (W₀ : WeierstrassCurve F) where
  u : F[X]
  v : F[X]

namespace WeierstrassPolyRing

variable {F : Type*} [Field F] {W₀ : WeierstrassCurve F}

private instance : Zero (WeierstrassPolyRing W₀) := ⟨⟨0, 0⟩⟩
private instance : One (WeierstrassPolyRing W₀) := ⟨⟨1, 0⟩⟩
private instance : Add (WeierstrassPolyRing W₀) := ⟨fun z₁ z₂ ↦ ⟨z₁.u + z₂.u, z₁.v + z₂.v⟩⟩
private instance : Neg (WeierstrassPolyRing W₀) := ⟨fun z ↦ ⟨-z.u, -z.v⟩⟩
private instance : Sub (WeierstrassPolyRing W₀) := ⟨fun z₁ z₂ ↦ ⟨z₁.u - z₂.u, z₁.v - z₂.v⟩⟩

private instance : Mul (WeierstrassPolyRing W₀) :=
  ⟨fun z₁ z₂ ↦
    ⟨z₁.u * z₂.u + z₁.v * z₂.v * weierstrassPolyB W₀,
     z₁.u * z₂.v + z₁.v * z₂.u - z₁.v * z₂.v * weierstrassPolyA W₀⟩⟩

@[simp] private lemma zero_u : (0 : WeierstrassPolyRing W₀).u = 0 := rfl
@[simp] private lemma zero_v : (0 : WeierstrassPolyRing W₀).v = 0 := rfl
@[simp] private lemma one_u : (1 : WeierstrassPolyRing W₀).u = 1 := rfl
@[simp] private lemma one_v : (1 : WeierstrassPolyRing W₀).v = 0 := rfl
@[simp] private lemma add_u (z₁ z₂ : WeierstrassPolyRing W₀) : (z₁ + z₂).u = z₁.u + z₂.u := rfl
@[simp] private lemma add_v (z₁ z₂ : WeierstrassPolyRing W₀) : (z₁ + z₂).v = z₁.v + z₂.v := rfl
@[simp] private lemma neg_u (z : WeierstrassPolyRing W₀) : (-z).u = -z.u := rfl
@[simp] private lemma neg_v (z : WeierstrassPolyRing W₀) : (-z).v = -z.v := rfl
@[simp] private lemma sub_u (z₁ z₂ : WeierstrassPolyRing W₀) : (z₁ - z₂).u = z₁.u - z₂.u := rfl
@[simp] private lemma sub_v (z₁ z₂ : WeierstrassPolyRing W₀) : (z₁ - z₂).v = z₁.v - z₂.v := rfl
@[simp] private lemma mul_u (z₁ z₂ : WeierstrassPolyRing W₀) :
    (z₁ * z₂).u = z₁.u * z₂.u + z₁.v * z₂.v * weierstrassPolyB W₀ := rfl
@[simp] private lemma mul_v (z₁ z₂ : WeierstrassPolyRing W₀) :
    (z₁ * z₂).v = z₁.u * z₂.v + z₁.v * z₂.u - z₁.v * z₂.v * weierstrassPolyA W₀ := rfl

private instance instCommRing : CommRing (WeierstrassPolyRing W₀) where
  add := (· + ·)
  add_assoc a b c := by apply WeierstrassPolyRing.ext <;> simp [add_assoc]
  zero := 0
  zero_add a := by apply WeierstrassPolyRing.ext <;> simp
  add_zero a := by apply WeierstrassPolyRing.ext <;> simp
  nsmul := nsmulRec
  neg := Neg.neg
  sub := Sub.sub
  sub_eq_add_neg a b := by apply WeierstrassPolyRing.ext <;> simp [sub_eq_add_neg]
  zsmul := zsmulRec
  neg_add_cancel a := by apply WeierstrassPolyRing.ext <;> simp
  add_comm a b := by apply WeierstrassPolyRing.ext <;> simp [add_comm]
  mul := (· * ·)
  left_distrib a b c := by apply WeierstrassPolyRing.ext <;> simp <;> ring
  right_distrib a b c := by apply WeierstrassPolyRing.ext <;> simp <;> ring
  zero_mul a := by apply WeierstrassPolyRing.ext <;> simp
  mul_zero a := by apply WeierstrassPolyRing.ext <;> simp
  mul_assoc a b c := by apply WeierstrassPolyRing.ext <;> simp <;> ring
  one := 1
  one_mul a := by apply WeierstrassPolyRing.ext <;> simp
  mul_one a := by apply WeierstrassPolyRing.ext <;> simp
  mul_comm a b := by apply WeierstrassPolyRing.ext <;> simp <;> ring

private noncomputable def ofPoly : F[X] →+* WeierstrassPolyRing W₀ where
  toFun p := ⟨p, 0⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := by apply WeierstrassPolyRing.ext <;> simp
  map_mul' _ _ := by apply WeierstrassPolyRing.ext <;> simp

private instance instAlgebraF : Algebra F (WeierstrassPolyRing W₀) :=
  RingHom.toAlgebra (ofPoly.comp Polynomial.C)

private noncomputable def toFuncField : WeierstrassPolyRing W₀ →+* WeierstrassFuncField W₀ where
  toFun z := ⟨algebraMap F[X] (RatFunc F) z.u, algebraMap F[X] (RatFunc F) z.v⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' _ _ := by ext <;> simp
  map_mul' z₁ z₂ := by
    ext <;> simp [weierstrassRatA, weierstrassRatB]

private lemma toFuncField_injective :
    Function.Injective (toFuncField (W₀ := W₀)) := by
  intro z₁ z₂ h
  apply WeierstrassPolyRing.ext
  · exact RatFunc.algebraMap_injective F (congrArg WeierstrassFuncField.u h)
  · exact RatFunc.algebraMap_injective F (congrArg WeierstrassFuncField.v h)

end WeierstrassPolyRing

/-- Fiber specialization ring `R_α = F[y] / (y² + A(α) y - B(α))` at `α ∈ F`. -/
@[ext]
private structure FiberSpecRing {F : Type*} [Field F] (W₀ : WeierstrassCurve F) (α : F) where
  u₀ : F
  v₀ : F

namespace FiberSpecRing

variable {F : Type*} [Field F] {W₀ : WeierstrassCurve F} {α : F}

private instance : Zero (FiberSpecRing W₀ α) := ⟨⟨0, 0⟩⟩
private instance : One (FiberSpecRing W₀ α) := ⟨⟨1, 0⟩⟩
private instance : Add (FiberSpecRing W₀ α) := ⟨fun w₁ w₂ ↦ ⟨w₁.u₀ + w₂.u₀, w₁.v₀ + w₂.v₀⟩⟩
private instance : Neg (FiberSpecRing W₀ α) := ⟨fun w ↦ ⟨-w.u₀, -w.v₀⟩⟩
private instance : Sub (FiberSpecRing W₀ α) := ⟨fun w₁ w₂ ↦ ⟨w₁.u₀ - w₂.u₀, w₁.v₀ - w₂.v₀⟩⟩

private instance : Mul (FiberSpecRing W₀ α) :=
  ⟨fun w₁ w₂ ↦
    ⟨w₁.u₀ * w₂.u₀ + w₁.v₀ * w₂.v₀ * (weierstrassPolyB W₀).eval α,
     w₁.u₀ * w₂.v₀ + w₁.v₀ * w₂.u₀ - w₁.v₀ * w₂.v₀ * (weierstrassPolyA W₀).eval α⟩⟩

@[simp] private lemma zero_u₀ : (0 : FiberSpecRing W₀ α).u₀ = 0 := rfl
@[simp] private lemma zero_v₀ : (0 : FiberSpecRing W₀ α).v₀ = 0 := rfl
@[simp] private lemma one_u₀ : (1 : FiberSpecRing W₀ α).u₀ = 1 := rfl
@[simp] private lemma one_v₀ : (1 : FiberSpecRing W₀ α).v₀ = 0 := rfl
@[simp] private lemma add_u₀ (w₁ w₂ : FiberSpecRing W₀ α) : (w₁ + w₂).u₀ = w₁.u₀ + w₂.u₀ := rfl
@[simp] private lemma add_v₀ (w₁ w₂ : FiberSpecRing W₀ α) : (w₁ + w₂).v₀ = w₁.v₀ + w₂.v₀ := rfl
@[simp] private lemma neg_u₀ (w : FiberSpecRing W₀ α) : (-w).u₀ = -w.u₀ := rfl
@[simp] private lemma neg_v₀ (w : FiberSpecRing W₀ α) : (-w).v₀ = -w.v₀ := rfl
@[simp] private lemma sub_u₀ (w₁ w₂ : FiberSpecRing W₀ α) : (w₁ - w₂).u₀ = w₁.u₀ - w₂.u₀ := rfl
@[simp] private lemma sub_v₀ (w₁ w₂ : FiberSpecRing W₀ α) : (w₁ - w₂).v₀ = w₁.v₀ - w₂.v₀ := rfl
@[simp] private lemma mul_u₀ (w₁ w₂ : FiberSpecRing W₀ α) :
    (w₁ * w₂).u₀ = w₁.u₀ * w₂.u₀ + w₁.v₀ * w₂.v₀ * (weierstrassPolyB W₀).eval α := rfl
@[simp] private lemma mul_v₀ (w₁ w₂ : FiberSpecRing W₀ α) :
    (w₁ * w₂).v₀ = w₁.u₀ * w₂.v₀ + w₁.v₀ * w₂.u₀ - w₁.v₀ * w₂.v₀ * (weierstrassPolyA W₀).eval α :=
  rfl

private instance instCommRing : CommRing (FiberSpecRing W₀ α) where
  add := (· + ·)
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero := 0
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  neg := Neg.neg
  sub := Sub.sub
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp [add_comm]
  mul := (· * ·)
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_assoc a b c := by ext <;> simp <;> ring
  one := 1
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring

private def ofF : F →+* FiberSpecRing W₀ α where
  toFun c := ⟨c, 0⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := by ext <;> simp
  map_mul' _ _ := by ext <;> simp

private noncomputable def evalFromPolyRing : WeierstrassPolyRing W₀ →+* FiberSpecRing W₀ α where
  toFun z := ⟨z.u.eval α, z.v.eval α⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' _ _ := by ext <;> simp
  map_mul' _ _ := by ext <;> simp

private def specNorm (w : FiberSpecRing W₀ α) : F :=
  w.u₀ ^ 2 - w.u₀ * w.v₀ * (weierstrassPolyA W₀).eval α -
    w.v₀ ^ 2 * (weierstrassPolyB W₀).eval α

private lemma specNorm_mul (w₁ w₂ : FiberSpecRing W₀ α) :
    specNorm (w₁ * w₂) = specNorm w₁ * specNorm w₂ := by
  unfold specNorm
  simp only [mul_u₀, mul_v₀]
  ring

private lemma isDomain_of_no_point (hno : ∀ y : F, ¬ W₀.toAffine.Equation α y) :
    IsDomain (FiberSpecRing W₀ α) := by
  have hnorm_zero : ∀ w : FiberSpecRing W₀ α, specNorm w = 0 → w = 0 := by
    intro w hw
    by_cases hv : w.v₀ = 0
    · unfold specNorm at hw
      simp only [hv, sq, mul_zero, zero_mul, sub_zero, mul_self_eq_zero] at hw
      apply FiberSpecRing.ext
      · exact hw
      · exact hv
    · exfalso
      let y := -w.u₀ / w.v₀
      apply hno y
      rw [WeierstrassCurve.Affine.equation_iff]
      have hA : (weierstrassPolyA W₀).eval α = W₀.a₁ * α + W₀.a₃ := by
        simp [weierstrassPolyA]
      have hB : (weierstrassPolyB W₀).eval α =
          α ^ 3 + W₀.a₂ * α ^ 2 + W₀.a₄ * α + W₀.a₆ := by
        simp [weierstrassPolyB]
      unfold specNorm at hw
      rw [hA, hB] at hw
      dsimp [y]
      apply mul_left_cancel₀ (pow_ne_zero 2 hv)
      calc w.v₀ ^ 2 * ((-w.u₀ / w.v₀) ^ 2 + W₀.a₁ * α * (-w.u₀ / w.v₀) +
              W₀.a₃ * (-w.u₀ / w.v₀))
          = w.u₀ ^ 2 - w.u₀ * w.v₀ * (W₀.a₁ * α + W₀.a₃) := by
            field_simp [hv]; ring
        _ = w.v₀ ^ 2 * (α ^ 3 + W₀.a₂ * α ^ 2 + W₀.a₄ * α + W₀.a₆) :=
            sub_eq_zero.mp hw
  have _ : Nontrivial (FiberSpecRing W₀ α) :=
    ⟨⟨0, 1, fun h ↦ zero_ne_one (congrArg FiberSpecRing.u₀ h)⟩⟩
  have _ : NoZeroDivisors (FiberSpecRing W₀ α) := ⟨fun {w₁ w₂} hmul ↦ by
    have hn : specNorm w₁ * specNorm w₂ = 0 := by
      rw [← specNorm_mul, hmul]
      simp [specNorm]
    rcases mul_eq_zero.mp hn with h1 | h2
    · exact Or.inl (hnorm_zero w₁ h1)
    · exact Or.inr (hnorm_zero w₂ h2)⟩
  exact NoZeroDivisors.to_isDomain _

end FiberSpecRing

/-- Over a finite field `F` of cardinality `q`, `X^q - X = ∏ α : F, (X - C α)` in `F[X]`. -/
private lemma X_pow_card_sub_X_eq_prod {F : Type*} [Field F] [Fintype F] :
    (Polynomial.X ^ Fintype.card F - Polynomial.X : F[X]) =
      ∏ α : F, (Polynomial.X - C α) := by
  let q := Fintype.card F
  have hq_gt : 1 < q := Fintype.one_lt_card
  let P_lhs : F[X] := Polynomial.X ^ q - Polynomial.X
  have hdvd_finset : ∀ S : Finset F, (∏ α ∈ S, (Polynomial.X - C α)) ∣ P_lhs := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert α S hα ih =>
      rw [Finset.prod_insert hα]
      have hcop : IsCoprime (Polynomial.X - C α) (∏ β ∈ S, (Polynomial.X - C β)) := by
        refine IsCoprime.prod_right fun β hβ ↦ ?_
        have hne : α ≠ β := fun h ↦ hα (h ▸ hβ)
        refine ⟨C (β - α)⁻¹, -C (β - α)⁻¹, ?_⟩
        calc C (β - α)⁻¹ * (Polynomial.X - C α) + -C (β - α)⁻¹ * (Polynomial.X - C β)
            = C (β - α)⁻¹ * (C β - C α) := by ring
          _ = C ((β - α)⁻¹ * (β - α)) := by rw [← Polynomial.C_sub, ← Polynomial.C_mul]
          _ = 1 := by rw [inv_mul_cancel₀ (sub_ne_zero.mpr hne.symm), Polynomial.C_1]
      have hdvd_α : (Polynomial.X - C α) ∣ P_lhs := by
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
        dsimp [P_lhs, q]
        rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
          FiniteField.pow_card, sub_self]
      exact hcop.mul_dvd hdvd_α ih
  obtain ⟨Q, hQ⟩ := hdvd_finset Finset.univ
  have hPlhs_ne : P_lhs ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero F hq_gt
  have hPlhs_deg : P_lhs.natDegree = q := FiniteField.X_pow_card_sub_X_natDegree_eq F hq_gt
  let P_rhs : F[X] := ∏ α : F, (Polynomial.X - C α)
  have hPrhs_monic : P_rhs.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun α _ ↦ Polynomial.monic_X_sub_C α
  have hPrhs_deg : P_rhs.natDegree = q := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun α _ ↦ Polynomial.monic_X_sub_C α]
    simp [q]
  have hQ_ne : Q ≠ 0 := fun h0 ↦ hPlhs_ne (by rw [hQ, h0, mul_zero])
  have hQ_deg : Q.natDegree = 0 := by
    have hdeg := congrArg Polynomial.natDegree hQ
    rw [hPlhs_deg, Polynomial.natDegree_mul hPrhs_monic.ne_zero hQ_ne, hPrhs_deg] at hdeg
    omega
  obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hQ_deg
  rw [← hc] at hQ
  have hPlhs_monic : P_lhs.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hPlhs_deg]
    dsimp [P_lhs]
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow_self,
      Polynomial.coeff_X_of_ne_one hq_gt.ne', sub_zero]
  have hc1 : c = 1 := by
    have hlc := congrArg Polynomial.leadingCoeff hQ
    rw [hPlhs_monic.leadingCoeff, Polynomial.leadingCoeff_mul, hPrhs_monic.leadingCoeff,
      one_mul, Polynomial.leadingCoeff_C] at hlc
    exact hlc.symm
  dsimp [P_lhs, q] at hQ
  rw [hQ, hc1, Polynomial.C_1, mul_one]

/-- **Hasse's Bound Over Arbitrary Finite Fields `𝔽_q`** (characteristic-free, including
`char F = 2, 3`):
For every finite field `F` of cardinality `q = Nat.card F` and every elliptic curve
`W₀ : WeierstrassCurve F` (`[W₀.IsElliptic]`),
`((q : ℤ) + 1 - (Nat.card W₀.toAffine.Point : ℤ)) ^ 2 ≤ 4 * (q : ℤ)`. -/
theorem hasse_bound_finiteField {F : Type*} [Field F] [Fintype F]
    (W₀ : WeierstrassCurve F) [W₀.IsElliptic] :
    ((Nat.card F : ℤ) + 1 - (Nat.card W₀.toAffine.Point : ℤ)) ^ 2 ≤
      4 * (Nat.card F : ℤ) := by
  let q : ℕ := Fintype.card F
  have hq_card : Nat.card F = q := Nat.card_eq_fintype_card
  have hq_gt : 1 < q := Fintype.one_lt_card
  have hC_map : ∀ c : F, algebraMap F (RatFunc F) c = algebraMap F[X] (RatFunc F) (C c) :=
    fun c ↦ by rw [IsScalarTower.algebraMap_apply F F[X] (RatFunc F), Polynomial.algebraMap_eq]
  let genX : WeierstrassFuncField W₀ := ⟨algebraMap F[X] (RatFunc F) Polynomial.X, 0⟩
  let genY : WeierstrassFuncField W₀ := ⟨0, 1⟩
  have hEq_gen : (W₀.toAffine.baseChange (WeierstrassFuncField W₀)).Equation genX genY := by
    change ((W₀.map (algebraMap F (WeierstrassFuncField W₀))).toAffine).Equation genX genY
    rw [WeierstrassCurve.Affine.equation_iff]
    change genY ^ 2 + algebraMap F (WeierstrassFuncField W₀) W₀.a₁ * genX * genY +
        algebraMap F (WeierstrassFuncField W₀) W₀.a₃ * genY =
      genX ^ 3 + algebraMap F (WeierstrassFuncField W₀) W₀.a₂ * genX ^ 2 +
        algebraMap F (WeierstrassFuncField W₀) W₀.a₄ * genX +
        algebraMap F (WeierstrassFuncField W₀) W₀.a₆
    apply WeierstrassFuncField.ext
    · simp only [genX, genY, sq, pow_three, WeierstrassFuncField.algebraMap_F_apply,
        WeierstrassFuncField.add_u, WeierstrassFuncField.mul_u,
        WeierstrassFuncField.mul_v,
        weierstrassRatB, weierstrassPolyB, map_add, map_mul, hC_map]
      dsimp
      ring
    · simp only [genX, genY, sq, pow_three, WeierstrassFuncField.algebraMap_F_apply,
        WeierstrassFuncField.add_v, WeierstrassFuncField.mul_v,
        WeierstrassFuncField.mul_u,
        weierstrassRatA, weierstrassPolyA, map_add, map_mul, hC_map]
      dsimp
      ring
  have hNonsing_gen : (W₀.toAffine.baseChange (WeierstrassFuncField W₀)).Nonsingular genX genY :=
    ((W₀.map (algebraMap F (WeierstrassFuncField W₀))).toAffine.equation_iff_nonsingular).mp hEq_gen
  let P_gen : (W₀.toAffine.baseChange (WeierstrassFuncField W₀)).Point :=
    Point.some genX genY hNonsing_gen
  let frobK : WeierstrassFuncField W₀ →ₐ[F] WeierstrassFuncField W₀ :=
    FiniteField.frobeniusAlgHom F (WeierstrassFuncField W₀)
  let P_frob : (W₀.toAffine.baseChange (WeierstrassFuncField W₀)).Point :=
    Point.map (W' := W₀.toAffine) frobK P_gen
  have hEq_frob :
      (W₀.toAffine.baseChange (WeierstrassFuncField W₀)).Equation (genX ^ q) (genY ^ q) := by
    rw [WeierstrassCurve.Affine.equation_iff]
    have h1 := congrArg frobK
      (((W₀.toAffine.baseChange (WeierstrassFuncField W₀)).equation_iff genX genY).mp hEq_gen)
    have ha₁ : frobK (W₀.toAffine.baseChange (WeierstrassFuncField W₀)).a₁ =
        (W₀.toAffine.baseChange (WeierstrassFuncField W₀)).a₁ := frobK.commutes W₀.a₁
    have ha₂ : frobK (W₀.toAffine.baseChange (WeierstrassFuncField W₀)).a₂ =
        (W₀.toAffine.baseChange (WeierstrassFuncField W₀)).a₂ := frobK.commutes W₀.a₂
    have ha₃ : frobK (W₀.toAffine.baseChange (WeierstrassFuncField W₀)).a₃ =
        (W₀.toAffine.baseChange (WeierstrassFuncField W₀)).a₃ := frobK.commutes W₀.a₃
    have ha₄ : frobK (W₀.toAffine.baseChange (WeierstrassFuncField W₀)).a₄ =
        (W₀.toAffine.baseChange (WeierstrassFuncField W₀)).a₄ := frobK.commutes W₀.a₄
    have ha₆ : frobK (W₀.toAffine.baseChange (WeierstrassFuncField W₀)).a₆ =
        (W₀.toAffine.baseChange (WeierstrassFuncField W₀)).a₆ := frobK.commutes W₀.a₆
    simp only [map_add, map_mul, map_pow, ha₁, ha₂, ha₃, ha₄, ha₆] at h1
    have hfrob_eq : ∀ z : WeierstrassFuncField W₀, frobK z = z ^ q := fun _ ↦ rfl
    simp only [hfrob_eq] at h1
    exact h1
  have hNonsing_frob :
      (W₀.toAffine.baseChange (WeierstrassFuncField W₀)).Nonsingular (genX ^ q) (genY ^ q) :=
    ((W₀.map (algebraMap F (WeierstrassFuncField W₀))).toAffine.equation_iff_nonsingular).mp hEq_frob
  have hPfrob_def : P_frob = Point.some (genX ^ q) (genY ^ q) hNonsing_frob := rfl
  have hAnti_gen : IsAntiInvPoint P_gen := by
    unfold IsAntiInvPoint
    change Point.some (WeierstrassFuncField.hyperInvolution genX)
      (WeierstrassFuncField.hyperInvolution genY) _ =
      Point.some genX ((W₀.toAffine.baseChange (WeierstrassFuncField W₀)).negY genX genY) _
    have hx : WeierstrassFuncField.hyperInvolution genX = genX := by
      apply WeierstrassFuncField.ext <;> simp [WeierstrassFuncField.hyperInvolution, genX]
    have hy : WeierstrassFuncField.hyperInvolution genY =
        (W₀.toAffine.baseChange (WeierstrassFuncField W₀)).negY genX genY := by
      change WeierstrassFuncField.hyperInvolution genY =
        -genY - algebraMap F (WeierstrassFuncField W₀) W₀.a₁ * genX -
          algebraMap F (WeierstrassFuncField W₀) W₀.a₃
      apply WeierstrassFuncField.ext
      · simp only [WeierstrassFuncField.hyperInvolution, Equiv.coe_fn_mk, AlgEquiv.coe_mk,
          genX, genY, WeierstrassFuncField.algebraMap_F_apply, WeierstrassFuncField.sub_u,
          WeierstrassFuncField.neg_u, WeierstrassFuncField.mul_u,
          weierstrassRatA, weierstrassPolyA, map_add, map_mul, hC_map]
        dsimp
        ring
      · simp [WeierstrassFuncField.hyperInvolution, genX, genY]
    congr 1
  have hAnti_frob : IsAntiInvPoint P_frob := by
    unfold IsAntiInvPoint
    have hcomm : WeierstrassFuncField.hyperInvolution.toAlgHom.comp frobK =
        frobK.comp WeierstrassFuncField.hyperInvolution.toAlgHom := by
      ext z : 1
      change WeierstrassFuncField.hyperInvolution (z ^ q) =
        (WeierstrassFuncField.hyperInvolution z) ^ q
      exact map_pow WeierstrassFuncField.hyperInvolution z q
    change (Point.map (W' := W₀.toAffine) WeierstrassFuncField.hyperInvolution.toAlgHom)
      ((Point.map (W' := W₀.toAffine) frobK) P_gen) = -P_frob
    have hmap_comp :
        (Point.map (W' := W₀.toAffine) WeierstrassFuncField.hyperInvolution.toAlgHom)
          ((Point.map (W' := W₀.toAffine) frobK) P_gen) =
        (Point.map (W' := W₀.toAffine) frobK)
          ((Point.map (W' := W₀.toAffine) WeierstrassFuncField.hyperInvolution.toAlgHom) P_gen) := by
      rcases P_gen with _ | ⟨x, y, h⟩
      · rfl
      · change Point.some (WeierstrassFuncField.hyperInvolution.toAlgHom (frobK x))
          (WeierstrassFuncField.hyperInvolution.toAlgHom (frobK y)) _ =
          Point.some (frobK (WeierstrassFuncField.hyperInvolution.toAlgHom x))
          (frobK (WeierstrassFuncField.hyperInvolution.toAlgHom y)) _
        have hx := AlgHom.congr_fun hcomm x
        have hy := AlgHom.congr_fun hcomm y
        dsimp at hx hy
        congr 1
    rw [hmap_comp, hAnti_gen, map_neg]
  have hgenX_pow : (genX ^ q).u = algebraMap F[X] (RatFunc F) (Polynomial.X ^ q) ∧
      (genX ^ q).v = 0 := by
    have hpow : genX ^ q = WeierstrassFuncField.ofRatFunc
        (algebraMap F[X] (RatFunc F) (Polynomial.X ^ q)) := by
      rw [map_pow, map_pow]
      rfl
    rw [hpow]
    exact ⟨rfl, rfl⟩
  have hH_gen : projHeight P_gen = 1 := by
    change max ((algebraMap F[X] (RatFunc F) Polynomial.X).num.natDegree)
      ((algebraMap F[X] (RatFunc F) Polynomial.X).denom.natDegree) = 1
    rw [RatFunc.num_algebraMap, RatFunc.denom_algebraMap, Polynomial.natDegree_X,
      Polynomial.natDegree_one]
    rfl
  have hH_frob : projHeight P_frob = q := by
    rw [hPfrob_def]
    dsimp [projHeight]
    rw [hgenX_pow.1, RatFunc.num_algebraMap, RatFunc.denom_algebraMap,
      Polynomial.natDegree_X_pow, Polynomial.natDegree_one]
    omega
  -- Compute `projHeight (P_gen + P_frob)` via `WeierstrassPolyRing W₀`.
  have hx_ne : genX ≠ genX ^ q := by
    intro hEq
    have hu := congrArg WeierstrassFuncField.u hEq
    rw [hgenX_pow.1] at hu
    have hpoly : (Polynomial.X : F[X]) = Polynomial.X ^ q :=
      RatFunc.algebraMap_injective F hu
    have hdeg := congrArg Polynomial.natDegree hpoly
    rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow] at hdeg
    omega
  let polyY : WeierstrassPolyRing W₀ := ⟨0, 1⟩
  let dX_poly : F[X] := Polynomial.X ^ q - Polynomial.X
  have hdX_ne : dX_poly ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero F hq_gt
  let N_P : WeierstrassPolyRing W₀ :=
    (polyY ^ q - polyY) ^ 2 +
      WeierstrassPolyRing.ofPoly (C W₀.a₁ * dX_poly) * (polyY ^ q - polyY) -
      WeierstrassPolyRing.ofPoly ((C W₀.a₂ + Polynomial.X + Polynomial.X ^ q) * dX_poly ^ 2)
  have hAdd_sum := Point.add_of_X_ne (h₁ := hNonsing_gen) (h₂ := hNonsing_frob) hx_ne
  let x_sum : WeierstrassFuncField W₀ :=
    (W₀.toAffine.baseChange (WeierstrassFuncField W₀)).addX genX (genX ^ q)
      ((W₀.toAffine.baseChange (WeierstrassFuncField W₀)).slope genX (genX ^ q) genY (genY ^ q))
  let y_sum : WeierstrassFuncField W₀ :=
    (W₀.toAffine.baseChange (WeierstrassFuncField W₀)).addY genX (genX ^ q) genY
      ((W₀.toAffine.baseChange (WeierstrassFuncField W₀)).slope genX (genX ^ q) genY (genY ^ q))
  obtain ⟨hN_sum, hPsum_eq⟩ : ∃ hN_sum, P_gen + P_frob = Point.some x_sum y_sum hN_sum :=
    ⟨_, by dsimp [P_gen]; rw [hPfrob_def]; exact hAdd_sum⟩
  have hx_sum_v : x_sum.v = 0 := by
    have hAnti_sum : IsAntiInvPoint (P_gen + P_frob) := isAntiInvPoint_add hAnti_gen hAnti_frob
    rw [hPsum_eq] at hAnti_sum
    exact x_v_eq_zero_of_isAntiInvPoint hAnti_sum
  have hNP_func : WeierstrassPolyRing.toFuncField N_P =
      WeierstrassFuncField.ofRatFunc (algebraMap F[X] (RatFunc F) (dX_poly ^ 2)) * x_sum := by
    have hdX_K : genX - genX ^ q =
        -WeierstrassFuncField.ofRatFunc (algebraMap F[X] (RatFunc F) dX_poly) := by
      apply WeierstrassFuncField.ext
      · simp only [WeierstrassFuncField.sub_u, WeierstrassFuncField.neg_u, hgenX_pow.1,
          WeierstrassFuncField.ofRatFunc, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
          genX, dX_poly, map_sub]
        dsimp
        ring
      · rw [WeierstrassFuncField.sub_v, hgenX_pow.2]
        simp [WeierstrassFuncField.ofRatFunc, genX]
    have hdX_K_ne : genX - genX ^ q ≠ 0 := sub_ne_zero.mpr hx_ne
    have hslope :
        (W₀.toAffine.baseChange (WeierstrassFuncField W₀)).slope genX (genX ^ q) genY (genY ^ q) =
        (genY - genY ^ q) / (genX - genX ^ q) :=
      (W₀.toAffine.baseChange (WeierstrassFuncField W₀)).slope_of_X_ne hx_ne
    have htoY : WeierstrassPolyRing.toFuncField polyY = genY := by
      apply WeierstrassFuncField.ext <;> simp [WeierstrassPolyRing.toFuncField, polyY, genY]
    have hofPoly : ∀ p : F[X],
        WeierstrassPolyRing.toFuncField (WeierstrassPolyRing.ofPoly (W₀ := W₀) p) =
        WeierstrassFuncField.ofRatFunc (W₀ := W₀) (algebraMap F[X] (RatFunc F) p) := by
      intro p; apply WeierstrassFuncField.ext <;>
        simp [WeierstrassPolyRing.toFuncField, WeierstrassPolyRing.ofPoly,
          WeierstrassFuncField.ofRatFunc]
    have hCX : WeierstrassFuncField.ofRatFunc
        (algebraMap F[X] (RatFunc F) (C W₀.a₂ + Polynomial.X + Polynomial.X ^ q)) =
        (W₀.toAffine.baseChange (WeierstrassFuncField W₀)).a₂ + genX + genX ^ q := by
      change WeierstrassFuncField.ofRatFunc
        (algebraMap F[X] (RatFunc F) (C W₀.a₂ + Polynomial.X + Polynomial.X ^ q)) =
        algebraMap F (WeierstrassFuncField W₀) W₀.a₂ + genX + genX ^ q
      apply WeierstrassFuncField.ext
      · simp only [WeierstrassFuncField.ofRatFunc, RingHom.coe_mk, MonoidHom.coe_mk,
          OneHom.coe_mk, WeierstrassFuncField.add_u, WeierstrassFuncField.algebraMap_F_apply,
          hgenX_pow.1, genX, map_add, hC_map]
      · rw [WeierstrassFuncField.add_v, WeierstrassFuncField.add_v, hgenX_pow.2]
        simp [WeierstrassFuncField.ofRatFunc, genX]
    have hCa1 : WeierstrassFuncField.ofRatFunc
        (algebraMap F[X] (RatFunc F) (C W₀.a₁ * dX_poly)) =
        (W₀.toAffine.baseChange (WeierstrassFuncField W₀)).a₁ *
          WeierstrassFuncField.ofRatFunc (algebraMap F[X] (RatFunc F) dX_poly) := by
      change WeierstrassFuncField.ofRatFunc
        (algebraMap F[X] (RatFunc F) (C W₀.a₁ * dX_poly)) =
        algebraMap F (WeierstrassFuncField W₀) W₀.a₁ *
          WeierstrassFuncField.ofRatFunc (algebraMap F[X] (RatFunc F) dX_poly)
      apply WeierstrassFuncField.ext
      · simp [WeierstrassFuncField.ofRatFunc]
      · simp [WeierstrassFuncField.ofRatFunc]
    dsimp [N_P, x_sum]
    rw [hslope, map_sub, map_add, map_pow, map_mul, map_sub, map_pow, htoY,
      hofPoly, hofPoly, hCa1]
    simp only [map_mul, map_pow, hCX]
    have hdX_rf_ne : WeierstrassFuncField.ofRatFunc (W₀ := W₀)
        (algebraMap F[X] (RatFunc F) dX_poly) ≠ 0 := by
      intro h0; apply hdX_K_ne; rw [hdX_K, h0, neg_zero]
    rw [hdX_K]
    field_simp [hdX_rf_ne]
    ring
  have hNP_v : N_P.v = 0 := by
    have hv := congrArg WeierstrassFuncField.v hNP_func
    change algebraMap F[X] (RatFunc F) N_P.v =
      algebraMap F[X] (RatFunc F) (dX_poly ^ 2) * x_sum.v + 0 * x_sum.u -
        0 * x_sum.v * weierstrassRatA W₀ at hv
    simp only [hx_sum_v, mul_zero, zero_mul, add_zero, sub_zero] at hv
    rw [← map_zero (algebraMap F[X] (RatFunc F))] at hv
    exact RatFunc.algebraMap_injective F hv
  have hx_sum_u : x_sum.u =
      algebraMap F[X] (RatFunc F) N_P.u / algebraMap F[X] (RatFunc F) (dX_poly ^ 2) := by
    have hu := congrArg WeierstrassFuncField.u hNP_func
    change algebraMap F[X] (RatFunc F) N_P.u =
      algebraMap F[X] (RatFunc F) (dX_poly ^ 2) * x_sum.u +
        0 * x_sum.v * weierstrassRatB W₀ at hu
    rw [zero_mul, zero_mul, add_zero] at hu
    have hd2_ne : algebraMap F[X] (RatFunc F) (dX_poly ^ 2) ≠ 0 :=
      RatFunc.algebraMap_ne_zero (pow_ne_zero 2 hdX_ne)
    exact (eq_div_iff hd2_ne).mpr (by linear_combination hu.symm)
  -- Establish `N_P.u.natDegree = 2 * q + 1`.
  have hNP_u_deg : N_P.u.natDegree = 2 * q + 1 := by
    let u_q : F[X] := (polyY ^ q).u
    let v_q : F[X] := (polyY ^ q).v
    have hYq_eta : polyY ^ q = ⟨u_q, v_q⟩ := rfl
    have hY_rel : polyY ^ 2 + WeierstrassPolyRing.ofPoly (weierstrassPolyA W₀) * polyY =
        WeierstrassPolyRing.ofPoly (weierstrassPolyB W₀) := by
      apply WeierstrassPolyRing.ext <;> simp [polyY, WeierstrassPolyRing.ofPoly, sq]
    let frobR := FiniteField.frobeniusAlgHom F (WeierstrassPolyRing W₀)
    have hYq_rel := congrArg frobR hY_rel
    rw [map_add, map_mul] at hYq_rel
    change (polyY ^ 2) ^ q +
        (WeierstrassPolyRing.ofPoly (weierstrassPolyA W₀)) ^ q * (polyY ^ q) =
      (WeierstrassPolyRing.ofPoly (weierstrassPolyB W₀)) ^ q at hYq_rel
    have hpow_comm : (polyY ^ 2) ^ q = (polyY ^ q) ^ 2 := by ring
    let frobP := FiniteField.frobeniusAlgHom F F[X]
    have hC_pow : ∀ c : F, (C c : F[X]) ^ q = C c := fun c ↦ by
      rw [← Polynomial.algebraMap_eq]
      exact frobP.commutes c
    have hA_pow : (weierstrassPolyA W₀) ^ q = C W₀.a₁ * Polynomial.X ^ q + C W₀.a₃ := by
      change frobP (weierstrassPolyA W₀) = _
      unfold weierstrassPolyA
      rw [map_add, map_mul]
      change (C W₀.a₁) ^ q * Polynomial.X ^ q + (C W₀.a₃) ^ q = _
      rw [hC_pow, hC_pow]
    have hB_pow : (weierstrassPolyB W₀) ^ q =
        Polynomial.X ^ (3 * q) + C W₀.a₂ * Polynomial.X ^ (2 * q) +
          C W₀.a₄ * Polynomial.X ^ q + C W₀.a₆ := by
      change frobP (weierstrassPolyB W₀) = _
      unfold weierstrassPolyB
      rw [map_add, map_add, map_add, map_mul, map_mul]
      change (Polynomial.X ^ 3) ^ q + (C W₀.a₂) ^ q * (Polynomial.X ^ 2) ^ q +
          (C W₀.a₄) ^ q * Polynomial.X ^ q + (C W₀.a₆) ^ q = _
      rw [hC_pow, hC_pow, hC_pow, ← pow_mul, ← pow_mul]
    rw [hpow_comm, ← map_pow, ← map_pow, hA_pow, hB_pow] at hYq_rel
    have hYq2_eq : (polyY ^ q) ^ 2 =
        WeierstrassPolyRing.ofPoly (Polynomial.X ^ (3 * q) + C W₀.a₂ * Polynomial.X ^ (2 * q) +
          C W₀.a₄ * Polynomial.X ^ q + C W₀.a₆) -
        WeierstrassPolyRing.ofPoly (C W₀.a₁ * Polynomial.X ^ q + C W₀.a₃) * (polyY ^ q) :=
      eq_sub_of_add_eq hYq_rel
    have hY2_eq : polyY ^ 2 =
        WeierstrassPolyRing.ofPoly (weierstrassPolyB W₀) -
        WeierstrassPolyRing.ofPoly (weierstrassPolyA W₀) * polyY :=
      eq_sub_of_add_eq hY_rel
    have hNP_expand : N_P = (polyY ^ q) ^ 2 - 2 * (polyY ^ q * polyY) + polyY ^ 2 +
        WeierstrassPolyRing.ofPoly (C W₀.a₁ * dX_poly) * (polyY ^ q - polyY) -
        WeierstrassPolyRing.ofPoly ((C W₀.a₂ + Polynomial.X + Polynomial.X ^ q) * dX_poly ^ 2) := by
      dsimp [N_P]; ring
    have hNP_u_formula : N_P.u = Polynomial.X ^ (2 * q + 1) +
        (Polynomial.X ^ (q + 2) + C (2 * W₀.a₂) * Polynomial.X ^ (q + 1) +
          C W₀.a₄ * (Polynomial.X ^ q + Polynomial.X) + C (2 * W₀.a₆) -
          u_q * weierstrassPolyA W₀ - C 2 * v_q * weierstrassPolyB W₀) := by
      have hu := congrArg WeierstrassPolyRing.u hNP_expand
      rw [hYq2_eq, hY2_eq, hYq_eta] at hu
      have h2_ring : (2 : WeierstrassPolyRing W₀) = WeierstrassPolyRing.ofPoly (C 2) :=
        (map_ofNat (algebraMap F (WeierstrassPolyRing W₀)) 2).symm
      rw [h2_ring] at hu
      dsimp [WeierstrassPolyRing.ofPoly, polyY, dX_poly, weierstrassPolyA, weierstrassPolyB]
        at hu ⊢
      rw [hu]
      have hp3 : (Polynomial.X : F[X]) ^ (3 * q) =
          Polynomial.X ^ q * Polynomial.X ^ q * Polynomial.X ^ q := by
        rw [show 3 * q = q + q + q by omega, pow_add, pow_add]
      have hp2 : (Polynomial.X : F[X]) ^ (2 * q) = Polynomial.X ^ q * Polynomial.X ^ q := by
        rw [show 2 * q = q + q by omega, pow_add]
      have hp21 : (Polynomial.X : F[X]) ^ (2 * q + 1) =
          Polynomial.X ^ q * Polynomial.X ^ q * Polynomial.X := by
        rw [show 2 * q + 1 = q + q + 1 by omega, pow_add, pow_add, pow_one]
      have hp12 : (Polynomial.X : F[X]) ^ (q + 2) = Polynomial.X ^ q * Polynomial.X ^ 2 :=
        pow_add _ q 2
      have hp11 : (Polynomial.X : F[X]) ^ (q + 1) = Polynomial.X ^ q * Polynomial.X := by
        rw [pow_add, pow_one]
      rw [hp3, hp2, hp21, hp12, hp11]
      simp only [Polynomial.C_mul, Polynomial.C_ofNat]
      ring
    -- Bound degrees of `u_q` and `v_q` via `funcNorm (genY ^ q) = (-ratB) ^ q`.
    have hnorm_Yq : WeierstrassFuncField.funcNorm (genY ^ q) =
        (-weierstrassRatB W₀) ^ q := by
      have hnorm_pow : ∀ k : ℕ, WeierstrassFuncField.funcNorm (genY ^ k) =
          (WeierstrassFuncField.funcNorm genY) ^ k := by
        intro k
        induction k with
        | zero => simp [WeierstrassFuncField.funcNorm]
        | succ m ih => rw [pow_succ, WeierstrassFuncField.funcNorm_mul, ih, pow_succ]
      rw [hnorm_pow q]
      congr 1
      simp [WeierstrassFuncField.funcNorm, genY]
    have hratB_pow_deg : ∀ k : ℕ, ((-weierstrassRatB W₀) ^ k).intDegree = 3 * (k : ℤ) ∧
        (-weierstrassRatB W₀) ^ k ≠ 0 := by
      intro k
      have hmB_ne : -weierstrassRatB W₀ ≠ 0 := neg_ne_zero.mpr (weierstrassRatB_ne_zero W₀)
      refine ⟨?_, pow_ne_zero k hmB_ne⟩
      induction k with
      | zero => simp [RatFunc.intDegree_one]
      | succ m ih =>
        rw [pow_succ, RatFunc.intDegree_mul (pow_ne_zero m hmB_ne) hmB_ne, ih,
          RatFunc.intDegree_neg, intDegree_weierstrassRatB]
        push_cast; ring
    have hgenYq_ne : genY ^ q ≠ 0 := by
      intro h0
      have := hnorm_Yq
      rw [h0] at this
      have hz0 : WeierstrassFuncField.funcNorm (0 : WeierstrassFuncField W₀) = 0 := by
        simp [WeierstrassFuncField.funcNorm]
      exact (hratB_pow_deg q).2 (this.symm.trans hz0)
    have hgenYq_eq : genY ^ q = WeierstrassPolyRing.toFuncField (polyY ^ q) := by
      rw [map_pow]
      congr 1
      ext <;> simp [WeierstrassPolyRing.toFuncField, polyY, genY]
    obtain ⟨_, hdeg_u, hdeg_v⟩ := WeierstrassFuncField.funcNorm_ne_zero_and_intDegree hgenYq_ne
    rw [hnorm_Yq, (hratB_pow_deg q).1] at hdeg_u hdeg_v
    have hu_q_bound : (u_q * weierstrassPolyA W₀).natDegree < 2 * q + 1 := by
      by_cases hu0 : u_q = 0
      · rw [hu0, zero_mul, Polynomial.natDegree_zero]; omega
      · have hgu : (genY ^ q).u = algebraMap F[X] (RatFunc F) u_q := by
          rw [hgenYq_eq]; rfl
        have hgu_ne : (genY ^ q).u ≠ 0 := hgu ▸ RatFunc.algebraMap_ne_zero hu0
        have h2u := hdeg_u hgu_ne
        rw [hgu, RatFunc.intDegree_polynomial] at h2u
        have h2u_nat : 2 * u_q.natDegree ≤ 3 * q := by exact_mod_cast h2u
        have hA_le := natDegree_weierstrassPolyA_le W₀
        have hmul_le := Polynomial.natDegree_mul_le (p := u_q) (q := weierstrassPolyA W₀)
        omega
    have hv_q_bound : (C 2 * v_q * weierstrassPolyB W₀).natDegree < 2 * q + 1 := by
      by_cases hv0 : v_q = 0
      · simp [hv0]
      · have hgv : (genY ^ q).v = algebraMap F[X] (RatFunc F) v_q := by
          rw [hgenYq_eq]; rfl
        have hgv_ne : (genY ^ q).v ≠ 0 := hgv ▸ RatFunc.algebraMap_ne_zero hv0
        have h2v := hdeg_v hgv_ne
        rw [hgv, RatFunc.intDegree_polynomial] at h2v
        have h2v_nat : 2 * v_q.natDegree + 3 ≤ 3 * q := by exact_mod_cast h2v
        have hB_deg := natDegree_weierstrassPolyB W₀
        have hC2_le : (C (2 : F) * v_q).natDegree ≤ v_q.natDegree :=
          Polynomial.natDegree_C_mul_le _ _
        have hmul_le := Polynomial.natDegree_mul_le (p := C (2 : F) * v_q) (q := weierstrassPolyB W₀)
        omega
    have hrest_lt : (Polynomial.X ^ (q + 2) + C (2 * W₀.a₂) * Polynomial.X ^ (q + 1) +
        C W₀.a₄ * (Polynomial.X ^ q + Polynomial.X) + C (2 * W₀.a₆) -
        u_q * weierstrassPolyA W₀ - C 2 * v_q * weierstrassPolyB W₀).natDegree < 2 * q + 1 := by
      have hsub_lt : ∀ {p₁ p₂ : F[X]}, p₁.natDegree < 2 * q + 1 → p₂.natDegree < 2 * q + 1 →
          (p₁ - p₂).natDegree < 2 * q + 1 :=
        fun h1 h2 ↦ (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt h1 h2)
      have hadd_lt : ∀ {p₁ p₂ : F[X]}, p₁.natDegree < 2 * q + 1 → p₂.natDegree < 2 * q + 1 →
          (p₁ + p₂).natDegree < 2 * q + 1 :=
        fun h1 h2 ↦ (Polynomial.natDegree_add_le _ _).trans_lt (max_lt h1 h2)
      refine hsub_lt (hsub_lt (hadd_lt (hadd_lt (hadd_lt ?_ ?_) ?_) ?_) hu_q_bound) hv_q_bound
      · rw [Polynomial.natDegree_X_pow]; omega
      · have h := Polynomial.natDegree_C_mul_le (2 * W₀.a₂) (Polynomial.X ^ (q + 1))
        rw [Polynomial.natDegree_X_pow] at h; omega
      · refine (Polynomial.natDegree_C_mul_le W₀.a₄ (Polynomial.X ^ q + Polynomial.X)).trans_lt ?_
        have h' : (Polynomial.X ^ q + Polynomial.X : F[X]).natDegree ≤ q := by
          refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
          · exact (Polynomial.natDegree_X_pow q).le
          · rw [Polynomial.natDegree_X]; omega
        omega
      · rw [Polynomial.natDegree_C]; omega
    rw [hNP_u_formula, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow (2 * q + 1)
    · rwa [Polynomial.natDegree_X_pow]
  -- Count multiplicity `e α ∈ {0, 1, 2}` of `(X - C α)` in `N_P.u` for every `α : F`.
  let multAt : F → ℕ := fun α ↦
    if (Polynomial.X - C α) ^ 2 ∣ N_P.u then 2
    else if (Polynomial.X - C α) ∣ N_P.u then 1
    else 0
  have hmult_eq_fiber : ∀ α : F,
      multAt α = (Finset.univ.filter fun y : F ↦ W₀.toAffine.Equation α y).card := by
    intro α
    let S_α := Finset.univ.filter fun y : F ↦ W₀.toAffine.Equation α y
    change multAt α = S_α.card
    let T : F[X] := Polynomial.X - C α
    by_cases hS_empty : S_α = ∅
    · -- Case 0: zero points in `W₀(F)` above `α` -> `FiberSpecRing W₀ α` is a domain and `e α = 0`.
      rw [hS_empty, Finset.card_empty]
      have hno : ∀ y : F, ¬ W₀.toAffine.Equation α y := by
        intro y hy
        have hmem : y ∈ S_α := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩
        rw [hS_empty] at hmem
        exact Finset.notMem_empty y hmem
      have _ : IsDomain (FiberSpecRing W₀ α) := FiberSpecRing.isDomain_of_no_point hno
      let y_sp : FiberSpecRing W₀ α := ⟨0, 1⟩
      have hprod_sp : y_sp ^ q - y_sp = ∏ c : F, (y_sp - FiberSpecRing.ofF c) := by
        have hmap := congrArg (Polynomial.eval₂ FiberSpecRing.ofF y_sp)
          (X_pow_card_sub_X_eq_prod (F := F))
        simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_X] at hmap
        have hrhs : Polynomial.eval₂ (FiberSpecRing.ofF (W₀ := W₀) (α := α)) y_sp
            (∏ c : F, (Polynomial.X - C c)) = ∏ c : F, (y_sp - FiberSpecRing.ofF c) := by
          have hhom : Polynomial.eval₂ (FiberSpecRing.ofF (W₀ := W₀) (α := α)) y_sp =
              Polynomial.eval₂RingHom FiberSpecRing.ofF y_sp := rfl
          rw [hhom, map_prod]
          refine Finset.prod_congr rfl fun c _ ↦ ?_
          simp
        exact hmap.trans hrhs
      have hy_sp_ne : y_sp ^ q - y_sp ≠ 0 := by
        rw [hprod_sp]
        refine Finset.prod_ne_zero_iff.mpr fun c _ h0 ↦ ?_
        have hv := congrArg FiberSpecRing.v₀ h0
        dsimp [y_sp, FiberSpecRing.ofF] at hv
        rw [sub_zero] at hv
        exact one_ne_zero hv
      have hsq_ne : (y_sp ^ q - y_sp) ^ 2 ≠ 0 := pow_ne_zero 2 hy_sp_ne
      have hdX_eval : dX_poly.eval α = 0 := by
        dsimp [dX_poly]
        rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
          FiniteField.pow_card, sub_self]
      have hev_NP : FiberSpecRing.evalFromPolyRing (α := α) N_P = (y_sp ^ q - y_sp) ^ 2 := by
        dsimp [N_P]
        rw [map_sub, map_add, map_pow, map_sub, map_pow, map_mul]
        have hy_ev : FiberSpecRing.evalFromPolyRing (α := α) polyY = y_sp := by
          apply FiberSpecRing.ext <;> simp [FiberSpecRing.evalFromPolyRing, polyY, y_sp]
        have h0_1 : FiberSpecRing.evalFromPolyRing (W₀ := W₀) (α := α)
            (WeierstrassPolyRing.ofPoly (C W₀.a₁ * dX_poly)) = 0 := by
          apply FiberSpecRing.ext <;>
            simp [FiberSpecRing.evalFromPolyRing, WeierstrassPolyRing.ofPoly, hdX_eval]
        have h0_2 : FiberSpecRing.evalFromPolyRing (W₀ := W₀) (α := α)
            (WeierstrassPolyRing.ofPoly
              ((C W₀.a₂ + Polynomial.X + Polynomial.X ^ q) * dX_poly ^ 2)) = 0 := by
          apply FiberSpecRing.ext <;>
            simp [FiberSpecRing.evalFromPolyRing, WeierstrassPolyRing.ofPoly, hdX_eval]
        rw [hy_ev, h0_1, h0_2, zero_mul, add_zero, sub_zero]
      have hNP_eval_ne : N_P.u.eval α ≠ 0 := by
        intro h0
        apply hsq_ne
        rw [← hev_NP]
        apply FiberSpecRing.ext
        · exact h0
        · change N_P.v.eval α = 0; simp [hNP_v]
      have hndvd1 : ¬ (T ∣ N_P.u) := by
        rw [Polynomial.dvd_iff_isRoot]
        exact hNP_eval_ne
      have hndvd2 : ¬ (T ^ 2 ∣ N_P.u) := fun h2 ↦ hndvd1 (dvd_trans (dvd_pow_self T (by decide)) h2)
      dsimp [multAt, T] at hndvd1 hndvd2 ⊢
      simp [hndvd1, hndvd2]
    · -- Nonempty fiber: `S_α = {β₁, -A(α) - β₁}`.
      obtain ⟨β₁, hβ₁_mem⟩ := Finset.nonempty_iff_ne_empty.mpr hS_empty
      have hEq_β₁ : W₀.toAffine.Equation α β₁ := (Finset.mem_filter.mp hβ₁_mem).2
      let A_α : F := (weierstrassPolyA W₀).eval α
      let B_α : F := (weierstrassPolyB W₀).eval α
      have hA_α_def : A_α = W₀.a₁ * α + W₀.a₃ := by simp [A_α, weierstrassPolyA]
      have hB_α_def : B_α = α ^ 3 + W₀.a₂ * α ^ 2 + W₀.a₄ * α + W₀.a₆ := by
        simp [B_α, weierstrassPolyB]
      have hβ₁_quad : β₁ ^ 2 + A_α * β₁ = B_α := by
        have h : β₁ ^ 2 + W₀.a₁ * α * β₁ + W₀.a₃ * β₁ =
            α ^ 3 + W₀.a₂ * α ^ 2 + W₀.a₄ * α + W₀.a₆ :=
          (W₀.toAffine.equation_iff α β₁).mp hEq_β₁
        rw [hA_α_def, hB_α_def]
        linear_combination h
      let β₂ : F := -A_α - β₁
      have hS_eq_pair : S_α = {β₁, β₂} := by
        ext y
        simp only [S_α, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton, WeierstrassCurve.Affine.equation_iff]
        have hfactor : (y ^ 2 + W₀.a₁ * α * y + W₀.a₃ * y) -
            (α ^ 3 + W₀.a₂ * α ^ 2 + W₀.a₄ * α + W₀.a₆) = (y - β₁) * (y - β₂) := by
          dsimp [β₂]
          rw [← hB_α_def, ← hβ₁_quad, hA_α_def]
          ring
        change y ^ 2 + W₀.a₁ * α * y + W₀.a₃ * y =
          α ^ 3 + W₀.a₂ * α ^ 2 + W₀.a₄ * α + W₀.a₆ ↔ y = β₁ ∨ y = β₂
        rw [← sub_eq_zero, hfactor, mul_eq_zero, sub_eq_zero, sub_eq_zero]
      by_cases hsep : 2 * β₁ + A_α ≠ 0
      · -- Case 2: two distinct roots `β₁ ≠ β₂` -> linear Hensel lift gives `T ^ 2 ∣ N_P.u`.
        have hβ_ne : β₁ ≠ β₂ := by
          intro hEq
          apply hsep
          dsimp [β₂] at hEq
          linear_combination hEq
        rw [hS_eq_pair, Finset.card_pair hβ_ne]
        let γ₁ : F := 3 * α ^ 2 + 2 * W₀.a₂ * α + W₀.a₄ - W₀.a₁ * β₁
        let c₁ : F := γ₁ / (2 * β₁ + A_α)
        have hc₁_mul : c₁ * (2 * β₁ + A_α) = γ₁ := div_mul_cancel₀ _ hsep
        let L : F[X] := C β₁ + C c₁ * T
        have hT2_quad : T ^ 2 ∣ (weierstrassPolyB W₀ - weierstrassPolyA W₀ * L - L ^ 2) := by
          refine ⟨T + C (3 * α + W₀.a₂ - W₀.a₁ * c₁ - c₁ ^ 2), ?_⟩
          have hX_eq : (Polynomial.X : F[X]) = T + C α := by dsimp [T]; ring
          have hB_T : weierstrassPolyB W₀ =
              C B_α + C (3 * α ^ 2 + 2 * W₀.a₂ * α + W₀.a₄) * T +
                T ^ 2 * (T + C (3 * α + W₀.a₂)) := by
            unfold weierstrassPolyB
            rw [hX_eq, hB_α_def]
            simp only [Polynomial.C_add, Polynomial.C_mul, Polynomial.C_pow, Polynomial.C_ofNat]
            ring
          have hA_T : weierstrassPolyA W₀ = C A_α + C W₀.a₁ * T := by
            unfold weierstrassPolyA
            rw [hX_eq, hA_α_def]
            simp only [Polynomial.C_add, Polynomial.C_mul]
            ring
          have hconst0 : B_α - A_α * β₁ - β₁ ^ 2 = 0 := by linear_combination -hβ₁_quad
          have hlin0 : (3 * α ^ 2 + 2 * W₀.a₂ * α + W₀.a₄) -
              (A_α * c₁ + W₀.a₁ * β₁ + 2 * β₁ * c₁) = 0 := by
            dsimp [γ₁] at hc₁_mul
            linear_combination -hc₁_mul
          have hC0 : C (B_α - A_α * β₁ - β₁ ^ 2) = (0 : F[X]) := by rw [hconst0, Polynomial.C_0]
          have hC1 : C ((3 * α ^ 2 + 2 * W₀.a₂ * α + W₀.a₄) -
              (A_α * c₁ + W₀.a₁ * β₁ + 2 * β₁ * c₁)) = (0 : F[X]) := by rw [hlin0, Polynomial.C_0]
          calc weierstrassPolyB W₀ - weierstrassPolyA W₀ * L - L ^ 2
              = C (B_α - A_α * β₁ - β₁ ^ 2) +
                  C ((3 * α ^ 2 + 2 * W₀.a₂ * α + W₀.a₄) -
                    (A_α * c₁ + W₀.a₁ * β₁ + 2 * β₁ * c₁)) * T +
                  T ^ 2 * (T + C (3 * α + W₀.a₂ - W₀.a₁ * c₁ - c₁ ^ 2)) := by
                rw [hB_T, hA_T]
                dsimp [L]
                simp only [Polynomial.C_add, Polynomial.C_sub, Polynomial.C_mul,
                  Polynomial.C_pow, Polynomial.C_ofNat]
                ring
            _ = T ^ 2 * (T + C (3 * α + W₀.a₂ - W₀.a₁ * c₁ - c₁ ^ 2)) := by
                rw [hC0, hC1, zero_mul, zero_add, zero_add]
        let φL : WeierstrassPolyRing W₀ → F[X] := fun z ↦ z.u + z.v * L
        have hφL_add : ∀ z₁ z₂, φL (z₁ + z₂) = φL z₁ + φL z₂ := by
          intro z₁ z₂; dsimp [φL]; ring
        have hφL_sub : ∀ z₁ z₂, φL (z₁ - z₂) = φL z₁ - φL z₂ := by
          intro z₁ z₂; dsimp [φL]; ring
        have hφL_mul_mod : ∀ z₁ z₂, T ^ 2 ∣ (φL (z₁ * z₂) - φL z₁ * φL z₂) := by
          intro z₁ z₂
          have hdiff : φL (z₁ * z₂) - φL z₁ * φL z₂ =
              z₁.v * z₂.v * (weierstrassPolyB W₀ - weierstrassPolyA W₀ * L - L ^ 2) := by
            dsimp [φL]; ring
          rw [hdiff]
          exact dvd_mul_of_dvd_right hT2_quad _
        have hφL_pow_mod : ∀ (z : WeierstrassPolyRing W₀) (k : ℕ),
            T ^ 2 ∣ (φL (z ^ k) - (φL z) ^ k) := by
          intro z k
          induction k with
          | zero => dsimp [φL]; simp
          | succ m ih =>
            have hsplit : φL (z ^ (m + 1)) - (φL z) ^ (m + 1) =
                (φL (z ^ m * z) - φL (z ^ m) * φL z) + (φL (z ^ m) - (φL z) ^ m) * φL z := by
              simp only [pow_succ]; ring
            rw [hsplit]
            exact dvd_add (hφL_mul_mod (z ^ m) z) (dvd_mul_of_dvd_left ih _)
        have hL_pow_sub : T ∣ (L ^ q - L) := by
          let frobP := FiniteField.frobeniusAlgHom F F[X]
          have hLq : L ^ q = C β₁ + C c₁ * T ^ q := by
            change frobP (C β₁ + C c₁ * T) = _
            rw [map_add, map_mul, ← Polynomial.algebraMap_eq, frobP.commutes β₁, frobP.commutes c₁]
            rfl
          rw [hLq]
          dsimp [L]
          have hdiff : (C β₁ + C c₁ * T ^ q) - (C β₁ + C c₁ * T) =
              T * (C c₁ * (T ^ (q - 1) - 1)) := by
            have hTq : T ^ q = T * T ^ (q - 1) := by
              rcases q with _ | m
              · omega
              · simp [pow_succ']
            rw [hTq]; ring
          rw [hdiff]
          exact dvd_mul_right T _
        have hT_φL_dY : T ∣ φL (polyY ^ q - polyY) := by
          have h1 : T ^ 2 ∣ (φL (polyY ^ q - polyY) - (L ^ q - L)) := by
            rw [hφL_sub]
            have hY : φL polyY = L := by dsimp [φL, polyY]; ring
            simpa [hY] using hφL_pow_mod polyY q
          have hT_1 : T ∣ (φL (polyY ^ q - polyY) - (L ^ q - L)) :=
            dvd_trans (dvd_pow_self T (by decide)) h1
          have hsum := dvd_add hT_1 hL_pow_sub
          simpa using hsum
        have hT2_sq : T ^ 2 ∣ φL ((polyY ^ q - polyY) ^ 2) := by
          have h1 := hφL_pow_mod (polyY ^ q - polyY) 2
          have h2 : T ^ 2 ∣ (φL (polyY ^ q - polyY)) ^ 2 := pow_dvd_pow_of_dvd hT_φL_dY 2
          simpa using dvd_add h1 h2
        have hT_dX : T ∣ dX_poly := by
          rw [Polynomial.dvd_iff_isRoot]
          dsimp [dX_poly]
          rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
            FiniteField.pow_card, sub_self]
        have hT2_mid : T ^ 2 ∣
            φL (WeierstrassPolyRing.ofPoly (C W₀.a₁ * dX_poly) * (polyY ^ q - polyY)) := by
          have h1 := hφL_mul_mod (WeierstrassPolyRing.ofPoly (C W₀.a₁ * dX_poly))
            (polyY ^ q - polyY)
          have h2 : T ^ 2 ∣
              φL (WeierstrassPolyRing.ofPoly (C W₀.a₁ * dX_poly)) * φL (polyY ^ q - polyY) := by
            have hof : φL (WeierstrassPolyRing.ofPoly (C W₀.a₁ * dX_poly)) = C W₀.a₁ * dX_poly := by
              dsimp [φL, WeierstrassPolyRing.ofPoly]; ring
            rw [hof, mul_assoc, sq]
            exact dvd_mul_of_dvd_right (mul_dvd_mul hT_dX hT_φL_dY) _
          simpa using dvd_add h1 h2
        have hT2_last : T ^ 2 ∣
            φL (WeierstrassPolyRing.ofPoly
              ((C W₀.a₂ + Polynomial.X + Polynomial.X ^ q) * dX_poly ^ 2)) := by
          dsimp [φL, WeierstrassPolyRing.ofPoly]
          rw [zero_mul, add_zero]
          exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hT_dX 2) _
        have hT2_NP : T ^ 2 ∣ N_P.u := by
          have hφNP : φL N_P = N_P.u := by dsimp [φL]; rw [hNP_v, zero_mul, add_zero]
          rw [← hφNP]
          dsimp [N_P]
          rw [hφL_sub, hφL_add]
          exact dvd_sub (dvd_add hT2_sq hT2_mid) hT2_last
        dsimp [multAt, T] at hT2_NP ⊢
        simp [hT2_NP]
      · -- Case 1: unique root `β₁ = β₂` (`2 * β₁ + A_α = 0`) -> `N_P.u ≡ γ₁ T (mod T²)`, `γ₁ ≠ 0`.
        have h2β : 2 * β₁ + A_α = 0 := not_ne_iff.mp hsep
        have hβ_eq : β₂ = β₁ := by
          dsimp [β₂]
          linear_combination -h2β
        rw [hS_eq_pair, hβ_eq, Finset.pair_eq_singleton, Finset.card_singleton]
        let γ₁ : F := 3 * α ^ 2 + 2 * W₀.a₂ * α + W₀.a₄ - W₀.a₁ * β₁
        have hγ₁_ne : γ₁ ≠ 0 := by
          have hNonsing_α : W₀.toAffine.Nonsingular α β₁ :=
            W₀.toAffine.equation_iff_nonsingular.mp hEq_β₁
          rcases (W₀.toAffine.nonsingular_iff' α β₁).mp hNonsing_α with ⟨_, hdx | hdy⟩
          · intro h0
            apply hdx
            dsimp [γ₁] at h0 ⊢
            linear_combination -h0
          · exfalso
            apply hdy
            dsimp at hdy ⊢
            rw [hA_α_def] at h2β
            linear_combination h2β
        let Y₁ : WeierstrassPolyRing W₀ := polyY - WeierstrassPolyRing.ofPoly (C β₁)
        let T_P : WeierstrassPolyRing W₀ := WeierstrassPolyRing.ofPoly T
        have hY₁_quad : Y₁ ^ 2 + WeierstrassPolyRing.ofPoly (C W₀.a₁ * T) * Y₁ =
            WeierstrassPolyRing.ofPoly (C γ₁ * T + (C (3 * α + W₀.a₂) + T) * T ^ 2) := by
          have hX_eq : (Polynomial.X : F[X]) = T + C α := by dsimp [T]; ring
          have hβB : β₁ ^ 2 + B_α = 0 := by
            linear_combination -hβ₁_quad + β₁ * h2β
          have hC_βB : C (β₁ ^ 2 + B_α) = (0 : F[X]) := by rw [hβB, Polynomial.C_0]
          have hC_2β : C (2 * β₁ + A_α) = (0 : F[X]) := by rw [h2β, Polynomial.C_0]
          apply WeierstrassPolyRing.ext
          · rw [sq]
            dsimp [Y₁, polyY, WeierstrassPolyRing.ofPoly, weierstrassPolyB]
            rw [hX_eq]
            refine Eq.trans
              (b := C (β₁ ^ 2 + B_α) + (C γ₁ * T + (C (3 * α + W₀.a₂) + T) * T ^ 2)) ?_
              (by rw [hC_βB, zero_add])
            dsimp [γ₁]
            rw [hB_α_def]
            simp only [Polynomial.C_add, Polynomial.C_sub, Polynomial.C_mul,
              Polynomial.C_pow, Polynomial.C_ofNat]
            ring
          · rw [sq]
            dsimp [Y₁, polyY, WeierstrassPolyRing.ofPoly, weierstrassPolyA]
            rw [hX_eq]
            refine Eq.trans (b := -C (2 * β₁ + A_α)) ?_ (by rw [hC_2β, neg_zero])
            rw [hA_α_def]
            simp only [Polynomial.C_add, Polynomial.C_mul, Polynomial.C_ofNat]
            ring
        have hTP_dvd_Y1_sq : T_P ∣ Y₁ ^ 2 := by
          have hY1_eq : Y₁ ^ 2 = T_P *
              (WeierstrassPolyRing.ofPoly (C γ₁ + (C (3 * α + W₀.a₂) + T) * T) -
                WeierstrassPolyRing.ofPoly (C W₀.a₁) * Y₁) := by
            have h := eq_sub_of_add_eq hY₁_quad
            rw [h]
            dsimp [T_P]
            have h1 : WeierstrassPolyRing.ofPoly (W₀ := W₀)
                (C γ₁ * T + (C (3 * α + W₀.a₂) + T) * T ^ 2) =
                WeierstrassPolyRing.ofPoly T *
                  WeierstrassPolyRing.ofPoly (C γ₁ + (C (3 * α + W₀.a₂) + T) * T) := by
              rw [← map_mul]; congr 1; ring
            have h2 : WeierstrassPolyRing.ofPoly (W₀ := W₀) (C W₀.a₁ * T) =
                WeierstrassPolyRing.ofPoly T * WeierstrassPolyRing.ofPoly (C W₀.a₁) := by
              rw [← map_mul]; congr 1; ring
            rw [h1, h2]
            ring
          exact ⟨_, hY1_eq⟩
        have hTP2_dvd_Y1_4 : T_P ^ 2 ∣ Y₁ ^ 4 := by
          have h4 : Y₁ ^ 4 = (Y₁ ^ 2) ^ 2 := by ring
          rw [h4]
          exact pow_dvd_pow_of_dvd hTP_dvd_Y1_sq 2
        have hdY_eq : polyY ^ q - polyY = Y₁ ^ q - Y₁ := by
          have hpY : polyY = Y₁ + WeierstrassPolyRing.ofPoly (C β₁) := by dsimp [Y₁]; ring
          let frobR := FiniteField.frobeniusAlgHom F (WeierstrassPolyRing W₀)
          have hpow : (Y₁ + WeierstrassPolyRing.ofPoly (C β₁)) ^ q =
              Y₁ ^ q + WeierstrassPolyRing.ofPoly (C β₁) := by
            change frobR (Y₁ + algebraMap F (WeierstrassPolyRing W₀) β₁) = _
            rw [map_add, frobR.commutes β₁]
            rfl
          rw [hpY, hpow]
          ring
        have hdX_eq : dX_poly = T ^ q - T := by
          have hX_eq : (Polynomial.X : F[X]) = T + C α := by dsimp [T]; ring
          let frobP := FiniteField.frobeniusAlgHom F F[X]
          have hpow : (T + C α) ^ q = T ^ q + C α := by
            change frobP (T + C α) = _
            rw [map_add, ← Polynomial.algebraMap_eq, frobP.commutes α]
            rfl
          dsimp [dX_poly]
          rw [hX_eq, hpow]
          ring
        have hTP2_dY_sq : T_P ^ 2 ∣ ((Y₁ ^ q - Y₁) ^ 2 - Y₁ ^ 2) := by
          have hdiff : (Y₁ ^ q - Y₁) ^ 2 - Y₁ ^ 2 = Y₁ ^ (2 * q) - 2 * Y₁ ^ (q + 1) := by
            have hp2 : Y₁ ^ (2 * q) = Y₁ ^ q * Y₁ ^ q := by
              rw [show 2 * q = q + q by omega, pow_add]
            have hp1 : Y₁ ^ (q + 1) = Y₁ ^ q * Y₁ := by rw [pow_add, pow_one]
            rw [hp2, hp1]; ring
          rw [hdiff]
          have h2q : T_P ^ 2 ∣ Y₁ ^ (2 * q) :=
            dvd_trans hTP2_dvd_Y1_4 (pow_dvd_pow Y₁ (by omega))
          refine dvd_sub h2q ?_
          rcases eq_or_lt_of_le (Nat.succ_le_of_lt hq_gt) with hq2 | hq3
          · -- `q = 2` -> `char F = 2`, so `2 = 0` in `WeierstrassPolyRing W₀`.
            have hchar2 : (2 : F) = 0 := by
              have hcard2 : Fintype.card F = 2 := hq2.symm
              have h2pow : (2 : F) ^ Fintype.card F = (2 : F) := FiniteField.pow_card (2 : F)
              rw [hcard2] at h2pow
              have h2sub : (2 : F) * ((2 : F) - 1) = 0 := by linear_combination h2pow
              rcases mul_eq_zero.mp h2sub with h20 | h21
              · exact h20
              · exfalso
                have : (1 : F) = 0 := by linear_combination h21
                exact one_ne_zero this
            have h2R : (2 : WeierstrassPolyRing W₀) = 0 := by
              rw [← map_ofNat (algebraMap F (WeierstrassPolyRing W₀)) 2, hchar2, map_zero]
            rw [h2R, zero_mul]
            exact dvd_zero _
          · -- `q ≥ 3` -> `4 ≤ q + 1`.
            exact dvd_mul_of_dvd_right (dvd_trans hTP2_dvd_Y1_4 (pow_dvd_pow Y₁ (by omega))) 2
        have hTP2_mid : T_P ^ 2 ∣
            (WeierstrassPolyRing.ofPoly (C W₀.a₁ * dX_poly) * (Y₁ ^ q - Y₁) -
              WeierstrassPolyRing.ofPoly (C W₀.a₁ * T) * Y₁) := by
          rw [hdX_eq]
          have h1 : WeierstrassPolyRing.ofPoly (W₀ := W₀) (C W₀.a₁ * (T ^ q - T)) =
              WeierstrassPolyRing.ofPoly (C W₀.a₁) * (T_P ^ q - T_P) := by
            dsimp [T_P]; rw [← map_pow, ← map_sub, ← map_mul]
          have h2 : WeierstrassPolyRing.ofPoly (W₀ := W₀) (C W₀.a₁ * T) =
              WeierstrassPolyRing.ofPoly (C W₀.a₁) * T_P := by
            dsimp [T_P]; rw [← map_mul]
          rw [h1, h2]
          have hexp : WeierstrassPolyRing.ofPoly (W₀ := W₀) (C W₀.a₁) * (T_P ^ q - T_P) *
                (Y₁ ^ q - Y₁) -
              WeierstrassPolyRing.ofPoly (C W₀.a₁) * T_P * Y₁ =
              WeierstrassPolyRing.ofPoly (C W₀.a₁) *
                (T_P ^ q * (Y₁ ^ q - Y₁) - T_P * Y₁ ^ q) := by ring
          rw [hexp]
          refine dvd_mul_of_dvd_right (dvd_sub ?_ ?_) _
          · exact dvd_mul_of_dvd_left (pow_dvd_pow T_P (Nat.succ_le_of_lt hq_gt)) _
          · have hYq_dvd : Y₁ ^ 2 ∣ Y₁ ^ q := pow_dvd_pow Y₁ (Nat.succ_le_of_lt hq_gt)
            have hTY2 : T_P ^ 2 ∣ T_P * Y₁ ^ 2 := by
              rw [sq]
              exact mul_dvd_mul_left T_P hTP_dvd_Y1_sq
            exact dvd_trans hTY2 (mul_dvd_mul_left T_P hYq_dvd)
        have hTP2_last : T_P ^ 2 ∣
            WeierstrassPolyRing.ofPoly
              ((C W₀.a₂ + Polynomial.X + Polynomial.X ^ q) * dX_poly ^ 2) := by
          have hT_dX : T ∣ dX_poly := by
            rw [hdX_eq]
            have hTq : T ∣ T ^ q := dvd_pow_self T (by omega)
            exact dvd_sub hTq dvd_rfl
          obtain ⟨Q_dX, hQ_dX⟩ := pow_dvd_pow_of_dvd hT_dX 2
          refine ⟨WeierstrassPolyRing.ofPoly
            ((C W₀.a₂ + Polynomial.X + Polynomial.X ^ q) * Q_dX), ?_⟩
          dsimp [T_P]
          rw [← map_pow, ← map_mul]
          congr 1
          rw [hQ_dX]; ring
        have hTP2_rem : T_P ^ 2 ∣
            WeierstrassPolyRing.ofPoly ((C (3 * α + W₀.a₂) + T) * T ^ 2) := by
          refine ⟨WeierstrassPolyRing.ofPoly (C (3 * α + W₀.a₂) + T), ?_⟩
          dsimp [T_P]
          rw [← map_pow, ← map_mul]
          congr 1; ring
        have hTP2_NP : T_P ^ 2 ∣ (N_P - WeierstrassPolyRing.ofPoly (C γ₁ * T)) := by
          have hsplit : N_P - WeierstrassPolyRing.ofPoly (C γ₁ * T) =
              ((Y₁ ^ q - Y₁) ^ 2 - Y₁ ^ 2) +
              (WeierstrassPolyRing.ofPoly (C W₀.a₁ * dX_poly) * (Y₁ ^ q - Y₁) -
                WeierstrassPolyRing.ofPoly (C W₀.a₁ * T) * Y₁) +
              WeierstrassPolyRing.ofPoly ((C (3 * α + W₀.a₂) + T) * T ^ 2) -
              WeierstrassPolyRing.ofPoly
                ((C W₀.a₂ + Polynomial.X + Polynomial.X ^ q) * dX_poly ^ 2) := by
            have hquad_add : WeierstrassPolyRing.ofPoly (W₀ := W₀)
                  ((C (3 * α + W₀.a₂) + T) * T ^ 2) =
                Y₁ ^ 2 + WeierstrassPolyRing.ofPoly (C W₀.a₁ * T) * Y₁ -
                  WeierstrassPolyRing.ofPoly (C γ₁ * T) := by
              rw [hY₁_quad, ← map_sub]
              congr 1
              ring
            dsimp [N_P]
            rw [hdY_eq, hquad_add]
            ring
          rw [hsplit]
          exact dvd_sub (dvd_add (dvd_add hTP2_dY_sq hTP2_mid) hTP2_rem) hTP2_last
        have hT2_u : T ^ 2 ∣ (N_P.u - C γ₁ * T) := by
          rcases hTP2_NP with ⟨W_Q, hWQ⟩
          have hu := congrArg WeierstrassPolyRing.u hWQ
          have hTP2_eq : T_P ^ 2 = WeierstrassPolyRing.ofPoly (T ^ 2) := by
            dsimp [T_P]; rw [← map_pow]
          rw [hTP2_eq] at hu
          simp only [WeierstrassPolyRing.sub_u, WeierstrassPolyRing.mul_u,
            WeierstrassPolyRing.ofPoly, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
            zero_mul, add_zero] at hu
          exact ⟨W_Q.u, hu⟩
        have hT_dvd_u : T ∣ N_P.u := by
          have h1 : T ∣ (N_P.u - C γ₁ * T) := dvd_trans (dvd_pow_self T (by decide)) hT2_u
          have h2 : T ∣ C γ₁ * T := dvd_mul_left T (C γ₁)
          simpa using dvd_add h1 h2
        have hnot_T2_u : ¬ (T ^ 2 ∣ N_P.u) := by
          intro hT2
          have hT2_lin : T ^ 2 ∣ C γ₁ * T := by
            have h := dvd_sub hT2 hT2_u
            simpa using h
          have hlin_ne : C γ₁ * T ≠ 0 :=
            mul_ne_zero (Polynomial.C_ne_zero.mpr hγ₁_ne) (Polynomial.X_sub_C_ne_zero α)
          have hdeg_le := Polynomial.natDegree_le_of_dvd hT2_lin hlin_ne
          have hT2_deg : (T ^ 2).natDegree = 2 := by
            dsimp [T]
            rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C]
          have hlin_deg : (C γ₁ * T).natDegree = 1 := by
            dsimp [T]
            rw [Polynomial.natDegree_mul (Polynomial.C_ne_zero.mpr hγ₁_ne)
              (Polynomial.X_sub_C_ne_zero α), Polynomial.natDegree_C,
              Polynomial.natDegree_X_sub_C, zero_add]
          omega
        dsimp [multAt, T] at hT_dvd_u hnot_T2_u ⊢
        simp [hT_dvd_u, hnot_T2_u]
  -- Factor `G = ∏ α : F, (X - C α) ^ (multAt α)` out of `N_P.u` and `dX_poly ^ 2`.
  let G_poly : F[X] := ∏ α : F, (Polynomial.X - C α) ^ (multAt α)
  let D'_poly : F[X] := ∏ α : F, (Polynomial.X - C α) ^ (2 - multAt α)
  have hmult_le_two : ∀ α : F, multAt α ≤ 2 := by
    intro α; dsimp [multAt]; split_ifs <;> omega
  have hmult_dvd : ∀ α : F, (Polynomial.X - C α) ^ (multAt α) ∣ N_P.u := by
    intro α; dsimp [multAt]
    split_ifs with h2 h1
    · exact h2
    · simpa using h1
    · simp
  have hG_dvd_NP : G_poly ∣ N_P.u := by
    have hdvd_S : ∀ S : Finset F, (∏ α ∈ S, (Polynomial.X - C α) ^ (multAt α)) ∣ N_P.u := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert α S hα ih =>
        rw [Finset.prod_insert hα]
        have hcop : IsCoprime ((Polynomial.X - C α) ^ (multAt α))
            (∏ β ∈ S, (Polynomial.X - C β) ^ (multAt β)) := by
          refine IsCoprime.prod_right fun β hβ ↦ ?_
          have hne : α ≠ β := fun h ↦ hα (h ▸ hβ)
          have hlin : IsCoprime (Polynomial.X - C α) (Polynomial.X - C β) := by
            refine ⟨C (β - α)⁻¹, -C (β - α)⁻¹, ?_⟩
            calc C (β - α)⁻¹ * (Polynomial.X - C α) + -C (β - α)⁻¹ * (Polynomial.X - C β)
                = C (β - α)⁻¹ * (C β - C α) := by ring
              _ = C ((β - α)⁻¹ * (β - α)) := by rw [← Polynomial.C_sub, ← Polynomial.C_mul]
              _ = 1 := by rw [inv_mul_cancel₀ (sub_ne_zero.mpr hne.symm), Polynomial.C_1]
          exact hlin.pow
        exact hcop.mul_dvd (hmult_dvd α) ih
    exact hdvd_S Finset.univ
  obtain ⟨N'_poly, hN'_eq⟩ := hG_dvd_NP
  have hdX2_eq : dX_poly ^ 2 = G_poly * D'_poly := by
    dsimp [dX_poly, G_poly, D'_poly]
    rw [X_pow_card_sub_X_eq_prod, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun α _ ↦ ?_
    rw [← pow_add, Nat.add_sub_of_le (hmult_le_two α)]
  have hG_monic : G_poly.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun α _ ↦ (Polynomial.monic_X_sub_C α).pow (multAt α)
  have hD'_monic : D'_poly.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun α _ ↦ (Polynomial.monic_X_sub_C α).pow (2 - multAt α)
  have hG_deg : G_poly.natDegree = ∑ α : F, multAt α := by
    dsimp [G_poly]
    rw [Polynomial.natDegree_prod_of_monic _ _ fun α _ ↦
      (Polynomial.monic_X_sub_C α).pow (multAt α)]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  have hD'_deg : D'_poly.natDegree = ∑ α : F, (2 - multAt α) := by
    dsimp [D'_poly]
    rw [Polynomial.natDegree_prod_of_monic _ _ fun α _ ↦
      (Polynomial.monic_X_sub_C α).pow (2 - multAt α)]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  have hcop_N'_D' : IsCoprime N'_poly D'_poly := by
    dsimp [D'_poly]
    refine IsCoprime.prod_right fun α _ ↦ ?_
    by_cases hlt2 : multAt α < 2
    · have hnot_dvd : ¬ ((Polynomial.X - C α) ∣ N'_poly) := by
        intro hdvd
        obtain ⟨R_p, hRp⟩ := hdvd
        have hG_split : G_poly = (Polynomial.X - C α) ^ (multAt α) *
            ∏ β ∈ Finset.univ.erase α, (Polynomial.X - C β) ^ (multAt β) :=
          (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ α)).symm
        have hdvd_succ : (Polynomial.X - C α) ^ (multAt α + 1) ∣ N_P.u := by
          refine ⟨(∏ β ∈ Finset.univ.erase α, (Polynomial.X - C β) ^ (multAt β)) * R_p, ?_⟩
          rw [hN'_eq, hG_split, hRp, pow_succ]
          ring
        dsimp [multAt] at hlt2 hdvd_succ
        split_ifs at hlt2 hdvd_succ with h2 h1
        · omega
        · exact h2 hdvd_succ
        · exact h1 (by simpa using hdvd_succ)
      let ev₀ : F := N'_poly.eval α
      have hev_ne : ev₀ ≠ 0 := by
        intro h0
        exact hnot_dvd (Polynomial.dvd_iff_isRoot.mpr h0)
      have hmod : (Polynomial.X - C α) ∣ (N'_poly - C ev₀) := by
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_sub,
          Polynomial.eval_C]
        exact sub_self ev₀
      obtain ⟨Q_r, hQr⟩ := hmod
      have hlin_cop : IsCoprime N'_poly (Polynomial.X - C α) := by
        refine ⟨C ev₀⁻¹, -(C ev₀⁻¹ * Q_r), ?_⟩
        have hN'_decomp : N'_poly = (Polynomial.X - C α) * Q_r + C ev₀ :=
          eq_add_of_sub_eq hQr
        calc C ev₀⁻¹ * N'_poly + -(C ev₀⁻¹ * Q_r) * (Polynomial.X - C α)
            = C ev₀⁻¹ * ((Polynomial.X - C α) * Q_r + C ev₀) +
                -(C ev₀⁻¹ * Q_r) * (Polynomial.X - C α) := by rw [hN'_decomp]
          _ = C ev₀⁻¹ * C ev₀ := by ring
          _ = C (ev₀⁻¹ * ev₀) := Polynomial.C_mul.symm
          _ = 1 := by rw [inv_mul_cancel₀ hev_ne, Polynomial.C_1]
      exact hlin_cop.pow_right
    · have heq2 : 2 - multAt α = 0 := by omega
      rw [heq2, pow_zero]
      exact isCoprime_one_right
  have hx_sum_reduced : x_sum.u =
      algebraMap F[X] (RatFunc F) N'_poly / algebraMap F[X] (RatFunc F) D'_poly := by
    rw [hx_sum_u, hN'_eq, hdX2_eq, map_mul, map_mul,
      mul_div_mul_left _ _ (RatFunc.algebraMap_ne_zero hG_monic.ne_zero)]
  have hD'_eq_denom : x_sum.u.denom = D'_poly := by
    have hcross : x_sum.u.num * D'_poly = N'_poly * x_sum.u.denom := by
      have h1 := hx_sum_reduced
      conv_lhs at h1 => rw [← RatFunc.num_div_denom x_sum.u]
      rw [div_eq_div_iff (RatFunc.algebraMap_ne_zero x_sum.u.denom_ne_zero)
        (RatFunc.algebraMap_ne_zero hD'_monic.ne_zero), ← map_mul, ← map_mul] at h1
      exact RatFunc.algebraMap_injective F h1
    have hdvd1 : D'_poly ∣ x_sum.u.denom := by
      have h : D'_poly ∣ x_sum.u.num * D'_poly := dvd_mul_left D'_poly x_sum.u.num
      rw [hcross] at h
      exact hcop_N'_D'.symm.dvd_of_dvd_mul_left h
    have hdvd2 : x_sum.u.denom ∣ D'_poly := by
      have h : x_sum.u.denom ∣ N'_poly * x_sum.u.denom := dvd_mul_left _ _
      rw [← hcross, mul_comm] at h
      exact x_sum.u.isCoprime_num_denom.symm.dvd_of_dvd_mul_right h
    have hassoc : Associated x_sum.u.denom D'_poly := associated_of_dvd_dvd hdvd2 hdvd1
    exact eq_of_monic_of_associated (RatFunc.monic_denom x_sum.u) hD'_monic hassoc
  have hN'_eq_num : x_sum.u.num = N'_poly := by
    have hcross : x_sum.u.num * D'_poly = N'_poly * x_sum.u.denom := by
      have h1 := hx_sum_reduced
      conv_lhs at h1 => rw [← RatFunc.num_div_denom x_sum.u]
      rw [div_eq_div_iff (RatFunc.algebraMap_ne_zero x_sum.u.denom_ne_zero)
        (RatFunc.algebraMap_ne_zero hD'_monic.ne_zero), ← map_mul, ← map_mul] at h1
      exact RatFunc.algebraMap_injective F h1
    rw [hD'_eq_denom] at hcross
    exact mul_right_cancel₀ hD'_monic.ne_zero hcross
  have hN'_ne : N'_poly ≠ 0 := by
    intro h0
    have hNP0 : N_P.u = 0 := by rw [hN'_eq, h0, mul_zero]
    rw [hNP0, Polynomial.natDegree_zero] at hNP_u_deg
    omega
  have hG_deg_le : G_poly.natDegree ≤ 2 * q := by
    have hdX2_deg : (dX_poly ^ 2).natDegree = 2 * q := by
      rw [Polynomial.natDegree_pow, FiniteField.X_pow_card_sub_X_natDegree_eq F hq_gt]
    have hdeg_prod := congrArg Polynomial.natDegree hdX2_eq
    rw [hdX2_deg, Polynomial.natDegree_mul hG_monic.ne_zero hD'_monic.ne_zero] at hdeg_prod
    omega
  have hN'_deg : N'_poly.natDegree = 2 * q + 1 - G_poly.natDegree := by
    have hdeg_prod := congrArg Polynomial.natDegree hN'_eq
    rw [hNP_u_deg, Polynomial.natDegree_mul hG_monic.ne_zero hN'_ne] at hdeg_prod
    omega
  have hD'_deg_eq : D'_poly.natDegree = 2 * q - G_poly.natDegree := by
    have hdX2_deg : (dX_poly ^ 2).natDegree = 2 * q := by
      rw [Polynomial.natDegree_pow, FiniteField.X_pow_card_sub_X_natDegree_eq F hq_gt]
    have hdeg_prod := congrArg Polynomial.natDegree hdX2_eq
    rw [hdX2_deg, Polynomial.natDegree_mul hG_monic.ne_zero hD'_monic.ne_zero] at hdeg_prod
    omega
  have hH_sum : projHeight (P_gen + P_frob) = 2 * q + 1 - ∑ α : F, multAt α := by
    rw [hPsum_eq]
    dsimp [projHeight]
    rw [hN'_eq_num, hD'_eq_denom, hN'_deg, hD'_deg_eq, hG_deg]
    have hle : ∑ α : F, multAt α ≤ 2 * q := hG_deg ▸ hG_deg_le
    omega
  -- Relate `∑ α : F, multAt α` to `Nat.card W₀.toAffine.Point - 1`.
  have hcard_pts : Nat.card W₀.toAffine.Point = 1 + ∑ α : F, multAt α := by
    rw [Nat.card_congr W₀.toAffine.pointEquiv]
    change Nat.card (Option {xy : F × F // W₀.toAffine.Equation xy.1 xy.2}) = _
    rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_subtype, add_comm _ 1]
    congr 1
    simp only [hmult_eq_fiber]
    have hprod_filter :
        (Finset.univ.filter fun xy : F × F ↦ W₀.toAffine.Equation xy.1 xy.2).card =
          ∑ α : F, (Finset.univ.filter fun y : F ↦ W₀.toAffine.Equation α y).card := by
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
      exact Fintype.sum_prod_type fun xy ↦ if W₀.toAffine.Equation xy.1 xy.2 then 1 else 0
    exact hprod_filter
  -- Conclude Hasse's inequality `(q + 1 - #W₀(F))² ≤ 4 q` from `0 ≤ projHeight (-a_q • P_gen + 2 • P_frob)`.
  let a_q : ℤ := (q : ℤ) + 1 - (Nat.card W₀.toAffine.Point : ℤ)
  have hquad := projHeight_quadratic hAnti_gen hAnti_frob (-a_q) 2
  have hH_nonneg : (0 : ℤ) ≤ (projHeight ((-a_q) • P_gen + (2 : ℤ) • P_frob) : ℤ) :=
    Nat.cast_nonneg _
  rw [hH_gen, hH_frob] at hquad
  push_cast at hquad
  have hmiddle : (projHeight (P_gen + P_frob) : ℤ) - 1 - (q : ℤ) = a_q := by
    dsimp [a_q]
    have hle : ∑ α : F, multAt α ≤ 2 * q + 1 := le_trans (hG_deg ▸ hG_deg_le) (by omega)
    rw [hH_sum, hcard_pts, Nat.cast_sub hle]
    push_cast
    ring
  rw [hmiddle] at hquad
  rw [hq_card]
  change a_q ^ 2 ≤ 4 * (q : ℤ)
  nlinarith

end HasseBoundFiniteField

/-! ## Section 7: Euler-Product Deligne/Hasse Coefficient Bounds and `{3 / 2 < s.re}` Analyticity of `W.LSeries` -/

section LSeriesConvergenceAndAnalyticity

open ArithmeticFunction IsDedekindDomain NumberField LSeries
open scoped LSeries.notation

/-- The constant coefficient of `W_loc.localPowerSeries R` is always `1`. -/
lemma constantCoeff_localPowerSeries
    (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W_loc : WeierstrassCurve K) :
    (W_loc.localPowerSeries R).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, WeierstrassCurve.localPowerSeries,
    PowerSeries.coeff_invOfUnit]
  simp

/-- The constant coefficient of `(W_loc.localPolynomial R : PowerSeries ℤ)` is always `1`. -/
lemma constantCoeff_localPolynomial
    (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W_loc : WeierstrassCurve K) :
    PowerSeries.constantCoeff (W_loc.localPolynomial R : PowerSeries ℤ) = 1 := by
  rw [Polynomial.constantCoeff_coe]
  unfold WeierstrassCurve.localPolynomial
  split_ifs <;> simp

/-- **Hasse Bound on Local Euler Power-Series Coefficients**:
Over any DVR `R` with finite residue field of cardinality `q = Nat.card (ResidueField R)`, every
Weierstrass curve `W_loc : WeierstrassCurve K` over the fraction field `K` satisfies
`|((W_loc.localPowerSeries R).coeff k : ℝ)| ≤ (k + 1 : ℝ) * (Real.sqrt q) ^ k` for all `k : ℕ`. -/
theorem abs_localPowerSeries_coeff_le
    (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Finite (IsLocalRing.ResidueField R)]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W_loc : WeierstrassCurve K) (k : ℕ) :
    |((W_loc.localPowerSeries R).coeff k : ℝ)| ≤
      ((k : ℝ) + 1) * (Real.sqrt (Nat.card (IsLocalRing.ResidueField R) : ℝ)) ^ k := by
  let _ : Fintype (IsLocalRing.ResidueField R) := Fintype.ofFinite _
  let q : ℕ := Nat.card (IsLocalRing.ResidueField R)
  have hq_gt : 1 < q := by
    dsimp [q]
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (lt_trans Nat.zero_lt_one hq_gt)
  have hsqrt_ge_one : (1 : ℝ) ≤ Real.sqrt (q : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hq_gt.le)
  have hone_le_rhs : (1 : ℝ) ≤ ((k : ℝ) + 1) * (Real.sqrt (q : ℝ)) ^ k := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hpow1 : (1 : ℝ) ≤ (Real.sqrt (q : ℝ)) ^ k := one_le_pow₀ hsqrt_ge_one
    nlinarith
  let f : PowerSeries ℤ := W_loc.localPowerSeries R
  have hf0 : f.coeff 0 = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    exact constantCoeff_localPowerSeries R W_loc
  have hmul : f * (W_loc.localPolynomial R : PowerSeries ℤ) = 1 :=
    PowerSeries.invOfUnit_mul (W_loc.localPolynomial R : PowerSeries ℤ) 1
      (by simpa using constantCoeff_localPolynomial R W_loc)
  let W' : WeierstrassCurve K := W_loc.minimal R
  by_cases hgood : W'.HasGoodReduction R
  · -- Good reduction: `(W'.reduction R)` is elliptic over `ResidueField R`, so Hasse's bound applies.
    have _ : (W'.reduction R).IsElliptic :=
      (WeierstrassCurve.hasGoodReduction_iff_isElliptic_reduction (R := R) (W := W')).mp hgood
    let a : ℤ := (q : ℤ) + 1 - (Nat.card (W'.reduction R).toAffine.Point : ℤ)
    have hhasse_int : a ^ 2 ≤ 4 * (q : ℤ) := hasse_bound_finiteField (W'.reduction R)
    have hhasse_real : (a : ℝ) ^ 2 ≤ 4 * (q : ℝ) := by exact_mod_cast hhasse_int
    have hpoly : W_loc.localPolynomial R =
        1 - C a * Polynomial.X + C (q : ℤ) * Polynomial.X ^ 2 := by
      unfold WeierstrassCurve.localPolynomial
      exact ite_eq_left hgood
    have hP_coe : (W_loc.localPolynomial R : PowerSeries ℤ) =
        1 - PowerSeries.X * PowerSeries.C a +
          PowerSeries.X ^ 2 * PowerSeries.C (q : ℤ) := by
      rw [hpoly]
      push_cast
      ring
    have hrel : f - (f * PowerSeries.X) * PowerSeries.C a +
        (f * PowerSeries.X ^ 2) * PowerSeries.C (q : ℤ) = 1 := by
      calc f - (f * PowerSeries.X) * PowerSeries.C a +
              (f * PowerSeries.X ^ 2) * PowerSeries.C (q : ℤ)
          = f * (1 - PowerSeries.X * PowerSeries.C a +
              PowerSeries.X ^ 2 * PowerSeries.C (q : ℤ)) := by ring
        _ = f * (W_loc.localPolynomial R : PowerSeries ℤ) := by rw [← hP_coe]
        _ = 1 := hmul
    have hf1 : f.coeff 1 = a := by
      have hc1 := congrArg (PowerSeries.coeff 1) hrel
      simp only [map_add, map_sub, PowerSeries.coeff_mul_C, PowerSeries.coeff_one,
        ite_eq_right one_ne_zero] at hc1
      have hx1 : PowerSeries.coeff 1 (f * PowerSeries.X) = f.coeff 0 := by
        simp
      have hx2 : PowerSeries.coeff 1 (f * PowerSeries.X ^ 2) = 0 := by
        rw [PowerSeries.coeff_mul_X_pow', ite_eq_right (by decide)]
      rw [hx1, hx2, hf0, one_mul, zero_mul, add_zero] at hc1
      linarith
    have hf_rec : ∀ m : ℕ, f.coeff (m + 2) = a * f.coeff (m + 1) - (q : ℤ) * f.coeff m := by
      intro m
      have hcm := congrArg (PowerSeries.coeff (m + 2)) hrel
      simp only [map_add, map_sub, PowerSeries.coeff_mul_C, PowerSeries.coeff_one,
        ite_eq_right (by omega : m + 2 ≠ 0)] at hcm
      have hx1 : PowerSeries.coeff (m + 2) (f * PowerSeries.X) = f.coeff (m + 1) := by
        simp
      have hx2 : PowerSeries.coeff (m + 2) (f * PowerSeries.X ^ 2) = f.coeff m := by
        simp
      rw [hx1, hx2] at hcm
      linarith
    -- Factor `1 - a T + q T²` via complex conjugate roots `α, β` of norm `√q`.
    let x₀ : ℝ := (a : ℝ) / 2
    let y₀ : ℝ := Real.sqrt (4 * (q : ℝ) - (a : ℝ) ^ 2) / 2
    let α : ℂ := (x₀ : ℂ) + (y₀ : ℂ) * Complex.I
    let β : ℂ := (x₀ : ℂ) - (y₀ : ℂ) * Complex.I
    have hα_add_β : α + β = (a : ℂ) := by
      dsimp [α, β, x₀]
      push_cast
      ring
    have hxy_sq : x₀ ^ 2 + y₀ ^ 2 = (q : ℝ) := by
      dsimp [x₀, y₀]
      have hdisc_nonneg : 0 ≤ 4 * (q : ℝ) - (a : ℝ) ^ 2 := sub_nonneg.mpr hhasse_real
      have hsq : Real.sqrt (4 * (q : ℝ) - (a : ℝ) ^ 2) ^ 2 = 4 * (q : ℝ) - (a : ℝ) ^ 2 :=
        Real.sq_sqrt hdisc_nonneg
      linarith
    have hα_mul_β : α * β = (q : ℂ) := by
      calc α * β = ((x₀ : ℂ) ^ 2 - (y₀ : ℂ) ^ 2 * Complex.I ^ 2) := by dsimp [α, β]; ring
        _ = ((x₀ ^ 2 + y₀ ^ 2 : ℝ) : ℂ) := by rw [Complex.I_sq]; push_cast; ring
        _ = (q : ℂ) := by rw [hxy_sq]; norm_cast
    have hβ_conj : β = starRingEnd ℂ α := by
      dsimp [α, β]
      simp [sub_eq_add_neg]
    have hnorm_α : ‖α‖ = Real.sqrt (q : ℝ) := by
      have hmul_c : (‖α‖ : ℂ) ^ 2 = (q : ℂ) := by
        rw [← Complex.mul_conj' α, ← hβ_conj, hα_mul_β]
      have hsq_r : ‖α‖ ^ 2 = (q : ℝ) :=
        Complex.ofReal_injective (by simpa using hmul_c)
      rw [← hsq_r, Real.sqrt_sq (norm_nonneg α)]
    have hnorm_β : ‖β‖ = Real.sqrt (q : ℝ) := by
      rw [hβ_conj, Complex.norm_conj, hnorm_α]
    let S : ℕ → ℂ := fun m ↦ ∑ j ∈ Finset.range (m + 1), α ^ j * β ^ (m - j)
    have hS_zero : S 0 = 1 := by simp [S]
    have hS_one : S 1 = (a : ℂ) := by
      simp only [S, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
        Nat.sub_zero, pow_zero, one_mul, Nat.sub_self, pow_one, mul_one]
      rw [add_comm, hα_add_β]
    have hS_step : ∀ m : ℕ, S (m + 1) = β ^ (m + 1) + α * S m := by
      intro m
      dsimp [S]
      rw [Finset.sum_range_succ', pow_zero, one_mul, Nat.sub_zero, add_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Nat.succ_sub_succ_eq_sub, pow_succ', mul_assoc]
    have hS_rec : ∀ m : ℕ, S (m + 2) = (a : ℂ) * S (m + 1) - (q : ℂ) * S m := by
      intro m
      rw [← hα_add_β, ← hα_mul_β]
      have h1 := hS_step (m + 1)
      have h2 := hS_step m
      calc S (m + 2) = β ^ (m + 2) + α * S (m + 1) := h1
        _ = β * (S (m + 1) - α * S m) + α * S (m + 1) := by
            have hβ_sub : S (m + 1) - α * S m = β ^ (m + 1) := sub_eq_of_eq_add h2
            rw [hβ_sub, pow_succ']
        _ = (α + β) * S (m + 1) - (α * β) * S m := by ring
    have hc_eq_S : ∀ m : ℕ, ((f.coeff m : ℤ) : ℂ) = S m ∧
        ((f.coeff (m + 1) : ℤ) : ℂ) = S (m + 1) := by
      intro m
      induction m with
      | zero =>
        refine ⟨?_, ?_⟩
        · simp [hf0, hS_zero]
        · simp [hf1, hS_one]
      | succ n ih =>
        refine ⟨ih.2, ?_⟩
        rw [hf_rec n]
        push_cast
        rw [ih.1, ih.2, hS_rec n]
    have hck : ((f.coeff k : ℤ) : ℂ) = S k := (hc_eq_S k).1
    have hnorm_eq : |((f.coeff k : ℤ) : ℝ)| = ‖S k‖ := by
      rw [← hck, ← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm_eq]
    calc ‖S k‖ = ‖∑ j ∈ Finset.range (k + 1), α ^ j * β ^ (k - j)‖ := rfl
      _ ≤ ∑ j ∈ Finset.range (k + 1), ‖α ^ j * β ^ (k - j)‖ := norm_sum_le _ _
      _ = ∑ j ∈ Finset.range (k + 1), (Real.sqrt (q : ℝ)) ^ k := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [norm_mul, norm_pow, norm_pow, hnorm_α, hnorm_β, ← pow_add,
            Nat.add_sub_of_le hj_le]
      _ = ((k : ℝ) + 1) * (Real.sqrt (q : ℝ)) ^ k := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          rfl
  · -- Bad reduction: `localPolynomial ∈ {1 - X, 1 + X, 1}`, so `|f.coeff k| ≤ 1`.
    suffices h1 : |((f.coeff k : ℤ) : ℝ)| ≤ 1 from h1.trans hone_le_rhs
    by_cases hsplit : W'.HasSplitMultiplicativeReduction R
    · have hpoly : W_loc.localPolynomial R = 1 - Polynomial.X := by
        unfold WeierstrassCurve.localPolynomial
        rw [ite_eq_right hgood, ite_eq_left hsplit]
      have hrel : f - f * PowerSeries.X = 1 := by
        have hP : (W_loc.localPolynomial R : PowerSeries ℤ) = 1 - PowerSeries.X := by
          rw [hpoly]; push_cast; rfl
        calc f - f * PowerSeries.X = f * (1 - PowerSeries.X) := by ring
          _ = 1 := hP ▸ hmul
      have hall : ∀ m : ℕ, f.coeff m = 1 := by
        intro m
        induction m with
        | zero => exact hf0
        | succ n ih =>
          have hc := congrArg (PowerSeries.coeff (n + 1)) hrel
          simp only [map_sub, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero n)] at hc
          have hx : PowerSeries.coeff (n + 1) (f * PowerSeries.X) = f.coeff n := by
            simp
          rw [hx, ih] at hc
          linarith
      simp [hall k]
    · by_cases hmult : W'.HasMultiplicativeReduction R
      · have hpoly : W_loc.localPolynomial R = 1 + Polynomial.X := by
          unfold WeierstrassCurve.localPolynomial
          rw [ite_eq_right hgood, ite_eq_right hsplit, ite_eq_left hmult]
        have hrel : f + f * PowerSeries.X = 1 := by
          have hP : (W_loc.localPolynomial R : PowerSeries ℤ) = 1 + PowerSeries.X := by
            rw [hpoly]; push_cast; rfl
          calc f + f * PowerSeries.X = f * (1 + PowerSeries.X) := by ring
            _ = 1 := hP ▸ hmul
        have hall : ∀ m : ℕ, |((f.coeff m : ℤ) : ℝ)| = 1 := by
          intro m
          induction m with
          | zero => simp [hf0]
          | succ n ih =>
            have hc := congrArg (PowerSeries.coeff (n + 1)) hrel
            simp only [map_add, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero n)] at hc
            have hx : PowerSeries.coeff (n + 1) (f * PowerSeries.X) = f.coeff n := by
              simp
            rw [hx] at hc
            have hneg : f.coeff (n + 1) = -f.coeff n := by linarith
            rw [hneg, Int.cast_neg, abs_neg, ih]
        exact (hall k).le
      · have hpoly : W_loc.localPolynomial R = 1 := by
          unfold WeierstrassCurve.localPolynomial
          rw [ite_eq_right hgood, ite_eq_right hsplit, ite_eq_right hmult]
        have hf_eq_one : f = 1 := by
          have hP : (W_loc.localPolynomial R : PowerSeries ℤ) = 1 := by
            rw [hpoly]; push_cast; rfl
          simpa [hP] using hmul
        rw [hf_eq_one, PowerSeries.coeff_one]
        split_ifs <;> norm_num

private lemma mul_card_divisors_le_of_coprime {u v : ℕ} (hcop : Nat.Coprime u v) :
    u.divisors.card * v.divisors.card ≤ (u * v).divisors.card := by
  by_cases huv : u = 0 ∨ v = 0
  · rcases huv with rfl | rfl <;> simp
  push Not at huv
  rcases huv with ⟨hu, hv⟩
  rw [← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun p : ℕ × ℕ ↦ p.1 * p.2)
    (fun p hp ↦ ?_) (fun p hp q hq heq ↦ ?_)
  · rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    exact Nat.mem_divisors.mpr
      ⟨mul_dvd_mul (Nat.dvd_of_mem_divisors hp1) (Nat.dvd_of_mem_divisors hp2),
       mul_ne_zero hu hv⟩
  · rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    rcases Finset.mem_product.mp hq with ⟨hq1, hq2⟩
    have hd1 : p.1 ∣ q.1 := by
      have hc : Nat.Coprime p.1 q.2 :=
        (hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors hp1)).coprime_dvd_right
          (Nat.dvd_of_mem_divisors hq2)
      exact hc.dvd_of_dvd_mul_right ⟨p.2, heq.symm⟩
    have hd2 : q.1 ∣ p.1 := by
      have hc : Nat.Coprime q.1 p.2 :=
        (hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors hq1)).coprime_dvd_right
          (Nat.dvd_of_mem_divisors hp2)
      exact hc.dvd_of_dvd_mul_right ⟨q.2, heq⟩
    have heq1 : p.1 = q.1 := Nat.dvd_antisymm hd1 hd2
    have hp1_ne : p.1 ≠ 0 := fun h0 ↦ by simp [h0] at hp1
    dsimp at heq
    have heq2 : p.2 = q.2 := mul_left_cancel₀ hp1_ne (heq1 ▸ heq)
    exact Prod.ext heq1 heq2

/-- **Global Deligne/Hasse Coefficient Bound on `W.LFunction`**:
For every `W : WeierstrassCurve ℚ` and every `n : ℕ`,
`|(W.LFunction n : ℝ)| ≤ (n.divisors.card : ℝ) * Real.sqrt n`. -/
theorem abs_LFunction_le_card_divisors_mul_sqrt (W : WeierstrassCurve ℚ) (n : ℕ) :
    |((W.LFunction n : ℤ) : ℝ)| ≤ (n.divisors.card : ℝ) * Real.sqrt n := by
  let q_fn : HeightOneSpectrum (𝓞 ℚ) → ℕ :=
    fun p ↦ Nat.card (IsLocalRing.ResidueField (p.adicCompletionIntegers ℚ))
  let f_fn : HeightOneSpectrum (𝓞 ℚ) → PowerSeries ℤ :=
    fun p ↦ (W.baseChange (p.adicCompletion ℚ)).localPowerSeries (p.adicCompletionIntegers ℚ)
  let E_fn : HeightOneSpectrum (𝓞 ℚ) → ArithmeticFunction ℤ :=
    fun p ↦ ofPowerSeries (q_fn p) (f_fn p)
  have hq_eq_norm : ∀ p : HeightOneSpectrum (𝓞 ℚ), q_fn p = Ideal.absNorm p.asIdeal :=
    fun p ↦ card_residueField_adicCompletionIntegers_eq_absNorm p
  have hq_prime : ∀ p : HeightOneSpectrum (𝓞 ℚ), (q_fn p).Prime :=
    fun p ↦ (hq_eq_norm p).symm ▸ prime_absNorm_heightOneSpectrum_rat p
  have hq_inj : Function.Injective q_fn := by
    intro p₁ p₂ h
    apply absNorm_heightOneSpectrum_rat_injective
    change Ideal.absNorm p₁.asIdeal = Ideal.absNorm p₂.asIdeal
    rwa [← hq_eq_norm p₁, ← hq_eq_norm p₂]
  have hf_const : ∀ p : HeightOneSpectrum (𝓞 ℚ), (f_fn p).constantCoeff = 1 :=
    fun p ↦ constantCoeff_localPowerSeries (p.adicCompletionIntegers ℚ)
      (W.baseChange (p.adicCompletion ℚ))
  -- Prove by Finset induction that every finite partial Euler product satisfies both the
  -- prime-support invariant and the `d(m) √m` bound.
  have hpartial : ∀ s : Finset (HeightOneSpectrum (𝓞 ℚ)),
      (∀ m : ℕ, (∏ p ∈ s, E_fn p) m ≠ 0 → ∀ b : HeightOneSpectrum (𝓞 ℚ), b ∉ s → ¬ (q_fn b ∣ m)) ∧
      (∀ m : ℕ, |(((∏ p ∈ s, E_fn p) m : ℤ) : ℝ)| ≤ (m.divisors.card : ℝ) * Real.sqrt m) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨fun m hm b _ hdiv ↦ ?_, fun m ↦ ?_⟩
      · rw [Finset.prod_empty] at hm
        have hm1 : m = 1 := by
          by_contra hne1
          exact hm (ArithmeticFunction.one_apply_ne hne1)
        rw [hm1] at hdiv
        exact (hq_prime b).not_dvd_one hdiv
      · rw [Finset.prod_empty]
        by_cases hm1 : m = 1
        · subst hm1; simp
        · rw [ArithmeticFunction.one_apply_ne hm1]
          simp only [Int.cast_zero, abs_zero]
          exact mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
    | @insert a s ha ih =>
      rcases ih with ⟨ih_supp, ih_bound⟩
      have hpa : (q_fn a).Prime := hq_prime a
      have hqa_gt : 1 < q_fn a := hpa.one_lt
      have hE_supp : ∀ u : ℕ, E_fn a u ≠ 0 → ∃ k : ℕ, (q_fn a) ^ k = u := by
        intro u hu
        by_contra hno
        apply hu
        dsimp [E_fn]
        rw [ArithmeticFunction.ofPowerSeries_apply hqa_gt, Function.extend_apply' _ _ _ hno,
          Pi.zero_apply]
      -- At most one term `(u, v) ∈ m.divisorsAntidiagonal` has `E_fn a u * (∏ p ∈ s, E_fn p) v ≠ 0`.
      have hunique_uv : ∀ {m : ℕ} {uv₁ uv₂ : ℕ × ℕ},
          uv₁ ∈ m.divisorsAntidiagonal → uv₂ ∈ m.divisorsAntidiagonal →
          E_fn a uv₁.1 * (∏ p ∈ s, E_fn p) uv₁.2 ≠ 0 →
          E_fn a uv₂.1 * (∏ p ∈ s, E_fn p) uv₂.2 ≠ 0 → uv₁ = uv₂ := by
        intro m uv₁ uv₂ hmem1 hmem2 hnz1 hnz2
        obtain ⟨k₁, hk₁⟩ := hE_supp uv₁.1 (left_ne_zero_of_mul hnz1)
        obtain ⟨k₂, hk₂⟩ := hE_supp uv₂.1 (left_ne_zero_of_mul hnz2)
        have hndvd1 : ¬ (q_fn a ∣ uv₁.2) := ih_supp uv₁.2 (right_ne_zero_of_mul hnz1) a ha
        have hndvd2 : ¬ (q_fn a ∣ uv₂.2) := ih_supp uv₂.2 (right_ne_zero_of_mul hnz2) a ha
        have hmul_eq : (q_fn a) ^ k₁ * uv₁.2 = (q_fn a) ^ k₂ * uv₂.2 := by
          rw [hk₁, hk₂, (Nat.mem_divisorsAntidiagonal.mp hmem1).1,
            (Nat.mem_divisorsAntidiagonal.mp hmem2).1]
        have hk_eq : k₁ = k₂ := by
          rcases lt_trichotomy k₁ k₂ with hlt | heq | hgt
          · exfalso
            obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hlt
            have hdiv : q_fn a ∣ uv₁.2 := by
              have hcancel : uv₁.2 = (q_fn a) ^ (d + 1) * uv₂.2 := by
                apply mul_left_cancel₀ (pow_ne_zero k₁ hpa.ne_zero)
                calc (q_fn a) ^ k₁ * uv₁.2 = (q_fn a) ^ k₂ * uv₂.2 := hmul_eq
                  _ = (q_fn a) ^ k₁ * ((q_fn a) ^ (d + 1) * uv₂.2) := by
                      rw [hd, Nat.add_assoc, pow_add, mul_assoc]
              exact ⟨(q_fn a) ^ d * uv₂.2, by rw [hcancel, pow_succ', mul_assoc]⟩
            exact hndvd1 hdiv
          · exact heq
          · exfalso
            obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hgt
            have hdiv : q_fn a ∣ uv₂.2 := by
              have hcancel : uv₂.2 = (q_fn a) ^ (d + 1) * uv₁.2 := by
                apply mul_left_cancel₀ (pow_ne_zero k₂ hpa.ne_zero)
                calc (q_fn a) ^ k₂ * uv₂.2 = (q_fn a) ^ k₁ * uv₁.2 := hmul_eq.symm
                  _ = (q_fn a) ^ k₂ * ((q_fn a) ^ (d + 1) * uv₁.2) := by
                      rw [hd, Nat.add_assoc, pow_add, mul_assoc]
              exact ⟨(q_fn a) ^ d * uv₁.2, by rw [hcancel, pow_succ', mul_assoc]⟩
            exact hndvd2 hdiv
        subst hk_eq
        have hu_eq : uv₁.1 = uv₂.1 := hk₁.symm.trans hk₂
        have hv_eq : uv₁.2 = uv₂.2 :=
          mul_left_cancel₀ (pow_ne_zero k₁ hpa.ne_zero) hmul_eq
        exact Prod.ext hu_eq hv_eq
      refine ⟨fun m hm b hb hdiv ↦ ?_, fun m ↦ ?_⟩
      · rw [Finset.prod_insert ha, ArithmeticFunction.mul_apply] at hm
        obtain ⟨uv, huv_mem, huv_nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
        obtain ⟨k, hk⟩ := hE_supp uv.1 (left_ne_zero_of_mul huv_nz)
        have hm_eq : (q_fn a) ^ k * uv.2 = m := by
          rw [hk, (Nat.mem_divisorsAntidiagonal.mp huv_mem).1]
        rw [← hm_eq] at hdiv
        have hpb : (q_fn b).Prime := hq_prime b
        rcases hpb.dvd_mul.mp hdiv with hd1 | hd2
        · have hd_qa : q_fn b ∣ q_fn a := hpb.dvd_of_dvd_pow hd1
          have heq_q : q_fn b = q_fn a := (Nat.dvd_prime hpa).mp hd_qa |>.resolve_left hpb.ne_one
          exact hb (hq_inj heq_q ▸ Finset.mem_insert_self a s)
        · exact ih_supp uv.2 (right_ne_zero_of_mul huv_nz) b
            (fun hbs ↦ hb (Finset.mem_insert_of_mem hbs)) hd2
      · rw [Finset.prod_insert ha, ArithmeticFunction.mul_apply]
        by_cases hex : ∃ uv ∈ m.divisorsAntidiagonal,
            E_fn a uv.1 * (∏ p ∈ s, E_fn p) uv.2 ≠ 0
        · obtain ⟨uv, huv_mem, huv_nz⟩ := hex
          have hsum_single :
              (∑ x ∈ m.divisorsAntidiagonal, E_fn a x.1 * (∏ p ∈ s, E_fn p) x.2) =
                E_fn a uv.1 * (∏ p ∈ s, E_fn p) uv.2 := by
            refine Finset.sum_eq_single uv (fun x hx hne ↦ ?_) (fun hnot ↦ (hnot huv_mem).elim)
            by_contra hx_nz
            exact hne (hunique_uv hx huv_mem hx_nz huv_nz)
          rw [hsum_single, Int.cast_mul, abs_mul]
          obtain ⟨k, hk⟩ := hE_supp uv.1 (left_ne_zero_of_mul huv_nz)
          have hndvd : ¬ (q_fn a ∣ uv.2) := ih_supp uv.2 (right_ne_zero_of_mul huv_nz) a ha
          have hcop : Nat.Coprime uv.1 uv.2 := by
            rw [← hk]
            exact (hpa.coprime_iff_not_dvd.mpr hndvd).pow_left k
          have hm_eq : uv.1 * uv.2 = m := (Nat.mem_divisorsAntidiagonal.mp huv_mem).1
          have hEu : |((E_fn a uv.1 : ℤ) : ℝ)| ≤ ((k : ℝ) + 1) * (Real.sqrt (q_fn a : ℝ)) ^ k := by
            rw [← hk]
            dsimp [E_fn]
            rw [ArithmeticFunction.ofPowerSeries_apply_pow hqa_gt]
            exact abs_localPowerSeries_coeff_le (a.adicCompletionIntegers ℚ)
              (W.baseChange (a.adicCompletion ℚ)) k
          have hdiv_u : uv.1.divisors.card = k + 1 := by
            rw [← hk, Nat.divisors_prime_pow hpa, Finset.card_map, Finset.card_range]
          have hsqrt_u : (Real.sqrt (q_fn a : ℝ)) ^ k = Real.sqrt (uv.1 : ℝ) := by
            rw [← hk, Nat.cast_pow]
            have hpow_sqrt : ∀ (x : ℝ), 0 ≤ x → ∀ (m : ℕ), (Real.sqrt x) ^ m = Real.sqrt (x ^ m) := by
              intro x hx m
              induction m with
              | zero => simp
              | succ t iht =>
                rw [pow_succ, pow_succ, iht, ← Real.sqrt_mul (pow_nonneg hx t)]
            exact hpow_sqrt (q_fn a : ℝ) (Nat.cast_nonneg _) k
          have hEu' : |((E_fn a uv.1 : ℤ) : ℝ)| ≤ (uv.1.divisors.card : ℝ) * Real.sqrt uv.1 := by
            calc |((E_fn a uv.1 : ℤ) : ℝ)|
                ≤ ((k : ℝ) + 1) * (Real.sqrt (q_fn a : ℝ)) ^ k := hEu
              _ = (uv.1.divisors.card : ℝ) * Real.sqrt uv.1 := by
                  rw [hdiv_u, hsqrt_u]; push_cast; rfl
          have hEv := ih_bound uv.2
          have hcard_mul : (uv.1.divisors.card : ℝ) * (uv.2.divisors.card : ℝ) ≤
              (m.divisors.card : ℝ) := by
            rw [← hm_eq]
            exact_mod_cast mul_card_divisors_le_of_coprime hcop
          have hsqrt_mul : Real.sqrt (uv.1 : ℝ) * Real.sqrt (uv.2 : ℝ) = Real.sqrt (m : ℝ) := by
            rw [← Real.sqrt_mul (Nat.cast_nonneg _), ← Nat.cast_mul, hm_eq]
          calc |((E_fn a uv.1 : ℤ) : ℝ)| * |(((∏ p ∈ s, E_fn p) uv.2 : ℤ) : ℝ)|
              ≤ ((uv.1.divisors.card : ℝ) * Real.sqrt uv.1) *
                  ((uv.2.divisors.card : ℝ) * Real.sqrt uv.2) :=
                mul_le_mul hEu' hEv (abs_nonneg _)
                  (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
            _ = ((uv.1.divisors.card : ℝ) * (uv.2.divisors.card : ℝ)) *
                  (Real.sqrt uv.1 * Real.sqrt uv.2) := by ring
            _ ≤ (m.divisors.card : ℝ) * Real.sqrt m := by
                rw [hsqrt_mul]
                exact mul_le_mul_of_nonneg_right hcard_mul (Real.sqrt_nonneg _)
        · push Not at hex
          rw [Finset.sum_eq_zero hex, Int.cast_zero, abs_zero]
          exact mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  -- Pass from finite partial Euler products to `W.LFunction n` via `tendsTo_eulerProduct_ofPowerSeries`.
  have _ : Northcott q_fn := northcott_card_residueField_adicCompletionIntegers ℚ
  have hev := ArithmeticFunction.tendsTo_eulerProduct_ofPowerSeries q_fn f_fn hf_const n
  obtain ⟨s, hs⟩ := hev.exists
  have hLF_eq : W.LFunction n = (∏ p ∈ s, E_fn p) n := hs.symm
  rw [hLF_eq]
  exact (hpartial s).2 n

/-- **Hasse Abscissa Bound for `W.LFunction`**:
For every `W : WeierstrassCurve ℚ`, the abscissa of absolute convergence of `(↑) ∘ W.LFunction` is
at most `3 / 2`. -/
theorem abscissaOfAbsConv_LFunction_le (W : WeierstrassCurve ℚ) :
    LSeries.abscissaOfAbsConv ((↑) ∘ W.LFunction) ≤ ((3 : ℝ) / 2 : ℝ) := by
  refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy ↦ ?_
  let g : ℕ → ℂ := fun n ↦ ((Real.sqrt (n : ℝ) : ℝ) : ℂ)
  have hg : LSeriesSummable g (y : ℂ) := by
    refine LSeriesSummable_of_le_const_mul_rpow (x := (3 : ℝ) / 2)
      (by simpa using hy) ⟨1, fun n _ ↦ ?_⟩
    dsimp [g]
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), one_mul,
      show (3 : ℝ) / 2 - 1 = (1 : ℝ) / 2 by norm_num, ← Real.sqrt_eq_rpow]
  have hg_conv : LSeriesSummable (g ⍟ g) (y : ℂ) := hg.convolution hg
  refine Summable.of_norm_bounded hg_conv.norm fun n ↦ ?_
  by_cases hn : n = 0
  · subst hn
    simp
  · rw [LSeries.norm_term_eq, LSeries.norm_term_eq, ite_eq_right hn, ite_eq_right hn]
    refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    have hconv_eq : (g ⍟ g) n =
        (((n.divisorsAntidiagonal.card : ℝ) * Real.sqrt (n : ℝ) : ℝ) : ℂ) := by
      rw [LSeries.convolution_def]
      dsimp [g]
      have hterm : ∀ uv ∈ n.divisorsAntidiagonal,
          ((Real.sqrt (uv.1 : ℝ) : ℝ) : ℂ) * ((Real.sqrt (uv.2 : ℝ) : ℝ) : ℂ) =
            ((Real.sqrt (n : ℝ) : ℝ) : ℂ) := by
        intro uv huv
        rw [← Complex.ofReal_mul, ← Real.sqrt_mul (Nat.cast_nonneg _),
          ← Nat.cast_mul, (Nat.mem_divisorsAntidiagonal.mp huv).1]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      push_cast
      rfl
    have hcard_le : n.divisors.card ≤ n.divisorsAntidiagonal.card := by
      rw [← Nat.image_fst_divisorsAntidiagonal]
      exact Finset.card_image_le
    rw [hconv_eq, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))]
    have hnorm_LF : ‖(((↑) ∘ W.LFunction) n : ℂ)‖ = |((W.LFunction n : ℤ) : ℝ)| := by
      change ‖((W.LFunction n : ℤ) : ℂ)‖ = _
      rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm_LF]
    exact (abs_LFunction_le_card_divisors_mul_sqrt W n).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (Real.sqrt_nonneg _))

/-- **Analyticity of `W.LSeries` on `{s ∈ ℂ | 3 / 2 < s.re}`**:
For every `W : WeierstrassCurve ℚ`, Mathlib's Hasse–Weil `L`-series `W.LSeries` is complex-analytic
on a neighborhood of every point in the Hasse half-plane `{s : ℂ | (3 : ℝ) / 2 < s.re}`. -/
theorem analyticOnNhd_LSeries (W : WeierstrassCurve ℚ) :
    AnalyticOnNhd ℂ W.LSeries {s : ℂ | (3 : ℝ) / 2 < s.re} := by
  change AnalyticOnNhd ℂ (LSeries ((↑) ∘ W.LFunction)) {s : ℂ | (3 : ℝ) / 2 < s.re}
  refine (LSeries_analyticOnNhd ((↑) ∘ W.LFunction)).mono fun s hs ↦ ?_
  exact lt_of_le_of_lt (abscissaOfAbsConv_LFunction_le W) (EReal.coe_lt_coe_iff.mpr hs)

end LSeriesConvergenceAndAnalyticity

section PadicMinimalHelper

/-- Characterization of residue vanishing on `ℤ_[p]` by strict norm bound `‖(z : ℚ_[p])‖ < 1`. -/
theorem padicInt_residue_eq_zero_iff_norm_lt_one {p : ℕ} [Fact p.Prime] (z : ℤ_[p]) :
    IsLocalRing.residue ℤ_[p] z = 0 ↔ ‖(z : ℚ_[p])‖ < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    PadicInt.isUnit_iff]
  have hz_le : ‖(z : ℚ_[p])‖ ≤ 1 := z.2
  have hnorm_eq : ‖z‖ = ‖(z : ℚ_[p])‖ := rfl
  rw [hnorm_eq]
  exact ⟨fun hne ↦ lt_of_le_of_ne hz_le hne, fun hlt ↦ hlt.ne⟩

/-- Bridge between DVR multiplicative valuation on `ℚ_[p]` and `p`-adic norm `‖·‖`. -/
theorem padic_dvrValuation_le_iff_norm_le (p : ℕ) [Fact p.Prime] (z₁ z₂ : ℚ_[p]) :
    IsDedekindDomain.HeightOneSpectrum.valuation ℚ_[p]
        (IsDiscreteValuationRing.maximalIdeal ℤ_[p]) z₁ ≤
      IsDedekindDomain.HeightOneSpectrum.valuation ℚ_[p]
        (IsDiscreteValuationRing.maximalIdeal ℤ_[p]) z₂ ↔
      ‖z₁‖ ≤ ‖z₂‖ := by
  let v := IsDedekindDomain.HeightOneSpectrum.valuation ℚ_[p]
    (IsDiscreteValuationRing.maximalIdeal ℤ_[p])
  have hle1 : ∀ z : ℚ_[p], v z ≤ 1 ↔ ‖z‖ ≤ 1 := by
    intro z
    rw [← padic_exists_int_lift_iff_norm_le_one p z]
    exact ⟨IsDiscreteValuationRing.exists_lift_of_le_one,
      fun ⟨z₀, hz₀⟩ ↦ hz₀ ▸ IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ z₀⟩
  by_cases hz₂ : z₂ = 0
  · subst hz₂
    simp only [Valuation.map_zero, nonpos_iff_eq_zero, Valuation.zero_iff, norm_zero,
      norm_le_zero_iff]
  · have hv₂ : v z₂ ≠ 0 := (Valuation.ne_zero_iff v).mpr hz₂
    have hn₂ : 0 < ‖z₂‖ := norm_pos_iff.mpr hz₂
    rw [show (v z₁ ≤ v z₂ ↔ v (z₁ / z₂) ≤ 1) by
          rw [Valuation.map_div, div_le_one₀ (zero_lt_iff.mpr hv₂)],
      show (‖z₁‖ ≤ ‖z₂‖ ↔ ‖z₁ / z₂‖ ≤ 1) by rw [norm_div, div_le_one₀ hn₂]]
    exact hle1 (z₁ / z₂)

/-- **Local `p`-Adic Minimality Criterion (`v_p(Δ) < 12`)**:
Every `ℤ_[p]`-integral elliptic curve `W_loc : WeierstrassCurve ℚ_[p]` with
`Padic.valuation W_loc.Δ < 12` is minimal over `ℤ_[p]` (`WeierstrassCurve.IsMinimal ℤ_[p] W_loc`). -/
theorem isMinimal_padic_of_valuation_Δ_lt_twelve {p : ℕ} [Fact p.Prime]
    (W_loc : WeierstrassCurve ℚ_[p]) [W_loc.IsElliptic]
    [hint : WeierstrassCurve.IsIntegral ℤ_[p] W_loc]
    (hval : W_loc.Δ.valuation < 12) :
    WeierstrassCurve.IsMinimal ℤ_[p] W_loc := by
  have hp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  refine WeierstrassCurve.IsMinimal.mk ⟨by simpa only [one_smul] using hint, ?_⟩
  intro C hintC hle
  let _ : WeierstrassCurve.IsIntegral ℤ_[p] (C • W_loc) := hintC
  let _ : WeierstrassCurve.IsIntegral ℤ_[p] ((1 : VariableChange ℚ_[p]) • W_loc) := by
    simpa only [one_smul] using hint
  have hle_val :
      (WeierstrassCurve.valuation_Δ_aux ℤ_[p] ((1 : VariableChange ℚ_[p]) • W_loc)).1 ≤
        (WeierstrassCurve.valuation_Δ_aux ℤ_[p] (C • W_loc)).1 := hle
  rw [WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral ℤ_[p],
    WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral ℤ_[p],
    one_smul, padic_dvrValuation_le_iff_norm_le] at hle_val
  have hΔ_ne : W_loc.Δ ≠ 0 := W_loc.Δ'.ne_zero
  have hCΔ_eq : (C • W_loc).Δ = ((C.u⁻¹ : ℚ_[p]ˣ) : ℚ_[p]) ^ 12 * W_loc.Δ := by
    simp [WeierstrassCurve.variableChange_Δ]
  have hu_ne : (C.u : ℚ_[p]) ≠ 0 := Units.ne_zero C.u
  have hu_inv_ne : ((C.u⁻¹ : ℚ_[p]ˣ) : ℚ_[p]) ≠ 0 := Units.ne_zero C.u⁻¹
  have hCΔ_ne : (C • W_loc).Δ ≠ 0 := by
    rw [hCΔ_eq]
    exact mul_ne_zero (pow_ne_zero 12 hu_inv_ne) hΔ_ne
  have hWΔ_rel : W_loc.Δ = (C.u : ℚ_[p]) ^ 12 * (C • W_loc).Δ := by
    rw [hCΔ_eq, ← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul]
  have hCΔ_norm_le1 : ‖(C • W_loc).Δ‖ ≤ 1 := by
    rw [← padic_exists_int_lift_iff_norm_le_one p]
    exact ⟨(WeierstrassCurve.integralModel ℤ_[p] (C • W_loc)).Δ, by
      have hmap :
          ((WeierstrassCurve.integralModel ℤ_[p] (C • W_loc)).map (algebraMap ℤ_[p] ℚ_[p])).Δ =
            (C • W_loc).Δ := by
        congr 1
        ext <;> simp [WeierstrassCurve.integralModel_a₁_eq,
          WeierstrassCurve.integralModel_a₂_eq, WeierstrassCurve.integralModel_a₃_eq,
          WeierstrassCurve.integralModel_a₄_eq, WeierstrassCurve.integralModel_a₆_eq]
      rw [WeierstrassCurve.map_Δ] at hmap
      exact hmap⟩
  have hvC_nonneg : 0 ≤ (C • W_loc).Δ.valuation := by
    rw [Padic.norm_eq_zpow_neg_valuation hCΔ_ne] at hCΔ_norm_le1
    have hle0 : -(C • W_loc).Δ.valuation ≤ 0 := by
      have h1 : (p : ℝ) ^ (-(C • W_loc).Δ.valuation) ≤ (p : ℝ) ^ (0 : ℤ) := by
        simpa using hCΔ_norm_le1
      exact (zpow_le_zpow_iff_right₀ hp1).mp h1
    omega
  have hvC_le_vW : (C • W_loc).Δ.valuation ≤ W_loc.Δ.valuation := by
    rw [Padic.norm_eq_zpow_neg_valuation hΔ_ne,
      Padic.norm_eq_zpow_neg_valuation hCΔ_ne] at hle_val
    have h1 := (zpow_le_zpow_iff_right₀ hp1).mp hle_val
    omega
  have hv_rel : W_loc.Δ.valuation = 12 * (C.u : ℚ_[p]).valuation + (C • W_loc).Δ.valuation := by
    have hpow_val : ∀ m : ℕ, ((C.u : ℚ_[p]) ^ m).valuation = (m : ℤ) * (C.u : ℚ_[p]).valuation := by
      intro m
      induction m with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, Padic.valuation_mul (pow_ne_zero n hu_ne) hu_ne, ih]
        push_cast
        ring
    rw [hWΔ_rel, Padic.valuation_mul (pow_ne_zero 12 hu_ne) hCΔ_ne, hpow_val 12]
    norm_num
  have hv_eq : (C • W_loc).Δ.valuation = W_loc.Δ.valuation := by omega
  have hnorm_eq : ‖(C • W_loc).Δ‖ ≤ ‖W_loc.Δ‖ := by
    rw [Padic.norm_eq_zpow_neg_valuation hCΔ_ne, Padic.norm_eq_zpow_neg_valuation hΔ_ne, hv_eq]
  change (WeierstrassCurve.valuation_Δ_aux ℤ_[p] (C • W_loc)).1 ≤
    (WeierstrassCurve.valuation_Δ_aux ℤ_[p] ((1 : VariableChange ℚ_[p]) • W_loc)).1
  rw [WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral ℤ_[p],
    WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral ℤ_[p],
    one_smul, padic_dvrValuation_le_iff_norm_le]
  exact hnorm_eq

/-- **Global Minimal Model Criterion Over `ℚ` (`∀ p, v_p(Δ) < 12`)**:
Any `ℤ`-integral elliptic curve `W : WeierstrassCurve ℚ` whose integer discriminant `Δ₀ : ℤ`
satisfies `∀ p, p.Prime → padicValNat p Δ₀.natAbs < 12` is a global minimal model over `ℤ`. -/
theorem isGlobalMinimalModel_of_forall_padicValNat_Δ_lt_twelve (W : WeierstrassCurve ℚ)
    [W.IsElliptic] (hint : WeierstrassCurve.IsIntegral ℤ W)
    {Δ₀ : ℤ} (hΔ₀ : (Δ₀ : ℚ) = W.Δ)
    (hval : ∀ p : ℕ, p.Prime → padicValNat p Δ₀.natAbs < 12) :
    IsGlobalMinimalModel W := by
  refine ⟨hint, fun p _ ↦ ?_⟩
  have hp : p.Prime := Fact.out
  obtain ⟨W_Z, hW_Z⟩ := hint.integral
  have hint_p : WeierstrassCurve.IsIntegral ℤ_[p] (W.baseChange ℚ_[p]) := by
    refine ⟨W_Z.map (algebraMap ℤ ℤ_[p]), ?_⟩
    rw [hW_Z]
    ext <;> simp [WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have hbc_ell : (W.baseChange ℚ_[p]).IsElliptic := by
    refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
    change (W.map (algebraMap ℚ ℚ_[p])).Δ ≠ 0
    rw [WeierstrassCurve.map_Δ]
    exact fun h0 ↦ W.Δ'.ne_zero ((algebraMap ℚ ℚ_[p]).injective (h0.trans (map_zero _).symm))
  have hΔ_p : (W.baseChange ℚ_[p]).Δ = ((Δ₀ : ℚ) : ℚ_[p]) := by
    change (W.map (algebraMap ℚ ℚ_[p])).Δ = ((Δ₀ : ℚ) : ℚ_[p])
    rw [WeierstrassCurve.map_Δ, ← hΔ₀]
    rfl
  have hv_lt : (W.baseChange ℚ_[p]).Δ.valuation < 12 := by
    rw [hΔ_p, Padic.valuation_ratCast, padicValRat.of_int]
    unfold padicValInt
    exact_mod_cast hval p hp
  exact isMinimal_padic_of_valuation_Δ_lt_twelve (W.baseChange ℚ_[p]) hv_lt


end PadicMinimalHelper

section SplitConductorHalvingObstruction

/-- Split-cubic Weierstrass model `y² = (x - a₁)(x - a₂)(x - a₃)` over an arbitrary commutative ring
`R`, matching `cubicTwoTorsionCurve` over `ℚ` and specializing directly to `ZMod q` via
`WeierstrassCurve.baseChange`. -/
def cubicCurveOver {R : Type*} [CommRing R] (a₁ a₂ a₃ : R) : WeierstrassCurve R where
  a₁ := 0
  a₂ := -(a₁ + a₂ + a₃)
  a₃ := 0
  a₄ := a₁ * a₂ + a₂ * a₃ + a₃ * a₁
  a₆ := -(a₁ * a₂ * a₃)

/-- `cubicCurveOver` over `ℚ` agrees judgmentally with `cubicTwoTorsionCurve`. -/
theorem cubicCurveOver_rat_eq (e₁ e₂ e₃ : ℚ) :
    cubicCurveOver e₁ e₂ e₃ = cubicTwoTorsionCurve e₁ e₂ e₃ := by
  ext <;> (simp [cubicCurveOver, cubicTwoTorsionCurve]; try ring)

/-- Base-changing `cubicCurveOver e₁ e₂ e₃` along `algebraMap R S` maps the roots by
`algebraMap R S`. -/
theorem cubicCurveOver_baseChange {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (e₁ e₂ e₃ : R) :
    (cubicCurveOver e₁ e₂ e₃).baseChange S =
      cubicCurveOver (algebraMap R S e₁) (algebraMap R S e₂) (algebraMap R S e₃) := by
  ext <;> simp [cubicCurveOver, WeierstrassCurve.baseChange, WeierstrassCurve.map]

/-- Permuting the three roots `(a₁, a₂, a₃)` leaves `cubicCurveOver` unchanged. -/
theorem cubicCurveOver_perm_12 {R : Type*} [CommRing R] (a₁ a₂ a₃ : R) :
    cubicCurveOver a₂ a₁ a₃ = cubicCurveOver a₁ a₂ a₃ := by
  ext <;> (simp [cubicCurveOver]; try ring)

theorem cubicCurveOver_perm_13 {R : Type*} [CommRing R] (a₁ a₂ a₃ : R) :
    cubicCurveOver a₃ a₁ a₂ = cubicCurveOver a₁ a₂ a₃ := by
  ext <;> (simp [cubicCurveOver]; try ring)

/-- Affine equation of `cubicCurveOver a₁ a₂ a₃` in factored form. -/
theorem cubicCurveOver_equation_iff {F : Type*} [Field F] (a₁ a₂ a₃ x y : F) :
    (cubicCurveOver a₁ a₂ a₃).toAffine.Equation x y ↔
      y ^ 2 = (x - a₁) * (x - a₂) * (x - a₃) := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [cubicCurveOver]
  constructor <;> intro h <;> linear_combination h

/-- Over any field `F` with `(2 : F) ≠ 0` and pairwise distinct roots `a₁, a₂, a₃`, if both
`a₁ - a₂` and `a₁ - a₃` are squares in `F`, then `(a₁, 0)` halves in `(cubicCurveOver a₁ a₂ a₃)(F)`,
generating an explicit subgroup isomorphic to `ZMod 4 × ZMod 2` and forcing
`8 ∣ Nat.card (cubicCurveOver a₁ a₂ a₃).toAffine.Point`. -/
theorem eight_dvd_card_cubicCurveOver_of_isSquare_sub {F : Type*} [Field F] [DecidableEq F]
    {a₁ a₂ a₃ : F} (h2F : (2 : F) ≠ 0)
    (h₁₂ : a₁ ≠ a₂) (h₂₃ : a₂ ≠ a₃) (h₃₁ : a₃ ≠ a₁)
    (hsq₂ : IsSquare (a₁ - a₂)) (hsq₃ : IsSquare (a₁ - a₃))
    [Finite (cubicCurveOver a₁ a₂ a₃).toAffine.Point] :
    8 ∣ Nat.card (cubicCurveOver a₁ a₂ a₃).toAffine.Point := by
  let W := cubicCurveOver a₁ a₂ a₃
  obtain ⟨u, hu_r⟩ := hsq₂
  obtain ⟨v₀, hv₀_r⟩ := hsq₃
  have hu : u ^ 2 = a₁ - a₂ := by rw [sq, ← hu_r]
  have hv₀ : v₀ ^ 2 = a₁ - a₃ := by rw [sq, ← hv₀_r]
  have hu_ne : u ≠ 0 := by
    intro h0; apply h₁₂; apply sub_eq_zero.mp; rw [← hu, h0]; ring
  have hv₀_ne : v₀ ≠ 0 := by
    intro h0; apply h₃₁.symm; apply sub_eq_zero.mp; rw [← hv₀, h0]; ring
  have hex_v : ∃ v : F, v ^ 2 = a₁ - a₃ ∧ v ≠ 0 ∧ u + v ≠ 0 := by
    by_cases huv : u + v₀ ≠ 0
    · exact ⟨v₀, hv₀, hv₀_ne, huv⟩
    · push Not at huv
      refine ⟨-v₀, by rw [neg_sq, hv₀], neg_ne_zero.mpr hv₀_ne, ?_⟩
      have hv_eq : v₀ = -u := eq_neg_of_add_eq_zero_right huv
      rw [hv_eq, neg_neg, ← two_mul]
      exact mul_ne_zero h2F hu_ne
  obtain ⟨v, hv, hv_ne, huv_ne⟩ := hex_v
  have ha₂ : a₂ = a₁ - u ^ 2 := by linear_combination hu
  have ha₃ : a₃ = a₁ - v ^ 2 := by linear_combination hv
  let xH : F := a₁ + u * v
  let yH : F := u * v * (u + v)
  have hyH_ne : yH ≠ 0 := mul_ne_zero (mul_ne_zero hu_ne hv_ne) huv_ne
  have hnegY : ∀ x y : F, W.toAffine.negY x y = -y := by
    intro x y; unfold WeierstrassCurve.Affine.negY; simp [W, cubicCurveOver]
  have hyH_ne_negY : yH ≠ W.toAffine.negY xH yH := by
    rw [hnegY]
    intro heq
    have h20 : (2 : F) * yH = 0 := by linear_combination heq
    exact mul_ne_zero h2F hyH_ne h20
  have hH_ns : W.toAffine.Nonsingular xH yH := by
    rw [WeierstrassCurve.Affine.nonsingular_iff, cubicCurveOver_equation_iff]
    refine ⟨?_, Or.inr hyH_ne_negY⟩
    dsimp [xH, yH]; rw [ha₂, ha₃]; ring
  have hT₁_ns : W.toAffine.Nonsingular a₁ 0 := by
    rw [WeierstrassCurve.Affine.nonsingular_iff, cubicCurveOver_equation_iff]
    refine ⟨by ring, Or.inl ?_⟩
    simp only [W, cubicCurveOver, mul_zero]
    have hpoly : 3 * a₁ ^ 2 + 2 * -(a₁ + a₂ + a₃) * a₁ + (a₁ * a₂ + a₂ * a₃ + a₃ * a₁) =
        (a₁ - a₂) * (a₁ - a₃) := by ring
    rw [hpoly]
    exact (mul_ne_zero (sub_ne_zero.mpr h₁₂) (sub_ne_zero.mpr h₃₁.symm)).symm
  have hT₂_ns : W.toAffine.Nonsingular a₂ 0 := by
    rw [WeierstrassCurve.Affine.nonsingular_iff, cubicCurveOver_equation_iff]
    refine ⟨by ring, Or.inl ?_⟩
    simp only [W, cubicCurveOver, mul_zero]
    have hpoly : 3 * a₂ ^ 2 + 2 * -(a₁ + a₂ + a₃) * a₂ + (a₁ * a₂ + a₂ * a₃ + a₃ * a₁) =
        (a₂ - a₁) * (a₂ - a₃) := by ring
    rw [hpoly]
    exact (mul_ne_zero (sub_ne_zero.mpr h₁₂.symm) (sub_ne_zero.mpr h₂₃)).symm
  let H_pt : W.toAffine.Point := Point.some xH yH hH_ns
  let T₁ : W.toAffine.Point := Point.some a₁ 0 hT₁_ns
  let T₂ : W.toAffine.Point := Point.some a₂ 0 hT₂_ns
  have h2H : (2 : ℕ) • H_pt = T₁ := by
    dsimp [H_pt, T₁]
    rw [two_nsmul, Point.add_of_Y_ne (hy := hyH_ne_negY)]
    have hL : W.toAffine.slope xH xH yH yH = u + v := by
      rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hyH_ne_negY, hnegY]
      simp only [W, cubicCurveOver]
      dsimp [xH, yH]
      have hden : u * v * (u + v) - -(u * v * (u + v)) = 2 * (u * v * (u + v)) := by ring
      rw [hden]
      have hden_ne : (2 : F) * (u * v * (u + v)) ≠ 0 := mul_ne_zero h2F hyH_ne
      rw [div_eq_iff hden_ne]
      rw [ha₂, ha₃]
      ring
    have hx2 : W.toAffine.addX xH xH (W.toAffine.slope xH xH yH yH) = a₁ := by
      rw [hL]
      unfold WeierstrassCurve.Affine.addX
      simp only [W, cubicCurveOver]
      dsimp [xH]
      rw [ha₂, ha₃]
      ring
    have hy2 : W.toAffine.addY xH xH yH (W.toAffine.slope xH xH yH yH) = 0 := by
      unfold WeierstrassCurve.Affine.addY WeierstrassCurve.Affine.negAddY
      rw [hx2, hL]
      simp only [W, cubicCurveOver]
      dsimp [xH, yH]
      ring
    exact (Point.some.injEq _ _ _ _ _ _).mpr ⟨hx2, hy2⟩
  have h2T₁ : (2 : ℕ) • T₁ = 0 := by
    dsimp [T₁]
    rw [two_nsmul, Point.add_self_of_Y_eq (by rw [hnegY, neg_zero])]
  have h2T₂ : (2 : ℕ) • T₂ = 0 := by
    dsimp [T₂]
    rw [two_nsmul, Point.add_self_of_Y_eq (by rw [hnegY, neg_zero])]
  have h4H : (4 : ℕ) • H_pt = 0 := by
    have : (4 : ℕ) = 2 * 2 := rfl
    rw [this, mul_nsmul', h2H, h2T₁]
  have hmod4 : ∀ n : ℕ, (n % 4) • H_pt = n • H_pt := by
    intro n
    conv_rhs => rw [← Nat.div_add_mod n 4]
    rw [add_nsmul, mul_comm, mul_nsmul', h4H, nsmul_zero, zero_add]
  have hmod2 : ∀ n : ℕ, (n % 2) • T₂ = n • T₂ := by
    intro n
    conv_rhs => rw [← Nat.div_add_mod n 2]
    rw [add_nsmul, mul_comm, mul_nsmul', h2T₂, nsmul_zero, zero_add]
  let ψ : ZMod 4 × ZMod 2 →+ W.toAffine.Point :=
    { toFun := fun c ↦ c.1.val • H_pt + c.2.val • T₂
      map_zero' := by simp
      map_add' := fun c₁ c₂ ↦ by
        dsimp
        rw [ZMod.val_add, ZMod.val_add, hmod4, hmod2, add_nsmul, add_nsmul]
        abel }
  have hT₁_ne0 : T₁ ≠ 0 := by dsimp [T₁]; intro h; cases h
  have hT₂_ne0 : T₂ ≠ 0 := by dsimp [T₂]; intro h; cases h
  have hnegT₂ : -T₂ = T₂ := by
    apply add_left_cancel (a := T₂)
    rw [add_neg_cancel, ← two_nsmul, h2T₂]
  have hT₁_ne_T₂ : T₁ ≠ T₂ := by
    intro heq
    dsimp [T₁, T₂] at heq
    injection heq with hx_eq _
    exact h₁₂ hx_eq
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro ⟨i, j⟩ h0
    dsimp [ψ] at h0
    have h20 : (2 : ℕ) • (i.val • H_pt + j.val • T₂) = 0 := by rw [h0, nsmul_zero]
    rw [nsmul_add, ← mul_nsmul', mul_comm 2 i.val, mul_nsmul', h2H,
      ← mul_nsmul', mul_comm 2 j.val, mul_nsmul', h2T₂, nsmul_zero, add_zero] at h20
    fin_cases i <;> fin_cases j
    · rfl
    · change (0 : ℕ) • H_pt + (1 : ℕ) • T₂ = 0 at h0
      rw [zero_nsmul, zero_add, one_nsmul] at h0
      exact (hT₂_ne0 h0).elim
    · change (1 : ℕ) • T₁ = 0 at h20
      rw [one_nsmul] at h20
      exact (hT₁_ne0 h20).elim
    · change (1 : ℕ) • T₁ = 0 at h20
      rw [one_nsmul] at h20
      exact (hT₁_ne0 h20).elim
    · change (2 : ℕ) • H_pt + (0 : ℕ) • T₂ = 0 at h0
      rw [h2H, zero_nsmul, add_zero] at h0
      exact (hT₁_ne0 h0).elim
    · change (2 : ℕ) • H_pt + (1 : ℕ) • T₂ = 0 at h0
      rw [h2H, one_nsmul] at h0
      have h1 : T₁ = -T₂ := eq_neg_of_add_eq_zero_left h0
      rw [hnegT₂] at h1
      exact (hT₁_ne_T₂ h1).elim
    · change (3 : ℕ) • T₁ = 0 at h20
      have h31 : (3 : ℕ) • T₁ = T₁ := by
        have : (3 : ℕ) = 2 + 1 := rfl
        rw [this, add_nsmul, h2T₁, zero_add, one_nsmul]
      rw [h31] at h20
      exact (hT₁_ne0 h20).elim
    · change (3 : ℕ) • T₁ = 0 at h20
      have h31 : (3 : ℕ) • T₁ = T₁ := by
        have : (3 : ℕ) = 2 + 1 := rfl
        rw [this, add_nsmul, h2T₁, zero_add, one_nsmul]
      rw [h31] at h20
      exact (hT₁_ne0 h20).elim
  let e_range : (ZMod 4 × ZMod 2) ≃ ψ.range :=
    Equiv.ofBijective (fun c ↦ ⟨ψ c, ⟨c, rfl⟩⟩)
      ⟨fun c₁ c₂ h ↦ hψ_inj (congrArg Subtype.val h), fun ⟨_, c, rfl⟩ ↦ ⟨c, rfl⟩⟩
  have hcard_range : Nat.card ψ.range = 8 := by
    rw [← Nat.card_congr e_range, Nat.card_eq_fintype_card]
    decide
  have hlag := AddSubgroup.index_mul_card ψ.range
  rw [hcard_range] at hlag
  exact ⟨ψ.range.index, by linarith⟩

end SplitConductorHalvingObstruction

section X024TwistGlobalMinimality

/-- Explicit `ℤ`-integral model witness for `x024AlgTwist q`. -/
theorem x024Twist_isIntegral (q : ℕ) : WeierstrassCurve.IsIntegral ℤ (x024AlgTwist q) := by
  refine ⟨⟨0, -(q : ℤ), 0, -4 * (q : ℤ) ^ 2, 4 * (q : ℤ) ^ 3⟩, ?_⟩
  ext <;> (simp [x024AlgTwist, x024Twist, cubicTwoTorsionCurve, WeierstrassCurve.baseChange,
    WeierstrassCurve.map]; try ring)

/-- **Global Minimality of `x024AlgTwist q`**:
For every prime `q` with `q ≠ 2` and `q ≠ 3` (`Δ = 2^8 · 3^2 · q^6`), `x024AlgTwist q` is already a
global minimal Weierstrass model over `ℤ` (`IsGlobalMinimalModel (x024AlgTwist q)`). -/
theorem x024Twist_isGlobalMinimalModel (q : ℕ) [hq : Fact q.Prime]
    (hq2 : q ≠ 2) (hq3 : q ≠ 3) :
    IsGlobalMinimalModel (x024AlgTwist q) := by
  have _ : NeZero q := ⟨hq.1.ne_zero⟩
  refine isGlobalMinimalModel_of_forall_padicValNat_Δ_lt_twelve (x024AlgTwist q)
    (x024Twist_isIntegral q) (Δ₀ := 2304 * (q : ℤ) ^ 6)
    (by rw [x024AlgTwist_Δ]; push_cast; rfl) ?_
  intro p hp
  let _ : Fact p.Prime := ⟨hp⟩
  have hnatAbs : ((2304 * (q : ℤ) ^ 6 : ℤ)).natAbs = 2304 * q ^ 6 := by
    have hnonneg : (0 : ℤ) ≤ 2304 * (q : ℤ) ^ 6 := by positivity
    have hcast : (((2304 * (q : ℤ) ^ 6 : ℤ).natAbs : ℕ) : ℤ) = ((2304 * q ^ 6 : ℕ) : ℤ) := by
      rw [Int.natAbs_of_nonneg hnonneg]
      push_cast
      ring
    exact Nat.cast_injective hcast
  rw [hnatAbs, padicValNat.mul (by norm_num) (pow_ne_zero 6 hq.1.ne_zero), padicValNat.pow]
  by_cases hpq : p = q
  · subst hpq
    have hnd2304 : ¬ (p ∣ 2304) := by
      intro hd
      have hfactor : 2304 = 2 ^ 8 * 3 ^ 2 := by norm_num
      rw [hfactor] at hd
      rcases hp.dvd_mul.mp hd with hd2 | hd3
      · exact hq2 ((Nat.Prime.eq_one_or_self_of_dvd Nat.prime_two p
          (hp.dvd_of_dvd_pow hd2)).resolve_left hp.ne_one)
      · exact hq3 ((Nat.Prime.eq_one_or_self_of_dvd Nat.prime_three p
          (hp.dvd_of_dvd_pow hd3)).resolve_left hp.ne_one)
    rw [padicValNat.eq_zero_of_not_dvd hnd2304, padicValNat.self hp.one_lt]
    omega
  · have hndq : ¬ (p ∣ q) := fun hd ↦
      hpq ((hq.1.eq_one_or_self_of_dvd p hd).resolve_left hp.ne_one)
    rw [padicValNat.eq_zero_of_not_dvd hndq, mul_zero, add_zero]
    by_contra hge
    have hdvd : p ^ 12 ∣ 2304 :=
      (padicValNat_dvd_iff_le (by norm_num)).mpr (Nat.le_of_not_lt hge)
    have hle : p ^ 12 ≤ 2304 := Nat.le_of_dvd (by norm_num) hdvd
    have h2 : 2 ^ 12 ≤ p ^ 12 := Nat.pow_le_pow_left hp.two_le 12
    omega

end X024TwistGlobalMinimality


/-! ## Section 1: DVR Isomorphism Transport, Minimal `localPolynomial` Unfolding, and `ℤ_[p]` ↔ `adicCompletion` Bridge -/

section DvrEquivAndPadicEulerFactorBridge

/-- Over any field `F`, a quadratic polynomial `C a * X ^ 2 + C b * X - C d` with `a ≠ 0` splits in
`F[X]` if and only if there exists `x : F` such that `a * x ^ 2 + b * x - d = 0`. -/
theorem quadratic_splits_iff_exists_root {F : Type*} [Field F] {a b d : F} (ha : a ≠ 0) :
    Splits (C a * X ^ 2 + C b * X - C d) ↔ ∃ x : F, a * x ^ 2 + b * x - d = 0 := by
  let P : F[X] := C a * X ^ 2 + C b * X - C d
  have hdeg : P.degree = 2 := by
    dsimp [P]
    rw [sub_eq_add_neg, add_assoc]
    have hd1 : (C a * X ^ 2 : F[X]).degree = 2 :=
      Polynomial.degree_C_mul_X_pow 2 ha
    have hd2 : (C b * X + -C d : F[X]).degree < (C a * X ^ 2 : F[X]).degree := by
      rw [hd1]
      refine (Polynomial.degree_add_le _ _).trans_lt (max_lt ?_ ?_)
      · exact (Polynomial.degree_C_mul_X_le b).trans_lt (by decide)
      · rw [Polynomial.degree_neg]
        exact Polynomial.degree_C_le.trans_lt (by decide)
    rw [Polynomial.degree_add_eq_left_of_degree_lt hd2, hd1]
  constructor
  · intro hsp
    have hne : P.degree ≠ 0 := by rw [hdeg]; decide
    obtain ⟨x, hx⟩ := hsp.exists_eval_eq_zero hne
    refine ⟨x, ?_⟩
    simpa [P] using hx
  · rintro ⟨x₀, hx₀⟩
    have hfac : P = C a * ((X - C x₀) * (X - C (-(x₀ + a⁻¹ * b)))) := by
      have hd_eq : C d = C (a * x₀ ^ 2 + b * x₀) := by
        congr 1; linear_combination -hx₀
      have ha_inv : C a * C a⁻¹ = (1 : F[X]) := by
        rw [← map_mul, mul_inv_cancel₀ ha, map_one]
      dsimp [P]
      rw [hd_eq]
      simp only [map_add, map_mul, map_pow, map_neg]
      calc C a * X ^ 2 + C b * X - (C a * C x₀ ^ 2 + C b * C x₀)
          = C a * (X ^ 2 - C x₀ ^ 2) + (C a * C a⁻¹) * C b * (X - C x₀) := by
              rw [ha_inv, one_mul]; ring
        _ = C a * ((X - C x₀) * (X - -(C x₀ + C a⁻¹ * C b))) := by ring
    change P.Splits
    rw [hfac]
    exact Splits.mul (Splits.C a) (Splits.mul (Splits.X_sub_C x₀) (Splits.X_sub_C _))

section MinimalLocalPolynomial

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- If `W₁, W₂ : WeierstrassCurve K` are both `R`-minimal and `W₂ = C • W₁` with `W₁.Δ ≠ 0`, then
`C` lifts to an `R`-integral variable change `CR : VariableChange R` (`CR.baseChange K = C`). -/
theorem dvr_exists_integral_variableChange_of_isMinimal
    {W₁ W₂ : WeierstrassCurve K} [hmin₁ : WeierstrassCurve.IsMinimal R W₁]
    [hmin₂ : WeierstrassCurve.IsMinimal R W₂] (hΔ : W₁.Δ ≠ 0)
    {C : VariableChange K} (hC : C • W₁ = W₂) :
    ∃ CR : VariableChange R, CR.baseChange K = C := by
  let v := (IsDiscreteValuationRing.maximalIdeal R).valuation K
  have hle₁ : WeierstrassCurve.valuation_Δ_aux R W₂ ≤ WeierstrassCurve.valuation_Δ_aux R W₁ := by
    have hmax₁ := hmin₁.val_Δ_maximal
    have hIntC : WeierstrassCurve.IsIntegral R (C • W₁) := hC ▸ inferInstance
    by_contra hnot
    push Not at hnot
    have h1 := hmax₁.2 hIntC (by
      dsimp only
      simpa only [one_smul, hC] using hnot.le)
    dsimp only at h1
    rw [one_smul, hC] at h1
    exact hnot.not_ge h1
  have hle₂ : WeierstrassCurve.valuation_Δ_aux R W₁ ≤ WeierstrassCurve.valuation_Δ_aux R W₂ := by
    have hmax₂ := hmin₂.val_Δ_maximal
    have hCinv : C⁻¹ • W₂ = W₁ := by rw [← hC, inv_smul_smul]
    have hIntC : WeierstrassCurve.IsIntegral R (C⁻¹ • W₂) := hCinv ▸ inferInstance
    by_contra hnot
    push Not at hnot
    have h2 := hmax₂.2 hIntC (by
      dsimp only
      simpa only [one_smul, hCinv] using hnot.le)
    dsimp only at h2
    rw [one_smul, hCinv] at h2
    exact hnot.not_ge h2
  have hv_aux := le_antisymm hle₁ hle₂
  have hv_eq : v W₂.Δ = v W₁.Δ := by
    have hval := congrArg Subtype.val hv_aux
    rwa [WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral R W₂,
      WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral R W₁] at hval
  rw [← hC, WeierstrassCurve.variableChange_Δ, Units.val_inv_eq_inv_val,
    Valuation.map_mul, map_pow, map_inv₀] at hv_eq
  have hvΔ_ne : v W₁.Δ ≠ 0 := (Valuation.ne_zero_iff v).mpr hΔ
  have hu12 : (v (C.u : K))⁻¹ ^ 12 = 1 := by
    have hmul : (v (C.u : K))⁻¹ ^ 12 * v W₁.Δ = 1 * v W₁.Δ := by rw [one_mul, hv_eq]
    exact mul_right_cancel₀ hvΔ_ne hmul
  have hu_pos : 0 < v (C.u : K) :=
    zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr C.u.ne_zero)
  have hu_eq1 : v (C.u : K) = 1 := by
    have hpow12 : v (C.u : K) ^ 12 = 1 := by
      rw [inv_pow] at hu12
      exact inv_eq_one.mp hu12
    rcases lt_trichotomy (v (C.u : K)) 1 with hlt | heq | hgt
    · have hlt12 : v (C.u : K) ^ 12 < 1 := pow_lt_one₀ hu_pos.le hlt (by decide)
      exact absurd hpow12 hlt12.ne
    · exact heq
    · have hgt12 : 1 < v (C.u : K) ^ 12 := one_lt_pow₀ hgt (by decide)
      exact absurd hpow12 hgt12.ne'
  have hmem : (C.u : K) ∈ MonoidHom.mker v := hu_eq1
  rw [IsDiscreteValuationRing.mker_valuation_eq_isUnitSubmonoid] at hmem
  obtain ⟨u₀, hu₀_mem, hu₀_eq⟩ := hmem
  have hu₀_unit : IsUnit u₀ := hu₀_mem
  exact WeierstrassCurve.variableChange_integral_of_u_integral hC
    (u := hu₀_unit.unit) (by rw [IsUnit.unit_spec]; exact hu₀_eq)

/-- An `R`-integral variable change `CR : VariableChange R` commutes with `integralModel R` and
`reduction R`, preserving residue point counts and all reduction-type classes. -/
theorem dvr_reduction_and_classes_of_integral_variableChange
    {W₁ W₂ : WeierstrassCurve K} [WeierstrassCurve.IsMinimal R W₁]
    [WeierstrassCurve.IsMinimal R W₂] (CR : VariableChange R)
    (hCR : CR.baseChange K • W₁ = W₂) :
    Nat.card (W₂.reduction R).toAffine.Point = Nat.card (W₁.reduction R).toAffine.Point ∧
    (W₂.HasGoodReduction R ↔ W₁.HasGoodReduction R) ∧
    (W₂.HasMultiplicativeReduction R ↔ W₁.HasMultiplicativeReduction R) ∧
    (W₂.HasSplitMultiplicativeReduction R ↔ W₁.HasSplitMultiplicativeReduction R) := by
  let v := (IsDiscreteValuationRing.maximalIdeal R).valuation K
  have hu_unit : v ((CR.baseChange K).u : K) = 1 := by
    have hmap : ((CR.baseChange K).u : K) = algebraMap R K (CR.u : R) := rfl
    rw [hmap]
    have hmem : algebraMap R K (CR.u : R) ∈ (IsUnit.submonoid R).map (algebraMap R K) :=
      ⟨(CR.u : R), CR.u.isUnit, rfl⟩
    rw [← IsDiscreteValuationRing.mker_valuation_eq_isUnitSubmonoid] at hmem
    exact hmem
  have hvΔ : v W₂.Δ = v W₁.Δ := by
    rw [← hCR, WeierstrassCurve.variableChange_Δ, Units.val_inv_eq_inv_val,
      Valuation.map_mul, map_pow, map_inv₀, hu_unit, inv_one, one_pow, one_mul]
  have hvc₄ : v W₂.c₄ = v W₁.c₄ := by
    rw [← hCR, WeierstrassCurve.variableChange_c₄, Units.val_inv_eq_inv_val,
      Valuation.map_mul, map_pow, map_inv₀, hu_unit, inv_one, one_pow, one_mul]
  have hIM : W₂.integralModel R = CR • (W₁.integralModel R) := by
    have hinj := IsFractionRing.injective R K
    have hbc : ((CR • W₁.integralModel R).baseChange K) = W₂ := by
      rw [← hCR]
      have hW₁_eq : (W₁.integralModel R).baseChange K = W₁ := by
        ext <;> simp [WeierstrassCurve.baseChange,
          WeierstrassCurve.integralModel_a₁_eq, WeierstrassCurve.integralModel_a₂_eq,
          WeierstrassCurve.integralModel_a₃_eq, WeierstrassCurve.integralModel_a₄_eq,
          WeierstrassCurve.integralModel_a₆_eq]
      conv_rhs => rw [← hW₁_eq]
      ext <;> simp [WeierstrassCurve.baseChange, WeierstrassCurve.variableChange_def,
        VariableChange.baseChange, map_ofNat]
    ext <;> apply hinj
    · simpa [WeierstrassCurve.baseChange, WeierstrassCurve.integralModel_a₁_eq] using
        (congrArg WeierstrassCurve.a₁ hbc).symm
    · simpa [WeierstrassCurve.baseChange, WeierstrassCurve.integralModel_a₂_eq] using
        (congrArg WeierstrassCurve.a₂ hbc).symm
    · simpa [WeierstrassCurve.baseChange, WeierstrassCurve.integralModel_a₃_eq] using
        (congrArg WeierstrassCurve.a₃ hbc).symm
    · simpa [WeierstrassCurve.baseChange, WeierstrassCurve.integralModel_a₄_eq] using
        (congrArg WeierstrassCurve.a₄ hbc).symm
    · simpa [WeierstrassCurve.baseChange, WeierstrassCurve.integralModel_a₆_eq] using
        (congrArg WeierstrassCurve.a₆ hbc).symm
  have hred : W₂.reduction R = (CR.map (IsLocalRing.residue R)) • (W₁.reduction R) := by
    unfold WeierstrassCurve.reduction
    rw [hIM]
    ext <;> simp [WeierstrassCurve.variableChange_def, VariableChange.map, map_ofNat]
  have hcard : Nat.card (W₂.reduction R).toAffine.Point =
      Nat.card (W₁.reduction R).toAffine.Point := by
    rw [hred]
    exact Nat.card_congr
      (variableChangePointEquiv (CR.map (IsLocalRing.residue R)) (W₁.reduction R)).toEquiv
  have hgood : W₂.HasGoodReduction R ↔ W₁.HasGoodReduction R := by
    rw [WeierstrassCurve.hasGoodReduction_iff, WeierstrassCurve.hasGoodReduction_iff, hvΔ]
    exact ⟨fun h ↦ ⟨‹_›, h.2⟩, fun h ↦ ⟨‹_›, h.2⟩⟩
  have hmult : W₂.HasMultiplicativeReduction R ↔ W₁.HasMultiplicativeReduction R := by
    rw [WeierstrassCurve.hasMultiplicativeReduction_iff,
      WeierstrassCurve.hasMultiplicativeReduction_iff, hvΔ, hvc₄]
    exact ⟨fun h ↦ ⟨‹_›, h.2.1, h.2.2⟩, fun h ↦ ⟨‹_›, h.2.1, h.2.2⟩⟩
  refine ⟨hcard, hgood, hmult, ?_⟩
  rw [WeierstrassCurve.hasSplitMultiplicativeReduction_iff,
    WeierstrassCurve.hasSplitMultiplicativeReduction_iff]
  let I₁ := W₁.integralModel R
  let I₂ := W₂.integralModel R
  let res := IsLocalRing.residue R
  have hc₄_ne : ∀ {I : WeierstrassCurve R},
      v (algebraMap R K I.c₄) = 1 → res I.c₄ ≠ 0 := by
    intro I hv1 h0
    rw [IsLocalRing.residue_eq_zero_iff] at h0
    have hlt : v (algebraMap R K I.c₄) < 1 :=
      (valuation_lt_one_iff_mem (IsDiscreteValuationRing.maximalIdeal R) I.c₄).mpr h0
    exact hlt.ne hv1
  let u_bar : IsLocalRing.ResidueField R := res (CR.u : R)
  let s_bar : IsLocalRing.ResidueField R := res CR.s
  have hu_inv_mul : u_bar * res (↑(CR.u⁻¹) : R) = 1 := by
    change res (CR.u : R) * res (↑(CR.u⁻¹) : R) = 1
    rw [← map_mul, Units.mul_inv, map_one]
  have hu_bar_ne : u_bar ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hu_inv_mul
    exact zero_ne_one hu_inv_mul
  have hu_inv_eq : res (↑(CR.u⁻¹) : R) = u_bar⁻¹ :=
    eq_inv_of_mul_eq_one_right hu_inv_mul
  have hc₄_def : res I₁.c₄ = res I₁.b₂ ^ 2 - 24 * res I₁.b₄ := by
    simp [WeierstrassCurve.c₄, map_ofNat]
  have hquad_rel : ∀ x : IsLocalRing.ResidueField R,
      u_bar ^ 6 *
        (res I₂.c₄ * x ^ 2 + res (I₂.a₁ * I₂.c₄) * x -
          res (54 * I₂.b₆ - 3 * I₂.b₂ * I₂.b₄ + I₂.a₂ * I₂.c₄)) =
      res I₁.c₄ * (u_bar * x + s_bar) ^ 2 +
        res (I₁.a₁ * I₁.c₄) * (u_bar * x + s_bar) -
        res (54 * I₁.b₆ - 3 * I₁.b₂ * I₁.b₄ + I₁.a₂ * I₁.c₄) := by
    intro x
    have hI₂_eq : I₂ = CR • I₁ := hIM
    dsimp [I₂] at hI₂_eq ⊢
    rw [hI₂_eq]
    simp only [WeierstrassCurve.variableChange_c₄, WeierstrassCurve.variableChange_a₁,
      WeierstrassCurve.variableChange_a₂, WeierstrassCurve.variableChange_b₂,
      WeierstrassCurve.variableChange_b₄, WeierstrassCurve.variableChange_b₆,
      map_mul, map_add, map_sub, map_pow, map_ofNat, hu_inv_eq, hc₄_def]
    dsimp [s_bar]
    field_simp [hu_bar_ne]
    ring
  have hmap_poly : ∀ (I : WeierstrassCurve R),
      Polynomial.map (algebraMap R (IsLocalRing.ResidueField R))
        (C I.c₄ * X ^ 2 + C (I.a₁ * I.c₄) * X -
          C (54 * I.b₆ - 3 * I.b₂ * I.b₄ + I.a₂ * I.c₄)) =
      C (res I.c₄) * X ^ 2 + C (res (I.a₁ * I.c₄)) * X -
        C (res (54 * I.b₆ - 3 * I.b₂ * I.b₄ + I.a₂ * I.c₄)) := by
    intro I
    change Polynomial.map res _ = _
    simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_C, Polynomial.map_X]
  constructor
  · rintro ⟨hm₂, hsp₂⟩
    have hm₁ := hmult.mp hm₂
    refine ⟨hm₁, ?_⟩
    have hc₁ : res I₁.c₄ ≠ 0 :=
      hc₄_ne (by simpa [I₁, WeierstrassCurve.integralModel_c₄_eq] using hm₁.multiplicativeReduction)
    have hc₂ : res I₂.c₄ ≠ 0 :=
      hc₄_ne (by simpa [I₂, WeierstrassCurve.integralModel_c₄_eq] using hm₂.multiplicativeReduction)
    rw [hmap_poly I₂, quadratic_splits_iff_exists_root hc₂] at hsp₂
    rw [hmap_poly I₁, quadratic_splits_iff_exists_root hc₁]
    obtain ⟨x₂, hx₂⟩ := hsp₂
    refine ⟨u_bar * x₂ + s_bar, ?_⟩
    rw [← hquad_rel x₂, hx₂, mul_zero]
  · rintro ⟨hm₁, hsp₁⟩
    have hm₂ := hmult.mpr hm₁
    refine ⟨hm₂, ?_⟩
    have hc₁ : res I₁.c₄ ≠ 0 :=
      hc₄_ne (by simpa [I₁, WeierstrassCurve.integralModel_c₄_eq] using hm₁.multiplicativeReduction)
    have hc₂ : res I₂.c₄ ≠ 0 :=
      hc₄_ne (by simpa [I₂, WeierstrassCurve.integralModel_c₄_eq] using hm₂.multiplicativeReduction)
    rw [hmap_poly I₁, quadratic_splits_iff_exists_root hc₁] at hsp₁
    rw [hmap_poly I₂, quadratic_splits_iff_exists_root hc₂]
    obtain ⟨x₁, hx₁⟩ := hsp₁
    let x₂ : IsLocalRing.ResidueField R := u_bar⁻¹ * (x₁ - s_bar)
    refine ⟨x₂, ?_⟩
    have hx_sub : u_bar * x₂ + s_bar = x₁ := by
      dsimp [x₂]
      rw [← mul_assoc, mul_inv_cancel₀ hu_bar_ne, one_mul, sub_add_cancel]
    have hmul0 : u_bar ^ 6 *
        (res I₂.c₄ * x₂ ^ 2 + res (I₂.a₁ * I₂.c₄) * x₂ -
          res (54 * I₂.b₆ - 3 * I₂.b₂ * I₂.b₄ + I₂.a₂ * I₂.c₄)) = 0 := by
      rw [hquad_rel x₂, hx_sub, hx₁]
    exact (mul_eq_zero.mp hmul0).resolve_left (pow_ne_zero 6 hu_bar_ne)

private theorem localPolyBranch_congr {g₁ g₂ s₁ s₂ m₁ m₂ : Prop} {q a₁ a₂ : ℤ}
    (ha : a₁ = a₂) (hg : g₁ ↔ g₂) (hs : s₁ ↔ s₂) (hm : m₁ ↔ m₂) :
    (if g₁ then (1 - C a₁ * X + C q * X ^ 2 : ℤ[X])
     else if s₁ then 1 - X
     else if m₁ then 1 + X
     else 1) =
    (if g₂ then 1 - C a₂ * X + C q * X ^ 2
     else if s₂ then 1 - X
     else if m₂ then 1 + X
     else 1) := by
  by_cases h₂ : g₂
  · rw [ite_eq_left (hg.mpr h₂), ite_eq_left h₂, ha]
  · rw [ite_eq_right (fun h₁ ↦ h₂ (hg.mp h₁)), ite_eq_right h₂]
    by_cases hs₂ : s₂
    · rw [ite_eq_left (hs.mpr hs₂), ite_eq_left hs₂]
    · rw [ite_eq_right (fun hs₁ ↦ hs₂ (hs.mp hs₁)), ite_eq_right hs₂]
      by_cases hm₂ : m₂
      · rw [ite_eq_left (hm.mpr hm₂), ite_eq_left hm₂]
      · rw [ite_eq_right (fun hm₁ ↦ hm₂ (hm.mp hm₁)), ite_eq_right hm₂]

/-- **Direct Unfolding of `WeierstrassCurve.localPolynomial` on Any `R`-Minimal Curve**:
Eliminates the nonconstructive `W.minimal R` choice whenever `[WeierstrassCurve.IsMinimal R W]`
and `W.Δ ≠ 0`. -/
theorem dvr_localPolynomial_eq_of_isMinimal (W : WeierstrassCurve K)
    [WeierstrassCurve.IsMinimal R W] (hΔ : W.Δ ≠ 0) :
    W.localPolynomial R =
      let q : ℤ := Nat.card (IsLocalRing.ResidueField R)
      let a : ℤ := q + 1 - Nat.card (W.reduction R).toAffine.Point
      if W.HasGoodReduction R then 1 - C a * X + C q * X ^ 2
      else if W.HasSplitMultiplicativeReduction R then 1 - X
      else if W.HasMultiplicativeReduction R then 1 + X
      else 1 := by
  let C₀ := (W.exists_isMinimal R).choose
  have hmin_def : C₀ • W = W.minimal R := rfl
  obtain ⟨CR, hCR⟩ := dvr_exists_integral_variableChange_of_isMinimal R hΔ hmin_def
  have hCR_smul : CR.baseChange K • W = W.minimal R := by rw [hCR]; exact hmin_def
  obtain ⟨hcard, hgood, hmult, hsplit⟩ :=
    dvr_reduction_and_classes_of_integral_variableChange R CR hCR_smul
  unfold WeierstrassCurve.localPolynomial
  exact localPolyBranch_congr (by rw [hcard]) hgood hsplit hmult

/-- Invariance of `WeierstrassCurve.localPolynomial R` under any `C : VariableChange K` when
`W.Δ ≠ 0`. -/
theorem dvr_localPolynomial_variableChange (W : WeierstrassCurve K) (hΔ : W.Δ ≠ 0)
    (C : VariableChange K) :
    (C • W).localPolynomial R = W.localPolynomial R := by
  let W₁ := W.minimal R
  let W₂ := (C • W).minimal R
  have hW₁_eq : W₁ = (W.exists_isMinimal R).choose • W := rfl
  have hW₂_eq : W₂ = ((C • W).exists_isMinimal R).choose • (C • W) := rfl
  have hΔ₁ : W₁.Δ ≠ 0 := by
    rw [hW₁_eq, WeierstrassCurve.variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero 12 (Units.ne_zero _)) hΔ
  have hrel : (((C • W).exists_isMinimal R).choose * C * (W.exists_isMinimal R).choose⁻¹) • W₁ = W₂ := by
    rw [hW₂_eq, hW₁_eq, smul_smul, smul_smul]
    simp [mul_assoc]
  obtain ⟨CR, hCR⟩ := dvr_exists_integral_variableChange_of_isMinimal R hΔ₁ hrel
  have hCR_smul : CR.baseChange K • W₁ = W₂ := by rw [hCR]; exact hrel
  obtain ⟨hcard, hgood, hmult, hsplit⟩ :=
    dvr_reduction_and_classes_of_integral_variableChange R CR hCR_smul
  unfold WeierstrassCurve.localPolynomial
  exact localPolyBranch_congr (by change _ - (Nat.card (W₂.reduction R).toAffine.Point : ℤ) =
    _ - (Nat.card (W₁.reduction R).toAffine.Point : ℤ); rw [hcard]) hgood hsplit hmult

end MinimalLocalPolynomial

section DvrTransport

variable {R₁ R₂ K₁ K₂ : Type*}
  [CommRing R₁] [IsDomain R₁] [IsDiscreteValuationRing R₁]
  [CommRing R₂] [IsDomain R₂] [IsDiscreteValuationRing R₂]
  [Field K₁] [Algebra R₁ K₁] [IsFractionRing R₁ K₁]
  [Field K₂] [Algebra R₂ K₂] [IsFractionRing R₂ K₂]

/-- A ring isomorphism `eR : R₁ ≃+* R₂` between local rings preserves membership in the maximal ideal. -/
theorem dvrEquiv_mem_maximalIdeal_iff (eR : R₁ ≃+* R₂) (r : R₁) :
    eR r ∈ IsLocalRing.maximalIdeal R₂ ↔ r ∈ IsLocalRing.maximalIdeal R₁ := by
  simp only [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  exact not_congr ⟨fun hu ↦ by simpa using hu.map eR.symm.toRingHom,
    fun hu ↦ hu.map eR.toRingHom⟩

/-- Canonical residue-field ring isomorphism `ResidueField R₁ ≃+* ResidueField R₂` induced by a
ring isomorphism `eR : R₁ ≃+* R₂`. -/
def dvrResidueRingEquiv (eR : R₁ ≃+* R₂) :
    IsLocalRing.ResidueField R₁ ≃+* IsLocalRing.ResidueField R₂ :=
  let φ : R₁ →+* IsLocalRing.ResidueField R₂ := (IsLocalRing.residue R₂).comp eR.toRingHom
  have hker : RingHom.ker φ = IsLocalRing.maximalIdeal R₁ := by
    ext r
    rw [RingHom.mem_ker]
    change IsLocalRing.residue R₂ (eR r) = 0 ↔ r ∈ IsLocalRing.maximalIdeal R₁
    rw [IsLocalRing.residue_eq_zero_iff, dvrEquiv_mem_maximalIdeal_iff]
  have hsurj : Function.Surjective φ :=
    (Ideal.Quotient.mk_surjective).comp eR.surjective
  (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)

@[simp]
theorem dvrResidueRingEquiv_residue (eR : R₁ ≃+* R₂) (r : R₁) :
    dvrResidueRingEquiv eR (IsLocalRing.residue R₁ r) = IsLocalRing.residue R₂ (eR r) :=
  rfl

/-- Compatible DVR and fraction-field ring isomorphisms `(eR, eK)` preserve the discrete valuation
`(IsDiscreteValuationRing.maximalIdeal R).valuation K` identically. -/
theorem dvrValuation_map_eq (eR : R₁ ≃+* R₂) (eK : K₁ ≃+* K₂)
    (hcomm : ∀ r : R₁, algebraMap R₂ K₂ (eR r) = eK (algebraMap R₁ K₁ r)) :
    ∀ x : K₁,
      ((IsDiscreteValuationRing.maximalIdeal R₂).valuation K₂) (eK x) =
        ((IsDiscreteValuationRing.maximalIdeal R₁).valuation K₁) x := by
  obtain ⟨ϖ₁, hϖ₁⟩ := exists_irreducible R₁
  have hϖ₂ : Irreducible (eR ϖ₁) :=
    (MulEquiv.irreducible_iff eR.toMulEquiv).mpr hϖ₁
  have hint : ∀ r : R₁,
      (IsDiscreteValuationRing.maximalIdeal R₂).intValuation (eR r) =
        (IsDiscreteValuationRing.maximalIdeal R₁).intValuation r := by
    intro r
    by_cases hr : r = 0
    · subst hr; simp
    · obtain ⟨n, u, rfl⟩ := eq_unit_mul_pow_irreducible hr hϖ₁
      have hu₁ : (IsDiscreteValuationRing.maximalIdeal R₁).intValuation (u : R₁) = 1 :=
        intValuation_eq_one_iff.mpr (by
          change (u : R₁) ∉ IsLocalRing.maximalIdeal R₁
          rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]
          exact u.isUnit)
      have hu₂ : (IsDiscreteValuationRing.maximalIdeal R₂).intValuation (eR (u : R₁)) = 1 :=
        intValuation_eq_one_iff.mpr (by
          change eR (u : R₁) ∉ IsLocalRing.maximalIdeal R₂
          rw [dvrEquiv_mem_maximalIdeal_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]
          exact u.isUnit)
      have hp₁ : (IsDiscreteValuationRing.maximalIdeal R₁).intValuation ϖ₁ = WithZero.exp (-1 : ℤ) :=
        (IsDiscreteValuationRing.maximalIdeal R₁).intValuation_singleton hϖ₁.ne_zero
          hϖ₁.maximalIdeal_eq
      have hp₂ : (IsDiscreteValuationRing.maximalIdeal R₂).intValuation (eR ϖ₁) = WithZero.exp (-1 : ℤ) :=
        (IsDiscreteValuationRing.maximalIdeal R₂).intValuation_singleton hϖ₂.ne_zero
          hϖ₂.maximalIdeal_eq
      rw [map_mul, map_pow, Valuation.map_mul, Valuation.map_mul, map_pow, map_pow,
        hu₁, hu₂, hp₁, hp₂]
  intro x
  obtain ⟨a, b, hb, hfrac⟩ := IsFractionRing.div_surjective R₁ x
  rw [← hfrac, map_div₀, ← hcomm a, ← hcomm b, Valuation.map_div, Valuation.map_div,
    valuation_of_algebraMap, valuation_of_algebraMap,
    valuation_of_algebraMap, valuation_of_algebraMap, hint a, hint b]

omit [IsDomain R₁] [IsDiscreteValuationRing R₁] [IsDomain R₂] [IsDiscreteValuationRing R₂]
  [IsFractionRing R₁ K₁] [IsFractionRing R₂ K₂] in
/-- Transport of `WeierstrassCurve.IsIntegral` across compatible DVR/field ring isomorphisms. -/
theorem dvrWeierstrass_isIntegral_map_iff (eR : R₁ ≃+* R₂) (eK : K₁ ≃+* K₂)
    (hcomm : ∀ r : R₁, algebraMap R₂ K₂ (eR r) = eK (algebraMap R₁ K₁ r))
    (W : WeierstrassCurve K₁) :
    WeierstrassCurve.IsIntegral R₂ (W.map eK.toRingHom) ↔ WeierstrassCurve.IsIntegral R₁ W := by
  constructor
  · rintro ⟨W₂, hW₂⟩
    refine ⟨W₂.map eR.symm.toRingHom, ?_⟩
    have hcomm' : ∀ r₂ : R₂, algebraMap R₁ K₁ (eR.symm r₂) = eK.symm (algebraMap R₂ K₂ r₂) := by
      intro r₂
      apply eK.injective
      rw [← hcomm, eR.apply_symm_apply, eK.apply_symm_apply]
    have h1 := congrArg (fun W' ↦ W'.map eK.symm.toRingHom) hW₂
    ext
    · simpa [WeierstrassCurve.baseChange, WeierstrassCurve.map_map, hcomm'] using
        congrArg WeierstrassCurve.a₁ h1
    · simpa [WeierstrassCurve.baseChange, WeierstrassCurve.map_map, hcomm'] using
        congrArg WeierstrassCurve.a₂ h1
    · simpa [WeierstrassCurve.baseChange, WeierstrassCurve.map_map, hcomm'] using
        congrArg WeierstrassCurve.a₃ h1
    · simpa [WeierstrassCurve.baseChange, WeierstrassCurve.map_map, hcomm'] using
        congrArg WeierstrassCurve.a₄ h1
    · simpa [WeierstrassCurve.baseChange, WeierstrassCurve.map_map, hcomm'] using
        congrArg WeierstrassCurve.a₆ h1
  · rintro ⟨W₁, rfl⟩
    refine ⟨W₁.map eR.toRingHom, ?_⟩
    ext <;> simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_map, hcomm]

/-- Transport of `WeierstrassCurve.valuation_Δ_aux` across compatible DVR/field ring isomorphisms. -/
theorem dvrWeierstrass_valuation_Δ_aux_map_eq (eR : R₁ ≃+* R₂) (eK : K₁ ≃+* K₂)
    (hcomm : ∀ r : R₁, algebraMap R₂ K₂ (eR r) = eK (algebraMap R₁ K₁ r))
    (W : WeierstrassCurve K₁) :
    WeierstrassCurve.valuation_Δ_aux R₂ (W.map eK.toRingHom) =
      WeierstrassCurve.valuation_Δ_aux R₁ W := by
  by_cases hInt : WeierstrassCurve.IsIntegral R₁ W
  · have hInt₂ : WeierstrassCurve.IsIntegral R₂ (W.map eK.toRingHom) :=
      (dvrWeierstrass_isIntegral_map_iff eR eK hcomm W).mpr hInt
    apply Subtype.ext
    rw [WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral R₂ (W.map eK.toRingHom),
      WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral R₁ W,
      WeierstrassCurve.map_Δ]
    exact dvrValuation_map_eq eR eK hcomm W.Δ
  · have hInt₂ : ¬ WeierstrassCurve.IsIntegral R₂ (W.map eK.toRingHom) :=
      fun h ↦ hInt ((dvrWeierstrass_isIntegral_map_iff eR eK hcomm W).mp h)
    unfold WeierstrassCurve.valuation_Δ_aux
    rw [dite_eq_right_of_eq_false (eq_false hInt), dite_eq_right_of_eq_false (eq_false hInt₂)]

/-- Transport of `VariableChange` smul under a ring homomorphism. -/
theorem weierstrass_map_variableChange_smul {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (C : VariableChange A) (W : WeierstrassCurve A) :
    (C.map f) • (W.map f) = (C • W).map f := by
  ext <;> simp [WeierstrassCurve.variableChange_def, VariableChange.map, map_ofNat]

/-- Transport of `WeierstrassCurve.IsMinimal` across compatible DVR/field ring isomorphisms. -/
theorem dvrWeierstrass_isMinimal_map_iff (eR : R₁ ≃+* R₂) (eK : K₁ ≃+* K₂)
    (hcomm : ∀ r : R₁, algebraMap R₂ K₂ (eR r) = eK (algebraMap R₁ K₁ r))
    (W : WeierstrassCurve K₁) :
    WeierstrassCurve.IsMinimal R₂ (W.map eK.toRingHom) ↔ WeierstrassCurve.IsMinimal R₁ W := by
  have hsmul : ∀ (C : VariableChange K₁),
      (C.map eK.toRingHom) • (W.map eK.toRingHom) = (C • W).map eK.toRingHom :=
    fun C ↦ weierstrass_map_variableChange_smul eK.toRingHom C W
  have hsmul_symm : ∀ (C₂ : VariableChange K₂),
      C₂ • (W.map eK.toRingHom) = ((C₂.map eK.symm.toRingHom) • W).map eK.toRingHom := by
    intro C₂
    have hC : (C₂.map eK.symm.toRingHom).map eK.toRingHom = C₂ := by
      ext <;> simp [VariableChange.map]
    rw [← hsmul, hC]
  rw [WeierstrassCurve.isMinimal_iff, WeierstrassCurve.isMinimal_iff]
  constructor
  · intro hmax₂
    refine ⟨?_, ?_⟩
    · dsimp only
      rw [one_smul]
      have h1 := hmax₂.1
      dsimp only at h1
      rw [one_smul] at h1
      exact (dvrWeierstrass_isIntegral_map_iff eR eK hcomm W).mp h1
    · intro C hIntC hle
      dsimp only at hIntC hle ⊢
      have hIntC₂ : WeierstrassCurve.IsIntegral R₂ ((C.map eK.toRingHom) • (W.map eK.toRingHom)) := by
        rw [hsmul]
        exact (dvrWeierstrass_isIntegral_map_iff eR eK hcomm (C • W)).mpr hIntC
      have hle₂ : WeierstrassCurve.valuation_Δ_aux R₂ ((1 : VariableChange K₂) • W.map eK.toRingHom) ≤
          WeierstrassCurve.valuation_Δ_aux R₂ ((C.map eK.toRingHom) • W.map eK.toRingHom) := by
        rw [one_smul, hsmul, dvrWeierstrass_valuation_Δ_aux_map_eq eR eK hcomm W,
          dvrWeierstrass_valuation_Δ_aux_map_eq eR eK hcomm (C • W)]
        simpa only [one_smul] using hle
      have hres := hmax₂.2 hIntC₂ hle₂
      dsimp only at hres
      rw [one_smul, hsmul, dvrWeierstrass_valuation_Δ_aux_map_eq eR eK hcomm W,
        dvrWeierstrass_valuation_Δ_aux_map_eq eR eK hcomm (C • W)] at hres
      simpa only [one_smul] using hres
  · intro hmax₁
    refine ⟨?_, ?_⟩
    · dsimp only
      rw [one_smul]
      have h1 := hmax₁.1
      dsimp only at h1
      rw [one_smul] at h1
      exact (dvrWeierstrass_isIntegral_map_iff eR eK hcomm W).mpr h1
    · intro C₂ hIntC₂ hle₂
      dsimp only at hIntC₂ hle₂ ⊢
      let C₁ := C₂.map eK.symm.toRingHom
      have hIntC₁ : WeierstrassCurve.IsIntegral R₁ (C₁ • W) := by
        rw [hsmul_symm C₂] at hIntC₂
        exact (dvrWeierstrass_isIntegral_map_iff eR eK hcomm (C₁ • W)).mp hIntC₂
      have hle₁ : WeierstrassCurve.valuation_Δ_aux R₁ ((1 : VariableChange K₁) • W) ≤
          WeierstrassCurve.valuation_Δ_aux R₁ (C₁ • W) := by
        rw [one_smul, hsmul_symm C₂, dvrWeierstrass_valuation_Δ_aux_map_eq eR eK hcomm W,
          dvrWeierstrass_valuation_Δ_aux_map_eq eR eK hcomm (C₁ • W)] at hle₂
        simpa only [one_smul] using hle₂
      have hres := hmax₁.2 hIntC₁ hle₁
      dsimp only at hres
      rw [one_smul, hsmul_symm C₂, dvrWeierstrass_valuation_Δ_aux_map_eq eR eK hcomm W,
        dvrWeierstrass_valuation_Δ_aux_map_eq eR eK hcomm (C₁ • W)]
      simpa only [one_smul] using hres

omit [IsDomain R₁] [IsDiscreteValuationRing R₁] [IsDomain R₂] [IsDiscreteValuationRing R₂]
  [IsFractionRing R₁ K₁] in
/-- Transport of `integralModel` across compatible DVR/field ring isomorphisms. -/
theorem dvrWeierstrass_integralModel_map (eR : R₁ ≃+* R₂) (eK : K₁ ≃+* K₂)
    (hcomm : ∀ r : R₁, algebraMap R₂ K₂ (eR r) = eK (algebraMap R₁ K₁ r))
    (W : WeierstrassCurve K₁) [WeierstrassCurve.IsIntegral R₁ W] :
    letI : WeierstrassCurve.IsIntegral R₂ (W.map eK.toRingHom) :=
      (dvrWeierstrass_isIntegral_map_iff eR eK hcomm W).mpr ‹_›
    (W.map eK.toRingHom).integralModel R₂ = (W.integralModel R₁).map eR.toRingHom := by
  let _ : WeierstrassCurve.IsIntegral R₂ (W.map eK.toRingHom) :=
    (dvrWeierstrass_isIntegral_map_iff eR eK hcomm W).mpr ‹_›
  have hinj := IsFractionRing.injective R₂ K₂
  ext <;> apply hinj <;>
  · simp [WeierstrassCurve.integralModel_a₁_eq, WeierstrassCurve.integralModel_a₂_eq,
      WeierstrassCurve.integralModel_a₃_eq, WeierstrassCurve.integralModel_a₄_eq,
      WeierstrassCurve.integralModel_a₆_eq, hcomm]

/-- Transport of `WeierstrassCurve.reduction` across compatible DVR/field ring isomorphisms. -/
theorem dvrWeierstrass_reduction_map (eR : R₁ ≃+* R₂) (eK : K₁ ≃+* K₂)
    (hcomm : ∀ r : R₁, algebraMap R₂ K₂ (eR r) = eK (algebraMap R₁ K₁ r))
    (W : WeierstrassCurve K₁) [WeierstrassCurve.IsMinimal R₁ W] :
    letI : WeierstrassCurve.IsMinimal R₂ (W.map eK.toRingHom) :=
      (dvrWeierstrass_isMinimal_map_iff eR eK hcomm W).mpr ‹_›
    (W.map eK.toRingHom).reduction R₂ =
      (W.reduction R₁).map (dvrResidueRingEquiv eR).toRingHom := by
  let _ : WeierstrassCurve.IsMinimal R₂ (W.map eK.toRingHom) :=
    (dvrWeierstrass_isMinimal_map_iff eR eK hcomm W).mpr ‹_›
  unfold WeierstrassCurve.reduction
  rw [dvrWeierstrass_integralModel_map eR eK hcomm W, WeierstrassCurve.map_map,
    WeierstrassCurve.map_map]
  rfl

/-- Explicit point bijection `W.toAffine.Point ≃ (W.map e.toRingHom).toAffine.Point` induced by any
field isomorphism `e : F₁ ≃+* F₂`. -/
def weierstrassPointEquivOfRingEquiv {F₁ F₂ : Type*} [Field F₁] [Field F₂]
    (e : F₁ ≃+* F₂) (W : WeierstrassCurve F₁) :
    W.toAffine.Point ≃ (W.map e.toRingHom).toAffine.Point where
  toFun
    | 0 => 0
    | Point.some x y h =>
        Point.some (e x) (e y) (by
          rw [WeierstrassCurve.Affine.nonsingular_iff] at h ⊢
          rw [WeierstrassCurve.Affine.equation_iff] at h ⊢
          rcases h with ⟨heq, hdx⟩
          refine ⟨?_, ?_⟩
          · have hm := congrArg e heq
            simpa [WeierstrassCurve.map, map_ofNat] using hm
          · rcases hdx with hx | hy
            · left
              intro h0
              apply hx
              apply e.injective
              simpa [WeierstrassCurve.map, map_ofNat] using h0
            · right
              intro h0
              apply hy
              apply e.injective
              simpa [WeierstrassCurve.map, map_ofNat] using h0)
  invFun
    | 0 => 0
    | Point.some x y h =>
        Point.some (e.symm x) (e.symm y) (by
          rw [WeierstrassCurve.Affine.nonsingular_iff] at h ⊢
          rw [WeierstrassCurve.Affine.equation_iff] at h ⊢
          rcases h with ⟨heq, hdx⟩
          refine ⟨?_, ?_⟩
          · have hm := congrArg e.symm heq
            simpa [WeierstrassCurve.map, map_ofNat] using hm
          · rcases hdx with hx | hy
            · left
              intro h0
              apply hx
              have hm := congrArg e h0
              simpa [WeierstrassCurve.map, map_ofNat] using hm
            · right
              intro h0
              apply hy
              have hm := congrArg e h0
              simpa [WeierstrassCurve.map, map_ofNat] using hm)
  left_inv P := by
    rcases P with _ | ⟨x, y, h⟩
    · rfl
    · simp
  right_inv P := by
    rcases P with _ | ⟨x, y, h⟩
    · rfl
    · simp

/-- Transport of `HasGoodReduction`, `HasMultiplicativeReduction`, and
`HasSplitMultiplicativeReduction` across compatible DVR/field ring isomorphisms. -/
theorem dvrWeierstrass_reductionTypes_map_iff (eR : R₁ ≃+* R₂) (eK : K₁ ≃+* K₂)
    (hcomm : ∀ r : R₁, algebraMap R₂ K₂ (eR r) = eK (algebraMap R₁ K₁ r))
    (W : WeierstrassCurve K₁) :
    (WeierstrassCurve.HasGoodReduction R₂ (W.map eK.toRingHom) ↔
      WeierstrassCurve.HasGoodReduction R₁ W) ∧
    (WeierstrassCurve.HasMultiplicativeReduction R₂ (W.map eK.toRingHom) ↔
      WeierstrassCurve.HasMultiplicativeReduction R₁ W) ∧
    (WeierstrassCurve.HasSplitMultiplicativeReduction R₂ (W.map eK.toRingHom) ↔
      WeierstrassCurve.HasSplitMultiplicativeReduction R₁ W) := by
  have hmin := dvrWeierstrass_isMinimal_map_iff eR eK hcomm W
  have hvΔ : ((IsDiscreteValuationRing.maximalIdeal R₂).valuation K₂) (W.map eK.toRingHom).Δ =
      ((IsDiscreteValuationRing.maximalIdeal R₁).valuation K₁) W.Δ := by
    rw [WeierstrassCurve.map_Δ]
    exact dvrValuation_map_eq eR eK hcomm W.Δ
  have hvc₄ : ((IsDiscreteValuationRing.maximalIdeal R₂).valuation K₂) (W.map eK.toRingHom).c₄ =
      ((IsDiscreteValuationRing.maximalIdeal R₁).valuation K₁) W.c₄ := by
    rw [WeierstrassCurve.map_c₄]
    exact dvrValuation_map_eq eR eK hcomm W.c₄
  have hgood :
      WeierstrassCurve.HasGoodReduction R₂ (W.map eK.toRingHom) ↔
        WeierstrassCurve.HasGoodReduction R₁ W := by
    rw [WeierstrassCurve.hasGoodReduction_iff, WeierstrassCurve.hasGoodReduction_iff, hmin, hvΔ]
  have hmult :
      WeierstrassCurve.HasMultiplicativeReduction R₂ (W.map eK.toRingHom) ↔
        WeierstrassCurve.HasMultiplicativeReduction R₁ W := by
    rw [WeierstrassCurve.hasMultiplicativeReduction_iff,
      WeierstrassCurve.hasMultiplicativeReduction_iff, hmin, hvΔ, hvc₄]
  refine ⟨hgood, hmult, ?_⟩
  rw [WeierstrassCurve.hasSplitMultiplicativeReduction_iff,
    WeierstrassCurve.hasSplitMultiplicativeReduction_iff]
  have hmap_poly₁ : ∀ (I : WeierstrassCurve R₁),
      Polynomial.map (algebraMap R₁ (IsLocalRing.ResidueField R₁))
        (C I.c₄ * X ^ 2 + C (I.a₁ * I.c₄) * X -
          C (54 * I.b₆ - 3 * I.b₂ * I.b₄ + I.a₂ * I.c₄)) =
      C (IsLocalRing.residue R₁ I.c₄) * X ^ 2 +
        C (IsLocalRing.residue R₁ (I.a₁ * I.c₄)) * X -
        C (IsLocalRing.residue R₁ (54 * I.b₆ - 3 * I.b₂ * I.b₄ + I.a₂ * I.c₄)) := by
    intro I
    change Polynomial.map (IsLocalRing.residue R₁) _ = _
    simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_C, Polynomial.map_X]
  have hmap_poly₂ : ∀ (I : WeierstrassCurve R₂),
      Polynomial.map (algebraMap R₂ (IsLocalRing.ResidueField R₂))
        (C I.c₄ * X ^ 2 + C (I.a₁ * I.c₄) * X -
          C (54 * I.b₆ - 3 * I.b₂ * I.b₄ + I.a₂ * I.c₄)) =
      C (IsLocalRing.residue R₂ I.c₄) * X ^ 2 +
        C (IsLocalRing.residue R₂ (I.a₁ * I.c₄)) * X -
        C (IsLocalRing.residue R₂ (54 * I.b₆ - 3 * I.b₂ * I.b₄ + I.a₂ * I.c₄)) := by
    intro I
    change Polynomial.map (IsLocalRing.residue R₂) _ = _
    simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_C, Polynomial.map_X]
  constructor
  · rintro ⟨hm₂, hsp₂⟩
    have hm₁ := hmult.mp hm₂
    let _ := hm₁.toIsMinimal
    let _ := hm₂.toIsMinimal
    refine ⟨hm₁, ?_⟩
    have hIM : (W.map eK.toRingHom).integralModel R₂ = (W.integralModel R₁).map eR.toRingHom :=
      dvrWeierstrass_integralModel_map eR eK hcomm W
    have hc₁ : IsLocalRing.residue R₁ (W.integralModel R₁).c₄ ≠ 0 := by
      intro h0
      rw [IsLocalRing.residue_eq_zero_iff] at h0
      have hlt : ((IsDiscreteValuationRing.maximalIdeal R₁).valuation K₁)
          (algebraMap R₁ K₁ (W.integralModel R₁).c₄) < 1 :=
        (valuation_lt_one_iff_mem (IsDiscreteValuationRing.maximalIdeal R₁) _).mpr h0
      rw [WeierstrassCurve.integralModel_c₄_eq] at hlt
      exact hlt.ne hm₁.multiplicativeReduction
    have hc₂ : IsLocalRing.residue R₂ ((W.map eK.toRingHom).integralModel R₂).c₄ ≠ 0 := by
      rw [hIM, WeierstrassCurve.map_c₄]
      change IsLocalRing.residue R₂ (eR (W.integralModel R₁).c₄) ≠ 0
      rw [← dvrResidueRingEquiv_residue]
      exact (map_ne_zero (dvrResidueRingEquiv eR)).mpr hc₁
    rw [hmap_poly₂ ((W.map eK.toRingHom).integralModel R₂),
      quadratic_splits_iff_exists_root hc₂] at hsp₂
    rw [hmap_poly₁ (W.integralModel R₁), quadratic_splits_iff_exists_root hc₁]
    obtain ⟨y, hy⟩ := hsp₂
    refine ⟨(dvrResidueRingEquiv eR).symm y, ?_⟩
    apply (dvrResidueRingEquiv eR).injective
    rw [map_zero, map_sub, map_add, map_mul, map_pow, map_mul,
      (dvrResidueRingEquiv eR).apply_symm_apply]
    rw [hIM] at hy
    simpa [WeierstrassCurve.map_c₄, WeierstrassCurve.map_b₂, WeierstrassCurve.map_b₄,
      WeierstrassCurve.map_b₆, map_ofNat] using hy
  · rintro ⟨hm₁, hsp₁⟩
    have hm₂ := hmult.mpr hm₁
    let _ := hm₁.toIsMinimal
    let _ := hm₂.toIsMinimal
    refine ⟨hm₂, ?_⟩
    have hIM : (W.map eK.toRingHom).integralModel R₂ = (W.integralModel R₁).map eR.toRingHom :=
      dvrWeierstrass_integralModel_map eR eK hcomm W
    have hc₁ : IsLocalRing.residue R₁ (W.integralModel R₁).c₄ ≠ 0 := by
      intro h0
      rw [IsLocalRing.residue_eq_zero_iff] at h0
      have hlt : ((IsDiscreteValuationRing.maximalIdeal R₁).valuation K₁)
          (algebraMap R₁ K₁ (W.integralModel R₁).c₄) < 1 :=
        (valuation_lt_one_iff_mem (IsDiscreteValuationRing.maximalIdeal R₁) _).mpr h0
      rw [WeierstrassCurve.integralModel_c₄_eq] at hlt
      exact hlt.ne hm₁.multiplicativeReduction
    have hc₂ : IsLocalRing.residue R₂ ((W.map eK.toRingHom).integralModel R₂).c₄ ≠ 0 := by
      rw [hIM, WeierstrassCurve.map_c₄]
      change IsLocalRing.residue R₂ (eR (W.integralModel R₁).c₄) ≠ 0
      rw [← dvrResidueRingEquiv_residue]
      exact (map_ne_zero (dvrResidueRingEquiv eR)).mpr hc₁
    rw [hmap_poly₁ (W.integralModel R₁), quadratic_splits_iff_exists_root hc₁] at hsp₁
    rw [hmap_poly₂ ((W.map eK.toRingHom).integralModel R₂),
      quadratic_splits_iff_exists_root hc₂]
    obtain ⟨x, hx⟩ := hsp₁
    refine ⟨dvrResidueRingEquiv eR x, ?_⟩
    rw [hIM]
    have hm := congrArg (dvrResidueRingEquiv eR) hx
    simpa [WeierstrassCurve.map_c₄, WeierstrassCurve.map_b₂, WeierstrassCurve.map_b₄,
      WeierstrassCurve.map_b₆, map_ofNat] using hm

/-- **Exact Transport of `localPolynomial`, `localPowerSeries`, and `localEulerFactor` Across
Compatible DVR Isomorphisms**:
For any `W : WeierstrassCurve K₁` with `W.Δ ≠ 0`, mapping `W` via `(eR, eK)` leaves
`localPolynomial`, `localPowerSeries`, and `localEulerFactor` identically unchanged. -/
theorem dvrWeierstrass_localEulerFactor_map_eq (eR : R₁ ≃+* R₂) (eK : K₁ ≃+* K₂)
    (hcomm : ∀ r : R₁, algebraMap R₂ K₂ (eR r) = eK (algebraMap R₁ K₁ r))
    (W : WeierstrassCurve K₁) (hΔ : W.Δ ≠ 0) :
    (W.map eK.toRingHom).localPolynomial R₂ = W.localPolynomial R₁ ∧
    (W.map eK.toRingHom).localPowerSeries R₂ = W.localPowerSeries R₁ ∧
    (W.map eK.toRingHom).localEulerFactor R₂ = W.localEulerFactor R₁ := by
  let C₁ := (W.exists_isMinimal R₁).choose
  let W₁ := W.minimal R₁
  have hW₁_eq : W₁ = C₁ • W := rfl
  have hΔ₁ : W₁.Δ ≠ 0 := by
    rw [hW₁_eq, WeierstrassCurve.variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero 12 (Units.ne_zero _)) hΔ
  have _ : WeierstrassCurve.IsMinimal R₂ (W₁.map eK.toRingHom) :=
    (dvrWeierstrass_isMinimal_map_iff eR eK hcomm W₁).mpr inferInstance
  have hΔ₂ : (W.map eK.toRingHom).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero eK).mpr hΔ
  have hΔ₁_map : (W₁.map eK.toRingHom).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero eK).mpr hΔ₁
  have hsmul_map : (C₁.map eK.toRingHom) • (W.map eK.toRingHom) = W₁.map eK.toRingHom := by
    rw [weierstrass_map_variableChange_smul, hW₁_eq]
  have hpoly : (W.map eK.toRingHom).localPolynomial R₂ = W.localPolynomial R₁ := by
    rw [← dvr_localPolynomial_variableChange R₂ (W.map eK.toRingHom) hΔ₂ (C₁.map eK.toRingHom),
      hsmul_map, ← dvr_localPolynomial_variableChange R₁ W hΔ C₁]
    change (W₁.map eK.toRingHom).localPolynomial R₂ = W₁.localPolynomial R₁
    rw [dvr_localPolynomial_eq_of_isMinimal R₂ (W₁.map eK.toRingHom) hΔ₁_map,
      dvr_localPolynomial_eq_of_isMinimal R₁ W₁ hΔ₁]
    have hq_card : Nat.card (IsLocalRing.ResidueField R₂) =
        Nat.card (IsLocalRing.ResidueField R₁) :=
      Nat.card_congr (dvrResidueRingEquiv eR).symm.toEquiv
    have hpt_card : Nat.card ((W₁.map eK.toRingHom).reduction R₂).toAffine.Point =
        Nat.card (W₁.reduction R₁).toAffine.Point := by
      rw [dvrWeierstrass_reduction_map eR eK hcomm W₁]
      exact Nat.card_congr
        (weierstrassPointEquivOfRingEquiv (dvrResidueRingEquiv eR) (W₁.reduction R₁)).symm
    obtain ⟨hgood, hmult, hsplit⟩ := dvrWeierstrass_reductionTypes_map_iff eR eK hcomm W₁
    dsimp only
    rw [hq_card]
    exact localPolyBranch_congr (by rw [hpt_card]) hgood hsplit hmult
  have hps : (W.map eK.toRingHom).localPowerSeries R₂ = W.localPowerSeries R₁ := by
    unfold WeierstrassCurve.localPowerSeries
    rw [hpoly]
  have hef : (W.map eK.toRingHom).localEulerFactor R₂ = W.localEulerFactor R₁ := by
    unfold WeierstrassCurve.localEulerFactor
    rw [hps, Nat.card_congr (dvrResidueRingEquiv eR).symm.toEquiv]
  exact ⟨hpoly, hps, hef⟩

end DvrTransport

section AdicPadicEquivalence

/-- Compatibility of `Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v` and
`Rat.HeightOneSpectrum.adicCompletion.padicEquiv v` on `v : HeightOneSpectrum (𝓞 ℚ)`. -/
theorem adicPadicEquiv_comm (v : HeightOneSpectrum (𝓞 ℚ)) :
    let p := Rat.HeightOneSpectrum.primesEquiv v
    let _ : Fact p.1.Prime := ⟨p.2⟩
    ∀ r : v.adicCompletionIntegers ℚ,
      algebraMap ℤ_[p.1] ℚ_[p.1]
        ((Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv r) =
      (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).toRingEquiv
        (algebraMap (v.adicCompletionIntegers ℚ) (v.adicCompletion ℚ) r) := by
  intro p _ r
  exact Rat.HeightOneSpectrum.adicCompletionIntegers.coe_padicIntEquiv_apply v r

/-- Mapping `W.baseChange (v.adicCompletion ℚ)` by `adicCompletion.padicEquiv v` recovers
`W.baseChange ℚ_[primesEquiv v]` identically. -/
theorem baseChange_adicCompletion_map_padicEquiv (W : WeierstrassCurve ℚ)
    (v : HeightOneSpectrum (𝓞 ℚ)) :
    let p := Rat.HeightOneSpectrum.primesEquiv v
    let _ : Fact p.1.Prime := ⟨p.2⟩
    (W.baseChange (v.adicCompletion ℚ)).map
      (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).toRingEquiv.toRingHom =
      W.baseChange ℚ_[p.1] := by
  let p := Rat.HeightOneSpectrum.primesEquiv v
  let _ : Fact p.1.Prime := ⟨p.2⟩
  have hcomp : ((Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).toRingEquiv.toRingHom).comp
      (algebraMap ℚ (v.adicCompletion ℚ)) = algebraMap ℚ ℚ_[p.1] := by
    ext q
    exact (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).commutes q
  unfold WeierstrassCurve.baseChange
  rw [WeierstrassCurve.map_map, hcomp]

/-- **Exact Equivalence of `IsGlobalMinimalModel W` (`ℤ_[p]`) and Dedekind-Spectrum
Adic-Completion Minimality (`v.adicCompletionIntegers ℚ`)**:
For every rational Weierstrass curve `W : WeierstrassCurve ℚ`, `IsGlobalMinimalModel W` holds if
and only if `W` is `ℤ`-integral and `(W.baseChange (v.adicCompletion ℚ))` is
`(v.adicCompletionIntegers ℚ)`-minimal at every height-one prime `v : HeightOneSpectrum (𝓞 ℚ)`. -/
theorem isGlobalMinimalModel_iff_forall_adicCompletion (W : WeierstrassCurve ℚ) :
    IsGlobalMinimalModel W ↔
      WeierstrassCurve.IsIntegral ℤ W ∧
      ∀ v : HeightOneSpectrum (𝓞 ℚ),
        WeierstrassCurve.IsMinimal (v.adicCompletionIntegers ℚ)
          (W.baseChange (v.adicCompletion ℚ)) := by
  unfold IsGlobalMinimalModel
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro hpadic v
    let p := Rat.HeightOneSpectrum.primesEquiv v
    let _ : Fact p.1.Prime := ⟨p.2⟩
    have hmin_p : WeierstrassCurve.IsMinimal ℤ_[p.1] (W.baseChange ℚ_[p.1]) := hpadic p.1
    rw [← baseChange_adicCompletion_map_padicEquiv W v] at hmin_p
    exact (dvrWeierstrass_isMinimal_map_iff
      (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv
      (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).toRingEquiv
      (adicPadicEquiv_comm v) (W.baseChange (v.adicCompletion ℚ))).mp hmin_p
  · intro hadic p hp
    let v := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, hp.1⟩
    have hp_eq : Rat.HeightOneSpectrum.primesEquiv v = ⟨p, hp.1⟩ :=
      (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply ⟨p, hp.1⟩
    have hmin_v := hadic v
    have haux : ∀ (q_pr : Nat.Primes), Rat.HeightOneSpectrum.primesEquiv v = q_pr →
        letI : Fact q_pr.1.Prime := ⟨q_pr.2⟩
        WeierstrassCurve.IsMinimal ℤ_[q_pr.1] (W.baseChange ℚ_[q_pr.1]) := by
      intro q_pr hvq
      subst hvq
      let _ : Fact (Rat.HeightOneSpectrum.primesEquiv v).1.Prime :=
        ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
      rw [← baseChange_adicCompletion_map_padicEquiv W v]
      exact (dvrWeierstrass_isMinimal_map_iff
        (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv
        (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).toRingEquiv
        (adicPadicEquiv_comm v) (W.baseChange (v.adicCompletion ℚ))).mpr hmin_v
    exact haux ⟨p, hp.1⟩ hp_eq

/-- **Exact Identity of Dedekind-Spectrum Adic-Completion and `p`-Adic Local Euler Factors**:
For every elliptic curve `W : WeierstrassCurve ℚ` (`[W.IsElliptic]`) and every
`v : HeightOneSpectrum (𝓞 ℚ)` with `p := Rat.HeightOneSpectrum.primesEquiv v`,
`(W.baseChange (v.adicCompletion ℚ)).localEulerFactor (v.adicCompletionIntegers ℚ) =
  (W.baseChange ℚ_[p.1]).localEulerFactor ℤ_[p.1]` (along with `localPolynomial` and
`localPowerSeries`). -/
theorem localEulerFactor_adicCompletion_eq_padic (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (v : HeightOneSpectrum (𝓞 ℚ)) :
    let p := Rat.HeightOneSpectrum.primesEquiv v
    let _ : Fact p.1.Prime := ⟨p.2⟩
    (W.baseChange ℚ_[p.1]).localPolynomial ℤ_[p.1] =
      (W.baseChange (v.adicCompletion ℚ)).localPolynomial (v.adicCompletionIntegers ℚ) ∧
    (W.baseChange ℚ_[p.1]).localPowerSeries ℤ_[p.1] =
      (W.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ) ∧
    (W.baseChange ℚ_[p.1]).localEulerFactor ℤ_[p.1] =
      (W.baseChange (v.adicCompletion ℚ)).localEulerFactor (v.adicCompletionIntegers ℚ) := by
  let p := Rat.HeightOneSpectrum.primesEquiv v
  let _ : Fact p.1.Prime := ⟨p.2⟩
  have hΔ_ne : (W.baseChange (v.adicCompletion ℚ)).Δ ≠ 0 := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    exact (map_ne_zero (algebraMap ℚ (v.adicCompletion ℚ))).mpr W.Δ'.ne_zero
  have htr := dvrWeierstrass_localEulerFactor_map_eq
    (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv
    (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).toRingEquiv
    (adicPadicEquiv_comm v) (W.baseChange (v.adicCompletion ℚ)) hΔ_ne
  rwa [baseChange_adicCompletion_map_padicEquiv W v] at htr

end AdicPadicEquivalence

end DvrEquivAndPadicEulerFactorBridge

/-! ## Section 2: Explicit Euler-Product & Prime-Power Recurrence Engine for Globally Minimal `ℤ`-Models -/

section GlobalMinimalEulerProductAndRecurrence

/-- Residue-field cardinality of `ℤ_[p]` equals `p`. -/
theorem card_padicInt_residueField (p : ℕ) [Fact p.Prime] :
    Nat.card (IsLocalRing.ResidueField ℤ_[p]) = p := by
  rw [Nat.card_congr PadicInt.residueField.toEquiv, Nat.card_zmod]

/-- Residue-field cardinality of `v.adicCompletionIntegers ℚ` equals `(primesEquiv v).1`. -/
theorem card_adicCompletionIntegers_rat_eq_prime (v : HeightOneSpectrum (𝓞 ℚ)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) =
      (Rat.HeightOneSpectrum.primesEquiv v).1 := by
  let p := Rat.HeightOneSpectrum.primesEquiv v
  let _ : Fact p.1.Prime := ⟨p.2⟩
  rw [Nat.card_congr
    (dvrResidueRingEquiv
      (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv).toEquiv]
  exact card_padicInt_residueField p.1

/-- `Northcott` property for `v ↦ Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))`
over `ℚ`. -/
instance instNorthcottCardResidueAdicRat :
    Northcott (fun v : HeightOneSpectrum (𝓞 ℚ) ↦
      Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))) where
  finite_le B := by
    let f : HeightOneSpectrum (𝓞 ℚ) → ℕ :=
      fun v ↦ (Rat.HeightOneSpectrum.primesEquiv v).1
    have hf_inj : Function.Injective f :=
      Subtype.val_injective.comp (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).injective
    have hset : {v : HeightOneSpectrum (𝓞 ℚ) |
        Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ≤ B} =
        f ⁻¹' Set.Iic B := by
      ext v
      simp [f, card_adicCompletionIntegers_rat_eq_prime]
    rw [hset]
    exact (Set.finite_Iic B).preimage hf_inj.injOn

/-- Constant coefficient `1` for any local polynomial `(W_loc.localPolynomial R : PowerSeries ℤ)`. -/
theorem dvr_constantCoeff_localPolynomial
    (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W_loc : WeierstrassCurve K) :
    PowerSeries.constantCoeff (W_loc.localPolynomial R : PowerSeries ℤ) = 1 := by
  rw [Polynomial.constantCoeff_coe]
  unfold WeierstrassCurve.localPolynomial
  split_ifs <;> simp

/-- Constant coefficient `1` for any local power series `W_loc.localPowerSeries R`. -/
theorem dvr_constantCoeff_localPowerSeries
    (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W_loc : WeierstrassCurve K) :
    (W_loc.localPowerSeries R).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, WeierstrassCurve.localPowerSeries,
    PowerSeries.coeff_invOfUnit]
  simp

/-- Multiplicativity of `W.LFunction` for every `W : WeierstrassCurve ℚ`. -/
theorem ratLFunction_isMultiplicative (W : WeierstrassCurve ℚ) :
    ArithmeticFunction.IsMultiplicative W.LFunction := by
  unfold WeierstrassCurve.LFunction
  refine ArithmeticFunction.isMultiplicative_eulerProduct _ fun v ↦ ?_
  unfold WeierstrassCurve.localEulerFactor
  refine ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow _ ?_ _
    (dvr_constantCoeff_localPowerSeries _ _)
  rw [card_adicCompletionIntegers_rat_eq_prime]
  exact (Rat.HeightOneSpectrum.primesEquiv v).2.isPrimePow

@[simp]
theorem ratLFunction_zero (W : WeierstrassCurve ℚ) : W.LFunction 0 = 0 :=
  W.LFunction.map_zero

@[simp]
theorem ratLFunction_one (W : WeierstrassCurve ℚ) : W.LFunction 1 = 1 :=
  (ratLFunction_isMultiplicative W).1

/-- Coprime multiplicativity `W.LFunction (m * n) = W.LFunction m * W.LFunction n`. -/
theorem ratLFunction_mul_of_coprime (W : WeierstrassCurve ℚ) {m n : ℕ}
    (hcop : Nat.Coprime m n) :
    W.LFunction (m * n) = W.LFunction m * W.LFunction n :=
  (ratLFunction_isMultiplicative W).2 hcop

/-- **Prime-Power Coefficient Extraction for `WeierstrassCurve.LFunction` Over `ℚ`**:
For every elliptic curve `W : WeierstrassCurve ℚ` (`[W.IsElliptic]`), prime `p`, and `k : ℕ`,
`W.LFunction (p ^ k) = ((W.baseChange ℚ_[p]).localPowerSeries ℤ_[p]).coeff k`. -/
theorem ratLFunction_prime_pow_eq_padic_localPowerSeries_coeff
    (W : WeierstrassCurve ℚ) [W.IsElliptic] (p : ℕ) [hp : Fact p.Prime] (k : ℕ) :
    W.LFunction (p ^ k) = ((W.baseChange ℚ_[p]).localPowerSeries ℤ_[p]).coeff k := by
  let q_fn : HeightOneSpectrum (𝓞 ℚ) → ℕ :=
    fun v ↦ Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))
  let ps_fn : HeightOneSpectrum (𝓞 ℚ) → PowerSeries ℤ :=
    fun v ↦ (W.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ)
  let ef_fn : HeightOneSpectrum (𝓞 ℚ) → ArithmeticFunction ℤ :=
    fun v ↦ ArithmeticFunction.ofPowerSeries (q_fn v) (ps_fn v)
  have hev := ArithmeticFunction.tendsTo_eulerProduct_ofPowerSeries q_fn ps_fn
    (fun v ↦ dvr_constantCoeff_localPowerSeries _ _) (p ^ k)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨S₀, hS₀⟩ := hev
  let v₀ : HeightOneSpectrum (𝓞 ℚ) :=
    (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, hp.1⟩
  have hv₀_prime : Rat.HeightOneSpectrum.primesEquiv v₀ = ⟨p, hp.1⟩ :=
    (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply ⟨p, hp.1⟩
  let S : Finset (HeightOneSpectrum (𝓞 ℚ)) := insert v₀ S₀
  have hS_ge : S₀ ≤ S := Finset.subset_insert v₀ S₀
  have hprod_eq : (∏ v ∈ S, ef_fn v) (p ^ k) = W.LFunction (p ^ k) := hS₀ S hS_ge
  have hef_other : ∀ {v : HeightOneSpectrum (𝓞 ℚ)}, v ≠ v₀ →
      ∀ {d : ℕ}, d ∣ p ^ k → ef_fn v d = if d = 1 then 1 else 0 := by
    intro v hv_ne d hdvd
    by_cases hd1 : d = 1
    · subst hd1
      rw [ite_eq_left rfl]
      dsimp [ef_fn]
      rw [ArithmeticFunction.ofPowerSeries_apply_one]
      exact dvr_constantCoeff_localPowerSeries _ _
    · rw [ite_eq_right hd1]
      by_cases hd0 : d = 0
      · subst hd0; simp [ef_fn]
      · have hqv_eq : q_fn v = (Rat.HeightOneSpectrum.primesEquiv v).1 :=
          card_adicCompletionIntegers_rat_eq_prime v
        have hqv_prime : (q_fn v).Prime := hqv_eq ▸ (Rat.HeightOneSpectrum.primesEquiv v).2
        have hqv_ne_p : q_fn v ≠ p := by
          intro heq
          apply hv_ne
          apply (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).injective
          rw [hv₀_prime]
          exact Subtype.ext (hqv_eq.symm.trans heq)
        dsimp [ef_fn]
        rw [ArithmeticFunction.ofPowerSeries_apply hqv_prime.one_lt,
          Function.extend_apply', Pi.zero_apply]
        rintro ⟨j, hj⟩
        by_cases hj0 : j = 0
        · subst hj0; simp at hj; exact hd1 hj.symm
        · have hqv_dvd_d : q_fn v ∣ d := hj ▸ dvd_pow_self (q_fn v) hj0
          have hqv_dvd_p : q_fn v ∣ p := hqv_prime.dvd_of_dvd_pow (dvd_trans hqv_dvd_d hdvd)
          exact hqv_ne_p ((hp.1.eq_one_or_self_of_dvd (q_fn v) hqv_dvd_p).resolve_left
            hqv_prime.ne_one)
  have hfin_other : ∀ (T : Finset (HeightOneSpectrum (𝓞 ℚ))), v₀ ∉ T →
      ∀ {d : ℕ}, d ∣ p ^ k → (∏ v ∈ T, ef_fn v) d = if d = 1 then 1 else 0 := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _ d _
      by_cases hd1 : d = 1
      · subst hd1; simp
      · rw [Finset.prod_empty, ite_eq_right hd1, ArithmeticFunction.one_apply_ne hd1]
    | @insert v T hv_notMem ih =>
      intro hv₀_notMem d hdvd
      have hv_ne : v ≠ v₀ := fun h ↦ hv₀_notMem (h ▸ Finset.mem_insert_self v T)
      have hv₀_notT : v₀ ∉ T := fun h ↦ hv₀_notMem (Finset.mem_insert_of_mem h)
      rw [Finset.prod_insert hv_notMem, ArithmeticFunction.mul_apply]
      by_cases hd1 : d = 1
      · subst hd1
        rw [ite_eq_left rfl, Nat.divisorsAntidiagonal_one, Finset.sum_singleton,
          hef_other hv_ne (one_dvd _), ih hv₀_notT (one_dvd _)]
        simp
      · rw [ite_eq_right hd1]
        refine Finset.sum_eq_zero fun ab hab ↦ ?_
        have hmul_ab : ab.1 * ab.2 = d := Nat.mem_divisorsAntidiagonal.mp hab |>.1
        have ha_dvd : ab.1 ∣ p ^ k := dvd_trans ⟨ab.2, hmul_ab.symm⟩ hdvd
        have hb_dvd : ab.2 ∣ p ^ k := dvd_trans ⟨ab.1, by rw [mul_comm, hmul_ab]⟩ hdvd
        rw [hef_other hv_ne ha_dvd, ih hv₀_notT hb_dvd]
        by_cases ha1 : ab.1 = 1
        · have hb_ne1 : ab.2 ≠ 1 := fun hb1 ↦ hd1 (by rw [← hmul_ab, ha1, hb1, one_mul])
          simp [ha1, hb_ne1]
        · simp [ha1]
  have hv₀_mem : v₀ ∈ S := Finset.mem_insert_self v₀ S₀
  rw [← hprod_eq, ← Finset.mul_prod_erase S ef_fn hv₀_mem, ArithmeticFunction.mul_apply]
  have herase : v₀ ∉ S.erase v₀ := Finset.notMem_erase v₀ S
  have hpair_mem : (p ^ k, 1) ∈ (p ^ k).divisorsAntidiagonal := by
    rw [Nat.mem_divisorsAntidiagonal]
    exact ⟨mul_one (p ^ k), (pow_pos hp.1.pos k).ne'⟩
  rw [Finset.sum_eq_single (p ^ k, 1)]
  · rw [hfin_other (S.erase v₀) herase (one_dvd _), ite_eq_left rfl, mul_one]
    have hef_eq : ef_fn v₀ = (W.baseChange ℚ_[p]).localEulerFactor ℤ_[p] := by
      have htr := (localEulerFactor_adicCompletion_eq_padic W v₀).2.2
      have haux : ∀ (q_pr : Nat.Primes), Rat.HeightOneSpectrum.primesEquiv v₀ = q_pr →
          letI : Fact q_pr.1.Prime := ⟨q_pr.2⟩
          ef_fn v₀ = (W.baseChange ℚ_[q_pr.1]).localEulerFactor ℤ_[q_pr.1] := by
        intro q_pr hq
        subst hq
        exact htr.symm
      exact haux ⟨p, hp.1⟩ hv₀_prime
    rw [hef_eq]
    unfold WeierstrassCurve.localEulerFactor
    rw [card_padicInt_residueField p, ArithmeticFunction.ofPowerSeries_apply_pow hp.1.one_lt]
  · intro ab hab hne
    have hmul_ab : ab.1 * ab.2 = p ^ k := (Nat.mem_divisorsAntidiagonal.mp hab).1
    have hb_dvd : ab.2 ∣ p ^ k := ⟨ab.1, by rw [mul_comm, hmul_ab]⟩
    have hb_ne1 : ab.2 ≠ 1 := by
      intro hb1
      apply hne
      have ha_eq : ab.1 = p ^ k := by rw [← hmul_ab, hb1, mul_one]
      exact Prod.ext ha_eq hb1
    rw [hfin_other (S.erase v₀) herase hb_dvd, ite_eq_right hb_ne1, mul_zero]
  · intro hnot
    exact (hnot hpair_mem).elim

/-- For any integer `z : ℤ` and prime `p`, the `ℤ_[p]`-DVR valuation of `(z : ℚ_[p])` is `< 1` if
and only if `(p : ℤ) ∣ z`, and `= 1` if and only if `¬ ((p : ℤ) ∣ z)`. -/
theorem padic_dvrValuation_intCast_lt_and_eq_one_iff (p : ℕ) [Fact p.Prime] (z : ℤ) :
    (((IsDiscreteValuationRing.maximalIdeal ℤ_[p]).valuation ℚ_[p]) (z : ℚ_[p]) < 1 ↔
      (p : ℤ) ∣ z) ∧
    (((IsDiscreteValuationRing.maximalIdeal ℤ_[p]).valuation ℚ_[p]) (z : ℚ_[p]) = 1 ↔
      ¬ ((p : ℤ) ∣ z)) := by
  let v := (IsDiscreteValuationRing.maximalIdeal ℤ_[p]).valuation ℚ_[p]
  have halg : (z : ℚ_[p]) = algebraMap ℤ_[p] ℚ_[p] (z : ℤ_[p]) := rfl
  have hlt : v (z : ℚ_[p]) < 1 ↔ (p : ℤ) ∣ z := by
    rw [halg, valuation_lt_one_iff_mem (IsDiscreteValuationRing.maximalIdeal ℤ_[p]) (z : ℤ_[p])]
    change (z : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] ↔ (p : ℤ) ∣ z
    rw [← PadicInt.ker_toZMod (p := p), RingHom.mem_ker, map_intCast,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hle : v (z : ℚ_[p]) ≤ 1 := by
    rw [halg]
    exact valuation_le_one (IsDiscreteValuationRing.maximalIdeal ℤ_[p]) (z : ℤ_[p])
  refine ⟨hlt, ?_⟩
  rw [← hlt]
  exact ⟨fun heq hlt' ↦ hlt'.ne heq, fun hnot ↦ le_antisymm hle (not_lt.mp hnot)⟩

/-- For any integer Weierstrass curve `W_int : WeierstrassCurve ℤ` whose base change to `ℚ_[p]` is
`ℤ_[p]`-minimal, its `ℤ_[p]`-integral model is `W_int.baseChange ℤ_[p]` and its residue reduction
maps under `PadicInt.residueField : ResidueField ℤ_[p] ≃+* ZMod p` to `W_int.baseChange (ZMod p)`. -/
theorem padic_integralModel_and_reduction_of_intCurve (W_int : WeierstrassCurve ℤ)
    (p : ℕ) [Fact p.Prime]
    [WeierstrassCurve.IsMinimal ℤ_[p] ((W_int.baseChange ℚ).baseChange ℚ_[p])] :
    let W_p := (W_int.baseChange ℚ).baseChange ℚ_[p]
    W_p.integralModel ℤ_[p] = W_int.baseChange ℤ_[p] ∧
    (W_p.reduction ℤ_[p]).map PadicInt.residueField.toRingHom = W_int.baseChange (ZMod p) ∧
    Nat.card (W_p.reduction ℤ_[p]).toAffine.Point =
      Nat.card (W_int.baseChange (ZMod p)).toAffine.Point := by
  let W_p := (W_int.baseChange ℚ).baseChange ℚ_[p]
  have hIM : W_p.integralModel ℤ_[p] = W_int.baseChange ℤ_[p] := by
    have h1 := WeierstrassCurve.integralModel_a₁_eq ℤ_[p] W_p
    have h2 := WeierstrassCurve.integralModel_a₂_eq ℤ_[p] W_p
    have h3 := WeierstrassCurve.integralModel_a₃_eq ℤ_[p] W_p
    have h4 := WeierstrassCurve.integralModel_a₄_eq ℤ_[p] W_p
    have h6 := WeierstrassCurve.integralModel_a₆_eq ℤ_[p] W_p
    ext
    · simpa [W_p, WeierstrassCurve.baseChange] using h1
    · simpa [W_p, WeierstrassCurve.baseChange] using h2
    · simpa [W_p, WeierstrassCurve.baseChange] using h3
    · simpa [W_p, WeierstrassCurve.baseChange] using h4
    · simpa [W_p, WeierstrassCurve.baseChange] using h6
  have hred : (W_p.reduction ℤ_[p]).map PadicInt.residueField.toRingHom =
      W_int.baseChange (ZMod p) := by
    unfold WeierstrassCurve.reduction WeierstrassCurve.baseChange
    rw [hIM, WeierstrassCurve.baseChange, WeierstrassCurve.map_map, WeierstrassCurve.map_map]
    congr 1
    exact Subsingleton.elim _ _
  have hcard : Nat.card (W_p.reduction ℤ_[p]).toAffine.Point =
      Nat.card (W_int.baseChange (ZMod p)).toAffine.Point := by
    rw [← hred]
    exact Nat.card_congr
      (weierstrassPointEquivOfRingEquiv (PadicInt.residueField (p := p)) (W_p.reduction ℤ_[p]))
  exact ⟨hIM, hred, hcard⟩

/-- **Good-Prime `LFunction` Value & Hecke Prime-Power Recurrence on Any Locally Minimal `ℤ`-Model**:
If `W_int : WeierstrassCurve ℤ` (`W := W_int.baseChange ℚ`, `[W.IsElliptic]`) is `ℤ_[p]`-minimal at
a prime `p` and `¬ ((p : ℤ) ∣ W_int.Δ)`, then:
1. `W.LFunction p = (p : ℤ) + 1 - Nat.card (W_int.baseChange (ZMod p)).toAffine.Point`; and
2. `∀ k : ℕ, W.LFunction (p ^ (k + 2)) = W.LFunction p * W.LFunction (p ^ (k + 1)) - (p : ℤ) * W.LFunction (p ^ k)`. -/
theorem ratLFunction_good_prime_and_recurrence (W_int : WeierstrassCurve ℤ)
    [hEll : (W_int.baseChange ℚ).IsElliptic] (p : ℕ) [hp : Fact p.Prime]
    [hmin : WeierstrassCurve.IsMinimal ℤ_[p] ((W_int.baseChange ℚ).baseChange ℚ_[p])]
    (hgood_Δ : ¬ ((p : ℤ) ∣ W_int.Δ)) :
    let W := W_int.baseChange ℚ
    W.LFunction p = (p : ℤ) + 1 - (Nat.card (W_int.baseChange (ZMod p)).toAffine.Point : ℤ) ∧
    ∀ k : ℕ,
      W.LFunction (p ^ (k + 2)) =
        W.LFunction p * W.LFunction (p ^ (k + 1)) - (p : ℤ) * W.LFunction (p ^ k) := by
  let W := W_int.baseChange ℚ
  let W_p := W.baseChange ℚ_[p]
  have hΔ_int : W_p.Δ = (W_int.Δ : ℚ_[p]) := by
    dsimp [W_p, W]
    simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
  have hΔ_ne : W_p.Δ ≠ 0 := by
    dsimp [W_p]
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    exact (map_ne_zero (algebraMap ℚ ℚ_[p])).mpr W.Δ'.ne_zero
  have hgood : W_p.HasGoodReduction ℤ_[p] := by
    rw [WeierstrassCurve.hasGoodReduction_iff]
    refine ⟨hmin, ?_⟩
    rw [hΔ_int]
    exact (padic_dvrValuation_intCast_lt_and_eq_one_iff p W_int.Δ).2.mpr hgood_Δ
  obtain ⟨_, _, hcard⟩ := padic_integralModel_and_reduction_of_intCurve W_int p
  let a : ℤ := (p : ℤ) + 1 - (Nat.card (W_int.baseChange (ZMod p)).toAffine.Point : ℤ)
  have hpoly : W_p.localPolynomial ℤ_[p] = 1 - C a * X + C (p : ℤ) * X ^ 2 := by
    rw [dvr_localPolynomial_eq_of_isMinimal ℤ_[p] W_p hΔ_ne,
      ite_eq_left hgood, card_padicInt_residueField p, hcard]
  let f : PowerSeries ℤ := W_p.localPowerSeries ℤ_[p]
  have hf0 : f.coeff 0 = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    exact dvr_constantCoeff_localPowerSeries ℤ_[p] W_p
  have hmul : f * (W_p.localPolynomial ℤ_[p] : PowerSeries ℤ) = 1 :=
    PowerSeries.invOfUnit_mul (W_p.localPolynomial ℤ_[p] : PowerSeries ℤ) 1
      (by simpa using dvr_constantCoeff_localPolynomial ℤ_[p] W_p)
  have hP_coe : (W_p.localPolynomial ℤ_[p] : PowerSeries ℤ) =
      1 - PowerSeries.X * PowerSeries.C a + PowerSeries.X ^ 2 * PowerSeries.C (p : ℤ) := by
    rw [hpoly]; push_cast; ring
  have hrel : f - (f * PowerSeries.X) * PowerSeries.C a +
      (f * PowerSeries.X ^ 2) * PowerSeries.C (p : ℤ) = 1 := by
    calc f - (f * PowerSeries.X) * PowerSeries.C a +
            (f * PowerSeries.X ^ 2) * PowerSeries.C (p : ℤ)
        = f * (1 - PowerSeries.X * PowerSeries.C a +
            PowerSeries.X ^ 2 * PowerSeries.C (p : ℤ)) := by ring
      _ = f * (W_p.localPolynomial ℤ_[p] : PowerSeries ℤ) := by rw [← hP_coe]
      _ = 1 := hmul
  have hf1 : f.coeff 1 = a := by
    have hc1 := congrArg (PowerSeries.coeff 1) hrel
    simp only [map_add, map_sub, PowerSeries.coeff_mul_C, PowerSeries.coeff_one,
      ite_eq_right one_ne_zero] at hc1
    have hx1 : PowerSeries.coeff 1 (f * PowerSeries.X) = f.coeff 0 := by simp
    have hx2 : PowerSeries.coeff 1 (f * PowerSeries.X ^ 2) = 0 := by
      rw [PowerSeries.coeff_mul_X_pow', ite_eq_right (by decide)]
    rw [hx1, hx2, hf0, one_mul, zero_mul, add_zero] at hc1
    linarith
  have hf_rec : ∀ k : ℕ, f.coeff (k + 2) = a * f.coeff (k + 1) - (p : ℤ) * f.coeff k := by
    intro k
    have hck := congrArg (PowerSeries.coeff (k + 2)) hrel
    simp only [map_add, map_sub, PowerSeries.coeff_mul_C, PowerSeries.coeff_one,
      ite_eq_right (by omega : k + 2 ≠ 0)] at hck
    have hx1 : PowerSeries.coeff (k + 2) (f * PowerSeries.X) = f.coeff (k + 1) := by simp
    have hx2 : PowerSeries.coeff (k + 2) (f * PowerSeries.X ^ 2) = f.coeff k := by simp
    rw [hx1, hx2] at hck
    linarith
  have hLp : W.LFunction p = a := by
    calc W.LFunction p = W.LFunction (p ^ 1) := by rw [pow_one]
      _ = f.coeff 1 := ratLFunction_prime_pow_eq_padic_localPowerSeries_coeff W p 1
      _ = a := hf1
  refine ⟨hLp, fun k ↦ ?_⟩
  rw [ratLFunction_prime_pow_eq_padic_localPowerSeries_coeff W p (k + 2),
    ratLFunction_prime_pow_eq_padic_localPowerSeries_coeff W p (k + 1),
    ratLFunction_prime_pow_eq_padic_localPowerSeries_coeff W p k,
    hLp, hf_rec k]

/-- **Additive-Prime `LFunction` Vanishing (`W.LFunction (p ^ (k + 1)) = 0`)**:
If `W_int : WeierstrassCurve ℤ` (`W := W_int.baseChange ℚ`, `[W.IsElliptic]`) is `ℤ_[p]`-minimal at
`p` with `(p : ℤ) ∣ W_int.Δ` and `(p : ℤ) ∣ W_int.c₄`, then `W.LFunction (p ^ (k + 1)) = 0` for all
`k : ℕ`. -/
theorem ratLFunction_additive_prime_pow_succ (W_int : WeierstrassCurve ℤ)
    [(W_int.baseChange ℚ).IsElliptic] (p : ℕ) [Fact p.Prime]
    [hmin : WeierstrassCurve.IsMinimal ℤ_[p] ((W_int.baseChange ℚ).baseChange ℚ_[p])]
    (hΔ_dvd : (p : ℤ) ∣ W_int.Δ) (hc₄_dvd : (p : ℤ) ∣ W_int.c₄) (k : ℕ) :
    (W_int.baseChange ℚ).LFunction (p ^ (k + 1)) = 0 := by
  let W := W_int.baseChange ℚ
  let W_p := W.baseChange ℚ_[p]
  have hΔ_int : W_p.Δ = (W_int.Δ : ℚ_[p]) := by
    dsimp [W_p, W]; simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
  have hc₄_int : W_p.c₄ = (W_int.c₄ : ℚ_[p]) := by
    dsimp [W_p, W]; simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄]
  have hΔ_ne : W_p.Δ ≠ 0 := by
    dsimp [W_p]
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    exact (map_ne_zero (algebraMap ℚ ℚ_[p])).mpr W.Δ'.ne_zero
  have hvΔ_lt : ((IsDiscreteValuationRing.maximalIdeal ℤ_[p]).valuation ℚ_[p]) W_p.Δ < 1 := by
    rw [hΔ_int]
    exact (padic_dvrValuation_intCast_lt_and_eq_one_iff p W_int.Δ).1.mpr hΔ_dvd
  have hvc₄_lt : ((IsDiscreteValuationRing.maximalIdeal ℤ_[p]).valuation ℚ_[p]) W_p.c₄ < 1 := by
    rw [hc₄_int]
    exact (padic_dvrValuation_intCast_lt_and_eq_one_iff p W_int.c₄).1.mpr hc₄_dvd
  have hnot_good : ¬ W_p.HasGoodReduction ℤ_[p] := fun hg ↦ hvΔ_lt.ne hg.goodReduction
  have hnot_mult : ¬ W_p.HasMultiplicativeReduction ℤ_[p] :=
    fun hm ↦ hvc₄_lt.ne hm.multiplicativeReduction
  have hnot_split : ¬ W_p.HasSplitMultiplicativeReduction ℤ_[p] :=
    fun hs ↦ hnot_mult hs.toHasMultiplicativeReduction
  have hpoly : W_p.localPolynomial ℤ_[p] = 1 := by
    rw [dvr_localPolynomial_eq_of_isMinimal ℤ_[p] W_p hΔ_ne,
      ite_eq_right hnot_good, ite_eq_right hnot_split, ite_eq_right hnot_mult]
  let f : PowerSeries ℤ := W_p.localPowerSeries ℤ_[p]
  have hmul : f * (W_p.localPolynomial ℤ_[p] : PowerSeries ℤ) = 1 :=
    PowerSeries.invOfUnit_mul (W_p.localPolynomial ℤ_[p] : PowerSeries ℤ) 1
      (by simpa using dvr_constantCoeff_localPolynomial ℤ_[p] W_p)
  rw [hpoly, Polynomial.coe_one, mul_one] at hmul
  rw [ratLFunction_prime_pow_eq_padic_localPowerSeries_coeff W p (k + 1)]
  change f.coeff (k + 1) = 0
  rw [hmul, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero k)]

/-- **Multiplicative-Prime `LFunction` Evaluation (`1` for Split, `(-1)^k` for Nonsplit)**:
If `W_int : WeierstrassCurve ℤ` (`W := W_int.baseChange ℚ`, `[W.IsElliptic]`) is `ℤ_[p]`-minimal at
`p` with `(p : ℤ) ∣ W_int.Δ` and `¬ ((p : ℤ) ∣ W_int.c₄)`, let
`HasSplitNode := ∃ x : ZMod p, (W_int.c₄ : ZMod p) * x ^ 2 + (W_int.a₁ * W_int.c₄ : ZMod p) * x -
  (54 * W_int.b₆ - 3 * W_int.b₂ * W_int.b₄ + W_int.a₂ * W_int.c₄ : ZMod p) = 0`.
Then:
- if `HasSplitNode`, `∀ k : ℕ, W.LFunction (p ^ k) = 1`;
- if `¬ HasSplitNode`, `∀ k : ℕ, W.LFunction (p ^ k) = (-1 : ℤ) ^ k`. -/
theorem ratLFunction_multiplicative_prime_pow (W_int : WeierstrassCurve ℤ)
    [(W_int.baseChange ℚ).IsElliptic] (p : ℕ) [Fact p.Prime]
    [hmin : WeierstrassCurve.IsMinimal ℤ_[p] ((W_int.baseChange ℚ).baseChange ℚ_[p])]
    (hΔ_dvd : (p : ℤ) ∣ W_int.Δ) (hc₄_not_dvd : ¬ ((p : ℤ) ∣ W_int.c₄)) :
    let HasSplitNode : Prop :=
      ∃ x : ZMod p,
        (W_int.c₄ : ZMod p) * x ^ 2 + ((W_int.a₁ * W_int.c₄ : ℤ) : ZMod p) * x -
          ((54 * W_int.b₆ - 3 * W_int.b₂ * W_int.b₄ + W_int.a₂ * W_int.c₄ : ℤ) : ZMod p) = 0
    (HasSplitNode → ∀ k : ℕ, (W_int.baseChange ℚ).LFunction (p ^ k) = 1) ∧
    (¬ HasSplitNode → ∀ k : ℕ, (W_int.baseChange ℚ).LFunction (p ^ k) = (-1 : ℤ) ^ k) := by
  let W := W_int.baseChange ℚ
  let W_p := W.baseChange ℚ_[p]
  have hΔ_int : W_p.Δ = (W_int.Δ : ℚ_[p]) := by
    dsimp [W_p, W]; simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
  have hc₄_int : W_p.c₄ = (W_int.c₄ : ℚ_[p]) := by
    dsimp [W_p, W]; simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄]
  have hΔ_ne : W_p.Δ ≠ 0 := by
    dsimp [W_p]
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    exact (map_ne_zero (algebraMap ℚ ℚ_[p])).mpr W.Δ'.ne_zero
  have hvΔ_lt : ((IsDiscreteValuationRing.maximalIdeal ℤ_[p]).valuation ℚ_[p]) W_p.Δ < 1 := by
    rw [hΔ_int]
    exact (padic_dvrValuation_intCast_lt_and_eq_one_iff p W_int.Δ).1.mpr hΔ_dvd
  have hvc₄_eq : ((IsDiscreteValuationRing.maximalIdeal ℤ_[p]).valuation ℚ_[p]) W_p.c₄ = 1 := by
    rw [hc₄_int]
    exact (padic_dvrValuation_intCast_lt_and_eq_one_iff p W_int.c₄).2.mpr hc₄_not_dvd
  have hnot_good : ¬ W_p.HasGoodReduction ℤ_[p] := fun hg ↦ hvΔ_lt.ne hg.goodReduction
  have hmult : W_p.HasMultiplicativeReduction ℤ_[p] :=
    (WeierstrassCurve.hasMultiplicativeReduction_iff ℤ_[p] W_p).mpr ⟨hmin, hvΔ_lt, hvc₄_eq⟩
  obtain ⟨hIM, _, _⟩ := padic_integralModel_and_reduction_of_intCurve W_int p
  have hsplit_iff :
      W_p.HasSplitMultiplicativeReduction ℤ_[p] ↔
        ∃ x : ZMod p,
          (W_int.c₄ : ZMod p) * x ^ 2 + ((W_int.a₁ * W_int.c₄ : ℤ) : ZMod p) * x -
            ((54 * W_int.b₆ - 3 * W_int.b₂ * W_int.b₄ + W_int.a₂ * W_int.c₄ : ℤ) : ZMod p) = 0 := by
    let Q_Z : ℤ[X] :=
      C W_int.c₄ * X ^ 2 + C (W_int.a₁ * W_int.c₄) * X -
        C (54 * W_int.b₆ - 3 * W_int.b₂ * W_int.b₄ + W_int.a₂ * W_int.c₄)
    have hQ_padic :
        C (W_int.baseChange ℤ_[p]).c₄ * X ^ 2 +
          C ((W_int.baseChange ℤ_[p]).a₁ * (W_int.baseChange ℤ_[p]).c₄) * X -
          C (54 * (W_int.baseChange ℤ_[p]).b₆ -
            3 * (W_int.baseChange ℤ_[p]).b₂ * (W_int.baseChange ℤ_[p]).b₄ +
            (W_int.baseChange ℤ_[p]).a₂ * (W_int.baseChange ℤ_[p]).c₄) =
        Polynomial.map (algebraMap ℤ ℤ_[p]) Q_Z := by
      dsimp [Q_Z]
      simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄,
        WeierstrassCurve.map_b₂, WeierstrassCurve.map_b₄, WeierstrassCurve.map_b₆,
        WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
        Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_C, Polynomial.map_X, Polynomial.map_ofNat, map_mul, map_sub, map_add, map_ofNat]
      rfl
    have hQ_zmod :
        Polynomial.map (algebraMap ℤ (ZMod p)) Q_Z =
          C (W_int.c₄ : ZMod p) * X ^ 2 + C ((W_int.a₁ * W_int.c₄ : ℤ) : ZMod p) * X -
            C ((54 * W_int.b₆ - 3 * W_int.b₂ * W_int.b₄ + W_int.a₂ * W_int.c₄ : ℤ) : ZMod p) := by
      dsimp [Q_Z]
      simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_C, Polynomial.map_X]
      rfl
    have hc₄_zmod_ne : (W_int.c₄ : ZMod p) ≠ 0 := by
      rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    rw [WeierstrassCurve.hasSplitMultiplicativeReduction_iff]
    refine ⟨fun ⟨_, hsp⟩ ↦ ?_, fun hex ↦ ⟨hmult, ?_⟩⟩
    · rw [hIM, hQ_padic, Polynomial.map_map] at hsp
      have hsp_zmod := hsp.map (PadicInt.residueField (p := p)).toRingHom
      rw [Polynomial.map_map] at hsp_zmod
      have hhom : ((PadicInt.residueField (p := p)).toRingHom.comp
          ((algebraMap ℤ_[p] (IsLocalRing.ResidueField ℤ_[p])).comp (algebraMap ℤ ℤ_[p]))) =
          algebraMap ℤ (ZMod p) := Subsingleton.elim _ _
      rw [hhom, hQ_zmod] at hsp_zmod
      exact (quadratic_splits_iff_exists_root hc₄_zmod_ne).mp hsp_zmod
    · rw [hIM, hQ_padic, Polynomial.map_map]
      have hsp_zmod := (quadratic_splits_iff_exists_root hc₄_zmod_ne).mpr hex
      rw [← hQ_zmod] at hsp_zmod
      have hsp_res := hsp_zmod.map (PadicInt.residueField (p := p)).symm.toRingHom
      rw [Polynomial.map_map] at hsp_res
      have hhom : ((PadicInt.residueField (p := p)).symm.toRingHom.comp (algebraMap ℤ (ZMod p))) =
          (algebraMap ℤ_[p] (IsLocalRing.ResidueField ℤ_[p])).comp (algebraMap ℤ ℤ_[p]) :=
        Subsingleton.elim _ _
      rwa [hhom] at hsp_res
  let f : PowerSeries ℤ := W_p.localPowerSeries ℤ_[p]
  have hf0 : f.coeff 0 = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    exact dvr_constantCoeff_localPowerSeries ℤ_[p] W_p
  have hmul : f * (W_p.localPolynomial ℤ_[p] : PowerSeries ℤ) = 1 :=
    PowerSeries.invOfUnit_mul (W_p.localPolynomial ℤ_[p] : PowerSeries ℤ) 1
      (by simpa using dvr_constantCoeff_localPolynomial ℤ_[p] W_p)
  constructor
  · intro hsp_node
    have hsplit : W_p.HasSplitMultiplicativeReduction ℤ_[p] := hsplit_iff.mpr hsp_node
    have hpoly : W_p.localPolynomial ℤ_[p] = 1 - X := by
      rw [dvr_localPolynomial_eq_of_isMinimal ℤ_[p] W_p hΔ_ne,
        ite_eq_right hnot_good, ite_eq_left hsplit]
    have hrel : f - f * PowerSeries.X = 1 := by
      calc f - f * PowerSeries.X = f * (1 - PowerSeries.X) := by ring
        _ = f * (W_p.localPolynomial ℤ_[p] : PowerSeries ℤ) := by rw [hpoly]; push_cast; rfl
        _ = 1 := hmul
    have hcoeff : ∀ k : ℕ, f.coeff k = 1 := by
      intro k
      induction k with
      | zero => exact hf0
      | succ k ih =>
        have hck := congrArg (PowerSeries.coeff (k + 1)) hrel
        simp only [map_sub, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero k)] at hck
        have hx : PowerSeries.coeff (k + 1) (f * PowerSeries.X) = f.coeff k := by simp
        rw [hx, ih] at hck
        linarith
    intro k
    rw [ratLFunction_prime_pow_eq_padic_localPowerSeries_coeff W p k]
    exact hcoeff k
  · intro hnot_node
    have hnot_split : ¬ W_p.HasSplitMultiplicativeReduction ℤ_[p] :=
      fun hs ↦ hnot_node (hsplit_iff.mp hs)
    have hpoly : W_p.localPolynomial ℤ_[p] = 1 + X := by
      rw [dvr_localPolynomial_eq_of_isMinimal ℤ_[p] W_p hΔ_ne,
        ite_eq_right hnot_good, ite_eq_right hnot_split, ite_eq_left hmult]
    have hrel : f + f * PowerSeries.X = 1 := by
      calc f + f * PowerSeries.X = f * (1 + PowerSeries.X) := by ring
        _ = f * (W_p.localPolynomial ℤ_[p] : PowerSeries ℤ) := by rw [hpoly]; push_cast; rfl
        _ = 1 := hmul
    have hcoeff : ∀ k : ℕ, f.coeff k = (-1 : ℤ) ^ k := by
      intro k
      induction k with
      | zero => simp [hf0]
      | succ k ih =>
        have hck := congrArg (PowerSeries.coeff (k + 1)) hrel
        simp only [map_add, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero k)] at hck
        have hx : PowerSeries.coeff (k + 1) (f * PowerSeries.X) = f.coeff k := by simp
        rw [hx, ih] at hck
        rw [pow_succ]
        linarith
    intro k
    rw [ratLFunction_prime_pow_eq_padic_localPowerSeries_coeff W p k]
    exact hcoeff k

end GlobalMinimalEulerProductAndRecurrence

/-! ## Section 3: Deuring Hasse-Invariant Congruence, `8`-Divisibility on `X₀(24)`, and Exact `X₀(24)^{(q)}` Quadratic-Twist `L`-Function Identity -/

section SplitCubicQuadraticTwistAndX024LFunction

/-- Every Weierstrass curve over a finite field has finitely many affine points. -/
theorem finite_weierstrassPoint_of_fintype {F : Type*} [Field F] [Fintype F]
    (W_F : WeierstrassCurve F) : Finite W_F.toAffine.Point := by
  let toOpt : W_F.toAffine.Point → Option (F × F)
    | 0 => none
    | Point.some x y _ => some (x, y)
  have hinj : Function.Injective toOpt := by
    intro P₁ P₂ h
    rcases P₁ with _ | ⟨x₁, y₁, h₁⟩ <;> rcases P₂ with _ | ⟨x₂, y₂, h₂⟩
    · rfl
    · simp [toOpt] at h
    · simp [toOpt] at h
    · simp only [toOpt, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      rfl
  exact Finite.of_injective toOpt hinj

/-- Over any finite field `F` of characteristic `≠ 2`, any elliptic Weierstrass curve `W_F` with
`W_F.a₁ = 0` and `W_F.a₃ = 0` (`y² = x³ + a₂ x² + a₄ x + a₆`) satisfies
`(|F| : ℤ) + 1 - (Nat.card W_F.toAffine.Point : ℤ) =
  - ∑ x : F, quadraticChar F (x ^ 3 + W_F.a₂ * x ^ 2 + W_F.a₄ * x + W_F.a₆)`. -/
theorem trace_frobenius_eq_neg_sum_quadraticChar {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) (W_F : WeierstrassCurve F) [W_F.IsElliptic]
    (ha₁ : W_F.a₁ = 0) (ha₃ : W_F.a₃ = 0) :
    (Fintype.card F : ℤ) + 1 - (Nat.card W_F.toAffine.Point : ℤ) =
      - ∑ x : F, quadraticChar F (x ^ 3 + W_F.a₂ * x ^ 2 + W_F.a₄ * x + W_F.a₆) := by
  let g : F → F := fun x ↦ x ^ 3 + W_F.a₂ * x ^ 2 + W_F.a₄ * x + W_F.a₆
  let S : Finset (F × F) := Finset.univ.filter (fun p : F × F ↦ p.2 ^ 2 = g p.1)
  have heq_iff : ∀ x y : F, W_F.toAffine.Nonsingular x y ↔ y ^ 2 = g x := by
    intro x y
    rw [← W_F.toAffine.equation_iff_nonsingular, WeierstrassCurve.Affine.equation_iff]
    change y ^ 2 + W_F.a₁ * x * y + W_F.a₃ * y =
      x ^ 3 + W_F.a₂ * x ^ 2 + W_F.a₄ * x + W_F.a₆ ↔ y ^ 2 = g x
    rw [ha₁, ha₃]
    dsimp [g]
    constructor <;> intro h <;> linear_combination h
  let ePt : Option {p : F × F // p ∈ S} ≃ W_F.toAffine.Point :=
    { toFun := fun o ↦ match o with
        | none => 0
        | some ⟨⟨x, y⟩, hp⟩ =>
            Point.some x y ((heq_iff x y).mpr (Finset.mem_filter.mp hp).2)
      invFun := fun P ↦ match P with
        | 0 => none
        | Point.some x y h =>
            some ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (heq_iff x y).mp h⟩⟩
      left_inv := fun o ↦ by
        rcases o with _ | ⟨⟨x, y⟩, hp⟩ <;> rfl
      right_inv := fun P ↦ by
        rcases P with _ | ⟨x, y, h⟩ <;> rfl }
  have hcard_pt : Nat.card W_F.toAffine.Point = 1 + S.card := by
    rw [← Nat.card_congr ePt, Nat.card_eq_fintype_card, Fintype.card_option,
      Fintype.card_coe]
    omega
  have hS_fib : (S.card : ℤ) = ∑ x : F, (quadraticChar F (g x) + 1) := by
    let fib : F → Finset (F × F) := fun x ↦
      ({y : F | y ^ 2 = g x}.toFinset).map ⟨fun y ↦ (x, y), fun y₁ y₂ h ↦ (Prod.mk.inj h).2⟩
    have hbij : S = Finset.univ.biUnion fib := by
      ext ⟨x, y⟩
      simp only [S, fib, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_map, Set.mem_toFinset, Set.mem_ofPred_eq]
      constructor
      · intro h; exact ⟨x, y, h, rfl⟩
      · rintro ⟨a, b, hb, hmk⟩
        rcases Prod.mk.inj hmk with ⟨rfl, rfl⟩
        exact hb
    rw [hbij, Finset.card_biUnion]
    · push_cast
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      dsimp [fib]
      rw [Finset.card_map]
      exact quadraticChar_card_sqrts hchar (g x)
    · intro x₁ _ x₂ _ hne
      change Disjoint (fib x₁) (fib x₂)
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      rcases Finset.mem_map.mp hp₁ with ⟨y₁, _, heq₁⟩
      rcases Finset.mem_map.mp hp₂ with ⟨y₂, _, heq₂⟩
      have hx₁ : p.1 = x₁ := congrArg Prod.fst heq₁.symm
      have hx₂ : p.1 = x₂ := congrArg Prod.fst heq₂.symm
      exact hne (hx₁.symm.trans hx₂)
  rw [hcard_pt]
  push_cast
  rw [hS_fib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  linarith

/-- Sum of `k`-th powers `∑ x : ZMod p, x ^ k` over `ZMod p` for `k < 2 * (p - 1)` (`p` odd prime):
equals `-1` at `k = p - 1` and `0` for all other `k < 2 * (p - 1)`. -/
theorem sum_zmod_pow_of_lt_two_mul_sub_one {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    {k : ℕ} (hk : k < 2 * (p - 1)) :
    (∑ x : ZMod p, x ^ k) = if k = p - 1 then (-1 : ZMod p) else 0 := by
  have hp_ge3 : 3 ≤ p := by
    have h2 := hp.1.two_le
    omega
  by_cases hk0 : k = 0
  · subst hk0
    rw [ite_eq_right (by omega : 0 ≠ p - 1)]
    simp [Finset.card_univ, ZMod.card]
  · by_cases hkp : k = p - 1
    · subst hkp
      rw [ite_eq_left rfl]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)),
        zero_pow (by omega : p - 1 ≠ 0), zero_add]
      have hones : ∀ x ∈ (Finset.univ.erase (0 : ZMod p)), x ^ (p - 1) = 1 := by
        intro x hx
        exact ZMod.pow_card_sub_one_eq_one (Finset.ne_of_mem_erase hx)
      rw [Finset.sum_congr rfl hones, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ 0),
        Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one, Nat.cast_sub hp.1.one_lt.le,
        ZMod.natCast_self, zero_sub]
      simp
    · rw [ite_eq_right hkp]
      obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
      have hord : orderOf g = p - 1 := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
          ZMod.card_units_eq_totient, Nat.totient_prime hp.1]
      have hnot_dvd : ¬ (orderOf g ∣ k) := by
        rw [hord]
        rintro ⟨m, rfl⟩
        rcases m with _ | _ | m
        · simp at hk0
        · simp at hkp
        · nlinarith
      have hgk_ne1 : g ^ k ≠ 1 := fun h1 ↦ hnot_dvd (orderOf_dvd_of_pow_eq_one h1)
      have hgk_val_ne1 : ((g : ZMod p) ^ k) ≠ 1 := by
        intro h1
        apply hgk_ne1
        ext
        simpa using h1
      let S_k : ZMod p := ∑ x : ZMod p, x ^ k
      have hscale : ((g : ZMod p) ^ k) * S_k = S_k := by
        dsimp [S_k]
        rw [Finset.mul_sum]
        refine Finset.sum_equiv (Equiv.mulLeft₀ (g : ZMod p) g.ne_zero)
          (fun _ ↦ by simp) fun x _ ↦ ?_
        change (g : ZMod p) ^ k * x ^ k = ((g : ZMod p) * x) ^ k
        rw [mul_pow]
      have hsub0 : (((g : ZMod p) ^ k) - 1) * S_k = 0 := by
        linear_combination hscale
      exact (mul_eq_zero.mp hsub0).resolve_left (sub_ne_zero.mpr hgk_val_ne1)

/-- **Deuring's Polynomial Hasse-Invariant Formula Over `ZMod p` (`p` Odd Prime)**:
For any elliptic Weierstrass curve `W_F : WeierstrassCurve (ZMod p)` (`p ≠ 2`) of the form
`y² = f(x) = x³ + a₂ x² + a₄ x + a₆` (`a₁ = 0, a₃ = 0`),
`(((p : ℤ) + 1 - (Nat.card W_F.toAffine.Point : ℤ) : ℤ) : ZMod p) =
  ((X ^ 3 + C W_F.a₂ * X ^ 2 + C W_F.a₄ * X + C W_F.a₆) ^ ((p - 1) / 2)).coeff (p - 1)`. -/
theorem deuring_hasse_coeff_zmod {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (W_F : WeierstrassCurve (ZMod p)) [W_F.IsElliptic]
    (ha₁ : W_F.a₁ = 0) (ha₃ : W_F.a₃ = 0) :
    (((p : ℤ) + 1 - (Nat.card W_F.toAffine.Point : ℤ) : ℤ) : ZMod p) =
      ((X ^ 3 + C W_F.a₂ * X ^ 2 + C W_F.a₄ * X + C W_F.a₆ : (ZMod p)[X]) ^
        ((p - 1) / 2)).coeff (p - 1) := by
  have hp_ge3 : 3 ≤ p := by have := hp.1.two_le; omega
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact hp2
  have htr := trace_frobenius_eq_neg_sum_quadraticChar hchar W_F ha₁ ha₃
  rw [ZMod.card p] at htr
  let f : (ZMod p)[X] := X ^ 3 + C W_F.a₂ * X ^ 2 + C W_F.a₄ * X + C W_F.a₆
  let P : (ZMod p)[X] := f ^ ((p - 1) / 2)
  have hhalf_eq : p / 2 = (p - 1) / 2 := by
    have hodd : p % 2 = 1 := (hp.1.eq_two_or_odd).resolve_left hp2
    omega
  have hcast_tr :
      (((p : ℤ) + 1 - (Nat.card W_F.toAffine.Point : ℤ) : ℤ) : ZMod p) =
        - ∑ x : ZMod p, P.eval x := by
    have hc := congrArg (Int.cast : ℤ → ZMod p) htr
    rw [Int.cast_neg, Int.cast_sum] at hc
    refine hc.trans ?_
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [quadraticChar_eq_pow_of_char_ne_two' hchar, ZMod.card p, hhalf_eq]
    dsimp [P, f]
    simp
  rw [hcast_tr]
  have hf_deg : f.natDegree ≤ 3 := by
    dsimp [f]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
      exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  have hP_deg_lt : P.natDegree < 2 * (p - 1) := by
    have h1 : P.natDegree ≤ ((p - 1) / 2) * f.natDegree := Polynomial.natDegree_pow_le
    have h2 : ((p - 1) / 2) * f.natDegree ≤ ((p - 1) / 2) * 3 :=
      Nat.mul_le_mul_left _ hf_deg
    omega
  have heval_sum : ∀ x : ZMod p,
      P.eval x = ∑ k ∈ Finset.range (2 * (p - 1)), P.coeff k * x ^ k := by
    intro x
    rw [Polynomial.eval_eq_sum_range' hP_deg_lt]
  simp_rw [heval_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ k ∈ Finset.range (2 * (p - 1)),
      (∑ x : ZMod p, P.coeff k * x ^ k) =
        if k = p - 1 then -P.coeff (p - 1) else 0 := by
    intro k hk
    rw [← Finset.mul_sum, sum_zmod_pow_of_lt_two_mul_sub_one hp2 (Finset.mem_range.mp hk)]
    by_cases hkp : k = p - 1
    · subst hkp; simp
    · simp [hkp]
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_range.mpr (by omega : p - 1 < 2 * (p - 1))), neg_neg]

/-- **Split-Cubic Quadratic-Twist Trace Formula Over `ZMod p` (`p` Odd Prime)**:
For any `e₁, e₂, e₃, d : ℤ` and odd prime `p` (`p ≠ 2`) with `(d : ZMod p) ≠ 0` such that both
`W_base := (cubicCurveOver e₁ e₂ e₃).baseChange (ZMod p)` and
`W_tw := (cubicCurveOver (d * e₁) (d * e₂) (d * e₃)).baseChange (ZMod p)` are elliptic,
`((p : ℤ) + 1 - (Nat.card W_tw.toAffine.Point : ℤ)) =
  legendreSym p d * ((p : ℤ) + 1 - (Nat.card W_base.toAffine.Point : ℤ))`. -/
theorem splitCubic_quadraticTwist_trace_zmod {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (e₁ e₂ e₃ d : ℤ) (hd : (d : ZMod p) ≠ 0)
    [(cubicCurveOver e₁ e₂ e₃ |>.baseChange (ZMod p)).IsElliptic]
    [(cubicCurveOver (d * e₁) (d * e₂) (d * e₃) |>.baseChange (ZMod p)).IsElliptic] :
    let W_base := (cubicCurveOver e₁ e₂ e₃).baseChange (ZMod p)
    let W_tw := (cubicCurveOver (d * e₁) (d * e₂) (d * e₃)).baseChange (ZMod p)
    ((p : ℤ) + 1 - (Nat.card W_tw.toAffine.Point : ℤ)) =
      legendreSym p d * ((p : ℤ) + 1 - (Nat.card W_base.toAffine.Point : ℤ)) := by
  let W_base := (cubicCurveOver e₁ e₂ e₃).baseChange (ZMod p)
  let W_tw := (cubicCurveOver (d * e₁) (d * e₂) (d * e₃)).baseChange (ZMod p)
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]; exact hp2
  have htr_base := trace_frobenius_eq_neg_sum_quadraticChar hchar W_base
    (by simp [W_base, cubicCurveOver, WeierstrassCurve.baseChange])
    (by simp [W_base, cubicCurveOver, WeierstrassCurve.baseChange])
  have htr_tw := trace_frobenius_eq_neg_sum_quadraticChar hchar W_tw
    (by simp [W_tw, cubicCurveOver, WeierstrassCurve.baseChange])
    (by simp [W_tw, cubicCurveOver, WeierstrassCurve.baseChange])
  rw [ZMod.card p] at htr_base htr_tw
  dsimp only
  change ((p : ℤ) + 1 - (Nat.card W_tw.toAffine.Point : ℤ)) =
    legendreSym p d * ((p : ℤ) + 1 - (Nat.card W_base.toAffine.Point : ℤ))
  rw [htr_tw, htr_base, mul_neg, neg_inj, Finset.mul_sum]
  refine (Finset.sum_equiv (Equiv.mulLeft₀ (d : ZMod p) hd) (fun _ ↦ by simp) fun u _ ↦ ?_).symm
  have hcubic_scale :
      ((d : ZMod p) * u) ^ 3 + W_tw.a₂ * ((d : ZMod p) * u) ^ 2 +
        W_tw.a₄ * ((d : ZMod p) * u) + W_tw.a₆ =
      ((d : ZMod p) ^ 2) * ((d : ZMod p) *
        (u ^ 3 + W_base.a₂ * u ^ 2 + W_base.a₄ * u + W_base.a₆)) := by
    have halg : ∀ z : ℤ, algebraMap ℤ (ZMod p) z = (z : ZMod p) := fun _ ↦ rfl
    dsimp [W_tw, W_base]
    simp only [cubicCurveOver, WeierstrassCurve.baseChange, WeierstrassCurve.map, halg]
    push_cast
    ring
  change legendreSym p d *
      quadraticChar (ZMod p) (u ^ 3 + W_base.a₂ * u ^ 2 + W_base.a₄ * u + W_base.a₆) =
    quadraticChar (ZMod p)
      (((d : ZMod p) * u) ^ 3 + W_tw.a₂ * ((d : ZMod p) * u) ^ 2 +
        W_tw.a₄ * ((d : ZMod p) * u) + W_tw.a₆)
  rw [hcubic_scale, map_mul, map_mul, quadraticChar_sq_one' hd, one_mul]
  rfl

/-- Integer Weierstrass model `y² = (x + 2)(x - 1)(x - 2) = x³ - x² - 4 x + 4` of `X₀(24)`. -/
def x024AlgCurveInt : WeierstrassCurve ℤ :=
  cubicCurveOver (-2 : ℤ) 1 2

/-- Integer Weierstrass model `y² = (x + 2 q)(x - q)(x - 2 q)` of `X₀(24)^{(q)}`. -/
def x024AlgTwistInt (q : ℕ) : WeierstrassCurve ℤ :=
  cubicCurveOver (-2 * (q : ℤ)) (q : ℤ) (2 * (q : ℤ))

theorem x024AlgCurveInt_baseChange_rat : x024AlgCurveInt.baseChange ℚ = x024AlgCurve := by
  unfold x024AlgCurve x024Curve
  rw [x024AlgCurveInt, cubicCurveOver_baseChange]
  simpa using cubicCurveOver_rat_eq (-2 : ℚ) 1 2

theorem x024AlgTwistInt_baseChange_rat (q : ℕ) :
    (x024AlgTwistInt q).baseChange ℚ = x024AlgTwist q := by
  unfold x024AlgTwist x024Twist
  rw [x024AlgTwistInt, cubicCurveOver_baseChange]
  have heq : ((-2 * (q : ℤ) : ℤ) : ℚ) = -2 * (q : ℚ) := by push_cast; ring
  have heq2 : ((2 * (q : ℤ) : ℤ) : ℚ) = 2 * (q : ℚ) := by push_cast; ring
  change cubicCurveOver ((-2 * (q : ℤ) : ℤ) : ℚ) ((q : ℤ) : ℚ) ((2 * (q : ℤ) : ℤ) : ℚ) = _
  rw [heq, Int.cast_natCast, heq2]
  exact cubicCurveOver_rat_eq (-2 * (q : ℚ)) (q : ℚ) (2 * (q : ℚ))

theorem x024AlgCurveInt_Δ_and_c₄ :
    x024AlgCurveInt.Δ = 2304 ∧ x024AlgCurveInt.c₄ = 208 := by
  constructor <;> decide

theorem x024AlgTwistInt_Δ_and_c₄ (q : ℕ) :
    (x024AlgTwistInt q).Δ = 2304 * (q : ℤ) ^ 6 ∧
    (x024AlgTwistInt q).c₄ = 208 * (q : ℤ) ^ 2 := by
  have hbc := x024AlgTwistInt_baseChange_rat q
  have hΔ := x024AlgTwist_Δ q
  have hc₄ := x024AlgTwist_c₄ q
  rw [← hbc, WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ] at hΔ
  rw [← hbc, WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄] at hc₄
  change ((x024AlgTwistInt q).Δ : ℚ) = 2304 * (q : ℚ) ^ 6 at hΔ
  change ((x024AlgTwistInt q).c₄ : ℚ) = 208 * (q : ℚ) ^ 2 at hc₄
  refine ⟨Int.cast_injective (α := ℚ) ?_, Int.cast_injective (α := ℚ) ?_⟩
  · push_cast; exact hΔ
  · push_cast; exact hc₄

/-- `x024AlgCurve` (`X₀(24)`) is a global minimal Weierstrass model over `ℤ`. -/
theorem x024AlgCurve_isGlobalMinimalModel : IsGlobalMinimalModel x024AlgCurve := by
  have hint : WeierstrassCurve.IsIntegral ℤ x024AlgCurve :=
    ⟨x024AlgCurveInt, x024AlgCurveInt_baseChange_rat.symm⟩
  have hΔ : ((2304 : ℤ) : ℚ) = x024AlgCurve.Δ := by
    rw [show x024AlgCurve = x024Curve from rfl, x024Curve_Δ]
    norm_num
  refine isGlobalMinimalModel_of_forall_padicValNat_Δ_lt_twelve x024AlgCurve hint hΔ fun p hp_pr ↦ ?_
  let hp : Fact p.Prime := ⟨hp_pr⟩
  change padicValNat p 2304 < 12
  have hfac : (2304 : ℕ) = 2 ^ 8 * 3 ^ 2 := by norm_num
  by_cases hp2 : p = 2
  · subst hp2
    rw [hfac, padicValNat.mul (by norm_num) (by norm_num), padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd (by decide)]
    omega
  · by_cases hp3 : p = 3
    · subst hp3
      rw [hfac, padicValNat.mul (by norm_num) (by norm_num),
        padicValNat.eq_zero_of_not_dvd (by decide), padicValNat.prime_pow]
      omega
    · have hnot : ¬ (p ∣ 2304) := by
        intro hd
        rw [hfac] at hd
        rcases hp.1.dvd_mul.mp hd with h2 | h3
        · exact hp2 ((Nat.Prime.eq_one_or_self_of_dvd (by decide) p (hp.1.dvd_of_dvd_pow h2)).resolve_left hp.1.ne_one)
        · exact hp3 ((Nat.Prime.eq_one_or_self_of_dvd (by decide) p (hp.1.dvd_of_dvd_pow h3)).resolve_left hp.1.ne_one)
      rw [padicValNat.eq_zero_of_not_dvd hnot]
      omega

/-- **Complete `LFunction` Characterization of `x024AlgCurve` (`X₀(24)`) Across All Primes**:
1. `x024AlgCurve.LFunction 1 = 1` and coprime multiplicativity;
2. `∀ k, x024AlgCurve.LFunction (2 ^ (k + 1)) = 0` (additive reduction at `2`);
3. `∀ k, x024AlgCurve.LFunction (3 ^ k) = (-1 : ℤ) ^ k` (nonsplit multiplicative reduction at `3`);
4. For every prime `p ≥ 5` (`p ≠ 2, p ≠ 3`),
   `x024AlgCurve.LFunction p = (p : ℤ) + 1 - Nat.card (x024AlgCurveInt.baseChange (ZMod p)).toAffine.Point`
   and `∀ k, x024AlgCurve.LFunction (p ^ (k + 2)) = x024AlgCurve.LFunction p * x024AlgCurve.LFunction (p ^ (k + 1)) - p * x024AlgCurve.LFunction (p ^ k)`. -/
theorem x024AlgCurve_LFunction_characterization :
    x024AlgCurve.LFunction 1 = 1 ∧
    (∀ {m n : ℕ}, Nat.Coprime m n →
      x024AlgCurve.LFunction (m * n) = x024AlgCurve.LFunction m * x024AlgCurve.LFunction n) ∧
    (∀ k : ℕ, x024AlgCurve.LFunction (2 ^ (k + 1)) = 0) ∧
    (∀ k : ℕ, x024AlgCurve.LFunction (3 ^ k) = (-1 : ℤ) ^ k) ∧
    (∀ {p : ℕ}, p.Prime → p ≠ 2 → p ≠ 3 →
      x024AlgCurve.LFunction p =
        (p : ℤ) + 1 - (Nat.card (x024AlgCurveInt.baseChange (ZMod p)).toAffine.Point : ℤ) ∧
      ∀ k : ℕ,
        x024AlgCurve.LFunction (p ^ (k + 2)) =
          x024AlgCurve.LFunction p * x024AlgCurve.LFunction (p ^ (k + 1)) -
            (p : ℤ) * x024AlgCurve.LFunction (p ^ k)) := by
  have hbc := x024AlgCurveInt_baseChange_rat
  have _ : (x024AlgCurveInt.baseChange ℚ).IsElliptic := by
    rw [hbc]; infer_instance
  have hmin_all : ∀ (p : ℕ) [Fact p.Prime],
      WeierstrassCurve.IsMinimal ℤ_[p] ((x024AlgCurveInt.baseChange ℚ).baseChange ℚ_[p]) := by
    intro p _
    rw [hbc]
    exact x024AlgCurve_isGlobalMinimalModel.2 p
  obtain ⟨hΔ, hc₄⟩ := x024AlgCurveInt_Δ_and_c₄
  refine ⟨ratLFunction_one x024AlgCurve, fun hcop ↦ ratLFunction_mul_of_coprime x024AlgCurve hcop,
    ?_, ?_, ?_⟩
  · intro k
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let _ := hmin_all 2
    rw [← hbc]
    exact ratLFunction_additive_prime_pow_succ x024AlgCurveInt 2
      (by rw [hΔ]; decide) (by rw [hc₄]; decide) k
  · intro k
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    let _ := hmin_all 3
    rw [← hbc]
    have hmult3 := (ratLFunction_multiplicative_prime_pow x024AlgCurveInt 3
      (by rw [hΔ]; decide) (by rw [hc₄]; decide)).2
    refine hmult3 ?_ k
    rintro ⟨x, hx⟩
    have hval : (208 : ZMod 3) * x ^ 2 - 560 = 0 := by
      simpa [x024AlgCurveInt, cubicCurveOver, WeierstrassCurve.c₄, WeierstrassCurve.b₂,
        WeierstrassCurve.b₄, WeierstrassCurve.b₆] using hx
    revert x hval
    decide
  · intro p hp hp2 hp3
    let _ : Fact p.Prime := ⟨hp⟩
    let _ := hmin_all p
    have hnot_dvd : ¬ ((p : ℤ) ∣ x024AlgCurveInt.Δ) := by
      rw [hΔ]
      intro hd
      have hnat : p ∣ 2304 := Int.natCast_dvd_natCast.mp hd
      have hfac : (2304 : ℕ) = 2 ^ 8 * 3 ^ 2 := by norm_num
      rw [hfac] at hnat
      rcases hp.dvd_mul.mp hnat with h2 | h3
      · exact hp2 ((Nat.Prime.eq_one_or_self_of_dvd (by decide) p (hp.dvd_of_dvd_pow h2)).resolve_left hp.ne_one)
      · exact hp3 ((Nat.Prime.eq_one_or_self_of_dvd (by decide) p (hp.dvd_of_dvd_pow h3)).resolve_left hp.ne_one)
    rw [← hbc]
    exact ratLFunction_good_prime_and_recurrence x024AlgCurveInt p hnot_dvd

/-- **`8`-Divisibility, Trivial Bound, and Deuring Hasse-Invariant Congruence on `x024AlgCurve`
(`p ≥ 5` Prime)**:
For every prime `p ≥ 5` (`p ≠ 2, p ≠ 3`),
1. `8 ∣ Nat.card (x024AlgCurveInt.baseChange (ZMod p)).toAffine.Point`;
2. `(8 : ℤ) ∣ (((p : ℤ) + 1) - x024AlgCurve.LFunction p)` and
   `|x024AlgCurve.LFunction p| ≤ (p : ℤ) + 1`; and
3. `(x024AlgCurve.LFunction p : ZMod p) =
   (((X + C (2 : ZMod p)) * (X - C (1 : ZMod p)) * (X - C (2 : ZMod p))) ^
     ((p - 1) / 2)).coeff (p - 1)`. -/
theorem x024AlgCurve_eight_dvd_and_hasseCoeff {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    8 ∣ Nat.card (x024AlgCurveInt.baseChange (ZMod p)).toAffine.Point ∧
    (8 : ℤ) ∣ (((p : ℤ) + 1) - x024AlgCurve.LFunction p) ∧
    |x024AlgCurve.LFunction p| ≤ (p : ℤ) + 1 ∧
    (x024AlgCurve.LFunction p : ZMod p) =
      (((X + C (2 : ZMod p)) * (X - C (1 : ZMod p)) * (X - C (2 : ZMod p)) : (ZMod p)[X]) ^
        ((p - 1) / 2)).coeff (p - 1) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    exact hp2 ((Nat.Prime.eq_one_or_self_of_dvd Nat.prime_two p hd).resolve_left hp.ne_one)
  have h3_ne : (3 : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h0
    exact hp3 ((Nat.Prime.eq_one_or_self_of_dvd Nat.prime_three p hd).resolve_left hp.ne_one)
  have hcurv_eq : x024AlgCurveInt.baseChange (ZMod p) =
      cubicCurveOver (2 : ZMod p) 1 (-2) := by
    unfold x024AlgCurveInt
    rw [cubicCurveOver_baseChange]
    simp only [map_neg, map_ofNat, map_one]
    calc cubicCurveOver (-2 : ZMod p) 1 2
        = cubicCurveOver (1 : ZMod p) (-2) 2 := cubicCurveOver_perm_12 1 (-2) 2
      _ = cubicCurveOver (2 : ZMod p) 1 (-2) := (cubicCurveOver_perm_13 (1 : ZMod p) (-2) 2).symm
  have h12_ne : (2 : ZMod p) ≠ 1 := by
    intro h; apply (one_ne_zero (α := ZMod p)); linear_combination h
  have h23_ne : (1 : ZMod p) ≠ -2 := by
    intro h; apply h3_ne; linear_combination h
  have h31_ne : (-2 : ZMod p) ≠ 2 := by
    intro h
    have h4 : (2 : ZMod p) * (2 : ZMod p) = 0 := by linear_combination -h
    exact mul_ne_zero h2_ne h2_ne h4
  have _ : Finite (cubicCurveOver (2 : ZMod p) 1 (-2)).toAffine.Point :=
    finite_weierstrassPoint_of_fintype _
  have h8_nat : 8 ∣ Nat.card (x024AlgCurveInt.baseChange (ZMod p)).toAffine.Point := by
    rw [hcurv_eq]
    exact eight_dvd_card_cubicCurveOver_of_isSquare_sub h2_ne h12_ne h23_ne h31_ne
      ⟨1, by ring⟩ ⟨2, by ring⟩
  have hLp : x024AlgCurve.LFunction p =
      (p : ℤ) + 1 - (Nat.card (x024AlgCurveInt.baseChange (ZMod p)).toAffine.Point : ℤ) :=
    (x024AlgCurve_LFunction_characterization.2.2.2.2 hp hp2 hp3).1
  have h8_int : (8 : ℤ) ∣ (((p : ℤ) + 1) - x024AlgCurve.LFunction p) := by
    have hsub : ((p : ℤ) + 1) - x024AlgCurve.LFunction p =
        (Nat.card (x024AlgCurveInt.baseChange (ZMod p)).toAffine.Point : ℤ) := by linarith
    rw [hsub]
    exact Int.natCast_dvd_natCast.mpr h8_nat
  let W_F := x024AlgCurveInt.baseChange (ZMod p)
  have hΔ_F : W_F.Δ ≠ 0 := by
    dsimp [W_F]
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, x024AlgCurveInt_Δ_and_c₄.1]
    change ((2304 : ℤ) : ZMod p) ≠ 0
    have hfac : ((2304 : ℤ) : ZMod p) = (2 : ZMod p) ^ 8 * (3 : ZMod p) ^ 2 := by norm_num
    rw [hfac]
    exact mul_ne_zero (pow_ne_zero 8 h2_ne) (pow_ne_zero 2 h3_ne)
  let _ : W_F.IsElliptic := ⟨IsUnit.mk0 W_F.Δ hΔ_F⟩
  have htr_F := trace_frobenius_eq_neg_sum_quadraticChar
    (by rw [ZMod.ringChar_zmod_n]; exact hp2) W_F
    (by simp [W_F, x024AlgCurveInt, cubicCurveOver, WeierstrassCurve.baseChange])
    (by simp [W_F, x024AlgCurveInt, cubicCurveOver, WeierstrassCurve.baseChange])
  rw [ZMod.card p] at htr_F
  have habs_le : |x024AlgCurve.LFunction p| ≤ (p : ℤ) + 1 := by
    rw [hLp, htr_F, abs_neg]
    have hterm_le : ∀ x : ZMod p,
        |quadraticChar (ZMod p) (x ^ 3 + W_F.a₂ * x ^ 2 + W_F.a₄ * x + W_F.a₆)| ≤ (1 : ℤ) := by
      intro x
      set c := x ^ 3 + W_F.a₂ * x ^ 2 + W_F.a₄ * x + W_F.a₆
      by_cases hc0 : c = 0
      · rw [hc0, quadraticChar_zero, abs_zero]; norm_num
      · rcases quadraticChar_dichotomy hc0 with h1 | hn1
        · rw [h1]; norm_num
        · rw [hn1]; norm_num
    calc |∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + W_F.a₂ * x ^ 2 + W_F.a₄ * x + W_F.a₆)|
        ≤ ∑ x : ZMod p, |quadraticChar (ZMod p) (x ^ 3 + W_F.a₂ * x ^ 2 + W_F.a₄ * x + W_F.a₆)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x : ZMod p, (1 : ℤ) := Finset.sum_le_sum fun x _ ↦ hterm_le x
      _ = (p : ℤ) := by simp [Finset.card_univ, ZMod.card]
      _ ≤ (p : ℤ) + 1 := by omega
  have hhasse := deuring_hasse_coeff_zmod hp2 W_F
    (by simp [W_F, x024AlgCurveInt, cubicCurveOver, WeierstrassCurve.baseChange])
    (by simp [W_F, x024AlgCurveInt, cubicCurveOver, WeierstrassCurve.baseChange])
  rw [← hLp] at hhasse
  have hpoly_eq :
      (X ^ 3 + C W_F.a₂ * X ^ 2 + C W_F.a₄ * X + C W_F.a₆ : (ZMod p)[X]) =
        (X + C (2 : ZMod p)) * (X - C (1 : ZMod p)) * (X - C (2 : ZMod p)) := by
    have ha₂ : W_F.a₂ = (-1 : ZMod p) := by
      dsimp [W_F, x024AlgCurveInt]; simp [cubicCurveOver, WeierstrassCurve.baseChange]
    have ha₄ : W_F.a₄ = (-4 : ZMod p) := by
      dsimp [W_F, x024AlgCurveInt]; simp [cubicCurveOver, WeierstrassCurve.baseChange]
    have ha₆ : W_F.a₆ = (4 : ZMod p) := by
      dsimp [W_F, x024AlgCurveInt]; simp [cubicCurveOver, WeierstrassCurve.baseChange]
    rw [ha₂, ha₄, ha₆]
    simp only [map_neg, map_one, map_ofNat]
    ring
  rw [hpoly_eq] at hhasse
  exact ⟨h8_nat, h8_int, habs_le, hhasse⟩

private theorem exists_prime_pow_mul_coprime {p : ℕ} (hp : p.Prime) :
    ∀ n : ℕ, 1 ≤ n → ∃ k m : ℕ, 1 ≤ m ∧ ¬ (p ∣ m) ∧ n = p ^ k * m := by
  intro n
  refine Nat.strong_induction_on n fun n ih hn ↦ ?_
  by_cases hd : p ∣ n
  · obtain ⟨n', rfl⟩ := hd
    have hp_ge2 : 2 ≤ p := hp.two_le
    have hn'_pos : 1 ≤ n' := by
      by_contra h0; push Not at h0
      have : n' = 0 := by omega
      subst this; omega
    obtain ⟨k', m, hm_pos, hnot, rfl⟩ := ih n' (by nlinarith) hn'_pos
    exact ⟨k' + 1, m, hm_pos, hnot, by ring⟩
  · exact ⟨0, n, hn, hd, by simp⟩

/-- **Exact Quadratic-Twist `LFunction` Character Identity for `X₀(24)^{(q)}` (`q` Prime, `q % 24 = 5`)**:
For every prime `q` with `q % 24 = 5` and every `n : ℕ` (including `n = 0`, all powers of the bad
primes `2, 3, q`, and all prime powers `p ^ k` at good primes `p ≥ 5`),
`(x024AlgTwist q).LFunction n = legendreSym q (n : ℤ) * x024AlgCurve.LFunction n`. -/
theorem x024AlgTwist_LFunction_eq_legendreSym_mul (q : ℕ) [hq : Fact q.Prime]
    (hq24 : q % 24 = 5) :
    ∀ n : ℕ, (x024AlgTwist q).LFunction n = legendreSym q (n : ℤ) * x024AlgCurve.LFunction n := by
  let _ : NeZero q := ⟨hq.1.ne_zero⟩
  have hq2 : q ≠ 2 := by omega
  have hq3 : q ≠ 3 := by omega
  have hq4 : q % 4 = 1 := by omega
  have hbc_tw := x024AlgTwistInt_baseChange_rat q
  have _ : ((x024AlgTwistInt q).baseChange ℚ).IsElliptic := by
    rw [hbc_tw]; infer_instance
  have hmin_tw : ∀ (p : ℕ) [Fact p.Prime],
      WeierstrassCurve.IsMinimal ℤ_[p] (((x024AlgTwistInt q).baseChange ℚ).baseChange ℚ_[p]) := by
    intro p _
    rw [hbc_tw]
    exact (x024Twist_isGlobalMinimalModel q hq2 hq3).2 p
  obtain ⟨hΔ_tw, hc₄_tw⟩ := x024AlgTwistInt_Δ_and_c₄ q
  obtain ⟨hL1_base, hLcop_base, hL2_base, hL3_base, hLgood_base⟩ :=
    x024AlgCurve_LFunction_characterization
  have hppow : ∀ (p : ℕ), p.Prime → ∀ k : ℕ,
      (x024AlgTwist q).LFunction (p ^ k) =
        legendreSym q ((p ^ k : ℕ) : ℤ) * x024AlgCurve.LFunction (p ^ k) := by
    intro p hp
    let _ : Fact p.Prime := ⟨hp⟩
    by_cases hp2 : p = 2
    · subst hp2
      intro k
      cases k with
      | zero => simp [ratLFunction_one, hL1_base]
      | succ k =>
        let _ := hmin_tw 2
        have htw0 : (x024AlgTwist q).LFunction (2 ^ (k + 1)) = 0 := by
          rw [← hbc_tw]
          refine ratLFunction_additive_prime_pow_succ (x024AlgTwistInt q) 2 ?_ ?_ k
          · rw [hΔ_tw]; exact dvd_mul_of_dvd_left (by decide) _
          · rw [hc₄_tw]; exact dvd_mul_of_dvd_left (by decide) _
        rw [htw0, hL2_base k, mul_zero]
    · by_cases hp3 : p = 3
      · subst hp3
        let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
        let _ := hmin_tw 3
        have hq_mod3 : (q : ZMod 3) = 2 := by
          have hm : q % 3 = 2 := by omega
          rw [← Nat.div_add_mod q 3, hm]
          push_cast
          have h30 : (3 : ZMod 3) = 0 := rfl
          rw [h30, zero_mul, zero_add]
        have hleg_q3 : legendreSym q ((3 : ℕ) : ℤ) = -1 := by
          rw [← legendreSym.quadratic_reciprocity_one_mod_four hq4 (by decide : 3 ≠ 2)]
          rw [legendreSym, quadraticChar_neg_one_iff_not_isSquare, Int.cast_natCast, hq_mod3]
          decide
        have hc₄_not3 : ¬ (((3 : ℕ) : ℤ) ∣ (x024AlgTwistInt q).c₄) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hc₄_tw]
          push_cast
          rw [hq_mod3]
          decide
        have hsplit3 : ∀ k : ℕ, (x024AlgTwist q).LFunction (3 ^ k) = 1 := by
          rw [← hbc_tw]
          refine (ratLFunction_multiplicative_prime_pow (x024AlgTwistInt q) 3
            (by rw [hΔ_tw]; exact dvd_mul_of_dvd_left (by decide) _) hc₄_not3).1 ?_
          refine ⟨(1 : ZMod 3), ?_⟩
          simp only [x024AlgTwistInt, cubicCurveOver, WeierstrassCurve.c₄,
            WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
          push_cast
          rw [hq_mod3]
          decide
        intro k
        rw [hsplit3 k, hL3_base k, Nat.cast_pow,
          ← legendreSym.hom_apply, map_pow, legendreSym.hom_apply, hleg_q3, ← mul_pow]
        norm_num
      · by_cases hpq : p = q
        · subst hpq
          intro k
          cases k with
          | zero => simp [ratLFunction_one, hL1_base]
          | succ k =>
            let _ := hmin_tw p
            have htw0 : (x024AlgTwist p).LFunction (p ^ (k + 1)) = 0 := by
              rw [← x024AlgTwistInt_baseChange_rat p]
              refine ratLFunction_additive_prime_pow_succ (x024AlgTwistInt p) p ?_ ?_ k
              · rw [(x024AlgTwistInt_Δ_and_c₄ p).1]
                exact dvd_mul_of_dvd_right (dvd_pow_self (p : ℤ) (by decide)) _
              · rw [(x024AlgTwistInt_Δ_and_c₄ p).2]
                exact dvd_mul_of_dvd_right (dvd_pow_self (p : ℤ) (by decide)) _
            have hleg0 : legendreSym p (((p ^ (k + 1) : ℕ) : ℤ)) = 0 := by
              rw [Nat.cast_pow, ← legendreSym.hom_apply, map_pow, legendreSym.hom_apply]
              have hp0 : legendreSym p (p : ℤ) = 0 := by
                rw [legendreSym.eq_zero_iff, Int.cast_natCast, ZMod.natCast_self]
              rw [hp0, zero_pow (Nat.succ_ne_zero k)]
            rw [htw0, hleg0, zero_mul]
        · -- Good prime `p ∉ {2, 3, q}`
          let _ := hmin_tw p
          have hnot_dvd_tw : ¬ ((p : ℤ) ∣ (x024AlgTwistInt q).Δ) := by
            rw [hΔ_tw]
            intro hd
            have hnat : p ∣ 2304 * q ^ 6 := by
              have hcast : ((2304 * q ^ 6 : ℕ) : ℤ) = 2304 * (q : ℤ) ^ 6 := by push_cast; ring
              rw [← hcast] at hd
              exact Int.natCast_dvd_natCast.mp hd
            rcases hp.dvd_mul.mp hnat with h2304 | hq6
            · have hfac : (2304 : ℕ) = 2 ^ 8 * 3 ^ 2 := by norm_num
              rw [hfac] at h2304
              rcases hp.dvd_mul.mp h2304 with h2 | h3
              · exact hp2 ((Nat.Prime.eq_one_or_self_of_dvd Nat.prime_two p (hp.dvd_of_dvd_pow h2)).resolve_left hp.ne_one)
              · exact hp3 ((Nat.Prime.eq_one_or_self_of_dvd Nat.prime_three p (hp.dvd_of_dvd_pow h3)).resolve_left hp.ne_one)
            · exact hpq ((hq.1.eq_one_or_self_of_dvd p (hp.dvd_of_dvd_pow hq6)).resolve_left hp.ne_one)
          have hgood_tw :
              (x024AlgTwist q).LFunction p =
                (p : ℤ) + 1 - (Nat.card ((x024AlgTwistInt q).baseChange (ZMod p)).toAffine.Point : ℤ) ∧
              ∀ k : ℕ,
                (x024AlgTwist q).LFunction (p ^ (k + 2)) =
                  (x024AlgTwist q).LFunction p * (x024AlgTwist q).LFunction (p ^ (k + 1)) -
                    (p : ℤ) * (x024AlgTwist q).LFunction (p ^ k) := by
            rw [← hbc_tw]
            exact ratLFunction_good_prime_and_recurrence (x024AlgTwistInt q) p hnot_dvd_tw
          have hq_zmod_ne : ((q : ℤ) : ZMod p) ≠ 0 := by
            rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]
            intro hd
            exact hpq ((hq.1.eq_one_or_self_of_dvd p hd).resolve_left hp.ne_one)
          have hp_zmod_q_ne : ((p : ℤ) : ZMod q) ≠ 0 := by
            rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]
            intro hd
            exact hpq ((hp.eq_one_or_self_of_dvd q hd).resolve_left hq.1.ne_one).symm
          have _ : ((cubicCurveOver (-2 : ℤ) 1 2).baseChange (ZMod p)).IsElliptic := by
            have hΔ_F : ((cubicCurveOver (-2 : ℤ) 1 2).baseChange (ZMod p)).Δ ≠ 0 := by
              change (x024AlgCurveInt.baseChange (ZMod p)).Δ ≠ 0
              rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, x024AlgCurveInt_Δ_and_c₄.1]
              change ((2304 : ℤ) : ZMod p) ≠ 0
              intro h0
              have hd : (p : ℤ) ∣ 2304 := (ZMod.intCast_zmod_eq_zero_iff_dvd 2304 p).mp h0
              exact hnot_dvd_tw (hΔ_tw ▸ dvd_mul_of_dvd_left hd _)
            exact ⟨IsUnit.mk0 _ hΔ_F⟩
          have htw_int_eq :
              x024AlgTwistInt q =
                cubicCurveOver ((q : ℤ) * (-2)) ((q : ℤ) * 1) ((q : ℤ) * 2) := by
            dsimp [x024AlgTwistInt]
            congr 1 <;> ring
          have _ : ((cubicCurveOver ((q : ℤ) * (-2)) ((q : ℤ) * 1) ((q : ℤ) * 2)).baseChange (ZMod p)).IsElliptic := by
            rw [← htw_int_eq]
            have hΔ_F : ((x024AlgTwistInt q).baseChange (ZMod p)).Δ ≠ 0 := by
              rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
              change ((x024AlgTwistInt q).Δ : ZMod p) ≠ 0
              rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
            exact ⟨IsUnit.mk0 _ hΔ_F⟩
          have hLp_eq :
              (x024AlgTwist q).LFunction p = legendreSym q (p : ℤ) * x024AlgCurve.LFunction p := by
            rw [hgood_tw.1, (hLgood_base hp hp2 hp3).1, htw_int_eq]
            change ((p : ℤ) + 1 - (Nat.card ((cubicCurveOver ((q : ℤ) * (-2)) ((q : ℤ) * 1) ((q : ℤ) * 2)).baseChange (ZMod p)).toAffine.Point : ℤ)) =
              legendreSym q (p : ℤ) *
                ((p : ℤ) + 1 - (Nat.card ((cubicCurveOver (-2 : ℤ) 1 2).baseChange (ZMod p)).toAffine.Point : ℤ))
            rw [splitCubic_quadraticTwist_trace_zmod hp2 (-2) 1 2 (q : ℤ) hq_zmod_ne,
              legendreSym.quadratic_reciprocity_one_mod_four hq4 hp2]
          have hchi_sq : legendreSym q (p : ℤ) ^ 2 = 1 :=
            legendreSym.sq_one q hp_zmod_q_ne
          have hleg_pow : ∀ r : ℕ,
              legendreSym q (((p ^ r : ℕ) : ℤ)) = (legendreSym q (p : ℤ)) ^ r := fun r ↦ by
            rw [Nat.cast_pow, ← legendreSym.hom_apply, map_pow, legendreSym.hom_apply]
          intro k
          refine Nat.strong_induction_on k fun k ih ↦ ?_
          match k with
          | 0 => simp [ratLFunction_one, hL1_base]
          | 1 => simpa using hLp_eq
          | m + 2 =>
            rw [hgood_tw.2 m, (hLgood_base hp hp2 hp3).2 m, hLp_eq,
              ih (m + 1) (by omega), ih m (by omega),
              hleg_pow (m + 2), hleg_pow (m + 1), hleg_pow m]
            set χ : ℤ := legendreSym q (p : ℤ)
            calc (χ * x024AlgCurve.LFunction p) * (χ ^ (m + 1) * x024AlgCurve.LFunction (p ^ (m + 1))) -
                    (p : ℤ) * (χ ^ m * x024AlgCurve.LFunction (p ^ m))
                = χ ^ (m + 2) * (x024AlgCurve.LFunction p * x024AlgCurve.LFunction (p ^ (m + 1))) -
                    (χ ^ 2) * (p : ℤ) * (χ ^ m * x024AlgCurve.LFunction (p ^ m)) := by
                      rw [hchi_sq, one_mul]; ring
              _ = χ ^ (m + 2) * (x024AlgCurve.LFunction p * x024AlgCurve.LFunction (p ^ (m + 1)) -
                    (p : ℤ) * x024AlgCurve.LFunction (p ^ m)) := by ring
  intro n
  refine Nat.strong_induction_on n fun n ih ↦ ?_
  by_cases hn0 : n = 0
  · subst hn0; simp
  · by_cases hn1 : n = 1
    · subst hn1; simp [ratLFunction_one, hL1_base]
    · let p := n.minFac
      have hp : p.Prime := Nat.minFac_prime hn1
      obtain ⟨k, m, hm_pos, hnot_dvd, hfac⟩ := exists_prime_pow_mul_coprime hp n (by omega)
      have hk_pos : 1 ≤ k := by
        by_contra hk0
        have hk_z : k = 0 := by omega
        rw [hk_z, pow_zero, one_mul] at hfac
        exact hnot_dvd (hfac ▸ Nat.minFac_dvd n)
      have hcop : Nat.Coprime (p ^ k) m := (hp.coprime_iff_not_dvd.mpr hnot_dvd).pow_left k
      by_cases hm1 : m = 1
      · rw [hfac, hm1, mul_one]
        exact hppow p hp k
      · have hpk_gt1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
        have hm_lt : m < n := by
          rw [hfac]
          calc m = 1 * m := (one_mul m).symm
            _ < p ^ k * m := Nat.mul_lt_mul_of_pos_right hpk_gt1 (by omega)
        rw [hfac, ratLFunction_mul_of_coprime (x024AlgTwist q) hcop, hLcop_base hcop,
          hppow p hp k, ih m hm_lt, Nat.cast_mul, legendreSym.mul]
        ring

/-- **Exact Hasse–Weil `LSeries` Quadratic-Twist Formula for `X₀(24)^{(q)}` (`q` Prime, `q % 24 = 5`)**:
For every prime `q` with `q % 24 = 5` and every `s : ℂ`,
`(x024AlgTwist q).LSeries s = LSeries (fun n : ℕ ↦ ((legendreSym q (n : ℤ) * x024AlgCurve.LFunction n : ℤ) : ℂ)) s`. -/
theorem x024AlgTwist_LSeries_eq_legendreSym_mul (q : ℕ) [hq : Fact q.Prime]
    (hq24 : q % 24 = 5) (s : ℂ) :
    letI : NeZero q := ⟨hq.1.ne_zero⟩
    (x024AlgTwist q).LSeries s =
      LSeries (fun n : ℕ ↦ ((legendreSym q (n : ℤ) * x024AlgCurve.LFunction n : ℤ) : ℂ)) s := by
  let _ : NeZero q := ⟨hq.1.ne_zero⟩
  unfold WeierstrassCurve.LSeries
  congr 1
  funext n
  dsimp only [Function.comp_apply]
  rw [x024AlgTwist_LFunction_eq_legendreSym_mul q hq24 n]

end SplitCubicQuadraticTwistAndX024LFunction


/-! ## Section 8: Bounded-Twist `{3 / 2 < s.re}` Convergence & Rational `IsNumberFieldGlobalMinimalModel` Bridge -/

section BoundedTwistLSeriesAndRatMinimalModel

/-- For every `W : WeierstrassCurve ℚ` and every bounded complex sequence `c : ℕ → ℂ`
(`∀ n, ‖c n‖ ≤ 1`), `LSeries.abscissaOfAbsConv (fun n ↦ c n * (W.LFunction n : ℂ)) ≤ 3 / 2`. -/
theorem abscissaOfAbsConv_bounded_twist_LFunction_le
    (W : WeierstrassCurve ℚ) (c : ℕ → ℂ) (hc : ∀ n, ‖c n‖ ≤ 1) :
    LSeries.abscissaOfAbsConv (fun n : ℕ ↦ c n * (W.LFunction n : ℂ)) ≤ ((3 : ℝ) / 2 : ℝ) := by
  refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy ↦ ?_
  have hbase : LSeriesSummable ((↑) ∘ W.LFunction) (y : ℂ) := by
    refine LSeriesSummable_of_abscissaOfAbsConv_lt_re ?_
    simpa using lt_of_le_of_lt (abscissaOfAbsConv_LFunction_le W) (EReal.coe_lt_coe_iff.mpr hy)
  refine Summable.of_norm_bounded hbase.norm fun n ↦ ?_
  by_cases hn : n = 0
  · subst hn; simp
  · rw [LSeries.norm_term_eq, LSeries.norm_term_eq, ite_eq_right hn, ite_eq_right hn]
    refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hc n)

/-- Every bounded complex twist `n ↦ c n * (W.LFunction n : ℂ)` (`∀ n, ‖c n‖ ≤ 1`) of a rational
Weierstrass curve `W : WeierstrassCurve ℚ` is `LSeriesSummable` and complex-analytic on
`{s : ℂ | (3 : ℝ) / 2 < s.re}`. -/
theorem lSeriesSummable_and_analyticOnNhd_bounded_twist
    (W : WeierstrassCurve ℚ) (c : ℕ → ℂ) (hc : ∀ n, ‖c n‖ ≤ 1) :
    AnalyticOnNhd ℂ (LSeries fun n : ℕ ↦ c n * (W.LFunction n : ℂ))
      {s : ℂ | (3 : ℝ) / 2 < s.re} ∧
    ∀ s : ℂ, (3 : ℝ) / 2 < s.re →
      LSeriesSummable (fun n : ℕ ↦ c n * (W.LFunction n : ℂ)) s := by
  have habs := abscissaOfAbsConv_bounded_twist_LFunction_le W c hc
  refine ⟨(LSeries_analyticOnNhd _).mono fun s hs ↦
      lt_of_le_of_lt habs (EReal.coe_lt_coe_iff.mpr hs),
    fun s hs ↦ LSeriesSummable_of_abscissaOfAbsConv_lt_re
      (lt_of_le_of_lt habs (EReal.coe_lt_coe_iff.mpr hs))⟩

/-- Every `IsGlobalMinimalModel W` (`W : WeierstrassCurve ℚ`) is an
`IsNumberFieldGlobalMinimalModel W` over `K = ℚ`. -/
theorem isNumberFieldGlobalMinimalModel_of_isGlobalMinimalModel_rat
    {W : WeierstrassCurve ℚ} (hmin : IsGlobalMinimalModel W) :
    IsNumberFieldGlobalMinimalModel W := by
  obtain ⟨hintZ, hadic⟩ := (isGlobalMinimalModel_iff_forall_adicCompletion W).mp hmin
  obtain ⟨W_Z, hW_Z⟩ := hintZ.integral
  refine ⟨⟨W_Z.map (algebraMap ℤ (𝓞 ℚ)), ?_⟩, hadic⟩
  rw [hW_Z]
  unfold WeierstrassCurve.baseChange
  rw [WeierstrassCurve.map_map,
    RingHom.ext_int ((algebraMap (𝓞 ℚ) ℚ).comp (algebraMap ℤ (𝓞 ℚ))) (algebraMap ℤ ℚ)]

theorem isNumberFieldGlobalMinimalModel_x024Curve_rat :
    IsNumberFieldGlobalMinimalModel x024Curve :=
  isNumberFieldGlobalMinimalModel_of_isGlobalMinimalModel_rat x024AlgCurve_isGlobalMinimalModel

theorem isNumberFieldGlobalMinimalModel_x024Twist_rat
    (q : ℕ) [hq : Fact q.Prime] (hq2 : q ≠ 2) (hq3 : q ≠ 3) :
    IsNumberFieldGlobalMinimalModel (x024Twist q) :=
  isNumberFieldGlobalMinimalModel_of_isGlobalMinimalModel_rat
    (x024Twist_isGlobalMinimalModel q hq2 hq3)

end BoundedTwistLSeriesAndRatMinimalModel

end TruthMines.CyclicCubicTwoPartBsd

end
