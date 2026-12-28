module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.QuadraticTwistPoints
public import Mathlib.NumberTheory.NumberField.Basic

/-! # Integral scaling for arbitrary short models and quadratic presentations -/

@[expose] public noncomputable section
set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.BSD

open NumberField WeierstrassCurve Polynomial
open TruthMines.Core.NumberTheory.EllipticArithmetic
open TruthMines.Core.NumberTheory.EllipticArithmetic.QuadraticTwist
open scoped Classical

variable {K : Type*} [Field K] [NumberField K]

omit [NumberField K] in
/-- An actual Weierstrass scaling of a short equation. -/
theorem short_scale_change (A B : K) (u : Kˣ) :
    (⟨u⁻¹,0,0,0⟩ : VariableChange K) • shortWeierstrassCurve A B =
      shortWeierstrassCurve ((u:K)^4*A) ((u:K)^6*B) := by
  ext <;> simp [shortWeierstrassCurve,variableChange_a₁,variableChange_a₂,
    variableChange_a₃,variableChange_a₄,variableChange_a₆]

/-- Clear denominators without changing the isomorphism class of the
caller's given short equation. The scaling is recorded explicitly. -/
theorem exists_integral_short_scale (A B : K) :
    ∃ (u : Kˣ) (a b : 𝓞 K), (a:K) = (u:K)^4*A ∧ (b:K) = (u:K)^6*B := by
  obtain ⟨an,ad,had,rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) A
  obtain ⟨bn,bd,hbd,rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) B
  have had0 : (ad:K) ≠ 0 := fun h =>
    (mem_nonZeroDivisors_iff_ne_zero.mp had) (RingOfIntegers.coe_injective (by simpa using h))
  have hbd0 : (bd:K) ≠ 0 := fun h =>
    (mem_nonZeroDivisors_iff_ne_zero.mp hbd) (RingOfIntegers.coe_injective (by simpa using h))
  let u : Kˣ := Units.mk0 ((ad:K)*(bd:K)) (mul_ne_zero had0 hbd0)
  refine ⟨u,an*ad^3*bd^4,bn*ad^6*bd^5,?_,?_⟩ <;>
    simp [u] <;> field_simp

/-- Every elliptic equation over a number field admits a genuinely
isomorphic integral equation with nonzero discriminant. -/
theorem exists_integral_elliptic_model (W : WeierstrassCurve K) [W.IsElliptic] :
    ∃ (I : WeierstrassCurve (𝓞 K)) (C : VariableChange K),
      C • W = I.baseChange K ∧ I.Δ ≠ 0 := by
  obtain ⟨C,A,B,hm⟩ := exists_short_model W
  obtain ⟨u,A₀,B₀,hA₀,hB₀⟩ := exists_integral_short_scale A B
  let D : VariableChange K := ⟨u⁻¹,0,0,0⟩
  let I := shortWeierstrassCurve A₀ B₀
  have hWI : (D*C) • W = I.baseChange K := by
    rw [mul_smul,hm]
    change ((⟨u⁻¹,0,0,0⟩:VariableChange K) • shortWeierstrassCurve A B) = I.baseChange K
    rw [short_scale_change,← hA₀,← hB₀]
    exact (TruthMines.Core.NumberTheory.EllipticArithmetic.QuadraticTwist.shortWeierstrassCurve_map_ringHom
      (algebraMap (𝓞 K) K) A₀ B₀).symm
  have hΔ : I.Δ ≠ 0 := by
    intro he
    apply ((D*C) • W).isUnit_Δ.ne_zero
    rw [hWI]
    change (I.map (algebraMap (𝓞 K) K)).Δ=0
    rw [WeierstrassCurve.map_Δ,he,map_zero]
  exact ⟨I,D*C,hWI,hΔ⟩

variable {L : Type*} [Field L] [NumberField L] [Algebra K L]

omit [NumberField L] in
/-- Scale the caller's nonzero radicand by a square of a base-field unit
so its indicated square root becomes integral, retaining both equations
of the original presentation. -/
theorem exists_integral_quadratic_scale (e : K) (s : L) (he : e ≠ 0)
    (hs : s^2 = algebraMap K L e) :
    ∃ (c : Kˣ) (e₀ : 𝓞 K) (s₀ : 𝓞 L),
      e₀ ≠ 0 ∧ (e₀:K) = (c:K)^2*e ∧
      (s₀:L) = algebraMap K L (c:K)*s ∧ s₀^2 = algebraMap (𝓞 K) (𝓞 L) e₀ := by
  obtain ⟨cn,cd,hcd,rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) e
  have hcd0 : (cd:K) ≠ 0 := fun h =>
    (mem_nonZeroDivisors_iff_ne_zero.mp hcd) (RingOfIntegers.coe_injective (by simpa using h))
  have hcn0 : cn ≠ 0 := by
    intro h; apply he; simp [h]
  let c : Kˣ := Units.mk0 (cd:K) hcd0
  let e₀ : 𝓞 K := cn*cd
  let t : L := algebraMap K L (cd:K)*s
  have ht : t^2 = algebraMap K L (e₀:K) := by
    dsimp [t,e₀]
    rw [mul_pow,hs]
    push_cast
    rw [map_div₀]
    field_simp [map_ne_zero (algebraMap K L) |>.mpr hcd0]
  have htint : IsIntegral (𝓞 K) t := by
    refine ⟨X^2-C e₀,monic_X_pow_sub_C e₀ (by norm_num),?_⟩
    simp [ht,IsScalarTower.algebraMap_apply (𝓞 K) K L]
  let s₀ : 𝓞 L := ⟨t,isIntegral_trans (A := 𝓞 K) t htint⟩
  have he₀ : e₀ ≠ 0 := mul_ne_zero hcn0 (mem_nonZeroDivisors_iff_ne_zero.mp hcd)
  refine ⟨c,e₀,s₀,he₀,?_,rfl,?_⟩
  · dsimp [c,e₀]; push_cast; field_simp
  · ext; exact ht

end TruthMines.Core.NumberTheory.EllipticArithmetic.BSD
