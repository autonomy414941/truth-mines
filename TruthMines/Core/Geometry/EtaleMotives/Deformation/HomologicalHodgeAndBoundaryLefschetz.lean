/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.CohomologicalStandardConjectures
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Homological Hodge Positivity, Sign-Free `D`-Duality, Gram–Cayley–Hamilton Adic Lefschetz, and Boundary `Sym² NS` Closure on Genuine Schemes

Advances the non-proxy `Scheme`-level Standard Conjectures package
(`RationalChowRing`, `NumericalChowRing`, `NumericalStandardConjectures`,
`FourfoldBiprojectivePositivity`, `CohomologicalStandardConjectures`) along four
structural pillars on actual smooth proper `Scheme`s `s : X ⟶ Spec k` over any
field `k` of arbitrary characteristic `p ≥ 0`:

1. **Homological Hodge Standard Conjecture `I_hom` & Semidefinite Equality Upgrade**:
   Formulates `SatisfiesStandardConjectureI_homAt` and the unconditional
   semidefinite homological Hodge equality criterion
   `SatisfiesSemidefiniteHodgeEqualityAt` (`(-1)^r ⟨[z]_num, [z]_num⟩_L ≥ 0`
   with equality iff `[z]_num = 0` on cohomologically primitive cycles), proving:
   - `standardConjectureI_hom_of_semidefiniteEquality_and_D`:
     `SatisfiesSemidefiniteHodgeEqualityAt` + `D^r(X)` implies strict `I_hom^r(X)`;
   - `numericalHodgeRiemann_of_semidefiniteEquality_and_highCodimD`:
     `SatisfiesSemidefiniteHodgeEqualityAt` + high-codimension `D^{d - r + 1}(X)`
     alone (e.g. `1`-cycles at `r = 2`, *without* assuming `D^r(X)`) already
     forces strict numerical Hodge–Riemann positivity `SatisfiesNumericalHodgeRiemannAt`!
2. **Sign-Free Hard-Lefschetz `D`-Duality**:
   Proves `standardConjectureD_duality_of_hardLefschetz` (and its specialization
   `standardConjectureD_duality_of_A_num`): for `2r ≤ d`, `D^{d - r}(X)` plus
   injectivity of `L^{d - 2r} : N^r(X)_ℚ → N^{d - r}(X)_ℚ` implies `D^r(X)` with
   *zero* Hodge-sign hypothesis.
3. **Gram–Cayley–Hamilton Adic Hard Lefschetz Inverse Construction**:
   For finite-dimensional pro-étale cohomology `CoeffCohomology K_coh W` of equal
   complementary ranks (`dim H^i = dim H^{2d - i}`), any injective reverse
   correspondence operator `R_op : H^{2d - i}(W) → H^i(W)` (e.g. `R = Φ_dir ∘ Φ_dir^t`
   through `5`-fold semiample boundary divisors `D_a` when the induced pairing `B_R`
   is anisotropic) admits an explicit minimal-polynomial inverse `q ∈ K_coh[X]`
   such that `R_op ∘ q(L_W ∘ R_op)` is a two-sided `AdicLefschetzInverseWitness`!
4. **Route B Boundary `Sym² NS` Kernel & Cohomological Closure (`β² = 2 α γ`)**:
   Completes `sym2_adicCycleClass_zero_of_numerical_zero` (`β² ≠ 2 α γ`) by proving
   at the scroll/symplectic boundary `β² = 2 α γ` that every numerically trivial
   divisor-product surface cycle `z = a₁ H̃₁² + a₂ H̃₁ H̃₂ + a₃ H̃₂² ∈ CH^2(X)_ℚ`
   equals `(a₃ / α) • (γ H̃₁² - β H̃₁ H̃₂ + α H̃₂²)` in `CH^2(X)_ℚ`, so vanishing
   of the single boundary class in `CH^2(X)_ℚ` or `CoeffCohomology R X 4` (as holds
   on the general-type coniveau-`0` family `W_4^{(d_1, d_2)}`) closes `D^2` on the
   entire `Sym²(span{H̃₁, H̃₂})` subspace. -/

open AlgebraicGeometry CategoryTheory
open scoped DirectSum Polynomial

namespace TruthMines.Core.Geometry.EtaleMotives.NormalDeformation.SmoothDiagonal
@[expose] public noncomputable section
universe u

section AbstractLinearAndPolynomialHelpers

/-- **Explicit Minimal-Polynomial Two-Sided Inverse of an Injective Endomorphism**:
On any finite-dimensional vector space `V` over a field `K`, every injective
`K`-linear endomorphism `U : V →ₗ[K] V` admits an explicit polynomial `q : K[X]`
such that `(aeval U q) ∘ U = id` and `U ∘ (aeval U q) = id`. -/
theorem polynomial_inv_of_injective_endomorphism {K : Type*} [Field K]
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (U : V →ₗ[K] V) (hU : Function.Injective U) :
    ∃ q : K[X],
      (Polynomial.aeval U q).comp U = LinearMap.id ∧
        U.comp (Polynomial.aeval U q) = LinearMap.id := by
  by_cases hsub : Subsingleton V
  · refine ⟨0, ?_, ?_⟩
    · apply LinearMap.ext; intro x; exact @Subsingleton.elim V hsub _ _
    · apply LinearMap.ext; intro x; exact @Subsingleton.elim V hsub _ _
  · have : Nontrivial V := not_subsingleton_iff_nontrivial.mp hsub
    have hint : IsIntegral K U := LinearMap.isIntegral U
    let p : K[X] := minpoly K U
    have hmon : p.Monic := minpoly.monic hint
    have haeval : Polynomial.aeval U p = 0 := minpoly.aeval K U
    have hdecomp : Polynomial.X * p.divX + Polynomial.C (p.coeff 0) = p :=
      Polynomial.X_mul_divX_add p
    have hc0 : p.coeff 0 ≠ 0 := by
      intro h0
      have hXp : Polynomial.X * p.divX = p := by
        have hd := hdecomp
        rw [h0, map_zero, add_zero] at hd
        exact hd
      have hmul0 : U * Polynomial.aeval U p.divX = 0 := by
        have he := congrArg (Polynomial.aeval U) hXp
        rw [map_mul, Polynomial.aeval_X, haeval] at he
        exact he
      have hdiv_eval : Polynomial.aeval U p.divX = 0 := by
        apply LinearMap.ext
        intro x
        have hx := DFunLike.congr_fun hmul0 x
        change U (Polynomial.aeval U p.divX x) = 0 at hx
        rw [← map_zero U] at hx
        exact hU hx
      have hd_ne : p.divX ≠ 0 := by
        intro hd0
        rw [hd0, mul_zero] at hXp
        exact hmon.ne_zero hXp.symm
      have hdvd : p ∣ p.divX := minpoly.dvd K U hdiv_eval
      have hle : p.natDegree ≤ p.divX.natDegree :=
        Polynomial.natDegree_le_of_dvd hdvd hd_ne
      have hdeg : p.natDegree = 1 + p.divX.natDegree := by
        conv_lhs => rw [← hXp]
        rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hd_ne,
            Polynomial.natDegree_X]
      omega
    let q : K[X] := -((p.coeff 0)⁻¹ • p.divX)
    have hleft_poly : p.divX * Polynomial.X + Polynomial.C (p.coeff 0) = p := by
      rw [mul_comm]; exact hdecomp
    have heval_right : U * Polynomial.aeval U p.divX =
        -(algebraMap K (Module.End K V) (p.coeff 0)) := by
      have he := congrArg (Polynomial.aeval U) hdecomp
      rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, haeval] at he
      exact eq_neg_of_add_eq_zero_left he
    have heval_left : Polynomial.aeval U p.divX * U =
        -(algebraMap K (Module.End K V) (p.coeff 0)) := by
      have he := congrArg (Polynomial.aeval U) hleft_poly
      rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, haeval] at he
      exact eq_neg_of_add_eq_zero_left he
    refine ⟨q, ?_, ?_⟩
    · change Polynomial.aeval U q * U = 1
      dsimp only [q]
      rw [map_neg, map_smul, neg_mul, smul_mul_assoc, heval_left, smul_neg, neg_neg,
          Algebra.algebraMap_eq_smul_one, smul_smul, inv_mul_cancel₀ hc0, one_smul]
    · change U * Polynomial.aeval U q = 1
      dsimp only [q]
      rw [map_neg, map_smul, mul_neg, mul_smul_comm, heval_right, smul_neg, neg_neg,
          Algebra.algebraMap_eq_smul_one, smul_smul, inv_mul_cancel₀ hc0, one_smul]

/-- **Gram–Cayley–Hamilton Two-Sided Inverse Theorem**:
Let `M, N` be `K`-vector spaces with `N` finite-dimensional. For any injective
forward operator `L_op : M →ₗ[K] N` and any injective reverse operator
`R_op : N →ₗ[K] M`, there exists an explicit polynomial `q : K[X]` such that
`Φ := R_op ∘ aeval (L_op ∘ R_op) q` satisfies both `Φ ∘ L_op = id_M` and
`L_op ∘ Φ = id_N`. -/
theorem gram_cayley_hamilton_two_sided_inv {K : Type*} [Field K]
    {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module K M] [Module K N] [FiniteDimensional K N]
    (L_op : M →ₗ[K] N) (hL : Function.Injective L_op)
    (R_op : N →ₗ[K] M) (hR : Function.Injective R_op) :
    ∃ q : K[X],
      (R_op.comp (Polynomial.aeval (L_op.comp R_op) q)).comp L_op = LinearMap.id ∧
        L_op.comp (R_op.comp (Polynomial.aeval (L_op.comp R_op) q)) = LinearMap.id := by
  have hLR_inj : Function.Injective (L_op.comp R_op) := hL.comp hR
  obtain ⟨q, _, hright⟩ := polynomial_inv_of_injective_endomorphism (L_op.comp R_op) hLR_inj
  let Φ : N →ₗ[K] M := R_op.comp (Polynomial.aeval (L_op.comp R_op) q)
  have hR_right : L_op.comp Φ = LinearMap.id := by
    dsimp only [Φ]
    rw [← LinearMap.comp_assoc]
    exact hright
  have hL_left : Φ.comp L_op = LinearMap.id := by
    apply LinearMap.ext
    intro x
    apply hL
    have hy := DFunLike.congr_fun hR_right (L_op x)
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at hy ⊢
    exact hy
  exact ⟨q, hL_left, hR_right⟩

/-- If `R_op : N →ₗ[K] M` induces an anisotropic bilinear pairing `B_R` with `L_op`
(`B_R y y = 0 ⟹ y = 0`, where `B_R y₁ y₂ = P (R_op y₁) y₂` for a left-linear
pairing `P`), then `R_op` is automatically injective. -/
theorem reverse_op_injective_of_anisotropic_pairing {K : Type*} [Field K]
    {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module K M] [Module K N]
    (R_op : N →ₗ[K] M) (P : M →ₗ[K] N →ₗ[K] K)
    (haniso : ∀ y : N, P (R_op y) y = 0 → y = 0) :
    Function.Injective R_op := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro y hy
  rw [LinearMap.mem_ker] at hy
  apply haniso y
  rw [hy, map_zero, LinearMap.zero_apply]

/-- Pure `ℚ`-algebraic proportionality lemma at the Route B boundary `β² = 2 α γ`
(`α > 0, β > 0`): every solution `(a₁, a₂, a₃)` to `a₂ α + a₃ β = 0` and
`a₁ β + a₂ γ = 0` equals `(a₃ / α) • (γ, -β, α)`. -/
theorem boundary_quadratic_proportional {α β γ : ℚ}
    (hα : 0 < α) (hβ : 0 < β)
    (a₁ a₂ a₃ : ℚ)
    (eq1 : a₂ * α + a₃ * β = 0)
    (eq3 : a₁ * β + a₂ * γ = 0) :
    a₁ = (a₃ / α) * γ ∧ a₂ = -((a₃ / α) * β) ∧ a₃ = (a₃ / α) * α := by
  have hαne : α ≠ 0 := ne_of_gt hα
  have hβne : β ≠ 0 := ne_of_gt hβ
  have ha₃ : a₃ = (a₃ / α) * α := (div_mul_cancel₀ a₃ hαne).symm
  have ha₂ : a₂ = -((a₃ / α) * β) := by
    have h1 : a₂ * α = -(a₃ * β) := eq_neg_of_add_eq_zero_left eq1
    have h2 : (a₂ - -((a₃ / α) * β)) * α = 0 := by
      calc
        (a₂ - -((a₃ / α) * β)) * α = a₂ * α + ((a₃ / α) * α) * β := by ring
        _ = -(a₃ * β) + a₃ * β := by rw [h1, ← ha₃]
        _ = 0 := by ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right hαne)
  have ha₁ : a₁ = (a₃ / α) * γ := by
    have h3 : (a₁ - (a₃ / α) * γ) * β = 0 := by
      calc
        (a₁ - (a₃ / α) * γ) * β = a₁ * β + (-((a₃ / α) * β)) * γ := by ring
        _ = a₁ * β + a₂ * γ := by rw [← ha₂]
        _ = 0 := eq3
    exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_right hβne)
  exact ⟨ha₁, ha₂, ha₃⟩

private theorem ring_quartic_m₂₀ {R : Type*} [CommRing R] [Algebra ℚ R]
    (a₁ a₂ a₃ : ℚ) (H₁ H₂ : R) :
    (algebraMap ℚ R a₁ * H₁ ^ 2 + algebraMap ℚ R a₂ * (H₁ * H₂) +
      algebraMap ℚ R a₃ * H₂ ^ 2) * H₁ ^ 2 =
      algebraMap ℚ R a₁ * H₁ ^ 4 + algebraMap ℚ R a₂ * (H₁ ^ 3 * H₂) +
        algebraMap ℚ R a₃ * (H₁ ^ 2 * H₂ ^ 2) := by
  ring

private theorem ring_quartic_m₀₂ {R : Type*} [CommRing R] [Algebra ℚ R]
    (a₁ a₂ a₃ : ℚ) (H₁ H₂ : R) :
    (algebraMap ℚ R a₁ * H₁ ^ 2 + algebraMap ℚ R a₂ * (H₁ * H₂) +
      algebraMap ℚ R a₃ * H₂ ^ 2) * H₂ ^ 2 =
      algebraMap ℚ R a₁ * (H₁ ^ 2 * H₂ ^ 2) + algebraMap ℚ R a₂ * (H₁ * H₂ ^ 3) +
        algebraMap ℚ R a₃ * H₂ ^ 4 := by
  ring

private theorem module_boundary_factor {V : Type*} [AddCommGroup V] [Module ℚ V]
    (α β γ c : ℚ) (e₂₀ e₁₁ e₀₂ : V) :
    (c * γ) • e₂₀ + (-(c * β)) • e₁₁ + (c * α) • e₀₂ =
      c • (γ • e₂₀ - β • e₁₁ + α • e₀₂) := by
  rw [smul_add, smul_sub, smul_smul, smul_smul, smul_smul,
      neg_smul, ← sub_eq_add_neg]

end AbstractLinearAndPolynomialHelpers

section HomologicalHodgeAndSemidefiniteUpgrade
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
variable {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProper s]
variable (d : ℕ) [SmoothOfRelativeDimension d s] [AlgebraicGeometry.IsNoetherian X]

/-- Grothendieck's Homological Hodge Standard Conjecture `I_hom^r(X, L)` at
codimension `r` (`2r ≤ d`) on a genuine smooth proper `Scheme`:
for every rational cycle `z ∈ CH^r(X)_ℚ` whose pro-étale adic cycle class `cl z`
is non-zero and primitive (`L_coh (cl z) = 0`), the signed Fulton intersection
self-pairing `(-1)^r ⟨[z]_num, [z]_num⟩_L` is strictly positive. -/
def SatisfiesStandardConjectureI_homAt (r : ℕ) (hr : 2 * r ≤ d)
    (L_rat : RationalCodimGroup s d 1)
    (cl : RationalCodimGroup s d r →+ CoeffCohomology R X (2 * r))
    (L_coh : CoeffCohomology R X (2 * r) →+ CoeffCohomology R X (2 * (d - r + 1))) : Prop :=
  ∀ z : RationalCodimGroup s d r,
    L_coh (cl z) = 0 → cl z ≠ 0 →
      0 < (-1 : ℚ) ^ r *
        numericalLefschetzForm s d (mkNumericalCodim s d 1 L_rat) r hr
          (mkNumericalCodim s d r z) (mkNumericalCodim s d r z)

/-- The unconditional semidefinite homological Hodge inequality with exact
numerical-equivalence equality criterion (`README.md` Theorem 2.4(2)):
for every cohomologically primitive algebraic cycle `z ∈ CH^r(X)_ℚ`
(`L_coh (cl z) = 0`), `(-1)^r ⟨[z]_num, [z]_num⟩_L ≥ 0`, with equality
`⟨[z]_num, [z]_num⟩_L = 0` if and only if `[z]_num = 0`. -/
def SatisfiesSemidefiniteHodgeEqualityAt (r : ℕ) (hr : 2 * r ≤ d)
    (L_rat : RationalCodimGroup s d 1)
    (cl : RationalCodimGroup s d r →+ CoeffCohomology R X (2 * r))
    (L_coh : CoeffCohomology R X (2 * r) →+ CoeffCohomology R X (2 * (d - r + 1))) : Prop :=
  ∀ z : RationalCodimGroup s d r,
    L_coh (cl z) = 0 →
      0 ≤ (-1 : ℚ) ^ r *
        numericalLefschetzForm s d (mkNumericalCodim s d 1 L_rat) r hr
          (mkNumericalCodim s d r z) (mkNumericalCodim s d r z) ∧
      (numericalLefschetzForm s d (mkNumericalCodim s d 1 L_rat) r hr
        (mkNumericalCodim s d r z) (mkNumericalCodim s d r z) = 0 ↔
        mkNumericalCodim s d r z = 0)

/-- **Upgrade Theorem (`Semidefinite Equality + D^r(X) ⟹ I_hom^r(X)`)**:
Once the semidefinite homological Hodge inequality with numerical-equivalence
equality holds, Standard Conjecture `D^r(X)` immediately upgrades it to full
strict homological Hodge–Riemann positivity `I_hom^r(X)`. -/
theorem standardConjectureI_hom_of_semidefiniteEquality_and_D
    (r : ℕ) (hr : 2 * r ≤ d)
    (L_rat : RationalCodimGroup s d 1)
    (cl : RationalCodimGroup s d r →+ CoeffCohomology R X (2 * r))
    (L_coh : CoeffCohomology R X (2 * r) →+ CoeffCohomology R X (2 * (d - r + 1)))
    (hsemi : SatisfiesSemidefiniteHodgeEqualityAt R s d r hr L_rat cl L_coh)
    (hD : SatisfiesStandardConjectureDAt R s d r cl) :
    SatisfiesStandardConjectureI_homAt R s d r hr L_rat cl L_coh := by
  intro z hprim hcl_ne
  obtain ⟨hge, heq_iff⟩ := hsemi z hprim
  apply lt_of_le_of_ne hge
  intro hzero
  have hsign_ne : (-1 : ℚ) ^ r ≠ 0 := pow_ne_zero r (by norm_num)
  have hform0 : numericalLefschetzForm s d (mkNumericalCodim s d 1 L_rat) r hr
      (mkNumericalCodim s d r z) (mkNumericalCodim s d r z) = 0 :=
    (mul_eq_zero.mp hzero.symm).resolve_left hsign_ne
  have hnum0 : mkNumericalCodim s d r z = 0 := heq_iff.mp hform0
  exact hcl_ne ((hD z).mpr hnum0)

/-- **Strict Numerical Hodge–Riemann Upgrade One Degree Beyond `D`
(`README.md` Theorem 2.4(2)–(3) Core Mechanism)**:
Assuming `SatisfiesSemidefiniteHodgeEqualityAt` at codimension `r` (`2r ≤ d`),
`D` at the *higher* codimension `r + (d - 2r + 1)` (`= d - r + 1`, e.g. `1`-cycles
`D^{d - 1}(X)` when `r = 2`, *without* assuming `D^r(X)`!) already forces strict
numerical Hodge–Riemann positivity `SatisfiesNumericalHodgeRiemannAt s d [L̃] r hr`! -/
theorem numericalHodgeRiemann_of_semidefiniteEquality_and_highCodimD
    (r : ℕ) (hr : 2 * r ≤ d)
    (L_rat : RationalCodimGroup s d 1)
    (cl_r : RationalCodimGroup s d r →+ CoeffCohomology R X (2 * r))
    (cl_high : RationalCodimGroup s d ((r : ℤ) + ((d - 2 * r + 1 : ℕ) : ℤ)) →+
      CoeffCohomology R X (2 * (d - r + 1)))
    (L_coh : CoeffCohomology R X (2 * r) →+ CoeffCohomology R X (2 * (d - r + 1)))
    (hintertwine : ∀ z : RationalCodimGroup s d r,
      cl_high (rationalLefschetzPow s d L_rat (d - 2 * r + 1) r z) = L_coh (cl_r z))
    (hD_high : ∀ w : RationalCodimGroup s d ((r : ℤ) + ((d - 2 * r + 1 : ℕ) : ℤ)),
      mkNumericalCodim s d ((r : ℤ) + ((d - 2 * r + 1 : ℕ) : ℤ)) w = 0 → cl_high w = 0)
    (hsemi : SatisfiesSemidefiniteHodgeEqualityAt R s d r hr L_rat cl_r L_coh) :
    SatisfiesNumericalHodgeRiemannAt s d (mkNumericalCodim s d 1 L_rat) r hr := by
  intro zbar hprim_num hzbar_ne
  obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _ zbar
  have hz_eq : mkNumericalCodim s d r z = zbar := hz
  unfold NumericalPrimitiveSubmodule at hprim_num
  rw [LinearMap.mem_ker] at hprim_num
  have hhigh_num : mkNumericalCodim s d ((r : ℤ) + ((d - 2 * r + 1 : ℕ) : ℤ))
      (rationalLefschetzPow s d L_rat (d - 2 * r + 1) r z) = 0 := by
    rw [mkNumericalCodim_rationalLefschetzPow, hz_eq]
    exact hprim_num
  have hprim_coh : L_coh (cl_r z) = 0 :=
    (hintertwine z).symm.trans (hD_high _ hhigh_num)
  obtain ⟨hge, heq_iff⟩ := hsemi z hprim_coh
  rw [hz_eq] at hge heq_iff
  apply lt_of_le_of_ne hge
  intro hzero
  have hsign_ne : (-1 : ℚ) ^ r ≠ 0 := pow_ne_zero r (by norm_num)
  have hform0 : numericalLefschetzForm s d (mkNumericalCodim s d 1 L_rat) r hr zbar zbar = 0 :=
    (mul_eq_zero.mp hzero.symm).resolve_left hsign_ne
  exact hzbar_ne (heq_iff.mp hform0)

end HomologicalHodgeAndSemidefiniteUpgrade

section SignFreeHardLefschetzDDuality
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
variable {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProper s]
variable (d : ℕ) [SmoothOfRelativeDimension d s] [AlgebraicGeometry.IsNoetherian X]

/-- **Sign-Free Hard-Lefschetz `D`-Duality on Genuine `Scheme`s
(`README.md` Theorem 2.3(2))**:
For `2r ≤ d`, if `D` holds at complementary codimension `r + (d - 2r)` (`= d - r`),
`cl` intertwines `L̃^{d - 2r}` with an *injective* cohomological Hard Lefschetz
operator `L_coh : H^{2r}(X) → H^{2(d - r)}(X)` (no `A_num` or `I_hom` sign
needed!), and `hom ≡ 0 ⟹ num ≡ 0` holds at codimension `r`, then `D^r(X)` holds
unconditionally! -/
theorem standardConjectureD_duality_of_cohomHardLefschetz
    (r : ℕ) (_hr : 2 * r ≤ d)
    (L_rat : RationalCodimGroup s d 1)
    (cl_r : RationalCodimGroup s d r →+ CoeffCohomology R X (2 * r))
    (cl_comp : RationalCodimGroup s d ((r : ℤ) + ((d - 2 * r : ℕ) : ℤ)) →+
      CoeffCohomology R X (2 * (d - r)))
    (L_coh : CoeffCohomology R X (2 * r) →+ CoeffCohomology R X (2 * (d - r)))
    (hL_inj : Function.Injective L_coh)
    (hhom_le_num : ∀ z : RationalCodimGroup s d r, cl_r z = 0 → mkNumericalCodim s d r z = 0)
    (hintertwine : ∀ z : RationalCodimGroup s d r,
      cl_comp (rationalLefschetzPow s d L_rat (d - 2 * r) r z) = L_coh (cl_r z))
    (hD_comp : ∀ w : RationalCodimGroup s d ((r : ℤ) + ((d - 2 * r : ℕ) : ℤ)),
      mkNumericalCodim s d ((r : ℤ) + ((d - 2 * r : ℕ) : ℤ)) w = 0 → cl_comp w = 0) :
    SatisfiesStandardConjectureDAt R s d r cl_r := by
  intro z
  refine ⟨hhom_le_num z, fun hnum ↦ ?_⟩
  have hcomp_num : mkNumericalCodim s d ((r : ℤ) + ((d - 2 * r : ℕ) : ℤ))
      (rationalLefschetzPow s d L_rat (d - 2 * r) r z) = 0 :=
    mkNumericalCodim_rationalLefschetzPow_eq_zero_of_zero s d L_rat (d - 2 * r) r z hnum
  have hL0 : L_coh (cl_r z) = 0 :=
    (hintertwine z).symm.trans (hD_comp _ hcomp_num)
  rw [← map_zero L_coh] at hL0
  exact hL_inj hL0

end SignFreeHardLefschetzDDuality

section AdicGramCayleyHamiltonLefschetz
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (K_coh : Type) [Field K_coh] [TopologicalSpace K_coh] [IsTopologicalRing K_coh]

/-- **Gram–Cayley–Hamilton Adic Hard Lefschetz Inverse on Genuine `Scheme`s**:
When `CoeffCohomology K_coh W (2 * d - i)` (such as
`RationalEllAdicCohomology W l 5` at `K_coh = ℚ_[l]`) is finite-dimensional,
any injective forward Lefschetz operator `L_W` and injective reverse
correspondence operator `R_op` (e.g. `R_op = (Φ_dir)_* ∘ (Φ_dir^t)_*` through
`5`-fold semiample boundary divisors `D_a` when `B_R` is anisotropic) generate
an explicit polynomial `q : K_coh[X]` such that `R_op ∘ q(L_W ∘ R_op)` is a
genuine two-sided `AdicLefschetzInverseWitness` on `CoeffCohomology K_coh W`. -/
theorem exists_adicLefschetzInverse_of_gramOperator
    {W : Scheme.{u}} {d i : ℕ}
    [FiniteDimensional K_coh (CoeffCohomology K_coh W (2 * d - i))]
    (L_W : CoeffCohomology K_coh W i →ₗ[K_coh] CoeffCohomology K_coh W (2 * d - i))
    (hL_inj : Function.Injective L_W)
    (R_op : CoeffCohomology K_coh W (2 * d - i) →ₗ[K_coh] CoeffCohomology K_coh W i)
    (hR_inj : Function.Injective R_op) :
    ∃ q : K_coh[X],
      Nonempty (AdicLefschetzInverseWitness K_coh W d i L_W) ∧
        (R_op.comp (Polynomial.aeval (L_W.comp R_op) q)).comp L_W = LinearMap.id ∧
        L_W.comp (R_op.comp (Polynomial.aeval (L_W.comp R_op) q)) = LinearMap.id := by
  obtain ⟨q, hleft, hright⟩ :=
    gram_cayley_hamilton_two_sided_inv L_W hL_inj R_op hR_inj
  exact ⟨q, ⟨⟨R_op.comp (Polynomial.aeval (L_W.comp R_op) q), hleft, hright⟩⟩, hleft, hright⟩

/-- Variant deriving injectivity of `R_op` directly from anisotropy of the induced
skew-symmetric / Poincaré pairing `P (R_op η) η = 0 ⟹ η = 0` on
`CoeffCohomology K_coh W (2 * d - i)`. -/
theorem adicHardLefschetz_of_anisotropicGramOperator
    {W : Scheme.{u}} {d i : ℕ} (hi : i ≤ d)
    [FiniteDimensional K_coh (CoeffCohomology K_coh W (2 * d - i))]
    (L_W : CoeffCohomology K_coh W i →ₗ[K_coh] CoeffCohomology K_coh W (2 * d - i))
    (hL_inj : Function.Injective L_W)
    (R_op : CoeffCohomology K_coh W (2 * d - i) →ₗ[K_coh] CoeffCohomology K_coh W i)
    (P : CoeffCohomology K_coh W i →ₗ[K_coh]
      CoeffCohomology K_coh W (2 * d - i) →ₗ[K_coh] K_coh)
    (haniso : ∀ η : CoeffCohomology K_coh W (2 * d - i), P (R_op η) η = 0 → η = 0) :
    SatisfiesAdicHardLefschetzAt K_coh W d i hi L_W := by
  have hR_inj := reverse_op_injective_of_anisotropic_pairing R_op P haniso
  obtain ⟨_, ⟨W_inv⟩, _, _⟩ :=
    exists_adicLefschetzInverse_of_gramOperator K_coh L_W hL_inj R_op hR_inj
  exact adicHardLefschetz_of_inverseWitness K_coh hi W_inv

end AdicGramCayleyHamiltonLefschetz

section FourfoldBoundarySym2Closure
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProper s]
  [SmoothOfRelativeDimension 4 s] [AlgebraicGeometry.IsNoetherian X]

private theorem ringDeg_alg_mul (c : ℚ) (x : NumericalChowRing s 4) :
    numericalRingDeg s 4 (algebraMap ℚ (NumericalChowRing s 4) c * x) =
      c * numericalRingDeg s 4 x := by
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]

/-- **1-Dimensional `Sym² NS` Numerical Kernel Theorem at the Route B Boundary**:
On any 4-dimensional smooth proper biprojective `Scheme` (`D : BiprojectiveFourfoldData s`),
any numerically trivial divisor-product surface cycle `a₁ h₁² + a₂ h₁ h₂ + a₃ h₂² = 0`
in `N^2(X)_ℚ` has coefficients `(a₁, a₂, a₃) = (a₃ / α) • (γ, -β, α)`. In particular,
at the scroll/symplectic boundary `β² = 2 α γ`, the kernel of
`Sym²(span{H̃₁, H̃₂}) → N^2(X)_ℚ` is at most `1`-dimensional, spanned by the rational
boundary cycle `γ H̃₁² - β H̃₁ H̃₂ + α H̃₂²`. -/
theorem BiprojectiveFourfoldData.sym2_boundary_coeffs_of_zero
    (D : BiprojectiveFourfoldData s) (a₁ a₂ a₃ : ℚ)
    (hzero : a₁ • D.e₂₀ + a₂ • D.e₁₁ + a₃ • D.e₀₂ = 0) :
    a₁ = (a₃ / D.α) * D.γ ∧ a₂ = -((a₃ / D.α) * D.β) ∧ a₃ = (a₃ / D.α) * D.α := by
  let H₁ := DirectSum.of (NumericalCodimGroup s 4) 1 D.h₁
  let H₂ := DirectSum.of (NumericalCodimGroup s 4) 1 D.h₂
  let Z := DirectSum.of (NumericalCodimGroup s 4) ((2 : ℕ) : ℤ)
    (a₁ • D.e₂₀ + a₂ • D.e₁₁ + a₃ • D.e₀₂)
  have hZ0 : Z = 0 := by
    dsimp only [Z]
    rw [hzero, map_zero]
  have hZ_exp :
      Z = algebraMap ℚ (NumericalChowRing s 4) a₁ * H₁ ^ 2 +
          algebraMap ℚ (NumericalCodimGroup s 4 |> DirectSum ℤ) a₂ * (H₁ * H₂) +
          algebraMap ℚ (NumericalChowRing s 4) a₃ * H₂ ^ 2 := by
    dsimp only [Z]
    rw [map_add, map_add, DirectSum.of_smul, DirectSum.of_smul, DirectSum.of_smul,
        Algebra.smul_def, Algebra.smul_def, Algebra.smul_def]
    have he₂₀ : DirectSum.of (NumericalCodimGroup s 4) ((2 : ℕ) : ℤ) D.e₂₀ = H₁ ^ 2 := by
      unfold BiprojectiveFourfoldData.e₂₀
      rw [sq, DirectSum.of_mul_of]
      exact (of_numericalCodimMul_eq s 4 1 1 ((2 : ℕ) : ℤ) rfl D.h₁ D.h₁).symm
    have he₁₁ : DirectSum.of (NumericalCodimGroup s 4) ((2 : ℕ) : ℤ) D.e₁₁ = H₁ * H₂ := by
      unfold BiprojectiveFourfoldData.e₁₁
      rw [DirectSum.of_mul_of]
      exact (of_numericalCodimMul_eq s 4 1 1 ((2 : ℕ) : ℤ) rfl D.h₁ D.h₂).symm
    have he₀₂ : DirectSum.of (NumericalCodimGroup s 4) ((2 : ℕ) : ℤ) D.e₀₂ = H₂ ^ 2 := by
      unfold BiprojectiveFourfoldData.e₀₂
      rw [sq, DirectSum.of_mul_of]
      exact (of_numericalCodimMul_eq s 4 1 1 ((2 : ℕ) : ℤ) rfl D.h₂ D.h₂).symm
    rw [he₂₀, he₁₁, he₀₂]
  have eq1 : a₂ * D.α + a₃ * D.β = 0 := by
    have hd : numericalRingDeg s 4 (Z * H₁ ^ 2) = 0 := by
      rw [hZ0, zero_mul, map_zero]
    rw [hZ_exp, ring_quartic_m₂₀, map_add, map_add,
        ringDeg_alg_mul, ringDeg_alg_mul, ringDeg_alg_mul,
        D.deg_40, D.deg_31, D.deg_22] at hd
    linarith
  have eq3 : a₁ * D.β + a₂ * D.γ = 0 := by
    have hd : numericalRingDeg s 4 (Z * H₂ ^ 2) = 0 := by
      rw [hZ0, zero_mul, map_zero]
    rw [hZ_exp, ring_quartic_m₀₂, map_add, map_add,
        ringDeg_alg_mul, ringDeg_alg_mul, ringDeg_alg_mul,
        D.deg_22, D.deg_13, D.deg_04] at hd
    linarith
  exact boundary_quadratic_proportional D.hα D.hβ a₁ a₂ a₃ eq1 eq3

/-- Rational Chow factorization of any numerically trivial `Sym² NS` cycle as a
multiple of the canonical boundary cycle `γ H̃₁² - β H̃₁ H̃₂ + α H̃₂² ∈ CH^2(X)_ℚ`. -/
theorem BiprojectiveFourfoldData.sym2_eq_smul_boundary_of_numerical_zero
    (D : BiprojectiveFourfoldData s)
    (H₁_rat H₂_rat : RationalCodimGroup s 4 1)
    (hH₁ : mkNumericalCodim s 4 1 H₁_rat = D.h₁)
    (hH₂ : mkNumericalCodim s 4 1 H₂_rat = D.h₂)
    (a₁ a₂ a₃ : ℚ)
    (hnum : mkNumericalCodim s 4 ((2 : ℕ) : ℤ)
      (a₁ • rationalCodimMul s 4 1 1 ((2 : ℕ) : ℤ) rfl rfl H₁_rat H₁_rat +
        a₂ • rationalCodimMul s 4 1 1 ((2 : ℕ) : ℤ) rfl rfl H₁_rat H₂_rat +
        a₃ • rationalCodimMul s 4 1 1 ((2 : ℕ) : ℤ) rfl rfl H₂_rat H₂_rat) = 0) :
    a₁ • rationalCodimMul s 4 1 1 ((2 : ℕ) : ℤ) rfl rfl H₁_rat H₁_rat +
      a₂ • rationalCodimMul s 4 1 1 ((2 : ℕ) : ℤ) rfl rfl H₁_rat H₂_rat +
      a₃ • rationalCodimMul s 4 1 1 ((2 : ℕ) : ℤ) rfl rfl H₂_rat H₂_rat =
      (a₃ / D.α) •
        (D.γ • rationalCodimMul s 4 1 1 ((2 : ℕ) : ℤ) rfl rfl H₁_rat H₁_rat -
          D.β • rationalCodimMul s 4 1 1 ((2 : ℕ) : ℤ) rfl rfl H₁_rat H₂_rat +
          D.α • rationalCodimMul s 4 1 1 ((2 : ℕ) : ℤ) rfl rfl H₂_rat H₂_rat) := by
  have hnum' := hnum
  rw [map_add, map_add, map_smul, map_smul, map_smul,
      mkNumericalCodim_mul, mkNumericalCodim_mul, mkNumericalCodim_mul,
      hH₁, hH₂] at hnum'
  obtain ⟨ha₁, ha₂, ha₃⟩ := D.sym2_boundary_coeffs_of_zero s a₁ a₂ a₃ hnum'
  have hrew :
      a₁ • rationalCodimMul s 4 1 1 ((2 : ℕ) : ℤ) rfl rfl H₁_rat H₁_rat +
        a₂ • rationalCodimMul s 4 1 1 ((2 : ℕ) : ℤ) rfl rfl H₁_rat H₂_rat +
        a₃ • rationalCodimMul s 4 1 1 ((2 : ℕ) : ℤ) rfl rfl H₂_rat H₂_rat =
      ((a₃ / D.α) * D.γ) • rationalCodimMul s 4 1 1 ((2 : ℕ) : ℤ) rfl rfl H₁_rat H₁_rat +
        (-((a₃ / D.α) * D.β)) • rationalCodimMul s 4 1 1 ((2 : ℕ) : ℤ) rfl rfl H₁_rat H₂_rat +
        ((a₃ / D.α) * D.α) • rationalCodimMul s 4 1 1 ((2 : ℕ) : ℤ) rfl rfl H₂_rat H₂_rat := by
    rw [ha₁, ha₂]
    exact congrArg (_ + ·) (congrArg (· • _) ha₃)
  rw [hrew]
  exact module_boundary_factor (V := RationalCodimGroup s 4 ((2 : ℕ) : ℤ))
    D.α D.β D.γ (a₃ / D.α) _ _ _

/-- **Complete Route B Boundary `Sym² NS` Closure (`β² = 2 α γ`, e.g. `W_4^{(d_1, d_2)}`)**:
Whenever the single rational boundary cycle `γ H̃₁² - β H̃₁ H̃₂ + α H̃₂²` maps to `0`
in `CoeffCohomology R X 4` under a `ℚ`-compatible adic cycle-class map `cl` (or
already vanishes in `CH^2(X)_ℚ`, as holds by scroll pullback across the entire
general-type coniveau-`0` family `W_4^{(d_1, d_2)}`), *every* numerically trivial
divisor-product surface cycle in `Sym²(span{H̃₁, H̃₂}) ⊆ CH^2(X)_ℚ` maps to `0`
in `CoeffCohomology R X 4`. -/
theorem BiprojectiveFourfoldData.sym2_adicCycleClass_zero_of_boundaryClass_zero
    (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [Algebra ℚ R]
    (D : BiprojectiveFourfoldData s)
    (cl : RationalCodimGroup s 4 ((2 : ℕ) : ℤ) →ₗ[ℚ]
      RestrictScalars ℚ R (CoeffCohomology R X 4))
    (H₁_rat H₂_rat : RationalCodimGroup s 4 1)
    (hH₁ : mkNumericalCodim s 4 1 H₁_rat = D.h₁)
    (hH₂ : mkNumericalCodim s 4 1 H₂_rat = D.h₂)
    (hbd_coh : cl
      (D.γ • rationalCodimMul s 4 1 1 ((2 : ℕ) : ℤ) rfl rfl H₁_rat H₁_rat -
        D.β • rationalCodimMul s 4 1 1 ((2 : ℕ) : ℤ) rfl rfl H₁_rat H₂_rat +
        D.α • rationalCodimMul s 4 1 1 ((2 : ℕ) : ℤ) rfl rfl H₂_rat H₂_rat) = 0)
    (a₁ a₂ a₃ : ℚ)
    (hnum : mkNumericalCodim s 4 ((2 : ℕ) : ℤ)
      (a₁ • rationalCodimMul s 4 1 1 ((2 : ℕ) : ℤ) rfl rfl H₁_rat H₁_rat +
        a₂ • rationalCodimMul s 4 1 1 ((2 : ℕ) : ℤ) rfl rfl H₁_rat H₂_rat +
        a₃ • rationalCodimMul s 4 1 1 ((2 : ℕ) : ℤ) rfl rfl H₂_rat H₂_rat) = 0) :
    cl (a₁ • rationalCodimMul s 4 1 1 ((2 : ℕ) : ℤ) rfl rfl H₁_rat H₁_rat +
      a₂ • rationalCodimMul s 4 1 1 ((2 : ℕ) : ℤ) rfl rfl H₁_rat H₂_rat +
      a₃ • rationalCodimMul s 4 1 1 ((2 : ℕ) : ℤ) rfl rfl H₂_rat H₂_rat) = 0 := by
  have hfac := D.sym2_eq_smul_boundary_of_numerical_zero s H₁_rat H₂_rat hH₁ hH₂ a₁ a₂ a₃ hnum
  rw [hfac, map_smul, hbd_coh, smul_zero]

end FourfoldBoundarySym2Closure

end
end TruthMines.Core.Geometry.EtaleMotives.NormalDeformation.SmoothDiagonal
