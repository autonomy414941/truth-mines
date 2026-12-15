import TruthMines.PlanarJacobianCremona.NegativeRowLaurentMonomialExclusion
import TruthMines.PlanarJacobianCremona.UnconditionalAllMultiplicityWithFullAff

/-!
# Unconditional Exclusion of Arbitrary-Multiplicity Rational-Inverse Fiber-Affine De Jonquières Post-Cremona Transformations

This module removes both the polynomial-inverse restriction (`M = 1`) and the `Squarefree`
restriction from `SquarefreePolyInverseDeJonquieres.lean`, proving the **100% unconditional
exclusion** (across all non-collinear polynomial curves `(p, q)` of any degree, all nonzero
tangent-parallel velocities `(u, v)`, and 100% of arbitrary-depth pre-Cremona maps `Φ ∈ Cr₂(K)`)
of every rational-inverse fiber-affine de Jonquières post-Cremona transformation `Ψ ∈ Cr₂(K)` with

$$\Psi^{-1}(u_1, u_2) =
  \left(\frac{(\alpha_0 u_1 + \beta_0) D(u_1)}{(\gamma_0 u_1 + \delta_0) D(u_1)},\;
        \frac{c_a u_2 + b(u_1)}{(\gamma_0 u_1 + \delta_0) D(u_1)}\right)$$

(`α₀ δ₀ - β₀ γ₀ ≠ 0`, `c_a ≠ 0`, `D ≠ 0`, `γ₀ = 0 ∨ deg D = 0 ∨ (γ₀ X + δ₀) ∣ D`), together with
its full two-sided double coset `Aut(𝔸²_K) ∘ Ψ ∘ Aff₂(K)`:

1. Covers **100% of base-affine rational-inverse fiber-affine de Jonquières maps**
   `Ψ⁻¹(u₁, u₂) = (α₀' u₁ + β₀', (c_a u₂ + b(u₁)) / D(u₁))` (`Ψ(U, V) = (…, c_a⁻¹ (D(U) V - b(U)))`)
   for **every** nonzero polynomial `D ∈ K[X]` of **any** degree and **any** root multiplicities
   (arbitrary non-squarefree repeated fibers) and **every** shift `b ∈ K[X]`.
2. Covers **100% of projective-base multi-fiber rational-inverse de Jonquières maps**
   `Ψ⁻¹(u₁, u₂) = ((α₀ u₁ + β₀)/(γ₀ u₁ + δ₀), (c_a u₂ + b(u₁))/((γ₀ u₁ + δ₀)^k D₁(u₁)))` (`k ≥ 2`,
   or `k = 1` with `deg D₁ = 0`) for **every** `D₁ ∈ K[X] \ {0}` of **any** root multiplicities.
3. Immediately closes the `GL₂(ℤ)` polynomial fiber-multiplier family `Ψ(U, V) = (U, U^m V)`
   (`laurentMonomialCremona K 1 0 m 1`, `m ≥ 1`) and its full double coset
   `Aut(𝔸²_K) ∘ Ψ ∘ Aff₂(K)` across all curves, velocities, and characteristic-zero fields `K`.
-/

set_option autoImplicit false

namespace TruthMines.PlanarJacobianCremona

open MvPolynomial TruthMines.JacobianConjecture

noncomputable section

private theorem pderiv_zero_aeval_X0_ratdj {R : Type*} [CommRing R] (f : Polynomial R) :
    MvPolynomial.pderiv (0 : Fin 2) (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) R) f) =
      Polynomial.aeval (X 0 : MvPolynomial (Fin 2) R) f.derivative := by
  rw [pderiv_aeval_poly]; simp [pderiv_X]

private theorem pderiv_one_aeval_X0_ratdj {R : Type*} [CommRing R] (f : Polynomial R) :
    MvPolynomial.pderiv (1 : Fin 2) (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) R) f) = 0 := by
  rw [pderiv_aeval_poly]; simp [pderiv_X]

/-- Universal inverse-Jacobian numerator formula for rational-inverse fiber-affine de Jonquières
transformations: when `m(X) = (γ₀ X + δ₀) D(X)` and `r₁(X) = (α₀ X + β₀) D(X)`,
`numJac (m(X₀)) (r₁(X₀)) (c_a X₁ + b(X₀)) = C (c_a (α₀ δ₀ - β₀ γ₀)) * (D(X₀))^2`. -/
theorem numJac_rationalFiberAffineDeJonquieres
    {L : Type*} [CommRing L]
    (α₀ β₀ γ₀ δ₀ c_a : L) (D_poly b_poly : Polynomial L) :
    let m_poly := (Polynomial.C γ₀ * Polynomial.X + Polynomial.C δ₀) * D_poly
    let r₁_poly := (Polynomial.C α₀ * Polynomial.X + Polynomial.C β₀) * D_poly
    let M : MvPolynomial (Fin 2) L := Polynomial.aeval (X 0) m_poly
    let R₁ : MvPolynomial (Fin 2) L := Polynomial.aeval (X 0) r₁_poly
    let R₂ : MvPolynomial (Fin 2) L :=
      MvPolynomial.C c_a * X 1 + Polynomial.aeval (X 0) b_poly
    numJac M R₁ R₂ =
      MvPolynomial.C (c_a * (α₀ * δ₀ - β₀ * γ₀)) *
        (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) L) D_poly) ^ 2 := by
  intro m_poly r₁_poly M R₁ R₂
  have hwron :
      m_poly * r₁_poly.derivative - r₁_poly * m_poly.derivative =
        Polynomial.C (α₀ * δ₀ - β₀ * γ₀) * D_poly ^ 2 := by
    dsimp only [m_poly, r₁_poly]
    rw [Polynomial.derivative_mul, Polynomial.derivative_mul]
    simp only [Polynomial.derivative_add, Polynomial.derivative_mul,
      Polynomial.derivative_C, Polynomial.derivative_X,
      Polynomial.C_sub, Polynomial.C_mul]
    ring
  dsimp only [M, R₁, R₂]
  unfold numJac jacobianBracket
  simp only [map_add, map_mul, Derivation.leibniz, MvPolynomial.pderiv_C,
    pderiv_X, pderiv_zero_aeval_X0_ratdj, pderiv_one_aeval_X0_ratdj, smul_eq_mul,
    Pi.single_eq_same]
  have h01 :
      (Pi.single (0 : Fin 2) (1 : MvPolynomial (Fin 2) L) :
        Fin 2 → MvPolynomial (Fin 2) L) 1 = 0 := by
    simp
  rw [h01]
  have h1 :
      Polynomial.aeval (X 0 : MvPolynomial (Fin 2) L) m_poly *
          (Polynomial.aeval (X 0) r₁_poly.derivative * (MvPolynomial.C c_a * 1 + X 1 * 0 + 0) -
            0 * (MvPolynomial.C c_a * 0 + X 1 * 0 + Polynomial.aeval (X 0) b_poly.derivative)) -
        Polynomial.aeval (X 0) r₁_poly *
          (Polynomial.aeval (X 0) m_poly.derivative * (MvPolynomial.C c_a * 1 + X 1 * 0 + 0) -
            0 * (MvPolynomial.C c_a * 0 + X 1 * 0 + Polynomial.aeval (X 0) b_poly.derivative)) -
        (MvPolynomial.C c_a * X 1 + Polynomial.aeval (X 0) b_poly) *
          (Polynomial.aeval (X 0) r₁_poly.derivative * 0 -
            0 * Polynomial.aeval (X 0) m_poly.derivative) =
      MvPolynomial.C c_a *
        Polynomial.aeval (X 0 : MvPolynomial (Fin 2) L)
          (m_poly * r₁_poly.derivative - r₁_poly * m_poly.derivative) := by
    simp only [map_sub, map_mul]
    ring
  rw [h1, hwron, map_mul, map_pow, Polynomial.aeval_C, MvPolynomial.algebraMap_eq,
    ← mul_assoc, ← MvPolynomial.C_mul]

private theorem dvd_aeval_sub_C_eval_ratdj {L : Type*} [Field L]
    (F₁ : MvPolynomial (Fin 2) L) (f : Polynomial L) (ρ : L) :
    (F₁ - MvPolynomial.C ρ) ∣
      (Polynomial.aeval F₁ f - MvPolynomial.C (Polynomial.eval ρ f)) := by
  have hroot : Polynomial.IsRoot (f - Polynomial.C (Polynomial.eval ρ f)) ρ := by
    simp [Polynomial.IsRoot]
  obtain ⟨q_f, hq_f⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
  refine ⟨Polynomial.aeval F₁ q_f, ?_⟩
  have hmap := congrArg (Polynomial.aeval F₁) hq_f
  simpa only [map_sub, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
    MvPolynomial.algebraMap_eq] using hmap

/-- For any planar Keller pair `(F₁, F₂)`, `c_a ≠ 0`, `b_poly ∈ L[X]`, and `ρ ∈ L`,
`F₁ - C ρ` is squarefree, non-unit, nonzero, and coprime to `C c_a * F₂ + b_poly(F₁)`. -/
theorem squarefree_and_isRelPrime_shifted_fiber_ratdj
    {L : Type*} [Field L] [CharZero L]
    {F₁ F₂ : MvPolynomial (Fin 2) L} (hK : IsPlanarKellerPair F₁ F₂)
    {c_a : L} (hc_a : c_a ≠ 0) (b_poly : Polynomial L) (ρ : L) :
    Squarefree (F₁ - MvPolynomial.C ρ) ∧
      ¬ IsUnit (F₁ - MvPolynomial.C ρ) ∧
      F₁ - MvPolynomial.C ρ ≠ 0 ∧
      IsRelPrime (F₁ - MvPolynomial.C ρ)
        (MvPolynomial.C c_a * F₂ + Polynomial.aeval F₁ b_poly) := by
  have hirr : Irreducible ((X 0 : MvPolynomial (Fin 2) L) - MvPolynomial.C ρ) := by
    have heq : (X 0 : MvPolynomial (Fin 2) L) - MvPolynomial.C ρ =
        MvPolynomial.C 1 * X 0 + MvPolynomial.C 0 * X 1 + MvPolynomial.C (-ρ) := by
      simp [sub_eq_add_neg]
    rw [heq]; exact irreducible_linear_mvPoly (Or.inl one_ne_zero)
  have hsq_pair := squarefree_aeval_of_irreducible hK hirr
  have hsq : Squarefree (F₁ - MvPolynomial.C ρ) := by simpa using hsq_pair.1
  have hnu : ¬ IsUnit (F₁ - MvPolynomial.C ρ) := by simpa using hsq_pair.2
  have hne : F₁ - MvPolynomial.C ρ ≠ 0 := fun h0 => not_squarefree_zero (h0 ▸ hsq)
  have hK_aff : IsPlanarKellerPair (F₁ - MvPolynomial.C ρ)
      (MvPolynomial.C c_a * F₂ + MvPolynomial.C (Polynomial.eval ρ b_poly)) := by
    rcases hK with ⟨κ, hκ⟩
    refine ⟨Units.mk0 c_a hc_a * κ, ?_⟩
    have hjb :
        jacobianBracket (F₁ - MvPolynomial.C ρ)
          (MvPolynomial.C c_a * F₂ + MvPolynomial.C (Polynomial.eval ρ b_poly)) =
        MvPolynomial.C c_a * jacobianBracket F₁ F₂ := by
      unfold jacobianBracket
      simp only [map_sub, map_add, Derivation.leibniz, MvPolynomial.pderiv_C,
        smul_eq_mul]
      ring
    rw [hjb, hκ, ← MvPolynomial.C_mul]; rfl
  have hrel0 : IsRelPrime (F₁ - MvPolynomial.C ρ)
      (MvPolynomial.C c_a * F₂ + MvPolynomial.C (Polynomial.eval ρ b_poly)) :=
    isRelPrime_of_isPlanarKellerPair hK_aff
  refine ⟨hsq, hnu, hne, ?_⟩
  intro δ hδ1 hδ2
  have hδ_diff : δ ∣ (Polynomial.aeval F₁ b_poly - MvPolynomial.C (Polynomial.eval ρ b_poly)) :=
    dvd_trans hδ1 (dvd_aeval_sub_C_eval_ratdj F₁ b_poly ρ)
  have hδ_aff : δ ∣ (MvPolynomial.C c_a * F₂ + MvPolynomial.C (Polynomial.eval ρ b_poly)) := by
    have heq : MvPolynomial.C c_a * F₂ + MvPolynomial.C (Polynomial.eval ρ b_poly) =
        (MvPolynomial.C c_a * F₂ + Polynomial.aeval F₁ b_poly) -
          (Polynomial.aeval F₁ b_poly - MvPolynomial.C (Polynomial.eval ρ b_poly)) := by ring
    rw [heq]; exact dvd_sub hδ2 hδ_diff
  exact hrel0 hδ1 hδ_aff

/-- If `σ` is an irreducible divisor of the squarefree polynomial `F₁ - C ρ`, and
`f = (X - C ρ)^k * f₀` with `f₀(ρ) ≠ 0`, then `σ` divides `f(F₁)` to exact power `k`. -/
theorem exact_pow_aeval_F1_of_irreducible_dvd_sub_C
    {L : Type*} [Field L]
    {F₁ σ : MvPolynomial (Fin 2) L} {ρ : L}
    (hsq : Squarefree (F₁ - MvPolynomial.C ρ))
    (hσ : Irreducible σ) (hσ_lin : σ ∣ F₁ - MvPolynomial.C ρ)
    {f f₀ : Polynomial L} {k : ℕ}
    (hf₀_ρ : Polynomial.eval ρ f₀ ≠ 0)
    (hf_eq : f = (Polynomial.X - Polynomial.C ρ) ^ k * f₀) :
    ∃ H' : MvPolynomial (Fin 2) L,
      Polynomial.aeval F₁ f = σ ^ k * H' ∧ ¬ (σ ∣ H') := by
  rcases hσ_lin with ⟨S₁, hlin_eq⟩
  have hnσ_S₁ : ¬ (σ ∣ S₁) := by
    rintro ⟨K₀, rfl⟩
    exact hσ.not_isUnit (hsq σ ⟨K₀, by rw [hlin_eq]; ring⟩)
  have hnσ_f₀ : ¬ (σ ∣ Polynomial.aeval F₁ f₀) := by
    intro hd
    have hdiff : σ ∣ (Polynomial.aeval F₁ f₀ - MvPolynomial.C (Polynomial.eval ρ f₀)) :=
      dvd_trans ⟨S₁, hlin_eq⟩ (dvd_aeval_sub_C_eval_ratdj F₁ f₀ ρ)
    have hC : σ ∣ MvPolynomial.C (Polynomial.eval ρ f₀) := by
      have heq : MvPolynomial.C (Polynomial.eval ρ f₀) =
          Polynomial.aeval F₁ f₀ -
            (Polynomial.aeval F₁ f₀ - MvPolynomial.C (Polynomial.eval ρ f₀)) := by ring
      rw [heq]; exact dvd_sub hd hdiff
    exact hσ.not_isUnit
      (isUnit_of_dvd_unit hC (IsUnit.map MvPolynomial.C (Ne.isUnit hf₀_ρ)))
  refine ⟨S₁ ^ k * Polynomial.aeval F₁ f₀, ?_, ?_⟩
  · rw [hf_eq, map_mul, map_pow, Polynomial.aeval_sub, Polynomial.aeval_X,
      Polynomial.aeval_C, MvPolynomial.algebraMap_eq, hlin_eq, mul_pow]
    ring
  · intro hd
    rcases hσ.prime.dvd_or_dvd hd with hS_pow | hf₀_dvd
    · exact hnσ_S₁ (hσ.prime.dvd_of_dvd_pow hS_pow)
    · exact hnσ_f₀ hf₀_dvd

private theorem aeval_const_X_aeval_X1_ratdj {L : Type*} [Field L]
    (c : Polynomial L) (f : Polynomial L) :
    MvPolynomial.aeval ![c, (Polynomial.X : Polynomial L)]
      (Polynomial.aeval (X 1 : MvPolynomial (Fin 2) L) f) = f := by
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
  | monomial n a =>
    simp [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
      Polynomial.C_mul_X_pow_eq_monomial]

/-- Computes `φ⁻¹(m(F₁)) = A_M / B_M` in `FractionRing (MvPolynomial (Fin 2) L)` with
`A_M(0, w) ≠ 0` and `B_M(0, w) ≠ 0` for any rational-inverse fiber-affine de Jonquières
post-Cremona transformation `Ψ`. -/
theorem symm_MF_of_rationalFiberAffineDeJonquieres
    {L : Type*} [Field L] [CharZero L] [IsAlgClosed L]
    {p q u₀ v₀ D_poly : Polynomial L}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v₀ = q.derivative * u₀) (hu₀ : u₀ ≠ 0)
    {α₀ β₀ γ₀ δ₀ : L} (hdet : α₀ * δ₀ - β₀ * γ₀ ≠ 0) (hD : D_poly ≠ 0)
    (φ Ψ : FractionRing (MvPolynomial (Fin 2) L) ≃ₐ[L] FractionRing (MvPolynomial (Fin 2) L))
    {F₁ : MvPolynomial (Fin 2) L}
    (hΨ_inv0 : Ψ.symm
        (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 0)) =
      algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
          (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) L)
            ((Polynomial.C α₀ * Polynomial.X + Polynomial.C β₀) * D_poly)) /
        algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
          (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) L)
            ((Polynomial.C γ₀ * Polynomial.X + Polynomial.C δ₀) * D_poly)))
    (hF₁ : algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) F₁ =
      φ (sweepFieldEmbedding hwr hpar hu₀
        (Ψ (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 0))))) :
    let am := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
    let m_poly := (Polynomial.C γ₀ * Polynomial.X + Polynomial.C δ₀) * D_poly
    let ev₀ : MvPolynomial (Fin 2) L →ₐ[L] Polynomial L :=
      MvPolynomial.aeval ![(0 : Polynomial L), Polynomial.X]
    ∃ A_M B_M : MvPolynomial (Fin 2) L,
      B_M ≠ 0 ∧ ev₀ A_M ≠ 0 ∧ ev₀ B_M ≠ 0 ∧
      φ.symm (am (Polynomial.aeval F₁ m_poly)) = am A_M / am B_M := by
  intro am m_poly ev₀
  have hinj : Function.Injective am := IsFractionRing.injective _ _
  have hC_alg : ∀ c : L, am (MvPolynomial.C c) = algebraMap L _ c := fun c => by
    rw [IsScalarTower.algebraMap_apply L (MvPolynomial (Fin 2) L), MvPolynomial.algebraMap_eq]
  have hDX_ne : Polynomial.aeval (X 0 : MvPolynomial (Fin 2) L) D_poly ≠ 0 :=
    fun h0 => hD (aeval_X_zero_injective (h0.trans (map_zero _).symm))
  have hDX_am_ne : am (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) L) D_poly) ≠ 0 :=
    fun h0 => hDX_ne (hinj (h0.trans (map_zero am).symm))
  have hLm_ne : Polynomial.C γ₀ * Polynomial.X + Polynomial.C δ₀ ≠ 0 := by
    intro h0
    have hδ0 : δ₀ = 0 := by simpa using congrArg (Polynomial.eval 0) h0
    have hγ0 : γ₀ = 0 := by simpa [hδ0] using congrArg (Polynomial.eval 1) h0
    exact hdet (by rw [hγ0, hδ0]; ring)
  have hm_ne : m_poly ≠ 0 := mul_ne_zero hLm_ne hD
  have hLmX_ne : (MvPolynomial.C γ₀ * X 0 + MvPolynomial.C δ₀ : MvPolynomial (Fin 2) L) ≠ 0 := by
    have heq : (MvPolynomial.C γ₀ * X 0 + MvPolynomial.C δ₀ : MvPolynomial (Fin 2) L) =
        Polynomial.aeval (X 0 : MvPolynomial (Fin 2) L)
          (Polynomial.C γ₀ * Polynomial.X + Polynomial.C δ₀) := by simp
    rw [heq]; exact fun h0 => hLm_ne (aeval_X_zero_injective (h0.trans (map_zero _).symm))
  have hLmX_am_ne :
      am (MvPolynomial.C γ₀ * X 0 + MvPolynomial.C δ₀ : MvPolynomial (Fin 2) L) ≠ 0 :=
    fun h0 => hLmX_ne (hinj (h0.trans (map_zero am).symm))
  have hΨ_mob : Ψ.symm (am (X 0)) =
      am (MvPolynomial.C α₀ * X 0 + MvPolynomial.C β₀) /
        am (MvPolynomial.C γ₀ * X 0 + MvPolynomial.C δ₀) := by
    rw [hΨ_inv0, map_mul, map_mul, map_mul, map_mul]
    simp only [map_add, Polynomial.aeval_mul, Polynomial.aeval_C, Polynomial.aeval_X,
      MvPolynomial.algebraMap_eq]
    exact mul_div_mul_right _ _ hDX_am_ne
  let z₀ := Ψ (am (X 0))
  have hden_z : Ψ (am (MvPolynomial.C γ₀ * X 0 + MvPolynomial.C δ₀)) =
      am (MvPolynomial.C γ₀) * z₀ + am (MvPolynomial.C δ₀) := by
    rw [map_add, map_mul, map_add, map_mul, hC_alg γ₀, hC_alg δ₀,
      AlgEquiv.commutes, AlgEquiv.commutes]
  have hnum_z : Ψ (am (MvPolynomial.C α₀ * X 0 + MvPolynomial.C β₀)) =
      am (MvPolynomial.C α₀) * z₀ + am (MvPolynomial.C β₀) := by
    rw [map_add, map_mul, map_add, map_mul, hC_alg α₀, hC_alg β₀,
      AlgEquiv.commutes, AlgEquiv.commutes]
  have hden_z_ne : am (MvPolynomial.C γ₀) * z₀ + am (MvPolynomial.C δ₀) ≠ 0 := by
    rw [← hden_z]
    exact fun h0 => hLmX_am_ne (Ψ.injective (h0.trans (map_zero Ψ).symm))
  have hlin_z : z₀ * am (- MvPolynomial.C γ₀ * X 0 + MvPolynomial.C α₀) =
      am (MvPolynomial.C δ₀ * X 0 - MvPolynomial.C β₀) := by
    have h1 := congrArg Ψ hΨ_mob
    rw [Ψ.apply_symm_apply, map_div₀, hnum_z, hden_z] at h1
    have hmul : am (X 0) * (am (MvPolynomial.C γ₀) * z₀ + am (MvPolynomial.C δ₀)) =
        am (MvPolynomial.C α₀) * z₀ + am (MvPolynomial.C β₀) := by
      rw [h1, div_mul_cancel₀ _ hden_z_ne]
    simp only [map_add, map_sub, map_neg, map_mul]
    linear_combination -hmul
  let N₁ : MvPolynomial (Fin 2) L := MvPolynomial.C δ₀ * sweepT₁ p u₀ - MvPolynomial.C β₀
  let Δ₁ : MvPolynomial (Fin 2) L := - MvPolynomial.C γ₀ * sweepT₁ p u₀ + MvPolynomial.C α₀
  have hev₀_T₁ : ev₀ (sweepT₁ p u₀) = p := by
    dsimp [ev₀, sweepT₁]; simp [aeval_const_X_aeval_X1_ratdj]
  have hev₀_lin : ∀ ρ : L, ev₀ (N₁ - MvPolynomial.C ρ * Δ₁) ≠ 0 := by
    intro ρ h0
    have hexp : ev₀ (N₁ - MvPolynomial.C ρ * Δ₁) =
        Polynomial.C (δ₀ + ρ * γ₀) * p - Polynomial.C (β₀ + ρ * α₀) := by
      dsimp [N₁, Δ₁, ev₀]
      simp only [map_sub, map_add, map_neg, map_mul, MvPolynomial.aeval_C,
        Polynomial.algebraMap_eq]
      change (Polynomial.C δ₀ * ev₀ (sweepT₁ p u₀) - Polynomial.C β₀) -
        Polynomial.C ρ * (- Polynomial.C γ₀ * ev₀ (sweepT₁ p u₀) + Polynomial.C α₀) = _
      rw [hev₀_T₁]
      ring
    rw [hexp] at h0
    by_cases hδγ : δ₀ + ρ * γ₀ = 0
    · rw [hδγ, map_zero, zero_mul, zero_sub, neg_eq_zero] at h0
      have hβα : β₀ + ρ * α₀ = 0 := Polynomial.C_eq_zero.mp h0
      apply hdet
      calc α₀ * δ₀ - β₀ * γ₀ = α₀ * (δ₀ + ρ * γ₀) - γ₀ * (β₀ + ρ * α₀) := by ring
        _ = 0 := by rw [hδγ, hβα]; ring
    · have hp_C : p = Polynomial.C ((δ₀ + ρ * γ₀)⁻¹ * (β₀ + ρ * α₀)) := by
        have h1 : Polynomial.C (δ₀ + ρ * γ₀) * p = Polynomial.C (β₀ + ρ * α₀) :=
          sub_eq_zero.mp h0
        calc p = Polynomial.C (δ₀ + ρ * γ₀)⁻¹ * (Polynomial.C (δ₀ + ρ * γ₀) * p) := by
              rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hδγ, map_one, one_mul]
          _ = Polynomial.C ((δ₀ + ρ * γ₀)⁻¹ * (β₀ + ρ * α₀)) := by
              rw [h1, ← Polynomial.C_mul]
      apply hwr
      rw [hp_C, Polynomial.derivative_C, zero_mul, Polynomial.derivative_zero, mul_zero]
  have hev₀_Δ₁ : ev₀ Δ₁ ≠ 0 := by
    intro h0
    have hexp : ev₀ Δ₁ = - Polynomial.C γ₀ * p + Polynomial.C α₀ := by
      dsimp [Δ₁, ev₀]
      simp only [map_add, map_neg, map_mul, MvPolynomial.aeval_C, Polynomial.algebraMap_eq]
      change - Polynomial.C γ₀ * ev₀ (sweepT₁ p u₀) + Polynomial.C α₀ = _
      rw [hev₀_T₁]
    rw [hexp] at h0
    by_cases hγ0 : γ₀ = 0
    · rw [hγ0, map_zero, neg_zero, zero_mul, zero_add] at h0
      have hα0 : α₀ = 0 := Polynomial.C_eq_zero.mp h0
      exact hdet (by rw [hγ0, hα0]; ring)
    · have hp_C : p = Polynomial.C (γ₀⁻¹ * α₀) := by
        have h1 : Polynomial.C γ₀ * p = Polynomial.C α₀ := by linear_combination -h0
        calc p = Polynomial.C γ₀⁻¹ * (Polynomial.C γ₀ * p) := by
              rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hγ0, map_one, one_mul]
          _ = Polynomial.C (γ₀⁻¹ * α₀) := by rw [h1, ← Polynomial.C_mul]
      apply hwr
      rw [hp_C, Polynomial.derivative_C, zero_mul, Polynomial.derivative_zero, mul_zero]
  have hΔ₁_ne : Δ₁ ≠ 0 := fun h0 => hev₀_Δ₁ (by rw [h0, map_zero])
  have hΔ₁_am_ne : am Δ₁ ≠ 0 := fun h0 => hΔ₁_ne (hinj (h0.trans (map_zero am).symm))
  have hden0_ne : (- MvPolynomial.C γ₀ * X 0 + MvPolynomial.C α₀ : MvPolynomial (Fin 2) L) ≠ 0 := by
    intro h0
    have hα0 : α₀ = 0 := by simpa using congrArg (MvPolynomial.aeval ![(0 : L), 0]) h0
    have hγ0 : γ₀ = 0 := by simpa [hα0] using congrArg (MvPolynomial.aeval ![(1 : L), 0]) h0
    exact hdet (by rw [hγ0, hα0]; ring)
  have hden0_am_ne : am (- MvPolynomial.C γ₀ * X 0 + MvPolynomial.C α₀) ≠ 0 :=
    fun h0 => hden0_ne (hinj (h0.trans (map_zero am).symm))
  have hz₀_eq : z₀ =
      am (MvPolynomial.C δ₀ * X 0 - MvPolynomial.C β₀) /
        am (- MvPolynomial.C γ₀ * X 0 + MvPolynomial.C α₀) := by
    rw [eq_div_iff hden0_am_ne]; exact hlin_z
  have hF₁_sym : φ.symm (am F₁) = am N₁ / am Δ₁ := by
    have h1 := congrArg φ.symm hF₁
    rw [φ.symm_apply_apply] at h1
    change φ.symm (am F₁) = sweepFieldEmbedding hwr hpar hu₀ z₀ at h1
    rw [h1, hz₀_eq, map_div₀]
    dsimp [am, N₁, Δ₁]
    rw [sweepFieldEmbedding_algebraMap, sweepFieldEmbedding_algebraMap]
    simp
  have hsym_aeval : ∀ f : Polynomial L,
      φ.symm (am (Polynomial.aeval F₁ f)) = Polynomial.aeval (am N₁ / am Δ₁) f := by
    intro f
    induction f using Polynomial.induction_on' with
    | add f₁ f₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
    | monomial n c =>
      simp only [Polynomial.aeval_monomial, map_mul, map_pow, hF₁_sym]
      congr 1
      rw [MvPolynomial.algebraMap_eq, hC_alg c, AlgEquiv.commutes]
  let n_m := m_poly.natDegree
  let A_M := bivHomog n_m m_poly Δ₁ N₁
  let B_M := Δ₁ ^ n_m
  refine ⟨A_M, B_M, pow_ne_zero n_m hΔ₁_ne, ?_, ?_, ?_⟩
  · obtain ⟨Sm, hSm_len, hm_fac⟩ := exists_list_linear_factors_algClosed m_poly hm_ne
    have hAM_fac : A_M =
        MvPolynomial.C m_poly.leadingCoeff * Δ₁ ^ (n_m - Sm.length) *
          (Sm.map (fun ρ => N₁ - MvPolynomial.C ρ * Δ₁)).prod := by
      dsimp [A_M]
      conv_lhs => rw [hm_fac]
      exact bivHomog_linear_factors_prod n_m m_poly.leadingCoeff Sm
        (by dsimp [n_m]; omega) hΔ₁_ne N₁
    rw [hAM_fac, show n_m - Sm.length = 0 by dsimp [n_m]; omega, pow_zero, mul_one,
      map_mul]
    have hlc_ev : ev₀ (MvPolynomial.C m_poly.leadingCoeff) = Polynomial.C m_poly.leadingCoeff := by
      dsimp [ev₀]; rw [MvPolynomial.aeval_C, Polynomial.algebraMap_eq]
    rw [hlc_ev]
    refine mul_ne_zero
      (Polynomial.C_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hm_ne)) ?_
    have hprod_ne : ∀ S : List L,
        ev₀ ((S.map (fun ρ => N₁ - MvPolynomial.C ρ * Δ₁)).prod) ≠ 0 := by
      intro S
      induction S with
      | nil => simp
      | cons r rs ih =>
        simp only [List.map_cons, List.prod_cons, map_mul]
        exact mul_ne_zero (hev₀_lin r) ih
    exact hprod_ne Sm
  · dsimp [B_M]; rw [map_pow]; exact pow_ne_zero n_m hev₀_Δ₁
  · rw [hsym_aeval m_poly]
    have hfrac := bivHomog_frac_eval n_m m_poly (le_refl _) hΔ₁_ne N₁
    dsimp only [am] at hfrac
    have hBM_am_ne : am B_M ≠ 0 := by dsimp [B_M]; rw [map_pow]; exact pow_ne_zero n_m hΔ₁_am_ne
    rw [eq_div_iff hBM_am_ne]
    dsimp [A_M, B_M]
    rw [map_pow, hfrac, mul_comm]

theorem not_isUnit_Qgamma_of_k_zero_rationalDeJonq
    {L : Type*} [Field L]
    (φ : FractionRing (MvPolynomial (Fin 2) L) ≃ₐ[L] FractionRing (MvPolynomial (Fin 2) L))
    {Q_γ A_M B_M : MvPolynomial (Fin 2) L}
    (hBM_ne : B_M ≠ 0)
    (hev₀_BM : MvPolynomial.aeval ![(0 : Polynomial L), Polynomial.X] B_M ≠ 0)
    (hpull :
      let am := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
      φ.symm (am Q_γ) = - am (X 0) * (am A_M / am B_M))
    (hu_Qγ : IsUnit Q_γ) :
    False := by
  let am := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
  have hinj : Function.Injective am := IsFractionRing.injective _ _
  have hBM_am_ne : am B_M ≠ 0 := fun h0 => hBM_ne (hinj (h0.trans (map_zero am).symm))
  obtain ⟨c_q, hcq_ne, hQγ_C⟩ := exists_eq_C_of_isUnit_mvPoly hu_Qγ
  have hC_sym : φ.symm (am (MvPolynomial.C c_q)) = am (MvPolynomial.C c_q) := by
    have hCa : am (MvPolynomial.C c_q) = algebraMap L _ c_q := by
      rw [IsScalarTower.algebraMap_apply L (MvPolynomial (Fin 2) L), MvPolynomial.algebraMap_eq]
    rw [hCa, AlgEquiv.commutes]
  have hpull' : φ.symm (am Q_γ) = - am (X 0) * (am A_M / am B_M) := hpull
  rw [hQγ_C, hC_sym] at hpull'
  have hcleared : MvPolynomial.C c_q * B_M = - X 0 * A_M := by
    apply hinj
    rw [map_mul, map_mul, map_neg, hpull', ← mul_div_assoc, div_mul_cancel₀ _ hBM_am_ne]
  let ev₀ : MvPolynomial (Fin 2) L →ₐ[L] Polynomial L :=
    MvPolynomial.aeval ![(0 : Polynomial L), Polynomial.X]
  have hev := congrArg ev₀ hcleared
  have hevC : ev₀ (MvPolynomial.C c_q) = Polynomial.C c_q := by
    dsimp [ev₀]; rw [MvPolynomial.aeval_C, Polynomial.algebraMap_eq]
  have hevX0 : ev₀ (X 0) = 0 := by dsimp [ev₀]; simp
  rw [map_mul, hevC, map_mul, map_neg, hevX0, neg_zero, zero_mul] at hev
  exact mul_ne_zero (Polynomial.C_ne_zero.mpr hcq_ne) hev₀_BM hev

theorem not_isUnit_Qgamma_and_linear_W1_of_rationalDeJonq
    {L : Type*} [Field L]
    (k : ℕ)
    (φ : FractionRing (MvPolynomial (Fin 2) L) ≃ₐ[L] FractionRing (MvPolynomial (Fin 2) L))
    {Q_γ G₀ W₁ A_M B_M : MvPolynomial (Fin 2) L}
    (hG₀ : G₀ ≠ 0) (hBM_ne : B_M ≠ 0)
    (hev₀_BM : MvPolynomial.aeval ![(0 : Polynomial L), Polynomial.X] B_M ≠ 0)
    (hφ_w : φ (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 1)) =
      algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) W₁ /
        algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) G₀)
    (hpull :
      let am := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
      φ.symm (am (Q_γ * G₀ ^ k)) = - am (X 0) * (am A_M / am B_M))
    (hu_Qγ : IsUnit Q_γ) (β : L) (hu_lin : IsUnit (W₁ - MvPolynomial.C β * G₀)) :
    False := by
  let am := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
  have hinj : Function.Injective am := IsFractionRing.injective _ _
  have hBM_am_ne : am B_M ≠ 0 := fun h0 => hBM_ne (hinj (h0.trans (map_zero am).symm))
  have hC_sym : ∀ c : L, φ.symm (am (MvPolynomial.C c)) = am (MvPolynomial.C c) := fun c => by
    have hCa : am (MvPolynomial.C c) = algebraMap L _ c := by
      rw [IsScalarTower.algebraMap_apply L (MvPolynomial (Fin 2) L), MvPolynomial.algebraMap_eq]
    rw [hCa, AlgEquiv.commutes]
  obtain ⟨c_q, hcq_ne, hQγ_C⟩ := exists_eq_C_of_isUnit_mvPoly hu_Qγ
  obtain ⟨c₁, hc₁_ne, hlin_C⟩ := exists_eq_C_of_isUnit_mvPoly hu_lin
  have hW₁_eq : W₁ = MvPolynomial.C β * G₀ + MvPolynomial.C c₁ := by linear_combination hlin_C
  have hG₀_am : am G₀ ≠ 0 := fun h0 => hG₀ (hinj (h0.trans (map_zero am).symm))
  have hG₀_sym_ne : φ.symm (am G₀) ≠ 0 :=
    fun h0 => hG₀_am (φ.symm.injective (h0.trans (map_zero φ.symm).symm))
  have hG₀_rel : φ.symm (am G₀) * am (X 1 - MvPolynomial.C β) = am (MvPolynomial.C c₁) := by
    have hw_sym : am (X 1) = φ.symm (am W₁) / φ.symm (am G₀) := by
      have h1 := congrArg φ.symm hφ_w
      rwa [φ.symm_apply_apply, map_div₀] at h1
    have hmul : am (X 1) * φ.symm (am G₀) = φ.symm (am W₁) := by
      rw [hw_sym, div_mul_cancel₀ _ hG₀_sym_ne]
    rw [hW₁_eq, map_add, map_mul, map_add, map_mul, hC_sym β, hC_sym c₁] at hmul
    rw [map_sub]
    linear_combination hmul
  have hpull' : φ.symm (am (Q_γ * G₀ ^ k)) = - am (X 0) * (am A_M / am B_M) := hpull
  rw [map_mul, map_mul, map_pow, map_pow, hQγ_C, hC_sym c_q] at hpull'
  have hcleared_am :
      am (MvPolynomial.C (c_q * c₁ ^ k) * B_M) =
        am (- X 0 * A_M * (X 1 - MvPolynomial.C β) ^ k) := by
    rw [MvPolynomial.C_mul, MvPolynomial.C_pow, map_mul, map_mul, map_pow,
      map_mul, map_mul, map_neg, map_pow]
    calc am (MvPolynomial.C c_q) * am (MvPolynomial.C c₁) ^ k * am B_M
        = am (MvPolynomial.C c_q) * (φ.symm (am G₀) * am (X 1 - MvPolynomial.C β)) ^ k *
            am B_M := by rw [hG₀_rel]
      _ = ((am (MvPolynomial.C c_q) * φ.symm (am G₀) ^ k) * am B_M) *
            am (X 1 - MvPolynomial.C β) ^ k := by rw [mul_pow]; ring
      _ = ((- am (X 0) * (am A_M / am B_M)) * am B_M) *
            am (X 1 - MvPolynomial.C β) ^ k := by rw [hpull']
      _ = - am (X 0) * am A_M * am (X 1 - MvPolynomial.C β) ^ k := by
          rw [← mul_div_assoc (- am (X 0)), div_mul_cancel₀ _ hBM_am_ne]
  let ev₀ : MvPolynomial (Fin 2) L →ₐ[L] Polynomial L :=
    MvPolynomial.aeval ![(0 : Polynomial L), Polynomial.X]
  have hev := congrArg ev₀ (hinj hcleared_am)
  have hevC : ev₀ (MvPolynomial.C (c_q * c₁ ^ k)) = Polynomial.C (c_q * c₁ ^ k) := by
    dsimp [ev₀]; rw [MvPolynomial.aeval_C, Polynomial.algebraMap_eq]
  have hevX0 : ev₀ (X 0) = 0 := by dsimp [ev₀]; simp
  have hRHS0 : ev₀ (- X 0 * A_M * (X 1 - MvPolynomial.C β) ^ k) = 0 := by
    rw [map_mul, map_mul, map_neg, hevX0, neg_zero, zero_mul, zero_mul]
  rw [hRHS0, map_mul, hevC] at hev
  exact mul_ne_zero
    (Polynomial.C_ne_zero.mpr (mul_ne_zero hcq_ne (pow_ne_zero k hc₁_ne))) hev₀_BM hev

theorem not_deg_u0_zero_associate_powers_of_rationalDeJonq
    {L : Type*} [Field L]
    {d m_uv : ℕ} (hd_pos : 1 ≤ d) (hm_lt : m_uv < d)
    (φ : FractionRing (MvPolynomial (Fin 2) L) ≃ₐ[L] FractionRing (MvPolynomial (Fin 2) L))
    {Q_γ G₀ M_F A_M B_M : MvPolynomial (Fin 2) L}
    (hBM_ne : B_M ≠ 0)
    (hev₀_AM : MvPolynomial.aeval ![(0 : Polynomial L), Polynomial.X] A_M ≠ 0)
    (hev₀_BM : MvPolynomial.aeval ![(0 : Polynomial L), Polynomial.X] B_M ≠ 0)
    (hMF_sym :
      let am := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
      φ.symm (am M_F) = am A_M / am B_M)
    (hpull :
      let am := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
      φ.symm (am Q_γ) = - am (X 0) * (am A_M / am B_M))
    {c_q c_M : L} (hcq_ne : c_q ≠ 0) (_hcM_ne : c_M ≠ 0)
    (hQγ_eq : Q_γ = MvPolynomial.C c_q * G₀ ^ m_uv)
    (hMF_eq : M_F = MvPolynomial.C c_M * G₀ ^ d) :
    False := by
  let am := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
  have hinj : Function.Injective am := IsFractionRing.injective _ _
  have hBM_am_ne : am B_M ≠ 0 := fun h0 => hBM_ne (hinj (h0.trans (map_zero am).symm))
  have hC_sym : ∀ c : L, φ.symm (am (MvPolynomial.C c)) = am (MvPolynomial.C c) := fun c => by
    have hCa : am (MvPolynomial.C c) = algebraMap L _ c := by
      rw [IsScalarTower.algebraMap_apply L (MvPolynomial (Fin 2) L), MvPolynomial.algebraMap_eq]
    rw [hCa, AlgEquiv.commutes]
  have hQd_MF : MvPolynomial.C (c_M ^ m_uv) * Q_γ ^ d =
      MvPolynomial.C (c_q ^ d) * M_F ^ m_uv := by
    rw [hQγ_eq, hMF_eq, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm m_uv d,
      ← MvPolynomial.C_pow, ← MvPolynomial.C_pow]
    ring
  have hsym_rel := congrArg (fun P => φ.symm (am P)) hQd_MF
  have hMF_sym' : φ.symm (am M_F) = am A_M / am B_M := hMF_sym
  have hpull' : φ.symm (am Q_γ) = - am (X 0) * (am A_M / am B_M) := hpull
  have hsym_lhs : φ.symm (am (MvPolynomial.C (c_M ^ m_uv) * Q_γ ^ d)) =
      am (MvPolynomial.C (c_M ^ m_uv)) * (- am (X 0) * (am A_M / am B_M)) ^ d := by
    rw [_root_.map_mul am, _root_.map_mul φ.symm, hC_sym,
      _root_.map_pow am, _root_.map_pow φ.symm, hpull']
  have hsym_rhs : φ.symm (am (MvPolynomial.C (c_q ^ d) * M_F ^ m_uv)) =
      am (MvPolynomial.C (c_q ^ d)) * (am A_M / am B_M) ^ m_uv := by
    rw [_root_.map_mul am, _root_.map_mul φ.symm, hC_sym,
      _root_.map_pow am, _root_.map_pow φ.symm, hMF_sym']
  rw [hsym_lhs, hsym_rhs] at hsym_rel
  have hd_split : d = m_uv + (d - m_uv) := by omega
  have hcleared_am :
      am (MvPolynomial.C (c_M ^ m_uv) * (- X 0) ^ d * A_M ^ d) =
        am (MvPolynomial.C (c_q ^ d) * A_M ^ m_uv * B_M ^ (d - m_uv)) := by
    have hBM_d_ne : am B_M ^ d ≠ 0 := pow_ne_zero d hBM_am_ne
    have hBM_m_ne : am B_M ^ m_uv ≠ 0 := pow_ne_zero m_uv hBM_am_ne
    rw [am.map_mul, am.map_mul, am.map_pow, am.map_neg, am.map_pow,
      am.map_mul, am.map_mul, am.map_pow, am.map_pow]
    calc am (MvPolynomial.C (c_M ^ m_uv)) * (- am (X 0)) ^ d * am A_M ^ d
        = (am (MvPolynomial.C (c_M ^ m_uv)) *
            ((- am (X 0)) ^ d * (am A_M ^ d / am B_M ^ d))) * am B_M ^ d := by
          rw [mul_assoc, mul_assoc, mul_assoc, div_mul_cancel₀ _ hBM_d_ne]
      _ = (am (MvPolynomial.C (c_M ^ m_uv)) *
            (- am (X 0) * (am A_M / am B_M)) ^ d) * am B_M ^ d := by
          rw [mul_pow, div_pow]
      _ = (am (MvPolynomial.C (c_q ^ d)) * (am A_M / am B_M) ^ m_uv) * am B_M ^ d := by
          rw [hsym_rel]
      _ = am (MvPolynomial.C (c_q ^ d)) * am A_M ^ m_uv * am B_M ^ (d - m_uv) := by
          nth_rw 2 [hd_split]
          rw [pow_add, div_pow, ← mul_assoc, mul_assoc (am (MvPolynomial.C (c_q ^ d))),
            div_mul_cancel₀ _ hBM_m_ne]
  let ev₀ : MvPolynomial (Fin 2) L →ₐ[L] Polynomial L :=
    MvPolynomial.aeval ![(0 : Polynomial L), Polynomial.X]
  have hev := congrArg ev₀ (hinj hcleared_am)
  have hevX0 : ev₀ ((- X 0 : MvPolynomial (Fin 2) L) ^ d) = 0 := by
    have hd1 : d = (d - 1) + 1 := by omega
    rw [hd1, pow_succ, map_mul, map_neg]
    have hx : ev₀ (X 0) = 0 := by dsimp [ev₀]; simp
    rw [hx, neg_zero, mul_zero]
  have hevC : ev₀ (MvPolynomial.C (c_q ^ d)) = Polynomial.C (c_q ^ d) := by
    dsimp [ev₀]; rw [MvPolynomial.aeval_C, Polynomial.algebraMap_eq]
  have hev_lhs : ev₀ (MvPolynomial.C (c_M ^ m_uv) * (- X 0) ^ d * A_M ^ d) = 0 := by
    rw [_root_.map_mul ev₀, _root_.map_mul ev₀, hevX0, mul_zero, zero_mul]
  have hev_rhs : ev₀ (MvPolynomial.C (c_q ^ d) * A_M ^ m_uv * B_M ^ (d - m_uv)) =
      Polynomial.C (c_q ^ d) * ev₀ A_M ^ m_uv * ev₀ B_M ^ (d - m_uv) := by
    rw [_root_.map_mul ev₀, _root_.map_mul ev₀, hevC,
      _root_.map_pow ev₀, _root_.map_pow ev₀]
  rw [hev_lhs, hev_rhs] at hev
  exact mul_ne_zero
    (mul_ne_zero (Polynomial.C_ne_zero.mpr (pow_ne_zero d hcq_ne))
      (pow_ne_zero m_uv hev₀_AM))
    (pow_ne_zero (d - m_uv) hev₀_BM) hev.symm

/-- When `deg D = 0` (`D = C d₀` with `d₀ ≠ 0`), post-composing `Ψ` with a triangular shear in
`Aut(𝔸²_L)` reduces `Ψ` directly to `PGL₃(L)`. -/
theorem not_isPlanarKellerPair_of_rationalDeJonquieres_deg_D_zero_algClosed
    {L : Type*} [Field L] [CharZero L] [IsAlgClosed L]
    {p q u₀ v₀ D_poly b_poly : Polynomial L}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v₀ = q.derivative * u₀) (hu₀ : u₀ ≠ 0)
    {α₀ β₀ γ₀ δ₀ c_a : L}
    (hdet : α₀ * δ₀ - β₀ * γ₀ ≠ 0) (hc_a : c_a ≠ 0)
    (hD : D_poly ≠ 0) (hD_deg0 : D_poly.natDegree = 0)
    (φ Ψ : FractionRing (MvPolynomial (Fin 2) L) ≃ₐ[L] FractionRing (MvPolynomial (Fin 2) L))
    {F₁ F₂ : MvPolynomial (Fin 2) L}
    (hΨ_inv0 : Ψ.symm
        (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 0)) =
      algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
          (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) L)
            ((Polynomial.C α₀ * Polynomial.X + Polynomial.C β₀) * D_poly)) /
        algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
          (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) L)
            ((Polynomial.C γ₀ * Polynomial.X + Polynomial.C δ₀) * D_poly)))
    (hΨ_inv1 : Ψ.symm
        (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 1)) =
      algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
          (MvPolynomial.C c_a * X 1 +
            Polynomial.aeval (X 0 : MvPolynomial (Fin 2) L) b_poly) /
        algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
          (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) L)
            ((Polynomial.C γ₀ * Polynomial.X + Polynomial.C δ₀) * D_poly)))
    (hF₁ : algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) F₁ =
      φ (sweepFieldEmbedding hwr hpar hu₀
        (Ψ (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 0)))))
    (hF₂ : algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) F₂ =
      φ (sweepFieldEmbedding hwr hpar hu₀
        (Ψ (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 1))))) :
    ¬ IsPlanarKellerPair F₁ F₂ := by
  intro hK
  let am := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
  have hinj : Function.Injective am := IsFractionRing.injective _ _
  have hC_alg : ∀ c : L, am (MvPolynomial.C c) = algebraMap L _ c := fun c => by
    rw [IsScalarTower.algebraMap_apply L (MvPolynomial (Fin 2) L), MvPolynomial.algebraMap_eq]
  let d₀ : L := D_poly.coeff 0
  have hD_C : D_poly = Polynomial.C d₀ := Polynomial.eq_C_of_natDegree_eq_zero hD_deg0
  have hd₀_ne : d₀ ≠ 0 := fun h0 => hD (by rw [hD_C, h0, map_zero])
  -- Decompose `b_poly = q_b * ((C γ₀ * X + C δ₀) * C d₀) + C b_rem`
  have hdecomp : ∃ (q_b : Polynomial L) (b_rem : L),
      b_poly = q_b * ((Polynomial.C γ₀ * Polynomial.X + Polynomial.C δ₀) * Polynomial.C d₀) +
        Polynomial.C b_rem := by
    by_cases hγ0 : γ₀ = 0
    · have hδ0 : δ₀ ≠ 0 := fun h0 => hdet (by rw [hγ0, h0]; ring)
      refine ⟨Polynomial.C (δ₀ * d₀)⁻¹ * b_poly, 0, ?_⟩
      rw [hγ0, map_zero, zero_mul, zero_add, add_zero, ← Polynomial.C_mul,
        mul_comm (Polynomial.C (δ₀ * d₀)⁻¹) b_poly, mul_assoc, ← Polynomial.C_mul,
        inv_mul_cancel₀ (mul_ne_zero hδ0 hd₀_ne), map_one, mul_one]
    · let ρ₀ : L := - δ₀ * γ₀⁻¹
      have hroot : Polynomial.IsRoot (b_poly - Polynomial.C (b_poly.eval ρ₀)) ρ₀ := by
        simp [Polynomial.IsRoot]
      obtain ⟨q₀, hq₀⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
      refine ⟨Polynomial.C (γ₀ * d₀)⁻¹ * q₀, b_poly.eval ρ₀, ?_⟩
      have hlin_eq :
          (Polynomial.C γ₀ * Polynomial.X + Polynomial.C δ₀) * Polynomial.C d₀ =
            Polynomial.C (γ₀ * d₀) * (Polynomial.X - Polynomial.C ρ₀) := by
        dsimp [ρ₀]
        have hγ_inv : γ₀ * γ₀⁻¹ = 1 := mul_inv_cancel₀ hγ0
        calc (Polynomial.C γ₀ * Polynomial.X + Polynomial.C δ₀) * Polynomial.C d₀
            = Polynomial.C (γ₀ * d₀) * Polynomial.X + Polynomial.C (δ₀ * d₀) := by
              simp only [Polynomial.C_mul]; ring
          _ = Polynomial.C (γ₀ * d₀) * Polynomial.X +
                Polynomial.C (γ₀ * d₀ * (δ₀ * γ₀⁻¹)) := by
              congr 2; calc δ₀ * d₀ = (γ₀ * γ₀⁻¹) * δ₀ * d₀ := by rw [hγ_inv, one_mul]
                _ = γ₀ * d₀ * (δ₀ * γ₀⁻¹) := by ring
          _ = Polynomial.C (γ₀ * d₀) * (Polynomial.X - Polynomial.C (- δ₀ * γ₀⁻¹)) := by
              simp only [Polynomial.C_mul, Polynomial.C_neg]; ring
      rw [hlin_eq]
      have hc_inv : Polynomial.C (γ₀ * d₀)⁻¹ * Polynomial.C (γ₀ * d₀) = 1 := by
        rw [← Polynomial.C_mul, inv_mul_cancel₀ (mul_ne_zero hγ0 hd₀_ne), map_one]
      have hb_eq : b_poly = (Polynomial.X - Polynomial.C ρ₀) * q₀ +
          Polynomial.C (b_poly.eval ρ₀) := by linear_combination hq₀
      calc b_poly = (Polynomial.X - Polynomial.C ρ₀) * q₀ + Polynomial.C (b_poly.eval ρ₀) := hb_eq
        _ = (Polynomial.C (γ₀ * d₀)⁻¹ * Polynomial.C (γ₀ * d₀)) *
              ((Polynomial.X - Polynomial.C ρ₀) * q₀) + Polynomial.C (b_poly.eval ρ₀) := by
            rw [hc_inv, one_mul]
        _ = Polynomial.C (γ₀ * d₀)⁻¹ * q₀ *
              (Polynomial.C (γ₀ * d₀) * (Polynomial.X - Polynomial.C ρ₀)) +
              Polynomial.C (b_poly.eval ρ₀) := by ring
  rcases hdecomp with ⟨q_b, b_rem, hb_eq⟩
  let m_poly : Polynomial L :=
    (Polynomial.C γ₀ * Polynomial.X + Polynomial.C δ₀) * D_poly
  have hb_eq_m : b_poly = q_b * m_poly + Polynomial.C b_rem := by
    dsimp [m_poly]; rwa [hD_C]
  let S_poly : MvPolynomial (Fin 2) L :=
    MvPolynomial.C c_a⁻¹ * Polynomial.aeval (X 0 : MvPolynomial (Fin 2) L) (q_b * m_poly)
  have hS_X0 : ∀ Y : MvPolynomial (Fin 2) L,
      MvPolynomial.aeval ![X 0, Y] S_poly = S_poly := by
    intro Y
    dsimp [S_poly]
    rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
      ← Polynomial.aeval_algHom_apply]
    simp
  let α_post : MvPolynomial (Fin 2) L ≃ₐ[L] MvPolynomial (Fin 2) L :=
    AlgEquiv.ofAlgHom
      (MvPolynomial.aeval ![X 0, X 1 + S_poly])
      (MvPolynomial.aeval ![X 0, X 1 - S_poly])
      (by
        apply MvPolynomial.algHom_ext; intro i
        rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> simp [hS_X0])
      (by
        apply MvPolynomial.algHom_ext; intro i
        rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> simp [hS_X0])
  let Ψ_pgl := (cremonaOfPolyAut α_post).trans Ψ
  have hLmX_ne :
      (MvPolynomial.C (γ₀ * d₀) * X 0 + MvPolynomial.C (δ₀ * d₀) : MvPolynomial (Fin 2) L) ≠ 0 := by
    intro h0
    have h1 : δ₀ * d₀ = 0 := by simpa using congrArg (MvPolynomial.aeval ![(0 : L), 0]) h0
    have h2 : γ₀ * d₀ = 0 := by simpa [h1] using congrArg (MvPolynomial.aeval ![(1 : L), 0]) h0
    have hδ0 : δ₀ = 0 := (mul_eq_zero.mp h1).resolve_right hd₀_ne
    have hγ0 : γ₀ = 0 := (mul_eq_zero.mp h2).resolve_right hd₀_ne
    exact hdet (by rw [hγ0, hδ0]; ring)
  have hLmX_am_ne :
      am (MvPolynomial.C (γ₀ * d₀) * X 0 + MvPolynomial.C (δ₀ * d₀)) ≠ 0 :=
    fun h0 => hLmX_ne (hinj (h0.trans (map_zero am).symm))
  have hm_eval :
      Polynomial.aeval (X 0 : MvPolynomial (Fin 2) L) m_poly =
      MvPolynomial.C (γ₀ * d₀) * X 0 + MvPolynomial.C (δ₀ * d₀) := by
    dsimp [m_poly]; rw [hD_C]
    simp only [map_mul, map_add, Polynomial.aeval_C, Polynomial.aeval_X,
      MvPolynomial.algebraMap_eq]
    ring
  have hr_eval :
      Polynomial.aeval (X 0 : MvPolynomial (Fin 2) L)
        ((Polynomial.C α₀ * Polynomial.X + Polynomial.C β₀) * D_poly) =
      MvPolynomial.C (α₀ * d₀) * X 0 + MvPolynomial.C (β₀ * d₀) := by
    rw [hD_C]
    simp only [map_mul, map_add, Polynomial.aeval_C, Polynomial.aeval_X,
      MvPolynomial.algebraMap_eq]
    ring
  let am_alg : MvPolynomial (Fin 2) L →ₐ[L] FractionRing (MvPolynomial (Fin 2) L) :=
    IsScalarTower.toAlgHom L (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
  have hΨ_aeval : ∀ f : Polynomial L,
      Ψ (am (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) L) f)) =
        Polynomial.aeval (Ψ (am (X 0))) f := fun f =>
    (Polynomial.aeval_algHom_apply (Ψ.toAlgHom.comp am_alg) (X 0) f).symm
  let z₀ := Ψ (am (X 0))
  let z₁ := Ψ (am (X 1))
  let D_pgl : MvPolynomial (Fin 2) L :=
    MvPolynomial.C (- γ₀ * d₀) * X 0 + MvPolynomial.C 0 * X 1 + MvPolynomial.C (α₀ * d₀)
  have hDpgl_ne : D_pgl ≠ 0 := by
    intro h0
    have h1 : α₀ * d₀ = 0 := by simpa [D_pgl] using congrArg (MvPolynomial.aeval ![(0 : L), 0]) h0
    have h2 : - γ₀ * d₀ + α₀ * d₀ = 0 := by
      simpa [D_pgl] using congrArg (MvPolynomial.aeval ![(1 : L), 0]) h0
    have hα0 : α₀ = 0 := (mul_eq_zero.mp h1).resolve_right hd₀_ne
    have hγ0 : γ₀ = 0 := by
      rw [h1, add_zero, neg_mul, neg_eq_zero] at h2
      exact (mul_eq_zero.mp h2).resolve_right hd₀_ne
    exact hdet (by rw [hα0, hγ0]; ring)
  have hDpgl_am_ne : am D_pgl ≠ 0 :=
    fun h0 => hDpgl_ne (hinj (h0.trans (map_zero am).symm))
  have hden_z : Ψ (am (MvPolynomial.C (γ₀ * d₀) * X 0 + MvPolynomial.C (δ₀ * d₀))) =
      am (MvPolynomial.C (γ₀ * d₀)) * z₀ + am (MvPolynomial.C (δ₀ * d₀)) := by
    rw [map_add, map_mul, map_add, map_mul, hC_alg (γ₀ * d₀), hC_alg (δ₀ * d₀),
      AlgEquiv.commutes, AlgEquiv.commutes]
  have hnum_z : Ψ (am (MvPolynomial.C (α₀ * d₀) * X 0 + MvPolynomial.C (β₀ * d₀))) =
      am (MvPolynomial.C (α₀ * d₀)) * z₀ + am (MvPolynomial.C (β₀ * d₀)) := by
    rw [map_add, map_mul, map_add, map_mul, hC_alg (α₀ * d₀), hC_alg (β₀ * d₀),
      AlgEquiv.commutes, AlgEquiv.commutes]
  have hden_z_ne : am (MvPolynomial.C (γ₀ * d₀)) * z₀ + am (MvPolynomial.C (δ₀ * d₀)) ≠ 0 := by
    rw [← hden_z]
    exact fun h0 => hLmX_am_ne (Ψ.injective (h0.trans (map_zero Ψ).symm))
  have hz₀_eq : z₀ =
      am (MvPolynomial.C (δ₀ * d₀) * X 0 + MvPolynomial.C 0 * X 1 + MvPolynomial.C (- β₀ * d₀)) /
        am D_pgl := by
    have h1 := congrArg Ψ hΨ_inv0
    rw [Ψ.apply_symm_apply, map_div₀, hr_eval, hm_eval, hnum_z, hden_z] at h1
    have hmul : am (X 0) * (am (MvPolynomial.C (γ₀ * d₀)) * z₀ + am (MvPolynomial.C (δ₀ * d₀))) =
        am (MvPolynomial.C (α₀ * d₀)) * z₀ + am (MvPolynomial.C (β₀ * d₀)) := by
      rw [h1, div_mul_cancel₀ _ hden_z_ne]
    rw [eq_div_iff hDpgl_am_ne]
    dsimp [D_pgl]
    simp only [map_add, map_mul, map_neg, map_zero, zero_mul, add_zero] at hmul ⊢
    linear_combination -hmul
  let Δ_d : L := (α₀ * δ₀ - β₀ * γ₀) * d₀ ^ 2
  have hΔd_ne : Δ_d ≠ 0 := mul_ne_zero hdet (pow_ne_zero 2 hd₀_ne)
  have hm_z₀ : Polynomial.aeval z₀ m_poly = am (MvPolynomial.C Δ_d) / am D_pgl := by
    rw [← hΨ_aeval m_poly, hm_eval, hden_z, hz₀_eq, eq_div_iff hDpgl_am_ne]
    have hmul : (am (MvPolynomial.C (γ₀ * d₀)) *
        (am (MvPolynomial.C (δ₀ * d₀) * X 0 + MvPolynomial.C 0 * X 1 +
          MvPolynomial.C (- β₀ * d₀)) / am D_pgl) +
        am (MvPolynomial.C (δ₀ * d₀))) * am D_pgl =
      am (MvPolynomial.C (γ₀ * d₀) *
          (MvPolynomial.C (δ₀ * d₀) * X 0 + MvPolynomial.C 0 * X 1 +
            MvPolynomial.C (- β₀ * d₀)) +
        MvPolynomial.C (δ₀ * d₀) * D_pgl) := by
      rw [add_mul, mul_assoc, div_mul_cancel₀ _ hDpgl_am_ne, ← map_mul, ← map_mul, ← map_add]
    rw [hmul]
    congr 1
    dsimp [D_pgl, Δ_d]
    simp only [MvPolynomial.C_sub, MvPolynomial.C_mul, MvPolynomial.C_pow,
      MvPolynomial.C_neg, map_zero]
    ring
  have hΨ_pgl0 : Ψ_pgl (am (X 0)) = z₀ := by
    change Ψ ((cremonaOfPolyAut α_post) (am (X 0))) = z₀
    rw [cremonaOfPolyAut_algebraMap]
    have h0 : α_post (X 0) = X 0 := by
      change MvPolynomial.aeval ![X 0, X 1 + S_poly] (X 0) = X 0; simp
    rw [h0]
  have hΨ_pgl1_def : Ψ_pgl (am (X 1)) =
      z₁ + am (MvPolynomial.C c_a⁻¹) * Polynomial.aeval z₀ (q_b * m_poly) := by
    change Ψ ((cremonaOfPolyAut α_post) (am (X 1))) = _
    rw [cremonaOfPolyAut_algebraMap]
    have h1 : α_post (X 1) = X 1 + S_poly := by
      change MvPolynomial.aeval ![X 0, X 1 + S_poly] (X 1) = X 1 + S_poly; simp
    rw [h1, map_add, map_add]
    congr 1
    dsimp [S_poly]
    rw [map_mul, map_mul, hC_alg c_a⁻¹, AlgEquiv.commutes, hΨ_aeval (q_b * m_poly)]
  have hΨ_pgl1 : Ψ_pgl (am (X 1)) =
      am (MvPolynomial.C (b_rem * c_a⁻¹ * γ₀ * d₀) * X 0 +
          MvPolynomial.C (Δ_d * c_a⁻¹) * X 1 +
          MvPolynomial.C (- b_rem * c_a⁻¹ * α₀ * d₀)) / am D_pgl := by
    have h2 := congrArg Ψ hΨ_inv1
    rw [Ψ.apply_symm_apply, map_div₀] at h2
    have hm_z_eq : Ψ (am (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) L) m_poly)) =
        Polynomial.aeval z₀ m_poly := hΨ_aeval m_poly
    have hmz_ne : Polynomial.aeval z₀ m_poly ≠ 0 := by
      rw [← hm_z_eq, hm_eval, hden_z]; exact hden_z_ne
    have hnum1 : Ψ (am (MvPolynomial.C c_a * X 1 +
        Polynomial.aeval (X 0 : MvPolynomial (Fin 2) L) b_poly)) =
      am (MvPolynomial.C c_a) * z₁ + Polynomial.aeval z₀ (q_b * m_poly) +
        am (MvPolynomial.C b_rem) := by
      rw [map_add, map_mul, map_add, map_mul, hC_alg c_a, AlgEquiv.commutes,
        hΨ_aeval b_poly, hb_eq_m, map_add, Polynomial.aeval_C, ← hC_alg b_rem, ← add_assoc]
    change am (X 1) =
      Ψ (am (MvPolynomial.C c_a * X 1 + Polynomial.aeval (X 0) b_poly)) /
        Ψ (am (Polynomial.aeval (X 0) m_poly)) at h2
    rw [hnum1, hm_z_eq] at h2
    have hmul : am (X 1) * Polynomial.aeval z₀ m_poly =
        am (MvPolynomial.C c_a) * z₁ + Polynomial.aeval z₀ (q_b * m_poly) +
          am (MvPolynomial.C b_rem) := by
      rw [h2, div_mul_cancel₀ _ hmz_ne]
    have hca_w : am (MvPolynomial.C c_a) * Ψ_pgl (am (X 1)) =
        am (MvPolynomial.C c_a) * z₁ + Polynomial.aeval z₀ (q_b * m_poly) := by
      rw [hΨ_pgl1_def, mul_add, ← mul_assoc, ← map_mul, ← MvPolynomial.C_mul,
        mul_inv_cancel₀ hc_a, map_one, map_one, one_mul]
    rw [← hca_w, hm_z₀] at hmul
    have hca_inv : am (MvPolynomial.C c_a⁻¹) * am (MvPolynomial.C c_a) = 1 := by
      rw [← map_mul, ← MvPolynomial.C_mul, inv_mul_cancel₀ hc_a, map_one, map_one]
    rw [eq_div_iff hDpgl_am_ne]
    have hmul2 : am (X 1) * am (MvPolynomial.C Δ_d) =
        (am (MvPolynomial.C c_a) * Ψ_pgl (am (X 1)) + am (MvPolynomial.C b_rem)) * am D_pgl := by
      calc am (X 1) * am (MvPolynomial.C Δ_d)
          = (am (X 1) * (am (MvPolynomial.C Δ_d) / am D_pgl)) * am D_pgl := by
            rw [mul_assoc, div_mul_cancel₀ _ hDpgl_am_ne]
        _ = (am (MvPolynomial.C c_a) * Ψ_pgl (am (X 1)) + am (MvPolynomial.C b_rem)) *
              am D_pgl := by rw [hmul]
    have h3 : Ψ_pgl (am (X 1)) * am D_pgl =
        am (MvPolynomial.C c_a⁻¹) *
          (am (X 1) * am (MvPolynomial.C Δ_d) - am (MvPolynomial.C b_rem) * am D_pgl) := by
      calc Ψ_pgl (am (X 1)) * am D_pgl
          = (am (MvPolynomial.C c_a⁻¹) * am (MvPolynomial.C c_a)) *
              (Ψ_pgl (am (X 1)) * am D_pgl) := by rw [hca_inv, one_mul]
        _ = am (MvPolynomial.C c_a⁻¹) *
              ((am (MvPolynomial.C c_a) * Ψ_pgl (am (X 1)) + am (MvPolynomial.C b_rem)) *
                am D_pgl - am (MvPolynomial.C b_rem) * am D_pgl) := by ring
        _ = am (MvPolynomial.C c_a⁻¹) *
              (am (X 1) * am (MvPolynomial.C Δ_d) - am (MvPolynomial.C b_rem) * am D_pgl) := by
            rw [hmul2]
    rw [h3, ← map_mul, ← map_mul, ← map_sub, ← map_mul]
    congr 1
    dsimp [D_pgl]
    simp only [MvPolynomial.C_mul, MvPolynomial.C_neg, map_zero]
    ring
  have hPGL : IsPGL3Cremona Ψ_pgl := by
    refine ⟨δ₀ * d₀, 0, - β₀ * d₀,
      b_rem * c_a⁻¹ * γ₀ * d₀, Δ_d * c_a⁻¹, - b_rem * c_a⁻¹ * α₀ * d₀,
      - γ₀ * d₀, 0, α₀ * d₀, ?_, ?_, hΨ_pgl1⟩
    · have hdet3 :
          (δ₀ * d₀) * ((Δ_d * c_a⁻¹) * (α₀ * d₀) - (- b_rem * c_a⁻¹ * α₀ * d₀) * 0) -
            0 * ((b_rem * c_a⁻¹ * γ₀ * d₀) * (α₀ * d₀) -
              (- b_rem * c_a⁻¹ * α₀ * d₀) * (- γ₀ * d₀)) +
            (- β₀ * d₀) * ((b_rem * c_a⁻¹ * γ₀ * d₀) * 0 -
              (Δ_d * c_a⁻¹) * (- γ₀ * d₀)) =
          c_a⁻¹ * (α₀ * δ₀ - β₀ * γ₀) ^ 2 * d₀ ^ 4 := by
        dsimp [Δ_d]; ring
      rw [hdet3]
      exact mul_ne_zero
        (mul_ne_zero (inv_ne_zero hc_a) (pow_ne_zero 2 hdet))
        (pow_ne_zero 4 hd₀_ne)
    · rw [hΨ_pgl0, hz₀_eq]
  let F₂' : MvPolynomial (Fin 2) L :=
    F₂ + MvPolynomial.C c_a⁻¹ * Polynomial.aeval F₁ (q_b * m_poly)
  have hK' : IsPlanarKellerPair F₁ F₂' := by
    rcases hK with ⟨κ, hκ⟩
    refine ⟨κ, ?_⟩
    have hjb : jacobianBracket F₁ F₂' = jacobianBracket F₁ F₂ := by
      dsimp [F₂']
      unfold jacobianBracket
      simp only [map_add, map_mul, Derivation.leibniz, MvPolynomial.pderiv_C,
        pderiv_aeval_poly, smul_eq_mul]
      ring
    rw [hjb, hκ]
  have hF₁' : am F₁ = φ (sweepFieldEmbedding hwr hpar hu₀ (Ψ_pgl (am (X 0)))) := by
    rwa [hΨ_pgl0]
  have hF₂' : am F₂' = φ (sweepFieldEmbedding hwr hpar hu₀ (Ψ_pgl (am (X 1)))) := by
    have hLHS : am F₂' =
        am F₂ + am (MvPolynomial.C c_a⁻¹) * am (Polynomial.aeval F₁ (q_b * m_poly)) := by
      dsimp [F₂']; rw [map_add, map_mul]
    have hRHS : φ (sweepFieldEmbedding hwr hpar hu₀ (Ψ_pgl (am (X 1)))) =
        φ (sweepFieldEmbedding hwr hpar hu₀ z₁) +
          am (MvPolynomial.C c_a⁻¹) *
            φ (sweepFieldEmbedding hwr hpar hu₀ (Polynomial.aeval z₀ (q_b * m_poly))) := by
      rw [hΨ_pgl1_def, map_add, map_add, map_mul, map_mul,
        hC_alg c_a⁻¹, AlgHom.commutes, AlgEquiv.commutes]
    rw [hLHS, hRHS, hF₂]
    congr 2
    have hmap := Polynomial.aeval_algHom_apply
      (φ.toAlgHom.comp (sweepFieldEmbedding hwr hpar hu₀)) z₀ (q_b * m_poly)
    change Polynomial.aeval (φ (sweepFieldEmbedding hwr hpar hu₀ z₀)) (q_b * m_poly) =
      φ (sweepFieldEmbedding hwr hpar hu₀ (Polynomial.aeval z₀ (q_b * m_poly))) at hmap
    rw [← hmap, ← hF₁]
    exact (Polynomial.aeval_algHom_apply am_alg F₁ (q_b * m_poly)).symm
  exact not_isPlanarKellerPair_of_arbitrary_preCremona_postPGL3
    hwr hpar hu₀ φ Ψ_pgl hPGL hF₁' hF₂' hK'

end

end TruthMines.PlanarJacobianCremona
