import TruthMines.PlanarJacobianCremona.UniversalTangentialContractionAndMultiplicity

/-!
# Zero-Denominator-Assumption All-Depth `Squarefree numJac` Exclusion and Projective Branch-or-Pole Dichotomy

Building on `UniversalTangentialContractionAndMultiplicity.lean`, this module removes the
`Squarefree M` hypothesis from the arbitrary-depth `Squarefree (numJac M R₁ R₂)` exclusion and
establishes the complete projective branch-or-multiple-pole squared-`numJac` dichotomy across
**100% of `(Φ, Ψ) ∈ Cr₂(K) × Cr₂(K)`**:

1. **Quadratic `numJac` Divisibility of Multiple Poles & Automatic `Squarefree M`
   (`sq_dvd_numJac_of_sq_dvd_denom_of_cremona`,
    `squarefree_denom_of_squarefree_numJac_of_cremona`)**:
   For **every** plane Cremona transformation `Ψ ∈ Cr₂(L)` over an algebraically closed
   characteristic-zero field `L` with reduced primitive inverse `(R₁ / M, R₂ / M)` and **every**
   irreducible `h ∈ L[u₁, u₂]`, `h * h ∣ M` implies **`h * h ∣ numJac M R₁ R₂`** (upgrading
   `dvd_numJac_of_sq_dvd_denom` via projective pole contraction `Step A`). Consequently, over any
   characteristic-zero field `K`, `Squarefree (numJac M R₁ R₂)` **automatically** forces
   `Squarefree M`.

2. **Unconditional All-Depth `Squarefree (numJac M R₁ R₂)` Two-Sided Cremona Master Exclusion
   (`not_isPlanarKellerPair_of_arbitrary_twoSided_cremona_squarefree_numJac`,
    `speyer_canonical_arbitrary_twoSided_cremona_squarefree_numJac_exclusion`)**:
   Over any characteristic-zero field `K`, for **every** non-collinear curve `(p, q, u, v)`,
   **every** arbitrary-depth `Φ ∈ Cr₂(K)`, and **every** arbitrary-depth `Ψ ∈ Cr₂(K)` whose reduced
   primitive inverse `(R₁ / M, R₂ / M)` (`M ≠ 0`) has `Squarefree (numJac M R₁ R₂)` — with **no**
   `Squarefree M`, polynomial-inverse, or stage-depth assumption — `F = Ψ ∘ T ∘ Φ` is **never** a
   planar Keller pair.

3. **Exact Curve Degree Identity (`n_0 ≥ 1`, `n_pq = max (deg p) (deg q)`), Universal `G₀`-Prime
   Congruence, and All-Depth Projective Squared-`numJac` Dichotomy
   (`exact_wronskian_upper_and_npq_degree_laws`, `allDepth_G0_prime_Qgamma_iff_G2`,
    `allDepth_twoSided_cremona_projective_squared_numJac_dichotomy`)**:
   Proves `W₀.natDegree + 2 ≤ 2 * m_uv` (`1 ≤ 2 * m_uv - 1 - W₀.natDegree`) and
   `d - 1 + m_uv - W₀.natDegree = max p.natDegree q.natDegree` across all non-collinear curves,
   derives `π ∣ Q_γ ↔ π ∣ G₂` at every irreducible `π ∣ G₀`, and proves that **every** arbitrary
   two-sided Cremona Keller candidate `(Φ, Ψ) ∈ Cr₂(L) × Cr₂(L)` forces an irreducible repeated
   factor `q * q ∣ numJac M R₁ R₂` arising either from a second-order tangential branch-curve
   contraction (`¬ q ∣ M`) or from a multiple pole (`q * q ∣ M`), illustrated by excluding a
   non-squarefree-denominator, non-squarefree-`numJac` oblique double-pole witness
   `obliqueDoublePoleCremona` (`M = (u₁ + u₂ + 1)²`, `numJac = -(u₁ + u₂ + 1)²`).
-/

set_option autoImplicit false

namespace TruthMines.PlanarJacobianCremona

open MvPolynomial TruthMines.JacobianConjecture

noncomputable section

/-! ### 1. Quadratic `numJac` Divisibility of Multiple Poles and Automatic `Squarefree M` -/

private theorem numJac_swap_right {R : Type*} [CommRing R]
    (M R₁ R₂ : MvPolynomial (Fin 2) R) :
    numJac M R₂ R₁ = - numJac M R₁ R₂ := by
  unfold numJac jacobianBracket
  ring

/-- Over any field `L`, if `h * h ∣ M`, `h ∣ C c₂ * R₁ - C c₁ * R₂`, and `c₁ ≠ 0 ∨ c₂ ≠ 0`, then
`h * h ∣ numJac M R₁ R₂`. -/
theorem sq_dvd_numJac_of_sq_dvd_denom_and_linear_dep
    {L : Type*} [Field L]
    {M R₁ R₂ h : MvPolynomial (Fin 2) L} {c₁ c₂ : L}
    (hsqM : h * h ∣ M)
    (hlin : h ∣ MvPolynomial.C c₂ * R₁ - MvPolynomial.C c₁ * R₂)
    (hc : c₁ ≠ 0 ∨ c₂ ≠ 0) :
    h * h ∣ numJac M R₁ R₂ := by
  have hcore : ∀ {P Q : MvPolynomial (Fin 2) L} {a b : L},
      a ≠ 0 → h ∣ MvPolynomial.C b * P - MvPolynomial.C a * Q → h * h ∣ numJac M P Q := by
    intro P Q a b ha hdvd
    rcases hsqM with ⟨M₀, rfl⟩
    rcases hdvd with ⟨B₀, hB₀⟩
    let μ : L := a⁻¹ * b
    let B : MvPolynomial (Fin 2) L := - (MvPolynomial.C a⁻¹ * B₀)
    have hQ_eq : Q = MvPolynomial.C μ * P + h * B := by
      have hm := congrArg (fun z => MvPolynomial.C a⁻¹ * z) hB₀
      have h1 : MvPolynomial.C a⁻¹ * (MvPolynomial.C a * Q) = Q := by
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul]
      have h2 : MvPolynomial.C a⁻¹ * (MvPolynomial.C b * P) = MvPolynomial.C μ * P := by
        dsimp only [μ]; rw [← mul_assoc, ← map_mul]
      simp only [mul_sub, h1, h2] at hm
      dsimp only [B]
      linear_combination -hm
    rw [hQ_eq]
    refine ⟨M₀ * (h * jacobianBracket P B + B * jacobianBracket h P) -
        P * (2 * M₀ * jacobianBracket h B + h * jacobianBracket M₀ B +
          B * jacobianBracket M₀ h) +
        h * B * jacobianBracket M₀ P, ?_⟩
    unfold numJac jacobianBracket
    simp only [map_add, Derivation.leibniz, pderiv_C, smul_eq_mul]
    ring
  rcases hc with hc₁ | hc₂
  · exact hcore hc₁ hlin
  · have hlin' : h ∣ MvPolynomial.C c₁ * R₂ - MvPolynomial.C c₂ * R₁ := by
      rcases hlin with ⟨B₀, hB₀⟩
      exact ⟨-B₀, by linear_combination -hB₀⟩
    have hswap := hcore hc₂ hlin'
    rw [numJac_swap_right] at hswap
    exact dvd_neg.mp hswap

/-- **Universal Quadratic `numJac` Divisibility of Multiple Poles in `Cr₂(L)`**:
for any plane Cremona map `Ψ ∈ Cr₂(L)` over an algebraically closed characteristic-zero field `L`
with reduced primitive inverse `(R₁ / M, R₂ / M)` (`M ≠ 0`) and any irreducible `h ∈ L[u₁, u₂]`,
`h * h ∣ M` implies `h * h ∣ numJac M R₁ R₂`. -/
theorem sq_dvd_numJac_of_sq_dvd_denom_of_cremona
    {L : Type*} [Field L] [CharZero L] [IsAlgClosed L]
    (Ψ : FractionRing (MvPolynomial (Fin 2) L) ≃ₐ[L] FractionRing (MvPolynomial (Fin 2) L))
    {M R₁ R₂ h : MvPolynomial (Fin 2) L}
    (hM : M ≠ 0)
    (hprim : ∀ d : MvPolynomial (Fin 2) L, d ∣ M → d ∣ R₁ → d ∣ R₂ → IsUnit d)
    (hΨ0 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 0)) =
      algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) R₁ /
        algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) M)
    (hΨ1 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 1)) =
      algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) R₂ /
        algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) M)
    (hh_irr : Irreducible h) (hsqM : h * h ∣ M) :
    h * h ∣ numJac M R₁ R₂ := by
  have hh_M : h ∣ M := dvd_trans (dvd_mul_right h h) hsqM
  have hh_J : h ∣ numJac M R₁ R₂ := dvd_numJac_of_sq_dvd_denom hsqM
  obtain ⟨c₀, c₁, c₂, hne0, hd₁, hd₂, hd₁₂⟩ :=
    cremona_projective_contraction_of_irreducible_dvd_numJac Ψ hM hh_irr hh_J
      (fun ⟨h1, h2, h3⟩ => hh_irr.not_isUnit (hprim h h1 h2 h3)) hΨ0 hΨ1
  have hc₀_zero : c₀ = 0 := by
    by_contra hc₀
    have hh_R₁ : h ∣ R₁ := by
      have h1 : h ∣ MvPolynomial.C c₀ * R₁ := by
        have hrew : MvPolynomial.C c₀ * R₁ =
            MvPolynomial.C c₁ * M - (MvPolynomial.C c₁ * M - MvPolynomial.C c₀ * R₁) := by ring
        rw [hrew]; exact dvd_sub (dvd_mul_of_dvd_right hh_M _) hd₁
      have hrew2 : R₁ = MvPolynomial.C c₀⁻¹ * (MvPolynomial.C c₀ * R₁) := by
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc₀, map_one, one_mul]
      rw [hrew2]; exact dvd_mul_of_dvd_right h1 _
    have hh_R₂ : h ∣ R₂ := by
      have h1 : h ∣ MvPolynomial.C c₀ * R₂ := by
        have hrew : MvPolynomial.C c₀ * R₂ =
            MvPolynomial.C c₂ * M - (MvPolynomial.C c₂ * M - MvPolynomial.C c₀ * R₂) := by ring
        rw [hrew]; exact dvd_sub (dvd_mul_of_dvd_right hh_M _) hd₂
      have hrew2 : R₂ = MvPolynomial.C c₀⁻¹ * (MvPolynomial.C c₀ * R₂) := by
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc₀, map_one, one_mul]
      rw [hrew2]; exact dvd_mul_of_dvd_right h1 _
    exact hh_irr.not_isUnit (hprim h hh_M hh_R₁ hh_R₂)
  have hc₁₂ : c₁ ≠ 0 ∨ c₂ ≠ 0 := by
    rcases hne0 with h0 | h1 | h2
    · exact absurd hc₀_zero h0
    · exact Or.inl h1
    · exact Or.inr h2
  exact sq_dvd_numJac_of_sq_dvd_denom_and_linear_dep hsqM hd₁₂ hc₁₂

/-- **Automatic `Squarefree M` from `Squarefree (numJac M R₁ R₂)` Across `Cr₂(K)`**:
over any characteristic-zero field `K`, if `Ψ ∈ Cr₂(K)` has reduced primitive inverse
`Ψ⁻¹ = (R₁ / M, R₂ / M)` (`M ≠ 0`) with `Squarefree (numJac M R₁ R₂)`, then `Squarefree M` holds
automatically. -/
theorem squarefree_denom_of_squarefree_numJac_of_cremona
    {K : Type*} [Field K] [CharZero K]
    (Ψ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    {M R₁ R₂ : MvPolynomial (Fin 2) K}
    (hM : M ≠ 0)
    (hprim : ∀ d : MvPolynomial (Fin 2) K, d ∣ M → d ∣ R₁ → d ∣ R₂ → IsUnit d)
    (hΨ0 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)) =
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) R₁ /
        algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) M)
    (hΨ1 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1)) =
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) R₂ /
        algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) M)
    (hsqJ : Squarefree (numJac M R₁ R₂)) :
    Squarefree M := by
  intro r hr
  by_contra hr_nu
  let L := AlgebraicClosure K
  let iKL := algebraMap K L
  let amK := algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
  let amL := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
  have hr_ne : r ≠ 0 := by
    rintro rfl
    rw [mul_zero, zero_dvd_iff] at hr
    exact hM hr
  have hrL_ne : MvPolynomial.map iKL r ≠ 0 :=
    fun h0 => hr_ne (MvPolynomial.map_injective iKL iKL.injective (h0.trans (map_zero _).symm))
  have hrL_nu : ¬ IsUnit (MvPolynomial.map iKL r) := by
    intro hu
    rw [MvPolynomial.isUnit_iff_eq_C_of_isReduced] at hu
    rcases hu with ⟨_, _, hc_eq⟩
    have hr_C : r = MvPolynomial.C (MvPolynomial.constantCoeff r) := by
      apply MvPolynomial.map_injective iKL iKL.injective
      rw [hc_eq, MvPolynomial.map_C]
      have hc0 := congrArg MvPolynomial.constantCoeff hc_eq
      rw [MvPolynomial.constantCoeff_map, MvPolynomial.constantCoeff_C] at hc0
      rw [← hc0]
    exact hr_nu (hr_C ▸ (Ne.isUnit (fun h0 => hr_ne (by rw [hr_C, h0, map_zero]))).map MvPolynomial.C)
  obtain ⟨h, hh_irr, hh_r⟩ := WfDvdMonoid.exists_irreducible_factor hrL_nu hrL_ne
  have hsqML : h * h ∣ MvPolynomial.map iKL M := by
    have hr_map : MvPolynomial.map iKL r * MvPolynomial.map iKL r ∣ MvPolynomial.map iKL M := by
      rw [← map_mul]; exact map_dvd (MvPolynomial.map iKL) hr
    exact dvd_trans (mul_dvd_mul hh_r hh_r) hr_map
  let ΨL := baseChangeCremona iKL Ψ
  have hML : MvPolynomial.map iKL M ≠ 0 :=
    fun h0 => hM (MvPolynomial.map_injective iKL iKL.injective (h0.trans (map_zero _).symm))
  have hprimL := isPrimTriple_mvPoly_map iKL hM hprim
  have hΨL : ∀ (j : Fin 2) (R : MvPolynomial (Fin 2) K),
      Ψ.symm (amK (X j)) = amK R / amK M →
        ΨL.symm (amL (X j)) = amL (MvPolynomial.map iKL R) / amL (MvPolynomial.map iKL M) := by
    intro j R hR
    have h1 : amL (X j) = baseChangeFracHom iKL (amK (X j)) := by
      rw [baseChangeFracHom_algebraMap, MvPolynomial.map_X]
    rw [h1, baseChangeCremona_symm_fracHom, hR, map_div₀,
      baseChangeFracHom_algebraMap, baseChangeFracHom_algebraMap]
  have hh_sqJ := sq_dvd_numJac_of_sq_dvd_denom_of_cremona ΨL hML hprimL
    (hΨL 0 R₁ hΨ0) (hΨL 1 R₂ hΨ1) hh_irr hsqML
  have hsqJL : Squarefree (numJac (MvPolynomial.map iKL M)
      (MvPolynomial.map iKL R₁) (MvPolynomial.map iKL R₂)) := by
    rw [numJac_map_ringHom]
    exact squarefree_mvPoly_map_of_squarefree_charZero iKL hsqJ
  exact hh_irr.not_isUnit (hsqJL h hh_sqJ)

/-! ### 2. Zero-Denominator-Assumption All-Depth `Squarefree numJac` Master Exclusions -/

/-- **Unconditional All-Depth `Squarefree (numJac M R₁ R₂)` Two-Sided Plane Cremona Exclusion**:
over any characteristic-zero field `K`, for **every** non-collinear curve `(p, q, u, v)`, **every**
arbitrary-depth pre-Cremona transformation `Φ ∈ Cr₂(K)`, and **every** arbitrary-depth post-Cremona
transformation `Ψ ∈ Cr₂(K)` whose reduced primitive inverse `(R₁ / M, R₂ / M)` (`M ≠ 0`) satisfies
`Squarefree (numJac M R₁ R₂)` — with **no** `Squarefree M`, polynomial-inverse, or generator-depth
restriction — `F = Ψ ∘ T ∘ Φ` is **never** a planar Keller pair. -/
theorem not_isPlanarKellerPair_of_arbitrary_twoSided_cremona_squarefree_numJac
    {K : Type*} [Field K] [CharZero K]
    {p q u v : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0)
    (φ Ψ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    {M R₁ R₂ F₁ F₂ : MvPolynomial (Fin 2) K}
    (hM : M ≠ 0) (hsqJ : Squarefree (numJac M R₁ R₂))
    (hprim : ∀ d : MvPolynomial (Fin 2) K, d ∣ M → d ∣ R₁ → d ∣ R₂ → IsUnit d)
    (hΨ0 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)) =
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) R₁ /
        algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) M)
    (hΨ1 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1)) =
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) R₂ /
        algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) M)
    (hF₁ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₁ =
      φ (sweepFieldEmbedding hwr hpar hu
        (Ψ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)))))
    (hF₂ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₂ =
      φ (sweepFieldEmbedding hwr hpar hu
        (Ψ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1))))) :
    ¬ IsPlanarKellerPair F₁ F₂ :=
  not_isPlanarKellerPair_of_allDepth_squarefree_denom_and_numJac
    hwr hpar hu φ Ψ hM
    (squarefree_denom_of_squarefree_numJac_of_cremona Ψ hM hprim hΨ0 hΨ1 hsqJ)
    hsqJ hprim hΨ0 hΨ1 hF₁ hF₂

/-- **Speyer Canonical Sweep (`(u, v) = (p', q')`) All-Depth `Squarefree numJac` Exclusion** across
100% of `(Φ, Ψ) ∈ Cr₂(K) × Cr₂(K)` with `Squarefree (numJac M R₁ R₂)`. -/
theorem speyer_canonical_arbitrary_twoSided_cremona_squarefree_numJac_exclusion
    {K : Type*} [Field K] [CharZero K]
    {p q : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (φ Ψ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    {M R₁ R₂ F₁ F₂ : MvPolynomial (Fin 2) K}
    (hM : M ≠ 0) (hsqJ : Squarefree (numJac M R₁ R₂))
    (hprim : ∀ d : MvPolynomial (Fin 2) K, d ∣ M → d ∣ R₁ → d ∣ R₂ → IsUnit d)
    (hΨ0 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)) =
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) R₁ /
        algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) M)
    (hΨ1 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1)) =
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) R₂ /
        algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) M)
    (hF₁ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₁ =
      φ (sweepFieldEmbedding hwr (mul_comm p.derivative q.derivative)
        (fun h0 => hwr (by simp [h0]))
        (Ψ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)))))
    (hF₂ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₂ =
      φ (sweepFieldEmbedding hwr (mul_comm p.derivative q.derivative)
        (fun h0 => hwr (by simp [h0]))
        (Ψ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1))))) :
    ¬ IsPlanarKellerPair F₁ F₂ :=
  not_isPlanarKellerPair_of_arbitrary_twoSided_cremona_squarefree_numJac
    hwr (mul_comm _ _) (fun h0 => hwr (by simp [h0])) φ Ψ hM hsqJ hprim hΨ0 hΨ1 hF₁ hF₂

/-! ### 3. Exact Curve Degree Identity, `G₀`-Prime Congruence, and Projective Squared-`numJac` Dichotomy -/

private theorem coeff_mul_at_bound_sum {K : Type*} [CommRing K]
    {f₁ f₂ : Polynomial K} {n₁ n₂ : ℕ}
    (hf₁ : f₁.natDegree ≤ n₁) (hf₂ : f₂.natDegree ≤ n₂) :
    (f₁ * f₂).coeff (n₁ + n₂) = f₁.coeff n₁ * f₂.coeff n₂ := by
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (n₁, n₂)]
  · intro x hx hne
    have hsum : x.1 + x.2 = n₁ + n₂ := Finset.mem_antidiagonal.mp hx
    have hlt : n₁ < x.1 ∨ n₂ < x.2 := by cases x; simp at hsum hne ⊢; omega
    rcases hlt with h1 | h2
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hf₁ h1), zero_mul]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hf₂ h2), mul_zero]
  · intro hnot
    exfalso; apply hnot; exact Finset.mem_antidiagonal.mpr rfl

/-- **Universal Exact Wronskian Upper Bound and `n_pq` Degree/Leading-Coefficient Law**:
for every non-collinear primitive sweep `(p, q, u₀, v₀)` in characteristic zero:
1. `W₀.natDegree + 2 ≤ 2 * m_uv` (so `1 ≤ n_0 = 2 * m_uv - 1 - W₀.natDegree`),
2. `n_pq = d - 1 + m_uv - W₀.natDegree = max p.natDegree q.natDegree`, and
3. `(p.coeff n_pq, q.coeff n_pq) = (c_lead * u₀.coeff m_uv, c_lead * v₀.coeff m_uv)` for a
   nonzero scalar `c_lead ∈ Kˣ`. -/
theorem exact_wronskian_upper_and_npq_degree_laws
    {K : Type*} [Field K] [CharZero K]
    {p q u₀ v₀ au bv : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v₀ = q.derivative * u₀)
    (hu₀ : u₀ ≠ 0) (hbez : au * u₀ + bv * v₀ = 1) :
    let d := (v₀ * p - u₀ * q).natDegree
    let m_uv := max u₀.natDegree v₀.natDegree
    let W₀ := u₀ * v₀.derivative - v₀ * u₀.derivative
    let n_pq := d - 1 + m_uv - W₀.natDegree
    1 ≤ 2 * m_uv - 1 - W₀.natDegree ∧
    n_pq = max p.natDegree q.natDegree ∧
    ∃ c_lead : K, c_lead ≠ 0 ∧
      p.coeff n_pq = c_lead * u₀.coeff m_uv ∧
      q.coeff n_pq = c_lead * v₀.coeff m_uv := by
  intro d m_uv W₀ n_pq
  obtain ⟨⟨hm_pos, hm_le⟩, hW₀_add2, ⟨_, hW₀_hi⟩, _, _⟩ :=
    exact_velocity_wronskian_degree_laws hwr hpar hu₀ hbez
  have hW₀_ne : W₀ ≠ 0 := velocity_wronskian_ne_zero hwr hpar hu₀
  have hp'_ne : p.derivative ≠ 0 := fun h0 => hwr (by rw [h0]; simp)
  have hq'_ne : q.derivative ≠ 0 := fun h0 => hwr (by rw [h0]; simp)
  have hv₀_ne : v₀ ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hpar; exact mul_ne_zero hq'_ne hu₀ hpar.symm
  obtain ⟨hg_ne, _⟩ := natDegree_sub_mul_gt_max_of_wronskian hwr hpar hu₀
  have hu_le : u₀.natDegree ≤ m_uv := le_max_left _ _
  have hv_le : v₀.natDegree ≤ m_uv := le_max_right _ _
  have hu'_le : u₀.derivative.natDegree ≤ m_uv - 1 :=
    le_trans (Polynomial.natDegree_derivative_le u₀) (by omega)
  have hv'_le : v₀.derivative.natDegree ≤ m_uv - 1 :=
    le_trans (Polynomial.natDegree_derivative_le v₀) (by omega)
  have hW₀_top0 : W₀.coeff (2 * m_uv - 1) = 0 := by
    have hsplit : 2 * m_uv - 1 = m_uv + (m_uv - 1) := by omega
    dsimp only [W₀]
    rw [hsplit, Polynomial.coeff_sub,
      coeff_mul_at_bound_sum hu_le hv'_le, coeff_mul_at_bound_sum hv_le hu'_le,
      Polynomial.coeff_derivative, Polynomial.coeff_derivative,
      show m_uv - 1 + 1 = m_uv by omega]
    ring
  have hW₀_ne_top : W₀.natDegree ≠ 2 * m_uv - 1 := by
    intro heq
    have hlc : W₀.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hW₀_ne
    rw [Polynomial.leadingCoeff, heq] at hlc
    exact hlc hW₀_top0
  have hn0_pos : 1 ≤ 2 * m_uv - 1 - W₀.natDegree := by
    dsimp only [W₀, m_uv] at hW₀_hi hm_pos hW₀_ne_top ⊢; omega
  have hcop_uv : IsCoprime u₀ v₀ := ⟨au, bv, hbez⟩
  have hu_dvd_p' : u₀ ∣ p.derivative :=
    hcop_uv.dvd_of_dvd_mul_right (hpar ▸ dvd_mul_left u₀ q.derivative)
  rcases hu_dvd_p' with ⟨h, hp'_fac⟩
  have hh_ne : h ≠ 0 := right_ne_zero_of_mul (hp'_fac ▸ hp'_ne)
  have hq'_fac : q.derivative = v₀ * h := by
    apply mul_right_cancel₀ hu₀
    calc q.derivative * u₀ = p.derivative * v₀ := hpar.symm
      _ = (u₀ * h) * v₀ := by rw [hp'_fac]
      _ = (v₀ * h) * u₀ := by ring
  have hp_deg : p.natDegree = u₀.natDegree + h.natDegree + 1 := by
    obtain ⟨_, hp'_deg, _⟩ := natDegree_and_leadingCoeff_derivative_of_ne_zero hp'_ne
    rw [hp'_fac, Polynomial.natDegree_mul hu₀ hh_ne] at hp'_deg; omega
  have hq_deg : q.natDegree = v₀.natDegree + h.natDegree + 1 := by
    obtain ⟨_, hq'_deg, _⟩ := natDegree_and_leadingCoeff_derivative_of_ne_zero hq'_ne
    rw [hq'_fac, Polynomial.natDegree_mul hv₀_ne hh_ne] at hq'_deg; omega
  let N := m_uv + h.natDegree + 1
  have hmax_pq : max p.natDegree q.natDegree = N := by
    dsimp only [N, m_uv]; omega
  let g := v₀ * p - u₀ * q
  have hg'_deg : g.derivative.natDegree ≤ d - 1 :=
    Polynomial.natDegree_derivative_le g
  have hg'_eq : g.derivative = v₀.derivative * p - u₀.derivative * q := by
    dsimp only [g]
    rw [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_mul]
    linear_combination hpar
  have hdm_ne : ((d : K) - (m_uv : K)) ≠ 0 := by
    have hlt : m_uv < d := by omega
    intro h0
    have heqK : (d : K) = (m_uv : K) := sub_eq_zero.mp h0
    exact (ne_of_gt hlt) (Nat.cast_injective heqK)
  have hg_lc : g.coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg_ne
  have hN_eq : n_pq = N := by
    have hbranch : ∀ (r s : Polynomial K),
        r.natDegree = m_uv → s ≠ 0 → s.natDegree = N →
        W₀ * s = r * g.derivative - r.derivative * g → n_pq = N := by
      intro r s hr_deg hs_ne hs_deg hWs
      have hr_lc : r.coeff m_uv ≠ 0 := by
        rw [← hr_deg]; exact Polynomial.leadingCoeff_ne_zero.mpr
          (fun h0 => by rw [h0, Polynomial.natDegree_zero] at hr_deg; omega)
      have hr'_le : r.derivative.natDegree ≤ m_uv - 1 :=
        le_trans (Polynomial.natDegree_derivative_le r) (by omega)
      have htop_ne : (r * g.derivative - r.derivative * g).coeff (m_uv + (d - 1)) ≠ 0 := by
        have h1 := coeff_mul_at_bound_sum (le_of_eq hr_deg) hg'_deg
        have h2 := coeff_mul_at_bound_sum hr'_le (le_rfl : g.natDegree ≤ d)
        have hsum_eq : (m_uv - 1) + d = m_uv + (d - 1) := by omega
        rw [hsum_eq] at h2
        rw [Polynomial.coeff_sub, h1, h2, Polynomial.coeff_derivative,
          Polynomial.coeff_derivative, show d - 1 + 1 = d by omega,
          show m_uv - 1 + 1 = m_uv by omega]
        have hfac : r.coeff m_uv * (g.coeff d * ((d - 1 : ℕ) + 1 : K)) -
            r.coeff m_uv * ((m_uv - 1 : ℕ) + 1 : K) * g.coeff d =
            ((d : K) - (m_uv : K)) * r.coeff m_uv * g.coeff d := by
          have hd_cast : ((d - 1 : ℕ) + 1 : K) = (d : K) := by
            exact_mod_cast (show d - 1 + 1 = d by omega)
          have hm_cast : ((m_uv - 1 : ℕ) + 1 : K) = (m_uv : K) := by
            exact_mod_cast (show m_uv - 1 + 1 = m_uv by omega)
          rw [hd_cast, hm_cast]; ring
        rw [hfac]
        exact mul_ne_zero (mul_ne_zero hdm_ne hr_lc) hg_lc
      have hrhs_le : (r * g.derivative - r.derivative * g).natDegree ≤ m_uv + (d - 1) := by
        refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
        · refine le_trans Polynomial.natDegree_mul_le ?_; omega
        · refine le_trans Polynomial.natDegree_mul_le ?_; have := hr'_le; change _ + d ≤ _; omega
      have hrhs_ge : m_uv + (d - 1) ≤ (r * g.derivative - r.derivative * g).natDegree :=
        Polynomial.le_natDegree_of_ne_zero htop_ne
      have hlhs_deg : (W₀ * s).natDegree = W₀.natDegree + N := by
        rw [Polynomial.natDegree_mul hW₀_ne hs_ne, hs_deg]
      have hdeg_eq : W₀.natDegree + N = m_uv + (d - 1) := by
        rw [← hlhs_deg, hWs]; omega
      dsimp only [n_pq]; omega
    rcases max_choice u₀.natDegree v₀.natDegree with hu_max | hv_max
    · have hp_ne : p ≠ 0 := fun h0 => hp'_ne (by rw [h0, Polynomial.derivative_zero])
      have hWp : W₀ * p = u₀ * g.derivative - u₀.derivative * g := by
        dsimp only [W₀, g]; rw [hg'_eq]; ring
      exact hbranch u₀ p hu_max.symm hp_ne (by dsimp [N, m_uv] at hu_max ⊢; omega) hWp
    · have hq_ne : q ≠ 0 := fun h0 => hq'_ne (by rw [h0, Polynomial.derivative_zero])
      have hWq : W₀ * q = v₀ * g.derivative - v₀.derivative * g := by
        dsimp only [W₀, g]; rw [hg'_eq]; ring
      exact hbranch v₀ q hv_max.symm hq_ne (by dsimp [N, m_uv] at hv_max ⊢; omega) hWq
  have hN_cast_ne : ((N : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by dsimp [N]; omega)
  let c_lead : K := ((N : ℕ) : K)⁻¹ * h.leadingCoeff
  have hc_lead_ne : c_lead ≠ 0 :=
    mul_ne_zero (inv_ne_zero hN_cast_ne) (Polynomial.leadingCoeff_ne_zero.mpr hh_ne)
  have hp_coeff : p.coeff N = c_lead * u₀.coeff m_uv := by
    have h1 := congrArg (fun f => f.coeff (m_uv + h.natDegree)) hp'_fac
    rw [Polynomial.coeff_derivative, coeff_mul_at_bound_sum hu_le le_rfl] at h1
    change p.coeff N * (((m_uv + h.natDegree : ℕ) + 1 : K)) = u₀.coeff m_uv * h.leadingCoeff at h1
    have hcast : (((m_uv + h.natDegree : ℕ) + 1 : K)) = ((N : ℕ) : K) := by
      exact_mod_cast (rfl : m_uv + h.natDegree + 1 = N)
    rw [hcast] at h1
    dsimp only [c_lead]
    apply mul_right_cancel₀ hN_cast_ne
    calc p.coeff N * (N : K) = u₀.coeff m_uv * h.leadingCoeff := h1
      _ = ((N : K)⁻¹ * h.leadingCoeff * u₀.coeff m_uv) * (N : K) := by
          field_simp [hN_cast_ne]
  have hq_coeff : q.coeff N = c_lead * v₀.coeff m_uv := by
    have h1 := congrArg (fun f => f.coeff (m_uv + h.natDegree)) hq'_fac
    rw [Polynomial.coeff_derivative, coeff_mul_at_bound_sum hv_le le_rfl] at h1
    change q.coeff N * (((m_uv + h.natDegree : ℕ) + 1 : K)) = v₀.coeff m_uv * h.leadingCoeff at h1
    have hcast : (((m_uv + h.natDegree : ℕ) + 1 : K)) = ((N : ℕ) : K) := by
      exact_mod_cast (rfl : m_uv + h.natDegree + 1 = N)
    rw [hcast] at h1
    dsimp only [c_lead]
    apply mul_right_cancel₀ hN_cast_ne
    calc q.coeff N * (N : K) = v₀.coeff m_uv * h.leadingCoeff := h1
      _ = ((N : K)⁻¹ * h.leadingCoeff * v₀.coeff m_uv) * (N : K) := by
          field_simp [hN_cast_ne]
  exact ⟨hn0_pos, hN_eq.trans hmax_pq.symm, c_lead, hc_lead_ne,
    hN_eq ▸ hp_coeff, hN_eq ▸ hq_coeff⟩

/-- **Universal `G₀`-Prime Congruence Across `Cr₂(L) × Cr₂(L)`**:
for every non-collinear primitive sweep and every irreducible divisor `π ∣ G₀` (`IsRelPrime G₀ W₁`),
there exists `c_lead ∈ Lˣ` such that
`π ∣ Q_γ - C c_lead * W₁ ^ (d - 1 - W₀.natDegree) * G₂`; in particular `π ∣ Q_γ ↔ π ∣ G₂`. -/
theorem allDepth_G0_prime_Qgamma_iff_G2
    {L : Type*} [Field L] [CharZero L]
    {p q u₀ v₀ au bv : Polynomial L}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v₀ = q.derivative * u₀)
    (hu₀ : u₀ ≠ 0) (hbez : au * u₀ + bv * v₀ = 1)
    {G₀ W₁ G₂ Q_γ R₁_F R₂_F π : MvPolynomial (Fin 2) L}
    (hrel_GW : IsRelPrime G₀ W₁)
    (hcram_p :
      let d := (v₀ * p - u₀ * q).natDegree
      let m_uv := max u₀.natDegree v₀.natDegree
      let W₀ := u₀ * v₀.derivative - v₀ * u₀.derivative
      bivHomog m_uv u₀ G₀ W₁ * Q_γ =
        G₂ * bivHomog (d - 1 + m_uv - W₀.natDegree) p G₀ W₁ -
          G₀ ^ (2 * m_uv - 1 - W₀.natDegree) * R₁_F)
    (hcram_q :
      let d := (v₀ * p - u₀ * q).natDegree
      let m_uv := max u₀.natDegree v₀.natDegree
      let W₀ := u₀ * v₀.derivative - v₀ * u₀.derivative
      bivHomog m_uv v₀ G₀ W₁ * Q_γ =
        G₂ * bivHomog (d - 1 + m_uv - W₀.natDegree) q G₀ W₁ -
          G₀ ^ (2 * m_uv - 1 - W₀.natDegree) * R₂_F)
    (hπ_irr : Irreducible π) (hπ_G₀ : π ∣ G₀) :
    (∃ c_lead : L, c_lead ≠ 0 ∧
      π ∣ Q_γ - MvPolynomial.C c_lead *
        W₁ ^ ((v₀ * p - u₀ * q).natDegree - 1 -
          (u₀ * v₀.derivative - v₀ * u₀.derivative).natDegree) * G₂) ∧
    (π ∣ Q_γ ↔ π ∣ G₂) := by
  let d := (v₀ * p - u₀ * q).natDegree
  let m_uv := max u₀.natDegree v₀.natDegree
  let W₀ := u₀ * v₀.derivative - v₀ * u₀.derivative
  let n_pq := d - 1 + m_uv - W₀.natDegree
  let n_0 := 2 * m_uv - 1 - W₀.natDegree
  let k₀ := d - 1 - W₀.natDegree
  obtain ⟨⟨hm_pos, _⟩, hW₀_add2, _, _, _⟩ :=
    exact_velocity_wronskian_degree_laws hwr hpar hu₀ hbez
  obtain ⟨hn0_pos, _, c_lead, hc_lead_ne, hp_c, hq_c⟩ :=
    exact_wronskian_upper_and_npq_degree_laws hwr hpar hu₀ hbez
  have hn_pq_split : n_pq = m_uv + k₀ := by
    dsimp only [n_pq, k₀, d, m_uv, W₀]
    have h1 := hW₀_add2
    omega
  have hnπ_W₁ : ¬ (π ∣ W₁) := fun h => hπ_irr.not_isUnit (hrel_GW hπ_G₀ h)
  have hπ_G0n0 : π ∣ G₀ ^ n_0 :=
    dvd_trans hπ_G₀ (dvd_pow_self G₀ (Nat.ne_of_gt hn0_pos))
  have hcore : ∀ (r s : Polynomial L),
      r.coeff m_uv ≠ 0 → s.coeff n_pq = c_lead * r.coeff m_uv →
      ∀ (R_F : MvPolynomial (Fin 2) L),
        bivHomog m_uv r G₀ W₁ * Q_γ = G₂ * bivHomog n_pq s G₀ W₁ - G₀ ^ n_0 * R_F →
        π ∣ Q_γ - MvPolynomial.C c_lead * W₁ ^ k₀ * G₂ := by
    intro r s hr_c hs_c R_F hcram
    have hm1 : π ∣ bivHomog m_uv r G₀ W₁ - MvPolynomial.C (r.coeff m_uv) * W₁ ^ m_uv :=
      dvd_trans hπ_G₀ (bivHomog_mod_first_arg m_uv r G₀ W₁)
    have hm2 : π ∣ bivHomog n_pq s G₀ W₁ - MvPolynomial.C (s.coeff n_pq) * W₁ ^ n_pq :=
      dvd_trans hπ_G₀ (bivHomog_mod_first_arg n_pq s G₀ W₁)
    have hdiff : π ∣ MvPolynomial.C (r.coeff m_uv) * W₁ ^ m_uv *
        (Q_γ - MvPolynomial.C c_lead * W₁ ^ k₀ * G₂) := by
      have hpow_split : W₁ ^ n_pq = W₁ ^ m_uv * W₁ ^ k₀ := by rw [hn_pq_split, pow_add]
      have hrew : MvPolynomial.C (r.coeff m_uv) * W₁ ^ m_uv *
          (Q_γ - MvPolynomial.C c_lead * W₁ ^ k₀ * G₂) =
        G₂ * (bivHomog n_pq s G₀ W₁ - MvPolynomial.C (s.coeff n_pq) * W₁ ^ n_pq) -
          (bivHomog m_uv r G₀ W₁ - MvPolynomial.C (r.coeff m_uv) * W₁ ^ m_uv) * Q_γ -
          G₀ ^ n_0 * R_F := by
        rw [hs_c, hpow_split, map_mul]
        linear_combination hcram
      rw [hrew]
      exact dvd_sub (dvd_sub (dvd_mul_of_dvd_right hm2 G₂) (dvd_mul_of_dvd_left hm1 Q_γ))
        (dvd_mul_of_dvd_left hπ_G0n0 R_F)
    have h1 : π ∣ W₁ ^ m_uv * (Q_γ - MvPolynomial.C c_lead * W₁ ^ k₀ * G₂) := by
      rw [mul_assoc] at hdiff
      exact (hπ_irr.prime.dvd_or_dvd hdiff).resolve_left
        (fun hC => hπ_irr.not_isUnit (isUnit_of_dvd_unit hC ((Ne.isUnit hr_c).map MvPolynomial.C)))
    exact (hπ_irr.prime.dvd_or_dvd h1).resolve_left
      (fun hW => hnπ_W₁ (hπ_irr.prime.dvd_of_dvd_pow hW))
  have hcong : π ∣ Q_γ - MvPolynomial.C c_lead * W₁ ^ k₀ * G₂ := by
    rcases max_choice u₀.natDegree v₀.natDegree with hu_max | hv_max
    · have hu_c : u₀.coeff m_uv ≠ 0 := by
        change u₀.coeff (max u₀.natDegree v₀.natDegree) ≠ 0
        rw [hu_max]
        exact Polynomial.leadingCoeff_ne_zero.mpr hu₀
      exact hcore u₀ p hu_c hp_c R₁_F hcram_p
    · have hv₀_ne : v₀ ≠ 0 := fun h0 => by
        have hp_pos := hm_pos
        rw [hv_max, h0, Polynomial.natDegree_zero] at hp_pos; omega
      have hv_c : v₀.coeff m_uv ≠ 0 := by
        change v₀.coeff (max u₀.natDegree v₀.natDegree) ≠ 0
        rw [hv_max]
        exact Polynomial.leadingCoeff_ne_zero.mpr hv₀_ne
      exact hcore v₀ q hv_c hq_c R₂_F hcram_q
  refine ⟨⟨c_lead, hc_lead_ne, hcong⟩, ?_⟩
  constructor
  · intro hπ_Q
    have hprod : π ∣ MvPolynomial.C c_lead * W₁ ^ k₀ * G₂ := by
      have hrew : MvPolynomial.C c_lead * W₁ ^ k₀ * G₂ =
          Q_γ - (Q_γ - MvPolynomial.C c_lead * W₁ ^ k₀ * G₂) := by ring
      rw [hrew]; exact dvd_sub hπ_Q hcong
    have hWG : π ∣ W₁ ^ k₀ * G₂ := by
      rw [mul_assoc] at hprod
      exact (hπ_irr.prime.dvd_or_dvd hprod).resolve_left
        (fun hC => hπ_irr.not_isUnit (isUnit_of_dvd_unit hC ((Ne.isUnit hc_lead_ne).map MvPolynomial.C)))
    exact (hπ_irr.prime.dvd_or_dvd hWG).resolve_left
      (fun hW => hnπ_W₁ (hπ_irr.prime.dvd_of_dvd_pow hW))
  · intro hπ_G2
    have hrew : Q_γ = (Q_γ - MvPolynomial.C c_lead * W₁ ^ k₀ * G₂) +
        MvPolynomial.C c_lead * W₁ ^ k₀ * G₂ := by ring
    rw [hrew]
    exact dvd_add hcong (dvd_mul_of_dvd_right hπ_G2 _)

/-- **All-Depth Projective Squared-`numJac` Dichotomy Across `Cr₂(L) × Cr₂(L)`**:
for **every** non-collinear primitive sweep `(p, q, u₀, v₀)` over an algebraically closed
characteristic-zero field `L` and **every** arbitrary-depth two-sided plane Cremona pair
`(φ, Ψ) ∈ Cr₂(L) × Cr₂(L)` with reduced primitive inverse `(R₁ / M, R₂ / M)` (`M ≠ 0`), if
`(F₁, F₂)` is a planar Keller pair then `numJac M R₁ R₂` is **never** squarefree; specifically, at
least one of the following three projective contractions occurs:
1. **Finite Second-Order Tangential Branch Contraction**: an irreducible `f ∣ numJac M R₁ R₂`
   (`¬ f ∣ M`) and `w₀ ∈ L` satisfy `f ∣ R₁ - C (p(w₀)) * M`, `f ∣ R₂ - C (q(w₀)) * M`,
   `f * f ∣ C (v₀(w₀)) * (R₁ - C (p(w₀)) * M) - C (u₀(w₀)) * (R₂ - C (q(w₀)) * M)`, and
   `f * f ∣ numJac M R₁ R₂`;
2. **Asymptotic Branch Multiple-Pole Contraction**: an irreducible `h` satisfies `h * h ∣ M`,
   `h * h ∣ numJac M R₁ R₂`, and `h ∣ C (v₀.coeff m_uv) * R₁ - C (u₀.coeff m_uv) * R₂`;
3. **High-Wronskian (`m_uv ≤ deg W₀`, `2 ≤ d - m_uv`) Multiple-Pole Contraction**:
   `m_uv ≤ W₀.natDegree` and an irreducible `h` satisfies `h ^ (d - m_uv) ∣ M`, `h * h ∣ M`, and
   `h * h ∣ numJac M R₁ R₂`. -/
theorem allDepth_twoSided_cremona_projective_squared_numJac_dichotomy
    {L : Type*} [Field L] [CharZero L] [IsAlgClosed L]
    {p q u₀ v₀ au bv : Polynomial L}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v₀ = q.derivative * u₀) (hu₀ : u₀ ≠ 0)
    (hbez : au * u₀ + bv * v₀ = 1)
    (φ Ψ : FractionRing (MvPolynomial (Fin 2) L) ≃ₐ[L] FractionRing (MvPolynomial (Fin 2) L))
    {M R₁ R₂ F₁ F₂ : MvPolynomial (Fin 2) L}
    (hM : M ≠ 0)
    (hprim : ∀ d : MvPolynomial (Fin 2) L, d ∣ M → d ∣ R₁ → d ∣ R₂ → IsUnit d)
    (hΨ0 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 0)) =
      algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) R₁ /
        algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) M)
    (hΨ1 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 1)) =
      algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) R₂ /
        algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) M)
    (hF₁ : algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) F₁ =
      φ (sweepFieldEmbedding hwr hpar hu₀
        (Ψ (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 0)))))
    (hF₂ : algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) F₂ =
      φ (sweepFieldEmbedding hwr hpar hu₀
        (Ψ (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 1)))))
    (hK : IsPlanarKellerPair F₁ F₂) :
    let d := (v₀ * p - u₀ * q).natDegree
    let m_uv := max u₀.natDegree v₀.natDegree
    let W₀ := u₀ * v₀.derivative - v₀ * u₀.derivative
    (∃ (f : MvPolynomial (Fin 2) L) (w₀ : L),
      Irreducible f ∧ ¬ (f ∣ M) ∧
      f ∣ R₁ - MvPolynomial.C (p.eval w₀) * M ∧
      f ∣ R₂ - MvPolynomial.C (q.eval w₀) * M ∧
      f * f ∣ MvPolynomial.C (v₀.eval w₀) * (R₁ - MvPolynomial.C (p.eval w₀) * M) -
        MvPolynomial.C (u₀.eval w₀) * (R₂ - MvPolynomial.C (q.eval w₀) * M) ∧
      f * f ∣ numJac M R₁ R₂) ∨
    (∃ h : MvPolynomial (Fin 2) L,
      Irreducible h ∧ h * h ∣ M ∧ h * h ∣ numJac M R₁ R₂ ∧
      h ∣ MvPolynomial.C (v₀.coeff m_uv) * R₁ - MvPolynomial.C (u₀.coeff m_uv) * R₂) ∨
    (m_uv ≤ W₀.natDegree ∧
      ∃ h : MvPolynomial (Fin 2) L,
        Irreducible h ∧ h ^ (d - m_uv) ∣ M ∧ h * h ∣ M ∧ h * h ∣ numJac M R₁ R₂) := by
  intro d m_uv W₀
  let am := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
  obtain ⟨W₁, G₀, hG₀, hrel_WG, hφ_w⟩ := exists_relPrime_div_rep (φ (am (X 1)))
  have hrel_GW : IsRelPrime G₀ W₁ := hrel_WG.symm
  obtain ⟨⟨hm_pos, hm_le⟩, hW₀_add2, ⟨hW₀_lo, _⟩, _, _⟩ :=
    exact_velocity_wronskian_degree_laws hwr hpar hu₀ hbez
  obtain ⟨G₂, Q₂, Q_γ, ⟨hMF_G₂, _⟩, ⟨hstar1, _⟩, _, hQ₂_pull, _, hQ₂_GJ,
      ⟨hQ₂_W, hQγ_ne, _, _⟩, ⟨hcram_p, hcram_q⟩⟩ :=
    universal_reduced_sweepEliminant_cramer_bezout
      hwr hpar hu₀ hbez φ Ψ hM hΨ0 hΨ1 hF₁ hF₂ hK hG₀ hrel_GW hφ_w
  have hW₀_ne : W₀ ≠ 0 := velocity_wronskian_ne_zero hwr hpar hu₀
  have hpull_γ := reducedEliminant_Qgamma_pullback_eq φ hW₀_ne hW₀_lo hG₀ hφ_w hQ₂_W hQ₂_pull
  by_cases hex_fin : ∃ π₀ : MvPolynomial (Fin 2) L, Irreducible π₀ ∧ π₀ ∣ Q_γ ∧ ¬ (π₀ ∣ G₀)
  · rcases hex_fin with ⟨π₀, hπ₀_irr, hπ₀_Q, hπ₀_G₀⟩
    obtain ⟨_, f, w₀, hf_irr, _, hfM, _, hfR₁, hfR₂, _, hfsq_T, hfsq_J⟩ :=
      allDepth_Qgamma_prime_secondOrder_tangential_contraction
        hwr hpar hu₀ hbez Ψ hM hprim hΨ0 hΨ1 hK hG₀ hMF_G₂ hQ₂_GJ hQ₂_W hcram_p hcram_q
        hπ₀_irr hπ₀_Q hπ₀_G₀
    exact Or.inl ⟨f, w₀, hf_irr, hfM, hfR₁, hfR₂, hfsq_T, hfsq_J⟩
  · push Not at hex_fin
    by_cases hQ_unit : IsUnit Q_γ
    · right; right
      have hnu_prod := not_isUnit_Qgamma_mul_G0_pow_universal
        hwr hpar hu₀ φ Ψ hM hF₁ hF₂ hK (W₀.natDegree - (m_uv - 1)) hpull_γ
      have hk_pos : 1 ≤ W₀.natDegree - (m_uv - 1) := by
        by_contra hk0
        have hkz : W₀.natDegree - (m_uv - 1) = 0 := by omega
        exact hnu_prod (by rw [hkz, pow_zero, mul_one]; exact hQ_unit)
      have hm_le_W : m_uv ≤ W₀.natDegree := by omega
      have hdm_ge2 : 2 ≤ d - m_uv := by dsimp only [d, m_uv, W₀] at hm_le_W hW₀_add2 ⊢; omega
      have hG₀_nu : ¬ IsUnit G₀ := fun hGu => hnu_prod (hQ_unit.mul (hGu.pow _))
      obtain ⟨π, hπ_irr, hπ_G₀⟩ := WfDvdMonoid.exists_irreducible_factor hG₀_nu hG₀
      have hπ_pow_MF : π ^ (d - m_uv) ∣ MvPolynomial.aeval ![F₁, F₂] M :=
        dvd_trans (pow_dvd_pow_of_dvd hπ_G₀ (d - m_uv)) ⟨G₂, hMF_G₂⟩
      have hπ_MF : π ∣ MvPolynomial.aeval ![F₁, F₂] M :=
        dvd_trans (dvd_pow_self π (by omega)) hπ_pow_MF
      obtain ⟨h, hh_irr, _, hπ_hF⟩ := exists_irreducible_factor_of_dvd_aeval hM hπ_irr hπ_MF
      have hh_pow : h ^ (d - m_uv) ∣ M :=
        (pow_dvd_aeval_iff_pow_dvd_of_irreducible_of_isPlanarKellerPair
          hK hh_irr hπ_irr hπ_hF M (d - m_uv)).mp hπ_pow_MF
      have hh_sqM : h * h ∣ M := by
        rw [← sq]; exact dvd_trans (pow_dvd_pow h hdm_ge2) hh_pow
      have hh_sqJ := sq_dvd_numJac_of_sq_dvd_denom_of_cremona Ψ hM hprim hΨ0 hΨ1 hh_irr hh_sqM
      exact ⟨hm_le_W, h, hh_irr, hh_pow, hh_sqM, hh_sqJ⟩
    · right; left
      obtain ⟨π, hπ_irr, hπ_Q⟩ := WfDvdMonoid.exists_irreducible_factor hQ_unit hQγ_ne
      have hπ_G₀ : π ∣ G₀ := hex_fin π hπ_irr hπ_Q
      have hπ_G₂ : π ∣ G₂ :=
        (allDepth_G0_prime_Qgamma_iff_G2 hwr hpar hu₀ hbez hrel_GW hcram_p hcram_q
          hπ_irr hπ_G₀).2.mp hπ_Q
      have hdm_pos : 1 ≤ d - m_uv := by omega
      have hπ_sq_MF : π ^ 2 ∣ MvPolynomial.aeval ![F₁, F₂] M := by
        rw [sq]
        have h1 : π ∣ G₀ ^ (d - m_uv) := dvd_trans hπ_G₀ (dvd_pow_self G₀ (by omega))
        rw [hMF_G₂]
        exact mul_dvd_mul h1 hπ_G₂
      have hπ_MF : π ∣ MvPolynomial.aeval ![F₁, F₂] M :=
        dvd_trans (by rw [sq]; exact dvd_mul_right π π) hπ_sq_MF
      obtain ⟨h, hh_irr, _, hπ_hF⟩ := exists_irreducible_factor_of_dvd_aeval hM hπ_irr hπ_MF
      have hh_sqM : h * h ∣ M := by
        rw [← sq]
        exact (pow_dvd_aeval_iff_pow_dvd_of_irreducible_of_isPlanarKellerPair
          hK hh_irr hπ_irr hπ_hF M 2).mp hπ_sq_MF
      have hh_sqJ := sq_dvd_numJac_of_sq_dvd_denom_of_cremona Ψ hM hprim hΨ0 hΨ1 hh_irr hh_sqM
      have hnπ_W₁ : ¬ (π ∣ W₁) := fun hw => hπ_irr.not_isUnit (hrel_GW hπ_G₀ hw)
      have hm_v : π ∣ bivHomog m_uv v₀ G₀ W₁ - MvPolynomial.C (v₀.coeff m_uv) * W₁ ^ m_uv :=
        dvd_trans hπ_G₀ (bivHomog_mod_first_arg m_uv v₀ G₀ W₁)
      have hm_u : π ∣ bivHomog m_uv u₀ G₀ W₁ - MvPolynomial.C (u₀.coeff m_uv) * W₁ ^ m_uv :=
        dvd_trans hπ_G₀ (bivHomog_mod_first_arg m_uv u₀ G₀ W₁)
      let A_asymp : MvPolynomial (Fin 2) L :=
        MvPolynomial.C (v₀.coeff m_uv) * R₁ - MvPolynomial.C (u₀.coeff m_uv) * R₂
      have hπ_W_asymp : π ∣ W₁ ^ m_uv * MvPolynomial.aeval ![F₁, F₂] A_asymp := by
        have haev : MvPolynomial.aeval ![F₁, F₂] A_asymp =
            MvPolynomial.C (v₀.coeff m_uv) * MvPolynomial.aeval ![F₁, F₂] R₁ -
              MvPolynomial.C (u₀.coeff m_uv) * MvPolynomial.aeval ![F₁, F₂] R₂ := by
          dsimp only [A_asymp]; simp [MvPolynomial.algebraMap_eq]
        have hrew : W₁ ^ m_uv * MvPolynomial.aeval ![F₁, F₂] A_asymp =
            G₂ * bivHomog d (v₀ * p - u₀ * q) G₀ W₁ -
              MvPolynomial.aeval ![F₁, F₂] R₁ *
                (bivHomog m_uv v₀ G₀ W₁ - MvPolynomial.C (v₀.coeff m_uv) * W₁ ^ m_uv) +
              MvPolynomial.aeval ![F₁, F₂] R₂ *
                (bivHomog m_uv u₀ G₀ W₁ - MvPolynomial.C (u₀.coeff m_uv) * W₁ ^ m_uv) := by
          rw [haev]; linear_combination -hstar1
        rw [hrew]
        exact dvd_add
          (dvd_sub (dvd_mul_of_dvd_left hπ_G₂ _) (dvd_mul_of_dvd_right hm_v _))
          (dvd_mul_of_dvd_right hm_u _)
      have hπ_asymp : π ∣ MvPolynomial.aeval ![F₁, F₂] A_asymp :=
        (hπ_irr.prime.dvd_or_dvd hπ_W_asymp).resolve_left
          (fun hW => hnπ_W₁ (hπ_irr.prime.dvd_of_dvd_pow hW))
      have hh_asymp : h ∣ A_asymp := by
        simpa only [pow_one] using
          (pow_dvd_aeval_iff_pow_dvd_of_irreducible_of_isPlanarKellerPair
            hK hh_irr hπ_irr hπ_hF A_asymp 1).mp (by simpa only [pow_one] using hπ_asymp)
      exact ⟨h, hh_irr, hh_sqM, hh_sqJ, hh_asymp⟩

/-! ### 4. Multi-Stage Non-Squarefree-Denominator & Non-Squarefree-`numJac` Oblique Double-Pole Witness -/

/-- Affine shear `(t₁, t₂) ↦ (t₁ + t₂, t₂)` on `K[t₁, t₂]`. -/
noncomputable def targetShearAddAut (K : Type*) [Field K] :
    MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval ![X 0 + X 1, X 1])
    (MvPolynomial.aeval ![X 0 - X 1, X 1])
    (by apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp)
    (by apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp)

/-- Affine oblique shear-translation `(u₁, u₂) ↦ (u₁ + u₂ + 1, u₂)` on `K[u₁, u₂]`. -/
noncomputable def obliqueShearShiftAut (K : Type*) [Field K] :
    MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval ![X 0 + X 1 + 1, X 1])
    (MvPolynomial.aeval ![X 0 - X 1 - 1, X 1])
    (by
      apply MvPolynomial.algHom_ext; intro i; fin_cases i
      · simp; ring
      · simp)
    (by
      apply MvPolynomial.algHom_ext; intro i; fin_cases i
      · simp; ring
      · simp)

/-- **Multi-Stage Oblique Double-Pole Rational Plane Cremona Transformation**:
`Ψ_oblique ∈ Cr₂(K)` whose reduced inverse
`Ψ_oblique⁻¹(u₁, u₂) = ((u₁ + 2 u₂ + 1) / (u₁ + u₂ + 1)², u₂ / (u₁ + u₂ + 1)²)` has **both**
non-squarefree denominator `M = (u₁ + u₂ + 1)²` and non-squarefree `numJac = -(u₁ + u₂ + 1)²`. -/
noncomputable def obliqueDoublePoleCremona (K : Type*) [Field K] :
    FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K) :=
  let A := cremonaOfPolyAut (targetShearAddAut K)
  let B := laurentMonomialCremona K (-1) 0 (-2) 1 (Or.inr (by norm_num))
  let C := cremonaOfPolyAut (obliqueShearShiftAut K)
  ((A.trans B).trans C).symm

private theorem isRelPrime_X0_add_one_X1 {K : Type*} [Field K] :
    IsRelPrime (X 0 + 1 : MvPolynomial (Fin 2) K) (X 1) := by
  intro d hd0 hd1
  by_contra hnu
  let L := AlgebraicClosure K
  let ι : K →+* L := algebraMap K L
  have hd_ne : d ≠ 0 := by
    rintro rfl
    have hev := congrArg (MvPolynomial.aeval ![(0 : K), 0]) (zero_dvd_iff.mp hd0); simp at hev
  have hdL_ne : MvPolynomial.map ι d ≠ 0 :=
    fun h0 => hd_ne (MvPolynomial.map_injective ι ι.injective (h0.trans (map_zero _).symm))
  have hdL_nu : ¬ IsUnit (MvPolynomial.map ι d) := by
    intro hu
    rw [MvPolynomial.isUnit_iff_eq_C_of_isReduced] at hu
    rcases hu with ⟨_, _, hc_eq⟩
    have hd_C : d = MvPolynomial.C (MvPolynomial.constantCoeff d) := by
      apply MvPolynomial.map_injective ι ι.injective
      rw [hc_eq, MvPolynomial.map_C]
      have hc0 := congrArg MvPolynomial.constantCoeff hc_eq
      rw [MvPolynomial.constantCoeff_map, MvPolynomial.constantCoeff_C] at hc0
      rw [← hc0]
    exact hnu (hd_C ▸ (Ne.isUnit (fun h0 => hd_ne (by rw [hd_C, h0, map_zero]))).map MvPolynomial.C)
  obtain ⟨π, hπ_irr, hπ_d⟩ := WfDvdMonoid.exists_irreducible_factor hdL_nu hdL_ne
  have hπ0 : π ∣ (X 0 : MvPolynomial (Fin 2) L) - MvPolynomial.C (-1 : L) := by
    have hm : MvPolynomial.map ι (X 0 + 1 : MvPolynomial (Fin 2) K) = X 0 - MvPolynomial.C (-1 : L) := by
      simp [map_neg, sub_neg_eq_add]
    rw [← hm]; exact dvd_trans hπ_d (map_dvd (MvPolynomial.map ι) hd0)
  have hπ1 : π ∣ (X 1 : MvPolynomial (Fin 2) L) - MvPolynomial.C (0 : L) := by
    have hm : MvPolynomial.map ι (X 1 : MvPolynomial (Fin 2) K) = X 1 - MvPolynomial.C (0 : L) := by
      simp
    rw [← hm]; exact dvd_trans hπ_d (map_dvd (MvPolynomial.map ι) hd1)
  have hjb := dvd_jacobianBracket_of_dvd_sub_C hπ0 hπ1
  have hjb1 : jacobianBracket (X 0 : MvPolynomial (Fin 2) L) (X 1) = 1 := by
    unfold jacobianBracket; simp [pderiv_X]
  exact hπ_irr.not_isUnit (isUnit_of_dvd_one (hjb1 ▸ hjb))

private theorem oblique_field_add_zpow {F : Type*} [Field F] {z w : F} (hz : z ≠ 0) :
    z⁻¹ + z ^ (-2 : ℤ) * w = (z + w) / z ^ 2 := by
  have hz2 : z ^ (-2 : ℤ) = (z ^ 2)⁻¹ := zpow_neg_coe_of_pos z (by norm_num : 0 < 2)
  rw [hz2]
  field_simp [hz]

private theorem oblique_poly_props {K : Type*} [Field K] :
    let H : MvPolynomial (Fin 2) K := X 0 + X 1 + 1
    let M : MvPolynomial (Fin 2) K := H ^ 2
    let R₁ : MvPolynomial (Fin 2) K := X 0 + 2 * X 1 + 1
    let R₂ : MvPolynomial (Fin 2) K := X 1
    M ≠ 0 ∧ ¬ Squarefree M ∧ numJac M R₁ R₂ = -M ∧ ¬ Squarefree (numJac M R₁ R₂) ∧
    (∀ d : MvPolynomial (Fin 2) K, d ∣ M → d ∣ R₁ → d ∣ R₂ → IsUnit d) := by
  intro H M R₁ R₂
  have hH_nu : ¬ IsUnit H := by
    intro hu
    rcases exists_eq_C_of_isUnit_mvPoly hu with ⟨c, hc_ne, hc_eq⟩
    have hev := congrArg (MvPolynomial.aeval ![(-1 : K), 0]) hc_eq
    simp [H] at hev; exact hc_ne hev.symm
  have hH_ne : H ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.aeval ![(0 : K), 0]) h0; simp [H] at hev
  have hM_ne : M ≠ 0 := pow_ne_zero 2 hH_ne
  have hnsqM : ¬ Squarefree M := fun hsq => hH_nu (hsq H ⟨1, by dsimp [M]; ring⟩)
  have hp00 : pderiv (0 : Fin 2) (X 0 : MvPolynomial (Fin 2) K) = 1 := by simp [pderiv_X]
  have hp11 : pderiv (1 : Fin 2) (X 1 : MvPolynomial (Fin 2) K) = 1 := by simp [pderiv_X]
  have hp01 : pderiv (0 : Fin 2) (X 1 : MvPolynomial (Fin 2) K) = 0 := by simp [pderiv_X]
  have hp10 : pderiv (1 : Fin 2) (X 0 : MvPolynomial (Fin 2) K) = 0 := by simp [pderiv_X]
  have hJ_eq : numJac M R₁ R₂ = -M := by
    have hR₁_add : R₁ = X 0 + X 1 + X 1 + 1 := by dsimp [R₁]; ring
    rw [hR₁_add]
    dsimp only [M, H, R₂]; unfold numJac jacobianBracket
    simp only [sq, map_add, Derivation.leibniz, pderiv_one,
      hp00, hp11, hp01, hp10, smul_eq_mul]; ring
  have hnsqJ : ¬ Squarefree (numJac M R₁ R₂) := by
    rw [hJ_eq]; exact fun hsq => hH_nu (hsq H ⟨-1, by dsimp [M]; ring⟩)
  have hprim : ∀ d : MvPolynomial (Fin 2) K, d ∣ M → d ∣ R₁ → d ∣ R₂ → IsUnit d := by
    intro d _ hdR₁ hdR₂
    have h0 : (X 0 + 1 : MvPolynomial (Fin 2) K) = R₁ - 2 * R₂ := by dsimp [R₁, R₂]; ring
    exact isRelPrime_X0_add_one_X1 (h0 ▸ dvd_sub hdR₁ (dvd_mul_of_dvd_right hdR₂ 2)) hdR₂
  exact ⟨hM_ne, hnsqM, hJ_eq, hnsqJ, hprim⟩

/-- **Satisfiability & Separation Witness (`obliqueDoublePoleCremona_witness`)**:
`obliqueDoublePoleCremona K` has `¬ Squarefree M` (`M = (u₁ + u₂ + 1)²`) and
`¬ Squarefree (numJac M R₁ R₂)` (`numJac = -(u₁ + u₂ + 1)²`). -/
theorem obliqueDoublePoleCremona_witness {K : Type*} [Field K] :
    let am := algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
    let Ψ := obliqueDoublePoleCremona K
    let M : MvPolynomial (Fin 2) K := (X 0 + X 1 + 1) ^ 2
    let R₁ : MvPolynomial (Fin 2) K := X 0 + 2 * X 1 + 1
    let R₂ : MvPolynomial (Fin 2) K := X 1
    M ≠ 0 ∧ ¬ Squarefree M ∧ numJac M R₁ R₂ = -M ∧ ¬ Squarefree (numJac M R₁ R₂) ∧
    (∀ d : MvPolynomial (Fin 2) K, d ∣ M → d ∣ R₁ → d ∣ R₂ → IsUnit d) ∧
    Ψ.symm (am (X 0)) = am R₁ / am M ∧
    Ψ.symm (am (X 1)) = am R₂ / am M := by
  intro am Ψ M R₁ R₂
  obtain ⟨hM_ne, hnsqM, hJ_eq, hnsqJ, hprim⟩ := oblique_poly_props (K := K)
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 2) K)
    (FractionRing (MvPolynomial (Fin 2) K))
  let A := cremonaOfPolyAut (targetShearAddAut K)
  let B := laurentMonomialCremona K (-1) 0 (-2) 1 (Or.inr (by norm_num))
  let C := cremonaOfPolyAut (obliqueShearShiftAut K)
  have hX0F : am (X 0) ≠ 0 :=
    fun h0 => MvPolynomial.X_ne_zero (0 : Fin 2) (hinj (h0.trans (map_zero am).symm))
  have hB0 : B (am (X 0)) = (am (X 0))⁻¹ := by
    simpa using laurentMonomialCremona_X_zero K (-1) 0 (-2) 1 (Or.inr (by norm_num))
  have hB1 : B (am (X 1)) = (am (X 0)) ^ (-2 : ℤ) * am (X 1) := by
    have h := laurentMonomialCremona_X_one K (-1) 0 (-2) 1 (Or.inr (by norm_num))
    dsimp only at h; simpa using h
  have hΨ0 : Ψ.symm (am (X 0)) = am R₁ / am M := by
    change C (B (A (am (X 0)))) = am R₁ / am M
    dsimp only [A]; rw [cremonaOfPolyAut_algebraMap]
    have hA0 : targetShearAddAut K (X 0) = X 0 + X 1 := by simp [targetShearAddAut]
    rw [hA0, RingHom.map_add am, map_add B, hB0, hB1, oblique_field_add_zpow hX0F,
      ← RingHom.map_add am, ← RingHom.map_pow am, map_div₀]
    dsimp only [C]; rw [cremonaOfPolyAut_algebraMap, cremonaOfPolyAut_algebraMap]
    congr 1
    · congr 1; simp [obliqueShearShiftAut, R₁]; ring
    · congr 1; simp [obliqueShearShiftAut, M]
  have hΨ1 : Ψ.symm (am (X 1)) = am R₂ / am M := by
    change C (B (A (am (X 1)))) = am R₂ / am M
    dsimp only [A]; rw [cremonaOfPolyAut_algebraMap]
    have hA1 : targetShearAddAut K (X 1) = X 1 := by simp [targetShearAddAut]
    have hz2 : (am (X 0)) ^ (-2 : ℤ) * am (X 1) = am (X 1) / am (X 0 ^ 2) := by
      have hp2 : (am (X 0)) ^ (-2 : ℤ) = ((am (X 0)) ^ 2)⁻¹ :=
        zpow_neg_coe_of_pos (am (X 0)) (by norm_num : 0 < 2)
      rw [hp2, ← RingHom.map_pow am, inv_mul_eq_div]
    rw [hA1, hB1, hz2, map_div₀]
    dsimp only [C]; rw [cremonaOfPolyAut_algebraMap, cremonaOfPolyAut_algebraMap]
    congr 1
    · congr 1; simp [obliqueShearShiftAut, R₂]
    · congr 1; simp [obliqueShearShiftAut, M]
  exact ⟨hM_ne, hnsqM, hJ_eq, hnsqJ, hprim, hΨ0, hΨ1⟩

/-- **Unconditional All-Pre-Cremona Exclusion of the Non-Squarefree Oblique Double-Pole Map
`obliqueDoublePoleCremona`** across **every** non-collinear rectifiable curve `(w, q(w))`
(`q'' ≠ 0`, e.g. `(w, w²)` and `(w, w³)` of arbitrary degree) and **100% of `Φ ∈ Cr₂(K)`**. -/
theorem not_isPlanarKellerPair_of_arbitrary_preCremona_obliqueDoublePolePost_rectifiable
    {K : Type*} [Field K] [CharZero K]
    {q u v : Polynomial K}
    (hwr : (Polynomial.X : Polynomial K).derivative * q.derivative.derivative ≠
      q.derivative * (Polynomial.X : Polynomial K).derivative.derivative)
    (hpar : (Polynomial.X : Polynomial K).derivative * v = q.derivative * u) (hu : u ≠ 0)
    (φ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    {F₁ F₂ : MvPolynomial (Fin 2) K}
    (hF₁ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₁ =
      φ (sweepFieldEmbedding hwr hpar hu
        (obliqueDoublePoleCremona K
          (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)))))
    (hF₂ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₂ =
      φ (sweepFieldEmbedding hwr hpar hu
        (obliqueDoublePoleCremona K
          (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1))))) :
    ¬ IsPlanarKellerPair F₁ F₂ := by
  intro hK
  let iKL := algebraMap K (AlgebraicClosure K)
  let amK := algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
  let amL := algebraMap (MvPolynomial (Fin 2) (AlgebraicClosure K))
    (FractionRing (MvPolynomial (Fin 2) (AlgebraicClosure K)))
  obtain ⟨hM_ne, _, hJ_eq, _, hprim, hΨ0, hΨ1⟩ := obliqueDoublePoleCremona_witness (K := K)
  obtain ⟨hwrL, u₀, v₀, au, bv, hpar₀, hu₀, hbez, φL', hFL₁, hFL₂, hKL⟩ :=
    twoSided_cremona_algClosed_transfer hwr hpar hu φ (obliqueDoublePoleCremona K) hF₁ hF₂ hK
  let ΨL := baseChangeCremona iKL (obliqueDoublePoleCremona K)
  let ML := MvPolynomial.map iKL ((X 0 + X 1 + 1 : MvPolynomial (Fin 2) K) ^ 2)
  let R₁L := MvPolynomial.map iKL (X 0 + 2 * X 1 + 1 : MvPolynomial (Fin 2) K)
  let R₂L := MvPolynomial.map iKL (X 1 : MvPolynomial (Fin 2) K)
  have hML : ML ≠ 0 :=
    fun h0 => hM_ne (MvPolynomial.map_injective iKL iKL.injective (h0.trans (map_zero _).symm))
  have hprimL := isPrimTriple_mvPoly_map iKL hM_ne hprim
  have hΨL0 : ΨL.symm (amL (X 0)) = amL R₁L / amL ML := by
    have h1 : amL (X 0) = baseChangeFracHom iKL (amK (X 0)) := by
      rw [baseChangeFracHom_algebraMap, MvPolynomial.map_X]
    rw [h1, baseChangeCremona_symm_fracHom, hΨ0, map_div₀,
      baseChangeFracHom_algebraMap, baseChangeFracHom_algebraMap]
  have hΨL1 : ΨL.symm (amL (X 1)) = amL R₂L / amL ML := by
    have h1 : amL (X 1) = baseChangeFracHom iKL (amK (X 1)) := by
      rw [baseChangeFracHom_algebraMap, MvPolynomial.map_X]
    rw [h1, baseChangeCremona_symm_fracHom, hΨ1, map_div₀,
      baseChangeFracHom_algebraMap, baseChangeFracHom_algebraMap]
  have hu₀_deg0 : u₀.natDegree = 0 := by
    have hpL' : ((Polynomial.X : Polynomial K).map iKL).derivative = 1 := by simp
    rw [hpL', one_mul] at hpar₀
    have hu_unit : IsUnit u₀ := by
      refine isUnit_iff_dvd_one.mpr ⟨au + bv * (q.map iKL).derivative, ?_⟩
      linear_combination -hbez + bv * hpar₀
    exact Polynomial.natDegree_eq_zero_of_isUnit hu_unit
  obtain ⟨⟨hm_pos, _⟩, _, _, _, _⟩ :=
    exact_velocity_wronskian_degree_laws hwrL hpar₀ hu₀ hbez
  let m_uv := max u₀.natDegree v₀.natDegree
  have hm_eq_v : m_uv = v₀.natDegree := by dsimp [m_uv]; rw [hu₀_deg0, Nat.zero_max]
  have hu₀_c0 : u₀.coeff m_uv = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hu₀_deg0]; omega)
  have hv₀_ne : v₀ ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hm_eq_v; omega
  have hv₀_cm : v₀.coeff m_uv ≠ 0 := by
    rw [hm_eq_v]; exact Polynomial.leadingCoeff_ne_zero.mpr hv₀_ne
  have hW₀_lt : (u₀ * v₀.derivative - v₀ * u₀.derivative).natDegree < m_uv := by
    rcases Polynomial.eq_C_of_natDegree_eq_zero hu₀_deg0 with h_uC
    rw [h_uC, Polynomial.derivative_C, mul_zero, sub_zero]
    refine lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) ?_
    have hv'_le := Polynomial.natDegree_derivative_le v₀
    omega
  rcases allDepth_twoSided_cremona_projective_squared_numJac_dichotomy
      hwrL hpar₀ hu₀ hbez φL' ΨL hML hprimL hΨL0 hΨL1 hFL₁ hFL₂ hKL with
    ⟨f, _, _, hfM, _, _, _, hfsq_J⟩ | ⟨h, hh_irr, hh_sqM, _, hh_asymp⟩ | ⟨hm_le_W, _⟩
  · have hJL_eq : numJac ML R₁L R₂L = -ML := by
      dsimp only [ML, R₁L, R₂L]; rw [numJac_map_ringHom, hJ_eq, map_neg]
    rw [hJL_eq] at hfsq_J
    exact hfM (dvd_trans (dvd_mul_right f f) (dvd_neg.mp hfsq_J))
  · change h ∣ MvPolynomial.C (v₀.coeff m_uv) * R₁L - MvPolynomial.C (u₀.coeff m_uv) * R₂L at hh_asymp
    rw [hu₀_c0, map_zero, zero_mul, sub_zero] at hh_asymp
    have hh_R₁ : h ∣ R₁L := by
      have hrew : R₁L = MvPolynomial.C (v₀.coeff m_uv)⁻¹ * (MvPolynomial.C (v₀.coeff m_uv) * R₁L) := by
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hv₀_cm, map_one, one_mul]
      rw [hrew]; exact dvd_mul_of_dvd_right hh_asymp _
    have hh_M : h ∣ ML := dvd_trans (dvd_mul_right h h) hh_sqM
    have hML_sq : ML = (R₁L - R₂L) ^ 2 := by
      dsimp only [ML, R₁L, R₂L]
      simp only [map_pow, map_add, map_mul, map_ofNat, map_one, MvPolynomial.map_X]
      ring
    have hh_diff : h ∣ R₁L - R₂L := hh_irr.prime.dvd_of_dvd_pow (hML_sq ▸ hh_M)
    have hh_R₂ : h ∣ R₂L := by
      have hrew : R₂L = R₁L - (R₁L - R₂L) := by ring
      rw [hrew]; exact dvd_sub hh_R₁ hh_diff
    exact hh_irr.not_isUnit (hprimL h hh_M hh_R₁ hh_R₂)
  · exact absurd hm_le_W (not_le_of_gt hW₀_lt)

end

end TruthMines.PlanarJacobianCremona
