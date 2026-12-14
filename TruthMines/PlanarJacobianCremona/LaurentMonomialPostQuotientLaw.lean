import TruthMines.PlanarJacobianCremona.AffineBlowupPostExclusion
import TruthMines.PlanarJacobianCremona.SquarefreePolyInverseDeJonquieres

/-!
# Universal `GL₂(ℤ)` Post-Cremona Reduced-Eliminant Quotient Law and All-Multiplicity Polynomial-Inverse Blow-Down Exclusions

This compact module proves the **Universal `GL₂(ℤ)` Laurent-Monomial Post-Cremona Reduced-Eliminant
Quotient Law** (`laurentMonomial_reducedEliminant_quotient_law`), valid across **100% of
`(φ, Ψ) ∈ Cr₂(L) × GL₂(ℤ)`**, all non-collinear polynomial curves `(p, q)`, and all primitive
coprime tangent-parallel velocities `(u₀, v₀)`:

1. **Logarithmic Keller Dual-Derivation Integrality (`dvd_mul_kellerDualDerivation_of_dvd_monomial`)**:
   Whenever `(F₁, F₂)` is a planar Keller pair and `G₀ ≠ 0` divides `F₁ ^ p₁ * F₂ ^ p₂`, every
   irreducible factor `π ∣ G₀` divides either `F₁` (squarefree, `D₁ F₁ = 0 ⟹ π ∣ D₁ π`) or `F₂`
   (squarefree, `D₀ F₂ = 0 ⟹ π ∣ D₀ π`), proving `G₀ ∣ F₁ * D₀ G₀` and `G₀ ∣ F₂ * D₁ G₀`.
2. **Unimodular Cramer Inversion of Dual-Derivation Balances (`(I*)`, `(II*)`, `(III*)`)**:
   For any unimodular integer exponent matrix `α₁ β₂ - β₁ α₂ = ε ∈ {+1, -1}` with
   `M = X₀^{p₁} X₁^{p₂}`, `R₁ = X₀^{r₁₁} X₁^{r₁₂}`, `R₂ = X₀^{r₂₁} X₁^{r₂₂}`
   (`r₁₁ - p₁ = α₁`, `r₁₂ - p₂ = β₁`, `r₂₁ - p₁ = α₂`, `r₂₂ - p₂ = β₂`), produces polynomial
   quotients `Λ₀, Λ₁ ∈ L[x₁, x₂]` (`G₀ Λⱼ = F_{j+1} (G₀ Dⱼ W₁ - W₁ Dⱼ G₀)`) satisfying
   - `(I*)   Q₂ * (C β₂ * Λ₀ - C α₂ * Λ₁) = C ε * R₁(F₁, F₂) * B_{v₀}(G₀, W₁)`,
   - `(II*)  Q₂ * (C β₁ * Λ₀ - C α₁ * Λ₁) = C ε * R₂(F₁, F₂) * B_{u₀}(G₀, W₁)`,
   - `(III*) Q₂ * (C (β₂ - β₁) * Λ₀ - C (α₂ - α₁) * Λ₁) = C ε * G₂ * B_g(G₀, W₁)`.
3. **All-Multiplicity Polynomial-Inverse Blow-Down Exclusions (`Ψ̃_m(U, V) = (U, V / U^m)`, `m ≥ 1`)**:
   Combining `(I*)`, `(II*)`, and `(III*)` for `Ψ̃_m` proves that every irreducible factor `π ∣ Γ`
   forces a simultaneous common root `p(α) = q(α) = v₀(α) = 0`, unconditionally excluding all
   multiplicities `m ≥ 1` of `Ψ̃_m` across **100% of `φ ∈ Cr₂(K)`** whenever
   `m = 1 ∨ v ∣ u ∨ IsCoprime p q ∨ IsCoprime p v ∨ IsCoprime q v`.
-/

set_option autoImplicit false

namespace TruthMines.PlanarJacobianCremona

open MvPolynomial TruthMines.JacobianConjecture

noncomputable section

/-- For any planar Keller pair `(F₁, F₂)` and any `G₀ ≠ 0` dividing a monomial `F₁ ^ p₁ * F₂ ^ p₂`,
`G₀` divides both `F₁ * D₀(G₀)` and `F₂ * D₁(G₀)` where `Dⱼ = kellerDualDerivation κ_inv F₁ F₂ j`. -/
theorem dvd_mul_kellerDualDerivation_of_dvd_monomial
    {K : Type*} [Field K] [CharZero K]
    {F₁ F₂ G₀ : MvPolynomial (Fin 2) K}
    (hK : IsPlanarKellerPair F₁ F₂) (hG₀ : G₀ ≠ 0)
    {p₁ p₂ : ℕ} (hdvd_mon : G₀ ∣ F₁ ^ p₁ * F₂ ^ p₂)
    (κ_inv : K) :
    G₀ ∣ F₁ * kellerDualDerivation κ_inv F₁ F₂ 0 G₀ ∧
      G₀ ∣ F₂ * kellerDualDerivation κ_inv F₁ F₂ 1 G₀ := by
  have hirr0 : Irreducible (X 0 : MvPolynomial (Fin 2) K) := by
    have heq : (X 0 : MvPolynomial (Fin 2) K) =
        MvPolynomial.C 1 * X 0 + MvPolynomial.C 0 * X 1 + MvPolynomial.C 0 := by simp
    rw [heq]; exact irreducible_linear_mvPoly (Or.inl one_ne_zero)
  have hirr1 : Irreducible (X 1 : MvPolynomial (Fin 2) K) := by
    have heq : (X 1 : MvPolynomial (Fin 2) K) =
        MvPolynomial.C 0 * X 0 + MvPolynomial.C 1 * X 1 + MvPolynomial.C 0 := by simp
    rw [heq]; exact irreducible_linear_mvPoly (Or.inr one_ne_zero)
  have hsqF₁ : Squarefree F₁ := by simpa using (squarefree_aeval_of_irreducible hK hirr0).1
  have hsqF₂ : Squarefree F₂ := by simpa using (squarefree_aeval_of_irreducible hK hirr1).1
  let D₀ := kellerDualDerivation κ_inv F₁ F₂ 0
  let D₁ := kellerDualDerivation κ_inv F₁ F₂ 1
  have hD₀_F₂ : D₀ F₂ = 0 := by
    change MvPolynomial.C κ_inv * jacobianBracket F₂ F₂ = 0
    unfold jacobianBracket; ring
  have hD₁_F₁ : D₁ F₁ = 0 := by
    change MvPolynomial.C κ_inv * jacobianBracket F₁ F₁ = 0
    unfold jacobianBracket; ring
  have hprim : ∀ (π : MvPolynomial (Fin 2) K), Irreducible π → π ∣ G₀ → π ∣ F₁ ∨ π ∣ F₂ := by
    intro π hπ hπG
    have hπ_prod : π ∣ F₁ ^ p₁ * F₂ ^ p₂ := dvd_trans hπG hdvd_mon
    rcases hπ.prime.dvd_or_dvd hπ_prod with h1 | h2
    · exact Or.inl (hπ.prime.dvd_of_dvd_pow h1)
    · exact Or.inr (hπ.prime.dvd_of_dvd_pow h2)
  constructor
  · by_cases h0 : F₁ * D₀ G₀ = 0
    · rw [h0]; exact dvd_zero G₀
    refine dvd_of_forall_irreducible_pow_dvd_mvPoly hG₀ h0 ?_
    intro π k hπ hπk
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp
    rcases hπk with ⟨G₀', hGeq⟩
    have hπG : π ∣ G₀ := by
      have hk_split : k = 1 + (k - 1) := by omega
      rw [hGeq, hk_split, pow_add, pow_one, mul_assoc]; exact dvd_mul_right π _
    have hk_pow : π * π ^ (k - 1) = π ^ k := by
      have hk_split : k = 1 + (k - 1) := by omega
      conv_rhs => rw [hk_split]
      rw [pow_add, pow_one]
    have hD₀_Geq : D₀ G₀ =
        (k : MvPolynomial (Fin 2) K) * π ^ (k - 1) * D₀ π * G₀' + π ^ k * D₀ G₀' := by
      rw [hGeq, Derivation.leibniz, derivation_pow_eq D₀ π k, smul_eq_mul, smul_eq_mul]
      simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_natCast]
      ring
    rcases hprim π hπ hπG with hπF₁ | hπF₂
    · rcases hπF₁ with ⟨S₁, hF₁_eq⟩
      have h1 : F₁ * D₀ G₀ =
          π ^ k * (S₁ * ((k : MvPolynomial (Fin 2) K) * D₀ π * G₀' + π * D₀ G₀')) := by
        rw [hF₁_eq, hD₀_Geq]
        linear_combination (S₁ * ((k : MvPolynomial (Fin 2) K) * D₀ π * G₀')) * hk_pow
      exact ⟨_, h1⟩
    · have hπ_D₀π : π ∣ D₀ π := dvd_derivation_of_squarefree_eq_zero D₀ hsqF₂ hD₀_F₂ hπ hπF₂
      rcases hπ_D₀π with ⟨E₀, hE₀⟩
      have h1 : D₀ G₀ = π ^ k * ((k : MvPolynomial (Fin 2) K) * E₀ * G₀' + D₀ G₀') := by
        rw [hD₀_Geq, hE₀]
        linear_combination ((k : MvPolynomial (Fin 2) K) * E₀ * G₀') * hk_pow
      exact dvd_mul_of_dvd_right ⟨_, h1⟩ F₁
  · by_cases h1 : F₂ * D₁ G₀ = 0
    · rw [h1]; exact dvd_zero G₀
    refine dvd_of_forall_irreducible_pow_dvd_mvPoly hG₀ h1 ?_
    intro π k hπ hπk
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp
    rcases hπk with ⟨G₀', hGeq⟩
    have hπG : π ∣ G₀ := by
      have hk_split : k = 1 + (k - 1) := by omega
      rw [hGeq, hk_split, pow_add, pow_one, mul_assoc]; exact dvd_mul_right π _
    have hk_pow : π * π ^ (k - 1) = π ^ k := by
      have hk_split : k = 1 + (k - 1) := by omega
      conv_rhs => rw [hk_split]
      rw [pow_add, pow_one]
    have hD₁_Geq : D₁ G₀ =
        (k : MvPolynomial (Fin 2) K) * π ^ (k - 1) * D₁ π * G₀' + π ^ k * D₁ G₀' := by
      rw [hGeq, Derivation.leibniz, derivation_pow_eq D₁ π k, smul_eq_mul, smul_eq_mul]
      simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_natCast]
      ring
    rcases hprim π hπ hπG with hπF₁ | hπF₂
    · have hπ_D₁π : π ∣ D₁ π := dvd_derivation_of_squarefree_eq_zero D₁ hsqF₁ hD₁_F₁ hπ hπF₁
      rcases hπ_D₁π with ⟨E₁, hE₁⟩
      have h2 : D₁ G₀ = π ^ k * ((k : MvPolynomial (Fin 2) K) * E₁ * G₀' + D₁ G₀') := by
        rw [hD₁_Geq, hE₁]
        linear_combination ((k : MvPolynomial (Fin 2) K) * E₁ * G₀') * hk_pow
      exact dvd_mul_of_dvd_right ⟨_, h2⟩ F₂
    · rcases hπF₂ with ⟨S₂, hF₂_eq⟩
      have h2 : F₂ * D₁ G₀ =
          π ^ k * (S₂ * ((k : MvPolynomial (Fin 2) K) * D₁ π * G₀' + π * D₁ G₀')) := by
        rw [hF₂_eq, hD₁_Geq]
        linear_combination (S₂ * ((k : MvPolynomial (Fin 2) K) * D₁ π * G₀')) * hk_pow
      exact ⟨_, h2⟩

private theorem X_mul_pderiv_X_pow {L : Type*} [CommRing L]
    (i : Fin 2) (k : ℕ) :
    (X i : MvPolynomial (Fin 2) L) * MvPolynomial.pderiv i ((X i : MvPolynomial (Fin 2) L) ^ k) =
      (k : MvPolynomial (Fin 2) L) * (X i : MvPolynomial (Fin 2) L) ^ k := by
  induction k with
  | zero =>
    have hp1 : MvPolynomial.pderiv i (1 : MvPolynomial (Fin 2) L) = 0 := pderiv_C
    rw [pow_zero, hp1, mul_zero, Nat.cast_zero, zero_mul]
  | succ n ih =>
    have hpii : MvPolynomial.pderiv i (X i : MvPolynomial (Fin 2) L) = 1 := by simp [pderiv_X]
    rw [pow_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hpii, Nat.cast_succ]
    linear_combination (X i : MvPolynomial (Fin 2) L) * ih

private theorem pderiv_X_pow_of_ne_idx {L : Type*} [CommRing L]
    {i j : Fin 2} (hij : j ≠ i) (k : ℕ) :
    MvPolynomial.pderiv i ((X j : MvPolynomial (Fin 2) L) ^ k) = 0 := by
  induction k with
  | zero => exact pderiv_C
  | succ n ih =>
    have hpij : MvPolynomial.pderiv i (X j : MvPolynomial (Fin 2) L) = 0 := by simp [pderiv_X, hij]
    rw [pow_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul, ih, hpij]
    ring

/-- Monomial logarithmic cross-derivative identity in `X 0`:
`X 0 * (M * ∂₀ R - R * ∂₀ M) = C (r₁ - p₁) * M * R` for `M = X₀^{p₁} X₁^{p₂}` and
`R = X₀^{r₁} X₁^{r₂}`. -/
theorem monomial_pderiv_cross_zero {L : Type*} [CommRing L]
    (p₁ p₂ r₁ r₂ : ℕ) {α : ℤ} (hα : (r₁ : ℤ) - (p₁ : ℤ) = α) :
    let M : MvPolynomial (Fin 2) L := (X 0) ^ p₁ * (X 1) ^ p₂
    let R : MvPolynomial (Fin 2) L := (X 0) ^ r₁ * (X 1) ^ r₂
    (X 0 : MvPolynomial (Fin 2) L) *
        (M * MvPolynomial.pderiv 0 R - R * MvPolynomial.pderiv 0 M) =
      MvPolynomial.C (α : L) * M * R := by
  intro M R
  have hR0 : (X 0 : MvPolynomial (Fin 2) L) * MvPolynomial.pderiv 0 R =
      (r₁ : MvPolynomial (Fin 2) L) * R := by
    dsimp [R]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      pderiv_X_pow_of_ne_idx (by decide : (1 : Fin 2) ≠ 0) r₂, mul_zero, zero_add]
    calc (X 0 : MvPolynomial (Fin 2) L) * ((X 1) ^ r₂ * MvPolynomial.pderiv 0 ((X 0) ^ r₁))
        = ((X 0 : MvPolynomial (Fin 2) L) * MvPolynomial.pderiv 0 ((X 0) ^ r₁)) * (X 1) ^ r₂ := by
          ring
      _ = (r₁ : MvPolynomial (Fin 2) L) * ((X 0) ^ r₁ * (X 1) ^ r₂) := by
          rw [X_mul_pderiv_X_pow]; ring
  have hM0 : (X 0 : MvPolynomial (Fin 2) L) * MvPolynomial.pderiv 0 M =
      (p₁ : MvPolynomial (Fin 2) L) * M := by
    dsimp [M]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      pderiv_X_pow_of_ne_idx (by decide : (1 : Fin 2) ≠ 0) p₂, mul_zero, zero_add]
    calc (X 0 : MvPolynomial (Fin 2) L) * ((X 1) ^ p₂ * MvPolynomial.pderiv 0 ((X 0) ^ p₁))
        = ((X 0 : MvPolynomial (Fin 2) L) * MvPolynomial.pderiv 0 ((X 0) ^ p₁)) * (X 1) ^ p₂ := by
          ring
      _ = (p₁ : MvPolynomial (Fin 2) L) * ((X 0) ^ p₁ * (X 1) ^ p₂) := by
          rw [X_mul_pderiv_X_pow]; ring
  have hC : MvPolynomial.C (α : L) =
      (r₁ : MvPolynomial (Fin 2) L) - (p₁ : MvPolynomial (Fin 2) L) := by
    rw [← hα, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, map_sub, map_natCast, map_natCast]
  rw [hC]
  linear_combination M * hR0 - R * hM0

/-- Monomial logarithmic cross-derivative identity in `X 1`:
`X 1 * (M * ∂₁ R - R * ∂₁ M) = C (r₂ - p₂) * M * R` for `M = X₀^{p₁} X₁^{p₂}` and
`R = X₀^{r₁} X₁^{r₂}`. -/
theorem monomial_pderiv_cross_one {L : Type*} [CommRing L]
    (p₁ p₂ r₁ r₂ : ℕ) {β : ℤ} (hβ : (r₂ : ℤ) - (p₂ : ℤ) = β) :
    let M : MvPolynomial (Fin 2) L := (X 0) ^ p₁ * (X 1) ^ p₂
    let R : MvPolynomial (Fin 2) L := (X 0) ^ r₁ * (X 1) ^ r₂
    (X 1 : MvPolynomial (Fin 2) L) *
        (M * MvPolynomial.pderiv 1 R - R * MvPolynomial.pderiv 1 M) =
      MvPolynomial.C (β : L) * M * R := by
  intro M R
  have hR1 : (X 1 : MvPolynomial (Fin 2) L) * MvPolynomial.pderiv 1 R =
      (r₂ : MvPolynomial (Fin 2) L) * R := by
    dsimp [R]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      pderiv_X_pow_of_ne_idx (by decide : (0 : Fin 2) ≠ 1) r₁, mul_zero, add_zero]
    calc (X 1 : MvPolynomial (Fin 2) L) * ((X 0) ^ r₁ * MvPolynomial.pderiv 1 ((X 1) ^ r₂))
        = (X 0) ^ r₁ * ((X 1 : MvPolynomial (Fin 2) L) * MvPolynomial.pderiv 1 ((X 1) ^ r₂)) := by
          ring
      _ = (r₂ : MvPolynomial (Fin 2) L) * ((X 0) ^ r₁ * (X 1) ^ r₂) := by
          rw [X_mul_pderiv_X_pow]; ring
  have hM1 : (X 1 : MvPolynomial (Fin 2) L) * MvPolynomial.pderiv 1 M =
      (p₂ : MvPolynomial (Fin 2) L) * M := by
    dsimp [M]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      pderiv_X_pow_of_ne_idx (by decide : (0 : Fin 2) ≠ 1) p₁, mul_zero, add_zero]
    calc (X 1 : MvPolynomial (Fin 2) L) * ((X 0) ^ p₁ * MvPolynomial.pderiv 1 ((X 1) ^ p₂))
        = (X 0) ^ p₁ * ((X 1 : MvPolynomial (Fin 2) L) * MvPolynomial.pderiv 1 ((X 1) ^ p₂)) := by
          ring
      _ = (p₂ : MvPolynomial (Fin 2) L) * ((X 0) ^ p₁ * (X 1) ^ p₂) := by
          rw [X_mul_pderiv_X_pow]; ring
  have hC : MvPolynomial.C (β : L) =
      (r₂ : MvPolynomial (Fin 2) L) - (p₂ : MvPolynomial (Fin 2) L) := by
    rw [← hβ, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, map_sub, map_natCast, map_natCast]
  rw [hC]
  linear_combination M * hR1 - R * hM1

/-- **Universal `GL₂(ℤ)` / Laurent-Monomial Post-Cremona Reduced-Eliminant Quotient Law**:
For any birational post-Cremona map `Ψ` whose inverse admits a monomial quotient representation
`Ψ⁻¹(u₁, u₂) = (R₁ / M, R₂ / M)` with `M = X₀^{p₁} X₁^{p₂}`, `R₁ = X₀^{r₁₁} X₁^{r₁₂}`,
`R₂ = X₀^{r₂₁} X₁^{r₂₂}` and exponent differences `α₁ = r₁₁ - p₁`, `β₁ = r₁₂ - p₂`,
`α₂ = r₂₁ - p₁`, `β₂ = r₂₂ - p₂`, `ε = α₁ β₂ - β₁ α₂`, the reduced eliminant derivative `Q₂`
satisfies exact polynomial Cramer-quotient equations `(I*)`, `(II*)`, and `(III*)`. -/
theorem laurentMonomial_reducedEliminant_quotient_law
    {L : Type*} [Field L] [CharZero L]
    {p q u₀ v₀ au bv : Polynomial L}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v₀ = q.derivative * u₀) (hu₀ : u₀ ≠ 0)
    (hbez : au * u₀ + bv * v₀ = 1)
    (φ Ψ : FractionRing (MvPolynomial (Fin 2) L) ≃ₐ[L] FractionRing (MvPolynomial (Fin 2) L))
    (p₁ p₂ r₁₁ r₁₂ r₂₁ r₂₂ : ℕ)
    {F₁ F₂ : MvPolynomial (Fin 2) L}
    (hΨ_inv0 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
        (X 0)) =
      algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
          ((X 0 : MvPolynomial (Fin 2) L) ^ r₁₁ * (X 1) ^ r₁₂) /
        algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
          ((X 0 : MvPolynomial (Fin 2) L) ^ p₁ * (X 1) ^ p₂))
    (hΨ_inv1 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
        (X 1)) =
      algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
          ((X 0 : MvPolynomial (Fin 2) L) ^ r₂₁ * (X 1) ^ r₂₂) /
        algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
          ((X 0 : MvPolynomial (Fin 2) L) ^ p₁ * (X 1) ^ p₂))
    (hF₁ : algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) F₁ =
      φ (sweepFieldEmbedding hwr hpar hu₀
        (Ψ (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 0)))))
    (hF₂ : algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) F₂ =
      φ (sweepFieldEmbedding hwr hpar hu₀
        (Ψ (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 1)))))
    (hK : IsPlanarKellerPair F₁ F₂)
    {G₀ W₁ : MvPolynomial (Fin 2) L}
    (hG₀ : G₀ ≠ 0) (hrel_GW : IsRelPrime G₀ W₁)
    (hφ_w : φ (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 1)) =
      algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) W₁ /
        algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) G₀) :
    let am := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
    let d := (v₀ * p - u₀ * q).natDegree
    let m_uv := max u₀.natDegree v₀.natDegree
    let W₀ := u₀ * v₀.derivative - v₀ * u₀.derivative
    let M : MvPolynomial (Fin 2) L := (X 0) ^ p₁ * (X 1) ^ p₂
    let R₁ : MvPolynomial (Fin 2) L := (X 0) ^ r₁₁ * (X 1) ^ r₁₂
    let R₂ : MvPolynomial (Fin 2) L := (X 0) ^ r₂₁ * (X 1) ^ r₂₂
    let M_F := F₁ ^ p₁ * F₂ ^ p₂
    let R₁_F := F₁ ^ r₁₁ * F₂ ^ r₁₂
    let R₂_F := F₁ ^ r₂₁ * F₂ ^ r₂₂
    let J_F := MvPolynomial.aeval ![F₁, F₂] (numJac M R₁ R₂)
    let B_u := bivHomog m_uv u₀ G₀ W₁
    let B_v := bivHomog m_uv v₀ G₀ W₁
    let B_W₀ := bivHomog W₀.natDegree W₀ G₀ W₁
    let α₁ : ℤ := (r₁₁ : ℤ) - (p₁ : ℤ)
    let β₁ : ℤ := (r₁₂ : ℤ) - (p₂ : ℤ)
    let α₂ : ℤ := (r₂₁ : ℤ) - (p₁ : ℤ)
    let β₂ : ℤ := (r₂₂ : ℤ) - (p₂ : ℤ)
    let ε : ℤ := α₁ * β₂ - β₁ * α₂
    ∃ G₂ Q₂ Q_γ Λ₀ Λ₁ : MvPolynomial (Fin 2) L,
      (M_F = G₀ ^ (d - m_uv) * G₂ ∧ G₂ ≠ 0) ∧
      (G₂ * bivHomog d (v₀ * p - u₀ * q) G₀ W₁ = R₁_F * B_v - R₂_F * B_u ∧
        IsRelPrime B_u B_v) ∧
      (Q₂ ≠ 0 ∧ Q₂ = B_W₀ * Q_γ ∧ Q_γ ≠ 0 ∧ IsRelPrime G₀ B_W₀ ∧ Q₂ ∣ G₀ * J_F) ∧
      (φ.symm (am Q₂) =
        - (φ.symm (am G₀)) ^ (m_uv - 1) * φ.symm (am M_F) *
          am (X 0 * Polynomial.aeval (X (1 : Fin 2)) W₀)) ∧
      (B_u * Q_γ = G₂ * bivHomog (d - 1 + m_uv - W₀.natDegree) p G₀ W₁ -
          G₀ ^ (2 * m_uv - 1 - W₀.natDegree) * R₁_F ∧
        B_v * Q_γ = G₂ * bivHomog (d - 1 + m_uv - W₀.natDegree) q G₀ W₁ -
          G₀ ^ (2 * m_uv - 1 - W₀.natDegree) * R₂_F) ∧
      (∀ (κ_inv : L), MvPolynomial.C κ_inv * jacobianBracket F₁ F₂ = 1 →
        ∃ Λ₀' Λ₁' : MvPolynomial (Fin 2) L,
          G₀ * Λ₀' = F₁ * (G₀ * kellerDualDerivation κ_inv F₁ F₂ 0 W₁ -
            W₁ * kellerDualDerivation κ_inv F₁ F₂ 0 G₀) ∧
          G₀ * Λ₁' = F₂ * (G₀ * kellerDualDerivation κ_inv F₁ F₂ 1 W₁ -
            W₁ * kellerDualDerivation κ_inv F₁ F₂ 1 G₀) ∧
          Q₂ * Λ₀' = MvPolynomial.C (α₁ : L) * R₁_F * B_v -
            MvPolynomial.C (α₂ : L) * R₂_F * B_u ∧
          Q₂ * Λ₁' = MvPolynomial.C (β₁ : L) * R₁_F * B_v -
            MvPolynomial.C (β₂ : L) * R₂_F * B_u) ∧
      (Q₂ * (MvPolynomial.C (β₂ : L) * Λ₀ - MvPolynomial.C (α₂ : L) * Λ₁) =
          MvPolynomial.C (ε : L) * R₁_F * B_v ∧
        Q₂ * (MvPolynomial.C (β₁ : L) * Λ₀ - MvPolynomial.C (α₁ : L) * Λ₁) =
          MvPolynomial.C (ε : L) * R₂_F * B_u ∧
        Q₂ * (MvPolynomial.C ((β₂ - β₁ : ℤ) : L) * Λ₀ -
            MvPolynomial.C ((α₂ - α₁ : ℤ) : L) * Λ₁) =
          MvPolynomial.C (ε : L) * G₂ * bivHomog d (v₀ * p - u₀ * q) G₀ W₁) := by
  intro am d m_uv W₀ M R₁ R₂ M_F R₁_F R₂_F J_F B_u B_v B_W₀ α₁ β₁ α₂ β₂ ε
  have hM : M ≠ 0 :=
    mul_ne_zero (pow_ne_zero p₁ (MvPolynomial.X_ne_zero 0))
      (pow_ne_zero p₂ (MvPolynomial.X_ne_zero 1))
  obtain ⟨⟨hm_pos, hm_le⟩, hd_W₀, _, _, _⟩ :=
    exact_velocity_wronskian_degree_laws hwr hpar hu₀ hbez
  have hd_sub_pos : 1 ≤ d - m_uv := by dsimp [d, m_uv, W₀] at hm_le hd_W₀ ⊢; omega
  obtain ⟨G₂, Q₂, Q_γ, ⟨hMF_G₂_raw, hG₂_ne⟩, ⟨hstar1_raw, hrel_uv⟩, ⟨_, hQ₂_ne⟩,
      hQ₂_pull_raw, hdual_bal, hQ₂_dvd_GJ, ⟨hQ₂_W, hQγ_ne, hrel_G_BW₀, _⟩,
      ⟨hBu_Qγ_raw, hBv_Qγ_raw⟩⟩ :=
    universal_reduced_sweepEliminant_cramer_bezout hwr hpar hu₀ hbez φ Ψ
      hM hΨ_inv0 hΨ_inv1 hF₁ hF₂ hK hG₀ hrel_GW hφ_w
  have hMF_eval : MvPolynomial.aeval ![F₁, F₂] ((X 0 : MvPolynomial (Fin 2) L) ^ p₁ * (X 1) ^ p₂) =
      M_F := by dsimp [M_F]; simp
  have hR₁F_eval : MvPolynomial.aeval ![F₁, F₂] ((X 0 : MvPolynomial (Fin 2) L) ^ r₁₁ * (X 1) ^ r₁₂) =
      R₁_F := by dsimp [R₁_F]; simp
  have hR₂F_eval : MvPolynomial.aeval ![F₁, F₂] ((X 0 : MvPolynomial (Fin 2) L) ^ r₂₁ * (X 1) ^ r₂₂) =
      R₂_F := by dsimp [R₂_F]; simp
  have hMF_G₂ : M_F = G₀ ^ (d - m_uv) * G₂ := hMF_eval.symm.trans hMF_G₂_raw
  have hstar1 : G₂ * bivHomog d (v₀ * p - u₀ * q) G₀ W₁ = R₁_F * B_v - R₂_F * B_u := by
    dsimp only [d, B_v, B_u, m_uv]
    rw [← hR₁F_eval, ← hR₂F_eval]
    exact hstar1_raw
  have hQ₂_pull : φ.symm (am Q₂) =
      - (φ.symm (am G₀)) ^ (m_uv - 1) * φ.symm (am M_F) *
        am (X 0 * Polynomial.aeval (X (1 : Fin 2)) W₀) := by
    dsimp only [am, m_uv, W₀]
    rw [← hMF_eval]
    exact hQ₂_pull_raw
  have hBu_Qγ : B_u * Q_γ = G₂ * bivHomog (d - 1 + m_uv - W₀.natDegree) p G₀ W₁ -
      G₀ ^ (2 * m_uv - 1 - W₀.natDegree) * R₁_F := by
    dsimp only [B_u, d, m_uv, W₀]
    rw [← hR₁F_eval]
    exact hBu_Qγ_raw
  have hBv_Qγ : B_v * Q_γ = G₂ * bivHomog (d - 1 + m_uv - W₀.natDegree) q G₀ W₁ -
      G₀ ^ (2 * m_uv - 1 - W₀.natDegree) * R₂_F := by
    dsimp only [B_v, d, m_uv, W₀]
    rw [← hR₂F_eval]
    exact hBv_Qγ_raw
  have hMF_ne : M_F ≠ 0 :=
    hMF_eval ▸ (fun h0 => hM (aeval_injective_of_isPlanarKellerPair hK (h0.trans (map_zero _).symm)))
  have hdvd_mon : G₀ ∣ F₁ ^ p₁ * F₂ ^ p₂ := by
    have hsplit : d - m_uv = 1 + (d - m_uv - 1) := by omega
    change G₀ ∣ M_F
    rw [hMF_G₂, hsplit, pow_add, pow_one, mul_assoc]
    exact dvd_mul_right G₀ _
  have hquot_for : ∀ (κ_inv : L), MvPolynomial.C κ_inv * jacobianBracket F₁ F₂ = 1 →
      ∃ Λ₀' Λ₁' : MvPolynomial (Fin 2) L,
        G₀ * Λ₀' = F₁ * (G₀ * kellerDualDerivation κ_inv F₁ F₂ 0 W₁ -
          W₁ * kellerDualDerivation κ_inv F₁ F₂ 0 G₀) ∧
        G₀ * Λ₁' = F₂ * (G₀ * kellerDualDerivation κ_inv F₁ F₂ 1 W₁ -
          W₁ * kellerDualDerivation κ_inv F₁ F₂ 1 G₀) ∧
        Q₂ * Λ₀' = MvPolynomial.C (α₁ : L) * R₁_F * B_v -
          MvPolynomial.C (α₂ : L) * R₂_F * B_u ∧
        Q₂ * Λ₁' = MvPolynomial.C (β₁ : L) * R₁_F * B_v -
          MvPolynomial.C (β₂ : L) * R₂_F * B_u := by
    intro κ_inv hC_cancel
    obtain ⟨⟨S₀, hS₀⟩, ⟨S₁, hS₁⟩⟩ :=
      dvd_mul_kellerDualDerivation_of_dvd_monomial hK hG₀ hdvd_mon κ_inv
    let Λ₀' : MvPolynomial (Fin 2) L :=
      F₁ * kellerDualDerivation κ_inv F₁ F₂ 0 W₁ - W₁ * S₀
    let Λ₁' : MvPolynomial (Fin 2) L :=
      F₂ * kellerDualDerivation κ_inv F₁ F₂ 1 W₁ - W₁ * S₁
    have hΛ₀' : G₀ * Λ₀' = F₁ * (G₀ * kellerDualDerivation κ_inv F₁ F₂ 0 W₁ -
        W₁ * kellerDualDerivation κ_inv F₁ F₂ 0 G₀) := by
      dsimp [Λ₀']; linear_combination W₁ * hS₀
    have hΛ₁' : G₀ * Λ₁' = F₂ * (G₀ * kellerDualDerivation κ_inv F₁ F₂ 1 W₁ -
        W₁ * kellerDualDerivation κ_inv F₁ F₂ 1 G₀) := by
      dsimp [Λ₁']; linear_combination W₁ * hS₁
    have hexp_split : (d - 1 - m_uv) + 1 = d - m_uv := by omega
    have hbal0 := hdual_bal κ_inv hC_cancel 0
    have hbal1 := hdual_bal κ_inv hC_cancel 1
    have hq0 : Q₂ * Λ₀' = MvPolynomial.C (α₁ : L) * R₁_F * B_v -
        MvPolynomial.C (α₂ : L) * R₂_F * B_u := by
      apply mul_left_cancel₀ hMF_ne
      have hlhs : M_F * (Q₂ * Λ₀') =
          F₁ * ((G₀ ^ (d - 1 - m_uv) * G₂) * Q₂ *
            (G₀ * kellerDualDerivation κ_inv F₁ F₂ 0 W₁ -
              W₁ * kellerDualDerivation κ_inv F₁ F₂ 0 G₀)) := by
        rw [hMF_G₂, ← hexp_split, pow_succ]
        linear_combination (G₀ ^ (d - 1 - m_uv) * G₂ * Q₂) * hΛ₀'
      have hc0₁ := congrArg (MvPolynomial.aeval ![F₁, F₂])
        (monomial_pderiv_cross_zero (L := L) p₁ p₂ r₁₁ r₁₂ (α := α₁) rfl)
      have hc0₂ := congrArg (MvPolynomial.aeval ![F₁, F₂])
        (monomial_pderiv_cross_zero (L := L) p₁ p₂ r₂₁ r₂₂ (α := α₂) rfl)
      simp only [map_mul, map_pow, MvPolynomial.aeval_X, Matrix.cons_val_zero,
        Matrix.cons_val_one, MvPolynomial.aeval_C,
        MvPolynomial.algebraMap_eq] at hc0₁ hc0₂
      dsimp only [M_F, R₁_F, R₂_F, B_v, B_u, d, m_uv, M] at hlhs hbal0 ⊢
      rw [hlhs, hbal0]
      linear_combination bivHomog (max u₀.natDegree v₀.natDegree) v₀ G₀ W₁ * hc0₁ -
        bivHomog (max u₀.natDegree v₀.natDegree) u₀ G₀ W₁ * hc0₂
    have hq1 : Q₂ * Λ₁' = MvPolynomial.C (β₁ : L) * R₁_F * B_v -
        MvPolynomial.C (β₂ : L) * R₂_F * B_u := by
      apply mul_left_cancel₀ hMF_ne
      have hlhs : M_F * (Q₂ * Λ₁') =
          F₂ * ((G₀ ^ (d - 1 - m_uv) * G₂) * Q₂ *
            (G₀ * kellerDualDerivation κ_inv F₁ F₂ 1 W₁ -
              W₁ * kellerDualDerivation κ_inv F₁ F₂ 1 G₀)) := by
        rw [hMF_G₂, ← hexp_split, pow_succ]
        linear_combination (G₀ ^ (d - 1 - m_uv) * G₂ * Q₂) * hΛ₁'
      have hc1₁ := congrArg (MvPolynomial.aeval ![F₁, F₂])
        (monomial_pderiv_cross_one (L := L) p₁ p₂ r₁₁ r₁₂ (β := β₁) rfl)
      have hc1₂ := congrArg (MvPolynomial.aeval ![F₁, F₂])
        (monomial_pderiv_cross_one (L := L) p₁ p₂ r₂₁ r₂₂ (β := β₂) rfl)
      simp only [map_mul, map_pow, MvPolynomial.aeval_X, Matrix.cons_val_zero,
        Matrix.cons_val_one, MvPolynomial.aeval_C,
        MvPolynomial.algebraMap_eq] at hc1₁ hc1₂
      dsimp only [M_F, R₁_F, R₂_F, B_v, B_u, d, m_uv, M] at hlhs hbal1 ⊢
      rw [hlhs, hbal1]
      linear_combination bivHomog (max u₀.natDegree v₀.natDegree) v₀ G₀ W₁ * hc1₁ -
        bivHomog (max u₀.natDegree v₀.natDegree) u₀ G₀ W₁ * hc1₂
    exact ⟨Λ₀', Λ₁', hΛ₀', hΛ₁', hq0, hq1⟩
  rcases hK with ⟨κ, hκ⟩
  let κ_inv : L := ↑κ⁻¹
  have hC_cancel : (MvPolynomial.C κ_inv : MvPolynomial (Fin 2) L) * jacobianBracket F₁ F₂ = 1 := by
    rw [hκ, ← MvPolynomial.C_mul]
    change (MvPolynomial.C ((↑κ⁻¹ : L) * (↑κ : L)) : MvPolynomial (Fin 2) L) = 1
    rw [Units.inv_mul, map_one]
  obtain ⟨Λ₀, Λ₁, _, _, hq0, hq1⟩ := hquot_for κ_inv hC_cancel
  have hε_C : (MvPolynomial.C (ε : L) : MvPolynomial (Fin 2) L) =
      MvPolynomial.C (α₁ : L) * MvPolynomial.C (β₂ : L) -
        MvPolynomial.C (β₁ : L) * MvPolynomial.C (α₂ : L) := by
    dsimp [ε]; push_cast; simp [map_sub, map_mul]
  have hI : Q₂ * (MvPolynomial.C (β₂ : L) * Λ₀ - MvPolynomial.C (α₂ : L) * Λ₁) =
      MvPolynomial.C (ε : L) * R₁_F * B_v := by
    rw [hε_C]; linear_combination MvPolynomial.C (β₂ : L) * hq0 - MvPolynomial.C (α₂ : L) * hq1
  have hII : Q₂ * (MvPolynomial.C (β₁ : L) * Λ₀ - MvPolynomial.C (α₁ : L) * Λ₁) =
      MvPolynomial.C (ε : L) * R₂_F * B_u := by
    rw [hε_C]; linear_combination MvPolynomial.C (β₁ : L) * hq0 - MvPolynomial.C (α₁ : L) * hq1
  have hIII : Q₂ * (MvPolynomial.C ((β₂ - β₁ : ℤ) : L) * Λ₀ -
      MvPolynomial.C ((α₂ - α₁ : ℤ) : L) * Λ₁) =
      MvPolynomial.C (ε : L) * G₂ * bivHomog d (v₀ * p - u₀ * q) G₀ W₁ := by
    have hβ_sub : (MvPolynomial.C ((β₂ - β₁ : ℤ) : L) : MvPolynomial (Fin 2) L) =
        MvPolynomial.C (β₂ : L) - MvPolynomial.C (β₁ : L) := by
      push_cast; rw [map_sub]
    have hα_sub : (MvPolynomial.C ((α₂ - α₁ : ℤ) : L) : MvPolynomial (Fin 2) L) =
        MvPolynomial.C (α₂ : L) - MvPolynomial.C (α₁ : L) := by
      push_cast; rw [map_sub]
    rw [hβ_sub, hα_sub]
    linear_combination hI - hII - MvPolynomial.C (ε : L) * hstar1
  exact ⟨G₂, Q₂, Q_γ, Λ₀, Λ₁, ⟨hMF_G₂, hG₂_ne⟩, ⟨hstar1, hrel_uv⟩,
    ⟨hQ₂_ne, hQ₂_W, hQγ_ne, hrel_G_BW₀, hQ₂_dvd_GJ⟩, hQ₂_pull,
    ⟨hBu_Qγ, hBv_Qγ⟩, hquot_for, ⟨hI, hII, hIII⟩⟩

private theorem jacobianBracket_first_pow_mul {L : Type*} [CommRing L]
    (F₁ F₂ : MvPolynomial (Fin 2) L) (m : ℕ) :
    jacobianBracket F₁ (F₁ ^ m * F₂) = F₁ ^ m * jacobianBracket F₁ F₂ := by
  have haev := jacobianBracket_aeval F₁ F₂ (X 0) ((X 0) ^ m * X 1)
  have h01 : jacobianBracket (X 0 : MvPolynomial (Fin 2) L) ((X 0) ^ m * X 1) = (X 0) ^ m := by
    unfold jacobianBracket
    have hp00 : pderiv (0 : Fin 2) (X 0 : MvPolynomial (Fin 2) L) = 1 := by simp [pderiv_X]
    have hp10 : pderiv (1 : Fin 2) (X 0 : MvPolynomial (Fin 2) L) = 0 := by simp [pderiv_X]
    have hp11 : pderiv (1 : Fin 2) (X 1 : MvPolynomial (Fin 2) L) = 1 := by simp [pderiv_X]
    rw [hp00, one_mul, hp10, zero_mul, sub_zero, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      hp11, pderiv_X_pow_of_ne_idx (by decide : (0 : Fin 2) ≠ 1) m]
    ring
  simpa only [map_mul, map_pow, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    h01, mul_comm (F₁ ^ m)] using haev

/-- **All-Multiplicity Polynomial-Inverse Blow-Down Exclusion Over Algebraically Closed Fields**:
For every multiplicity `m ≥ 1`, excludes `Ψ̃_m(U, V) = (U, V / U^m)` across **100% of
`φ ∈ Cr₂(L)`** whenever `m = 1` or `(p, q, v₀)` have no simultaneous common root `α ∈ L`. -/
theorem not_isPlanarKellerPair_of_arbitrary_preCremona_allMultiplicityAffineBlowup_algClosed
    {L : Type*} [Field L] [CharZero L] [IsAlgClosed L]
    {m : ℕ} (hm : 1 ≤ m)
    {p q u₀ v₀ au bv : Polynomial L}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v₀ = q.derivative * u₀) (hu₀ : u₀ ≠ 0)
    (hbez : au * u₀ + bv * v₀ = 1)
    (hno_triple : m = 1 ∨ ∀ α : L, p.eval α = 0 → q.eval α = 0 → v₀.eval α ≠ 0)
    (φ : FractionRing (MvPolynomial (Fin 2) L) ≃ₐ[L] FractionRing (MvPolynomial (Fin 2) L))
    {F₁ F₂ : MvPolynomial (Fin 2) L}
    (hF₁ : algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) F₁ =
      φ (sweepFieldEmbedding hwr hpar hu₀
        (laurentMonomialCremona L 1 0 (-(m : ℤ)) 1 (Or.inl (by ring))
          (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 0)))))
    (hF₂ : algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) F₂ =
      φ (sweepFieldEmbedding hwr hpar hu₀
        (laurentMonomialCremona L 1 0 (-(m : ℤ)) 1 (Or.inl (by ring))
          (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 1))))) :
    ¬ IsPlanarKellerPair F₁ F₂ := by
  rcases hno_triple with rfl | hno_root
  · simpa using not_isPlanarKellerPair_of_arbitrary_preCremona_affineBlowupPost_algClosed
      hwr hpar hu₀ hbez φ hF₁ hF₂
  by_cases hm1 : m = 1
  · subst hm1
    simpa using not_isPlanarKellerPair_of_arbitrary_preCremona_affineBlowupPost_algClosed
      hwr hpar hu₀ hbez φ hF₁ hF₂
  have hm2 : 2 ≤ m := by omega
  intro hK
  let am := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
  have hinj : Function.Injective am := IsFractionRing.injective _ _
  let Ψm := laurentMonomialCremona L 1 0 (-(m : ℤ)) 1 (Or.inl (by ring))
  have hΨ_inv0 : Ψm.symm (am (X 0)) =
      am ((X 0 : MvPolynomial (Fin 2) L) ^ 1 * (X 1) ^ 0) /
        am ((X 0 : MvPolynomial (Fin 2) L) ^ 0 * (X 1) ^ 0) := by
    change (laurentMonomialCremona L 1 0 (-(m : ℤ)) 1 (Or.inl (by ring))).symm (am (X 0)) = _
    dsimp [am]
    rw [laurentMonomialCremona_symm_X_zero]
    have h1 : ((1 : ℤ) * 1 - 0 * -(m : ℤ)) * 1 = 1 := by ring
    have h2 : -((1 : ℤ) * 1 - 0 * -(m : ℤ)) * 0 = 0 := by ring
    rw [h1, h2, zpow_one, zpow_zero]
    simp [pow_one, pow_zero]
  have hΨ_inv1 : Ψm.symm (am (X 1)) =
      am ((X 0 : MvPolynomial (Fin 2) L) ^ m * (X 1) ^ 1) /
        am ((X 0 : MvPolynomial (Fin 2) L) ^ 0 * (X 1) ^ 0) := by
    change (laurentMonomialCremona L 1 0 (-(m : ℤ)) 1 (Or.inl (by ring))).symm (am (X 1)) = _
    dsimp [am]
    rw [laurentMonomialCremona_symm_X_one]
    have h1 : -((1 : ℤ) * 1 - 0 * -(m : ℤ)) * -(m : ℤ) = (m : ℤ) := by ring
    have h2 : ((1 : ℤ) * 1 - 0 * -(m : ℤ)) * 1 = 1 := by ring
    rw [h1, h2, zpow_natCast, zpow_one]
    simp [pow_one, pow_zero]
  obtain ⟨⟨_, hm_uv_le⟩, hd_ge2_W₀, ⟨hW₀_ge, _⟩, _, _⟩ :=
    exact_velocity_wronskian_degree_laws hwr hpar hu₀ hbez
  obtain ⟨W₁, G₀, hG₀, hrel_GW_symm, hφ_w⟩ := exists_relPrime_div_rep (φ (am (X 1)))
  have hrel_GW : IsRelPrime G₀ W₁ := hrel_GW_symm.symm
  obtain ⟨G₂, Q₂, Q_γ, _, _, ⟨hMF_G₂, _⟩, _, ⟨_, hQ₂_W, _, _, _⟩, hQ₂_pull, _, hquot_for, _⟩ :=
    laurentMonomial_reducedEliminant_quotient_law hwr hpar hu₀ hbez φ Ψm 0 0 1 0 m 1
      hΨ_inv0 hΨ_inv1 hF₁ hF₂ hK hG₀ hrel_GW hφ_w
  let d := (v₀ * p - u₀ * q).natDegree
  let m_uv := max u₀.natDegree v₀.natDegree
  let W₀ := u₀ * v₀.derivative - v₀ * u₀.derivative
  have hW₀_ne : W₀ ≠ 0 := velocity_wronskian_ne_zero hwr hpar hu₀
  have hMF_one : F₁ ^ 0 * F₂ ^ 0 = (1 : MvPolynomial (Fin 2) L) := by simp
  have hd_sub_pos : 1 ≤ d - m_uv := by dsimp [d, m_uv, W₀] at hm_uv_le hd_ge2_W₀ ⊢; omega
  have hu_G₀ : IsUnit G₀ := by
    have h1 : G₀ ^ (d - m_uv) * G₂ = 1 := hMF_G₂.symm.trans hMF_one
    have hd_split : d - m_uv = 1 + (d - m_uv - 1) := by omega
    rw [hd_split, pow_add, pow_one, mul_assoc] at h1
    exact ⟨{ val := G₀, inv := G₀ ^ (d - m_uv - 1) * G₂, val_inv := h1,
             inv_val := by rw [mul_comm]; exact h1 }, rfl⟩
  obtain ⟨g₀, hg₀_ne, hG₀_C⟩ := exists_eq_C_of_isUnit_mvPoly hu_G₀
  let W : MvPolynomial (Fin 2) L := MvPolynomial.C g₀⁻¹ * W₁
  have hW₁_eq : W₁ = G₀ * W := by
    dsimp [W]
    rw [hG₀_C, ← mul_assoc, ← MvPolynomial.C_mul, mul_inv_cancel₀ hg₀_ne, map_one, one_mul]
  have hφ_W : φ (am (X 1)) = am W := by
    have hg_am : am (MvPolynomial.C g₀) ≠ 0 :=
      fun h0 => hg₀_ne (MvPolynomial.C_eq_zero.mp (hinj (h0.trans (map_zero am).symm)))
    have hinv_am : am (MvPolynomial.C g₀⁻¹) = (am (MvPolynomial.C g₀))⁻¹ := by
      apply mul_left_cancel₀ hg_am
      rw [← map_mul, ← MvPolynomial.C_mul, mul_inv_cancel₀ hg₀_ne, map_one, map_one,
        mul_inv_cancel₀ hg_am]
    dsimp [W]
    rw [hφ_w, hG₀_C, map_mul, hinv_am, div_eq_mul_inv, mul_comm]
  let k_w := W₀.natDegree - (m_uv - 1)
  have hpull := reducedEliminant_Qgamma_pullback_eq φ hW₀_ne hW₀_ge hG₀ hφ_w hQ₂_W hQ₂_pull
  dsimp only at hpull
  rw [hMF_one, map_one, map_one, mul_one] at hpull
  let Γ : MvPolynomial (Fin 2) L := - (Q_γ * G₀ ^ k_w)
  have hφ_Γ : φ (am (X 0)) = am Γ := by
    dsimp [Γ]
    have h1 : φ.symm (am (- (Q_γ * G₀ ^ k_w))) = am (X 0) := by
      rw [map_neg, map_neg, hpull, neg_neg]
    have h2 := congrArg φ h1
    rw [φ.apply_symm_apply] at h2
    exact h2.symm
  have hφ_poly : ∀ f : Polynomial L,
      φ (am (Polynomial.aeval (X 1 : MvPolynomial (Fin 2) L) f)) =
        am (Polynomial.aeval W f) := by
    intro f
    induction f using Polynomial.induction_on' with
    | add f₁ f₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
    | monomial n c =>
      simp only [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
        map_mul, map_pow, hφ_W]
      congr 1
      have hCa : am (MvPolynomial.C c) = algebraMap L _ c := by
        rw [IsScalarTower.algebraMap_apply L (MvPolynomial (Fin 2) L), MvPolynomial.algebraMap_eq]
      rw [hCa, AlgEquiv.commutes]
  have hT₁_ne : sweepT₁ p u₀ ≠ 0 := by
    intro h0
    let ev₀ : MvPolynomial (Fin 2) L →ₐ[L] Polynomial L :=
      MvPolynomial.aeval ![(0 : Polynomial L), Polynomial.X]
    let ev₁ : MvPolynomial (Fin 2) L →ₐ[L] Polynomial L :=
      MvPolynomial.aeval ![(1 : Polynomial L), Polynomial.X]
    have h_aev : ∀ (c : Polynomial L) (f : Polynomial L),
        MvPolynomial.aeval ![c, (Polynomial.X : Polynomial L)]
          (Polynomial.aeval (X 1 : MvPolynomial (Fin 2) L) f) = f := by
      intro c f
      induction f using Polynomial.induction_on' with
      | add f₁ f₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
      | monomial n a =>
        simp [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
          Polynomial.C_mul_X_pow_eq_monomial]
    have hp0 : p = 0 := by simpa [ev₀, sweepT₁, h_aev] using congrArg ev₀ h0
    have hpu0 : p + u₀ = 0 := by simpa [ev₁, sweepT₁, h_aev] using congrArg ev₁ h0
    rw [hp0, zero_add] at hpu0
    exact hu₀ hpu0
  have hT₁_pow_am_ne : (am (sweepT₁ p u₀)) ^ m ≠ 0 :=
    pow_ne_zero m (fun h0 => hT₁_ne (hinj (h0.trans (map_zero am).symm)))
  have h1_am : am F₁ = φ (am (sweepT₁ p u₀)) := by
    have h := hF₁
    change am F₁ = φ (sweepFieldEmbedding hwr hpar hu₀ (Ψm (am (X 0)))) at h
    rw [h, show Ψm (am (X 0)) = am (X 0) ^ (1 : ℤ) * am (X 1) ^ (0 : ℤ) from
      laurentMonomialCremona_X_zero L 1 0 (-(m : ℤ)) 1 (Or.inl (by ring)),
      zpow_one, zpow_zero, mul_one]
    dsimp only [am]
    rw [sweepFieldEmbedding_algebraMap]
    simp
  have hF₁_eq : F₁ = Polynomial.aeval W p + Γ * Polynomial.aeval W u₀ := by
    apply hinj
    rw [h1_am]
    simp only [sweepT₁, map_add, map_mul, hφ_Γ, hφ_poly]
  have hF₁mF₂_eq : F₁ ^ m * F₂ = Polynomial.aeval W q + Γ * Polynomial.aeval W v₀ := by
    apply hinj
    have h2 : am F₂ = φ (((am (sweepT₁ p u₀)) ^ m)⁻¹ * am (sweepT₂ q v₀)) := by
      have h := hF₂
      change am F₂ = φ (sweepFieldEmbedding hwr hpar hu₀ (Ψm (am (X 1)))) at h
      rw [h, show Ψm (am (X 1)) = am (X 0) ^ (-(m : ℤ)) * am (X 1) ^ (1 : ℤ) from
        laurentMonomialCremona_X_one L 1 0 (-(m : ℤ)) 1 (Or.inl (by ring)),
        zpow_neg, zpow_natCast, zpow_one, map_mul, map_inv₀, map_pow]
      dsimp only [am]
      rw [sweepFieldEmbedding_algebraMap, sweepFieldEmbedding_algebraMap]
      simp
    rw [map_mul, map_pow, h1_am, ← map_pow, h2, ← map_mul,
      mul_inv_cancel_left₀ hT₁_pow_am_ne]
    simp only [sweepT₂, map_add, map_mul, hφ_Γ, hφ_poly]
  rcases hK with ⟨κ, hκ⟩
  have hF₁_ne : F₁ ≠ 0 := by
    intro h0; rw [h0] at hκ
    unfold jacobianBracket at hκ
    simp only [map_zero, zero_mul, sub_self] at hκ
    exact κ.ne_zero (MvPolynomial.C_eq_zero.mp hκ.symm)
  -- Master cleared Jacobian: `C κ * F₁^m = Γ * W₀(W) * [Γ, W]`
  have hjb_FF : jacobianBracket F₁ (F₁ ^ m * F₂) = MvPolynomial.C (κ : L) * F₁ ^ m := by
    rw [jacobianBracket_first_pow_mul, hκ, mul_comm]
  have hjb_sweep := cleared_denominator_sweep_jacobian_identity
    (A := Γ) (B := (1 : MvPolynomial (Fin 2) L)) (W := W) (F₁ := F₁) (F₂ := F₁ ^ m * F₂)
    hpar (one_ne_zero : (1 : MvPolynomial (Fin 2) L) ≠ 0)
    (by rw [one_mul, one_mul, hF₁_eq]) (by rw [one_mul, one_mul, hF₁mF₂_eq])
  have hjb_1W : jacobianBracket (1 : MvPolynomial (Fin 2) L) W = 0 := by
    unfold jacobianBracket; simp
  rw [one_pow, one_mul, one_mul, hjb_1W, mul_zero, sub_zero, hjb_FF] at hjb_sweep
  -- Dual-derivation quotient identity `B_v = Q₂ * D₀(W₁) + C m * F₁^(m - 1) * B_u`
  let κ_inv : L := ↑κ⁻¹
  have hC_cancel : (MvPolynomial.C κ_inv : MvPolynomial (Fin 2) L) * jacobianBracket F₁ F₂ = 1 := by
    rw [hκ, ← MvPolynomial.C_mul]
    change (MvPolynomial.C ((↑κ⁻¹ : L) * (↑κ : L)) : MvPolynomial (Fin 2) L) = 1
    rw [Units.inv_mul, map_one]
  obtain ⟨Λ₀, _, hΛ₀_def, _, hq0, _⟩ := hquot_for κ_inv hC_cancel
  have hD₀_G₀ : kellerDualDerivation κ_inv F₁ F₂ 0 G₀ = 0 := by
    rw [hG₀_C]
    change MvPolynomial.C κ_inv * jacobianBracket (MvPolynomial.C g₀) F₂ = 0
    unfold jacobianBracket; simp
  have hΛ₀_eq : Λ₀ = F₁ * kellerDualDerivation κ_inv F₁ F₂ 0 W₁ := by
    apply mul_left_cancel₀ hG₀
    rw [hΛ₀_def, hD₀_G₀, mul_zero, sub_zero]; ring
  have hBv_ident : bivHomog m_uv v₀ G₀ W₁ =
      Q₂ * kellerDualDerivation κ_inv F₁ F₂ 0 W₁ +
        (m : MvPolynomial (Fin 2) L) * F₁ ^ (m - 1) * F₂ * bivHomog m_uv u₀ G₀ W₁ := by
    apply mul_left_cancel₀ hF₁_ne
    have hq0' : Q₂ * Λ₀ = F₁ * bivHomog m_uv v₀ G₀ W₁ -
        (m : MvPolynomial (Fin 2) L) * (F₁ ^ m * F₂ * bivHomog m_uv u₀ G₀ W₁) := by
      dsimp only [m_uv]
      have h := hq0
      norm_num at h
      linear_combination h
    have hm_split : m = 1 + (m - 1) := by omega
    have hF₁m : F₁ ^ m = F₁ * F₁ ^ (m - 1) := by
      conv_lhs => rw [hm_split]
      rw [pow_add, pow_one]
    rw [hΛ₀_eq, hF₁m] at hq0'
    linear_combination - hq0'
  -- Prove `IsUnit Γ` by showing no irreducible `π` can divide `Γ`
  have hΓ_ne : Γ ≠ 0 := by
    intro h0
    rw [h0, zero_mul, zero_mul] at hjb_sweep
    exact mul_ne_zero (MvPolynomial.C_ne_zero.mpr κ.ne_zero) (pow_ne_zero m hF₁_ne) hjb_sweep
  have hu_Γ : IsUnit Γ := by
    by_contra hnu_Γ
    obtain ⟨π, hπ, hπ_Γ⟩ := WfDvdMonoid.exists_irreducible_factor hnu_Γ hΓ_ne
    have hπ_F₁m : π ∣ F₁ ^ m := by
      have hπ_rhs : π ∣ MvPolynomial.C (κ : L) * F₁ ^ m := by
        rw [hjb_sweep]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hπ_Γ _) _
      have hnπ_κ : ¬ (π ∣ MvPolynomial.C (κ : L)) := fun hdiv =>
        hπ.not_isUnit (isUnit_of_dvd_unit hdiv (IsUnit.map MvPolynomial.C κ.isUnit))
      exact (hπ.prime.dvd_or_dvd hπ_rhs).resolve_left hnπ_κ
    have hπ_F₁ : π ∣ F₁ := hπ.prime.dvd_of_dvd_pow hπ_F₁m
    have hπ_pW : π ∣ Polynomial.aeval W p := by
      have hsub : Polynomial.aeval W p = F₁ - Γ * Polynomial.aeval W u₀ := by
        linear_combination hF₁_eq.symm
      rw [hsub]; exact dvd_sub hπ_F₁ (dvd_mul_of_dvd_left hπ_Γ _)
    have hπ_qW : π ∣ Polynomial.aeval W q := by
      have hsub : Polynomial.aeval W q = F₁ ^ m * F₂ - Γ * Polynomial.aeval W v₀ := by
        linear_combination hF₁mF₂_eq.symm
      rw [hsub]; exact dvd_sub (dvd_mul_of_dvd_left hπ_F₁m F₂) (dvd_mul_of_dvd_left hπ_Γ _)
    let g_poly := v₀ * p - u₀ * q
    have hg_ne : g_poly ≠ 0 := (natDegree_sub_mul_gt_max_of_wronskian hwr hpar hu₀).1
    have hπ_gW : π ∣ Polynomial.aeval W g_poly := by
      have hg_exp : Polynomial.aeval W g_poly =
          Polynomial.aeval W v₀ * Polynomial.aeval W p -
            Polynomial.aeval W u₀ * Polynomial.aeval W q := by
        dsimp [g_poly]; simp only [map_sub, map_mul]
      rw [hg_exp]
      exact dvd_sub (dvd_mul_of_dvd_right hπ_pW _) (dvd_mul_of_dvd_right hπ_qW _)
    obtain ⟨Sg, _, hg_fac⟩ := exists_list_linear_factors_algClosed g_poly hg_ne
    have haev_prod : ∀ S : List L,
        Polynomial.aeval W ((S.map (fun α => Polynomial.X - Polynomial.C α)).prod) =
          (S.map (fun α => W - MvPolynomial.C α)).prod := by
      intro S
      induction S with
      | nil => simp
      | cons a as ih =>
        rw [List.map_cons, List.prod_cons, map_mul, map_sub,
          Polynomial.aeval_X, Polynomial.aeval_C, MvPolynomial.algebraMap_eq, ih,
          List.map_cons, List.prod_cons]
    have hgW_fac : Polynomial.aeval W g_poly =
        MvPolynomial.C g_poly.leadingCoeff *
          (Sg.map (fun α => W - MvPolynomial.C α)).prod := by
      conv_lhs => rw [hg_fac]
      rw [map_mul, Polynomial.aeval_C, MvPolynomial.algebraMap_eq, haev_prod Sg]
    rw [hgW_fac] at hπ_gW
    have hnπ_lc : ¬ (π ∣ MvPolynomial.C g_poly.leadingCoeff) := fun hdiv =>
      hπ.not_isUnit (isUnit_of_dvd_unit hdiv
        (IsUnit.map MvPolynomial.C (Ne.isUnit (Polynomial.leadingCoeff_ne_zero.mpr hg_ne))))
    have hπ_prod : π ∣ (Sg.map (fun α => W - MvPolynomial.C α)).prod :=
      (hπ.prime.dvd_or_dvd hπ_gW).resolve_left hnπ_lc
    obtain ⟨L_f, hLf_mem, hπ_Lf⟩ := hπ.prime.exists_mem_multiset_dvd
      (by simpa using hπ_prod : π ∣ (Multiset.ofList (Sg.map (fun α => W - MvPolynomial.C α))).prod)
    rw [Multiset.mem_coe, List.mem_map] at hLf_mem
    rcases hLf_mem with ⟨α, _, rfl⟩
    have hdvd_eval : ∀ f : Polynomial L, π ∣ Polynomial.aeval W f → f.eval α = 0 := by
      intro f hπ_fW
      have hroot : Polynomial.IsRoot (f - Polynomial.C (f.eval α)) α := by simp [Polynomial.IsRoot]
      obtain ⟨qf, hqf⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
      have hπ_diff : π ∣ (Polynomial.aeval W f - MvPolynomial.C (f.eval α)) := by
        refine dvd_trans hπ_Lf ⟨Polynomial.aeval W qf, ?_⟩
        simpa only [map_sub, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
          MvPolynomial.algebraMap_eq] using congrArg (Polynomial.aeval W) hqf
      have hπ_C : π ∣ MvPolynomial.C (f.eval α) := by
        have hc_eq : MvPolynomial.C (f.eval α) =
            Polynomial.aeval W f - (Polynomial.aeval W f - MvPolynomial.C (f.eval α)) := by ring
        rw [hc_eq]; exact dvd_sub hπ_fW hπ_diff
      by_contra hne
      exact hπ.not_isUnit (isUnit_of_dvd_unit hπ_C (IsUnit.map MvPolynomial.C (Ne.isUnit hne)))
    have hp_α : p.eval α = 0 := hdvd_eval p hπ_pW
    have hq_α : q.eval α = 0 := hdvd_eval q hπ_qW
    have hπ_Qγ : π ∣ Q_γ := by
      have hπ_neg : π ∣ Q_γ * G₀ ^ k_w := by
        have h : - Γ = Q_γ * G₀ ^ k_w := by dsimp [Γ]; ring
        rw [← h]; exact dvd_neg.mpr hπ_Γ
      have hnπ_Gk : ¬ (π ∣ G₀ ^ k_w) := fun hdiv =>
        hπ.not_isUnit (isUnit_of_dvd_unit hdiv (hu_G₀.pow k_w))
      exact (hπ.prime.dvd_or_dvd hπ_neg).resolve_right hnπ_Gk
    have hπ_Q₂ : π ∣ Q₂ := by rw [hQ₂_W]; exact dvd_mul_of_dvd_right hπ_Qγ _
    have hπ_F₁m1 : π ∣ F₁ ^ (m - 1) := by
      have hm1_split : m - 1 = 1 + (m - 2) := by omega
      rw [hm1_split, pow_add, pow_one]
      exact dvd_mul_of_dvd_left hπ_F₁ _
    have hπ_Bv : π ∣ bivHomog m_uv v₀ G₀ W₁ := by
      rw [hBv_ident]
      exact dvd_add (dvd_mul_of_dvd_left hπ_Q₂ _)
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hπ_F₁m1 _) _) _)
    have hπ_W₁_lin : π ∣ (W₁ - MvPolynomial.C α * G₀) := by
      rw [show W₁ - MvPolynomial.C α * G₀ = G₀ * (W - MvPolynomial.C α) by rw [hW₁_eq]; ring]
      exact dvd_mul_of_dvd_right hπ_Lf G₀
    have hπ_Bv_mod := dvd_trans hπ_W₁_lin
      (bivHomog_mod_linear_factor m_uv v₀ (le_max_right _ _) G₀ W₁ α)
    have hπ_Cv : π ∣ MvPolynomial.C (v₀.eval α) * G₀ ^ m_uv := by
      rw [show MvPolynomial.C (v₀.eval α) * G₀ ^ m_uv = bivHomog m_uv v₀ G₀ W₁ -
        (bivHomog m_uv v₀ G₀ W₁ - MvPolynomial.C (v₀.eval α) * G₀ ^ m_uv) by ring]
      exact dvd_sub hπ_Bv hπ_Bv_mod
    have hv_α : v₀.eval α = 0 := by
      by_contra hne
      exact hπ.not_isUnit (isUnit_of_dvd_unit hπ_Cv
        ((IsUnit.map MvPolynomial.C (Ne.isUnit hne)).mul (hu_G₀.pow m_uv)))
    exact hno_root α hp_α hq_α hv_α
  obtain ⟨γ₀, _, hΓ_C⟩ := exists_eq_C_of_isUnit_mvPoly hu_Γ
  have hCa : am (MvPolynomial.C γ₀) = algebraMap L _ γ₀ := by
    rw [IsScalarTower.algebraMap_apply L (MvPolynomial (Fin 2) L), MvPolynomial.algebraMap_eq]
  have hX0_C : (X 0 : MvPolynomial (Fin 2) L) = MvPolynomial.C γ₀ := by
    apply hinj
    have h1 := congrArg φ.symm hφ_Γ
    rw [φ.symm_apply_apply, hΓ_C, hCa, AlgEquiv.commutes, ← hCa] at h1; exact h1
  have he0 := congrArg (MvPolynomial.aeval ![(0 : L), 0]) hX0_C
  have he1 := congrArg (MvPolynomial.aeval ![(1 : L), 0]) hX0_C
  simp only [MvPolynomial.aeval_X, Matrix.cons_val_zero, MvPolynomial.aeval_C] at he0 he1
  exact zero_ne_one (he0.trans he1.symm)

private theorem pderiv_map_mvPoly_lm {K L : Type*} [CommRing K] [CommRing L] (iKL : K →+* L)
    (i : Fin 2) (P : MvPolynomial (Fin 2) K) :
    MvPolynomial.pderiv i (MvPolynomial.map iKL P) = MvPolynomial.map iKL (MvPolynomial.pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.map_C, pderiv_C, pderiv_C, map_zero]
  | add P₁ P₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂, map_add, map_add]
  | mul_X P₁ j ih =>
    rw [map_mul, MvPolynomial.map_X, Derivation.leibniz, Derivation.leibniz, map_add,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, map_mul, map_mul, MvPolynomial.map_X, ih]
    by_cases hij : j = i
    · subst hij; simp [pderiv_X]
    · simp [pderiv_X, hij]

private theorem map_aeval_X_poly_lm {K L : Type*} [CommRing K] [CommRing L] (iKL : K →+* L)
    (j : Fin 2) (f : Polynomial K) :
    MvPolynomial.map iKL (Polynomial.aeval (X j : MvPolynomial (Fin 2) K) f) =
      Polynomial.aeval (X j : MvPolynomial (Fin 2) L) (f.map iKL) := by
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂, Polynomial.map_add, map_add]
  | monomial n c =>
    rw [Polynomial.aeval_monomial, Polynomial.map_monomial, Polynomial.aeval_monomial]
    simp [MvPolynomial.algebraMap_eq]

/-- **General-Field All-Multiplicity Polynomial-Inverse Blow-Down Exclusion (`Ψ̃_m(U, V) =
(U, V / U^m)`, `m ≥ 1`)**:
Excludes **100% of `φ ∈ Cr₂(K)`** composed with `Ψ̃_m` across any characteristic-zero field `K`
whenever `m = 1 ∨ v ∣ u ∨ IsCoprime p q ∨ IsCoprime p v ∨ IsCoprime q v`. -/
theorem not_isPlanarKellerPair_of_arbitrary_preCremona_allMultiplicityAffineBlowup
    {K : Type*} [Field K] [CharZero K]
    {m : ℕ} (hm : 1 ≤ m)
    {p q u v : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0)
    (hcond : m = 1 ∨ v ∣ u ∨ IsCoprime p q ∨ IsCoprime p v ∨ IsCoprime q v)
    (φ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    {F₁ F₂ : MvPolynomial (Fin 2) K}
    (hF₁ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₁ =
      φ (sweepFieldEmbedding hwr hpar hu
        (laurentMonomialCremona K 1 0 (-(m : ℤ)) 1 (Or.inl (by ring))
          (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)))))
    (hF₂ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₂ =
      φ (sweepFieldEmbedding hwr hpar hu
        (laurentMonomialCremona K 1 0 (-(m : ℤ)) 1 (Or.inl (by ring))
          (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1))))) :
    ¬ IsPlanarKellerPair F₁ F₂ := by
  intro hK
  let amK := algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
  let L := AlgebraicClosure K
  let iKL : K →+* L := algebraMap K L
  let amL := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
  let pL := p.map iKL
  let qL := q.map iKL
  let uL := u.map iKL
  let vL := v.map iKL
  have hwrL : pL.derivative * qL.derivative.derivative ≠
      qL.derivative * pL.derivative.derivative := by
    intro h0; apply hwr
    apply Polynomial.map_injective iKL iKL.injective
    simpa only [pL, qL, Polynomial.derivative_map, Polynomial.map_mul] using h0
  have hparL : pL.derivative * vL = qL.derivative * uL := by
    dsimp only [pL, qL, uL, vL]
    rw [Polynomial.derivative_map, Polynomial.derivative_map,
      ← Polynomial.map_mul, ← Polynomial.map_mul, hpar]
  have huL : uL ≠ 0 := fun h0 =>
    hu (Polynomial.map_injective iKL iKL.injective (h0.trans (Polynomial.map_zero iKL).symm))
  let φL := baseChangeCremona iKL φ
  have hsweep_comm : ∀ z : FractionRing (MvPolynomial (Fin 2) K),
      sweepFieldEmbedding hwrL hparL huL (baseChangeFracHom iKL z) =
        baseChangeFracHom iKL (sweepFieldEmbedding hwr hpar hu z) := by
    let hom1 : FractionRing (MvPolynomial (Fin 2) K) →+* FractionRing (MvPolynomial (Fin 2) L) :=
      (sweepFieldEmbedding hwrL hparL huL).toRingHom.comp (baseChangeFracHom iKL)
    let hom2 : FractionRing (MvPolynomial (Fin 2) K) →+* FractionRing (MvPolynomial (Fin 2) L) :=
      (baseChangeFracHom iKL).comp (sweepFieldEmbedding hwr hpar hu).toRingHom
    have heq : hom1 = hom2 := by
      apply IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial (Fin 2) K))
      apply MvPolynomial.ringHom_ext
      · intro c_s
        change sweepFieldEmbedding hwrL hparL huL
            (baseChangeFracHom iKL (amK (MvPolynomial.C c_s))) =
          baseChangeFracHom iKL (sweepFieldEmbedding hwr hpar hu (amK (MvPolynomial.C c_s)))
        rw [baseChangeFracHom_algebraMap, MvPolynomial.map_C,
          sweepFieldEmbedding_algebraMap, sweepFieldEmbedding_algebraMap,
          MvPolynomial.aeval_C, MvPolynomial.aeval_C,
          MvPolynomial.algebraMap_eq, MvPolynomial.algebraMap_eq,
          baseChangeFracHom_algebraMap, MvPolynomial.map_C]
      · intro i
        change sweepFieldEmbedding hwrL hparL huL (baseChangeFracHom iKL (amK (X i))) =
          baseChangeFracHom iKL (sweepFieldEmbedding hwr hpar hu (amK (X i)))
        rw [baseChangeFracHom_algebraMap, MvPolynomial.map_X,
          sweepFieldEmbedding_algebraMap, sweepFieldEmbedding_algebraMap,
          baseChangeFracHom_algebraMap]
        rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
        · simp only [MvPolynomial.aeval_X, Matrix.cons_val_zero, sweepT₁,
            map_add, map_mul, MvPolynomial.map_X, map_aeval_X_poly_lm]; rfl
        · simp only [MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero, sweepT₂,
            map_add, map_mul, MvPolynomial.map_X, map_aeval_X_poly_lm]; rfl
    exact fun z => congrArg (fun ψ => ψ z) heq
  let ΨK := laurentMonomialCremona K 1 0 (-(m : ℤ)) 1 (Or.inl (by ring))
  let ΨL := laurentMonomialCremona L 1 0 (-(m : ℤ)) 1 (Or.inl (by ring))
  have hΨ0_bc : baseChangeFracHom iKL (ΨK (amK (X 0))) = ΨL (amL (X 0)) := by
    dsimp [ΨK, ΨL, amK, amL]
    rw [laurentMonomialCremona_X_zero, laurentMonomialCremona_X_zero,
      map_mul, map_zpow₀, map_zpow₀, baseChangeFracHom_algebraMap, baseChangeFracHom_algebraMap,
      MvPolynomial.map_X, MvPolynomial.map_X]
  have hΨ1_bc : baseChangeFracHom iKL (ΨK (amK (X 1))) = ΨL (amL (X 1)) := by
    dsimp [ΨK, ΨL, amK, amL]
    rw [laurentMonomialCremona_X_one, laurentMonomialCremona_X_one,
      map_mul, map_zpow₀, map_zpow₀, baseChangeFracHom_algebraMap, baseChangeFracHom_algebraMap,
      MvPolynomial.map_X, MvPolynomial.map_X]
  have hKL : IsPlanarKellerPair (MvPolynomial.map iKL F₁) (MvPolynomial.map iKL F₂) := by
    rcases hK with ⟨uK, huK⟩
    refine ⟨Units.map iKL.toMonoidHom uK, ?_⟩
    have hmap_jb :
        jacobianBracket (MvPolynomial.map iKL F₁) (MvPolynomial.map iKL F₂) =
          MvPolynomial.map iKL (jacobianBracket F₁ F₂) := by
      unfold jacobianBracket
      rw [pderiv_map_mvPoly_lm, pderiv_map_mvPoly_lm,
        pderiv_map_mvPoly_lm, pderiv_map_mvPoly_lm,
        map_sub, map_mul, map_mul]
    rw [hmap_jb, huK, MvPolynomial.map_C]; rfl
  obtain ⟨d, u₀, v₀, au, bv, hd_ne, hu₀, huL_eq, hvL_eq, hpar₀, hbez⟩ :=
    exists_primitive_velocity hparL huL
  have hno_triple : m = 1 ∨ ∀ α : L, pL.eval α = 0 → qL.eval α = 0 → v₀.eval α ≠ 0 := by
    rcases hcond with hm1 | hvu | hpq | hpv | hqv
    · exact Or.inl hm1
    · refine Or.inr (fun α _ _ hv₀_α => ?_)
      rcases hvu with ⟨h_q, hh_q⟩
      have hu₀_eq : u₀ = v₀ * h_q.map iKL := by
        apply mul_left_cancel₀ hd_ne
        calc d * u₀ = uL := huL_eq.symm
          _ = vL * h_q.map iKL := by dsimp [uL, vL]; rw [hh_q, Polynomial.map_mul]
          _ = d * (v₀ * h_q.map iKL) := by rw [hvL_eq]; ring
      have hbez_α := congrArg (Polynomial.eval α) hbez
      rw [hu₀_eq] at hbez_α
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one,
        hv₀_α, zero_mul, mul_zero, add_zero] at hbez_α
      exact zero_ne_one hbez_α
    · refine Or.inr (fun α hp_α hq_α _ => ?_)
      rcases hpq with ⟨sp, sq, hspq⟩
      have hL := congrArg (fun f => (f.map iKL).eval α) hspq
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one] at hL
      change (sp.map iKL).eval α * pL.eval α + (sq.map iKL).eval α * qL.eval α = 1 at hL
      rw [hp_α, hq_α, mul_zero, mul_zero, add_zero] at hL
      exact zero_ne_one hL
    · refine Or.inr (fun α hp_α _ hv₀_α => ?_)
      rcases hpv with ⟨sp, sv, hspv⟩
      have hL := congrArg (fun f => (f.map iKL).eval α) hspv
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one] at hL
      change (sp.map iKL).eval α * pL.eval α + (sv.map iKL).eval α * vL.eval α = 1 at hL
      have hvL_α : vL.eval α = 0 := by
        rw [hvL_eq, Polynomial.eval_mul, hv₀_α, mul_zero]
      rw [hp_α, hvL_α, mul_zero, mul_zero, add_zero] at hL
      exact zero_ne_one hL
    · refine Or.inr (fun α _ hq_α hv₀_α => ?_)
      rcases hqv with ⟨sq, sv, hsqv⟩
      have hL := congrArg (fun f => (f.map iKL).eval α) hsqv
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one] at hL
      change (sq.map iKL).eval α * qL.eval α + (sv.map iKL).eval α * vL.eval α = 1 at hL
      have hvL_α : vL.eval α = 0 := by
        rw [hvL_eq, Polynomial.eval_mul, hv₀_α, mul_zero]
      rw [hq_α, hvL_α, mul_zero, mul_zero, add_zero] at hL
      exact zero_ne_one hL
  let φL' := (velocityScalingCremona d hd_ne).trans φL
  have hFL₁ : amL (MvPolynomial.map iKL F₁) =
      φL' (sweepFieldEmbedding hwrL hpar₀ hu₀ (ΨL (amL (X 0)))) := by
    change amL (MvPolynomial.map iKL F₁) =
      φL (velocityScalingCremona d hd_ne (sweepFieldEmbedding hwrL hpar₀ hu₀ (ΨL (amL (X 0)))))
    rw [← sweepFieldEmbedding_eq_velocityScalingCremona_comp hwrL hparL huL hd_ne hu₀
        huL_eq hvL_eq hpar₀,
      ← hΨ0_bc, hsweep_comm,
      show φL (baseChangeFracHom iKL _) = baseChangeFracHom iKL (φ _) from
        baseChangeCremona_fracHom iKL φ _,
      ← hF₁, baseChangeFracHom_algebraMap]
  have hFL₂ : amL (MvPolynomial.map iKL F₂) =
      φL' (sweepFieldEmbedding hwrL hpar₀ hu₀ (ΨL (amL (X 1)))) := by
    change amL (MvPolynomial.map iKL F₂) =
      φL (velocityScalingCremona d hd_ne (sweepFieldEmbedding hwrL hpar₀ hu₀ (ΨL (amL (X 1)))))
    rw [← sweepFieldEmbedding_eq_velocityScalingCremona_comp hwrL hparL huL hd_ne hu₀
        huL_eq hvL_eq hpar₀,
      ← hΨ1_bc, hsweep_comm,
      show φL (baseChangeFracHom iKL _) = baseChangeFracHom iKL (φ _) from
        baseChangeCremona_fracHom iKL φ _,
      ← hF₂, baseChangeFracHom_algebraMap]
  exact not_isPlanarKellerPair_of_arbitrary_preCremona_allMultiplicityAffineBlowup_algClosed
    hm hwrL hpar₀ hu₀ hbez hno_triple φL' hFL₁ hFL₂ hKL

end

end TruthMines.PlanarJacobianCremona
