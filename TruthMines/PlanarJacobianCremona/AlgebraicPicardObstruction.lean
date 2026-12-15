import TruthMines.PlanarJacobianCremona.AllDepthPolyInverseAndBranchContraction

/-!
# Elementary Algebraic Two-Value Picard Lemma and Scylla–Charybdis Squared-Factor Obstruction

This compact module formalizes — using **100% unconditional polynomial and UFD algebra with zero
algebro-geometric axioms** — the affine-plane regular-unit (two-value algebraic Picard) and
Scylla–Charybdis squared-factor pullback obstructions for arbitrary-depth two-sided plane Cremona
compositions `F = Ψ ∘ T ∘ Φ` (`Φ, Ψ ∈ Cr₂(K)`):

1. **Elementary Algebraic Two-Value Picard Lemma on `K(x, y)`
   (`isUnit_pair_of_two_unit_linear_combinations`,
    `eq_algebraMap_of_two_unit_linear_combinations_frac`,
    `eq_algebraMap_of_omits_two_values_frac`)**:
   Over any field `K`, if `z = am P / am Q ∈ K(x, y)` (`Q ≠ 0`) admits two non-proportional
   scalar combinations `C a₁ * P + C b₁ * Q` and `C a₂ * P + C b₂ * Q` (`a₁ b₂ - b₁ a₂ ≠ 0`) that
   are units in `K[x, y]` (in particular, if a lowest-terms rational function omits two distinct
   values `a ≠ b` on `𝔸²_K` in the UFD sense `IsUnit (P - C a * Q)` and `IsUnit (P - C b * Q)`),
   then both `P` and `Q` are nonzero constants in `K` and `z = algebraMap K _ c` is constant.

2. **Universal Scylla–Charybdis Squared-Factor Pullback Obstruction
   (`not_isPlanarKellerPair_of_two_squarefree_pullback_sq_dvd`)**:
   Over any characteristic-zero field `K`, if `H₁, H₂ ∈ K[u₁, u₂]` are squarefree and a
   non-constant rational function `z = am P / am Q ∈ K(x, y)` (`Q ≠ 0`, `IsRelPrime P Q`) satisfies
   `(C a₁ * P + C b₁ * Q)² ∣ H₁(F₁, F₂) * Q ^ k₁` and
   `(C a₂ * P + C b₂ * Q)² ∣ H₂(F₁, F₂) * Q ^ k₂` with `a₁ ≠ 0`, `a₂ ≠ 0`, and
   `a₁ b₂ - b₁ a₂ ≠ 0`, then `(F₁, F₂)` is **never** a planar Keller pair.

3. **Unconditional All-Pre-Cremona Exclusion of the 3-Stage Adversarial Cremona Map `Ψ_titan`
   (`titanThreeStageAdversarialCremona`, `titanThreeStageAdversarialCremona_witness`,
    `not_isPlanarKellerPair_of_arbitrary_preCremona_titanThreeStagePost`)**:
   Constructs the 3-stage `monomial ∘ polynomial_automorphism ∘ monomial` Cremona transformation
   `Ψ_titan ∈ Cr₂(K)` (`M = u₁⁹`, `R₁ = u₁⁴ u₂² H₁`, `R₂ = u₂³ H₁²`,
   `H₁ = u₁⁴ + 3 u₁ u₂² - 6 u₂³`, which has non-squarefree denominator `u₁⁹`, non-unit `numJac` of
   degree `28`, genus-`0` contracted curve `{H₁ = 0}`, and 1-place-at-infinity weighted `(3, 4)`
   leading binomial `u₁⁴ - 6 u₂³` on both odd discriminant factors `H₁` and `H₂ = 9 H₁ - u₁³`),
   and unconditionally excludes `Ψ_titan ∘ T ∘ Φ` for **100% of arbitrary-depth `Φ ∈ Cr₂(K)`**.
-/

set_option autoImplicit false

namespace TruthMines.PlanarJacobianCremona

open MvPolynomial TruthMines.JacobianConjecture

noncomputable section

/-! ### 1. Elementary Algebraic Two-Value Picard Lemma on `K(x, y)` -/

/-- If two non-proportional `K`-linear combinations `C a₁ * P + C b₁ * Q` and `C a₂ * P + C b₂ * Q`
(`a₁ * b₂ - b₁ * a₂ ≠ 0`) are units in `K[x, y]`, then `P` and `Q` are both constant polynomials
`C c_P, C c_Q` in `K[x, y]`. -/
theorem eq_C_pair_of_two_unit_linear_combinations
    {K : Type*} [Field K]
    {P Q : MvPolynomial (Fin 2) K}
    {a₁ b₁ a₂ b₂ : K} (hdet : a₁ * b₂ - b₁ * a₂ ≠ 0)
    (hu₁ : IsUnit (MvPolynomial.C a₁ * P + MvPolynomial.C b₁ * Q))
    (hu₂ : IsUnit (MvPolynomial.C a₂ * P + MvPolynomial.C b₂ * Q)) :
    (∃ cP : K, P = MvPolynomial.C cP) ∧ (∃ cQ : K, Q = MvPolynomial.C cQ) := by
  rcases exists_eq_C_of_isUnit_mvPoly hu₁ with ⟨u₁, _, heq₁⟩
  rcases exists_eq_C_of_isUnit_mvPoly hu₂ with ⟨u₂, _, heq₂⟩
  let δ := a₁ * b₂ - b₁ * a₂
  have hP_scaled : MvPolynomial.C δ * P = MvPolynomial.C (b₂ * u₁ - b₁ * u₂) := by
    have h1 := congrArg (fun z => MvPolynomial.C b₂ * z) heq₁
    have h2 := congrArg (fun z => MvPolynomial.C b₁ * z) heq₂
    dsimp only [δ]
    simp only [map_sub, map_mul]
    linear_combination h1 - h2
  have hQ_scaled : MvPolynomial.C δ * Q = MvPolynomial.C (a₁ * u₂ - a₂ * u₁) := by
    have h1 := congrArg (fun z => MvPolynomial.C a₂ * z) heq₁
    have h2 := congrArg (fun z => MvPolynomial.C a₁ * z) heq₂
    dsimp only [δ]
    simp only [map_sub, map_mul]
    linear_combination h2 - h1
  refine ⟨⟨δ⁻¹ * (b₂ * u₁ - b₁ * u₂), ?_⟩, ⟨δ⁻¹ * (a₁ * u₂ - a₂ * u₁), ?_⟩⟩
  · have hm := congrArg (fun z => MvPolynomial.C δ⁻¹ * z) hP_scaled
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hdet, map_one, one_mul, ← map_mul] at hm
    exact hm
  · have hm := congrArg (fun z => MvPolynomial.C δ⁻¹ * z) hQ_scaled
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hdet, map_one, one_mul, ← map_mul] at hm
    exact hm

/-- **Rational-Function Algebraic Two-Value Picard Lemma**:
if `z = am P / am Q ∈ K(x, y)` (`Q ≠ 0`) admits two non-proportional `K`-linear combinations
`C a₁ * P + C b₁ * Q` and `C a₂ * P + C b₂ * Q` (`a₁ * b₂ - b₁ * a₂ ≠ 0`) that are units in
`K[x, y]`, then `z` is a constant `algebraMap K _ c`. -/
theorem eq_algebraMap_of_two_unit_linear_combinations_frac
    {K : Type*} [Field K]
    {z : FractionRing (MvPolynomial (Fin 2) K)}
    {P Q : MvPolynomial (Fin 2) K} (hQ : Q ≠ 0)
    (hz : z = algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) P /
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) Q)
    {a₁ b₁ a₂ b₂ : K} (hdet : a₁ * b₂ - b₁ * a₂ ≠ 0)
    (hu₁ : IsUnit (MvPolynomial.C a₁ * P + MvPolynomial.C b₁ * Q))
    (hu₂ : IsUnit (MvPolynomial.C a₂ * P + MvPolynomial.C b₂ * Q)) :
    ∃ c : K, z = algebraMap K (FractionRing (MvPolynomial (Fin 2) K)) c := by
  obtain ⟨⟨cP, rfl⟩, ⟨cQ, rfl⟩⟩ := eq_C_pair_of_two_unit_linear_combinations hdet hu₁ hu₂
  have hcQ : cQ ≠ 0 := fun h0 => hQ (by rw [h0, map_zero])
  refine ⟨cP / cQ, ?_⟩
  rw [hz, map_div₀]
  have hC : ∀ a : K,
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
        (MvPolynomial.C a) =
      algebraMap K (FractionRing (MvPolynomial (Fin 2) K)) a := fun a => by
    rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 2) K), MvPolynomial.algebraMap_eq]
  rw [hC, hC]

/-- **Classic Two-Value Omitted-Value Picard Form**:
if `z = am P / am Q ∈ K(x, y)` (`Q ≠ 0`) satisfies `IsUnit (P - C a * Q)` and
`IsUnit (P - C b * Q)` for `a ≠ b` in `K`, then `z` is constant. -/
theorem eq_algebraMap_of_omits_two_values_frac
    {K : Type*} [Field K]
    {z : FractionRing (MvPolynomial (Fin 2) K)}
    {P Q : MvPolynomial (Fin 2) K} (hQ : Q ≠ 0)
    (hz : z = algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) P /
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) Q)
    {a b : K} (hab : a ≠ b)
    (hua : IsUnit (P - MvPolynomial.C a * Q))
    (hub : IsUnit (P - MvPolynomial.C b * Q)) :
    ∃ c : K, z = algebraMap K (FractionRing (MvPolynomial (Fin 2) K)) c := by
  have hdet : (1 : K) * (-b) - (-a) * 1 ≠ 0 := by
    have hrew : (1 : K) * (-b) - (-a) * 1 = a - b := by ring
    rw [hrew]; exact sub_ne_zero.mpr hab
  have hu₁ : IsUnit (MvPolynomial.C (1 : K) * P + MvPolynomial.C (-a) * Q) := by
    simpa [map_one, map_neg, sub_eq_add_neg] using hua
  have hu₂ : IsUnit (MvPolynomial.C (1 : K) * P + MvPolynomial.C (-b) * Q) := by
    simpa [map_one, map_neg, sub_eq_add_neg] using hub
  exact eq_algebraMap_of_two_unit_linear_combinations_frac hQ hz hdet hu₁ hu₂

/-! ### 2. Universal Scylla–Charybdis Squared-Factor Pullback Obstruction -/

/-- If `IsRelPrime P Q` (`Q ≠ 0`), `a ≠ 0`, `Squarefree H`, and
`(C a * P + C b * Q)² ∣ H * Q ^ k`, then `C a * P + C b * Q` is a unit in `K[x, y]`. -/
theorem isUnit_linear_comb_of_sq_dvd_squarefree_mul_pow
    {K : Type*} [Field K]
    {P Q H : MvPolynomial (Fin 2) K} (hQ : Q ≠ 0) (hrel : IsRelPrime P Q)
    (hsqH : Squarefree H) {a b : K} (ha : a ≠ 0) {k : ℕ}
    (hdvd : (MvPolynomial.C a * P + MvPolynomial.C b * Q) ^ 2 ∣ H * Q ^ k) :
    IsUnit (MvPolynomial.C a * P + MvPolynomial.C b * Q) := by
  let L_ab := MvPolynomial.C a * P + MvPolynomial.C b * Q
  change IsUnit L_ab
  by_contra hnu
  have hH_ne : H ≠ 0 := fun h0 => not_squarefree_zero (h0 ▸ hsqH)
  have hQk_ne : Q ^ k ≠ 0 := pow_ne_zero k hQ
  have hL_ne : L_ab ≠ 0 := by
    intro h0
    have hsq0 : L_ab ^ 2 = 0 := by rw [h0]; ring
    exact mul_ne_zero hH_ne hQk_ne (zero_dvd_iff.mp (hsq0 ▸ hdvd))
  obtain ⟨ϖ, hϖ_irr, hϖ_L⟩ := WfDvdMonoid.exists_irreducible_factor hnu hL_ne
  have hnot_ϖ_Q : ¬ (ϖ ∣ Q) := by
    intro hϖQ
    have hϖ_aP : ϖ ∣ MvPolynomial.C a * P := by
      have hrew : MvPolynomial.C a * P = L_ab - MvPolynomial.C b * Q := by
        dsimp only [L_ab]; ring
      rw [hrew]; exact dvd_sub hϖ_L (dvd_mul_of_dvd_right hϖQ _)
    have hϖP : ϖ ∣ P := by
      have hrew : P = MvPolynomial.C a⁻¹ * (MvPolynomial.C a * P) := by
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul]
      rw [hrew]; exact dvd_mul_of_dvd_right hϖ_aP _
    exact hϖ_irr.not_isUnit (hrel hϖP hϖQ)
  have hnot_ϖ_Qk : ¬ (ϖ ∣ Q ^ k) :=
    fun hp => hnot_ϖ_Q (hϖ_irr.prime.dvd_of_dvd_pow hp)
  have hϖ_sq : ϖ * ϖ ∣ H * Q ^ k := by
    have hL2 : L_ab ^ 2 = L_ab * L_ab := sq L_ab
    exact dvd_trans (hL2 ▸ mul_dvd_mul hϖ_L hϖ_L) hdvd
  rcases hϖ_sq with ⟨S, hS⟩
  have hϖ_H : ϖ ∣ H :=
    (hϖ_irr.prime.dvd_or_dvd ⟨ϖ * S, by linear_combination hS⟩).resolve_right hnot_ϖ_Qk
  rcases hϖ_H with ⟨H', rfl⟩
  have hcancel : H' * Q ^ k = ϖ * S :=
    mul_left_cancel₀ hϖ_irr.ne_zero (by linear_combination hS)
  have hϖ_H' : ϖ ∣ H' :=
    (hϖ_irr.prime.dvd_or_dvd ⟨S, hcancel⟩).resolve_right hnot_ϖ_Qk
  exact hϖ_irr.not_isUnit (hsqH ϖ (mul_dvd_mul_left ϖ hϖ_H'))

/-- **Universal Scylla–Charybdis Squared-Factor Pullback Obstruction**:
over any characteristic-zero field `K`, if `H₁, H₂ ∈ K[u₁, u₂]` are squarefree and a non-constant
rational function `z ∈ K(x, y)` (`∀ c : K, z ≠ algebraMap K _ c`) with lowest-terms representation
`z = am P / am Q` (`Q ≠ 0`, `IsRelPrime P Q`) satisfies
`(C a₁ * P + C b₁ * Q)² ∣ H₁(F₁, F₂) * Q ^ k₁` and
`(C a₂ * P + C b₂ * Q)² ∣ H₂(F₁, F₂) * Q ^ k₂` (`a₁ ≠ 0, a₂ ≠ 0, a₁ b₂ - b₁ a₂ ≠ 0`), then
`(F₁, F₂)` is **never** a planar Keller pair. -/
theorem not_isPlanarKellerPair_of_two_squarefree_pullback_sq_dvd
    {K : Type*} [Field K] [CharZero K]
    {F₁ F₂ H₁ H₂ P Q : MvPolynomial (Fin 2) K}
    {z : FractionRing (MvPolynomial (Fin 2) K)}
    (hH₁ : Squarefree H₁) (hH₂ : Squarefree H₂)
    (hz_nc : ∀ c : K, z ≠ algebraMap K (FractionRing (MvPolynomial (Fin 2) K)) c)
    (hQ : Q ≠ 0) (hrel : IsRelPrime P Q)
    (hz_rep : z = algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) P /
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) Q)
    {a₁ b₁ a₂ b₂ : K} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hdet : a₁ * b₂ - b₁ * a₂ ≠ 0)
    {k₁ k₂ : ℕ}
    (hdvd₁ : (MvPolynomial.C a₁ * P + MvPolynomial.C b₁ * Q) ^ 2 ∣
      MvPolynomial.aeval ![F₁, F₂] H₁ * Q ^ k₁)
    (hdvd₂ : (MvPolynomial.C a₂ * P + MvPolynomial.C b₂ * Q) ^ 2 ∣
      MvPolynomial.aeval ![F₁, F₂] H₂ * Q ^ k₂) :
    ¬ IsPlanarKellerPair F₁ F₂ := by
  intro hK
  have hsq₁ : Squarefree (MvPolynomial.aeval ![F₁, F₂] H₁) :=
    squarefree_aeval_of_squarefree hK hH₁
  have hsq₂ : Squarefree (MvPolynomial.aeval ![F₁, F₂] H₂) :=
    squarefree_aeval_of_squarefree hK hH₂
  have hu₁ := isUnit_linear_comb_of_sq_dvd_squarefree_mul_pow hQ hrel hsq₁ ha₁ hdvd₁
  have hu₂ := isUnit_linear_comb_of_sq_dvd_squarefree_mul_pow hQ hrel hsq₂ ha₂ hdvd₂
  obtain ⟨c, hc⟩ := eq_algebraMap_of_two_unit_linear_combinations_frac hQ hz_rep hdet hu₁ hu₂
  exact hz_nc c hc

/-! ### 3. Unconditional All-Pre-Cremona Exclusion of the 3-Stage Adversarial Map `Ψ_titan` -/

/-- If `r ∈ K[u₁, u₂]` divides both `X 0 ^ k` and `X 1 ^ m`, then `r` is a unit. -/
private theorem isUnit_of_dvd_X0_pow_and_X1_pow
    {K : Type*} [Field K] {r : MvPolynomial (Fin 2) K} {k m : ℕ}
    (h0 : r ∣ (X 0 : MvPolynomial (Fin 2) K) ^ k)
    (h1 : r ∣ (X 1 : MvPolynomial (Fin 2) K) ^ m) :
    IsUnit r := by
  by_contra hnu
  have hr_ne : r ≠ 0 :=
    fun hr0 => pow_ne_zero k (MvPolynomial.X_ne_zero (0 : Fin 2)) (zero_dvd_iff.mp (hr0 ▸ h0))
  obtain ⟨ϖ, hϖ_irr, hϖ_r⟩ := WfDvdMonoid.exists_irreducible_factor hnu hr_ne
  have hϖ_0 : ϖ ∣ (X 0 : MvPolynomial (Fin 2) K) - MvPolynomial.C (0 : K) := by
    rw [map_zero, sub_zero]
    exact hϖ_irr.prime.dvd_of_dvd_pow (dvd_trans hϖ_r h0)
  have hϖ_1 : ϖ ∣ (X 1 : MvPolynomial (Fin 2) K) - MvPolynomial.C (0 : K) := by
    rw [map_zero, sub_zero]
    exact hϖ_irr.prime.dvd_of_dvd_pow (dvd_trans hϖ_r h1)
  have hjb := dvd_jacobianBracket_of_dvd_sub_C hϖ_0 hϖ_1
  have hjb_one : jacobianBracket (X 0 : MvPolynomial (Fin 2) K) (X 1) = 1 := by
    unfold jacobianBracket; simp [pderiv_X]
  rw [hjb_one] at hjb
  exact hϖ_irr.not_isUnit (isUnit_of_dvd_one hjb)

/-- Triangular polynomial automorphism `(z₁, z₂) ↦ (z₁ + 3 z₂² - 6 z₂³, z₂)` in `Aut(𝔸²_K)`. -/
noncomputable def titanTriangularAut (K : Type*) [Field K] :
    MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval ![X 0 + 3 * X 1 ^ 2 - 6 * X 1 ^ 3, X 1])
    (MvPolynomial.aeval ![X 0 - 3 * X 1 ^ 2 + 6 * X 1 ^ 3, X 1])
    (by
      apply MvPolynomial.algHom_ext; intro i
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> simp; ring)
    (by
      apply MvPolynomial.algHom_ext; intro i
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> simp; ring)

/-- **3-Stage Adversarial `monomial ∘ polyAut ∘ monomial` Plane Cremona Transformation `Ψ_titan`**:
`Ψ_titan⁻¹ = M_A ∘ cremonaOfPolyAut(titanTriangularAut K) ∘ M_B` with
`M_B = [[1, 2], [2, 3]] ∈ GL₂(ℤ)` (`det = -1`) and `M_A = [[1, 0], [-1, 1]] ∈ GL₂(ℤ)` (`det = 1`),
yielding `Ψ_titan⁻¹(u₁, u₂) = (u₁⁴ u₂² H₁ / u₁⁹, u₂³ H₁² / u₁⁹)` where
`H₁ = u₁⁴ + 3 u₁ u₂² - 6 u₂³`. -/
noncomputable def titanThreeStageAdversarialCremona (K : Type*) [Field K] :
    FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K) :=
  let M_B := laurentMonomialCremona K 1 2 2 3 (Or.inr (by norm_num))
  let M_A := laurentMonomialCremona K 1 0 (-1) 1 (Or.inl (by norm_num))
  ((M_B.trans (cremonaOfPolyAut (titanTriangularAut K))).trans M_A).symm

/-- **Satisfiability & Structural Witness for `titanThreeStageAdversarialCremona`**:
verifies the inverse representation `(R₁ / M, R₂ / M)` (`M = u₁⁹`), the pencil identity
`9 H₁ - H₂ = u₁³`, and `Squarefree H₁ ∧ Squarefree H₂`. -/
theorem titanThreeStageAdversarialCremona_witness {K : Type*} [Field K] [CharZero K] :
    let am := algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
    let Ψ := titanThreeStageAdversarialCremona K
    let H₁ : MvPolynomial (Fin 2) K := X 0 ^ 4 + 3 * X 0 * X 1 ^ 2 - 6 * X 1 ^ 3
    let H₂ : MvPolynomial (Fin 2) K := 9 * X 0 ^ 4 - X 0 ^ 3 + 27 * X 0 * X 1 ^ 2 - 54 * X 1 ^ 3
    let M : MvPolynomial (Fin 2) K := X 0 ^ 9
    let R₁ : MvPolynomial (Fin 2) K := X 0 ^ 4 * X 1 ^ 2 * H₁
    let R₂ : MvPolynomial (Fin 2) K := X 1 ^ 3 * H₁ ^ 2
    Ψ.symm (am (X 0)) = am R₁ / am M ∧
    Ψ.symm (am (X 1)) = am R₂ / am M ∧
    9 * H₁ - H₂ = X 0 ^ 3 ∧
    Squarefree H₁ ∧
    Squarefree H₂ := by
  intro am Ψ H₁ H₂ M R₁ R₂
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 2) K)
    (FractionRing (MvPolynomial (Fin 2) K))
  have hX0F : am (X 0) ≠ 0 :=
    fun h0 => MvPolynomial.X_ne_zero (0 : Fin 2) (hinj (h0.trans (map_zero am).symm))
  let M_B := laurentMonomialCremona K 1 2 2 3 (Or.inr (by norm_num))
  let M_A := laurentMonomialCremona K 1 0 (-1) 1 (Or.inl (by norm_num))
  let α := titanTriangularAut K
  have hMB_0 : M_B (am (X 0)) = am (X 0 * X 1 ^ 2) := by
    have h := laurentMonomialCremona_X_zero K 1 2 2 3 (Or.inr (by norm_num))
    dsimp only at h; norm_num at h
    simpa [am, map_mul, map_pow] using h
  have hMB_1 : M_B (am (X 1)) = am (X 0 ^ 2 * X 1 ^ 3) := by
    have h := laurentMonomialCremona_X_one K 1 2 2 3 (Or.inr (by norm_num))
    dsimp only at h; norm_num at h
    simpa [am, map_mul, map_pow] using h
  have hMA_0 : M_A (am (X 0)) = am (X 0) := by
    have h := laurentMonomialCremona_X_zero K 1 0 (-1) 1 (Or.inl (by norm_num))
    dsimp only at h; simpa using h
  have hMA_1 : M_A (am (X 1)) = am (X 1) / am (X 0) := by
    have h := laurentMonomialCremona_X_one K 1 0 (-1) 1 (Or.inl (by norm_num))
    dsimp only at h; norm_num at h
    rw [h, inv_mul_eq_div]
  have hMA_ev : ∀ P : MvPolynomial (Fin 2) K,
      M_A (am P) = MvPolynomial.aeval (R := K) ![am (X 0), am (X 1) / am (X 0)] P := by
    let hom1 : MvPolynomial (Fin 2) K →ₐ[K] FractionRing (MvPolynomial (Fin 2) K) :=
      M_A.toAlgHom.comp (IsScalarTower.toAlgHom K (MvPolynomial (Fin 2) K) _)
    let hom2 : MvPolynomial (Fin 2) K →ₐ[K] FractionRing (MvPolynomial (Fin 2) K) :=
      MvPolynomial.aeval ![am (X 0), am (X 1) / am (X 0)]
    have heq : hom1 = hom2 := by
      apply MvPolynomial.algHom_ext; intro i
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
      · simpa [hom1, hom2, am] using hMA_0
      · simpa [hom1, hom2, am] using hMA_1
    exact fun P => congrArg (fun ψ => ψ P) heq
  have hΨ0 : Ψ.symm (am (X 0)) = am R₁ / am M := by
    change M_A (cremonaOfPolyAut α (M_B (am (X 0)))) = am R₁ / am M
    rw [hMB_0, cremonaOfPolyAut_algebraMap, hMA_ev]
    have hα0 : α (X 0 * X 1 ^ 2) = (X 0 + 3 * X 1 ^ 2 - 6 * X 1 ^ 3) * X 1 ^ 2 := by
      simp [α, titanTriangularAut]
    rw [hα0]
    dsimp only [R₁, M, H₁]
    simp only [map_mul, map_add, map_sub, map_pow, map_ofNat, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    dsimp only [am] at hX0F ⊢
    field_simp
  have hΨ1 : Ψ.symm (am (X 1)) = am R₂ / am M := by
    change M_A (cremonaOfPolyAut α (M_B (am (X 1)))) = am R₂ / am M
    rw [hMB_1, cremonaOfPolyAut_algebraMap, hMA_ev]
    have hα1 : α (X 0 ^ 2 * X 1 ^ 3) = (X 0 + 3 * X 1 ^ 2 - 6 * X 1 ^ 3) ^ 2 * X 1 ^ 3 := by
      simp [α, titanTriangularAut]
    rw [hα1]
    dsimp only [R₂, M, H₁]
    simp only [map_mul, map_add, map_sub, map_pow, map_ofNat, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    dsimp only [am] at hX0F ⊢
    field_simp
  have hpen : 9 * H₁ - H₂ = X 0 ^ 3 := by dsimp only [H₁, H₂]; ring
  have hp00 : pderiv (0 : Fin 2) (X 0 : MvPolynomial (Fin 2) K) = 1 := by simp [pderiv_X]
  have hp11 : pderiv (1 : Fin 2) (X 1 : MvPolynomial (Fin 2) K) = 1 := by simp [pderiv_X]
  have hp01 : pderiv (0 : Fin 2) (X 1 : MvPolynomial (Fin 2) K) = 0 := by simp [pderiv_X]
  have hp10 : pderiv (1 : Fin 2) (X 0 : MvPolynomial (Fin 2) K) = 0 := by simp [pderiv_X]
  have hp_ofNat : ∀ (j : Fin 2) (n : ℕ) [n.AtLeastTwo],
      pderiv j (OfNat.ofNat n : MvPolynomial (Fin 2) K) = 0 := fun j n _ => by
    change pderiv j ((n : ℕ) : MvPolynomial (Fin 2) K) = 0
    rw [← MvPolynomial.C_eq_coe_nat, pderiv_C]
  have hd0_H₁ : pderiv 0 H₁ = 4 * X 0 ^ 3 + 3 * X 1 ^ 2 := by
    dsimp only [H₁]
    simp only [map_sub, map_add, Derivation.leibniz, pderiv_pow_mvPoly, hp_ofNat,
      hp00, hp01, smul_eq_mul]
    ring
  have hd1_H₁ : pderiv 1 H₁ = 6 * X 0 * X 1 - 18 * X 1 ^ 2 := by
    dsimp only [H₁]
    simp only [map_sub, map_add, Derivation.leibniz, pderiv_pow_mvPoly, hp_ofNat,
      hp11, hp10, smul_eq_mul]
    ring
  have hd0_H₂ : pderiv 0 H₂ = 36 * X 0 ^ 3 - 3 * X 0 ^ 2 + 27 * X 1 ^ 2 := by
    dsimp only [H₂]
    simp only [map_sub, map_add, Derivation.leibniz, pderiv_pow_mvPoly, hp_ofNat,
      hp00, hp01, smul_eq_mul]
    ring
  have hd1_H₂ : pderiv 1 H₂ = 54 * X 0 * X 1 - 162 * X 1 ^ 2 := by
    dsimp only [H₂]
    simp only [map_sub, map_add, Derivation.leibniz, pderiv_pow_mvPoly, hp_ofNat,
      hp11, hp10, smul_eq_mul]
    ring
  have hsq_cert : ∀ (H A₀ B₀ C₀ A₁ B₁ C₁ : MvPolynomial (Fin 2) K) (c₀ c₁ : K) (k m : ℕ),
      c₀ ≠ 0 → c₁ ≠ 0 →
      MvPolynomial.C c₀ * X 0 ^ k = A₀ * H + B₀ * pderiv 0 H + C₀ * pderiv 1 H →
      MvPolynomial.C c₁ * X 1 ^ m = A₁ * H + B₁ * pderiv 0 H + C₁ * pderiv 1 H →
      Squarefree H := by
    intro H A₀ B₀ C₀ A₁ B₁ C₁ c₀ c₁ k m hc₀ hc₁ hcert₀ hcert₁ r hr
    rcases hr with ⟨s, hs⟩
    have hr_H : r ∣ H := ⟨r * s, by linear_combination hs⟩
    have hr_d : ∀ idx : Fin 2, r ∣ pderiv idx H := fun idx => by
      rw [hs, Derivation.leibniz, Derivation.leibniz]
      simp only [smul_eq_mul]
      exact ⟨(pderiv idx r * 2) * s + r * pderiv idx s, by ring⟩
    have hd₀ : r ∣ MvPolynomial.C c₀ * X 0 ^ k := by
      rw [hcert₀]
      exact dvd_add (dvd_add (dvd_mul_of_dvd_right hr_H _) (dvd_mul_of_dvd_right (hr_d 0) _))
        (dvd_mul_of_dvd_right (hr_d 1) _)
    have hd₁ : r ∣ MvPolynomial.C c₁ * X 1 ^ m := by
      rw [hcert₁]
      exact dvd_add (dvd_add (dvd_mul_of_dvd_right hr_H _) (dvd_mul_of_dvd_right (hr_d 0) _))
        (dvd_mul_of_dvd_right (hr_d 1) _)
    have hr0 : r ∣ (X 0 : MvPolynomial (Fin 2) K) ^ k := by
      have hrew : (X 0 : MvPolynomial (Fin 2) K) ^ k =
          MvPolynomial.C c₀⁻¹ * (MvPolynomial.C c₀ * X 0 ^ k) := by
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc₀, map_one, one_mul]
      rw [hrew]; exact dvd_mul_of_dvd_right hd₀ _
    have hr1 : r ∣ (X 1 : MvPolynomial (Fin 2) K) ^ m := by
      have hrew : (X 1 : MvPolynomial (Fin 2) K) ^ m =
          MvPolynomial.C c₁⁻¹ * (MvPolynomial.C c₁ * X 1 ^ m) := by
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc₁, map_one, one_mul]
      rw [hrew]; exact dvd_mul_of_dvd_right hd₁ _
    exact isUnit_of_dvd_X0_pow_and_X1_pow hr0 hr1
  have hsq₁ : Squarefree H₁ := by
    refine hsq_cert H₁ (-3) (X 0) (X 1) 8 (-2 * X 0) (-3 * X 1) 1 6 4 3
      one_ne_zero (by norm_num) ?_ ?_
    · rw [hd0_H₁, hd1_H₁, map_one]; dsimp only [H₁]; ring
    · rw [hd0_H₁, hd1_H₁, map_ofNat]; dsimp only [H₁]; ring
  have hsq₂ : Squarefree H₂ := by
    refine hsq_cert H₂ (-3) (X 0) (X 1) (2592 * X 1) (-648 * X 0 * X 1 + 18 * X 1)
      (X 0 - 972 * X 1 ^ 2 + 3 * X 1) 9 17496 4 4 (by norm_num) (by norm_num) ?_ ?_
    · rw [hd0_H₂, hd1_H₂, map_ofNat]; dsimp only [H₂]; ring
    · rw [hd0_H₂, hd1_H₂, map_ofNat]; dsimp only [H₂]; ring
  exact ⟨hΨ0, hΨ1, hpen, hsq₁, hsq₂⟩

/-- **Unconditional All-Pre-Cremona Exclusion of the 3-Stage Adversarial Map `Ψ_titan`**
around the cuspidal cubic tangent sweep `T(γ, w) = (w² + 2 γ, w³ / 3 + γ w)`
(`p = X², q = C 3⁻¹ * X³, u = C 2, v = X`) over any characteristic-zero field `K`:
for **100% of arbitrary-depth pre-Cremona maps `Φ ∈ Cr₂(K)`**, `Ψ_titan ∘ T ∘ Φ` is **never** a
planar Keller pair. -/
theorem not_isPlanarKellerPair_of_arbitrary_preCremona_titanThreeStagePost
    {K : Type*} [Field K] [CharZero K]
    {p q u v : Polynomial K}
    (hp : p = Polynomial.X ^ 2)
    (hq : q = Polynomial.C (3⁻¹ : K) * Polynomial.X ^ 3)
    (hu_eq : u = Polynomial.C 2)
    (hv_eq : v = Polynomial.X)
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0)
    (φ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    {F₁ F₂ : MvPolynomial (Fin 2) K}
    (hF₁ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₁ =
      φ (sweepFieldEmbedding hwr hpar hu
        (titanThreeStageAdversarialCremona K
          (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)))))
    (hF₂ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₂ =
      φ (sweepFieldEmbedding hwr hpar hu
        (titanThreeStageAdversarialCremona K
          (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1))))) :
    ¬ IsPlanarKellerPair F₁ F₂ := by
  intro hK
  let am := algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 2) K)
    (FractionRing (MvPolynomial (Fin 2) K))
  let Ψ := titanThreeStageAdversarialCremona K
  let H₁ : MvPolynomial (Fin 2) K := X 0 ^ 4 + 3 * X 0 * X 1 ^ 2 - 6 * X 1 ^ 3
  let H₂ : MvPolynomial (Fin 2) K := 9 * X 0 ^ 4 - X 0 ^ 3 + 27 * X 0 * X 1 ^ 2 - 54 * X 1 ^ 3
  let M : MvPolynomial (Fin 2) K := X 0 ^ 9
  let R₁ : MvPolynomial (Fin 2) K := X 0 ^ 4 * X 1 ^ 2 * H₁
  let R₂ : MvPolynomial (Fin 2) K := X 1 ^ 3 * H₁ ^ 2
  obtain ⟨hΨ0, hΨ1, hpen, hsq₁, hsq₂⟩ := titanThreeStageAdversarialCremona_witness (K := K)
  have hF_comp : ∀ A : MvPolynomial (Fin 2) K,
      am (MvPolynomial.aeval ![F₁, F₂] A) = φ (sweepFieldEmbedding hwr hpar hu (Ψ (am A))) := by
    let hom1 : MvPolynomial (Fin 2) K →ₐ[K] FractionRing (MvPolynomial (Fin 2) K) :=
      (IsScalarTower.toAlgHom K (MvPolynomial (Fin 2) K) _).comp (MvPolynomial.aeval ![F₁, F₂])
    let hom2 : MvPolynomial (Fin 2) K →ₐ[K] FractionRing (MvPolynomial (Fin 2) K) :=
      φ.toAlgHom.comp ((sweepFieldEmbedding hwr hpar hu).comp
        (Ψ.toAlgHom.comp (IsScalarTower.toAlgHom K (MvPolynomial (Fin 2) K) _)))
    have heq : hom1 = hom2 := by
      apply MvPolynomial.algHom_ext; intro i
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
      · simpa [hom1, hom2, am] using hF₁
      · simpa [hom1, hom2, am] using hF₂
    exact fun A => congrArg (fun ψ => ψ A) heq
  have haev_inj := aeval_injective_of_isPlanarKellerPair hK
  have hF₁_ne : F₁ ≠ 0 :=
    fun h0 => MvPolynomial.X_ne_zero (0 : Fin 2)
      (haev_inj (by simpa only [MvPolynomial.aeval_X, Matrix.cons_val_zero, map_zero] using h0))
  have hF₂_ne : F₂ ≠ 0 :=
    fun h0 => MvPolynomial.X_ne_zero (1 : Fin 2)
      (haev_inj (by simpa only [MvPolynomial.aeval_X, Matrix.cons_val_one,
        Matrix.cons_val_zero, map_zero] using h0))
  have hH₁_ne : H₁ ≠ 0 := by
    intro h0
    have hsq_zero : Squarefree (0 : MvPolynomial (Fin 2) K) := by
      have hsq' : Squarefree H₁ := hsq₁
      rwa [h0] at hsq'
    exact not_squarefree_zero hsq_zero
  let H₁_F := MvPolynomial.aeval ![F₁, F₂] H₁
  let H₂_F := MvPolynomial.aeval ![F₁, F₂] H₂
  have hH₁F_ne : H₁_F ≠ 0 := fun h0 => hH₁_ne (haev_inj (h0.trans (map_zero _).symm))
  have hF₁F : am F₁ ≠ 0 := fun h0 => hF₁_ne (hinj (h0.trans (map_zero am).symm))
  have hF₂F : am F₂ ≠ 0 := fun h0 => hF₂_ne (hinj (h0.trans (map_zero am).symm))
  have hH₁FF : am H₁_F ≠ 0 := fun h0 => hH₁F_ne (hinj (h0.trans (map_zero am).symm))
  have hM_ne : M ≠ 0 := pow_ne_zero 9 (MvPolynomial.X_ne_zero (0 : Fin 2))
  have hMF_am : am (MvPolynomial.aeval ![F₁, F₂] M) ≠ 0 := by
    have hMF_eq : MvPolynomial.aeval ![F₁, F₂] M = F₁ ^ 9 := by simp [M]
    rw [hMF_eq, map_pow]; exact pow_ne_zero 9 hF₁F
  have hΨM_ne : Ψ (am M) ≠ 0 :=
    fun h0 => hM_ne (hinj (Ψ.injective (h0.trans (map_zero Ψ).symm) |>.trans (map_zero am).symm))
  have hpull_T1 : am (MvPolynomial.aeval ![F₁, F₂] R₁) / am (MvPolynomial.aeval ![F₁, F₂] M) =
      φ (am (sweepT₁ p u)) := by
    rw [hF_comp R₁, hF_comp M, ← map_div₀, ← map_div₀]
    have hX0 : Ψ (am R₁) / Ψ (am M) = am (X 0) := by
      rw [← map_div₀, ← hΨ0, AlgEquiv.apply_symm_apply]
    rw [hX0, sweepFieldEmbedding_algebraMap, MvPolynomial.aeval_X, Matrix.cons_val_zero]
  have hpull_T2 : am (MvPolynomial.aeval ![F₁, F₂] R₂) / am (MvPolynomial.aeval ![F₁, F₂] M) =
      φ (am (sweepT₂ q v)) := by
    rw [hF_comp R₂, hF_comp M, ← map_div₀, ← map_div₀]
    have hX1 : Ψ (am R₂) / Ψ (am M) = am (X 1) := by
      rw [← map_div₀, ← hΨ1, AlgEquiv.apply_symm_apply]
    rw [hX1, sweepFieldEmbedding_algebraMap, MvPolynomial.aeval_X,
      Matrix.cons_val_one, Matrix.cons_val_zero]
  have hT₁_eq : sweepT₁ p u = X 1 ^ 2 + 2 * X 0 := by
    rw [hp, hu_eq]; unfold sweepT₁; simp [map_ofNat]; ring
  have hT₂_eq : sweepT₂ q v = MvPolynomial.C (3⁻¹ : K) * X 1 ^ 3 + X 0 * X 1 := by
    rw [hq, hv_eq]; unfold sweepT₂; simp [MvPolynomial.algebraMap_eq]
  have hT₁_ne : (X 1 ^ 2 + 2 * X 0 : MvPolynomial (Fin 2) K) ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.aeval ![(0 : K), 1]) h0
    simp at hev
  have hT₁F : am (X 1 ^ 2 + 2 * X 0) ≠ 0 :=
    fun h0 => hT₁_ne (hinj (h0.trans (map_zero am).symm))
  have h3F : (3 : FractionRing (MvPolynomial (Fin 2) K)) ≠ 0 := by norm_num
  have h3K : (3 : K) ≠ 0 := by norm_num
  let Z₀ : FractionRing (MvPolynomial (Fin 2) K) :=
    am (X 1 ^ 2 + 3 * X 0) / (3 * am (X 1 ^ 2 + 2 * X 0))
  let z : FractionRing (MvPolynomial (Fin 2) K) := φ Z₀
  have hz_nc : ∀ c : K, z ≠ algebraMap K (FractionRing (MvPolynomial (Fin 2) K)) c := by
    intro c hc
    have hZ₀_c : Z₀ = algebraMap K _ c :=
      φ.injective (hc.trans (AlgEquiv.commutes φ c).symm)
    have hC_alg : am (MvPolynomial.C c) = algebraMap K _ c := by
      rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 2) K), MvPolynomial.algebraMap_eq]
    dsimp only [Z₀] at hZ₀_c
    rw [div_eq_iff (mul_ne_zero h3F hT₁F), ← hC_alg] at hZ₀_c
    have hpoly : (X 1 : MvPolynomial (Fin 2) K) ^ 2 + 3 * X 0 =
        MvPolynomial.C c * (3 * (X 1 ^ 2 + 2 * X 0)) := by
      apply hinj
      dsimp only [am] at hZ₀_c ⊢
      simpa only [map_mul, map_ofNat] using hZ₀_c
    have hev0 := congrArg (MvPolynomial.aeval ![(0 : K), 1]) hpoly
    have hev1 := congrArg (MvPolynomial.aeval ![(1 : K), 0]) hpoly
    simp at hev0 hev1
    have hcontra : (1 : K) = 0 := by linear_combination hev1 - 2 * hev0
    exact one_ne_zero hcontra
  have hZ₀_id : 3 * Z₀ ^ 2 * (1 - 2 * Z₀) =
      (am (sweepT₂ q v)) ^ 2 / (am (sweepT₁ p u)) ^ 3 := by
    rw [hT₁_eq, hT₂_eq]
    let A_p : MvPolynomial (Fin 2) K := X 1 ^ 2 + 2 * X 0
    let B_p : MvPolynomial (Fin 2) K := X 1 ^ 2 + 3 * X 0
    have hT₂_div : am (MvPolynomial.C (3⁻¹ : K) * X 1 ^ 3 + X 0 * X 1) =
        am (X 1 * B_p) / 3 := by
      rw [eq_div_iff h3F]
      have h3poly : ((MvPolynomial.C (3⁻¹ : K) : MvPolynomial (Fin 2) K) * X 1 ^ 3 + X 0 * X 1) * 3 =
          X 1 * B_p := by
        dsimp only [B_p]
        calc ((MvPolynomial.C (3⁻¹ : K) : MvPolynomial (Fin 2) K) * X 1 ^ 3 + X 0 * X 1) * 3
            = ((MvPolynomial.C (3⁻¹ : K) : MvPolynomial (Fin 2) K) * MvPolynomial.C (3 : K)) *
                X 1 ^ 3 + 3 * X 0 * X 1 := by
              rw [map_ofNat]; ring
          _ = (X 1 : MvPolynomial (Fin 2) K) * (X 1 ^ 2 + 3 * X 0) := by
              rw [← map_mul, inv_mul_cancel₀ h3K, map_one]; ring
      rw [← map_ofNat am 3, ← map_mul, h3poly]
    change 3 * (am B_p / (3 * am A_p)) ^ 2 * (1 - 2 * (am B_p / (3 * am A_p))) =
      (am (MvPolynomial.C (3⁻¹ : K) * X 1 ^ 3 + X 0 * X 1)) ^ 2 / (am A_p) ^ 3
    rw [hT₂_div]
    have hApF : am A_p ≠ 0 := hT₁F
    have hLHS_div : 3 * (am B_p / (3 * am A_p)) ^ 2 * (1 - 2 * (am B_p / (3 * am A_p))) =
        am (3 * B_p ^ 2 * (3 * A_p - 2 * B_p)) / (27 * (am A_p) ^ 3) := by
      simp only [map_mul, map_sub, map_pow, map_ofNat]
      dsimp only [am] at hApF h3F ⊢
      field_simp
      ring
    have hRHS_div : (am (X 1 * B_p) / 3) ^ 2 / (am A_p) ^ 3 =
        am (3 * (X 1 * B_p) ^ 2) / (27 * (am A_p) ^ 3) := by
      simp only [map_mul, map_pow, map_ofNat]
      dsimp only [am] at hApF h3F ⊢
      field_simp
      ring
    rw [hLHS_div, hRHS_div]
    congr 1; congr 1
    dsimp only [A_p, B_p]; ring
  have hz_id : am H₁_F / (am F₁) ^ 3 = 3 * z ^ 2 * (1 - 2 * z) := by
    have hφ_id : 3 * z ^ 2 * (1 - 2 * z) =
        (φ (am (sweepT₂ q v))) ^ 2 / (φ (am (sweepT₁ p u))) ^ 3 := by
      have h := congrArg φ hZ₀_id
      simp only [map_mul, map_sub, map_one, map_div₀, map_pow, map_ofNat] at h
      exact h
    rw [hφ_id, ← hpull_T1, ← hpull_T2]
    have hM_ev : MvPolynomial.aeval ![F₁, F₂] M = F₁ ^ 9 := by simp [M]
    have hR₁_ev : MvPolynomial.aeval ![F₁, F₂] R₁ = F₁ ^ 4 * F₂ ^ 2 * H₁_F := by
      simp [R₁, H₁_F]
    have hR₂_ev : MvPolynomial.aeval ![F₁, F₂] R₂ = F₂ ^ 3 * H₁_F ^ 2 := by
      simp [R₂, H₁_F]
    rw [hM_ev, hR₁_ev, hR₂_ev]
    simp only [map_mul, map_pow]
    dsimp only [am] at hF₁F hF₂F hH₁FF ⊢
    field_simp
  obtain ⟨P, Q, hQ, hrel_PQ, hz_rep⟩ := exists_relPrime_div_rep z
  have hQF : am Q ≠ 0 := fun h0 => hQ (hinj (h0.trans (map_zero am).symm))
  have hpoly₁ : H₁_F * Q ^ 3 = F₁ ^ 3 * (3 * P ^ 2 * (Q - 2 * P)) := by
    apply hinj
    have h1 := hz_id
    rw [hz_rep] at h1
    simp only [map_mul, map_sub, map_pow, map_ofNat]
    dsimp only [am] at hF₁F hQF h1 ⊢
    have h2 : (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) H₁_F) *
        (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) Q) ^ 3 =
      (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₁) ^ 3 *
        (3 * (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) P) ^ 2 *
          (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) Q -
            2 * algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) P)) := by
      field_simp at h1
      linear_combination h1
    exact h2
  have hpen_F : 9 * H₁_F - H₂_F = F₁ ^ 3 := by
    dsimp only [H₁_F, H₂_F, H₁, H₂]
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat,
      MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hdvd₁ : (MvPolynomial.C (1 : K) * P + MvPolynomial.C (0 : K) * Q) ^ 2 ∣ H₁_F * Q ^ 3 := by
    refine ⟨3 * F₁ ^ 3 * (Q - 2 * P), ?_⟩
    rw [map_one, map_zero, hpoly₁]; ring
  have hdvd₂ : (MvPolynomial.C (3 : K) * P + MvPolynomial.C (-1 : K) * Q) ^ 2 ∣ H₂_F * Q ^ 3 := by
    refine ⟨- F₁ ^ 3 * (6 * P + Q), ?_⟩
    have hH₂_eq : H₂_F = 9 * H₁_F - F₁ ^ 3 := by linear_combination -hpen_F
    rw [map_ofNat, map_neg, map_one, hH₂_eq]
    linear_combination 9 * hpoly₁
  have hdet : (1 : K) * (-1) - 0 * 3 ≠ 0 := by norm_num
  exact not_isPlanarKellerPair_of_two_squarefree_pullback_sq_dvd
    hsq₁ hsq₂ hz_nc hQ hrel_PQ hz_rep one_ne_zero h3K hdet hdvd₁ hdvd₂ hK

end

end TruthMines.PlanarJacobianCremona
