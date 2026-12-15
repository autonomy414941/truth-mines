import TruthMines.PlanarJacobianCremona.AllDepthGeneralCurveDivisibility

/-!
# Tangent-Pencil `numJac` Multiplicity Upgrade and Non-Concurrent Inflection Pigeonhole Exclusions

Building on `AllDepthGeneralCurveDivisibility.lean` and `CremonaContractedFactor.lean`, this module
connects the general-curve tangent-line divisibility law `(p_w - c q_w)^(m_q - m_p) ∣ L_c(F₁, F₂)`
directly to the projective Jacobian numerator `numJac M R₁ R₂` of an arbitrary-depth plane Cremona
transformation `Ψ ∈ Cr₂(K)`:

1. **`3 × 3` Wronskian-Jacobian Linear Invariance & Multiplicity Propagation**
   (`numJac_linear_comb_three`, `dvd_all_three_of_dvd_three_indep_linear_comb`,
    `pow_pred_dvd_numJac_of_pow_dvd_linear_comb`, `pow_add_pred_dvd_numJac_right`):
   For any `3 × 3` linear transformation `(L₀, L₁, L₂) = (M, R₁, R₂) A` over a commutative ring `R`,
   `numJac L₀ L₁ L₂ = C (det3 A) * numJac M R₁ R₂`. Over any field `L`, `P ^ k ∣ L` for a nonzero
   linear combination `L` of `(M, R₁, R₂)` forces `P ^ (k - 1) ∣ numJac M R₁ R₂`, while `P ^ k₁ ∣ L₁`
   and `P ^ k₂ ∣ L₂` (`k₁, k₂ ≥ 1`) for two independent linear forms forces `P ^ (k₁ + k₂ - 1) ∣ numJac`.

2. **Universal Cremona Linear-Form Multiplicity Upgrade & Bounded-`numJac` All-Depth Exclusions**
   (`cremona_pow_dvd_numJac_and_contraction_of_pow_dvd_linear_comb`,
    `not_pow_dvd_mvPoly_map_of_not_pow_dvd_charZero`,
    `not_isPlanarKellerPair_of_arbitrary_twoSided_cremona_twoPoints_bounded_numJac`,
    `not_isPlanarKellerPair_of_arbitrary_twoSided_cremona_infinity_and_point_bounded_numJac`):
   For **every** `Ψ ∈ Cr₂(L)` (`IsAlgClosed L`) with primitive inverse `(R₁/M, R₂/M)` and **every**
   irreducible `P` with `P ^ k ∣ (a₀ M + a₁ R₁ + a₂ R₂)` (`k ≥ 2`), projective contraction upgrades
   `P ^ (k - 1) ∣ numJac` to **full `P ^ k ∣ numJac M R₁ R₂`** and places the contracted point
   `[c₀ : c₁ : c₂] ∈ ℙ²(L)` on the projective line `a₀ X₀ + a₁ X₁ + a₂ X₂ = 0`. Together with
   characteristic-zero prime-power base-change preservation, this yields base-field `[Field K]
   [CharZero K]` all-depth exclusions assuming only `¬ P ^ (min k₁ k₂) ∣ numJac M R₁ R₂` (with
   **zero** hypothesis on `M` or `L_c`, strictly generalizing `Squarefree numJac` when `min k₁ k₂ ≥ 3`).

3. **Position-Independent, Multiplicity-Independent, Pole-Order-Independent All-Depth Pigeonhole
   Exclusion (`N ≥ 2 s + 2` Non-Concurrent Inflection Tangents) & Degree-`6` Separation Witness**
   (`not_isPlanarKellerPair_of_arbitrary_twoSided_cremona_nonconcurrent_inflectionTangents`,
    `not_isPlanarKellerPair_of_arbitrary_twoSided_cremona_fourInflections_primePower_numJac`,
    `inflectionTangentPoleCremona_witness`,
    `not_isPlanarKellerPair_of_arbitrary_preCremona_sextic_primePower_numJac`,
    `not_isPlanarKellerPair_of_arbitrary_preCremona_inflectionTangentPolePost_sextic`):
   Over **any** `[Field L] [CharZero L]` (no `IsAlgClosed`), if `(p(w), q(w))` has `N` points of
   contact excess `≥ 2` with pairwise non-concurrent projective tangent lines (`det3 ≠ 0`), then
   every `(φ, Ψ) ∈ Cr₂(L) × Cr₂(L)` whose primitive inverse has `numJac M R₁ R₂` supported on `≤ s`
   prime factors with `2 s + 2 ≤ N` is unconditionally excluded — regardless of pole orders,
   `numJac` exponents, or where the contracted curves land in `ℙ²`. Illustrated on the degree-`6`
   curve `(w, 2 w⁶ - 18 w⁵ + 55 w⁴ - 60 w³)` (`N = 4`, `s = 1`) and the reduced multiple-pole
   inflection-hitting family `inflectionTangentPoleCremona K k` (`IsRelPrime M R₁`,
   `M = (u₁ + u₂²)^k`, `L₀ = (u₁ + u₂²)^(k+1)`, `numJac = -(u₁ + u₂²)^(2k)`).
-/

set_option autoImplicit false

namespace TruthMines.PlanarJacobianCremona

open MvPolynomial Polynomial TruthMines.JacobianConjecture

noncomputable section

/-! ### Section 1: `3 × 3` Wronskian-Jacobian Linear Invariance and Multiplicity Propagation -/

/-- Explicit `3 × 3` scalar determinant over a commutative ring `R`. -/
def det3 {R : Type*} [CommRing R]
    (a00 a01 a02 a10 a11 a12 a20 a21 a22 : R) : R :=
  a00 * (a11 * a22 - a12 * a21) -
    a01 * (a10 * a22 - a12 * a20) +
    a02 * (a10 * a21 - a11 * a20)

/-- Exact `3 × 3` linear transformation law for `numJac`:
`numJac ((M, R₁, R₂) A) = C (det3 A) * numJac M R₁ R₂`. -/
theorem numJac_linear_comb_three {R : Type*} [CommRing R]
    (M R₁ R₂ : MvPolynomial (Fin 2) R)
    (a00 a01 a02 a10 a11 a12 a20 a21 a22 : R) :
    numJac
      (MvPolynomial.C a00 * M + MvPolynomial.C a10 * R₁ + MvPolynomial.C a20 * R₂)
      (MvPolynomial.C a01 * M + MvPolynomial.C a11 * R₁ + MvPolynomial.C a21 * R₂)
      (MvPolynomial.C a02 * M + MvPolynomial.C a12 * R₁ + MvPolynomial.C a22 * R₂) =
      MvPolynomial.C (det3 a00 a01 a02 a10 a11 a12 a20 a21 a22) * numJac M R₁ R₂ := by
  unfold numJac jacobianBracket det3
  simp only [map_add, map_sub, map_mul, Derivation.leibniz, pderiv_C, smul_eq_mul]
  ring

/-- Cramer adjugate elimination: over a field `L`, any common divisor `d` of three linearly
independent combinations of `(M, R₁, R₂)` (`det3 ≠ 0`) divides `M`, `R₁`, and `R₂`. -/
theorem dvd_all_three_of_dvd_three_indep_linear_comb {L : Type*} [Field L]
    {M R₁ R₂ d : MvPolynomial (Fin 2) L}
    {a00 a01 a02 a10 a11 a12 a20 a21 a22 : L}
    (hdet : det3 a00 a01 a02 a10 a11 a12 a20 a21 a22 ≠ 0)
    (h0 : d ∣ MvPolynomial.C a00 * M + MvPolynomial.C a10 * R₁ + MvPolynomial.C a20 * R₂)
    (h1 : d ∣ MvPolynomial.C a01 * M + MvPolynomial.C a11 * R₁ + MvPolynomial.C a21 * R₂)
    (h2 : d ∣ MvPolynomial.C a02 * M + MvPolynomial.C a12 * R₁ + MvPolynomial.C a22 * R₂) :
    d ∣ M ∧ d ∣ R₁ ∧ d ∣ R₂ := by
  set D := det3 a00 a01 a02 a10 a11 a12 a20 a21 a22
  set L₀ := MvPolynomial.C a00 * M + MvPolynomial.C a10 * R₁ + MvPolynomial.C a20 * R₂
  set L₁ := MvPolynomial.C a01 * M + MvPolynomial.C a11 * R₁ + MvPolynomial.C a21 * R₂
  set L₂ := MvPolynomial.C a02 * M + MvPolynomial.C a12 * R₁ + MvPolynomial.C a22 * R₂
  have hcancel : ∀ {X : MvPolynomial (Fin 2) L}, d ∣ MvPolynomial.C D * X → d ∣ X := by
    intro X hDX
    have hX : X = MvPolynomial.C D⁻¹ * (MvPolynomial.C D * X) := by
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hdet, map_one, one_mul]
    rw [hX]; exact dvd_mul_of_dvd_right hDX _
  have hDM : MvPolynomial.C D * M =
      MvPolynomial.C (a11 * a22 - a12 * a21) * L₀ -
        MvPolynomial.C (a10 * a22 - a12 * a20) * L₁ +
        MvPolynomial.C (a10 * a21 - a11 * a20) * L₂ := by
    dsimp only [D, det3, L₀, L₁, L₂]; simp only [map_add, map_sub, map_mul]; ring
  have hDR₁ : MvPolynomial.C D * R₁ =
      - MvPolynomial.C (a01 * a22 - a02 * a21) * L₀ +
        MvPolynomial.C (a00 * a22 - a02 * a20) * L₁ -
        MvPolynomial.C (a00 * a21 - a01 * a20) * L₂ := by
    dsimp only [D, det3, L₀, L₁, L₂]; simp only [map_add, map_sub, map_mul]; ring
  have hDR₂ : MvPolynomial.C D * R₂ =
      MvPolynomial.C (a01 * a12 - a02 * a11) * L₀ -
        MvPolynomial.C (a00 * a12 - a02 * a10) * L₁ +
        MvPolynomial.C (a00 * a11 - a01 * a10) * L₂ := by
    dsimp only [D, det3, L₀, L₁, L₂]; simp only [map_add, map_sub, map_mul]; ring
  refine ⟨hcancel ?_, hcancel ?_, hcancel ?_⟩
  · rw [hDM]
    exact dvd_add (dvd_sub (dvd_mul_of_dvd_right h0 _) (dvd_mul_of_dvd_right h1 _))
      (dvd_mul_of_dvd_right h2 _)
  · rw [hDR₁]
    exact dvd_sub (dvd_add (dvd_mul_of_dvd_right h0 _) (dvd_mul_of_dvd_right h1 _))
      (dvd_mul_of_dvd_right h2 _)
  · rw [hDR₂]
    exact dvd_add (dvd_sub (dvd_mul_of_dvd_right h0 _) (dvd_mul_of_dvd_right h1 _))
      (dvd_mul_of_dvd_right h2 _)

private lemma pderiv_pow_succ {R : Type*} [CommRing R]
    (i : Fin 2) (P : MvPolynomial (Fin 2) R) (n : ℕ) :
    pderiv i (P ^ (n + 1)) =
      MvPolynomial.C ((n + 1 : ℕ) : R) * P ^ n * pderiv i P := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : P ^ (n + 2) = P * P ^ (n + 1) := by rw [pow_succ']
    rw [hsplit, Derivation.leibniz, smul_eq_mul, smul_eq_mul, ih]
    have hpow : P ^ (n + 1) = P * P ^ n := by rw [pow_succ']
    rw [hpow]
    push_cast
    simp only [map_add, map_one]
    ring

/-- If `P ^ k ∣ Q`, then `P ^ (k - 1) ∣ pderiv i Q` for every `k : ℕ` and `i : Fin 2`. -/
theorem pow_pred_dvd_pderiv {R : Type*} [CommRing R]
    (k : ℕ) (i : Fin 2) {P Q : MvPolynomial (Fin 2) R} (hdvd : P ^ k ∣ Q) :
    P ^ (k - 1) ∣ pderiv i Q := by
  cases k with
  | zero => simp
  | succ n =>
    rcases hdvd with ⟨S, rfl⟩
    rw [Nat.add_sub_cancel, Derivation.leibniz, smul_eq_mul, smul_eq_mul, pderiv_pow_succ]
    refine ⟨P * pderiv i S + MvPolynomial.C ((n + 1 : ℕ) : R) * pderiv i P * S, ?_⟩
    rw [pow_succ']
    ring

/-- Cancellation of the `P ^ (k₁ + k₂ - 2)` term in `[P ^ k₁ S₁, P ^ k₂ S₂]` (`[P, P] = 0`):
for `k₁, k₂ ≥ 1`, `P ^ k₁ ∣ Q₁` and `P ^ k₂ ∣ Q₂` imply `P ^ (k₁ + k₂ - 1) ∣ jacobianBracket Q₁ Q₂`. -/
theorem pow_add_pred_dvd_jacobianBracket {R : Type*} [CommRing R]
    {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    {P Q₁ Q₂ : MvPolynomial (Fin 2) R}
    (h1 : P ^ k₁ ∣ Q₁) (h2 : P ^ k₂ ∣ Q₂) :
    P ^ (k₁ + k₂ - 1) ∣ jacobianBracket Q₁ Q₂ := by
  obtain ⟨m₁, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k₁ ≠ 0)
  obtain ⟨m₂, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k₂ ≠ 0)
  rcases h1 with ⟨S₁, rfl⟩
  rcases h2 with ⟨S₂, rfl⟩
  have hexp : m₁ + 1 + (m₂ + 1) - 1 = m₁ + m₂ + 1 := by omega
  rw [hexp]
  unfold jacobianBracket
  simp only [Derivation.leibniz, smul_eq_mul, pderiv_pow_succ]
  refine ⟨MvPolynomial.C ((m₁ + 1 : ℕ) : R) * S₁ *
      (pderiv 0 P * pderiv 1 S₂ - pderiv 1 P * pderiv 0 S₂) +
    MvPolynomial.C ((m₂ + 1 : ℕ) : R) * S₂ *
      (pderiv 0 S₁ * pderiv 1 P - pderiv 1 S₁ * pderiv 0 P) +
    P * (pderiv 0 S₁ * pderiv 1 S₂ - pderiv 1 S₁ * pderiv 0 S₂), ?_⟩
  have hp1 : P ^ (m₁ + 1) = P ^ m₁ * P := by rw [pow_succ]
  have hp2 : P ^ (m₂ + 1) = P ^ m₂ * P := by rw [pow_succ]
  have hp12 : P ^ (m₁ + m₂ + 1) = P ^ m₁ * P ^ m₂ * P := by
    rw [pow_succ, pow_add]
  rw [hp1, hp2, hp12]
  ring

/-- Single-column power divisibility of `numJac`: `P ^ k ∣ L₂ → P ^ (k - 1) ∣ numJac L₀ L₁ L₂`. -/
theorem pow_pred_dvd_numJac_right {R : Type*} [CommRing R]
    (L₀ L₁ : MvPolynomial (Fin 2) R) {L₂ P : MvPolynomial (Fin 2) R} {k : ℕ}
    (hdvd : P ^ k ∣ L₂) :
    P ^ (k - 1) ∣ numJac L₀ L₁ L₂ := by
  cases k with
  | zero => simp
  | succ n =>
    rw [Nat.add_sub_cancel]
    have hd0 : P ^ n ∣ pderiv 0 L₂ := by
      simpa using pow_pred_dvd_pderiv (n + 1) 0 hdvd
    have hd1 : P ^ n ∣ pderiv 1 L₂ := by
      simpa using pow_pred_dvd_pderiv (n + 1) 1 hdvd
    have hdL : P ^ n ∣ L₂ := dvd_trans (pow_dvd_pow P (Nat.le_succ n)) hdvd
    unfold numJac jacobianBracket
    have hbr1 : P ^ n ∣ pderiv 0 L₁ * pderiv 1 L₂ - pderiv 1 L₁ * pderiv 0 L₂ :=
      dvd_sub (dvd_mul_of_dvd_right hd1 _) (dvd_mul_of_dvd_right hd0 _)
    have hbr2 : P ^ n ∣ pderiv 0 L₀ * pderiv 1 L₂ - pderiv 1 L₀ * pderiv 0 L₂ :=
      dvd_sub (dvd_mul_of_dvd_right hd1 _) (dvd_mul_of_dvd_right hd0 _)
    exact dvd_sub (dvd_sub (dvd_mul_of_dvd_right hbr1 _) (dvd_mul_of_dvd_right hbr2 _))
      (dvd_mul_of_dvd_left hdL _)

/-- Double-column power divisibility of `numJac`: for `k₁, k₂ ≥ 1`, `P ^ k₁ ∣ L₁` and
`P ^ k₂ ∣ L₂` imply `P ^ (k₁ + k₂ - 1) ∣ numJac L₀ L₁ L₂`. -/
theorem pow_add_pred_dvd_numJac_right {R : Type*} [CommRing R]
    (L₀ : MvPolynomial (Fin 2) R) {L₁ L₂ P : MvPolynomial (Fin 2) R} {k₁ k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (h1 : P ^ k₁ ∣ L₁) (h2 : P ^ k₂ ∣ L₂) :
    P ^ (k₁ + k₂ - 1) ∣ numJac L₀ L₁ L₂ := by
  unfold numJac
  have hterm0 : P ^ (k₁ + k₂ - 1) ∣ L₀ * jacobianBracket L₁ L₂ :=
    dvd_mul_of_dvd_right (pow_add_pred_dvd_jacobianBracket hk₁ hk₂ h1 h2) L₀
  have hbr02 : P ^ (k₂ - 1) ∣ jacobianBracket L₀ L₂ := by
    unfold jacobianBracket
    exact dvd_sub (dvd_mul_of_dvd_right (pow_pred_dvd_pderiv k₂ 1 h2) _)
      (dvd_mul_of_dvd_right (pow_pred_dvd_pderiv k₂ 0 h2) _)
  have hterm1 : P ^ (k₁ + k₂ - 1) ∣ L₁ * jacobianBracket L₀ L₂ := by
    have hexp : k₁ + k₂ - 1 = k₁ + (k₂ - 1) := by omega
    rw [hexp, pow_add]
    exact mul_dvd_mul h1 hbr02
  have hbr10 : P ^ (k₁ - 1) ∣ jacobianBracket L₁ L₀ := by
    unfold jacobianBracket
    exact dvd_sub (dvd_mul_of_dvd_left (pow_pred_dvd_pderiv k₁ 0 h1) _)
      (dvd_mul_of_dvd_left (pow_pred_dvd_pderiv k₁ 1 h1) _)
  have hterm2 : P ^ (k₁ + k₂ - 1) ∣ L₂ * jacobianBracket L₁ L₀ := by
    have hexp : k₁ + k₂ - 1 = k₂ + (k₁ - 1) := by omega
    rw [hexp, pow_add]
    exact mul_dvd_mul h2 hbr10
  exact dvd_sub (dvd_sub hterm0 hterm1) hterm2

/-- Over any field `L`, if `P ^ k` divides a nonzero linear combination
`C a₀ * M + C a₁ * R₁ + C a₂ * R₂`, then `P ^ (k - 1) ∣ numJac M R₁ R₂`. -/
theorem pow_pred_dvd_numJac_of_pow_dvd_linear_comb {L : Type*} [Field L]
    {M R₁ R₂ P : MvPolynomial (Fin 2) L} {a₀ a₁ a₂ : L} {k : ℕ}
    (ha : a₀ ≠ 0 ∨ a₁ ≠ 0 ∨ a₂ ≠ 0)
    (hdvd : P ^ k ∣ MvPolynomial.C a₀ * M + MvPolynomial.C a₁ * R₁ + MvPolynomial.C a₂ * R₂) :
    P ^ (k - 1) ∣ numJac M R₁ R₂ := by
  have hscale : ∀ {c : L}, c ≠ 0 → P ^ (k - 1) ∣ MvPolynomial.C c * numJac M R₁ R₂ →
      P ^ (k - 1) ∣ numJac M R₁ R₂ := by
    intro c hc hd
    have heq : numJac M R₁ R₂ = MvPolynomial.C c⁻¹ * (MvPolynomial.C c * numJac M R₁ R₂) := by
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
    rw [heq]; exact dvd_mul_of_dvd_right hd _
  rcases ha with ha₀ | ha₁ | ha₂
  · apply hscale ha₀
    have hlin := numJac_linear_comb_three M R₁ R₂ 0 0 a₀ 1 0 a₁ 0 1 a₂
    have hdet : det3 0 0 a₀ 1 0 a₁ 0 1 a₂ = a₀ := by unfold det3; ring
    rw [hdet] at hlin
    simp only [map_zero, map_one, zero_mul, one_mul, zero_add, add_zero] at hlin
    rw [← hlin]
    exact pow_pred_dvd_numJac_right R₁ R₂ hdvd
  · apply hscale (neg_ne_zero.mpr ha₁)
    have hlin := numJac_linear_comb_three M R₁ R₂ 1 0 a₀ 0 0 a₁ 0 1 a₂
    have hdet : det3 1 0 a₀ 0 0 a₁ 0 1 a₂ = -a₁ := by unfold det3; ring
    rw [hdet] at hlin
    simp only [map_zero, map_one, zero_mul, one_mul, zero_add, add_zero] at hlin
    rw [← hlin]
    exact pow_pred_dvd_numJac_right M R₂ hdvd
  · apply hscale ha₂
    have hlin := numJac_linear_comb_three M R₁ R₂ 1 0 a₀ 0 1 a₁ 0 0 a₂
    have hdet : det3 1 0 a₀ 0 1 a₁ 0 0 a₂ = a₂ := by unfold det3; ring
    rw [hdet] at hlin
    simp only [map_zero, map_one, zero_mul, one_mul, zero_add, add_zero] at hlin
    rw [← hlin]
    exact pow_pred_dvd_numJac_right M R₁ hdvd

/-! ### Section 2: Universal Cremona Linear-Form Multiplicity Upgrade & Characteristic-Zero Transfer -/

/-- **Universal Cremona Linear-Form Multiplicity Upgrade Theorem**:
for **every** plane Cremona transformation `Ψ ∈ Cr₂(L)` of **arbitrary stage depth** over an
algebraically closed field `L` with inverse `(R₁ / M, R₂ / M)` (`M ≠ 0`), **every** irreducible
`P ∈ L[u₁, u₂]` not dividing all three of `(M, R₁, R₂)`, **every** nonzero linear form
`L_a = C a₀ * M + C a₁ * R₁ + C a₂ * R₂`, and **every** `k ≥ 2`, `P ^ k ∣ L_a` implies:
1. **Full `k`-th power Jacobian divisibility**: `P ^ k ∣ numJac M R₁ R₂` (upgrading `k - 1` to `k`),
2. **Projective center-line incidence**: `P` contracts to a projective point `[c₀ : c₁ : c₂] ∈ ℙ²(L)`
   satisfying `a₀ * c₀ + a₁ * c₁ + a₂ * c₂ = 0`. -/
theorem cremona_pow_dvd_numJac_and_contraction_of_pow_dvd_linear_comb
    {L : Type*} [Field L] [IsAlgClosed L]
    (Ψ : FractionRing (MvPolynomial (Fin 2) L) ≃ₐ[L] FractionRing (MvPolynomial (Fin 2) L))
    {M R₁ R₂ P : MvPolynomial (Fin 2) L} {a₀ a₁ a₂ : L} {k : ℕ}
    (hM : M ≠ 0) (hP_irr : Irreducible P)
    (hprim : ¬ (P ∣ M ∧ P ∣ R₁ ∧ P ∣ R₂))
    (hΨ0 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
        (X 0)) =
      algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) R₁ /
        algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) M)
    (hΨ1 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
        (X 1)) =
      algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) R₂ /
        algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) M)
    (ha : a₀ ≠ 0 ∨ a₁ ≠ 0 ∨ a₂ ≠ 0) (hk : 2 ≤ k)
    (hdvd : P ^ k ∣ MvPolynomial.C a₀ * M + MvPolynomial.C a₁ * R₁ + MvPolynomial.C a₂ * R₂) :
    P ^ k ∣ numJac M R₁ R₂ ∧
    ∃ c₀ c₁ c₂ : L,
      (c₀ ≠ 0 ∨ c₁ ≠ 0 ∨ c₂ ≠ 0) ∧
      a₀ * c₀ + a₁ * c₁ + a₂ * c₂ = 0 ∧
      P ∣ MvPolynomial.C c₁ * M - MvPolynomial.C c₀ * R₁ ∧
      P ∣ MvPolynomial.C c₂ * M - MvPolynomial.C c₀ * R₂ ∧
      P ∣ MvPolynomial.C c₂ * R₁ - MvPolynomial.C c₁ * R₂ := by
  set La := MvPolynomial.C a₀ * M + MvPolynomial.C a₁ * R₁ + MvPolynomial.C a₂ * R₂
  have hP_La : P ∣ La := dvd_trans (by simpa using pow_dvd_pow P (by omega : 1 ≤ k)) hdvd
  have hP_J : P ∣ numJac M R₁ R₂ :=
    dvd_trans (by simpa using pow_dvd_pow P (by omega : 1 ≤ k - 1))
      (pow_pred_dvd_numJac_of_pow_dvd_linear_comb ha hdvd)
  obtain ⟨c₀, c₁, c₂, hc_ne, h01, h02, h12⟩ :=
    cremona_projective_contraction_of_irreducible_dvd_numJac Ψ hM hP_irr hP_J hprim hΨ0 hΨ1
  have hinc : a₀ * c₀ + a₁ * c₁ + a₂ * c₂ = 0 := by
    by_contra hne
    set s := a₀ * c₀ + a₁ * c₁ + a₂ * c₂
    have hcancel : ∀ {X : MvPolynomial (Fin 2) L}, P ∣ MvPolynomial.C s * X → P ∣ X := by
      intro X hsX
      have hX : X = MvPolynomial.C s⁻¹ * (MvPolynomial.C s * X) := by
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hne, map_one, one_mul]
      rw [hX]; exact dvd_mul_of_dvd_right hsX _
    have hsM : MvPolynomial.C s * M =
        MvPolynomial.C c₀ * La + MvPolynomial.C a₁ * (MvPolynomial.C c₁ * M - MvPolynomial.C c₀ * R₁) +
          MvPolynomial.C a₂ * (MvPolynomial.C c₂ * M - MvPolynomial.C c₀ * R₂) := by
      dsimp only [s, La]; simp only [map_add, map_mul]; ring
    have hsR₁ : MvPolynomial.C s * R₁ =
        MvPolynomial.C c₁ * La - MvPolynomial.C a₀ * (MvPolynomial.C c₁ * M - MvPolynomial.C c₀ * R₁) +
          MvPolynomial.C a₂ * (MvPolynomial.C c₂ * R₁ - MvPolynomial.C c₁ * R₂) := by
      dsimp only [s, La]; simp only [map_add, map_mul]; ring
    have hsR₂ : MvPolynomial.C s * R₂ =
        MvPolynomial.C c₂ * La - MvPolynomial.C a₀ * (MvPolynomial.C c₂ * M - MvPolynomial.C c₀ * R₂) -
          MvPolynomial.C a₁ * (MvPolynomial.C c₂ * R₁ - MvPolynomial.C c₁ * R₂) := by
      dsimp only [s, La]; simp only [map_add, map_mul]; ring
    apply hprim
    refine ⟨hcancel ?_, hcancel ?_, hcancel ?_⟩
    · rw [hsM]
      exact dvd_add (dvd_add (dvd_mul_of_dvd_right hP_La _) (dvd_mul_of_dvd_right h01 _))
        (dvd_mul_of_dvd_right h02 _)
    · rw [hsR₁]
      exact dvd_add (dvd_sub (dvd_mul_of_dvd_right hP_La _) (dvd_mul_of_dvd_right h01 _))
        (dvd_mul_of_dvd_right h12 _)
    · rw [hsR₂]
      exact dvd_sub (dvd_sub (dvd_mul_of_dvd_right hP_La _) (dvd_mul_of_dvd_right h02 _))
        (dvd_mul_of_dvd_right h12 _)
  have hscale : ∀ {d : L}, d ≠ 0 → P ^ k ∣ MvPolynomial.C d * numJac M R₁ R₂ →
      P ^ k ∣ numJac M R₁ R₂ := by
    intro d hd hJ
    have heq : numJac M R₁ R₂ = MvPolynomial.C d⁻¹ * (MvPolynomial.C d * numJac M R₁ R₂) := by
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hd, map_one, one_mul]
    rw [heq]; exact dvd_mul_of_dvd_right hJ _
  have hPk_J : P ^ k ∣ numJac M R₁ R₂ := by
    have hk_pos : 1 ≤ k := by omega
    have hexp : 1 + k - 1 = k := by omega
    rcases ha with ha₀ | ha₁ | ha₂
    · by_cases hc₁ : c₁ ≠ 0
      · apply hscale (mul_ne_zero (neg_ne_zero.mpr hc₁) ha₀)
        have hlin := numJac_linear_comb_three M R₁ R₂ 0 0 a₀ 1 c₂ a₁ 0 (-c₁) a₂
        have hdet : det3 0 0 a₀ 1 c₂ a₁ 0 (-c₁) a₂ = -c₁ * a₀ := by unfold det3; ring
        rw [hdet] at hlin
        have hcol1 : P ^ 1 ∣ MvPolynomial.C 0 * M + MvPolynomial.C c₂ * R₁ + MvPolynomial.C (-c₁) * R₂ := by
          rw [pow_one, map_zero, zero_mul, zero_add, map_neg, neg_mul, ← sub_eq_add_neg]; exact h12
        have hd := pow_add_pred_dvd_numJac_right
          (MvPolynomial.C 0 * M + MvPolynomial.C 1 * R₁ + MvPolynomial.C 0 * R₂)
          (le_refl 1) hk_pos hcol1 hdvd
        rw [hexp, hlin] at hd; exact hd
      · have hc₁0 : c₁ = 0 := not_ne_iff.mp hc₁
        have hc₂ : c₂ ≠ 0 := by
          rcases hc_ne with hc₀ | hc₁' | hc₂
          · by_cases hc₂' : c₂ = 0
            · exfalso; apply ha₀
              have h0 : a₀ * c₀ = 0 := by linear_combination hinc - a₁ * hc₁0 - a₂ * hc₂'
              exact (mul_eq_zero.mp h0).resolve_right hc₀
            · exact hc₂'
          · exact absurd hc₁0 hc₁'
          · exact hc₂
        have hP_R₁ : P ^ 1 ∣ R₁ := by
          rw [pow_one]
          have h12' : P ∣ MvPolynomial.C c₂ * R₁ := by
            rw [hc₁0, map_zero, zero_mul, sub_zero] at h12; exact h12
          have heq : R₁ = MvPolynomial.C c₂⁻¹ * (MvPolynomial.C c₂ * R₁) := by
            rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc₂, map_one, one_mul]
          rw [heq]; exact dvd_mul_of_dvd_right h12' _
        apply hscale (neg_ne_zero.mpr ha₀)
        have hlin := numJac_linear_comb_three M R₁ R₂ 0 0 a₀ 0 1 a₁ 1 0 a₂
        have hdet : det3 0 0 a₀ 0 1 a₁ 1 0 a₂ = -a₀ := by unfold det3; ring
        rw [hdet] at hlin
        simp only [map_zero, map_one, zero_mul, one_mul, zero_add, add_zero] at hlin
        rw [← hlin, ← hexp]
        exact pow_add_pred_dvd_numJac_right R₂ (le_refl 1) hk_pos hP_R₁ hdvd
    · by_cases hc₀ : c₀ ≠ 0
      · apply hscale (mul_ne_zero hc₀ ha₁)
        have hlin := numJac_linear_comb_three M R₁ R₂ 1 c₂ a₀ 0 0 a₁ 0 (-c₀) a₂
        have hdet : det3 1 c₂ a₀ 0 0 a₁ 0 (-c₀) a₂ = c₀ * a₁ := by unfold det3; ring
        rw [hdet] at hlin
        have hcol1 : P ^ 1 ∣ MvPolynomial.C c₂ * M + MvPolynomial.C 0 * R₁ + MvPolynomial.C (-c₀) * R₂ := by
          rw [pow_one, map_zero, zero_mul, add_zero, map_neg, neg_mul, ← sub_eq_add_neg]; exact h02
        have hd := pow_add_pred_dvd_numJac_right
          (MvPolynomial.C 1 * M + MvPolynomial.C 0 * R₁ + MvPolynomial.C 0 * R₂)
          (le_refl 1) hk_pos hcol1 hdvd
        rw [hexp, hlin] at hd; exact hd
      · have hc₀0 : c₀ = 0 := not_ne_iff.mp hc₀
        have hc₂ : c₂ ≠ 0 := by
          rcases hc_ne with hc₀' | hc₁ | hc₂
          · exact absurd hc₀0 hc₀'
          · by_cases hc₂' : c₂ = 0
            · exfalso; apply ha₁
              have h0 : a₁ * c₁ = 0 := by linear_combination hinc - a₀ * hc₀0 - a₂ * hc₂'
              exact (mul_eq_zero.mp h0).resolve_right hc₁
            · exact hc₂'
          · exact hc₂
        have hP_M : P ^ 1 ∣ M := by
          rw [pow_one]
          have h02' : P ∣ MvPolynomial.C c₂ * M := by
            rw [hc₀0, map_zero, zero_mul, sub_zero] at h02; exact h02
          have heq : M = MvPolynomial.C c₂⁻¹ * (MvPolynomial.C c₂ * M) := by
            rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc₂, map_one, one_mul]
          rw [heq]; exact dvd_mul_of_dvd_right h02' _
        apply hscale ha₁
        have hlin := numJac_linear_comb_three M R₁ R₂ 0 1 a₀ 0 0 a₁ 1 0 a₂
        have hdet : det3 0 1 a₀ 0 0 a₁ 1 0 a₂ = a₁ := by unfold det3; ring
        rw [hdet] at hlin
        simp only [map_zero, map_one, zero_mul, one_mul, zero_add, add_zero] at hlin
        rw [← hlin, ← hexp]
        exact pow_add_pred_dvd_numJac_right R₂ (le_refl 1) hk_pos hP_M hdvd
    · by_cases hc₀ : c₀ ≠ 0
      · apply hscale (mul_ne_zero (neg_ne_zero.mpr hc₀) ha₂)
        have hlin := numJac_linear_comb_three M R₁ R₂ 1 c₁ a₀ 0 (-c₀) a₁ 0 0 a₂
        have hdet : det3 1 c₁ a₀ 0 (-c₀) a₁ 0 0 a₂ = -c₀ * a₂ := by unfold det3; ring
        rw [hdet] at hlin
        have hcol1 : P ^ 1 ∣ MvPolynomial.C c₁ * M + MvPolynomial.C (-c₀) * R₁ + MvPolynomial.C 0 * R₂ := by
          rw [pow_one, map_zero, zero_mul, add_zero, map_neg, neg_mul, ← sub_eq_add_neg]; exact h01
        have hd := pow_add_pred_dvd_numJac_right
          (MvPolynomial.C 1 * M + MvPolynomial.C 0 * R₁ + MvPolynomial.C 0 * R₂)
          (le_refl 1) hk_pos hcol1 hdvd
        rw [hexp, hlin] at hd; exact hd
      · have hc₀0 : c₀ = 0 := not_ne_iff.mp hc₀
        have hc₁ : c₁ ≠ 0 := by
          rcases hc_ne with hc₀' | hc₁ | hc₂
          · exact absurd hc₀0 hc₀'
          · exact hc₁
          · by_cases hc₁' : c₁ = 0
            · exfalso; apply ha₂
              have h0 : a₂ * c₂ = 0 := by linear_combination hinc - a₀ * hc₀0 - a₁ * hc₁'
              exact (mul_eq_zero.mp h0).resolve_right hc₂
            · exact hc₁'
        have hP_M : P ^ 1 ∣ M := by
          rw [pow_one]
          have h01' : P ∣ MvPolynomial.C c₁ * M := by
            rw [hc₀0, map_zero, zero_mul, sub_zero] at h01; exact h01
          have heq : M = MvPolynomial.C c₁⁻¹ * (MvPolynomial.C c₁ * M) := by
            rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc₁, map_one, one_mul]
          rw [heq]; exact dvd_mul_of_dvd_right h01' _
        apply hscale (neg_ne_zero.mpr ha₂)
        have hlin := numJac_linear_comb_three M R₁ R₂ 0 1 a₀ 1 0 a₁ 0 0 a₂
        have hdet : det3 0 1 a₀ 1 0 a₁ 0 0 a₂ = -a₂ := by unfold det3; ring
        rw [hdet] at hlin
        simp only [map_zero, map_one, zero_mul, one_mul, zero_add, add_zero] at hlin
        rw [← hlin, ← hexp]
        exact pow_add_pred_dvd_numJac_right R₁ (le_refl 1) hk_pos hP_M hdvd
  exact ⟨hPk_J, c₀, c₁, c₂, hc_ne, hinc, h01, h02, h12⟩

private lemma irreducible_X0_mvPoly {K : Type*} [Field K] :
    Irreducible (X 0 : MvPolynomial (Fin 2) K) := by
  have hX_ne : (X 0 : MvPolynomial (Fin 2) K) ≠ 0 := MvPolynomial.X_ne_zero 0
  have htd : (X 0 : MvPolynomial (Fin 2) K).totalDegree = 1 := MvPolynomial.totalDegree_X 0
  have hnu : ¬ IsUnit (X 0 : MvPolynomial (Fin 2) K) := by
    intro hU
    obtain ⟨c, _, hc⟩ := exists_eq_C_of_isUnit_mvPoly hU
    have h0 : (X 0 : MvPolynomial (Fin 2) K).totalDegree = 0 := by
      rw [hc]; exact MvPolynomial.totalDegree_C c
    rw [htd] at h0; exact one_ne_zero h0
  refine ⟨hnu, fun a b hab => ?_⟩
  have ha_ne : a ≠ 0 := left_ne_zero_of_mul (hab ▸ hX_ne)
  have hb_ne : b ≠ 0 := right_ne_zero_of_mul (hab ▸ hX_ne)
  have hsum : a.totalDegree + b.totalDegree = 1 := by
    rw [← MvPolynomial.totalDegree_mul_of_isDomain ha_ne hb_ne, ← hab, htd]
  have hunit_of_td0 : ∀ {q : MvPolynomial (Fin 2) K}, q ≠ 0 → q.totalDegree = 0 → IsUnit q := by
    intro q hq_ne hq0
    have hqC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hq0
    have hc_ne : q.coeff 0 ≠ 0 := fun h0 => hq_ne (by rw [hqC, h0, map_zero])
    rw [hqC]; exact (isUnit_iff_ne_zero.mpr hc_ne).map MvPolynomial.C
  rcases (by omega : a.totalDegree = 0 ∨ b.totalDegree = 0) with ha0 | hb0
  · exact Or.inl (hunit_of_td0 ha_ne ha0)
  · exact Or.inr (hunit_of_td0 hb_ne hb0)

private lemma exists_max_pow_factor {R : Type*} [CommRing R] [IsDomain R]
    (k : ℕ) {P J : R} (hn : ¬ P ^ k ∣ J) :
    ∃ e < k, ∃ B : R, J = P ^ e * B ∧ ¬ P ∣ B := by
  induction k generalizing J with
  | zero =>
    exfalso; apply hn; rw [pow_zero]; exact one_dvd J
  | succ k ih =>
    by_cases hP : P ∣ J
    · rcases hP with ⟨J', rfl⟩
      have hn' : ¬ P ^ k ∣ J' := by
        intro hd
        apply hn
        rw [pow_succ']
        exact mul_dvd_mul_left P hd
      obtain ⟨e, he_lt, B, rfl, hnotB⟩ := ih hn'
      refine ⟨e + 1, Nat.succ_lt_succ he_lt, B, ?_, hnotB⟩
      rw [pow_succ', mul_assoc]
    · exact ⟨0, Nat.zero_lt_succ k, J, by simp, hP⟩

private lemma prime_pow_dvd_of_dvd_mul_left {R : Type*} [CommRing R] [IsDomain R]
    {Q A B : R} (hQ : Prime Q) (hnA : ¬ Q ∣ A) :
    ∀ {k : ℕ}, Q ^ k ∣ A * B → Q ^ k ∣ B
  | 0, _ => by rw [pow_zero]; exact one_dvd B
  | k + 1, hd => by
    have hQB : Q ∣ B :=
      (hQ.dvd_or_dvd (dvd_trans (by rw [pow_succ']; exact dvd_mul_right Q (Q ^ k)) hd)).resolve_left hnA
    rcases hQB with ⟨B', rfl⟩
    rcases hd with ⟨T, hT⟩
    have hd' : Q ^ k ∣ A * B' := by
      refine ⟨T, mul_left_cancel₀ hQ.ne_zero ?_⟩
      calc
        Q * (A * B') = A * (Q * B') := by ring
        _ = Q ^ (k + 1) * T := hT
        _ = Q * (Q ^ k * T) := by rw [pow_succ']; ring
    rw [pow_succ']
    exact mul_dvd_mul_left Q (prime_pow_dvd_of_dvd_mul_left hQ hnA hd')

/-- Characteristic-zero prime-power multiplicity bound preservation under arbitrary field
extensions `iKL : K →+* L`: if no irreducible `P ∈ K[u₁, u₂]` satisfies `P ^ k ∣ J` (`k ≥ 1`),
then no irreducible `Q ∈ L[u₁, u₂]` satisfies `Q ^ k ∣ MvPolynomial.map iKL J`. -/
theorem not_pow_dvd_mvPoly_map_of_not_pow_dvd_charZero
    {K L : Type*} [Field K] [CharZero K] [Field L] (iKL : K →+* L)
    {J : MvPolynomial (Fin 2) K} {k : ℕ} (hk : 1 ≤ k)
    (hnoK : ∀ P : MvPolynomial (Fin 2) K, Irreducible P → ¬ P ^ k ∣ J) :
    ∀ Q : MvPolynomial (Fin 2) L, Irreducible Q → ¬ Q ^ k ∣ MvPolynomial.map iKL J := by
  have hmain : ∀ (n : ℕ) (A : MvPolynomial (Fin 2) K), A.totalDegree = n →
      (∀ P : MvPolynomial (Fin 2) K, Irreducible P → ¬ P ^ k ∣ A) →
      ∀ Q : MvPolynomial (Fin 2) L, Irreducible Q → ¬ Q ^ k ∣ MvPolynomial.map iKL A := by
    intro n
    refine Nat.strongRecOn n ?_
    intro n ih A hdeg hnoA Q hQ hQk
    have hA_ne : A ≠ 0 := by
      rintro rfl
      exact hnoA (X 0) irreducible_X0_mvPoly (dvd_zero _)
    by_cases hAu : IsUnit A
    · have hmap_u : IsUnit (MvPolynomial.map iKL A) := hAu.map (MvPolynomial.map iKL).toMonoidHom
      have hQ_dvd : Q ∣ MvPolynomial.map iKL A :=
        dvd_trans (by simpa using pow_dvd_pow Q hk) hQk
      exact hQ.not_isUnit (isUnit_of_dvd_unit hQ_dvd hmap_u)
    · obtain ⟨P, hP_irr, hP_A⟩ := WfDvdMonoid.exists_irreducible_factor hAu hA_ne
      obtain ⟨e, he_lt, B, hA_eq, hnPB⟩ := exists_max_pow_factor k (hnoA P hP_irr)
      have he_pos : 1 ≤ e := by
        by_contra h0
        have he0 : e = 0 := by omega
        subst he0; simp only [pow_zero, one_mul] at hA_eq
        exact hnPB (hA_eq ▸ hP_A)
      have hB_ne : B ≠ 0 := right_ne_zero_of_mul (hA_eq ▸ hA_ne)
      have hPe_ne : P ^ e ≠ 0 := pow_ne_zero e hP_irr.ne_zero
      have hP_td : 1 ≤ P.totalDegree := by
        by_contra h0
        have htd0 : P.totalDegree = 0 := by omega
        have hPC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp htd0
        have hc_ne : P.coeff 0 ≠ 0 := fun h => hP_irr.ne_zero (by rw [hPC, h, map_zero])
        exact hP_irr.not_isUnit (hPC ▸ (isUnit_iff_ne_zero.mpr hc_ne).map MvPolynomial.C)
      have hPe_td : 1 ≤ (P ^ e).totalDegree := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0)
        rw [pow_succ', MvPolynomial.totalDegree_mul_of_isDomain hP_irr.ne_zero
          (pow_ne_zero m hP_irr.ne_zero)]
        omega
      have hB_lt : B.totalDegree < n := by
        rw [← hdeg, hA_eq, MvPolynomial.totalDegree_mul_of_isDomain hPe_ne hB_ne]
        omega
      have hrel_PB : IsRelPrime (P ^ e) B :=
        ((Irreducible.isRelPrime_iff_not_dvd hP_irr).mpr hnPB).pow_left
      have hrel_L : IsRelPrime ((MvPolynomial.map iKL P) ^ e) (MvPolynomial.map iKL B) := by
        simpa [map_pow] using isRelPrime_mvPoly_map_of_isRelPrime iKL hrel_PB
      rw [hA_eq, map_mul, map_pow] at hQk
      have hQ_prod : Q ∣ (MvPolynomial.map iKL P) ^ e * MvPolynomial.map iKL B :=
        dvd_trans (by simpa using pow_dvd_pow Q hk) hQk
      rcases hQ.prime.dvd_or_dvd hQ_prod with hQ_Pe | hQ_B
      · have hnQ_B : ¬ Q ∣ MvPolynomial.map iKL B :=
          fun hQB => hQ.not_isUnit (hrel_L hQ_Pe hQB)
        have hQk_Pe : Q ^ k ∣ (MvPolynomial.map iKL P) ^ e := by
          rw [mul_comm] at hQk
          exact prime_pow_dvd_of_dvd_mul_left hQ.prime hnQ_B hQk
        have hsf_PL : Squarefree (MvPolynomial.map iKL P) :=
          squarefree_mvPoly_map_of_squarefree_charZero iKL hP_irr.squarefree
        have hQ_PL : Q ∣ MvPolynomial.map iKL P := hQ.prime.dvd_of_dvd_pow hQ_Pe
        rcases hQ_PL with ⟨M₁, hPL_eq⟩
        have hnQ_M₁ : ¬ Q ∣ M₁ := by
          rintro ⟨M₂, rfl⟩
          exact hQ.not_isUnit (hsf_PL Q ⟨M₂, by rw [hPL_eq]; ring⟩)
        have hnQ_M₁e : ¬ Q ∣ M₁ ^ e := fun hd => hnQ_M₁ (hQ.prime.dvd_of_dvd_pow hd)
        have hsplit : Q ^ e * Q ^ (k - e) = Q ^ k := by
          rw [← pow_add]; congr 1; omega
        rw [hPL_eq, mul_pow, ← hsplit] at hQk_Pe
        rcases hQk_Pe with ⟨T, hT⟩
        have hQ_rem : Q ^ (k - e) ∣ M₁ ^ e := by
          refine ⟨T, mul_left_cancel₀ (pow_ne_zero e hQ.ne_zero) ?_⟩
          linear_combination hT
        have hQ_M₁e : Q ∣ M₁ ^ e :=
          dvd_trans (by simpa using pow_dvd_pow Q (by omega : 1 ≤ k - e)) hQ_rem
        exact hnQ_M₁e hQ_M₁e
      · have hnQ_Pe : ¬ Q ∣ (MvPolynomial.map iKL P) ^ e :=
          fun hQPe => hQ.not_isUnit (hrel_L hQPe hQ_B)
        have hQk_B : Q ^ k ∣ MvPolynomial.map iKL B :=
          prime_pow_dvd_of_dvd_mul_left hQ.prime hnQ_Pe hQk
        have hnoB : ∀ P' : MvPolynomial (Fin 2) K, Irreducible P' → ¬ P' ^ k ∣ B :=
          fun P' hP' hd => hnoA P' hP' (hA_eq ▸ dvd_mul_of_dvd_right hd _)
        exact ih B.totalDegree hB_lt B rfl hnoB Q hQ hQk_B
  exact hmain J.totalDegree J rfl hnoK

private lemma eval_map_ringHom {K L : Type*} [CommRing K] [CommRing L]
    (iKL : K →+* L) (p : Polynomial K) (c : K) :
    (p.map iKL).eval (iKL c) = iKL (p.eval c) := by
  induction p using Polynomial.induction_on' with
  | add f g ihf ihg =>
    rw [Polynomial.map_add, Polynomial.eval_add, Polynomial.eval_add, map_add, ihf, ihg]
  | monomial n a =>
    rw [Polynomial.map_monomial, Polynomial.eval_monomial, Polynomial.eval_monomial,
      map_mul, map_pow]

private lemma map_taylor_factor_ringHom {K L : Type*} [CommRing K] [CommRing L]
    (iKL : K →+* L) (p P : Polynomial K) (c : K) (m : ℕ)
    (hfac : (p - Polynomial.C (p.eval c)).comp (Polynomial.X + Polynomial.C c) =
      Polynomial.X ^ m * P) :
    ((p.map iKL) - Polynomial.C ((p.map iKL).eval (iKL c))).comp
        (Polynomial.X + Polynomial.C (iKL c)) =
      Polynomial.X ^ m * (P.map iKL) := by
  have hev : (p.map iKL).eval (iKL c) = iKL (p.eval c) := eval_map_ringHom iKL p c
  have hm := congrArg (Polynomial.map iKL) hfac
  simpa [hev, Polynomial.map_comp, Polynomial.map_sub, Polynomial.map_add,
    Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X] using hm

private lemma map_tangent_taylor_factor_ringHom {K L : Type*} [CommRing K] [CommRing L]
    (iKL : K →+* L) (p q Q : Polynomial K) (c α β : K) (m : ℕ)
    (hfac : (Polynomial.C α * (q - Polynomial.C (q.eval c)) -
      Polynomial.C β * (p - Polynomial.C (p.eval c))).comp (Polynomial.X + Polynomial.C c) =
      Polynomial.X ^ m * Q) :
    (Polynomial.C (iKL α) * ((q.map iKL) - Polynomial.C ((q.map iKL).eval (iKL c))) -
      Polynomial.C (iKL β) * ((p.map iKL) - Polynomial.C ((p.map iKL).eval (iKL c)))).comp
        (Polynomial.X + Polynomial.C (iKL c)) =
      Polynomial.X ^ m * (Q.map iKL) := by
  have hevp : (p.map iKL).eval (iKL c) = iKL (p.eval c) := eval_map_ringHom iKL p c
  have hevq : (q.map iKL).eval (iKL c) = iKL (q.eval c) := eval_map_ringHom iKL q c
  have hm := congrArg (Polynomial.map iKL) hfac
  simpa [hevp, hevq, Polynomial.map_comp, Polynomial.map_sub, Polynomial.map_add,
    Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X] using hm

/-- **All-Depth Two-Point Bounded-`numJac`-Multiplicity Exclusion (Zero `M` Hypothesis)**:
over any `[Field K] [CharZero K]`, if `(p(w), q(w))` has two distinct points `c₁ ≠ c₂ ∈ K` with
contact excesses `k₁ = m_q₁ - m_p₁ ≥ 2` and `k₂ = m_q₂ - m_p₂ ≥ 2`, then **every** two-sided
arbitrary-depth `(φ, Ψ) ∈ Cr₂(K) × Cr₂(K)` whose primitive inverse `(R₁/M, R₂/M)` satisfies
`¬ P ^ min k₁ k₂ ∣ numJac M R₁ R₂` for all irreducible `P ∈ K[u₁, u₂]` is unconditionally excluded
— with **zero** hypothesis on `M` or `L_c`, strictly generalizing `Squarefree numJac` whenever
`min k₁ k₂ ≥ 3` (allowing multiple poles `M = P^m` and repeated `numJac` factors). -/
theorem not_isPlanarKellerPair_of_arbitrary_twoSided_cremona_twoPoints_bounded_numJac
    {K : Type*} [Field K] [CharZero K]
    {p q u v : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0)
    (c₁ c₂ α₁ β₁ α₂ β₂ : K) (hc₁₂ : c₁ ≠ c₂) (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0)
    {m_p₁ m_q₁ m_p₂ m_q₂ : ℕ}
    (hmp₁ : 1 ≤ m_p₁) (hmpq₁ : m_p₁ + 2 ≤ m_q₁)
    (hmp₂ : 1 ≤ m_p₂) (hmpq₂ : m_p₂ + 2 ≤ m_q₂)
    {P₁ Q₁ P₂ Q₂ : Polynomial K}
    (hP₁_fac : (p - Polynomial.C (p.eval c₁)).comp (Polynomial.X + Polynomial.C c₁) =
      Polynomial.X ^ m_p₁ * P₁)
    (hP₁_nz : P₁.coeff 0 ≠ 0)
    (hQ₁_fac : (Polynomial.C α₁ * (q - Polynomial.C (q.eval c₁)) -
      Polynomial.C β₁ * (p - Polynomial.C (p.eval c₁))).comp (Polynomial.X + Polynomial.C c₁) =
      Polynomial.X ^ m_q₁ * Q₁)
    (hP₂_fac : (p - Polynomial.C (p.eval c₂)).comp (Polynomial.X + Polynomial.C c₂) =
      Polynomial.X ^ m_p₂ * P₂)
    (hP₂_nz : P₂.coeff 0 ≠ 0)
    (hQ₂_fac : (Polynomial.C α₂ * (q - Polynomial.C (q.eval c₂)) -
      Polynomial.C β₂ * (p - Polynomial.C (p.eval c₂))).comp (Polynomial.X + Polynomial.C c₂) =
      Polynomial.X ^ m_q₂ * Q₂)
    (φ Ψ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    {R₁ R₂ M F₁ F₂ : MvPolynomial (Fin 2) K}
    (hM : M ≠ 0)
    (hprim : ∀ d : MvPolynomial (Fin 2) K, d ∣ M → d ∣ R₁ → d ∣ R₂ → IsUnit d)
    (hΨ0 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)) =
      algebraMap _ _ R₁ / algebraMap _ _ M)
    (hΨ1 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1)) =
      algebraMap _ _ R₂ / algebraMap _ _ M)
    (hnoJ : ∀ P : MvPolynomial (Fin 2) K, Irreducible P →
      ¬ P ^ min (m_q₁ - m_p₁) (m_q₂ - m_p₂) ∣ numJac M R₁ R₂)
    (hF₁ : φ (sweepFieldEmbedding hwr hpar hu
        (Ψ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)))) =
      algebraMap _ _ F₁)
    (hF₂ : φ (sweepFieldEmbedding hwr hpar hu
        (Ψ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1)))) =
      algebraMap _ _ F₂) :
    ¬ IsPlanarKellerPair F₁ F₂ := by
  intro hK
  let L := AlgebraicClosure K
  let iKL := algebraMap K L
  let amK := algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
  let amL := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
  obtain ⟨hwrL, u₀, v₀, _, _, hpar₀, hu₀, _, φL', hFL₁, hFL₂, hKL⟩ :=
    twoSided_cremona_algClosed_transfer hwr hpar hu φ Ψ hF₁.symm hF₂.symm hK
  let ΨL := baseChangeCremona iKL Ψ
  let ML := MvPolynomial.map iKL M
  let R₁L := MvPolynomial.map iKL R₁
  let R₂L := MvPolynomial.map iKL R₂
  have hML : ML ≠ 0 :=
    fun h0 => hM (MvPolynomial.map_injective iKL iKL.injective (h0.trans (map_zero _).symm))
  have hprimL := isPrimTriple_mvPoly_map iKL hM hprim
  have hΨL_inv : ∀ (j : Fin 2) (R : MvPolynomial (Fin 2) K),
      Ψ.symm (amK (X j)) = amK R / amK M →
      ΨL.symm (amL (X j)) = amL (MvPolynomial.map iKL R) / amL ML := by
    intro j R hinv
    have h1 : amL (X j) = baseChangeFracHom iKL (amK (X j)) := by
      rw [baseChangeFracHom_algebraMap, MvPolynomial.map_X]
    rw [h1, baseChangeCremona_symm_fracHom, hinv, map_div₀,
      baseChangeFracHom_algebraMap, baseChangeFracHom_algebraMap]
  have hnoJL : ∀ Q : MvPolynomial (Fin 2) L, Irreducible Q →
      ¬ Q ^ min (m_q₁ - m_p₁) (m_q₂ - m_p₂) ∣ numJac ML R₁L R₂L := by
    rw [numJac_map_ringHom]
    exact not_pow_dvd_mvPoly_map_of_not_pow_dvd_charZero iKL (by omega) hnoJ
  have hno_line : ∀ (c α β : K) {k : ℕ}, α ≠ 0 → 2 ≤ k →
      min (m_q₁ - m_p₁) (m_q₂ - m_p₂) ≤ k →
      ∀ Q : MvPolynomial (Fin 2) L, Irreducible Q →
      ¬ Q ^ k ∣
        MvPolynomial.C (iKL α) * (R₂L - MvPolynomial.C ((q.map iKL).eval (iKL c)) * ML) -
          MvPolynomial.C (iKL β) * (R₁L - MvPolynomial.C ((p.map iKL).eval (iKL c)) * ML) := by
    intro c α β k hα hk hle Q hQ hQk
    have hrew :
        MvPolynomial.C (iKL α) * (R₂L - MvPolynomial.C ((q.map iKL).eval (iKL c)) * ML) -
          MvPolynomial.C (iKL β) * (R₁L - MvPolynomial.C ((p.map iKL).eval (iKL c)) * ML) =
        MvPolynomial.C (-iKL α * (q.map iKL).eval (iKL c) + iKL β * (p.map iKL).eval (iKL c)) * ML +
          MvPolynomial.C (-iKL β) * R₁L + MvPolynomial.C (iKL α) * R₂L := by
      simp only [map_add, map_neg, map_mul]; ring
    rw [hrew] at hQk
    have hQ_nprim : ¬ (Q ∣ ML ∧ Q ∣ R₁L ∧ Q ∣ R₂L) :=
      fun ⟨h1, h2, h3⟩ => hQ.not_isUnit (hprimL Q h1 h2 h3)
    have hαL : iKL α ≠ 0 := fun h0 => hα (iKL.injective (h0.trans (map_zero iKL).symm))
    have hQk_J := (cremona_pow_dvd_numJac_and_contraction_of_pow_dvd_linear_comb ΨL hML hQ hQ_nprim
      (hΨL_inv 0 R₁ hΨ0) (hΨL_inv 1 R₂ hΨ1) (Or.inr (Or.inr hαL)) hk hQk).1
    exact hnoJL Q hQ (dvd_trans (pow_dvd_pow Q hle) hQk_J)
  exact not_isPlanarKellerPair_of_arbitrary_twoSided_cremona_generalCurve_twoPoints
    hwrL hpar₀ hu₀ (iKL c₁) (iKL c₂) (iKL α₁) (iKL β₁) (iKL α₂) (iKL β₂)
    (fun h => hc₁₂ (iKL.injective h))
    (fun h0 => hα₁ (iKL.injective (h0.trans (map_zero iKL).symm)))
    (fun h0 => hα₂ (iKL.injective (h0.trans (map_zero iKL).symm)))
    hmp₁ (by omega) hmp₂ (by omega)
    (map_taylor_factor_ringHom iKL p P₁ c₁ m_p₁ hP₁_fac)
    (by rw [Polynomial.coeff_map]; exact fun h0 => hP₁_nz (iKL.injective (h0.trans (map_zero iKL).symm)))
    (map_tangent_taylor_factor_ringHom iKL p q Q₁ c₁ α₁ β₁ m_q₁ hQ₁_fac)
    (map_taylor_factor_ringHom iKL p P₂ c₂ m_p₂ hP₂_fac)
    (by rw [Polynomial.coeff_map]; exact fun h0 => hP₂_nz (iKL.injective (h0.trans (map_zero iKL).symm)))
    (map_tangent_taylor_factor_ringHom iKL p q Q₂ c₂ α₂ β₂ m_q₂ hQ₂_fac)
    φL' ΨL hML (hΨL_inv 0 R₁ hΨ0) (hΨL_inv 1 R₂ hΨ1)
    (hno_line c₁ α₁ β₁ hα₁ (by omega) (Nat.min_le_left _ _))
    (hno_line c₂ α₂ β₂ hα₂ (by omega) (Nat.min_le_right _ _))
    hFL₁.symm hFL₂.symm hKL

/-- **All-Depth Infinity + Point Bounded-`numJac`-Multiplicity Exclusion**:
for any non-collinear curve `(p(w), q(w))` with `2 ≤ p.natDegree < q.natDegree` and one point `c ∈ K`
of contact excess `m_q - m_p ≥ 2`, excludes 100% of `(φ, Ψ) ∈ Cr₂(K) × Cr₂(K)` whose primitive
inverse satisfies `¬ P ^ min p.natDegree (m_q - m_p) ∣ numJac M R₁ R₂` (with zero direct hypothesis
on `M` or `L_c`). -/
theorem not_isPlanarKellerPair_of_arbitrary_twoSided_cremona_infinity_and_point_bounded_numJac
    {K : Type*} [Field K] [CharZero K]
    {p q u v : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0)
    (hp_deg : 2 ≤ p.natDegree) (hpq : p.natDegree < q.natDegree)
    (c α β : K) (hα : α ≠ 0) {m_p m_q : ℕ} (hmp : 1 ≤ m_p) (hmpq : m_p + 2 ≤ m_q)
    {P_tilde Q_tilde : Polynomial K}
    (hP_fac : (p - Polynomial.C (p.eval c)).comp (Polynomial.X + Polynomial.C c) =
      Polynomial.X ^ m_p * P_tilde)
    (hP_nz : P_tilde.coeff 0 ≠ 0)
    (hQ_fac : (Polynomial.C α * (q - Polynomial.C (q.eval c)) -
      Polynomial.C β * (p - Polynomial.C (p.eval c))).comp (Polynomial.X + Polynomial.C c) =
      Polynomial.X ^ m_q * Q_tilde)
    (φ Ψ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    {R₁ R₂ M F₁ F₂ : MvPolynomial (Fin 2) K}
    (hM : M ≠ 0)
    (hprim : ∀ d : MvPolynomial (Fin 2) K, d ∣ M → d ∣ R₁ → d ∣ R₂ → IsUnit d)
    (hΨ0 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)) =
      algebraMap _ _ R₁ / algebraMap _ _ M)
    (hΨ1 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1)) =
      algebraMap _ _ R₂ / algebraMap _ _ M)
    (hnoJ : ∀ P : MvPolynomial (Fin 2) K, Irreducible P →
      ¬ P ^ min p.natDegree (m_q - m_p) ∣ numJac M R₁ R₂)
    (hF₁ : φ (sweepFieldEmbedding hwr hpar hu
        (Ψ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)))) =
      algebraMap _ _ F₁)
    (hF₂ : φ (sweepFieldEmbedding hwr hpar hu
        (Ψ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1)))) =
      algebraMap _ _ F₂) :
    ¬ IsPlanarKellerPair F₁ F₂ := by
  intro hK
  let L := AlgebraicClosure K
  let iKL := algebraMap K L
  let amK := algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
  let amL := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
  obtain ⟨hwrL, u₀, v₀, _, _, hpar₀, hu₀, _, φL', hFL₁, hFL₂, hKL⟩ :=
    twoSided_cremona_algClosed_transfer hwr hpar hu φ Ψ hF₁.symm hF₂.symm hK
  let ΨL := baseChangeCremona iKL Ψ
  let ML := MvPolynomial.map iKL M
  let R₁L := MvPolynomial.map iKL R₁
  let R₂L := MvPolynomial.map iKL R₂
  have hML : ML ≠ 0 :=
    fun h0 => hM (MvPolynomial.map_injective iKL iKL.injective (h0.trans (map_zero _).symm))
  have hprimL := isPrimTriple_mvPoly_map iKL hM hprim
  have hΨL_inv : ∀ (j : Fin 2) (R : MvPolynomial (Fin 2) K),
      Ψ.symm (amK (X j)) = amK R / amK M →
      ΨL.symm (amL (X j)) = amL (MvPolynomial.map iKL R) / amL ML := by
    intro j R hinv
    have h1 : amL (X j) = baseChangeFracHom iKL (amK (X j)) := by
      rw [baseChangeFracHom_algebraMap, MvPolynomial.map_X]
    rw [h1, baseChangeCremona_symm_fracHom, hinv, map_div₀,
      baseChangeFracHom_algebraMap, baseChangeFracHom_algebraMap]
  have hpL_deg : (p.map iKL).natDegree = p.natDegree :=
    Polynomial.natDegree_map_eq_of_injective iKL.injective p
  have hqL_deg : (q.map iKL).natDegree = q.natDegree :=
    Polynomial.natDegree_map_eq_of_injective iKL.injective q
  have hnoJL : ∀ Q : MvPolynomial (Fin 2) L, Irreducible Q →
      ¬ Q ^ min p.natDegree (m_q - m_p) ∣ numJac ML R₁L R₂L := by
    rw [numJac_map_ringHom]
    exact not_pow_dvd_mvPoly_map_of_not_pow_dvd_charZero iKL (by omega) hnoJ
  have hnoM : ∀ Q : MvPolynomial (Fin 2) L, Irreducible Q →
      ¬ Q ^ (p.map iKL).natDegree ∣ ML := by
    rw [hpL_deg]
    intro Q hQ hQp
    have hQ_nprim : ¬ (Q ∣ ML ∧ Q ∣ R₁L ∧ Q ∣ R₂L) :=
      fun ⟨h1, h2, h3⟩ => hQ.not_isUnit (hprimL Q h1 h2 h3)
    have hQp' : Q ^ p.natDegree ∣ MvPolynomial.C (1 : L) * ML + MvPolynomial.C 0 * R₁L +
        MvPolynomial.C 0 * R₂L := by simpa [map_one, map_zero] using hQp
    have hQp_J := (cremona_pow_dvd_numJac_and_contraction_of_pow_dvd_linear_comb ΨL hML hQ hQ_nprim
      (hΨL_inv 0 R₁ hΨ0) (hΨL_inv 1 R₂ hΨ1) (Or.inl one_ne_zero) hp_deg hQp').1
    exact hnoJL Q hQ (dvd_trans (pow_dvd_pow Q (Nat.min_le_left _ _)) hQp_J)
  have hnoL : ∀ Q : MvPolynomial (Fin 2) L, Irreducible Q →
      ¬ Q ^ (m_q - m_p) ∣
        MvPolynomial.C (iKL α) * (R₂L - MvPolynomial.C ((q.map iKL).eval (iKL c)) * ML) -
          MvPolynomial.C (iKL β) * (R₁L - MvPolynomial.C ((p.map iKL).eval (iKL c)) * ML) := by
    intro Q hQ hQk
    have hrew :
        MvPolynomial.C (iKL α) * (R₂L - MvPolynomial.C ((q.map iKL).eval (iKL c)) * ML) -
          MvPolynomial.C (iKL β) * (R₁L - MvPolynomial.C ((p.map iKL).eval (iKL c)) * ML) =
        MvPolynomial.C (-iKL α * (q.map iKL).eval (iKL c) + iKL β * (p.map iKL).eval (iKL c)) * ML +
          MvPolynomial.C (-iKL β) * R₁L + MvPolynomial.C (iKL α) * R₂L := by
      simp only [map_add, map_neg, map_mul]; ring
    rw [hrew] at hQk
    have hQ_nprim : ¬ (Q ∣ ML ∧ Q ∣ R₁L ∧ Q ∣ R₂L) :=
      fun ⟨h1, h2, h3⟩ => hQ.not_isUnit (hprimL Q h1 h2 h3)
    have hαL : iKL α ≠ 0 := fun h0 => hα (iKL.injective (h0.trans (map_zero iKL).symm))
    have hQk_J := (cremona_pow_dvd_numJac_and_contraction_of_pow_dvd_linear_comb ΨL hML hQ hQ_nprim
      (hΨL_inv 0 R₁ hΨ0) (hΨL_inv 1 R₂ hΨ1) (Or.inr (Or.inr hαL)) (by omega) hQk).1
    exact hnoJL Q hQ (dvd_trans (pow_dvd_pow Q (Nat.min_le_right _ _)) hQk_J)
  exact not_isPlanarKellerPair_of_arbitrary_twoSided_cremona_generalCurve_infinity_and_point
    hwrL hpar₀ hu₀ (by rw [hpL_deg]; omega) (by rw [hpL_deg, hqL_deg]; exact hpq)
    (iKL c) (iKL α) (iKL β)
    (fun h0 => hα (iKL.injective (h0.trans (map_zero iKL).symm)))
    hmp (by omega)
    (map_taylor_factor_ringHom iKL p P_tilde c m_p hP_fac)
    (by rw [Polynomial.coeff_map]; exact fun h0 => hP_nz (iKL.injective (h0.trans (map_zero iKL).symm)))
    (map_tangent_taylor_factor_ringHom iKL p q Q_tilde c α β m_q hQ_fac)
    φL' ΨL hML (hΨL_inv 0 R₁ hΨ0) (hΨL_inv 1 R₂ hΨ1) hnoM hnoL
    hFL₁.symm hFL₂.symm hKL

/-! ### Section 3: Non-Concurrent Inflection Pigeonhole Exclusion (`N ≥ 2 s + 2`) & Degree-`6` Witness -/

private lemma exists_sorted_triple_of_distinct {N : ℕ}
    {a b c : Fin N} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {P : Fin N → Prop} (ha : P a) (hb : P b) (hc : P c) :
    ∃ i j r : Fin N, i < j ∧ j < r ∧ P i ∧ P j ∧ P r := by
  rcases lt_or_gt_of_ne hab with hab' | hba'
  · rcases lt_or_gt_of_ne hbc with hbc' | hcb'
    · exact ⟨a, b, c, hab', hbc', ha, hb, hc⟩
    · rcases lt_or_gt_of_ne hac with hac' | hca'
      · exact ⟨a, c, b, hac', hcb', ha, hc, hb⟩
      · exact ⟨c, a, b, hca', hab', hc, ha, hb⟩
  · rcases lt_or_gt_of_ne hac with hac' | hca'
    · exact ⟨b, a, c, hba', hac', hb, ha, hc⟩
    · rcases lt_or_gt_of_ne hbc with hbc' | hcb'
      · exact ⟨b, c, a, hbc', hca', hb, hc, ha⟩
      · exact ⟨c, b, a, hcb', hba', hc, hb, ha⟩

private lemma exists_two_unhit_of_at_most_two_per_source
    {α : Type*} [DecidableEq α] {N : ℕ}
    (S : Finset α) (Hit : Fin N → Prop) (Rel : α → Fin N → Prop)
    (hN : 2 * S.card + 2 ≤ N)
    (hcover : ∀ i : Fin N, Hit i → ∃ q ∈ S, Rel q i)
    (hno3 : ∀ q ∈ S, ∀ i j r : Fin N, i < j → j < r → ¬ (Rel q i ∧ Rel q j ∧ Rel q r)) :
    ∃ i₁ i₂ : Fin N, i₁ ≠ i₂ ∧ ¬ Hit i₁ ∧ ¬ Hit i₂ := by
  classical
  let T : α → Finset (Fin N) := fun q => Finset.univ.filter (fun i => Rel q i)
  have hT_le : ∀ q ∈ S, (T q).card ≤ 2 := by
    intro q hq
    by_contra hgt
    have h2lt : 2 < (T q).card := by omega
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp h2lt
    have ha' : Rel q a := (Finset.mem_filter.mp ha).2
    have hb' : Rel q b := (Finset.mem_filter.mp hb).2
    have hc' : Rel q c := (Finset.mem_filter.mp hc).2
    obtain ⟨i, j, r, hij, hjr, hi, hj, hr⟩ :=
      exists_sorted_triple_of_distinct hab hac hbc ha' hb' hc'
    exact hno3 q hq i j r hij hjr ⟨hi, hj, hr⟩
  let H : Finset (Fin N) := Finset.univ.filter (fun i => Hit i)
  let U : Finset (Fin N) := Finset.univ.filter (fun i => ¬ Hit i)
  have hH_sub : H ⊆ S.biUnion T := by
    intro i hi
    obtain ⟨q, hqS, hqi⟩ := hcover i (Finset.mem_filter.mp hi).2
    exact Finset.mem_biUnion.mpr ⟨q, hqS, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hqi⟩⟩
  have hH_card : H.card ≤ 2 * S.card := by
    calc
      H.card ≤ (S.biUnion T).card := Finset.card_le_card hH_sub
      _ ≤ ∑ q ∈ S, (T q).card := Finset.card_biUnion_le
      _ ≤ ∑ _q ∈ S, 2 := Finset.sum_le_sum hT_le
      _ = 2 * S.card := by simp [mul_comm]
  have hdisj : Disjoint H U := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
  have hunion : H ∪ U = Finset.univ := by
    ext i; simp only [H, U, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact iff_true_intro (Classical.em (Hit i))
  have hsum : H.card + U.card = N := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_fin]
  have hU_gt : 1 < U.card := by omega
  obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ := Finset.one_lt_card.mp hU_gt
  exact ⟨i₁, i₂, hne, (Finset.mem_filter.mp hi₁).2, (Finset.mem_filter.mp hi₂).2⟩

/-- `3 × 3` determinant of the projective tangent lines at `c i, c j, c r` with respect to `(M, R₁, R₂)`. -/
def tangentLineDet3 {L : Type*} [CommRing L] {N : ℕ}
    (p q : Polynomial L) (c α β : Fin N → L) (i j r : Fin N) : L :=
  det3
    (-α i * q.eval (c i) + β i * p.eval (c i))
    (-α j * q.eval (c j) + β j * p.eval (c j))
    (-α r * q.eval (c r) + β r * p.eval (c r))
    (-β i) (-β j) (-β r)
    (α i) (α j) (α r)

/-- **Position-Independent, Multiplicity-Independent, Pole-Order-Independent All-Depth Pigeonhole
Exclusion (`N ≥ 2 s + 2` Non-Concurrent Inflection Tangents)**:
over **any** `[Field L] [CharZero L]` (no `IsAlgClosed` required), if `(p(w), q(w))` has `N`
distinct contact points `c : Fin N → L` with excesses `m_q i - m_p i ≥ 2` whose projective tangent
lines are pairwise non-concurrent (`tangentLineDet3 ≠ 0` for `i < j < r`), then **every**
arbitrary-depth `(φ, Ψ) ∈ Cr₂(L) × Cr₂(L)` whose inverse `(R₁/M, R₂/M)` (`M ≠ 0`) has
`numJac M R₁ R₂` supported on a set `S` of `≤ s` non-common-factor generators (`2 * S.card + 2 ≤ N`)
is unconditionally excluded — with **zero** hypotheses on pole orders, `numJac` multiplicities,
`IsRelPrime M R₁`, or where the contracted curves of `Ψ⁻¹` land in `ℙ²`. -/
theorem not_isPlanarKellerPair_of_arbitrary_twoSided_cremona_nonconcurrent_inflectionTangents
    {L : Type*} [Field L] [CharZero L]
    {p q u v : Polynomial L}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0)
    {N : ℕ} (c α β : Fin N → L)
    (hc_inj : Function.Injective c)
    (hα : ∀ i : Fin N, α i ≠ 0)
    (hdet : ∀ i j r : Fin N, i < j → j < r → tangentLineDet3 p q c α β i j r ≠ 0)
    (m_p m_q : Fin N → ℕ)
    (hmp : ∀ i : Fin N, 1 ≤ m_p i)
    (hmpq : ∀ i : Fin N, m_p i + 2 ≤ m_q i)
    (P_t Q_t : Fin N → Polynomial L)
    (hP_fac : ∀ i : Fin N,
      (p - Polynomial.C (p.eval (c i))).comp (Polynomial.X + Polynomial.C (c i)) =
        Polynomial.X ^ m_p i * P_t i)
    (hP_nz : ∀ i : Fin N, (P_t i).coeff 0 ≠ 0)
    (hQ_fac : ∀ i : Fin N,
      (Polynomial.C (α i) * (q - Polynomial.C (q.eval (c i))) -
        Polynomial.C (β i) * (p - Polynomial.C (p.eval (c i)))).comp
          (Polynomial.X + Polynomial.C (c i)) =
        Polynomial.X ^ m_q i * Q_t i)
    (φ Ψ : FractionRing (MvPolynomial (Fin 2) L) ≃ₐ[L] FractionRing (MvPolynomial (Fin 2) L))
    {R₁ R₂ M F₁ F₂ : MvPolynomial (Fin 2) L}
    (hM : M ≠ 0)
    (hΨ0 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 0)) =
      algebraMap _ _ R₁ / algebraMap _ _ M)
    (hΨ1 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 1)) =
      algebraMap _ _ R₂ / algebraMap _ _ M)
    (S : Finset (MvPolynomial (Fin 2) L))
    (hN_card : 2 * S.card + 2 ≤ N)
    (hS_prim : ∀ Q ∈ S, ¬ (Q ∣ M ∧ Q ∣ R₁ ∧ Q ∣ R₂))
    (hS_supp : ∀ P : MvPolynomial (Fin 2) L, Irreducible P → P ∣ numJac M R₁ R₂ →
      ∃ Q ∈ S, Q ∣ P)
    (hF₁ : φ (sweepFieldEmbedding hwr hpar hu
        (Ψ (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 0)))) =
      algebraMap _ _ F₁)
    (hF₂ : φ (sweepFieldEmbedding hwr hpar hu
        (Ψ (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 1)))) =
      algebraMap _ _ F₂) :
    ¬ IsPlanarKellerPair F₁ F₂ := by
  classical
  let Lform : Fin N → MvPolynomial (Fin 2) L := fun i =>
    MvPolynomial.C (α i) * (R₂ - MvPolynomial.C (q.eval (c i)) * M) -
      MvPolynomial.C (β i) * (R₁ - MvPolynomial.C (p.eval (c i)) * M)
  have hLform_eq : ∀ i : Fin N, Lform i =
      MvPolynomial.C (-α i * q.eval (c i) + β i * p.eval (c i)) * M +
        MvPolynomial.C (-β i) * R₁ + MvPolynomial.C (α i) * R₂ := by
    intro i; dsimp only [Lform]; simp only [map_add, map_neg, map_mul]; ring
  let Hit : Fin N → Prop := fun i =>
    ∃ P : MvPolynomial (Fin 2) L, Irreducible P ∧ P ^ 2 ∣ Lform i
  let Rel : MvPolynomial (Fin 2) L → Fin N → Prop := fun Q i => Q ∣ Lform i
  have hcover : ∀ i : Fin N, Hit i → ∃ Q ∈ S, Rel Q i := by
    intro i ⟨P, hP_irr, hP2⟩
    have hP2' : P ^ 2 ∣
        MvPolynomial.C (-α i * q.eval (c i) + β i * p.eval (c i)) * M +
          MvPolynomial.C (-β i) * R₁ + MvPolynomial.C (α i) * R₂ := by
      rw [← hLform_eq i]; exact hP2
    have hPJ : P ∣ numJac M R₁ R₂ := by
      have h1 := pow_pred_dvd_numJac_of_pow_dvd_linear_comb (Or.inr (Or.inr (hα i))) hP2'
      change P ^ 1 ∣ numJac M R₁ R₂ at h1
      simpa only [pow_one] using h1
    obtain ⟨Q, hQS, hQP⟩ := hS_supp P hP_irr hPJ
    have hPL : P ∣ Lform i := by rw [sq] at hP2; exact dvd_of_mul_right_dvd hP2
    exact ⟨Q, hQS, dvd_trans hQP hPL⟩
  have hno3 : ∀ Q ∈ S, ∀ i j r : Fin N, i < j → j < r → ¬ (Rel Q i ∧ Rel Q j ∧ Rel Q r) := by
    intro Q hQS i j r hij hjr ⟨hi, hj, hr⟩
    dsimp only [Rel] at hi hj hr
    rw [hLform_eq i] at hi
    rw [hLform_eq j] at hj
    rw [hLform_eq r] at hr
    exact hS_prim Q hQS
      (dvd_all_three_of_dvd_three_indep_linear_comb (hdet i j r hij hjr) hi hj hr)
  obtain ⟨i₁, i₂, hi₁₂, hnh₁, hnh₂⟩ :=
    exists_two_unhit_of_at_most_two_per_source S Hit Rel hN_card hcover hno3
  refine not_isPlanarKellerPair_of_arbitrary_twoSided_cremona_generalCurve_twoPoints
    hwr hpar hu (c i₁) (c i₂) (α i₁) (β i₁) (α i₂) (β i₂)
    (fun h => hi₁₂ (hc_inj h)) (hα i₁) (hα i₂)
    (hmp i₁) (by have := hmpq i₁; omega) (hmp i₂) (by have := hmpq i₂; omega)
    (hP_fac i₁) (hP_nz i₁) (hQ_fac i₁) (hP_fac i₂) (hP_nz i₂) (hQ_fac i₂)
    φ Ψ hM hΨ0 hΨ1 ?_ ?_ hF₁ hF₂
  · intro P hP hPk
    exact hnh₁ ⟨P, hP, dvd_trans (pow_dvd_pow P (by have := hmpq i₁; omega)) hPk⟩
  · intro P hP hPk
    exact hnh₂ ⟨P, hP, dvd_trans (pow_dvd_pow P (by have := hmpq i₂; omega)) hPk⟩

/-- **Four-Inflection Prime-Power-`numJac` All-Depth Exclusion**:
over any `[Field L] [CharZero L]`, if `(p(w), q(w))` has `4` distinct points `c : Fin 4 → L` of
contact excess `≥ 2` with pairwise non-concurrent projective tangent lines, then **every**
`(φ, Ψ) ∈ Cr₂(L) × Cr₂(L)` whose reduced inverse `(R₁/M, R₂/M)` (`M ≠ 0`) has prime-power Jacobian
numerator `numJac M R₁ R₂ = C κ * P₀ ^ e` (`κ ≠ 0`, `Irreducible P₀`, `¬ (P₀ ∣ M ∧ P₀ ∣ R₁ ∧ P₀ ∣ R₂)`,
arbitrary `e : ℕ`) is unconditionally excluded. -/
theorem not_isPlanarKellerPair_of_arbitrary_twoSided_cremona_fourInflections_primePower_numJac
    {L : Type*} [Field L] [CharZero L]
    {p q u v : Polynomial L}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0)
    (c α β : Fin 4 → L)
    (hc_inj : Function.Injective c)
    (hα : ∀ i : Fin 4, α i ≠ 0)
    (hdet : ∀ i j r : Fin 4, i < j → j < r → tangentLineDet3 p q c α β i j r ≠ 0)
    (m_p m_q : Fin 4 → ℕ)
    (hmp : ∀ i : Fin 4, 1 ≤ m_p i)
    (hmpq : ∀ i : Fin 4, m_p i + 2 ≤ m_q i)
    (P_t Q_t : Fin 4 → Polynomial L)
    (hP_fac : ∀ i : Fin 4,
      (p - Polynomial.C (p.eval (c i))).comp (Polynomial.X + Polynomial.C (c i)) =
        Polynomial.X ^ m_p i * P_t i)
    (hP_nz : ∀ i : Fin 4, (P_t i).coeff 0 ≠ 0)
    (hQ_fac : ∀ i : Fin 4,
      (Polynomial.C (α i) * (q - Polynomial.C (q.eval (c i))) -
        Polynomial.C (β i) * (p - Polynomial.C (p.eval (c i)))).comp
          (Polynomial.X + Polynomial.C (c i)) =
        Polynomial.X ^ m_q i * Q_t i)
    (φ Ψ : FractionRing (MvPolynomial (Fin 2) L) ≃ₐ[L] FractionRing (MvPolynomial (Fin 2) L))
    {R₁ R₂ M P₀ F₁ F₂ : MvPolynomial (Fin 2) L} {κ : L} {e : ℕ}
    (hM : M ≠ 0) (hκ : κ ≠ 0) (hP₀ : Irreducible P₀)
    (hP₀_prim : ¬ (P₀ ∣ M ∧ P₀ ∣ R₁ ∧ P₀ ∣ R₂))
    (hΨ0 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 0)) =
      algebraMap _ _ R₁ / algebraMap _ _ M)
    (hΨ1 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 1)) =
      algebraMap _ _ R₂ / algebraMap _ _ M)
    (hJ_eq : numJac M R₁ R₂ = MvPolynomial.C κ * P₀ ^ e)
    (hF₁ : φ (sweepFieldEmbedding hwr hpar hu
        (Ψ (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 0)))) =
      algebraMap _ _ F₁)
    (hF₂ : φ (sweepFieldEmbedding hwr hpar hu
        (Ψ (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 1)))) =
      algebraMap _ _ F₂) :
    ¬ IsPlanarKellerPair F₁ F₂ := by
  classical
  refine not_isPlanarKellerPair_of_arbitrary_twoSided_cremona_nonconcurrent_inflectionTangents
    hwr hpar hu c α β hc_inj hα hdet m_p m_q hmp hmpq P_t Q_t hP_fac hP_nz hQ_fac
    φ Ψ hM hΨ0 hΨ1 {P₀} (by simp) (by intro Q hQ; rw [Finset.mem_singleton.mp hQ]; exact hP₀_prim)
    ?_ hF₁ hF₂
  intro P hP_irr hPJ
  rw [hJ_eq] at hPJ
  have hκ_u : IsUnit (MvPolynomial.C κ : MvPolynomial (Fin 2) L) :=
    (isUnit_iff_ne_zero.mpr hκ).map MvPolynomial.C
  have hP_pow : P ∣ P₀ ^ e :=
    (hP_irr.prime.dvd_or_dvd hPJ).resolve_left
      (fun hd => hP_irr.not_isUnit (isUnit_of_dvd_unit hd hκ_u))
  have hP_P₀ : P ∣ P₀ := hP_irr.prime.dvd_of_dvd_pow hP_pow
  have hassoc : Associated P₀ P := (hP₀.dvd_iff.mp hP_P₀).resolve_left hP_irr.not_isUnit
  exact ⟨P₀, Finset.mem_singleton_self P₀, hassoc.dvd⟩

/-- Generic degree-`6` polynomial curve `q(w) = 2 w⁶ - 18 w⁵ + 55 w⁴ - 60 w³` with four rational
inflection points `c = 0, 1, 2, 3` (`q''(w) = 60 w (w - 1)(w - 2)(w - 3)`) whose projective
tangent lines are pairwise non-concurrent (`det3 = -880, 2160, 2160, -880`). -/
def sexticQ (K : Type*) [CommRing K] : Polynomial K :=
  Polynomial.C 2 * Polynomial.X ^ 6 - Polynomial.C 18 * Polynomial.X ^ 5 +
    Polynomial.C 55 * Polynomial.X ^ 4 - Polynomial.C 60 * Polynomial.X ^ 3

/-- Derivative `q'(w) = 12 w⁵ - 90 w⁴ + 220 w³ - 180 w²` of `sexticQ K`. -/
def sexticV (K : Type*) [CommRing K] : Polynomial K :=
  Polynomial.C 12 * Polynomial.X ^ 5 - Polynomial.C 90 * Polynomial.X ^ 4 +
    Polynomial.C 220 * Polynomial.X ^ 3 - Polynomial.C 180 * Polynomial.X ^ 2

private lemma sexticQ_deriv {K : Type*} [CommRing K] :
    (sexticQ K).derivative = sexticV K := by
  unfold sexticQ sexticV
  simp only [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_mul,
    Polynomial.derivative_C, zero_mul, zero_add, Polynomial.derivative_X_pow]
  simp only [Polynomial.C_eq_natCast, map_ofNat]
  norm_num
  ring

theorem sextic_curve_parallel {K : Type*} [CommRing K] :
    (Polynomial.X : Polynomial K).derivative * sexticV K = (sexticQ K).derivative * 1 := by
  rw [Polynomial.derivative_X, one_mul, mul_one, sexticQ_deriv]

theorem sextic_curve_wronskian_ne {K : Type*} [Field K] [CharZero K] :
    (Polynomial.X : Polynomial K).derivative * (sexticQ K).derivative.derivative ≠
      (sexticQ K).derivative * (Polynomial.X : Polynomial K).derivative.derivative := by
  rw [Polynomial.derivative_X, Polynomial.derivative_one, one_mul, mul_zero, sexticQ_deriv]
  unfold sexticV
  intro h0
  have hc := congrArg (fun f => Polynomial.coeff f 4) h0
  simp only [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_mul,
    Polynomial.derivative_C, zero_mul, zero_add, Polynomial.derivative_X_pow,
    Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
    Polynomial.coeff_mul_X_pow', Polynomial.coeff_zero] at hc
  simp at hc

/-- **All-Depth Exclusion of ALL Prime-Power-`numJac` Cremona Maps on the Degree-`6` Four-Inflection
Curve `(w, 2 w⁶ - 18 w⁵ + 55 w⁴ - 60 w³)`**:
excludes **100%** of `(φ, Ψ) ∈ Cr₂(K) × Cr₂(K)` whose reduced inverse `(R₁/M, R₂/M)` has
`numJac M R₁ R₂ = C κ * P₀ ^ e` for **any** `κ ≠ 0`, **any** irreducible curve `P₀ ∈ K[u₁, u₂]`,
**any** exponent `e : ℕ`, and **any** pole denominator `M ≠ 0`. -/
theorem not_isPlanarKellerPair_of_arbitrary_preCremona_sextic_primePower_numJac
    {K : Type*} [Field K] [CharZero K]
    (φ Ψ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    {R₁ R₂ M P₀ F₁ F₂ : MvPolynomial (Fin 2) K} {κ : K} {e : ℕ}
    (hM : M ≠ 0) (hκ : κ ≠ 0) (hP₀ : Irreducible P₀)
    (hP₀_prim : ¬ (P₀ ∣ M ∧ P₀ ∣ R₁ ∧ P₀ ∣ R₂))
    (hΨ0 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)) =
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) R₁ /
        algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) M)
    (hΨ1 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1)) =
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) R₂ /
        algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) M)
    (hJ_eq : numJac M R₁ R₂ = MvPolynomial.C κ * P₀ ^ e)
    (hF₁ : φ (sweepFieldEmbedding (p := Polynomial.X) (q := sexticQ K)
        (u := (1 : Polynomial K)) (v := sexticV K)
        (sextic_curve_wronskian_ne (K := K)) (sextic_curve_parallel (K := K)) one_ne_zero
        (Ψ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)))) =
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₁)
    (hF₂ : φ (sweepFieldEmbedding (p := Polynomial.X) (q := sexticQ K)
        (u := (1 : Polynomial K)) (v := sexticV K)
        (sextic_curve_wronskian_ne (K := K)) (sextic_curve_parallel (K := K)) one_ne_zero
        (Ψ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1)))) =
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₂) :
    ¬ IsPlanarKellerPair F₁ F₂ := by
  let c : Fin 4 → K := ![(0 : K), 1, 2, 3]
  let α : Fin 4 → K := ![(1 : K), 1, 1, 1]
  let β : Fin 4 → K := ![(0 : K), -38, -16, -54]
  let Q_t : Fin 4 → Polynomial K :=
    ![Polynomial.C 2 * Polynomial.X ^ 3 - Polynomial.C 18 * Polynomial.X ^ 2 +
        Polynomial.C 55 * Polynomial.X - Polynomial.C 60,
      Polynomial.C 2 * Polynomial.X ^ 3 - Polynomial.C 6 * Polynomial.X ^ 2 -
        Polynomial.C 5 * Polynomial.X + Polynomial.C 20,
      Polynomial.C 2 * Polynomial.X ^ 3 + Polynomial.C 6 * Polynomial.X ^ 2 -
        Polynomial.C 5 * Polynomial.X - Polynomial.C 20,
      Polynomial.C 2 * Polynomial.X ^ 3 + Polynomial.C 18 * Polynomial.X ^ 2 +
        Polynomial.C 55 * Polynomial.X + Polynomial.C 60]
  refine not_isPlanarKellerPair_of_arbitrary_twoSided_cremona_fourInflections_primePower_numJac
    (p := Polynomial.X) (q := sexticQ K) (u := (1 : Polynomial K)) (v := sexticV K)
    (sextic_curve_wronskian_ne (K := K)) (sextic_curve_parallel (K := K)) one_ne_zero
    c α β
    (by intro i j hij; fin_cases i <;> fin_cases j <;> simp [c] at hij ⊢)
    (by intro i; fin_cases i <;> simp [α])
    (by
      intro i j r hij hjr
      fin_cases i <;> fin_cases j <;> fin_cases r <;>
        (first | omega | (unfold tangentLineDet3 det3 sexticQ; simp [c, α, β]; norm_num)))
    (fun _ => 1) (fun _ => 3)
    (fun _ => le_refl 1) (fun _ => le_refl 3)
    (fun _ => 1) Q_t
    (by intro i; fin_cases i <;> simp [c])
    (by intro _; simp)
    (by
      intro i; fin_cases i <;>
      · unfold sexticQ
        dsimp only [c, α, β, Q_t]
        norm_num [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
        simp only [map_ofNat]
        ring)
    φ Ψ hM hκ hP₀ hP₀_prim hΨ0 hΨ1 hJ_eq hF₁ hF₂

private lemma irreducible_X0_add_X1_sq {K : Type*} [Field K] :
    Irreducible ((X 0 : MvPolynomial (Fin 2) K) + X 1 ^ 2) := by
  set S : MvPolynomial (Fin 2) K := X 0 + X 1 ^ 2
  let e := MvPolynomial.finSuccEquiv K 1
  have he_X0 : e (X 0) = Polynomial.X := MvPolynomial.finSuccEquiv_X_zero
  have he_X1 : e (X 1) = Polynomial.C (X (0 : Fin 1)) :=
    MvPolynomial.finSuccEquiv_X_succ (j := 0)
  have heS : e S = Polynomial.X + Polynomial.C (X (0 : Fin 1) ^ 2) := by
    dsimp only [S]; rw [map_add, map_pow, he_X0, he_X1, ← Polynomial.C_pow]
  have hmonic : (e S).Monic := by rw [heS]; exact Polynomial.monic_X_add_C _
  have hdeg1 : (e S).natDegree = 1 := by rw [heS]; exact Polynomial.natDegree_X_add_C _
  have hnu : ¬ IsUnit S := by
    intro hU
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit (hU.map e.toRingHom)
    change (e S).natDegree = 0 at h0
    rw [hdeg1] at h0; exact one_ne_zero h0
  refine ⟨hnu, fun A B hAB => ?_⟩
  have hAB_e : e S = e A * e B := by rw [hAB, map_mul]
  have heS_ne : e S ≠ 0 := hmonic.ne_zero
  have heA_ne : e A ≠ 0 := left_ne_zero_of_mul (hAB_e ▸ heS_ne)
  have heB_ne : e B ≠ 0 := right_ne_zero_of_mul (hAB_e ▸ heS_ne)
  have hsum : (e A).natDegree + (e B).natDegree = 1 := by
    rw [← Polynomial.natDegree_mul heA_ne heB_ne, ← hAB_e, hdeg1]
  have hlead : (e A).leadingCoeff * (e B).leadingCoeff = 1 := by
    rw [← Polynomial.leadingCoeff_mul, ← hAB_e, hmonic.leadingCoeff]
  have hunit_of_deg0 : ∀ Q : MvPolynomial (Fin 2) K, (e Q).natDegree = 0 →
      IsUnit (e Q).leadingCoeff → IsUnit Q := by
    intro Q hdegQ hlc
    have hQeq : e Q = Polynomial.C (e Q).leadingCoeff := by
      rw [Polynomial.leadingCoeff, hdegQ]
      exact Polynomial.eq_C_of_natDegree_eq_zero hdegQ
    have heQ_u : IsUnit (e Q) := by rw [hQeq]; exact hlc.map Polynomial.C
    simpa using heQ_u.map e.symm.toRingHom
  rcases (by omega : (e A).natDegree = 0 ∨ (e B).natDegree = 0) with hA0 | hB0
  · exact Or.inl (hunit_of_deg0 A hA0 (isUnit_iff_exists_inv.mpr ⟨_, hlead⟩))
  · exact Or.inr (hunit_of_deg0 B hB0 (isUnit_iff_exists_inv.mpr ⟨_, by rw [mul_comm]; exact hlead⟩))

private def shiftY1Aut' (K : Type*) [Field K] : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval ![X 0, X 1 + 1])
    (MvPolynomial.aeval ![X 0, X 1 - 1])
    (by apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp)
    (by apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp)

private def shearXAut' (K : Type*) [Field K] : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval ![X 0 + X 1 ^ 2, X 1])
    (MvPolynomial.aeval ![X 0 - X 1 ^ 2, X 1])
    (by apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp)
    (by apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp)

/-- Multi-stage reduced arbitrary-pole-order Cremona family `inflectionTangentPoleCremona K k` with
inverse `Ψ_k⁻¹(u₁, u₂) = ((u₂ + 1) / (u₁ + u₂²)^k, (u₁ + u₂²)^(k+1) / (u₁ + u₂²)^k)`:
has **reduced** multiple pole `M = (u₁ + u₂²)^k` (`IsRelPrime M R₁`), contracts `u₁ + u₂² = 0`
directly onto `[0 : 1 : 0] ∈ ℓ̄₀` (`(u₁ + u₂²)^(k+1) ∣ R₂ = L₀`, so `¬ Squarefree L₀` for all `k ≥ 1`),
and has pure prime-power Jacobian numerator `numJac M R₁ R₂ = -(u₁ + u₂²)^(2k)`. -/
def inflectionTangentPoleCremona (K : Type*) [Field K] (k : ℕ) :
    FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K) :=
  ((laurentMonomialCremona K (-(k : ℤ)) 1 1 0 (Or.inr (by ring))).trans
    ((cremonaOfPolyAut (shiftY1Aut' K)).trans (cremonaOfPolyAut (shearXAut' K)))).symm

/-- Separation witness for `inflectionTangentPoleCremona K k`. -/
theorem inflectionTangentPoleCremona_witness {K : Type*} [Field K] (k : ℕ) :
    let am := algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
    let Ψ := inflectionTangentPoleCremona K k
    let S : MvPolynomial (Fin 2) K := X 0 + X 1 ^ 2
    let M : MvPolynomial (Fin 2) K := S ^ k
    let R₁ : MvPolynomial (Fin 2) K := X 1 + 1
    let R₂ : MvPolynomial (Fin 2) K := S ^ (k + 1)
    M ≠ 0 ∧
    Irreducible S ∧
    IsRelPrime M R₁ ∧
    (2 ≤ k → ¬ Squarefree M) ∧
    (1 ≤ k → ¬ Squarefree R₂) ∧
    numJac M R₁ R₂ = MvPolynomial.C (-1 : K) * S ^ (2 * k) ∧
    Ψ.symm (am (X 0)) = am R₁ / am M ∧
    Ψ.symm (am (X 1)) = am R₂ / am M := by
  intro am Ψ S M R₁ R₂
  have hS_irr : Irreducible S := irreducible_X0_add_X1_sq
  have hM_ne : M ≠ 0 := pow_ne_zero k hS_irr.ne_zero
  have hnot_dvd : ¬ S ∣ R₁ := by
    intro hdvd
    let e := MvPolynomial.finSuccEquiv K 1
    have he_X0 : e (X 0) = Polynomial.X := MvPolynomial.finSuccEquiv_X_zero
    have he_X1 : e (X 1) = Polynomial.C (X (0 : Fin 1)) :=
      MvPolynomial.finSuccEquiv_X_succ (j := 0)
    have heS : e S = Polynomial.X + Polynomial.C (X (0 : Fin 1) ^ 2) := by
      dsimp only [S]
      rw [map_add, map_pow, he_X0, he_X1, ← Polynomial.C_pow]
    have heR₁ : e R₁ = Polynomial.C (X (0 : Fin 1) + 1) := by
      dsimp only [R₁]
      rw [map_add, map_one, he_X1, ← Polynomial.C_1, ← map_add]
    have hR₁_ne : R₁ ≠ 0 := by
      intro h0
      have h1 := congrArg (MvPolynomial.eval ![(0 : K), 0]) h0
      simp [R₁] at h1
    have heR₁_ne : e R₁ ≠ 0 := fun h0 => hR₁_ne (e.injective (h0.trans (map_zero e).symm))
    have hdeg_le := Polynomial.natDegree_le_of_dvd (map_dvd e.toRingHom hdvd) heR₁_ne
    change (e S).natDegree ≤ (e R₁).natDegree at hdeg_le
    have hdS : (e S).natDegree = 1 := by rw [heS]; exact Polynomial.natDegree_X_add_C _
    have hdR : (e R₁).natDegree = 0 := by rw [heR₁]; exact Polynomial.natDegree_C _
    rw [hdS, hdR] at hdeg_le
    omega
  have hrel : IsRelPrime M R₁ := ((Irreducible.isRelPrime_iff_not_dvd hS_irr).mpr hnot_dvd).pow_left
  have hnsfM : 2 ≤ k → ¬ Squarefree M := by
    intro hk hsf
    exact hS_irr.not_isUnit (hsf S (by rw [← sq]; exact pow_dvd_pow S hk))
  have hnsfR₂ : 1 ≤ k → ¬ Squarefree R₂ := by
    intro hk hsf
    exact hS_irr.not_isUnit (hsf S (by rw [← sq]; exact pow_dvd_pow S (by omega : 2 ≤ k + 1)))
  have hp0S : pderiv (0 : Fin 2) S = 1 := by
    dsimp only [S]; simp [pderiv_X]
  have hp0R₁ : pderiv (0 : Fin 2) R₁ = 0 := by
    dsimp only [R₁]; simp [pderiv_X]
  have hp1R₁ : pderiv (1 : Fin 2) R₁ = 1 := by
    dsimp only [R₁]; simp [pderiv_X]
  have hJ : numJac M R₁ R₂ = MvPolynomial.C (-1 : K) * S ^ (2 * k) := by
    cases k with
    | zero =>
      dsimp only [M, R₂]
      simp only [pow_zero, zero_add, pow_one, mul_zero]
      unfold numJac jacobianBracket
      simp only [pderiv_one, hp0R₁, hp1R₁, hp0S, map_neg, map_one]
      ring
    | succ m =>
      dsimp only [M, R₂]
      unfold numJac jacobianBracket
      rw [pderiv_pow_succ 0 S m, pderiv_pow_succ 1 S m,
        pderiv_pow_succ 0 S (m + 1), pderiv_pow_succ 1 S (m + 1),
        hp0S, hp0R₁, hp1R₁]
      have hpow2 : S ^ (2 * (m + 1)) = S ^ m * S ^ (m + 1) * S := by
        rw [show 2 * (m + 1) = m + (m + 1) + 1 by omega, pow_add, pow_add, pow_one]
      rw [hpow2]
      push_cast
      simp only [map_add, map_one, map_neg]
      ring
  have hinj : Function.Injective am := IsFractionRing.injective _ _
  have hS_am_ne : am S ≠ 0 := fun h0 => hS_irr.ne_zero (hinj (h0.trans (map_zero am).symm))
  have hΨ0 : Ψ.symm (am (X 0)) = am R₁ / am M := by
    dsimp only [Ψ, inflectionTangentPoleCremona, R₁, M, S]
    rw [AlgEquiv.symm_symm, AlgEquiv.trans_apply, AlgEquiv.trans_apply]
    have h0 := laurentMonomialCremona_X_zero K (-(k : ℤ)) 1 1 0 (Or.inr (by ring))
    dsimp only at h0
    rw [h0, zpow_neg, zpow_natCast, zpow_one, map_mul, map_inv₀, map_pow,
      cremonaOfPolyAut_algebraMap, cremonaOfPolyAut_algebraMap,
      map_mul, map_inv₀, map_pow, cremonaOfPolyAut_algebraMap, cremonaOfPolyAut_algebraMap]
    simp only [shiftY1Aut', shearXAut', AlgEquiv.ofAlgHom_apply, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_one, map_pow]
    change ((am (X 0) + am (X 1) ^ 2) ^ k)⁻¹ * (am (X 1) + 1) = _
    rw [inv_mul_eq_div]
  have hΨ1 : Ψ.symm (am (X 1)) = am R₂ / am M := by
    dsimp only [Ψ, inflectionTangentPoleCremona, R₂, M, S]
    rw [AlgEquiv.symm_symm, AlgEquiv.trans_apply, AlgEquiv.trans_apply]
    have h1 := laurentMonomialCremona_X_one K (-(k : ℤ)) 1 1 0 (Or.inr (by ring))
    dsimp only at h1
    rw [h1, zpow_one, zpow_zero, mul_one, cremonaOfPolyAut_algebraMap, cremonaOfPolyAut_algebraMap]
    simp only [shiftY1Aut', shearXAut', AlgEquiv.ofAlgHom_apply, MvPolynomial.aeval_X,
      Matrix.cons_val_zero]
    change am S = am (S ^ (k + 1)) / am (S ^ k)
    rw [pow_succ, map_mul, map_pow]
    field_simp [hS_am_ne]
  exact ⟨hM_ne, hS_irr, hrel, hnsfM, hnsfR₂, hJ, hΨ0, hΨ1⟩

/-- Unconditional all-pre-Cremona exclusion of `inflectionTangentPoleCremona K k` (for EVERY
pole order `k : ℕ`) on the generic degree-`6` four-inflection curve
`(w, 2 w⁶ - 18 w⁵ + 55 w⁴ - 60 w³)`. -/
theorem not_isPlanarKellerPair_of_arbitrary_preCremona_inflectionTangentPolePost_sextic
    {K : Type*} [Field K] [CharZero K] (k : ℕ)
    (φ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    {F₁ F₂ : MvPolynomial (Fin 2) K}
    (hF₁ : φ (sweepFieldEmbedding (p := Polynomial.X) (q := sexticQ K)
        (u := (1 : Polynomial K)) (v := sexticV K)
        (sextic_curve_wronskian_ne (K := K)) (sextic_curve_parallel (K := K)) one_ne_zero
        (inflectionTangentPoleCremona K k
          (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)))) =
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₁)
    (hF₂ : φ (sweepFieldEmbedding (p := Polynomial.X) (q := sexticQ K)
        (u := (1 : Polynomial K)) (v := sexticV K)
        (sextic_curve_wronskian_ne (K := K)) (sextic_curve_parallel (K := K)) one_ne_zero
        (inflectionTangentPoleCremona K k
          (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1)))) =
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₂) :
    ¬ IsPlanarKellerPair F₁ F₂ := by
  obtain ⟨hM_ne, hS_irr, hrel, _, _, hJ, hΨ0, hΨ1⟩ :=
    inflectionTangentPoleCremona_witness (K := K) k
  set S : MvPolynomial (Fin 2) K := X 0 + X 1 ^ 2
  have hS_prim : ¬ (S ∣ S ^ k ∧ S ∣ (X 1 + 1 : MvPolynomial (Fin 2) K) ∧ S ∣ S ^ (k + 1)) := by
    rintro ⟨hSM, hSR₁, _⟩
    exact hS_irr.not_isUnit (hrel hSM hSR₁)
  exact not_isPlanarKellerPair_of_arbitrary_preCremona_sextic_primePower_numJac
    φ (inflectionTangentPoleCremona K k) hM_ne
    (neg_ne_zero.mpr (one_ne_zero : (1 : K) ≠ 0)) hS_irr hS_prim
    hΨ0 hΨ1 hJ hF₁ hF₂

end

end TruthMines.PlanarJacobianCremona
