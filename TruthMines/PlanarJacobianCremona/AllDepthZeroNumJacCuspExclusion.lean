import TruthMines.PlanarJacobianCremona.AllDepthCuspSplitFoldAndPoleBarrier

/-!
# Zero-`numJac` All-Depth Two-Sided Cremona Exclusion for Arbitrary-Degree Cusp Curves

This module proves an **all-depth two-sided Cremona exclusion with zero hypotheses on
`numJac M R₁ R₂`** across all coprime cusp curves `(w^a, w^b)` (`1 ≤ a < b`, `Nat.Coprime a b`,
including arbitrarily high generic degrees `b ≥ 5` strictly beyond Orevkov `d = 3`, Domrina
`d = 4`, Moh `deg ≤ 100`, and Gao `arXiv:2608.00222v2` depth-1).

## Main Results

1. **Zero-`numJac` All-Depth Multiplicity-Bounded Cusp Exclusion
   (`not_isPlanarKellerPair_of_arbitrary_twoSided_cremona_cusp_zeroNumJac_field`)**:
   Over **any** characteristic-zero field `L` (without requiring `AlgebraicClosure`), for any
   coprime cusp curve `(w^a, w^b)` (`1 ≤ a < b`) and any arbitrary-depth
   `(φ, Ψ) ∈ Cr₂(L) × Cr₂(L)` with reduced primitive inverse `Ψ⁻¹ = (R₁/M, R₂/M)` (`M ≠ 0`), if:
   - no irreducible `P ∈ L[u₁, u₂]` satisfies `P ^ (b - a) ∣ R₂`, and
   - no irreducible `P ∈ L[u₁, u₂]` satisfies `P ^ (min a (b - a + 1)) ∣ M`,
   then `F = Ψ ∘ T_{a,b} ∘ φ` cannot be a planar Keller pair — with **zero** hypotheses on
   `numJac M R₁ R₂` (allowing arbitrarily high-multiplicity repeated Jacobian factors contracting
   onto the branch curve) and **zero** `IsRelPrime M R₁` hypothesis.
2. **Base-Field Corollaries Without Mentioning `AlgebraicClosure K`**:
   - `not_isPlanarKellerPair_of_arbitrary_twoSided_cremona_cusp_polyInverse_squarefreeR2`:
     eliminates **all** arbitrary-depth polynomial-inverse `Ψ⁻¹ = (R₁, R₂)` (`M = 1`) with
     `Squarefree R₂` for every coprime `(w^a, w^b)` with `1 ≤ a`, `a + 2 ≤ b` (zero hypotheses
     on `[R₁, R₂]` or `R₁`).
   - `not_isPlanarKellerPair_of_arbitrary_twoSided_cremona_cusp_squarefreeM_squarefreeR2`:
     eliminates **all** arbitrary-depth `(φ, Ψ) ∈ Cr₂(K) × Cr₂(K)` with `Squarefree M` and
     `Squarefree R₂` for every coprime `(w^a, w^b)` with `2 ≤ a`, `a + 2 ≤ b` (zero hypotheses
     on `numJac` or `IsRelPrime M R₁`).
3. **Concrete Multi-Stage Separation Witness (`branchContractingHighMultPolyInvCremona`)**:
   `Ψ⁻¹(u₁, u₂) = (u₁² u₂ + 1, u₁³ u₂ + 1)` has `M = 1`, `numJac = -u₁⁴ u₂` (multiplicity 4),
   and contracts `u₁ = 0` onto the branch-curve point `(1, 1)` for every `(a, b)` — violating
   every prior squarefree-`numJac`, disjoint-branch-curve, and `numJac ∣ S_fin * M^N` theorem
   simultaneously — yet is unconditionally excluded across all coprime `(w^a, w^b)` (`a + 2 ≤ b`)
   and all arbitrary-depth `φ ∈ Cr₂(K)`.
-/

noncomputable section

namespace TruthMines.PlanarJacobianCremona

open MvPolynomial Polynomial TruthMines.JacobianConjecture

private theorem totalDegree_strict_lt_of_irreducible_mul {L : Type*} [Field L]
    {π A' : MvPolynomial (Fin 2) L} (hπ : Irreducible π) (hA' : A' ≠ 0) :
    A'.totalDegree < (π * A').totalDegree := by
  have hdeg_pos : 0 < π.totalDegree := by
    by_contra h0
    have hdeg0 : π.totalDegree = 0 := by omega
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hdeg0
    have hc : π.coeff 0 ≠ 0 := fun hc0 => hπ.ne_zero (by rw [hdeg0, hc0, map_zero])
    exact hπ.not_isUnit (by rw [hdeg0]; exact (Ne.isUnit hc).map MvPolynomial.C)
  have htd := MvPolynomial.totalDegree_mul_of_isDomain hπ.ne_zero hA'
  omega

/-- In `MvPolynomial (Fin 2) L`, `A ^ n ∣ B ^ n` (`n ≥ 1`) implies `A ∣ B`. -/
theorem dvd_of_pow_dvd_pow_mvPoly {L : Type*} [Field L]
    {A B : MvPolynomial (Fin 2) L} {n : ℕ} (hn : 1 ≤ n) (h : A ^ n ∣ B ^ n) : A ∣ B := by
  induction hd : A.totalDegree using Nat.strong_induction_on generalizing A B with
  | h d ih =>
    by_cases hA0 : A = 0
    · subst hA0
      rw [zero_pow (by omega), zero_dvd_iff, pow_eq_zero_iff (by omega)] at h
      simp [h]
    · by_cases hAu : IsUnit A
      · exact hAu.dvd
      · obtain ⟨π, hπ_irr, hπ_A⟩ := WfDvdMonoid.exists_irreducible_factor hAu hA0
        obtain ⟨A', rfl⟩ := hπ_A
        have hA'_ne : A' ≠ 0 := right_ne_zero_of_mul hA0
        have hπ_prime : Prime π := UniqueFactorizationMonoid.irreducible_iff_prime.mp hπ_irr
        have hπ_Bn : π ∣ B ^ n := dvd_trans (dvd_trans (dvd_mul_right π A') (dvd_pow_self _ (by omega))) h
        have hπ_B : π ∣ B := hπ_prime.dvd_of_dvd_pow hπ_Bn
        obtain ⟨B', rfl⟩ := hπ_B
        rw [mul_pow, mul_pow] at h
        have h' : A' ^ n ∣ B' ^ n :=
          (mul_dvd_mul_iff_left (pow_ne_zero n hπ_irr.ne_zero)).mp h
        have hlt : A'.totalDegree < d := hd ▸ totalDegree_strict_lt_of_irreducible_mul hπ_irr hA'_ne
        exact mul_dvd_mul_left π (ih A'.totalDegree hlt h' rfl)

/-- If every irreducible `π` divides `B` at least as many times as it divides `A`, then `A ∣ B`. -/
theorem dvd_of_forall_irreducible_exact_pow_le {L : Type*} [Field L]
    {A B : MvPolynomial (Fin 2) L} (hA : A ≠ 0) (hB : B ≠ 0)
    (hval : ∀ (π A' B' : MvPolynomial (Fin 2) L) (k l : ℕ), Irreducible π →
      A = π ^ k * A' → ¬ (π ∣ A') → B = π ^ l * B' → ¬ (π ∣ B') → k ≤ l) :
    A ∣ B := by
  induction hd : A.totalDegree using Nat.strong_induction_on generalizing A B with
  | h d ih =>
    by_cases hAu : IsUnit A
    · exact hAu.dvd
    · obtain ⟨π, hπ_irr, hπ_A⟩ := WfDvdMonoid.exists_irreducible_factor hAu hA
      obtain ⟨A₁, rfl⟩ := hπ_A
      have hA₁_ne : A₁ ≠ 0 := right_ne_zero_of_mul hA
      obtain ⟨k, A', hA_fac, hnA'⟩ := exists_exact_pow_dvd_of_irreducible hπ_irr hA
      obtain ⟨l, B', hB_fac, hnB'⟩ := exists_exact_pow_dvd_of_irreducible hπ_irr hB
      have hk_pos : 1 ≤ k := by
        by_contra hk0
        have hk : k = 0 := by omega
        rw [hk, pow_zero, one_mul] at hA_fac
        exact hnA' (hA_fac ▸ dvd_mul_right π A₁)
      have hl_pos : 1 ≤ l := le_trans hk_pos (hval π A' B' k l hπ_irr hA_fac hnA' hB_fac hnB')
      have hπ_B : π ∣ B := by
        rw [hB_fac]
        exact dvd_mul_of_dvd_left (dvd_pow_self π (by omega)) B'
      obtain ⟨B₁, rfl⟩ := hπ_B
      have hB₁_ne : B₁ ≠ 0 := right_ne_zero_of_mul hB
      have hval₁ : ∀ (q A₁' B₁' : MvPolynomial (Fin 2) L) (k₁ l₁ : ℕ), Irreducible q →
          A₁ = q ^ k₁ * A₁' → ¬ (q ∣ A₁') → B₁ = q ^ l₁ * B₁' → ¬ (q ∣ B₁') → k₁ ≤ l₁ := by
        intro q A₁' B₁' k₁ l₁ hq_irr hA₁_fac hnA₁' hB₁_fac hnB₁'
        have hq_prime : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irr
        by_cases hqπ : q ∣ π
        · obtain ⟨u, hu⟩ := hqπ
          have hu_unit : IsUnit u := by
            rcases hπ_irr.isUnit_or_isUnit hu with hqu | huu
            · exact absurd hqu hq_irr.not_isUnit
            · exact huu
          have hA_q : π * A₁ = q ^ (k₁ + 1) * (u * A₁') := by
            rw [hu, hA₁_fac, pow_succ]; ring
          have hn_uA₁' : ¬ (q ∣ u * A₁') := fun hd =>
            hnA₁' ((hq_prime.dvd_mul.mp hd).resolve_left (fun hqu => hq_irr.not_isUnit (isUnit_of_dvd_unit hqu hu_unit)))
          have hB_q : π * B₁ = q ^ (l₁ + 1) * (u * B₁') := by
            rw [hu, hB₁_fac, pow_succ]; ring
          have hn_uB₁' : ¬ (q ∣ u * B₁') := fun hd =>
            hnB₁' ((hq_prime.dvd_mul.mp hd).resolve_left (fun hqu => hq_irr.not_isUnit (isUnit_of_dvd_unit hqu hu_unit)))
          have hle := hval q (u * A₁') (u * B₁') (k₁ + 1) (l₁ + 1) hq_irr hA_q hn_uA₁' hB_q hn_uB₁'
          omega
        · have hA_q : π * A₁ = q ^ k₁ * (π * A₁') := by rw [hA₁_fac]; ring
          have hn_πA₁' : ¬ (q ∣ π * A₁') := fun hd =>
            (hq_prime.dvd_mul.mp hd).elim hqπ hnA₁'
          have hB_q : π * B₁ = q ^ l₁ * (π * B₁') := by rw [hB₁_fac]; ring
          have hn_πB₁' : ¬ (q ∣ π * B₁') := fun hd =>
            (hq_prime.dvd_mul.mp hd).elim hqπ hnB₁'
          exact hval q (π * A₁') (π * B₁') k₁ l₁ hq_irr hA_q hn_πA₁' hB_q hn_πB₁'
      have hlt : A₁.totalDegree < d := hd ▸ totalDegree_strict_lt_of_irreducible_mul hπ_irr hA₁_ne
      exact mul_dvd_mul_left π (ih A₁.totalDegree hlt hA₁_ne hB₁_ne hval₁ rfl)

/-- If an irreducible `π` divides `aeval ![F₁, F₂] Q` (`Q ≠ 0`), then `π` divides
`aeval ![F₁, F₂] P` for some irreducible factor `P ∣ Q`. -/
theorem exists_irreducible_dvd_aeval_of_irreducible_dvd {L : Type*} [Field L]
    {F₁ F₂ π Q : MvPolynomial (Fin 2) L} (hπ : Irreducible π) (hQ : Q ≠ 0)
    (hdvd : π ∣ MvPolynomial.aeval ![F₁, F₂] Q) :
    ∃ P : MvPolynomial (Fin 2) L, Irreducible P ∧ P ∣ Q ∧ π ∣ MvPolynomial.aeval ![F₁, F₂] P := by
  induction hd : Q.totalDegree using Nat.strong_induction_on generalizing Q with
  | h d ih =>
    by_cases hQu : IsUnit Q
    · exact absurd (isUnit_of_dvd_unit hdvd (hQu.map (MvPolynomial.aeval ![F₁, F₂]))) hπ.not_isUnit
    · obtain ⟨P, hP_irr, hP_Q⟩ := WfDvdMonoid.exists_irreducible_factor hQu hQ
      obtain ⟨Q', rfl⟩ := hP_Q
      have hQ'_ne : Q' ≠ 0 := right_ne_zero_of_mul hQ
      rw [map_mul] at hdvd
      have hπ_prime : Prime π := UniqueFactorizationMonoid.irreducible_iff_prime.mp hπ
      rcases hπ_prime.dvd_mul.mp hdvd with hπP | hπQ'
      · exact ⟨P, hP_irr, dvd_mul_right P Q', hπP⟩
      · have hlt : Q'.totalDegree < d := hd ▸ totalDegree_strict_lt_of_irreducible_mul hP_irr hQ'_ne
        obtain ⟨P', hP'_irr, hP'_Q', hπP'⟩ := ih Q'.totalDegree hlt hQ'_ne hπQ' rfl
        exact ⟨P', hP'_irr, dvd_mul_of_dvd_right hP'_Q' P, hπP'⟩

/-- Integral closure of `MvPolynomial (Fin 2) L` for pure powers: if `w ^ a = algebraMap D`
(`a ≥ 1`), then `w = algebraMap w_poly` for some `w_poly : MvPolynomial (Fin 2) L`. -/
theorem exists_poly_of_pow_eq_algebraMap {L : Type*} [Field L]
    {w : FractionRing (MvPolynomial (Fin 2) L)} {D : MvPolynomial (Fin 2) L} {a : ℕ}
    (ha : 1 ≤ a) (hw : w ^ a = algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) D) :
    ∃ w_poly : MvPolynomial (Fin 2) L,
      w = algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) w_poly := by
  set am := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
  have hinj : Function.Injective am := IsFractionRing.injective _ _
  obtain ⟨n, d, hd_mem, hd_eq⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin 2) L) w
  have hd_ne : d ≠ 0 := nonZeroDivisors.ne_zero hd_mem
  have ham_d_ne : am d ≠ 0 := fun h0 => hd_ne (hinj (h0.trans (map_zero am).symm))
  have hw_eq : w = am n / am d := hd_eq.symm
  rw [hw_eq, div_pow, div_eq_iff (pow_ne_zero a ham_d_ne), ← map_pow, ← map_pow, ← map_mul] at hw
  have hpow : d ^ a ∣ n ^ a := ⟨D, by rw [mul_comm]; exact hinj hw⟩
  obtain ⟨w_poly, hw_poly⟩ := dvd_of_pow_dvd_pow_mvPoly ha hpow
  refine ⟨w_poly, ?_⟩
  rw [hw_eq, hw_poly, map_mul, mul_div_cancel_left₀ _ ham_d_ne]

private theorem exact_pow_mul' {L : Type*} [Field L] {π A B A' B' : MvPolynomial (Fin 2) L} {k l : ℕ}
    (hπ : Irreducible π) (hA : A = π ^ k * A') (hnA : ¬ (π ∣ A'))
    (hB : B = π ^ l * B') (hnB : ¬ (π ∣ B')) :
    A * B = π ^ (k + l) * (A' * B') ∧ ¬ (π ∣ A' * B') := by
  refine ⟨by rw [hA, hB, pow_add]; ring, fun hd => ?_⟩
  rcases (UniqueFactorizationMonoid.irreducible_iff_prime.mp hπ).dvd_mul.mp hd with h1 | h2
  · exact hnA h1
  · exact hnB h2

private theorem exact_pow_pow' {L : Type*} [Field L] {π A A' : MvPolynomial (Fin 2) L} {k : ℕ}
    (hπ : Irreducible π) (hA : A = π ^ k * A') (hnA : ¬ (π ∣ A')) (n : ℕ) :
    A ^ n = π ^ (k * n) * A' ^ n ∧ ¬ (π ∣ A' ^ n) := by
  refine ⟨by rw [hA, mul_pow, ← pow_mul], fun hd => ?_⟩
  exact hnA ((UniqueFactorizationMonoid.irreducible_iff_prime.mp hπ).dvd_of_dvd_pow hd)

private theorem exact_pow_unique' {L : Type*} [Field L] {π A' B' : MvPolynomial (Fin 2) L} {k l : ℕ}
    (hπ : Irreducible π) (heq : π ^ k * A' = π ^ l * B') (hnA : ¬ (π ∣ A')) (hnB : ¬ (π ∣ B')) :
    k = l := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hdiv : π ^ k * A' = π ^ k * (π ^ (l - k) * B') := by
      rw [heq, ← mul_assoc, ← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
    have hA' : A' = π ^ (l - k) * B' := mul_left_cancel₀ (pow_ne_zero k hπ.ne_zero) hdiv
    exact hnA (hA' ▸ dvd_mul_of_dvd_left (dvd_pow_self π (by omega)) B')
  · have hdiv : π ^ l * (π ^ (k - l) * A') = π ^ l * B' := by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (le_of_lt hgt), heq]
    have hB' : π ^ (k - l) * A' = B' := mul_left_cancel₀ (pow_ne_zero l hπ.ne_zero) hdiv
    exact hnB (hB' ▸ dvd_mul_of_dvd_left (dvd_pow_self π (by omega)) A')

/-- **Zero-`numJac` All-Depth Two-Sided Cremona Cusp Exclusion (Over Any Field `L` with
Multiplicity Bounds on `R₂` and `M`)**:
with **zero** hypotheses on `numJac M R₁ R₂` and **zero** `IsRelPrime M R₁` hypothesis, for any
coprime cusp curve `(w^a, w^b)` (`1 ≤ a < b`) and any arbitrary-depth `(φ, Ψ) ∈ Cr₂(L) × Cr₂(L)`
with reduced primitive inverse `(R₁/M, R₂/M)` (`M ≠ 0`), if no irreducible `P ∈ L[u₁, u₂]`
satisfies `P ^ (b - a) ∣ R₂` or `P ^ (min a (b - a + 1)) ∣ M`, then `F = Ψ ∘ T_{a,b} ∘ φ`
cannot be a planar Keller pair. -/
theorem not_isPlanarKellerPair_of_arbitrary_twoSided_cremona_cusp_zeroNumJac_field
    {L : Type*} [Field L] [CharZero L]
    {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) (hcop : Nat.Coprime a b)
    (φ Ψ : FractionRing (MvPolynomial (Fin 2) L) ≃ₐ[L] FractionRing (MvPolynomial (Fin 2) L))
    {M R₁ R₂ F₁ F₂ : MvPolynomial (Fin 2) L}
    (hM : M ≠ 0)
    (hprim : ∀ d : MvPolynomial (Fin 2) L, d ∣ M → d ∣ R₁ → d ∣ R₂ → IsUnit d)
    (hR₂_bound : ∀ P : MvPolynomial (Fin 2) L, Irreducible P → ¬ (P ^ (b - a) ∣ R₂))
    (hM_bound : ∀ P : MvPolynomial (Fin 2) L, Irreducible P → ¬ (P ^ (min a (b - a + 1)) ∣ M))
    (hΨ0 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 0)) =
      algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) R₁ /
        algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) M)
    (hΨ1 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 1)) =
      algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) R₂ /
        algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) M)
    (hF₁ : algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) F₁ =
      φ (sweepFieldEmbedding (cusp_curve_wronskian_ne (K := L) ha hab)
        (cusp_curve_parallel (K := L) ha hab)
        (by exact fun h0 => (Nat.cast_ne_zero.mpr (by omega) : (a : L) ≠ 0) (Polynomial.C_eq_zero.mp h0))
        (Ψ (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 0)))))
    (hF₂ : algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) F₂ =
      φ (sweepFieldEmbedding (cusp_curve_wronskian_ne (K := L) ha hab)
        (cusp_curve_parallel (K := L) ha hab)
        (by exact fun h0 => (Nat.cast_ne_zero.mpr (by omega) : (a : L) ≠ 0) (Polynomial.C_eq_zero.mp h0))
        (Ψ (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 1))))) :
    ¬ IsPlanarKellerPair F₁ F₂ := by
  intro hK
  set am := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
  have hinj : Function.Injective am := IsFractionRing.injective _ _
  have hu_ne : (Polynomial.C (a : L) : Polynomial L) ≠ 0 :=
    fun h0 => (Nat.cast_ne_zero.mpr (by omega) : (a : L) ≠ 0) (Polynomial.C_eq_zero.mp h0)
  set emb := sweepFieldEmbedding (cusp_curve_wronskian_ne (K := L) ha hab)
    (cusp_curve_parallel (K := L) ha hab) hu_ne
  set γ := φ (am (X 0))
  set w := φ (am (X 1))
  set T₁ := φ (emb (am (X 0)))
  set T₂ := φ (emb (am (X 1)))
  have hamC : ∀ c : L, am (MvPolynomial.C c) = algebraMap L (FractionRing (MvPolynomial (Fin 2) L)) c :=
    fun c => (IsScalarTower.algebraMap_apply L (MvPolynomial (Fin 2) L)
      (FractionRing (MvPolynomial (Fin 2) L)) c).symm
  have hφC : ∀ c : L, φ (am (MvPolynomial.C c)) = algebraMap L (FractionRing (MvPolynomial (Fin 2) L)) c :=
    fun c => by rw [hamC, AlgEquiv.commutes]
  have hT₁_eq : T₁ = w ^ a + algebraMap L _ (a : L) * γ := by
    dsimp only [T₁, emb, w, γ]
    rw [sweepFieldEmbedding_algebraMap]
    simp only [sweepT₁, Polynomial.aeval_X, Polynomial.aeval_C, map_add, map_mul, map_pow,
      MvPolynomial.aeval_X, Matrix.cons_val_zero]
    change φ (am (X 1)) ^ a + φ (am (X 0)) * φ (am (MvPolynomial.C (a : L))) = _
    rw [hφC]; ring
  have hT₂_eq : T₂ = w ^ b + algebraMap L _ (b : L) * γ * w ^ (b - a) := by
    dsimp only [T₂, emb, w, γ]
    rw [sweepFieldEmbedding_algebraMap]
    simp only [sweepT₂, Polynomial.aeval_X, Polynomial.aeval_C, map_add, map_mul, map_pow,
      MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero]
    change φ (am (X 1)) ^ b + φ (am (X 0)) * (φ (am (MvPolynomial.C (b : L))) * φ (am (X 1)) ^ (b - a)) = _
    rw [hφC]; ring
  have hT₁_ne : T₁ ≠ 0 := by
    intro h0
    have h1 : am (X 0) = 0 := emb.injective (φ.injective (by rw [map_zero, map_zero]; exact h0))
    exact MvPolynomial.X_ne_zero (0 : Fin 2) (hinj (h1.trans (map_zero am).symm))
  have hT₂_ne : T₂ ≠ 0 := by
    intro h0
    have h1 : am (X 1) = 0 := emb.injective (φ.injective (by rw [map_zero, map_zero]; exact h0))
    exact MvPolynomial.X_ne_zero (1 : Fin 2) (hinj (h1.trans (map_zero am).symm))
  have haeval : ∀ Q : MvPolynomial (Fin 2) L,
      φ (emb (Ψ (am Q))) = am (MvPolynomial.aeval ![F₁, F₂] Q) := by
    intro Q
    have hcomp : ((φ.toAlgHom.comp emb).comp Ψ.toAlgHom).comp
        (IsScalarTower.toAlgHom L (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))) =
        (IsScalarTower.toAlgHom L (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))).comp
          (MvPolynomial.aeval ![F₁, F₂]) := by
      apply MvPolynomial.algHom_ext
      intro i; fin_cases i
      · simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', MvPolynomial.aeval_X]
        exact hF₁.symm
      · simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', MvPolynomial.aeval_X]
        exact hF₂.symm
    exact AlgHom.congr_fun hcomp Q
  have hT₁_rat : T₁ = am (MvPolynomial.aeval ![F₁, F₂] R₁) / am (MvPolynomial.aeval ![F₁, F₂] M) := by
    have h1 := congrArg (fun z => φ (emb (Ψ z))) hΨ0
    simp only [AlgEquiv.apply_symm_apply, map_div₀, haeval] at h1
    exact h1
  have hT₂_rat : T₂ = am (MvPolynomial.aeval ![F₁, F₂] R₂) / am (MvPolynomial.aeval ![F₁, F₂] M) := by
    have h1 := congrArg (fun z => φ (emb (Ψ z))) hΨ1
    simp only [AlgEquiv.apply_symm_apply, map_div₀, haeval] at h1
    exact h1
  have hMF_ne : MvPolynomial.aeval ![F₁, F₂] M ≠ 0 := by
    intro h0; exact hM (aeval_injective_of_isPlanarKellerPair hK (h0.trans (map_zero _).symm))
  have hR₁F_ne : MvPolynomial.aeval ![F₁, F₂] R₁ ≠ 0 := by
    intro h0
    have hT₁0 : T₁ = 0 := by rw [hT₁_rat, h0, map_zero, zero_div]
    exact hT₁_ne hT₁0
  have hR₂F_ne : MvPolynomial.aeval ![F₁, F₂] R₂ ≠ 0 := by
    intro h0
    have hT₂0 : T₂ = 0 := by rw [hT₂_rat, h0, map_zero, zero_div]
    exact hT₂_ne hT₂0
  have hR₂_ne : R₂ ≠ 0 := fun h0 => hR₂F_ne (by rw [h0, map_zero])
  have hR₁_ne : R₁ ≠ 0 := fun h0 => hR₁F_ne (by rw [h0, map_zero])
  have hMF_am_ne : am (MvPolynomial.aeval ![F₁, F₂] M) ≠ 0 :=
    fun h0 => hMF_ne (hinj (h0.trans (map_zero am).symm))
  have hR₁F_am_ne : am (MvPolynomial.aeval ![F₁, F₂] R₁) ≠ 0 :=
    fun h0 => hR₁F_ne (hinj (h0.trans (map_zero am).symm))
  have hfold_T := cuspSplitFoldPoly_aeval_eq (F := FractionRing (MvPolynomial (Fin 2) L)) (K := L)
    (le_of_lt hab) (γ := γ) (w := w) (by rwa [← hT₁_eq])
  rw [← hT₁_eq, ← hT₂_eq] at hfold_T
  set S : FractionRing (MvPolynomial (Fin 2) L) := w ^ a / T₁
  obtain ⟨p_S, q_S, hq_S, hrel_pq, hS_eq⟩ := exists_relPrime_div_rep S
  have hq_S_am_ne : am q_S ≠ 0 := fun h0 => hq_S (hinj (h0.trans (map_zero am).symm))
  set lin_S : MvPolynomial (Fin 2) L :=
    MvPolynomial.C (b : L) * q_S - MvPolynomial.C ((b - a : ℕ) : L) * p_S
  have hLHS_frac : Polynomial.aeval S (cuspSplitFoldPoly L a b) =
      am (p_S ^ (b - a) * lin_S ^ a) / am (q_S ^ b) := by
    rw [cuspSplitFoldPoly, map_mul, map_pow, map_pow, map_sub, Polynomial.aeval_C,
      map_mul, Polynomial.aeval_C, Polynomial.aeval_X, hS_eq]
    have hsub : algebraMap L _ (b : L) - algebraMap L _ ((b - a : ℕ) : L) * (am p_S / am q_S) =
        am lin_S / am q_S := by
      dsimp only [lin_S]
      rw [map_sub, map_mul, map_mul, hamC, hamC]
      field_simp [hq_S_am_ne]
    rw [hsub, div_pow, div_pow, div_mul_div_comm, ← pow_add, Nat.sub_add_cancel (le_of_lt hab),
      map_mul, map_pow, map_pow, map_pow]
  have hRHS_frac : (algebraMap L _ (a : L)) ^ a * T₂ ^ a / T₁ ^ b =
      am (MvPolynomial.C ((a : L) ^ a) * (MvPolynomial.aeval ![F₁, F₂] R₂) ^ a *
        (MvPolynomial.aeval ![F₁, F₂] M) ^ (b - a)) /
        am ((MvPolynomial.aeval ![F₁, F₂] R₁) ^ b) := by
    rw [hT₁_rat, hT₂_rat, div_pow, div_pow]
    simp only [map_mul, map_pow, hamC]
    have hpow_M : am (MvPolynomial.aeval ![F₁, F₂] M) ^ b =
        am (MvPolynomial.aeval ![F₁, F₂] M) ^ a * am (MvPolynomial.aeval ![F₁, F₂] M) ^ (b - a) := by
      rw [← pow_add, Nat.add_sub_of_le (le_of_lt hab)]
    rw [hpow_M]
    field_simp [hMF_am_ne, hR₁F_am_ne]
  have hfold : am (p_S ^ (b - a) * lin_S ^ a) / am (q_S ^ b) =
      am (MvPolynomial.C ((a : L) ^ a) * (MvPolynomial.aeval ![F₁, F₂] R₂) ^ a *
        (MvPolynomial.aeval ![F₁, F₂] M) ^ (b - a)) /
        am ((MvPolynomial.aeval ![F₁, F₂] R₁) ^ b) :=
    hLHS_frac.symm.trans (hfold_T.trans hRHS_frac)
  have hqF_ne : am (q_S ^ b) ≠ 0 := fun h0 => pow_ne_zero b hq_S (hinj (h0.trans (map_zero am).symm))
  have hR₁F_b_ne : am ((MvPolynomial.aeval ![F₁, F₂] R₁) ^ b) ≠ 0 :=
    fun h0 => pow_ne_zero b hR₁F_ne (hinj (h0.trans (map_zero am).symm))
  have hcross_F : am (p_S ^ (b - a) * lin_S ^ a * (MvPolynomial.aeval ![F₁, F₂] R₁) ^ b) =
      am (MvPolynomial.C ((a : L) ^ a) * (MvPolynomial.aeval ![F₁, F₂] R₂) ^ a *
        (MvPolynomial.aeval ![F₁, F₂] M) ^ (b - a) * q_S ^ b) := by
    have h1 := (div_eq_div_iff hqF_ne hR₁F_b_ne).mp hfold
    simpa only [map_mul] using h1
  have hcross : p_S ^ (b - a) * lin_S ^ a * (MvPolynomial.aeval ![F₁, F₂] R₁) ^ b =
      MvPolynomial.C ((a : L) ^ a) * (MvPolynomial.aeval ![F₁, F₂] R₂) ^ a *
        (MvPolynomial.aeval ![F₁, F₂] M) ^ (b - a) * q_S ^ b := hinj hcross_F
  have haa_ne : ((a : L) ^ a) ≠ 0 := pow_ne_zero a (Nat.cast_ne_zero.mpr (by omega))
  have hRHS_ne : MvPolynomial.C ((a : L) ^ a) * (MvPolynomial.aeval ![F₁, F₂] R₂) ^ a *
      (MvPolynomial.aeval ![F₁, F₂] M) ^ (b - a) * q_S ^ b ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by simp) (pow_ne_zero a hR₂F_ne))
      (pow_ne_zero (b - a) hMF_ne)) (pow_ne_zero b hq_S)
  have hLHS_ne : p_S ^ (b - a) * lin_S ^ a * (MvPolynomial.aeval ![F₁, F₂] R₁) ^ b ≠ 0 :=
    hcross.symm ▸ hRHS_ne
  have hp_S_ne : p_S ≠ 0 := fun h0 => hLHS_ne (by rw [h0, zero_pow (by omega), zero_mul, zero_mul])
  have hlin_ne : lin_S ≠ 0 := fun h0 => hLHS_ne (by rw [h0, zero_pow (by omega), mul_zero, zero_mul])
  have hcop_ba_a : Nat.Coprime (b - a) a :=
    ((Nat.coprime_add_self_right (m := a) (n := b - a)).mp
      (by rw [Nat.sub_add_cancel (le_of_lt hab)]; exact hcop)).symm
  -- Step 1: Every irreducible `π ∈ L[x, y]` has the exact same multiplicity in `p_S` and `M(F)`.
  have hval_eq : ∀ (π p' M' : MvPolynomial (Fin 2) L) (e_p m : ℕ), Irreducible π →
      p_S = π ^ e_p * p' → ¬ (π ∣ p') →
      MvPolynomial.aeval ![F₁, F₂] M = π ^ m * M' → ¬ (π ∣ M') → e_p = m := by
    intro π p' M' e_p m hπ_irr hp_fac hnp' hMF_fac hnM'
    obtain ⟨e_l, l', hl_fac, hnl'⟩ := exists_exact_pow_dvd_of_irreducible hπ_irr hlin_ne
    obtain ⟨e_q, q', hq_fac, hnq'⟩ := exists_exact_pow_dvd_of_irreducible hπ_irr hq_S
    obtain ⟨r, R₁', hR₁F_fac, hnR₁'⟩ := exists_exact_pow_dvd_of_irreducible hπ_irr hR₁F_ne
    obtain ⟨s, R₂', hR₂F_fac, hnR₂'⟩ := exists_exact_pow_dvd_of_irreducible hπ_irr hR₂F_ne
    have hπ_pq : e_p = 0 ∨ e_q = 0 := by
      by_contra hboth; push Not at hboth
      have hπ_p : π ∣ p_S := by rw [hp_fac]; exact dvd_mul_of_dvd_left (dvd_pow_self π hboth.1) _
      have hπ_q : π ∣ q_S := by rw [hq_fac]; exact dvd_mul_of_dvd_left (dvd_pow_self π hboth.2) _
      exact hπ_irr.not_isUnit (hrel_pq hπ_p hπ_q)
    have hπ_pl : e_p = 0 ∨ e_l = 0 := by
      by_contra hboth; push Not at hboth
      have hπ_p : π ∣ p_S := by rw [hp_fac]; exact dvd_mul_of_dvd_left (dvd_pow_self π hboth.1) _
      have hπ_l : π ∣ lin_S := by rw [hl_fac]; exact dvd_mul_of_dvd_left (dvd_pow_self π hboth.2) _
      have hπ_bq : π ∣ MvPolynomial.C (b : L) * q_S := by
        have heq : MvPolynomial.C (b : L) * q_S = lin_S + MvPolynomial.C ((b - a : ℕ) : L) * p_S := by
          dsimp [lin_S]; ring
        rw [heq]; exact dvd_add hπ_l (dvd_mul_of_dvd_right hπ_p _)
      have hbL : (b : L) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hπ_q : π ∣ q_S := by
        have heq : q_S = MvPolynomial.C (b : L)⁻¹ * (MvPolynomial.C (b : L) * q_S) := by
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hbL, map_one, one_mul]
        rw [heq]; exact dvd_mul_of_dvd_right hπ_bq _
      exact hπ_irr.not_isUnit (hrel_pq hπ_p hπ_q)
    have hπ_lq : e_l = 0 ∨ e_q = 0 := by
      by_contra hboth; push Not at hboth
      have hπ_l : π ∣ lin_S := by rw [hl_fac]; exact dvd_mul_of_dvd_left (dvd_pow_self π hboth.1) _
      have hπ_q : π ∣ q_S := by rw [hq_fac]; exact dvd_mul_of_dvd_left (dvd_pow_self π hboth.2) _
      have hπ_bap : π ∣ MvPolynomial.C ((b - a : ℕ) : L) * p_S := by
        have heq : MvPolynomial.C ((b - a : ℕ) : L) * p_S = MvPolynomial.C (b : L) * q_S - lin_S := by
          dsimp [lin_S]; ring
        rw [heq]; exact dvd_sub (dvd_mul_of_dvd_right hπ_q _) hπ_l
      have hbaL : ((b - a : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hπ_p : π ∣ p_S := by
        have heq : p_S = MvPolynomial.C ((b - a : ℕ) : L)⁻¹ * (MvPolynomial.C ((b - a : ℕ) : L) * p_S) := by
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hbaL, map_one, one_mul]
        rw [heq]; exact dvd_mul_of_dvd_right hπ_bap _
      exact hπ_irr.not_isUnit (hrel_pq hπ_p hπ_q)
    have h1 := exact_pow_pow' hπ_irr hp_fac hnp' (b - a)
    have h2 := exact_pow_pow' hπ_irr hl_fac hnl' a
    have h3 := exact_pow_pow' hπ_irr hR₁F_fac hnR₁' b
    have hLHS_ex := exact_pow_mul' hπ_irr (exact_pow_mul' hπ_irr h1.1 h1.2 h2.1 h2.2).1
      (exact_pow_mul' hπ_irr h1.1 h1.2 h2.1 h2.2).2 h3.1 h3.2
    have hC_ex : MvPolynomial.C ((a : L) ^ a) = π ^ 0 * MvPolynomial.C ((a : L) ^ a) ∧
        ¬ (π ∣ MvPolynomial.C ((a : L) ^ a)) := by
      refine ⟨by simp, fun hd => hπ_irr.not_isUnit (isUnit_of_dvd_unit hd ((Ne.isUnit haa_ne).map MvPolynomial.C))⟩
    have h4 := exact_pow_pow' hπ_irr hR₂F_fac hnR₂' a
    have h5 := exact_pow_pow' hπ_irr hMF_fac hnM' (b - a)
    have h6 := exact_pow_pow' hπ_irr hq_fac hnq' b
    have hR12 := exact_pow_mul' hπ_irr hC_ex.1 hC_ex.2 h4.1 h4.2
    have hR123 := exact_pow_mul' hπ_irr hR12.1 hR12.2 h5.1 h5.2
    have hRHS_ex := exact_pow_mul' hπ_irr hR123.1 hR123.2 h6.1 h6.2
    have hexp_eq := exact_pow_unique' hπ_irr (hLHS_ex.1.symm.trans (hcross.trans hRHS_ex.1))
      hLHS_ex.2 hRHS_ex.2
    have hbal : (b - a) * e_p + a * e_l + b * r = a * s + (b - a) * m + b * e_q := by
      calc (b - a) * e_p + a * e_l + b * r
          = e_p * (b - a) + e_l * a + r * b := by ring
        _ = 0 + s * a + m * (b - a) + e_q * b := hexp_eq
        _ = a * s + (b - a) * m + b * e_q := by ring
    -- Helper: if `π` divides `M(F)` or `R₂(F)`, pull back to an irreducible `P ∈ L[u₁, u₂]`
    have hpull : ∀ (Q : MvPolynomial (Fin 2) L), Q ≠ 0 → π ∣ MvPolynomial.aeval ![F₁, F₂] Q →
        ∃ P : MvPolynomial (Fin 2) L, Irreducible P ∧
          (P ^ m ∣ M) ∧ (P ^ r ∣ R₁) ∧ (P ^ s ∣ R₂) ∧ (1 ≤ m → P ∣ M) ∧ (1 ≤ r → P ∣ R₁) := by
      intro Q hQ hπQ
      obtain ⟨P, hP_irr, _, hπP⟩ := exists_irreducible_dvd_aeval_of_irreducible_dvd hπ_irr hQ hπQ
      have hPm : P ^ m ∣ M :=
        (pow_dvd_aeval_iff_pow_dvd_of_irreducible_of_isPlanarKellerPair hK hP_irr hπ_irr hπP M m).mp
          (hMF_fac ▸ dvd_mul_right _ _)
      have hPr : P ^ r ∣ R₁ :=
        (pow_dvd_aeval_iff_pow_dvd_of_irreducible_of_isPlanarKellerPair hK hP_irr hπ_irr hπP R₁ r).mp
          (hR₁F_fac ▸ dvd_mul_right _ _)
      have hPs : P ^ s ∣ R₂ :=
        (pow_dvd_aeval_iff_pow_dvd_of_irreducible_of_isPlanarKellerPair hK hP_irr hπ_irr hπP R₂ s).mp
          (hR₂F_fac ▸ dvd_mul_right _ _)
      exact ⟨P, hP_irr, hPm, hPr, hPs,
        fun hm1 => dvd_trans (dvd_pow_self P (by omega)) hPm,
        fun hr1 => dvd_trans (dvd_pow_self P (by omega)) hPr⟩
    by_cases hep0 : e_p = 0
    · by_cases hm0 : m = 0
      · omega
      · -- `e_p = 0`, `m ≥ 1`: impossible by `hM_bound`
        exfalso
        have hπM : π ∣ MvPolynomial.aeval ![F₁, F₂] M :=
          hMF_fac ▸ dvd_mul_of_dvd_left (dvd_pow_self π hm0) M'
        obtain ⟨P, hP_irr, hPm, _, _, hPM, hPR₁⟩ := hpull M hM hπM
        by_cases hr0 : r = 0
        · have hbal' : a * e_l = a * s + (b - a) * m + b * e_q := by
            rw [hep0, hr0] at hbal; omega
          have hel_pos : 1 ≤ e_l := by
            by_contra h0
            have he0 : e_l = 0 := by omega
            rw [he0, mul_zero] at hbal'
            have hpos : 0 < (b - a) * m := Nat.mul_pos (by omega) (by omega)
            omega
          have heq0 : e_q = 0 := hπ_lq.resolve_left (by omega)
          have hbal'' : a * e_l = a * s + (b - a) * m := by rw [heq0] at hbal'; omega
          have ha_dvd : a ∣ (b - a) * m := by
            refine ⟨e_l - s, ?_⟩
            rw [Nat.mul_sub_left_distrib]
            omega
          have ha_m : a ∣ m := hcop_ba_a.symm.dvd_of_dvd_mul_left ha_dvd
          have hm_ge_a : a ≤ m := Nat.le_of_dvd (by omega) ha_m
          have hle_min : min a (b - a + 1) ≤ m := le_trans (Nat.min_le_left _ _) hm_ge_a
          exact hM_bound P hP_irr (dvd_trans (pow_dvd_pow P hle_min) hPm)
        · have hbound := cusp_allDepth_common_pole_R1_min_order_lower_bound ha hab hcop φ Ψ hM hprim
            hΨ0 hΨ1 hF₁ hF₂ hK hP_irr (hPM (by omega)) (hPR₁ (by omega))
          have hle : min a (b - a + 1) ≤ min a (b - a) + 1 := by omega
          exact hM_bound P hP_irr (dvd_trans (pow_dvd_pow P hle) hbound)
    · -- `e_p ≥ 1`, so `e_l = 0` and `e_q = 0`
      have hel0 : e_l = 0 := hπ_pl.resolve_left hep0
      have heq0 : e_q = 0 := hπ_pq.resolve_left hep0
      have hbal' : (b - a) * e_p + b * r = a * s + (b - a) * m := by
        rw [hel0, heq0] at hbal; omega
      by_cases hm0 : m = 0
      · -- `m = 0`: forces `P ^ (b - a) ∣ R₂`, contradicting `hR₂_bound`
        exfalso
        have hbal'' : (b - a) * e_p + b * r = a * s := by rw [hm0] at hbal'; omega
        have hb_eq : b * r = a * r + (b - a) * r := by
          rw [← Nat.add_mul, Nat.add_sub_of_le (le_of_lt hab)]
        have hba_dvd : (b - a) ∣ a * (s - r) := by
          refine ⟨e_p + r, ?_⟩
          rw [Nat.mul_sub_left_distrib, Nat.mul_add]
          omega
        have hba_sr : (b - a) ∣ (s - r) := hcop_ba_a.dvd_of_dvd_mul_left hba_dvd
        have hs_gt_r : r < s := by
          have hpos : 0 < (b - a) * e_p := Nat.mul_pos (by omega) (by omega)
          have hlt : a * r < a * s := by omega
          exact Nat.lt_of_mul_lt_mul_left hlt
        have hs_ge : b - a ≤ s := by
          have := Nat.le_of_dvd (by omega) hba_sr; omega
        have hπR₂ : π ∣ MvPolynomial.aeval ![F₁, F₂] R₂ :=
          hR₂F_fac ▸ dvd_mul_of_dvd_left (dvd_pow_self π (by omega)) R₂'
        obtain ⟨P, hP_irr, _, _, hPs, _, _⟩ := hpull R₂ hR₂_ne hπR₂
        exact hR₂_bound P hP_irr (dvd_trans (pow_dvd_pow P hs_ge) hPs)
      · -- `m ≥ 1`
        have hπM : π ∣ MvPolynomial.aeval ![F₁, F₂] M :=
          hMF_fac ▸ dvd_mul_of_dvd_left (dvd_pow_self π hm0) M'
        obtain ⟨P, hP_irr, _, _, hPs, hPM, hPR₁⟩ := hpull M hM hπM
        by_cases hr0 : r = 0
        · have hbal'' : (b - a) * e_p = a * s + (b - a) * m := by rw [hr0] at hbal'; omega
          have hba_dvd : (b - a) ∣ a * s := by
            refine ⟨e_p - m, ?_⟩
            rw [Nat.mul_sub_left_distrib]
            omega
          have hba_s : (b - a) ∣ s := hcop_ba_a.dvd_of_dvd_mul_left hba_dvd
          have hs0 : s = 0 := by
            by_contra hs_ne
            have hs_ge : b - a ≤ s := Nat.le_of_dvd (by omega) hba_s
            exact hR₂_bound P hP_irr (dvd_trans (pow_dvd_pow P hs_ge) hPs)
          rw [hs0] at hbal''
          have hba_pos : 0 < b - a := by omega
          exact Nat.eq_of_mul_eq_mul_left hba_pos (by omega : (b - a) * e_p = (b - a) * m)
        · exfalso
          have hbound := cusp_allDepth_common_pole_R1_min_order_lower_bound ha hab hcop φ Ψ hM hprim
            hΨ0 hΨ1 hF₁ hF₂ hK hP_irr (hPM (by omega)) (hPR₁ (by omega))
          have hle : min a (b - a + 1) ≤ min a (b - a) + 1 := by omega
          exact hM_bound P hP_irr (dvd_trans (pow_dvd_pow P hle) hbound)
  -- Step 2: `p_S` and `M(F)` are associates in `L[x, y]`.
  have hpM_dvd : p_S ∣ MvPolynomial.aeval ![F₁, F₂] M :=
    dvd_of_forall_irreducible_exact_pow_le hp_S_ne hMF_ne
      (fun π p' M' k l hπ h1 h2 h3 h4 => le_of_eq (hval_eq π p' M' k l hπ h1 h2 h3 h4))
  have hMp_dvd : MvPolynomial.aeval ![F₁, F₂] M ∣ p_S :=
    dvd_of_forall_irreducible_exact_pow_le hMF_ne hp_S_ne
      (fun π M' p' l k hπ h3 h4 h1 h2 => le_of_eq (hval_eq π p' M' k l hπ h1 h2 h3 h4).symm)
  obtain ⟨u, hu_eq⟩ := hpM_dvd
  obtain ⟨v, hv_eq⟩ := hMp_dvd
  have huv : u * v = 1 := by
    have h1 : p_S * (u * v) = p_S * 1 := by rw [← mul_assoc, ← hu_eq, ← hv_eq, mul_one]
    exact mul_left_cancel₀ hp_S_ne h1
  have hu_unit : IsUnit u := isUnit_iff_exists_inv.mpr ⟨v, huv⟩
  -- Step 3: Cancel `p_S ^ (b - a)` in `hcross` and deduce `q_S ∣ R₁(F)`.
  have hcross' : lin_S ^ a * (MvPolynomial.aeval ![F₁, F₂] R₁) ^ b =
      MvPolynomial.C ((a : L) ^ a) * (MvPolynomial.aeval ![F₁, F₂] R₂) ^ a *
        u ^ (b - a) * q_S ^ b := by
    have h1 : p_S ^ (b - a) * (lin_S ^ a * (MvPolynomial.aeval ![F₁, F₂] R₁) ^ b) =
        p_S ^ (b - a) * (MvPolynomial.C ((a : L) ^ a) * (MvPolynomial.aeval ![F₁, F₂] R₂) ^ a *
          u ^ (b - a) * q_S ^ b) := by
      calc p_S ^ (b - a) * (lin_S ^ a * (MvPolynomial.aeval ![F₁, F₂] R₁) ^ b)
          = p_S ^ (b - a) * lin_S ^ a * (MvPolynomial.aeval ![F₁, F₂] R₁) ^ b := by ring
        _ = MvPolynomial.C ((a : L) ^ a) * (MvPolynomial.aeval ![F₁, F₂] R₂) ^ a *
              (p_S * u) ^ (b - a) * q_S ^ b := by rw [← hu_eq]; exact hcross
        _ = p_S ^ (b - a) * (MvPolynomial.C ((a : L) ^ a) * (MvPolynomial.aeval ![F₁, F₂] R₂) ^ a *
              u ^ (b - a) * q_S ^ b) := by rw [mul_pow]; ring
    exact mul_left_cancel₀ (pow_ne_zero (b - a) hp_S_ne) h1
  have hrel_q_lin : IsRelPrime q_S lin_S := by
    intro d hdq hdl
    have hd_bap : d ∣ MvPolynomial.C ((b - a : ℕ) : L) * p_S := by
      have heq : MvPolynomial.C ((b - a : ℕ) : L) * p_S = MvPolynomial.C (b : L) * q_S - lin_S := by
        dsimp [lin_S]; ring
      rw [heq]; exact dvd_sub (dvd_mul_of_dvd_right hdq _) hdl
    have hbaL : ((b - a : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hdp : d ∣ p_S := by
      have heq : p_S = MvPolynomial.C ((b - a : ℕ) : L)⁻¹ * (MvPolynomial.C ((b - a : ℕ) : L) * p_S) := by
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hbaL, map_one, one_mul]
      rw [heq]; exact dvd_mul_of_dvd_right hd_bap _
    exact hrel_pq hdp hdq
  have hqb_dvd : q_S ^ b ∣ (MvPolynomial.aeval ![F₁, F₂] R₁) ^ b := by
    have h1 : q_S ^ b ∣ lin_S ^ a * (MvPolynomial.aeval ![F₁, F₂] R₁) ^ b := by
      rw [hcross']; exact dvd_mul_left _ _
    exact ((hrel_q_lin.pow_left (m := b)).pow_right (n := a)).dvd_of_dvd_mul_left h1
  obtain ⟨V, hV_eq⟩ := dvd_of_pow_dvd_pow_mvPoly (by omega : 1 ≤ b) hqb_dvd
  -- Step 4: `w ^ a = am (v * V)` forces `w = am w_poly` and `V = u * w_poly ^ a`.
  have hwa_eq : w ^ a = am (v * V) := by
    have h1 : w ^ a = S * T₁ := by dsimp only [S]; rw [div_mul_cancel₀ _ hT₁_ne]
    rw [h1, hS_eq, hT₁_rat, hV_eq, hu_eq, map_mul, map_mul, map_mul]
    have hp_am_ne : am p_S ≠ 0 := fun h0 => hp_S_ne (hinj (h0.trans (map_zero am).symm))
    have hu_am_ne : am u ≠ 0 := fun h0 => hu_unit.ne_zero (hinj (h0.trans (map_zero am).symm))
    have huv_am : am u * am v = 1 := by rw [← map_mul, huv, map_one]
    change am p_S / am q_S * (am q_S * am V / (am p_S * am u)) = am v * am V
    field_simp [hq_S_am_ne, hp_am_ne, hu_am_ne]
    linear_combination am V * huv_am.symm
  obtain ⟨w_poly, hw_poly⟩ := exists_poly_of_pow_eq_algebraMap ha hwa_eq
  have hV_poly : V = u * w_poly ^ a := by
    have h1 : am (v * V) = am (w_poly ^ a) := by rw [← hwa_eq, hw_poly, map_pow]
    have h2 : v * V = w_poly ^ a := hinj h1
    calc V = (u * v) * V := by rw [huv, one_mul]
      _ = u * (v * V) := by ring
      _ = u * w_poly ^ a := by rw [h2]
  -- Step 5: Substitute `R₁(F) = q_S * (u * w_poly ^ a)` into `hcross'` and deduce `w_poly ^ b ∣ R₂(F)`.
  have hcross'' : lin_S ^ a * u ^ b * (w_poly ^ b) ^ a =
      MvPolynomial.C ((a : L) ^ a) * u ^ (b - a) * (MvPolynomial.aeval ![F₁, F₂] R₂) ^ a := by
    have h1 : q_S ^ b * (lin_S ^ a * u ^ b * (w_poly ^ b) ^ a) =
        q_S ^ b * (MvPolynomial.C ((a : L) ^ a) * u ^ (b - a) * (MvPolynomial.aeval ![F₁, F₂] R₂) ^ a) := by
      calc q_S ^ b * (lin_S ^ a * u ^ b * (w_poly ^ b) ^ a)
          = lin_S ^ a * (q_S * (u * w_poly ^ a)) ^ b := by
            rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm a b]; ring
        _ = lin_S ^ a * (MvPolynomial.aeval ![F₁, F₂] R₁) ^ b := by rw [hV_eq, hV_poly]
        _ = MvPolynomial.C ((a : L) ^ a) * (MvPolynomial.aeval ![F₁, F₂] R₂) ^ a *
              u ^ (b - a) * q_S ^ b := hcross'
        _ = q_S ^ b * (MvPolynomial.C ((a : L) ^ a) * u ^ (b - a) *
              (MvPolynomial.aeval ![F₁, F₂] R₂) ^ a) := by ring
    exact mul_left_cancel₀ (pow_ne_zero b hq_S) h1
  have hwb_pow : (w_poly ^ b) ^ a ∣ (MvPolynomial.aeval ![F₁, F₂] R₂) ^ a := by
    refine ⟨MvPolynomial.C (((a : L) ^ a)⁻¹) * v ^ (b - a) * lin_S ^ a * u ^ b, ?_⟩
    have huv_pow : u ^ (b - a) * v ^ (b - a) = 1 := by rw [← mul_pow, huv, one_pow]
    calc (MvPolynomial.aeval ![F₁, F₂] R₂) ^ a
        = (MvPolynomial.C (((a : L) ^ a)⁻¹) * MvPolynomial.C ((a : L) ^ a)) *
            (u ^ (b - a) * v ^ (b - a)) * (MvPolynomial.aeval ![F₁, F₂] R₂) ^ a := by
          rw [← map_mul, inv_mul_cancel₀ haa_ne, map_one, huv_pow, mul_one, one_mul]
      _ = MvPolynomial.C (((a : L) ^ a)⁻¹) * v ^ (b - a) *
            (MvPolynomial.C ((a : L) ^ a) * u ^ (b - a) * (MvPolynomial.aeval ![F₁, F₂] R₂) ^ a) := by ring
      _ = MvPolynomial.C (((a : L) ^ a)⁻¹) * v ^ (b - a) *
            (lin_S ^ a * u ^ b * (w_poly ^ b) ^ a) := by rw [← hcross'']
      _ = (w_poly ^ b) ^ a * (MvPolynomial.C (((a : L) ^ a)⁻¹) * v ^ (b - a) * lin_S ^ a * u ^ b) := by ring
  have hwb_dvd : w_poly ^ b ∣ MvPolynomial.aeval ![F₁, F₂] R₂ :=
    dvd_of_pow_dvd_pow_mvPoly ha hwb_pow
  -- Step 6: `w_poly` is non-constant, so it has an irreducible factor `π`, giving `P ^ b ∣ R₂`.
  have hw_ne : w_poly ≠ 0 := by
    intro h0
    have h1 : φ (am (X 1)) = 0 := by change w = 0; rw [hw_poly, h0, map_zero]
    exact MvPolynomial.X_ne_zero (1 : Fin 2)
      (hinj (φ.injective (h1.trans (map_zero φ).symm) |>.trans (map_zero am).symm))
  have hw_not_unit : ¬ IsUnit w_poly := by
    intro hwu
    have hdeg0 : w_poly.totalDegree = 0 := by
      obtain ⟨w', hww'⟩ := hwu.exists_right_inv
      have hw'_ne : w' ≠ 0 := fun h0 => by rw [h0, mul_zero] at hww'; exact zero_ne_one hww'
      have htd := MvPolynomial.totalDegree_mul_of_isDomain hw_ne hw'_ne
      rw [hww', MvPolynomial.totalDegree_one] at htd; omega
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hdeg0
    have h1 : φ (am (X 1)) = φ (am (MvPolynomial.C (w_poly.coeff 0))) := by
      change w = _
      rw [hw_poly, hφC]
      nth_rw 1 [hdeg0]
      exact hamC (w_poly.coeff 0)
    have hX1 : (X (1 : Fin 2) : MvPolynomial (Fin 2) L) = MvPolynomial.C (w_poly.coeff 0) :=
      hinj (φ.injective h1)
    have hdegX1 : (X (1 : Fin 2) : MvPolynomial (Fin 2) L).totalDegree = 1 :=
      MvPolynomial.totalDegree_X (1 : Fin 2)
    rw [hX1, MvPolynomial.totalDegree_C] at hdegX1
    omega
  obtain ⟨π, hπ_irr, hπ_w⟩ := WfDvdMonoid.exists_irreducible_factor hw_not_unit hw_ne
  have hπb_R₂ : π ^ b ∣ MvPolynomial.aeval ![F₁, F₂] R₂ :=
    dvd_trans (pow_dvd_pow_of_dvd hπ_w b) hwb_dvd
  have hπ_R₂ : π ∣ MvPolynomial.aeval ![F₁, F₂] R₂ :=
    dvd_trans (dvd_pow_self π (by omega)) hπb_R₂
  obtain ⟨P, hP_irr, _, hπP⟩ := exists_irreducible_dvd_aeval_of_irreducible_dvd hπ_irr hR₂_ne hπ_R₂
  have hPb_R₂ : P ^ b ∣ R₂ :=
    (pow_dvd_aeval_iff_pow_dvd_of_irreducible_of_isPlanarKellerPair hK hP_irr hπ_irr hπP R₂ b).mp hπb_R₂
  exact hR₂_bound P hP_irr (dvd_trans (pow_dvd_pow P (by omega : b - a ≤ b)) hPb_R₂)

/-- **Zero-`numJac` All-Depth Polynomial-Inverse Cusp Exclusion (`M = 1`, `Squarefree R₂`)**:
for any `[Field K] [CharZero K]`, any coprime cusp curve `(w^a, w^b)` (`1 ≤ a`, `a + 2 ≤ b`),
and any arbitrary-depth `(φ, Ψ) ∈ Cr₂(K) × Cr₂(K)` with polynomial inverse `Ψ⁻¹ = (R₁, R₂)`
and `Squarefree R₂` (**zero** hypotheses on `[R₁, R₂]` or `R₁`), `F = Ψ ∘ T_{a,b} ∘ φ` cannot
be a planar Keller pair. -/
theorem not_isPlanarKellerPair_of_arbitrary_twoSided_cremona_cusp_polyInverse_squarefreeR2
    {K : Type*} [Field K] [CharZero K]
    {a b : ℕ} (ha : 1 ≤ a) (hab2 : a + 2 ≤ b) (hcop : Nat.Coprime a b)
    (φ Ψ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    {R₁ R₂ F₁ F₂ : MvPolynomial (Fin 2) K}
    (hR₂_sf : Squarefree R₂)
    (hΨ0 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)) =
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) R₁)
    (hΨ1 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1)) =
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) R₂)
    (hF₁ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₁ =
      φ (sweepFieldEmbedding (cusp_curve_wronskian_ne (K := K) (a := a) (b := b) ha (by omega))
        (cusp_curve_parallel (K := K) (a := a) (b := b) ha (by omega))
        (by exact fun h0 => (Nat.cast_ne_zero.mpr (by omega) : (a : K) ≠ 0) (Polynomial.C_eq_zero.mp h0))
        (Ψ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)))))
    (hF₂ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₂ =
      φ (sweepFieldEmbedding (cusp_curve_wronskian_ne (K := K) (a := a) (b := b) ha (by omega))
        (cusp_curve_parallel (K := K) (a := a) (b := b) ha (by omega))
        (by exact fun h0 => (Nat.cast_ne_zero.mpr (by omega) : (a : K) ≠ 0) (Polynomial.C_eq_zero.mp h0))
        (Ψ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1))))) :
    ¬ IsPlanarKellerPair F₁ F₂ := by
  apply not_isPlanarKellerPair_of_arbitrary_twoSided_cremona_cusp_zeroNumJac_field
    (L := K) ha (by omega) hcop φ Ψ (M := 1) (R₁ := R₁) (R₂ := R₂) one_ne_zero
    (fun d hd1 _ _ => isUnit_of_dvd_one hd1)
  · intro P hP_irr hP_dvd
    have hP2 : P * P ∣ R₂ := by
      rw [← sq]
      exact dvd_trans (pow_dvd_pow P (by omega : 2 ≤ b - a)) hP_dvd
    exact hP_irr.not_isUnit (hR₂_sf P hP2)
  · intro P hP_irr hP_dvd
    have hP1 : P ∣ 1 := dvd_trans (dvd_pow_self P (by omega)) hP_dvd
    exact hP_irr.not_isUnit (isUnit_of_dvd_one hP1)
  · rw [map_one, div_one]; exact hΨ0
  · rw [map_one, div_one]; exact hΨ1
  · exact hF₁
  · exact hF₂

/-- **Zero-`numJac` All-Depth Squarefree-Pole, Squarefree-`R₂` Cusp Exclusion**:
for any `[Field K] [CharZero K]`, any coprime cusp curve `(w^a, w^b)` (`2 ≤ a`, `a + 2 ≤ b`,
realizing all generic degrees `b ≥ 5` beyond Orevkov/Domrina), and any arbitrary-depth
`(φ, Ψ) ∈ Cr₂(K) × Cr₂(K)` with reduced primitive inverse `Ψ⁻¹ = (R₁/M, R₂/M)`, `Squarefree M`,
and `Squarefree R₂` (**zero** hypotheses on `numJac M R₁ R₂` and **zero** `IsRelPrime M R₁`
hypothesis), `F = Ψ ∘ T_{a,b} ∘ φ` cannot be a planar Keller pair. -/
theorem not_isPlanarKellerPair_of_arbitrary_twoSided_cremona_cusp_squarefreeM_squarefreeR2
    {K : Type*} [Field K] [CharZero K]
    {a b : ℕ} (ha : 2 ≤ a) (hab2 : a + 2 ≤ b) (hcop : Nat.Coprime a b)
    (φ Ψ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    {M R₁ R₂ F₁ F₂ : MvPolynomial (Fin 2) K}
    (hM : M ≠ 0)
    (hprim : ∀ d : MvPolynomial (Fin 2) K, d ∣ M → d ∣ R₁ → d ∣ R₂ → IsUnit d)
    (hM_sf : Squarefree M) (hR₂_sf : Squarefree R₂)
    (hΨ0 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)) =
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) R₁ /
        algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) M)
    (hΨ1 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1)) =
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) R₂ /
        algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) M)
    (hF₁ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₁ =
      φ (sweepFieldEmbedding (cusp_curve_wronskian_ne (K := K) (a := a) (b := b) (by omega) (by omega))
        (cusp_curve_parallel (K := K) (a := a) (b := b) (by omega) (by omega))
        (by exact fun h0 => (Nat.cast_ne_zero.mpr (by omega) : (a : K) ≠ 0) (Polynomial.C_eq_zero.mp h0))
        (Ψ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)))))
    (hF₂ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₂ =
      φ (sweepFieldEmbedding (cusp_curve_wronskian_ne (K := K) (a := a) (b := b) (by omega) (by omega))
        (cusp_curve_parallel (K := K) (a := a) (b := b) (by omega) (by omega))
        (by exact fun h0 => (Nat.cast_ne_zero.mpr (by omega) : (a : K) ≠ 0) (Polynomial.C_eq_zero.mp h0))
        (Ψ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1))))) :
    ¬ IsPlanarKellerPair F₁ F₂ := by
  apply not_isPlanarKellerPair_of_arbitrary_twoSided_cremona_cusp_zeroNumJac_field
    (L := K) (by omega) (by omega) hcop φ Ψ hM hprim
  · intro P hP_irr hP_dvd
    have hP2 : P * P ∣ R₂ := by
      rw [← sq]
      exact dvd_trans (pow_dvd_pow P (by omega : 2 ≤ b - a)) hP_dvd
    exact hP_irr.not_isUnit (hR₂_sf P hP2)
  · intro P hP_irr hP_dvd
    have hP2 : P * P ∣ M := by
      rw [← sq]
      exact dvd_trans (pow_dvd_pow P (by omega : 2 ≤ min a (b - a + 1))) hP_dvd
    exact hP_irr.not_isUnit (hM_sf P hP2)
  · exact hΨ0
  · exact hΨ1
  · exact hF₁
  · exact hF₂

/-! ## Concrete Multi-Stage Separation Witness (`branchContractingHighMultPolyInvCremona`)

`Ψ⁻¹(u₁, u₂) = (u₁ u₂² + 1, u₁ u₂³ + 1)` with inverse
`Ψ(x₁, x₂) = ((x₁ - 1)³ / (x₂ - 1)², (x₂ - 1) / (x₁ - 1))`.
It has `M = 1`, `numJac 1 R₁ R₂ = u₁ u₂⁴` (multiplicity 4 on `u₂`), and contracts `u₂ = 0`
to `(1, 1)` on the branch curve `x₂^a = x₁^b` for every `(a, b)` — violating every prior
squarefree-`numJac`, disjoint-branch-curve, and `numJac ∣ S_fin * M^N` theorem simultaneously. -/

/-- `X 0 * X 1 ^ 3 + 1` is irreducible in `MvPolynomial (Fin 2) L` over every field `L`. -/
theorem irreducible_X0_mul_X1_pow3_add_one {L : Type*} [Field L] :
    Irreducible ((X (0 : Fin 2) : MvPolynomial (Fin 2) L) * X 1 ^ 3 + 1) := by
  set P : MvPolynomial (Fin 2) L := X (0 : Fin 2) * X 1 ^ 3 + 1
  set e := MvPolynomial.finSuccEquiv L 1
  have heP : e P = Polynomial.C ((X (0 : Fin 1) : MvPolynomial (Fin 1) L) ^ 3) * Polynomial.X + 1 := by
    dsimp only [P, e]
    rw [show (1 : Fin 2) = Fin.succ 0 from rfl]
    simp only [map_add, map_mul, map_pow, map_one, MvPolynomial.finSuccEquiv_X_zero,
      MvPolynomial.finSuccEquiv_X_succ]
    ring
  have hX3_ne : ((X (0 : Fin 1) : MvPolynomial (Fin 1) L) ^ 3) ≠ 0 :=
    pow_ne_zero 3 (MvPolynomial.X_ne_zero 0)
  have hdegP : (e P).natDegree = 1 := by
    rw [heP, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · rw [Polynomial.natDegree_C_mul_X _ hX3_ne]
    · rw [Polynomial.natDegree_one, Polynomial.natDegree_C_mul_X _ hX3_ne]; omega
  have hnot_unit : ¬ IsUnit P := by
    intro hU
    have heU : IsUnit (e P) := hU.map e.toRingHom
    have hdeg0 : (e P).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit heU
    omega
  refine ⟨hnot_unit, fun A B hAB => ?_⟩
  have hAB_e : e P = e A * e B := by rw [hAB, map_mul]
  have heP_ne : e P ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hdegP; omega
  have heA_ne : e A ≠ 0 := left_ne_zero_of_mul (hAB_e ▸ heP_ne)
  have heB_ne : e B ≠ 0 := right_ne_zero_of_mul (hAB_e ▸ heP_ne)
  have hdeg_sum : (e A).natDegree + (e B).natDegree = 1 := by
    rw [← Polynomial.natDegree_mul heA_ne heB_ne, ← hAB_e, hdegP]
  have hunit_of_deg0 : ∀ Q : MvPolynomial (Fin 2) L, (e Q).natDegree = 0 →
      e Q ∣ e P → IsUnit Q := by
    intro Q hdegQ hdvd
    have heQ_eq : e Q = Polynomial.C ((e Q).coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdegQ
    obtain ⟨R, hR⟩ := hdvd
    have hcoeff0 : ((e Q).coeff 0) ∣ (1 : MvPolynomial (Fin 1) L) := by
      refine ⟨R.coeff 0, ?_⟩
      have h1 := congrArg (fun f => Polynomial.coeff f 0) hR
      rw [heP, heQ_eq, Polynomial.coeff_add, Polynomial.coeff_C_mul_X, ite_eq_right (by omega),
        zero_add, Polynomial.coeff_one_zero, Polynomial.coeff_C_mul] at h1
      exact h1
    have hunit0 : IsUnit ((e Q).coeff 0) := isUnit_of_dvd_one hcoeff0
    have heQ_unit : IsUnit (e Q) := by rw [heQ_eq]; exact hunit0.map Polynomial.C
    have := heQ_unit.map e.symm.toRingHom
    simpa using this
  rcases (by omega : (e A).natDegree = 0 ∨ (e B).natDegree = 0) with hA0 | hB0
  · exact Or.inl (hunit_of_deg0 A hA0 ⟨e B, hAB_e⟩)
  · exact Or.inr (hunit_of_deg0 B hB0 ⟨e A, by rw [mul_comm]; exact hAB_e⟩)

/-- Polynomial shift `(u₁, u₂) ↦ (u₁ + 1, u₂ + 1)`. -/
private def shiftXY1Aut (K : Type*) [Field K] : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval ![X 0 + 1, X 1 + 1])
    (MvPolynomial.aeval ![X 0 - 1, X 1 - 1])
    (by apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp)
    (by apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp)

/-- Concrete multi-stage polynomial-inverse Cremona map
`Ψ(x₁, x₂) = ((x₁ - 1)³ / (x₂ - 1)², (x₂ - 1) / (x₁ - 1))` with inverse
`Ψ⁻¹(u₁, u₂) = (u₁ u₂² + 1, u₁ u₂³ + 1)`. -/
def branchContractingHighMultPolyInvCremona (K : Type*) [Field K] :
    FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K) :=
  ((cremonaOfPolyAut (shiftXY1Aut K)).trans
    (laurentMonomialCremona K 1 2 1 3 (Or.inl (by norm_num)))).symm

/-- Separation witness for `branchContractingHighMultPolyInvCremona`:
`M = 1`, `R₁ = u₁ u₂² + 1`, `R₂ = u₁ u₂³ + 1`, `numJac 1 R₁ R₂ = u₁ u₂⁴` (`¬ Squarefree`),
`u₂ = 0` contracts to `(1, 1)` on the branch curve `x₂^a = x₁^b` for every `(a, b)`, and
`Squarefree R₂` holds unconditionally. -/
theorem branchContractingHighMultPolyInvCremona_witness {K : Type*} [Field K] :
    let am := algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
    let Ψ := branchContractingHighMultPolyInvCremona K
    let R₁ : MvPolynomial (Fin 2) K := X 0 * X 1 ^ 2 + 1
    let R₂ : MvPolynomial (Fin 2) K := X 0 * X 1 ^ 3 + 1
    numJac (1 : MvPolynomial (Fin 2) K) R₁ R₂ = X 0 * X 1 ^ 4 ∧
    ¬ Squarefree (numJac (1 : MvPolynomial (Fin 2) K) R₁ R₂) ∧
    ((X (1 : Fin 2) : MvPolynomial (Fin 2) K) ∣ R₁ - 1) ∧
    ((X (1 : Fin 2) : MvPolynomial (Fin 2) K) ∣ R₂ - 1) ∧
    Squarefree R₂ ∧
    Ψ.symm (am (X 0)) = am R₁ ∧
    Ψ.symm (am (X 1)) = am R₂ := by
  intro am Ψ R₁ R₂
  have hJ : numJac (1 : MvPolynomial (Fin 2) K) R₁ R₂ = X 0 * X 1 ^ 4 := by
    unfold numJac jacobianBracket
    dsimp only [R₁, R₂]
    have hp2 : (X (1 : Fin 2) : MvPolynomial (Fin 2) K) ^ 2 = X 1 * X 1 := sq _
    have hp3 : (X (1 : Fin 2) : MvPolynomial (Fin 2) K) ^ 3 = X 1 * (X 1 * X 1) := by ring
    rw [hp2, hp3]
    simp [MvPolynomial.pderiv_X]
    ring
  have hnsJ : ¬ Squarefree (numJac (1 : MvPolynomial (Fin 2) K) R₁ R₂) := by
    intro hsf
    rw [hJ] at hsf
    have hX1_u : IsUnit (X (1 : Fin 2) : MvPolynomial (Fin 2) K) :=
      hsf (X 1) ⟨X 0 * X 1 ^ 2, by ring⟩
    obtain ⟨Q, hQ⟩ := hX1_u.exists_right_inv
    have h1 := congrArg (MvPolynomial.aeval ![0, (0 : K)]) hQ
    simp at h1
  have hΨ0 : Ψ.symm (am (X 0)) = am R₁ := by
    dsimp only [Ψ, branchContractingHighMultPolyInvCremona, R₁]
    rw [AlgEquiv.symm_symm, AlgEquiv.trans_apply, cremonaOfPolyAut_algebraMap]
    simp only [shiftXY1Aut, AlgEquiv.ofAlgHom_apply, MvPolynomial.aeval_X, Matrix.cons_val_zero,
      map_add, map_one, map_mul, map_pow]
    have h0 := laurentMonomialCremona_X_zero K 1 2 1 3 (Or.inl (by norm_num))
    dsimp only at h0
    rw [h0, zpow_one, zpow_ofNat]
  have hΨ1 : Ψ.symm (am (X 1)) = am R₂ := by
    dsimp only [Ψ, branchContractingHighMultPolyInvCremona, R₂]
    rw [AlgEquiv.symm_symm, AlgEquiv.trans_apply, cremonaOfPolyAut_algebraMap]
    simp only [shiftXY1Aut, AlgEquiv.ofAlgHom_apply, MvPolynomial.aeval_X, Matrix.cons_val_one,
      Matrix.cons_val_zero, map_add, map_one, map_mul, map_pow]
    have h1 := laurentMonomialCremona_X_one K 1 2 1 3 (Or.inl (by norm_num))
    dsimp only at h1
    rw [h1, zpow_one, zpow_ofNat]
  refine ⟨hJ, hnsJ, ⟨X 0 * X 1, by dsimp [R₁]; ring⟩, ⟨X 0 * X 1 ^ 2, by dsimp [R₂]; ring⟩,
    irreducible_X0_mul_X1_pow3_add_one.squarefree, hΨ0, hΨ1⟩

/-- Unconditional all-pre-Cremona exclusion of `branchContractingHighMultPolyInvCremona` across
**all** coprime cusp curves `(w^a, w^b)` with `1 ≤ a`, `a + 2 ≤ b` (including all degrees `b ≥ 5`
beyond Orevkov/Domrina). -/
theorem not_isPlanarKellerPair_of_arbitrary_preCremona_branchContractingHighMultPolyInvPost_cusp
    {K : Type*} [Field K] [CharZero K]
    {a b : ℕ} (ha : 1 ≤ a) (hab2 : a + 2 ≤ b) (hcop : Nat.Coprime a b)
    (φ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    {F₁ F₂ : MvPolynomial (Fin 2) K}
    (hF₁ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₁ =
      φ (sweepFieldEmbedding (cusp_curve_wronskian_ne (K := K) (a := a) (b := b) ha (by omega))
        (cusp_curve_parallel (K := K) (a := a) (b := b) ha (by omega))
        (by exact fun h0 => (Nat.cast_ne_zero.mpr (by omega) : (a : K) ≠ 0) (Polynomial.C_eq_zero.mp h0))
        (branchContractingHighMultPolyInvCremona K
          (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)))))
    (hF₂ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₂ =
      φ (sweepFieldEmbedding (cusp_curve_wronskian_ne (K := K) (a := a) (b := b) ha (by omega))
        (cusp_curve_parallel (K := K) (a := a) (b := b) ha (by omega))
        (by exact fun h0 => (Nat.cast_ne_zero.mpr (by omega) : (a : K) ≠ 0) (Polynomial.C_eq_zero.mp h0))
        (branchContractingHighMultPolyInvCremona K
          (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1))))) :
    ¬ IsPlanarKellerPair F₁ F₂ := by
  obtain ⟨_, _, _, _, hR₂_sf, hΨ0, hΨ1⟩ := branchContractingHighMultPolyInvCremona_witness (K := K)
  exact not_isPlanarKellerPair_of_arbitrary_twoSided_cremona_cusp_polyInverse_squarefreeR2
    ha hab2 hcop φ (branchContractingHighMultPolyInvCremona K) hR₂_sf hΨ0 hΨ1 hF₁ hF₂

end TruthMines.PlanarJacobianCremona

