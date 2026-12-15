import TruthMines.PlanarJacobianCremona.AllDepthArbitraryFactorBinomialExclusion

/-!
# Uncontracted Inflection Fibers and All-Depth Arbitrary Post-Cremona (`∀ Ψ ∈ Cr₂(K)`) Exclusions

While `AllDepthPluckerInflectionBarrier.lean` and `AllDepthArbitraryFactorBinomialExclusion.lean`
eliminate 100% of arbitrary-depth pre-Cremona transformations `φ ∈ Cr₂(K)` against post-Cremona
maps `Ψ ∈ Cr₂(K)` with bounded-support `numJac M R₁ R₂`, the dual double-infinity frontier from
`SweepEliminantAndObliqueExclusion.lean` and `HigherDegreePostExclusion.lean` asks when an
infinite-center Case B2, odd-Jacobian-order, non-bi-fibered oblique pre-Cremona map `φ ∈ Cr₂(K)` is
excluded against **100% of arbitrary-depth post-Cremona maps `Ψ ∈ Cr₂(K)` (with zero hypotheses on
`Ψ`)**.

In this module we establish a chain-rule-free uncontracted-inflection-fiber obstruction that places
**zero hypotheses on `Ψ ∈ Cr₂(K)`** (extracting a primitive inverse triple `(M, R₁, R₂)` for
`Ψ.symm` internally and handling arbitrary stage depth, arbitrary pole multiplicity of `M`,
arbitrary `numJac` exponents, and arbitrarily many contracted curves `s`):

## Main Results

1. **Master Uncontracted-Inflection-Fiber Arbitrary-Post-Cremona Theorem
   (`not_isPlanarKellerPair_of_uncontracted_inflection_fiber_arbitrary_postCremona`)**:
   Over any algebraically closed characteristic-zero field `L`, let `(p(w), q(w))` be a
   non-collinear curve (`p' q'' ≠ q' p''`) with tangent-parallel velocity `(u, v)` (`p' v = q' u`,
   `u ≠ 0`), and let `φ ∈ Cr₂(L)` satisfy `φ(X 0) = A₁ / B`, `φ(X 1) = A₂ / B` (`B ≠ 0`). If at
   some immersed root `α ∈ L` of `W_{pq} = p' q'' - q' p''` (`p'(α) ≠ 0 ∨ q'(α) ≠ 0`,
   `u(α) ≠ 0 ∨ v(α) ≠ 0`, `W_{pq}(α) = 0`), the fiber polynomial `A₂ - C α * B` admits an
   irreducible divisor `π ∈ L[x, y]` with `¬ (π ∣ B)` and `¬ (π ∣ numJac B A₁ A₂)`, then for
   **100% of arbitrary-depth post-Cremona maps `Ψ ∈ Cr₂(L)` (zero hypotheses on `Ψ`)**,
   `¬ IsPlanarKellerPair F₁ F₂`.

2. **Bounded-Support Arbitrary-Depth Pre-Cremona × 100% Arbitrary-Depth Post-Cremona Exclusion
   (`not_isPlanarKellerPair_of_boundedPreSupport_arbitrary_postCremona`,
   `not_isPlanarKellerPair_of_boundedPreSupportWithAut_arbitrary_postCremona`,
   `not_isPlanarKellerPair_of_boundedPreSupport_arbitrary_postCremona_graphCurve`)**:
   Over **any** characteristic-zero field `K` (`[Field K] [CharZero K]`), for **every** immersed
   curve `(p, q)` (`IsRelPrime p' q'`) whose Wronskian `W_{pq}` admits a `Squarefree` divisor `g`
   of degree `r + 2 ≤ g.natDegree` (in particular, **100% of degree-`≥ r + 4` graph curves
   `(w, q(w))` with `Squarefree q''`**, requiring zero `K`-rational inflection points and zero
   non-concurrency assumption), **every** primitive velocity `(u, v)` (`IsRelPrime u v`), **every**
   `φ ∈ Cr₂(K)` with `B * numJac B A₁ A₂ ∣ C κ * G ^ E` (`G.totalDegree ≤ r`, arbitrary `E : ℕ`)
   followed by **any** polynomial automorphism `Θ ∈ Aut(K[x, y])` of arbitrary degree, and **100%
   of arbitrary-depth post-Cremona maps `Ψ ∈ Cr₂(K)`**, `¬ IsPlanarKellerPair F₁ F₂`.

3. **Infinite Multi-Stage Arbitrary-Order Odd-Jacobian Oblique Case B2 Pre-Cremona Family Against
   100% of `Ψ ∈ Cr₂(K)` (`oddJacobianObliqueArbitraryOrderB2Cremona_witness`,
   `not_isPlanarKellerPair_of_oddJacobianObliqueArbitraryOrderPre_arbitrary_postCremona`,
   `not_isPlanarKellerPair_of_oddJacobianObliqueArbitraryOrderPre_arbitrary_postCremona_graphCurve`)**:
   Constructs `oddJacobianObliqueArbitraryOrderB2Cremona K k` (`k : ℕ`, with `k = 0` recovering
   `oddJacobianObliqueB2Cremona K` from `SweepEliminantAndObliqueExclusion.lean`), proves all
   strict-separation properties simultaneously (infinite center `ν_φ(x) = -1 < 0`, non-bi-fibered
   oblique denominator `D = γ(w + γ + 1)`, odd rational Jacobian `γ`-order `2 k - 1`, unbounded
   forward pole multiplicity `B = x^(2 k + 2) y`, and unbounded Jacobian power
   `numJac B A₁ A₂ = - x^(6 k + 4) y²`), and excludes the entire family (composed with any
   `Θ ∈ Aut(K[x, y])`) against **100% of arbitrary-depth `Ψ ∈ Cr₂(K)`** across **every** immersed
   curve `(p, q)` with `1 ≤ (p' q'' - q' p'').natDegree` (including **100% of graph curves
   `(w, q(w))` of degree `≥ 3`** with zero squarefreeness or rational-inflection hypotheses).
-/

set_option autoImplicit false

namespace TruthMines.PlanarJacobianCremona

open MvPolynomial Polynomial TruthMines.JacobianConjecture

noncomputable section

/-! ### Section 1: Primitive Inverse Extraction, Squared-Pullback Factor Lemma, and `homEval` Mod Fiber -/

/-- Every plane Cremona transformation `Ψ ∈ Cr₂(L)` over a field `L` admits a primitive common-
denominator inverse representation `Ψ.symm (X 0) = R₁ / M`, `Ψ.symm (X 1) = R₂ / M` with `M ≠ 0`
and no common non-unit factor dividing `M`, `R₁`, and `R₂`. -/
theorem exists_primTriple_cremona_inv {L : Type*} [Field L]
    (Ψ : FractionRing (MvPolynomial (Fin 2) L) ≃ₐ[L] FractionRing (MvPolynomial (Fin 2) L)) :
    let am := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
    ∃ M R₁ R₂ : MvPolynomial (Fin 2) L,
      M ≠ 0 ∧
      (∀ d : MvPolynomial (Fin 2) L, d ∣ M → d ∣ R₁ → d ∣ R₂ → IsUnit d) ∧
      Ψ.symm (am (X 0)) = am R₁ / am M ∧
      Ψ.symm (am (X 1)) = am R₂ / am M := by
  classical
  intro am
  have hinj : Function.Injective am := IsFractionRing.injective _ _
  obtain ⟨a₀, b₀, hb₀, _, h0⟩ := exists_relPrime_div_rep (Ψ.symm (am (X 0)))
  obtain ⟨a₁, b₁, hb₁, _, h1⟩ := exists_relPrime_div_rep (Ψ.symm (am (X 1)))
  have hb₀_am : am b₀ ≠ 0 := fun h => hb₀ (hinj (h.trans (map_zero am).symm))
  have hb₁_am : am b₁ ≠ 0 := fun h => hb₁ (hinj (h.trans (map_zero am).symm))
  have hM_init : b₀ * b₁ ≠ 0 := mul_ne_zero hb₀ hb₁
  have h0_init : Ψ.symm (am (X 0)) = am (a₀ * b₁) / am (b₀ * b₁) := by
    rw [h0, map_mul, map_mul, mul_div_mul_right _ _ hb₁_am]
  have h1_init : Ψ.symm (am (X 1)) = am (a₁ * b₀) / am (b₀ * b₁) := by
    rw [h1, map_mul, map_mul, mul_comm (am b₀) (am b₁), mul_div_mul_right _ _ hb₀_am]
  suffices ∀ n : ℕ, ∀ M R₁ R₂ : MvPolynomial (Fin 2) L,
      M ≠ 0 → M.totalDegree = n →
      Ψ.symm (am (X 0)) = am R₁ / am M →
      Ψ.symm (am (X 1)) = am R₂ / am M →
      ∃ M' R₁' R₂' : MvPolynomial (Fin 2) L,
        M' ≠ 0 ∧
        (∀ d : MvPolynomial (Fin 2) L, d ∣ M' → d ∣ R₁' → d ∣ R₂' → IsUnit d) ∧
        Ψ.symm (am (X 0)) = am R₁' / am M' ∧
        Ψ.symm (am (X 1)) = am R₂' / am M' from
    this (b₀ * b₁).totalDegree (b₀ * b₁) (a₀ * b₁) (a₁ * b₀) hM_init rfl h0_init h1_init
  intro n
  refine Nat.strongRecOn n ?_
  intro n ih M R₁ R₂ hM hMn hΨ0 hΨ1
  by_cases hprim : ∀ d : MvPolynomial (Fin 2) L, d ∣ M → d ∣ R₁ → d ∣ R₂ → IsUnit d
  · exact ⟨M, R₁, R₂, hM, hprim, hΨ0, hΨ1⟩
  · push Not at hprim
    rcases hprim with ⟨d, hdM, hdR₁, hdR₂, hd_nu⟩
    rcases hdM with ⟨M', hM_eq⟩
    rcases hdR₁ with ⟨R₁', hR₁_eq⟩
    rcases hdR₂ with ⟨R₂', hR₂_eq⟩
    have hd_ne : d ≠ 0 := fun h0 => hM (by rw [hM_eq, h0, zero_mul])
    have hM'_ne : M' ≠ 0 := fun h0 => hM (by rw [hM_eq, h0, mul_zero])
    have hd_am : am d ≠ 0 := fun h0 => hd_ne (hinj (h0.trans (map_zero am).symm))
    have hd_deg : 1 ≤ d.totalDegree := by
      by_contra hle
      have hd0 : d.totalDegree = 0 := by omega
      have hdc : d = MvPolynomial.C (d.coeff 0) :=
        MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hd0
      have hc_ne : d.coeff 0 ≠ 0 := fun h0 => hd_ne (by rw [hdc, h0, map_zero])
      exact hd_nu (hdc ▸ (IsUnit.mk0 (d.coeff 0) hc_ne).map MvPolynomial.C)
    have hdeg_sum : n = d.totalDegree + M'.totalDegree := by
      rw [← hMn, hM_eq, MvPolynomial.totalDegree_mul_of_isDomain hd_ne hM'_ne]
    have hlt : M'.totalDegree < n := by omega
    have hΨ0' : Ψ.symm (am (X 0)) = am R₁' / am M' := by
      rw [hΨ0, hR₁_eq, hM_eq, map_mul, map_mul, mul_div_mul_left _ _ hd_am]
    have hΨ1' : Ψ.symm (am (X 1)) = am R₂' / am M' := by
      rw [hΨ1, hR₂_eq, hM_eq, map_mul, map_mul, mul_div_mul_left _ _ hd_am]
    exact ih M'.totalDegree hlt M' R₁' R₂' hM'_ne rfl hΨ0' hΨ1'

/-- Non-vanishing of every non-trivial linear combination `C a₀ * M + C a₁ * R₁ + C a₂ * R₂` for
any plane Cremona transformation `Ψ ∈ Cr₂(L)` with `Ψ.symm (X 0) = R₁ / M`, `Ψ.symm (X 1) = R₂ / M`
(`M ≠ 0`). -/
theorem cremona_linear_comb_ne_zero {L : Type*} [Field L]
    (Ψ : FractionRing (MvPolynomial (Fin 2) L) ≃ₐ[L] FractionRing (MvPolynomial (Fin 2) L))
    {M R₁ R₂ : MvPolynomial (Fin 2) L} {a₀ a₁ a₂ : L}
    (hM : M ≠ 0)
    (ha : a₀ ≠ 0 ∨ a₁ ≠ 0 ∨ a₂ ≠ 0)
    (hΨ0 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
        (X 0)) =
      algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) R₁ /
        algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) M)
    (hΨ1 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
        (X 1)) =
      algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) R₂ /
        algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) M) :
    MvPolynomial.C a₀ * M + MvPolynomial.C a₁ * R₁ + MvPolynomial.C a₂ * R₂ ≠ 0 := by
  intro h0
  let am := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
  have hinj : Function.Injective am := IsFractionRing.injective _ _
  have hMF : am M ≠ 0 := fun h => hM (hinj (h.trans (map_zero am).symm))
  have hamC : ∀ c : L, am (MvPolynomial.C c) = algebraMap L _ c :=
    fun c => (IsScalarTower.algebraMap_apply L (MvPolynomial (Fin 2) L)
      (FractionRing (MvPolynomial (Fin 2) L)) c).symm
  have hdiv : am (MvPolynomial.C a₀ * M + MvPolynomial.C a₁ * R₁ + MvPolynomial.C a₂ * R₂) /
      am M = 0 := by
    rw [h0, map_zero, zero_div]
  simp only [map_add, map_mul] at hdiv
  rw [add_div, add_div, mul_div_cancel_right₀ _ hMF, mul_div_assoc, mul_div_assoc,
    ← hΨ0, ← hΨ1] at hdiv
  have hsymm : Ψ.symm (am (MvPolynomial.C a₀ + MvPolynomial.C a₁ * X 0 +
      MvPolynomial.C a₂ * X 1)) = 0 := by
    simp only [map_add, map_mul, hamC, AlgEquiv.commutes]
    simpa only [hamC] using hdiv
  have hlin : (MvPolynomial.C a₀ + MvPolynomial.C a₁ * X 0 + MvPolynomial.C a₂ * X 1 :
      MvPolynomial (Fin 2) L) = 0 :=
    hinj (Ψ.symm.injective (hsymm.trans (by rw [map_zero, map_zero])))
  have hev00 := congrArg (MvPolynomial.eval ![(0 : L), 0]) hlin
  have hev10 := congrArg (MvPolynomial.eval ![(1 : L), 0]) hlin
  have hev01 := congrArg (MvPolynomial.eval ![(0 : L), 1]) hlin
  simp only [map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, map_zero, mul_zero, mul_one, add_zero]
    at hev00 hev10 hev01
  have ha₁0 : a₁ = 0 := by linear_combination hev10 - hev00
  have ha₂0 : a₂ = 0 := by linear_combination hev01 - hev00
  rcases ha with h | h | h
  · exact h hev00
  · exact h ha₁0
  · exact h ha₂0

/-- **Keller Unramified Squared-Pullback Irreducible Factor Extraction**:
if `(F₁, F₂)` is a planar Keller pair over a characteristic-zero field `L`, `π ∈ L[x, y]` is
irreducible, `Q ∈ L[u₁, u₂]` is nonzero, and `π ^ 2 ∣ Q(F₁, F₂)`, then there exists an irreducible
factor `P ∈ L[u₁, u₂]` simultaneously satisfying `P ^ 2 ∣ Q` and `π ∣ P(F₁, F₂)`. -/
theorem exists_irreducible_sq_dvd_and_dvd_aeval_of_sq_dvd_aeval
    {L : Type*} [Field L] [CharZero L]
    {F₁ F₂ Q π : MvPolynomial (Fin 2) L}
    (hK : IsPlanarKellerPair F₁ F₂)
    (hQ : Q ≠ 0)
    (hπ_irr : Irreducible π)
    (hπ2 : π ^ 2 ∣ MvPolynomial.aeval ![F₁, F₂] Q) :
    ∃ P : MvPolynomial (Fin 2) L,
      Irreducible P ∧ P ^ 2 ∣ Q ∧ π ∣ MvPolynomial.aeval ![F₁, F₂] P := by
  have hπ_Q : π ∣ MvPolynomial.aeval ![F₁, F₂] Q :=
    dvd_trans (dvd_pow_self π (by norm_num)) hπ2
  obtain ⟨P, hP_irr, hPQ, hπP⟩ := exists_irreducible_factor_of_dvd_aeval hQ hπ_irr hπ_Q
  rcases hPQ with ⟨Q', rfl⟩
  refine ⟨P, hP_irr, ?_, hπP⟩
  by_cases hPQ' : P ∣ Q'
  · rcases hPQ' with ⟨Q'', rfl⟩
    exact ⟨Q'', by ring⟩
  · exfalso
    have hrel_PQ' : IsRelPrime P Q' := (Irreducible.isRelPrime_iff_not_dvd hP_irr).mpr hPQ'
    have hrel_ev := isRelPrime_aeval_of_isPlanarKellerPair hK hrel_PQ'
    have hπ_nQ' : ¬ (π ∣ MvPolynomial.aeval ![F₁, F₂] Q') :=
      fun hπQ' => hπ_irr.not_isUnit (hrel_ev hπP hπQ')
    rw [map_mul, sq] at hπ2
    rcases hπP with ⟨A₁, hPF_eq⟩
    rcases hπ2 with ⟨C₀, hmul_eq⟩
    rw [hPF_eq] at hmul_eq
    have hcancel : A₁ * MvPolynomial.aeval ![F₁, F₂] Q' = π * C₀ :=
      mul_left_cancel₀ hπ_irr.ne_zero (by linear_combination hmul_eq)
    have hπ_prod : π ∣ A₁ * MvPolynomial.aeval ![F₁, F₂] Q' := ⟨C₀, hcancel⟩
    have hπ_A₁ : π ∣ A₁ := (hπ_irr.prime.dvd_or_dvd hπ_prod).resolve_right hπ_nQ'
    rcases hπ_A₁ with ⟨A₂, rfl⟩
    have hπ_sq_PF : π * π ∣ MvPolynomial.aeval ![F₁, F₂] P := ⟨A₂, by linear_combination hPF_eq⟩
    exact hπ_irr.not_isUnit ((squarefree_aeval_of_irreducible hK hP_irr).1 π hπ_sq_PF)

/-- Remainder of `homEval f D A₂ B` modulo a linear fiber `A₂ - C α * B`:
`A₂ - C α * B ∣ homEval f D A₂ B - C (f.eval α) * B ^ D` whenever `f.natDegree ≤ D`. -/
theorem sub_C_mul_dvd_homEval_sub {R : Type*} [CommRing R]
    (f : Polynomial R) (D : ℕ) (hfD : f.natDegree ≤ D) (α : R)
    (A₂ B : MvPolynomial (Fin 2) R) :
    A₂ - MvPolynomial.C α * B ∣
      homEval f D A₂ B - MvPolynomial.C (f.eval α) * B ^ D := by
  have hev : f.eval α = ∑ i ∈ Finset.range (D + 1), f.coeff i * α ^ i :=
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hfD) α
  have hdiff : homEval f D A₂ B - MvPolynomial.C (f.eval α) * B ^ D =
      ∑ i ∈ Finset.range (D + 1),
        MvPolynomial.C (f.coeff i) * (A₂ ^ i - (MvPolynomial.C α * B) ^ i) * B ^ (D - i) := by
    dsimp only [homEval]
    rw [hev, map_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have hiD : i ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hBsplit : B ^ D = B ^ i * B ^ (D - i) := by
      rw [← pow_add, Nat.add_sub_of_le hiD]
    rw [map_mul, map_pow, mul_pow, hBsplit]
    ring
  rw [hdiff]
  apply Finset.dvd_sum
  intro i _
  exact dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right (sub_dvd_pow_sub_pow A₂ (MvPolynomial.C α * B) i) _) _

/-- **Source Polynomial-Automorphism (`Aut(𝔸²_K)`) Pre-Composition Invariance**:
applying any `K`-algebra automorphism `Θ ∈ Aut(K[x, y])` directly to `(F₁, F₂)` preserves
`IsPlanarKellerPair` in both directions. -/
theorem isPlanarKellerPair_algEquiv_iff {K : Type*} [Field K]
    (Θ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K)
    (F₁ F₂ : MvPolynomial (Fin 2) K) :
    IsPlanarKellerPair (Θ F₁) (Θ F₂) ↔ IsPlanarKellerPair F₁ F₂ := by
  have haev : ∀ (Ψ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K)
      (P : MvPolynomial (Fin 2) K),
      Ψ P = MvPolynomial.aeval ![Ψ (X 0), Ψ (X 1)] P := by
    intro Ψ P
    have heq : Ψ.toAlgHom = MvPolynomial.aeval ![Ψ (X 0), Ψ (X 1)] := by
      apply MvPolynomial.algHom_ext
      intro i; fin_cases i <;> simp
    exact AlgHom.congr_fun heq P
  have hfwd : ∀ (Ψ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K)
      (G₁ G₂ : MvPolynomial (Fin 2) K),
      IsPlanarKellerPair G₁ G₂ → IsPlanarKellerPair (Ψ G₁) (Ψ G₂) := by
    intro Ψ G₁ G₂ ⟨uG, huG⟩
    have hinv : MvPolynomial.aeval ![Ψ (X 0), Ψ (X 1)] (Ψ.symm (X 0)) = X 0 ∧
        MvPolynomial.aeval ![Ψ (X 0), Ψ (X 1)] (Ψ.symm (X 1)) = X 1 := by
      rw [← haev Ψ (Ψ.symm (X 0)), ← haev Ψ (Ψ.symm (X 1)),
        Ψ.apply_symm_apply, Ψ.apply_symm_apply]
      exact ⟨rfl, rfl⟩
    have hjb1 := jacobianBracket_aeval (Ψ (X 0)) (Ψ (X 1)) (Ψ.symm (X 0)) (Ψ.symm (X 1))
    rw [hinv.1, hinv.2] at hjb1
    have hjbX : jacobianBracket (X 0 : MvPolynomial (Fin 2) K) (X 1) = 1 := by
      unfold jacobianBracket; simp [pderiv_X]
    rw [hjbX] at hjb1
    have huΨ : IsUnit (jacobianBracket (Ψ (X 0)) (Ψ (X 1))) :=
      isUnit_iff_dvd_one.mpr ⟨MvPolynomial.aeval ![Ψ (X 0), Ψ (X 1)]
        (jacobianBracket (Ψ.symm (X 0)) (Ψ.symm (X 1))), by linear_combination hjb1⟩
    rw [MvPolynomial.isUnit_iff_eq_C_of_isReduced] at huΨ
    rcases huΨ with ⟨c, hc_u, hc_eq⟩
    refine ⟨uG * hc_u.unit, ?_⟩
    rw [haev Ψ G₁, haev Ψ G₂, jacobianBracket_aeval, ← haev Ψ (jacobianBracket G₁ G₂),
      huG, hc_eq]
    have hCu : Ψ (MvPolynomial.C (uG : K)) = MvPolynomial.C (uG : K) := by
      rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
    rw [hCu, ← map_mul]
    rfl
  refine ⟨fun h => ?_, hfwd Θ F₁ F₂⟩
  have h' := hfwd Θ.symm (Θ F₁) (Θ F₂) h
  rwa [Θ.symm_apply_apply, Θ.symm_apply_apply] at h'

/-- Rational pullback identity `T(φ(γ), φ(w)) = (R₁(F₁, F₂)/M(F₁, F₂), R₂(F₁, F₂)/M(F₁, F₂))`
for any two-sided Cremona composition `F = Ψ ∘ T ∘ φ`. -/
theorem cremona_sweep_pullback_eq_div {L : Type*} [Field L] [CharZero L]
    {p q u v : Polynomial L}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0)
    (φ Ψ : FractionRing (MvPolynomial (Fin 2) L) ≃ₐ[L] FractionRing (MvPolynomial (Fin 2) L))
    {R₁ R₂ M F₁ F₂ : MvPolynomial (Fin 2) L}
    (hΨ0 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
        (X 0)) = algebraMap _ _ R₁ / algebraMap _ _ M)
    (hΨ1 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
        (X 1)) = algebraMap _ _ R₂ / algebraMap _ _ M)
    (hF₁ : φ (sweepFieldEmbedding hwr hpar hu
        (Ψ (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 0)))) =
      algebraMap _ _ F₁)
    (hF₂ : φ (sweepFieldEmbedding hwr hpar hu
        (Ψ (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 1)))) =
      algebraMap _ _ F₂) :
    let am := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
    let w := φ (am (X 1))
    let γ := φ (am (X 0))
    Polynomial.aeval w p + γ * Polynomial.aeval w u =
      am (MvPolynomial.aeval ![F₁, F₂] R₁) / am (MvPolynomial.aeval ![F₁, F₂] M) ∧
    Polynomial.aeval w q + γ * Polynomial.aeval w v =
      am (MvPolynomial.aeval ![F₁, F₂] R₂) / am (MvPolynomial.aeval ![F₁, F₂] M) := by
  intro am w γ
  set emb := sweepFieldEmbedding hwr hpar hu
  have haeval : ∀ Q : MvPolynomial (Fin 2) L,
      φ (emb (Ψ (am Q))) = am (MvPolynomial.aeval ![F₁, F₂] Q) := by
    intro Q
    have hcomp : ((φ.toAlgHom.comp emb).comp Ψ.toAlgHom).comp
        (IsScalarTower.toAlgHom L (MvPolynomial (Fin 2) L)
          (FractionRing (MvPolynomial (Fin 2) L))) =
        (IsScalarTower.toAlgHom L (MvPolynomial (Fin 2) L)
          (FractionRing (MvPolynomial (Fin 2) L))).comp (MvPolynomial.aeval ![F₁, F₂]) := by
      apply MvPolynomial.algHom_ext
      intro i; fin_cases i
      · simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', MvPolynomial.aeval_X]
        exact hF₁
      · simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', MvPolynomial.aeval_X]
        exact hF₂
    exact AlgHom.congr_fun hcomp Q
  have haev_w : ∀ A : Polynomial L,
      φ (am (Polynomial.aeval (X (1 : Fin 2)) A)) = Polynomial.aeval w A := by
    intro A
    let f : MvPolynomial (Fin 2) L →ₐ[L] FractionRing (MvPolynomial (Fin 2) L) :=
      φ.toAlgHom.comp (IsScalarTower.toAlgHom L (MvPolynomial (Fin 2) L)
        (FractionRing (MvPolynomial (Fin 2) L)))
    exact (Polynomial.aeval_algHom_apply f (X 1) A).symm
  have h0 : φ (emb (am (X 0))) =
      am (MvPolynomial.aeval ![F₁, F₂] R₁) / am (MvPolynomial.aeval ![F₁, F₂] M) := by
    have h1 := congrArg (fun z => φ (emb (Ψ z))) hΨ0
    rw [Ψ.apply_symm_apply, map_div₀, map_div₀, map_div₀, haeval R₁, haeval M] at h1
    exact h1
  have h1 : φ (emb (am (X 1))) =
      am (MvPolynomial.aeval ![F₁, F₂] R₂) / am (MvPolynomial.aeval ![F₁, F₂] M) := by
    have h2 := congrArg (fun z => φ (emb (Ψ z))) hΨ1
    rw [Ψ.apply_symm_apply, map_div₀, map_div₀, map_div₀, haeval R₂, haeval M] at h2
    exact h2
  rw [sweepFieldEmbedding_algebraMap, MvPolynomial.aeval_X, Matrix.cons_val_zero,
    sweepT₁, map_add, map_mul, map_add, map_mul, haev_w p, haev_w u] at h0
  rw [sweepFieldEmbedding_algebraMap, MvPolynomial.aeval_X, Matrix.cons_val_one,
    Matrix.cons_val_zero, sweepT₂, map_add, map_mul, map_add, map_mul, haev_w q, haev_w v] at h1
  exact ⟨h0, h1⟩

/-! ### Section 2: Master Uncontracted-Inflection-Fiber Arbitrary-Post-Cremona Theorem -/

private lemma homEval_sweep_coord_div {L : Type*} [Field L]
    (f g : Polynomial L) (D : ℕ) (hfD : f.natDegree ≤ D) (hgD : g.natDegree ≤ D)
    {A₁ A₂ B : MvPolynomial (Fin 2) L} (hB : B ≠ 0) :
    let am := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
    am (B * homEval f D A₂ B + A₁ * homEval g D A₂ B) / am (B ^ (D + 1)) =
      Polynomial.aeval (am A₂ / am B) f + (am A₁ / am B) * Polynomial.aeval (am A₂ / am B) g := by
  intro am
  have hinj : Function.Injective am := IsFractionRing.injective _ _
  have hB_am : am B ≠ 0 := fun h0 => hB (hinj (h0.trans (map_zero am).symm))
  have hBD_am : am (B ^ D) ≠ 0 := by rw [map_pow]; exact pow_ne_zero D hB_am
  have hBD1_am : am (B ^ (D + 1)) ≠ 0 := by rw [map_pow]; exact pow_ne_zero (D + 1) hB_am
  have hf := algebraMap_homEval_div f D hfD hB (p := A₂)
  have hg := algebraMap_homEval_div g D hgD hB (p := A₂)
  dsimp only at hf hg
  rw [← hf, ← hg]
  change am (B * homEval f D A₂ B + A₁ * homEval g D A₂ B) / am (B ^ (D + 1)) =
    am (homEval f D A₂ B) / am (B ^ D) + (am A₁ / am B) * (am (homEval g D A₂ B) / am (B ^ D))
  rw [div_eq_iff hBD1_am]
  have hsplit : am (B ^ (D + 1)) = am B * am (B ^ D) := by rw [pow_succ', map_mul]
  rw [hsplit, add_mul]
  have h1 : am (homEval f D A₂ B) / am (B ^ D) * (am B * am (B ^ D)) =
      am B * (am (homEval f D A₂ B) / am (B ^ D) * am (B ^ D)) := by ring
  have h2 : am A₁ / am B * (am (homEval g D A₂ B) / am (B ^ D)) * (am B * am (B ^ D)) =
      (am A₁ / am B * am B) * (am (homEval g D A₂ B) / am (B ^ D) * am (B ^ D)) := by ring
  rw [h1, h2, div_mul_cancel₀ _ hBD_am, div_mul_cancel₀ _ hB_am, div_mul_cancel₀ _ hBD_am]
  simp only [map_add, map_mul]

private lemma dvd_numJac_of_dvd_homEval_sweep_coords {L : Type*} [Field L]
    {p q u v : Polynomial L} {D : ℕ}
    (hpD : p.natDegree ≤ D) (hqD : q.natDegree ≤ D)
    (huD : u.natDegree ≤ D) (hvD : v.natDegree ≤ D)
    {α c₁ c₂ : L}
    (huv : u.eval α ≠ 0 ∨ v.eval α ≠ 0)
    {B A₁ A₂ π : MvPolynomial (Fin 2) L}
    (hπ_irr : Irreducible π)
    (hπ_fiber : π ∣ A₂ - MvPolynomial.C α * B)
    (hπ_nB : ¬ (π ∣ B))
    (hπ_S₁ : π ∣ (B * homEval p D A₂ B + A₁ * homEval u D A₂ B) -
      MvPolynomial.C c₁ * B ^ (D + 1))
    (hπ_S₂ : π ∣ (B * homEval q D A₂ B + A₁ * homEval v D A₂ B) -
      MvPolynomial.C c₂ * B ^ (D + 1)) :
    π ∣ numJac B A₁ A₂ := by
  have hπ_p := dvd_trans hπ_fiber (sub_C_mul_dvd_homEval_sub p D hpD α A₂ B)
  have hπ_q := dvd_trans hπ_fiber (sub_C_mul_dvd_homEval_sub q D hqD α A₂ B)
  have hπ_u := dvd_trans hπ_fiber (sub_C_mul_dvd_homEval_sub u D huD α A₂ B)
  have hπ_v := dvd_trans hπ_fiber (sub_C_mul_dvd_homEval_sub v D hvD α A₂ B)
  have hπ_nBD : ¬ (π ∣ B ^ D) :=
    fun hpow => hπ_nB (hπ_irr.prime.dvd_of_dvd_pow hpow)
  have hπ_lin₁ : π ∣ MvPolynomial.C (u.eval α) * A₁ + MvPolynomial.C (p.eval α - c₁) * B := by
    have hid₁ : B ^ D * (MvPolynomial.C (u.eval α) * A₁ + MvPolynomial.C (p.eval α - c₁) * B) =
        ((B * homEval p D A₂ B + A₁ * homEval u D A₂ B) - MvPolynomial.C c₁ * B ^ (D + 1)) -
          B * (homEval p D A₂ B - MvPolynomial.C (p.eval α) * B ^ D) -
          A₁ * (homEval u D A₂ B - MvPolynomial.C (u.eval α) * B ^ D) := by
      rw [pow_succ B D, map_sub]
      ring
    have hdvd_prod : π ∣
        B ^ D * (MvPolynomial.C (u.eval α) * A₁ + MvPolynomial.C (p.eval α - c₁) * B) := by
      rw [hid₁]
      exact dvd_sub (dvd_sub hπ_S₁ (dvd_mul_of_dvd_right hπ_p B))
        (dvd_mul_of_dvd_right hπ_u A₁)
    exact (hπ_irr.prime.dvd_or_dvd hdvd_prod).resolve_left hπ_nBD
  have hπ_lin₂ : π ∣ MvPolynomial.C (v.eval α) * A₁ + MvPolynomial.C (q.eval α - c₂) * B := by
    have hid₂ : B ^ D * (MvPolynomial.C (v.eval α) * A₁ + MvPolynomial.C (q.eval α - c₂) * B) =
        ((B * homEval q D A₂ B + A₁ * homEval v D A₂ B) - MvPolynomial.C c₂ * B ^ (D + 1)) -
          B * (homEval q D A₂ B - MvPolynomial.C (q.eval α) * B ^ D) -
          A₁ * (homEval v D A₂ B - MvPolynomial.C (v.eval α) * B ^ D) := by
      rw [pow_succ B D, map_sub]
      ring
    have hdvd_prod : π ∣
        B ^ D * (MvPolynomial.C (v.eval α) * A₁ + MvPolynomial.C (q.eval α - c₂) * B) := by
      rw [hid₂]
      exact dvd_sub (dvd_sub hπ_S₂ (dvd_mul_of_dvd_right hπ_q B))
        (dvd_mul_of_dvd_right hπ_v A₁)
    exact (hπ_irr.prime.dvd_or_dvd hdvd_prod).resolve_left hπ_nBD
  have hex_γ₀ : ∃ γ₀ : L, π ∣ A₁ - MvPolynomial.C γ₀ * B := by
    rcases huv with huα | hvα
    · refine ⟨(c₁ - p.eval α) / u.eval α, ?_⟩
      have hrew : A₁ - MvPolynomial.C ((c₁ - p.eval α) / u.eval α) * B =
          MvPolynomial.C (u.eval α)⁻¹ *
            (MvPolynomial.C (u.eval α) * A₁ + MvPolynomial.C (p.eval α - c₁) * B) := by
        rw [div_eq_inv_mul, mul_add, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul,
          inv_mul_cancel₀ huα, map_one, one_mul]
        have hc_neg : (u.eval α)⁻¹ * (c₁ - p.eval α) = -((u.eval α)⁻¹ * (p.eval α - c₁)) := by
          ring
        rw [hc_neg, map_neg]; ring
      rw [hrew]; exact dvd_mul_of_dvd_right hπ_lin₁ _
    · refine ⟨(c₂ - q.eval α) / v.eval α, ?_⟩
      have hrew : A₁ - MvPolynomial.C ((c₂ - q.eval α) / v.eval α) * B =
          MvPolynomial.C (v.eval α)⁻¹ *
            (MvPolynomial.C (v.eval α) * A₁ + MvPolynomial.C (q.eval α - c₂) * B) := by
        rw [div_eq_inv_mul, mul_add, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul,
          inv_mul_cancel₀ hvα, map_one, one_mul]
        have hc_neg : (v.eval α)⁻¹ * (c₂ - q.eval α) = -((v.eval α)⁻¹ * (q.eval α - c₂)) := by
          ring
        rw [hc_neg, map_neg]; ring
      rw [hrew]; exact dvd_mul_of_dvd_right hπ_lin₂ _
  rcases hex_γ₀ with ⟨γ₀, hπ_A₁⟩
  have hJ_shift : numJac B (A₁ - MvPolynomial.C γ₀ * B) (A₂ - MvPolynomial.C α * B) =
      numJac B A₁ A₂ := by
    unfold numJac jacobianBracket
    simp only [map_sub, Derivation.leibniz, pderiv_C, smul_eq_mul]
    ring
  have hπ_jb : π ∣ jacobianBracket (A₁ - MvPolynomial.C γ₀ * B) (A₂ - MvPolynomial.C α * B) := by
    have h := pow_add_pred_dvd_jacobianBracket (le_refl 1) (le_refl 1)
      (by simpa only [pow_one] using hπ_A₁) (by simpa only [pow_one] using hπ_fiber)
    simpa using h
  rw [← hJ_shift]
  unfold numJac
  exact dvd_sub
    (dvd_sub (dvd_mul_of_dvd_right hπ_jb B) (dvd_mul_of_dvd_left hπ_A₁ _))
    (dvd_mul_of_dvd_left hπ_fiber _)

/-- **Master Uncontracted-Inflection-Fiber Arbitrary-Post-Cremona Theorem**:
over `[Field L] [CharZero L] [IsAlgClosed L]`, let `(p(w), q(w))` be a non-collinear curve
(`p' q'' ≠ q' p''`) with tangent-parallel velocity `(u, v)` (`p' v = q' u`, `u ≠ 0`), and let
`φ ∈ Cr₂(L)` satisfy `φ(X 0) = A₁ / B`, `φ(X 1) = A₂ / B` (`B ≠ 0`). If at an immersed root
`α ∈ L` of `p' q'' - q' p''` (`p'(α) ≠ 0 ∨ q'(α) ≠ 0`, `u(α) ≠ 0 ∨ v(α) ≠ 0`), the fiber polynomial
`A₂ - C α * B` admits an irreducible divisor `π ∈ L[x, y]` satisfying `¬ (π ∣ B)` and
`¬ (π ∣ numJac B A₁ A₂)`, then for **100% of arbitrary-depth post-Cremona transformations
`Ψ ∈ Cr₂(L)` (with zero hypotheses on `Ψ`)**, `¬ IsPlanarKellerPair F₁ F₂`. -/
theorem not_isPlanarKellerPair_of_uncontracted_inflection_fiber_arbitrary_postCremona
    {L : Type*} [Field L] [CharZero L] [IsAlgClosed L]
    {p q u v : Polynomial L}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0)
    (α : L)
    (himm : p.derivative.eval α ≠ 0 ∨ q.derivative.eval α ≠ 0)
    (huv : u.eval α ≠ 0 ∨ v.eval α ≠ 0)
    (hW : (p.derivative * q.derivative.derivative - q.derivative * p.derivative.derivative).eval
        α = 0)
    (φ Ψ : FractionRing (MvPolynomial (Fin 2) L) ≃ₐ[L] FractionRing (MvPolynomial (Fin 2) L))
    {B A₁ A₂ π F₁ F₂ : MvPolynomial (Fin 2) L}
    (hB : B ≠ 0)
    (hφ0 : φ (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 0)) =
      algebraMap _ _ A₁ / algebraMap _ _ B)
    (hφ1 : φ (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 1)) =
      algebraMap _ _ A₂ / algebraMap _ _ B)
    (hπ_irr : Irreducible π)
    (hπ_fiber : π ∣ A₂ - MvPolynomial.C α * B)
    (hπ_nB : ¬ (π ∣ B))
    (hπ_nJ : ¬ (π ∣ numJac B A₁ A₂))
    (hF₁ : φ (sweepFieldEmbedding hwr hpar hu
        (Ψ (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 0)))) =
      algebraMap _ _ F₁)
    (hF₂ : φ (sweepFieldEmbedding hwr hpar hu
        (Ψ (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 1)))) =
      algebraMap _ _ F₂) :
    ¬ IsPlanarKellerPair F₁ F₂ := by
  intro hK
  let am := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
  have hinj : Function.Injective am := IsFractionRing.injective _ _
  -- Step (A): Extract primitive inverse triple (M, R₁, R₂) for Ψ.symm with zero hypotheses on Ψ.
  obtain ⟨M, R₁, R₂, hM, hprim, hΨ0, hΨ1⟩ := exists_primTriple_cremona_inv Ψ
  -- Step (B): Lowest terms φ(X 1) = p_w / q_w and π ∣ (p_w - C α * q_w).
  obtain ⟨p_w, q_w, hq_w, hrel_w, hw_eq⟩ := exists_relPrime_div_rep (φ (am (X 1)))
  have hB_am : am B ≠ 0 := fun h0 => hB (hinj (h0.trans (map_zero am).symm))
  have hqw_am : am q_w ≠ 0 := fun h0 => hq_w (hinj (h0.trans (map_zero am).symm))
  have hA₂_qw : A₂ * q_w = p_w * B :=
    hinj (by
      rw [map_mul, map_mul]
      exact (div_eq_div_iff hB_am hqw_am).mp (hφ1.symm.trans hw_eq))
  have hfiber_rel : (A₂ - MvPolynomial.C α * B) * q_w = B * (p_w - MvPolynomial.C α * q_w) := by
    linear_combination hA₂_qw
  have hπ_Bpw : π ∣ B * (p_w - MvPolynomial.C α * q_w) :=
    hfiber_rel ▸ dvd_mul_of_dvd_left hπ_fiber q_w
  have hπ_pw : π ∣ p_w - MvPolynomial.C α * q_w :=
    (hπ_irr.prime.dvd_or_dvd hπ_Bpw).resolve_left hπ_nB
  -- Step (C): Inflection contact divisibility + Keller unramifiedness give irreducible P with
  -- P^2 ∣ L_α and π ∣ P(F₁, F₂).
  have hW_dvd : (Polynomial.X - Polynomial.C α) ^ 1 ∣
      (p.derivative * q.derivative.derivative - q.derivative * p.derivative.derivative) := by
    rw [pow_one]; exact Polynomial.dvd_iff_isRoot.mpr hW
  have hΔ_pow := immersed_wronskian_pow_dvd_tangentLine_aeval hwr hpar hu α 1
    himm hW_dvd φ Ψ hM hΨ0 hΨ1 hF₁ hF₂ hK hq_w hrel_w hw_eq
  set a₀ : L := p.eval α * q.derivative.eval α - q.eval α * p.derivative.eval α
  set a₁ : L := -q.derivative.eval α
  set a₂ : L := p.derivative.eval α
  set L_α : MvPolynomial (Fin 2) L :=
    MvPolynomial.C a₀ * M + MvPolynomial.C a₁ * R₁ + MvPolynomial.C a₂ * R₂
  have hL_eq : MvPolynomial.C (p.eval α * q.derivative.eval α - q.eval α * p.derivative.eval α) * M -
      MvPolynomial.C (q.derivative.eval α) * R₁ +
      MvPolynomial.C (p.derivative.eval α) * R₂ = L_α := by
    dsimp only [L_α, a₀, a₁, a₂]; simp only [map_neg]; ring
  rw [hL_eq] at hΔ_pow
  have ha_nz : a₀ ≠ 0 ∨ a₁ ≠ 0 ∨ a₂ ≠ 0 := by
    rcases himm with hp' | hq'
    · exact Or.inr (Or.inr hp')
    · exact Or.inr (Or.inl (neg_ne_zero.mpr hq'))
  have hL_ne : L_α ≠ 0 := cremona_linear_comb_ne_zero Ψ hM ha_nz hΨ0 hΨ1
  have hπ2_L : π ^ 2 ∣ MvPolynomial.aeval ![F₁, F₂] L_α :=
    dvd_trans (pow_dvd_pow_of_dvd hπ_pw 2) hΔ_pow
  obtain ⟨P, hP_irr, hP2_L, hπP⟩ :=
    exists_irreducible_sq_dvd_and_dvd_aeval_of_sq_dvd_aeval hK hL_ne hπ_irr hπ2_L
  -- Step (D): Homogenize T(φ(γ), φ(w)) over B^(D + 1).
  set D : ℕ := max (max p.natDegree q.natDegree) (max u.natDegree v.natDegree)
  have hpD : p.natDegree ≤ D := le_trans (le_max_left _ _) (le_max_left _ _)
  have hqD : q.natDegree ≤ D := le_trans (le_max_right _ _) (le_max_left _ _)
  have huD : u.natDegree ≤ D := le_trans (le_max_left _ _) (le_max_right _ _)
  have hvD : v.natDegree ≤ D := le_trans (le_max_right _ _) (le_max_right _ _)
  set S₁ : MvPolynomial (Fin 2) L := B * homEval p D A₂ B + A₁ * homEval u D A₂ B
  set S₂ : MvPolynomial (Fin 2) L := B * homEval q D A₂ B + A₁ * homEval v D A₂ B
  obtain ⟨hT₁_rat, hT₂_rat⟩ := cremona_sweep_pullback_eq_div hwr hpar hu φ Ψ hΨ0 hΨ1 hF₁ hF₂
  have hMF_ne : MvPolynomial.aeval ![F₁, F₂] M ≠ 0 := fun h0 =>
    hM (aeval_injective_of_isPlanarKellerPair hK (h0.trans (map_zero _).symm))
  have hMF_am : am (MvPolynomial.aeval ![F₁, F₂] M) ≠ 0 :=
    fun h0 => hMF_ne (hinj (h0.trans (map_zero am).symm))
  have hBD1_am : am (B ^ (D + 1)) ≠ 0 := by rw [map_pow]; exact pow_ne_zero (D + 1) hB_am
  have hS₁_div : am S₁ / am (B ^ (D + 1)) =
      Polynomial.aeval (am A₂ / am B) p + (am A₁ / am B) * Polynomial.aeval (am A₂ / am B) u :=
    homEval_sweep_coord_div p u D hpD huD hB
  have hS₂_div : am S₂ / am (B ^ (D + 1)) =
      Polynomial.aeval (am A₂ / am B) q + (am A₁ / am B) * Polynomial.aeval (am A₂ / am B) v :=
    homEval_sweep_coord_div q v D hqD hvD hB
  dsimp only [am] at hBD1_am hMF_am hS₁_div hS₂_div
  rw [hφ0, hφ1, ← hS₁_div] at hT₁_rat
  rw [hφ0, hφ1, ← hS₂_div] at hT₂_rat
  have hMS₁ : MvPolynomial.aeval ![F₁, F₂] M * S₁ =
      B ^ (D + 1) * MvPolynomial.aeval ![F₁, F₂] R₁ :=
    hinj (by
      have hcross := (div_eq_div_iff hBD1_am hMF_am).mp hT₁_rat
      dsimp only [am] at hcross ⊢
      simp only [map_mul]
      linear_combination hcross)
  have hMS₂ : MvPolynomial.aeval ![F₁, F₂] M * S₂ =
      B ^ (D + 1) * MvPolynomial.aeval ![F₁, F₂] R₂ :=
    hinj (by
      have hcross := (div_eq_div_iff hBD1_am hMF_am).mp hT₂_rat
      dsimp only [am] at hcross ⊢
      simp only [map_mul]
      linear_combination hcross)
  -- Step (E): ¬ (π ∣ M(F₁, F₂)) and ¬ (P ∣ M).
  have hπ_nBD1 : ¬ (π ∣ B ^ (D + 1)) :=
    fun hpow => hπ_nB (hπ_irr.prime.dvd_of_dvd_pow hpow)
  have hπ_nMF : ¬ (π ∣ MvPolynomial.aeval ![F₁, F₂] M) := by
    intro hπMF
    have hd1 : π ∣ B ^ (D + 1) * MvPolynomial.aeval ![F₁, F₂] R₁ := by
      rw [← hMS₁]; exact dvd_mul_of_dvd_left hπMF S₁
    have hd2 : π ∣ B ^ (D + 1) * MvPolynomial.aeval ![F₁, F₂] R₂ := by
      rw [← hMS₂]; exact dvd_mul_of_dvd_left hπMF S₂
    have hπR₁ : π ∣ MvPolynomial.aeval ![F₁, F₂] R₁ :=
      (hπ_irr.prime.dvd_or_dvd hd1).resolve_left hπ_nBD1
    have hπR₂ : π ∣ MvPolynomial.aeval ![F₁, F₂] R₂ :=
      (hπ_irr.prime.dvd_or_dvd hd2).resolve_left hπ_nBD1
    exact not_common_dvd_cremona_inverse_pullback_of_isPlanarKellerPair
      hM hprim hK hπ_irr ⟨hπMF, hπR₁, hπR₂⟩
  have hPnM : ¬ (P ∣ M) :=
    fun hPM => hπ_nMF (dvd_trans hπP (map_dvd (MvPolynomial.aeval ![F₁, F₂]) hPM))
  have hP_nprim : ¬ (P ∣ M ∧ P ∣ R₁ ∧ P ∣ R₂) := fun ⟨h1, _, _⟩ => hPnM h1
  -- Step (F): Finite contraction of P gives c₁, c₂ ∈ L with π ∣ (S_i - C c_i * B^(D + 1)).
  have hP2_J : P ^ 2 ∣ numJac M R₁ R₂ :=
    (cremona_pow_dvd_numJac_and_contraction_of_pow_dvd_linear_comb Ψ hM hP_irr hP_nprim
      hΨ0 hΨ1 ha_nz (le_refl 2) hP2_L).1
  have hPJ : P ∣ numJac M R₁ R₂ := dvd_trans (dvd_pow_self P (by norm_num)) hP2_J
  obtain ⟨c₁, c₂, hPc₁, hPc₂⟩ :=
    cremona_finite_contraction_of_irreducible_dvd_numJac Ψ hP_irr hPJ hPnM hΨ0 hΨ1
  have hπ_Rc₁ : π ∣ MvPolynomial.aeval ![F₁, F₂] R₁ -
      MvPolynomial.C c₁ * MvPolynomial.aeval ![F₁, F₂] M := by
    have hm := dvd_trans hπP (map_dvd (MvPolynomial.aeval ![F₁, F₂]) hPc₁)
    simpa only [map_sub, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq] using hm
  have hπ_Rc₂ : π ∣ MvPolynomial.aeval ![F₁, F₂] R₂ -
      MvPolynomial.C c₂ * MvPolynomial.aeval ![F₁, F₂] M := by
    have hm := dvd_trans hπP (map_dvd (MvPolynomial.aeval ![F₁, F₂]) hPc₂)
    simpa only [map_sub, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq] using hm
  have hπ_S₁ : π ∣ S₁ - MvPolynomial.C c₁ * B ^ (D + 1) := by
    have hrel1 : MvPolynomial.aeval ![F₁, F₂] M * (S₁ - MvPolynomial.C c₁ * B ^ (D + 1)) =
        B ^ (D + 1) * (MvPolynomial.aeval ![F₁, F₂] R₁ -
          MvPolynomial.C c₁ * MvPolynomial.aeval ![F₁, F₂] M) := by
      linear_combination hMS₁
    have hd1 : π ∣ MvPolynomial.aeval ![F₁, F₂] M * (S₁ - MvPolynomial.C c₁ * B ^ (D + 1)) := by
      rw [hrel1]; exact dvd_mul_of_dvd_right hπ_Rc₁ _
    exact (hπ_irr.prime.dvd_or_dvd hd1).resolve_left hπ_nMF
  have hπ_S₂ : π ∣ S₂ - MvPolynomial.C c₂ * B ^ (D + 1) := by
    have hrel2 : MvPolynomial.aeval ![F₁, F₂] M * (S₂ - MvPolynomial.C c₂ * B ^ (D + 1)) =
        B ^ (D + 1) * (MvPolynomial.aeval ![F₁, F₂] R₂ -
          MvPolynomial.C c₂ * MvPolynomial.aeval ![F₁, F₂] M) := by
      linear_combination hMS₂
    have hd2 : π ∣ MvPolynomial.aeval ![F₁, F₂] M * (S₂ - MvPolynomial.C c₂ * B ^ (D + 1)) := by
      rw [hrel2]; exact dvd_mul_of_dvd_right hπ_Rc₂ _
    exact (hπ_irr.prime.dvd_or_dvd hd2).resolve_left hπ_nMF
  -- Step (G): Conclude π ∣ numJac B A₁ A₂, contradiction.
  exact hπ_nJ (dvd_numJac_of_dvd_homEval_sweep_coords hpD hqD huD hvD huv hπ_irr hπ_fiber hπ_nB
    hπ_S₁ hπ_S₂)

/-! ### Section 3: Bounded-Support Pre-Cremona × 100% Arbitrary-Depth Post-Cremona Exclusion -/

private lemma eval_ne_zero_or_ne_zero_of_isRelPrime
    {K L : Type*} [Field K] [Field L] (iKL : K →+* L)
    {f g : Polynomial K} (hrel : IsRelPrime f g) (α : L) :
    (f.map iKL).eval α ≠ 0 ∨ (g.map iKL).eval α ≠ 0 := by
  classical
  have hd_u : IsUnit (EuclideanDomain.gcd f g) :=
    hrel (EuclideanDomain.gcd_dvd_left f g) (EuclideanDomain.gcd_dvd_right f g)
  obtain ⟨u_g, hu_g⟩ := isUnit_iff_exists_inv'.mp hd_u
  have hbez : (u_g * EuclideanDomain.gcdA f g) * f +
      (u_g * EuclideanDomain.gcdB f g) * g = 1 := by
    have hab := EuclideanDomain.gcd_eq_gcd_ab f g
    linear_combination hu_g - u_g * hab
  by_contra hboth
  have hf0 : (f.map iKL).eval α = 0 := not_ne_iff.mp (fun h => hboth (Or.inl h))
  have hg0 : (g.map iKL).eval α = 0 := not_ne_iff.mp (fun h => hboth (Or.inr h))
  have hm := congrArg (fun P => Polynomial.eval α (Polynomial.map iKL P)) hbez
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one] at hm
  rw [hf0, hg0, mul_zero, mul_zero, add_zero] at hm
  exact zero_ne_one hm

private lemma w_not_eq_algebraMap_post {L : Type*} [Field L]
    (φ : FractionRing (MvPolynomial (Fin 2) L) ≃ₐ[L] FractionRing (MvPolynomial (Fin 2) L))
    (c₀ : L) :
    φ (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 1)) ≠
      algebraMap L (FractionRing (MvPolynomial (Fin 2) L)) c₀ := by
  intro heq
  let am := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
  have hinj : Function.Injective am := IsFractionRing.injective _ _
  have hamC : am (MvPolynomial.C c₀) = algebraMap L (FractionRing (MvPolynomial (Fin 2) L)) c₀ :=
    (IsScalarTower.algebraMap_apply L (MvPolynomial (Fin 2) L)
      (FractionRing (MvPolynomial (Fin 2) L)) c₀).symm
  have hφC : φ (am (MvPolynomial.C c₀)) = algebraMap L _ c₀ := by
    rw [hamC, AlgEquiv.commutes]
  have hX : (X 1 : MvPolynomial (Fin 2) L) = MvPolynomial.C c₀ :=
    hinj (φ.injective (heq.trans hφC.symm))
  have h0 := congrArg (MvPolynomial.eval ![(0 : L), 0]) hX
  have h1 := congrArg (MvPolynomial.eval ![(0 : L), 1]) hX
  simp at h0 h1
  exact zero_ne_one (h0.trans h1.symm)

private lemma direct_twoSided_cremona_baseChange
    {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
    (iKL : K →+* L)
    {p q u v : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0)
    (φ Ψ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    {B A₁ A₂ F₁ F₂ : MvPolynomial (Fin 2) K}
    (hφ0 : φ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)) =
      algebraMap _ _ A₁ / algebraMap _ _ B)
    (hφ1 : φ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1)) =
      algebraMap _ _ A₂ / algebraMap _ _ B)
    (hF₁ : φ (sweepFieldEmbedding hwr hpar hu
        (Ψ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)))) =
      algebraMap _ _ F₁)
    (hF₂ : φ (sweepFieldEmbedding hwr hpar hu
        (Ψ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1)))) =
      algebraMap _ _ F₂)
    (hK : IsPlanarKellerPair F₁ F₂) :
    let pL := p.map iKL
    let qL := q.map iKL
    let uL := u.map iKL
    let vL := v.map iKL
    let φL := baseChangeCremona iKL φ
    let ΨL := baseChangeCremona iKL Ψ
    let amL := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
    ∃ (hwrL : pL.derivative * qL.derivative.derivative ≠ qL.derivative * pL.derivative.derivative)
      (hparL : pL.derivative * vL = qL.derivative * uL)
      (huL : uL ≠ 0),
      φL (amL (X 0)) = amL (MvPolynomial.map iKL A₁) / amL (MvPolynomial.map iKL B) ∧
      φL (amL (X 1)) = amL (MvPolynomial.map iKL A₂) / amL (MvPolynomial.map iKL B) ∧
      φL (sweepFieldEmbedding hwrL hparL huL (ΨL (amL (X 0)))) =
        amL (MvPolynomial.map iKL F₁) ∧
      φL (sweepFieldEmbedding hwrL hparL huL (ΨL (amL (X 1)))) =
        amL (MvPolynomial.map iKL F₂) ∧
      IsPlanarKellerPair (MvPolynomial.map iKL F₁) (MvPolynomial.map iKL F₂) := by
  intro pL qL uL vL φL ΨL amL
  let amK := algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
  have hwrL : pL.derivative * qL.derivative.derivative ≠
      qL.derivative * pL.derivative.derivative := by
    intro heq
    apply hwr
    apply Polynomial.map_injective iKL iKL.injective
    simpa only [pL, qL, Polynomial.map_mul, Polynomial.derivative_map] using heq
  have hparL : pL.derivative * vL = qL.derivative * uL := by
    have hm := congrArg (Polynomial.map iKL) hpar
    simpa only [pL, qL, uL, vL, Polynomial.map_mul, Polynomial.derivative_map] using hm
  have huL : uL ≠ 0 := fun h0 =>
    hu (Polynomial.map_injective iKL iKL.injective (h0.trans (Polynomial.map_zero iKL).symm))
  have hφL_coord : ∀ (j : Fin 2) (A : MvPolynomial (Fin 2) K),
      φ (amK (X j)) = amK A / amK B →
      φL (amL (X j)) = amL (MvPolynomial.map iKL A) / amL (MvPolynomial.map iKL B) := by
    intro j A hcoord
    have hX : amL (X j) = baseChangeFracHom iKL (amK (X j)) := by
      rw [baseChangeFracHom_algebraMap, MvPolynomial.map_X]
    rw [hX, show φL (baseChangeFracHom iKL _) = baseChangeFracHom iKL (φ _) from
        baseChangeCremona_fracHom iKL φ _,
      hcoord, map_div₀, baseChangeFracHom_algebraMap, baseChangeFracHom_algebraMap]
  have hsweep_comm : ∀ z : FractionRing (MvPolynomial (Fin 2) K),
      sweepFieldEmbedding hwrL hparL huL (baseChangeFracHom iKL z) =
        baseChangeFracHom iKL (sweepFieldEmbedding hwr hpar hu z) := by
    have heq : (sweepFieldEmbedding hwrL hparL huL).toRingHom.comp
          (baseChangeFracHom iKL) =
        (baseChangeFracHom iKL).comp (sweepFieldEmbedding hwr hpar hu).toRingHom := by
      apply IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial (Fin 2) K))
      apply MvPolynomial.ringHom_ext
      · intro c
        change sweepFieldEmbedding hwrL hparL huL (baseChangeFracHom iKL (amK (MvPolynomial.C c))) =
          baseChangeFracHom iKL (sweepFieldEmbedding hwr hpar hu (amK (MvPolynomial.C c)))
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
            map_add, map_mul, MvPolynomial.map_X, map_aeval_X_poly_ringHom]; rfl
        · simp only [MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero, sweepT₂,
            map_add, map_mul, MvPolynomial.map_X, map_aeval_X_poly_ringHom]; rfl
    exact fun z => congrArg (fun ψ => ψ z) heq
  have hFL : ∀ (j : Fin 2) (F : MvPolynomial (Fin 2) K),
      φ (sweepFieldEmbedding hwr hpar hu (Ψ (amK (X j)))) = amK F →
      φL (sweepFieldEmbedding hwrL hparL huL (ΨL (amL (X j)))) = amL (MvPolynomial.map iKL F) := by
    intro j F hF
    have hX : amL (X j) = baseChangeFracHom iKL (amK (X j)) := by
      rw [baseChangeFracHom_algebraMap, MvPolynomial.map_X]
    rw [hX,
      show ΨL (baseChangeFracHom iKL _) = baseChangeFracHom iKL (Ψ _) from
        baseChangeCremona_fracHom iKL Ψ _,
      hsweep_comm,
      show φL (baseChangeFracHom iKL _) = baseChangeFracHom iKL (φ _) from
        baseChangeCremona_fracHom iKL φ _,
      hF, baseChangeFracHom_algebraMap]
  have hKL : IsPlanarKellerPair (MvPolynomial.map iKL F₁) (MvPolynomial.map iKL F₂) := by
    rcases hK with ⟨uK, huK⟩
    refine ⟨Units.map iKL.toMonoidHom uK, ?_⟩
    rw [jacobianBracket_map_ringHom, huK, MvPolynomial.map_C]
    rfl
  exact ⟨hwrL, hparL, huL, hφL_coord 0 A₁ hφ0, hφL_coord 1 A₂ hφ1,
    hFL 0 F₁ hF₁, hFL 1 F₂ hF₂, hKL⟩

/-- **Bounded-Support Arbitrary-Depth Pre-Cremona × 100% Arbitrary-Depth Post-Cremona Exclusion**:
over **any** `[Field K] [CharZero K]`, let `(p(w), q(w))` be any immersed non-collinear curve
(`p' q'' ≠ q' p''`, `IsRelPrime p' q'`) whose Wronskian `p' q'' - q' p''` admits a `Squarefree`
divisor `g` of degree `r + 2 ≤ g.natDegree` (`r : ℕ`), and let `(u, v)` satisfy `p' v = q' u`,
`u ≠ 0`, and `IsRelPrime u v`. Then for **every** pre-Cremona map `φ ∈ Cr₂(K)` (including
infinite-center Case B2, odd Jacobian `γ`-order, and non-bi-fibered oblique maps) with
`φ(X 0) = A₁ / B`, `φ(X 1) = A₂ / B` (`B ≠ 0`) and `B * numJac B A₁ A₂ ∣ C κ * G ^ E`
(`κ ≠ 0`, `G ≠ 0`, `G.totalDegree ≤ r`, arbitrary exponent `E : ℕ`), and **100% of arbitrary-depth
post-Cremona maps `Ψ ∈ Cr₂(K)` (with zero hypotheses on `Ψ`)**, `¬ IsPlanarKellerPair F₁ F₂`. -/
theorem not_isPlanarKellerPair_of_boundedPreSupport_arbitrary_postCremona
    {K : Type*} [Field K] [CharZero K]
    {p q u v g : Polynomial K} {r : ℕ}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0)
    (himm : IsRelPrime p.derivative q.derivative)
    (huv : IsRelPrime u v)
    (hg_sf : Squarefree g)
    (hg_dvd : g ∣ (p.derivative * q.derivative.derivative - q.derivative * p.derivative.derivative))
    (hg_deg : r + 2 ≤ g.natDegree)
    (φ Ψ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    {B A₁ A₂ G F₁ F₂ : MvPolynomial (Fin 2) K} {κ : K} {E : ℕ}
    (hB : B ≠ 0) (hκ : κ ≠ 0) (hG : G ≠ 0) (hG_deg : G.totalDegree ≤ r)
    (hBJ_dvd : B * numJac B A₁ A₂ ∣ MvPolynomial.C κ * G ^ E)
    (hφ0 : φ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)) =
      algebraMap _ _ A₁ / algebraMap _ _ B)
    (hφ1 : φ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1)) =
      algebraMap _ _ A₂ / algebraMap _ _ B)
    (hF₁ : φ (sweepFieldEmbedding hwr hpar hu
        (Ψ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)))) =
      algebraMap _ _ F₁)
    (hF₂ : φ (sweepFieldEmbedding hwr hpar hu
        (Ψ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1)))) =
      algebraMap _ _ F₂) :
    ¬ IsPlanarKellerPair F₁ F₂ := by
  classical
  intro hK
  let L := AlgebraicClosure K
  let iKL : K →+* L := algebraMap K L
  let amL := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
  have hinjL : Function.Injective amL := IsFractionRing.injective _ _
  obtain ⟨hwrL, hparL, huL, hφL0, hφL1, hFL₁, hFL₂, hKL⟩ :=
    direct_twoSided_cremona_baseChange iKL hwr hpar hu φ Ψ hφ0 hφ1 hF₁ hF₂ hK
  let pL := p.map iKL
  let qL := q.map iKL
  let uL := u.map iKL
  let vL := v.map iKL
  let φL := baseChangeCremona iKL φ
  let ΨL := baseChangeCremona iKL Ψ
  let BL := MvPolynomial.map iKL B
  let A₁L := MvPolynomial.map iKL A₁
  let A₂L := MvPolynomial.map iKL A₂
  let G_L := MvPolynomial.map iKL G
  have hmap_inj : Function.Injective (MvPolynomial.map iKL :
      MvPolynomial (Fin 2) K →+* MvPolynomial (Fin 2) L) :=
    MvPolynomial.map_injective iKL iKL.injective
  have hBL_ne : BL ≠ 0 := fun h0 => hB (hmap_inj (h0.trans (map_zero _).symm))
  have hGL_ne : G_L ≠ 0 := fun h0 => hG (hmap_inj (h0.trans (map_zero _).symm))
  have hGL_deg : G_L.totalDegree ≤ r := by
    rw [totalDegree_mvPoly_map_of_injective iKL.injective G]
    exact hG_deg
  have hBJL_dvd : BL * numJac BL A₁L A₂L ∣ MvPolynomial.C (iKL κ) * G_L ^ E := by
    rw [numJac_map_ringHom]
    have hm := map_dvd (MvPolynomial.map iKL) hBJ_dvd
    simpa only [map_mul, map_pow, MvPolynomial.map_C] using hm
  -- Distinct roots α : Fin N → L of gL in L = AlgebraicClosure K with N ≥ r + 2.
  have hg_ne : g ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hg_deg; omega
  let gL := g.map iKL
  have hgL_ne : gL ≠ 0 := fun h0 =>
    hg_ne (Polynomial.map_injective iKL iKL.injective (h0.trans (Polynomial.map_zero iKL).symm))
  have hgL_deg : gL.natDegree = g.natDegree :=
    Polynomial.natDegree_map_eq_of_injective iKL.injective g
  have hgL_sep : gL.Separable := (PerfectField.separable_iff_squarefree.mpr hg_sf).map
  have hgL_card : gL.roots.toFinset.card = g.natDegree := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hgL_sep),
      ← (IsAlgClosed.splits gL).natDegree_eq_card_roots, hgL_deg]
  set Rset := gL.roots.toFinset
  set N := Rset.card
  have hN_ge : r + 2 ≤ N := by rw [hgL_card]; exact hg_deg
  let eFin : Fin N ≃ Rset := Rset.equivFin.symm
  let α : Fin N → L := fun i => (eFin i : L)
  have hα_inj : Function.Injective α := fun i j hij => eFin.injective (Subtype.ext hij)
  have hgL_dvd_WL : gL ∣ (pL.derivative * qL.derivative.derivative -
      qL.derivative * pL.derivative.derivative) := by
    have hm := Polynomial.map_dvd iKL hg_dvd
    simpa only [gL, pL, qL, Polynomial.map_sub, Polynomial.map_mul, Polynomial.derivative_map]
      using hm
  have hα_W : ∀ i : Fin N,
      (pL.derivative * qL.derivative.derivative - qL.derivative * pL.derivative.derivative).eval
        (α i) = 0 := by
    intro i
    have hmem : α i ∈ gL.roots := Multiset.mem_toFinset.mp (eFin i).2
    have hg0 : gL.eval (α i) = 0 := (Polynomial.mem_roots hgL_ne).mp hmem
    rcases hgL_dvd_WL with ⟨Q_w, hQ_w⟩
    rw [hQ_w, Polynomial.eval_mul, hg0, zero_mul]
  -- Lowest terms φL(X 1) = p_w / q_w and pairwise coprimality of H i = p_w - C (α i) * q_w.
  obtain ⟨p_w, q_w, hq_w, hrel_w, hw_eq⟩ := exists_relPrime_div_rep (φL (amL (X 1)))
  let H : Fin N → MvPolynomial (Fin 2) L := fun i => p_w - MvPolynomial.C (α i) * q_w
  have hH_ne : ∀ i : Fin N, H i ≠ 0 := by
    intro i h0
    have hpw_eq : p_w = MvPolynomial.C (α i) * q_w := sub_eq_zero.mp h0
    have hqw_am : amL q_w ≠ 0 := fun h => hq_w (hinjL (h.trans (map_zero amL).symm))
    have hamC : amL (MvPolynomial.C (α i)) = algebraMap L _ (α i) :=
      (IsScalarTower.algebraMap_apply L (MvPolynomial (Fin 2) L)
        (FractionRing (MvPolynomial (Fin 2) L)) (α i)).symm
    have hw_c : φL (amL (X 1)) = algebraMap L _ (α i) := by
      rw [hw_eq, hpw_eq, map_mul, mul_div_cancel_right₀ _ hqw_am, hamC]
    exact w_not_eq_algebraMap_post φL (α i) hw_c
  have hH_rel : ∀ {i j : Fin N}, i ≠ j → IsRelPrime (H i) (H j) := by
    intro i j hij d hdi hdj
    have hdiff_ne : α j - α i ≠ 0 := sub_ne_zero.mpr (fun h => hij (hα_inj h.symm))
    have hd_sub : d ∣ H i - H j := dvd_sub hdi hdj
    have hsub_eq : H i - H j = MvPolynomial.C (α j - α i) * q_w := by
      dsimp only [H]; simp only [map_sub]; ring
    rw [hsub_eq] at hd_sub
    have hd_qw : d ∣ q_w := by
      have hqw_id : q_w = MvPolynomial.C (α j - α i)⁻¹ * (MvPolynomial.C (α j - α i) * q_w) := by
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hdiff_ne, map_one, one_mul]
      rw [hqw_id]; exact dvd_mul_of_dvd_right hd_sub _
    have hd_pw : d ∣ p_w := by
      have hpw_id : p_w = H i + MvPolynomial.C (α i) * q_w := by dsimp only [H]; ring
      rw [hpw_id]; exact dvd_add hdi (dvd_mul_of_dvd_right hd_qw _)
    exact hrel_w hd_pw hd_qw
  -- At most one fiber H i₀ is a unit in L[x, y].
  have hat_most_one_unit : ∀ i₁ i₂ : Fin N, IsUnit (H i₁) → IsUnit (H i₂) → i₁ = i₂ := by
    intro i₁ i₂ hu₁ hu₂
    by_contra hi₁₂
    rw [MvPolynomial.isUnit_iff_eq_C_of_isReduced] at hu₁ hu₂
    rcases hu₁ with ⟨c₁, _, hC₁⟩
    rcases hu₂ with ⟨c₂, _, hC₂⟩
    have hdiff_ne : α i₂ - α i₁ ≠ 0 := sub_ne_zero.mpr (fun h => hi₁₂ (hα_inj h.symm))
    have hqw_eq : q_w = MvPolynomial.C ((c₁ - c₂) / (α i₂ - α i₁)) := by
      have h1 : MvPolynomial.C (α i₂ - α i₁) * q_w = MvPolynomial.C (c₁ - c₂) := by
        rw [map_sub, map_sub, ← hC₁, ← hC₂]; dsimp only [H]; ring
      have h2 : q_w = MvPolynomial.C (α i₂ - α i₁)⁻¹ * (MvPolynomial.C (α i₂ - α i₁) * q_w) := by
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hdiff_ne, map_one, one_mul]
      rw [h2, h1, ← map_mul, div_eq_inv_mul]
    have hpw_eq : p_w = MvPolynomial.C (c₁ + α i₁ * ((c₁ - c₂) / (α i₂ - α i₁))) := by
      have h1 : p_w = H i₁ + MvPolynomial.C (α i₁) * q_w := by dsimp only [H]; ring
      rw [h1, hC₁, hqw_eq]; simp only [map_add, map_mul]
    have hamC : ∀ x : L, amL (MvPolynomial.C x) = algebraMap L _ x :=
      fun x => (IsScalarTower.algebraMap_apply L (MvPolynomial (Fin 2) L)
        (FractionRing (MvPolynomial (Fin 2) L)) x).symm
    have hw_const : φL (amL (X 1)) =
        algebraMap L _ ((c₁ + α i₁ * ((c₁ - c₂) / (α i₂ - α i₁))) /
          ((c₁ - c₂) / (α i₂ - α i₁))) := by
      rw [hw_eq, hpw_eq, hqw_eq, hamC, hamC, ← map_div₀]
    exact w_not_eq_algebraMap_post φL _ hw_const
  have hex_exc : ∃ i₀ : Fin N, ∀ i : Fin N, i ≠ i₀ → ¬ IsUnit (H i) := by
    by_cases h : ∃ i₁ : Fin N, IsUnit (H i₁)
    · rcases h with ⟨i₁, hi₁⟩
      exact ⟨i₁, fun i hi hu_i => hi (hat_most_one_unit i i₁ hu_i hi₁)⟩
    · refine ⟨⟨0, by omega⟩, fun i _ hu_i => h ⟨i, hu_i⟩⟩
  rcases hex_exc with ⟨i₀, hi₀⟩
  let I_fin : Finset (Fin N) := Finset.univ.erase i₀
  have hI_card : r + 1 ≤ I_fin.card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
    omega
  -- Choose an irreducible factor π_of i ∣ H i for each i ∈ I_fin.
  have hex_π : ∀ i ∈ I_fin, ∃ π : MvPolynomial (Fin 2) L, Irreducible π ∧ π ∣ H i := by
    intro i hi
    exact WfDvdMonoid.exists_irreducible_factor (hi₀ i (Finset.ne_of_mem_erase hi)) (hH_ne i)
  let π_of : Fin N → MvPolynomial (Fin 2) L := fun i =>
    if hi : i ∈ I_fin then Classical.choose (hex_π i hi) else 0
  have hπ_irr : ∀ i ∈ I_fin, Irreducible (π_of i) := by
    intro i hi; dsimp only [π_of]; split_ifs
    exact (Classical.choose_spec (hex_π i hi)).1
  have hπ_H : ∀ i ∈ I_fin, π_of i ∣ H i := by
    intro i hi; dsimp only [π_of]; split_ifs
    exact (Classical.choose_spec (hex_π i hi)).2
  have hπ_disj : ∀ {i j : Fin N}, i ∈ I_fin → j ∈ I_fin →
      Associated (π_of i) (π_of j) → i = j := by
    intro i j hi hj hassoc
    by_contra hij
    exact (hπ_irr i hi).not_isUnit
      (hH_rel hij (hπ_H i hi) (dvd_trans hassoc.dvd (hπ_H j hj)))
  -- Pigeonhole against the prime support S of G_L (S.card ≤ G_L.totalDegree ≤ r < I_fin.card).
  obtain ⟨S, hS_card, _, hS_supp⟩ := exists_primeSupport_finset_card_le_totalDegree G_L hGL_ne
  have hS_le_r : S.card ≤ r := le_trans hS_card hGL_deg
  have hex_unhit : ∃ i ∈ I_fin, ∀ Q ∈ S, ¬ Associated Q (π_of i) := by
    by_contra hall
    push Not at hall
    let q_map : Fin N → MvPolynomial (Fin 2) L := fun i =>
      if hi : i ∈ I_fin then Classical.choose (hall i hi) else 0
    have hq_maps : Set.MapsTo q_map (I_fin : Set (Fin N)) (S : Set (MvPolynomial (Fin 2) L)) := by
      intro i hi; dsimp only [q_map]
      split_ifs with h
      · exact (Classical.choose_spec (hall i h)).1
      · exact absurd (Finset.mem_coe.mp hi) h
    have hq_inj : Set.InjOn q_map (I_fin : Set (Fin N)) := by
      intro i hi j hj hqij
      have hai : Associated (q_map i) (π_of i) := by
        dsimp only [q_map]
        split_ifs with h
        · exact (Classical.choose_spec (hall i h)).2
        · exact absurd (Finset.mem_coe.mp hi) h
      have haj : Associated (q_map j) (π_of j) := by
        dsimp only [q_map]
        split_ifs with h
        · exact (Classical.choose_spec (hall j h)).2
        · exact absurd (Finset.mem_coe.mp hj) h
      exact hπ_disj hi hj (hai.symm.trans (hqij ▸ haj))
    have hcard_le : I_fin.card ≤ S.card := Finset.card_le_card_of_injOn q_map hq_maps hq_inj
    omega
  rcases hex_unhit with ⟨i_star, hi_star, hunhit⟩
  set π_star := π_of i_star
  have hπs_irr : Irreducible π_star := hπ_irr i_star hi_star
  have hπs_H : π_star ∣ H i_star := hπ_H i_star hi_star
  -- Verify π_star ∣ (A₂L - C (α i_star) * BL), ¬ (π_star ∣ BL), and ¬ (π_star ∣ numJac BL A₁L A₂L).
  have hBL_am : amL BL ≠ 0 := fun h0 => hBL_ne (hinjL (h0.trans (map_zero amL).symm))
  have hqw_am : amL q_w ≠ 0 := fun h0 => hq_w (hinjL (h0.trans (map_zero amL).symm))
  have hA₂_qw : A₂L * q_w = p_w * BL :=
    hinjL (by
      rw [map_mul, map_mul]
      exact (div_eq_div_iff hBL_am hqw_am).mp (hφL1.symm.trans hw_eq))
  have hfiber_rel : (A₂L - MvPolynomial.C (α i_star) * BL) * q_w = BL * H i_star := by
    dsimp only [H]; linear_combination hA₂_qw
  have hπs_nqw : ¬ (π_star ∣ q_w) := by
    intro hqw_dvd
    have hpw_dvd : π_star ∣ p_w := by
      have hid : p_w = H i_star + MvPolynomial.C (α i_star) * q_w := by dsimp only [H]; ring
      rw [hid]; exact dvd_add hπs_H (dvd_mul_of_dvd_right hqw_dvd _)
    exact hπs_irr.not_isUnit (hrel_w hpw_dvd hqw_dvd)
  have hπs_fiber : π_star ∣ A₂L - MvPolynomial.C (α i_star) * BL :=
    (hπs_irr.prime.dvd_or_dvd (hfiber_rel.symm ▸ dvd_mul_of_dvd_right hπs_H BL)).resolve_right
      hπs_nqw
  have hκL_ne : iKL κ ≠ 0 := fun h0 => hκ (iKL.injective (h0.trans (map_zero iKL).symm))
  have hC_unit : IsUnit (MvPolynomial.C (iKL κ) : MvPolynomial (Fin 2) L) :=
    (IsUnit.mk0 (iKL κ) hκL_ne).map MvPolynomial.C
  have hnot_dvd_BJ : ¬ (π_star ∣ BL * numJac BL A₁L A₂L) := by
    intro hdvd_BJ
    have hdvd_rhs : π_star ∣ MvPolynomial.C (iKL κ) * G_L ^ E := dvd_trans hdvd_BJ hBJL_dvd
    have hdvd_pow : π_star ∣ G_L ^ E :=
      (hπs_irr.prime.dvd_or_dvd hdvd_rhs).resolve_left
        (fun hC => hπs_irr.not_isUnit (isUnit_of_dvd_unit hC hC_unit))
    have hdvd_GL : π_star ∣ G_L := hπs_irr.prime.dvd_of_dvd_pow hdvd_pow
    obtain ⟨Q, hQS, hassoc⟩ := hS_supp π_star hπs_irr hdvd_GL
    exact hunhit Q hQS hassoc
  have hπs_nBL : ¬ (π_star ∣ BL) :=
    fun h => hnot_dvd_BJ (dvd_mul_of_dvd_left h _)
  have hπs_nJ : ¬ (π_star ∣ numJac BL A₁L A₂L) :=
    fun h => hnot_dvd_BJ (dvd_mul_of_dvd_right h _)
  have himm_star : pL.derivative.eval (α i_star) ≠ 0 ∨ qL.derivative.eval (α i_star) ≠ 0 := by
    have h := eval_ne_zero_or_ne_zero_of_isRelPrime iKL himm (α i_star)
    simpa only [pL, qL, Polynomial.derivative_map] using h
  have huv_star : uL.eval (α i_star) ≠ 0 ∨ vL.eval (α i_star) ≠ 0 :=
    eval_ne_zero_or_ne_zero_of_isRelPrime iKL huv (α i_star)
  exact not_isPlanarKellerPair_of_uncontracted_inflection_fiber_arbitrary_postCremona
    hwrL hparL huL (α i_star) himm_star huv_star (hα_W i_star) φL ΨL
    hBL_ne hφL0 hφL1 hπs_irr hπs_fiber hπs_nBL hπs_nJ hFL₁ hFL₂ hKL

/-- **Bounded-Support Pre-Cremona + Arbitrary Source Polynomial Automorphism `Θ ∈ Aut(K[x, y])`
× 100% Arbitrary-Depth Post-Cremona Exclusion**:
composing `φ` on the `(x, y)` side with any polynomial automorphism `Θ ∈ Aut(K[x, y])` of
arbitrarily high degree preserves the degree-independent Wronskian threshold `r + 2 ≤ g.natDegree`
against **100% of arbitrary-depth `Ψ ∈ Cr₂(K)`**. -/
theorem not_isPlanarKellerPair_of_boundedPreSupportWithAut_arbitrary_postCremona
    {K : Type*} [Field K] [CharZero K]
    {p q u v g : Polynomial K} {r : ℕ}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0)
    (himm : IsRelPrime p.derivative q.derivative)
    (huv : IsRelPrime u v)
    (hg_sf : Squarefree g)
    (hg_dvd : g ∣ (p.derivative * q.derivative.derivative - q.derivative * p.derivative.derivative))
    (hg_deg : r + 2 ≤ g.natDegree)
    (φ Ψ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    (Θ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K)
    {B A₁ A₂ G F₁ F₂ : MvPolynomial (Fin 2) K} {κ : K} {E : ℕ}
    (hB : B ≠ 0) (hκ : κ ≠ 0) (hG : G ≠ 0) (hG_deg : G.totalDegree ≤ r)
    (hBJ_dvd : B * numJac B A₁ A₂ ∣ MvPolynomial.C κ * G ^ E)
    (hφ0 : φ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)) =
      algebraMap _ _ A₁ / algebraMap _ _ B)
    (hφ1 : φ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1)) =
      algebraMap _ _ A₂ / algebraMap _ _ B)
    (hF₁ : (φ.trans (cremonaOfPolyAut Θ)) (sweepFieldEmbedding hwr hpar hu
        (Ψ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)))) =
      algebraMap _ _ F₁)
    (hF₂ : (φ.trans (cremonaOfPolyAut Θ)) (sweepFieldEmbedding hwr hpar hu
        (Ψ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1)))) =
      algebraMap _ _ F₂) :
    ¬ IsPlanarKellerPair F₁ F₂ := by
  intro hK
  have hK_symm : IsPlanarKellerPair (Θ.symm F₁) (Θ.symm F₂) :=
    (isPlanarKellerPair_algEquiv_iff Θ.symm F₁ F₂).mpr hK
  have hF₁' : φ (sweepFieldEmbedding hwr hpar hu
      (Ψ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)))) =
      algebraMap _ _ (Θ.symm F₁) := by
    have h := congrArg (cremonaOfPolyAut Θ).symm hF₁
    rw [AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply, cremonaOfPolyAut_symm_algebraMap] at h
    exact h
  have hF₂' : φ (sweepFieldEmbedding hwr hpar hu
      (Ψ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1)))) =
      algebraMap _ _ (Θ.symm F₂) := by
    have h := congrArg (cremonaOfPolyAut Θ).symm hF₂
    rw [AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply, cremonaOfPolyAut_symm_algebraMap] at h
    exact h
  exact not_isPlanarKellerPair_of_boundedPreSupport_arbitrary_postCremona
    hwr hpar hu himm huv hg_sf hg_dvd hg_deg φ Ψ hB hκ hG hG_deg hBJ_dvd hφ0 hφ1 hF₁' hF₂' hK_symm

private lemma deriv_natDegree_and_leadingCoeff_charZero {L : Type*} [Field L] [CharZero L]
    {f : Polynomial L} (hf : 1 ≤ f.natDegree) :
    f.derivative.natDegree = f.natDegree - 1 ∧
      f.derivative.leadingCoeff = f.leadingCoeff * (f.natDegree : L) := by
  have hf_ne : f ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hf; omega
  have hle : f.derivative.natDegree ≤ f.natDegree - 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [Polynomial.coeff_derivative]
    have hgt : f.natDegree < n + 1 := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul]
  have hcoeff : f.derivative.coeff (f.natDegree - 1) = f.leadingCoeff * (f.natDegree : L) := by
    rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hf, Polynomial.coeff_natDegree]
    congr 1
    exact_mod_cast Nat.sub_add_cancel hf
  have hnz : f.derivative.coeff (f.natDegree - 1) ≠ 0 := by
    rw [hcoeff]
    exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hf_ne)
      (Nat.cast_ne_zero.mpr (by omega))
  have hge : f.natDegree - 1 ≤ f.derivative.natDegree :=
    Polynomial.le_natDegree_of_ne_zero hnz
  have hdeg : f.derivative.natDegree = f.natDegree - 1 := le_antisymm hle hge
  refine ⟨hdeg, ?_⟩
  rw [← Polynomial.coeff_natDegree, hdeg, hcoeff]

/-- Non-collinearity (`p' q'' ≠ q' p''`) of every graph curve `(w, q(w))` of degree `≥ 3` over any
characteristic-zero field `K`. -/
theorem graphCurve_wronskian_ne {K : Type*} [Field K] [CharZero K]
    {q : Polynomial K} (hq_deg : 3 ≤ q.natDegree) :
    (Polynomial.X : Polynomial K).derivative * q.derivative.derivative ≠
      q.derivative * (Polynomial.X : Polynomial K).derivative.derivative := by
  obtain ⟨hdq', _⟩ := deriv_natDegree_and_leadingCoeff_charZero (f := q) (by omega)
  obtain ⟨hdq'', hlq''⟩ :=
    deriv_natDegree_and_leadingCoeff_charZero (f := q.derivative) (by rw [hdq']; omega)
  have hq'_ne : q.derivative ≠ 0 := by intro h0; rw [h0] at hdq'; simp at hdq'; omega
  have hq''_ne : q.derivative.derivative ≠ 0 := by
    rw [← Polynomial.leadingCoeff_ne_zero, hlq'']
    exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hq'_ne)
      (Nat.cast_ne_zero.mpr (by rw [hdq']; omega))
  simpa [Polynomial.derivative_X, Polynomial.derivative_one] using hq''_ne

/-- **Degree-`≥ r + 4` Graph-Curve Corollary Against Bounded-Support Pre-Cremona and 100%
Arbitrary-Depth Post-Cremona (`∀ Ψ ∈ Cr₂(K)`)**:
over **any** `[Field K] [CharZero K]`, for **every** graph curve `(w, q(w))` with
`r + 4 ≤ q.natDegree` and `Squarefree q.derivative.derivative` (zero `K`-rational inflections and
zero non-concurrency required), **every** `φ ∈ Cr₂(K)` with `B * numJac B A₁ A₂ ∣ C κ * G ^ E`
(`G.totalDegree ≤ r`) followed by any `Θ ∈ Aut(K[x, y])`, and **100% of arbitrary-depth
`Ψ ∈ Cr₂(K)`**, `¬ IsPlanarKellerPair F₁ F₂`. -/
theorem not_isPlanarKellerPair_of_boundedPreSupport_arbitrary_postCremona_graphCurve
    {K : Type*} [Field K] [CharZero K]
    {q u v : Polynomial K} {r : ℕ}
    (hq_deg : r + 4 ≤ q.natDegree)
    (hsf_q'' : Squarefree q.derivative.derivative)
    (hpar : (Polynomial.X : Polynomial K).derivative * v = q.derivative * u) (hu : u ≠ 0)
    (huv : IsRelPrime u v)
    (φ Ψ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    (Θ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K)
    {B A₁ A₂ G F₁ F₂ : MvPolynomial (Fin 2) K} {κ : K} {E : ℕ}
    (hB : B ≠ 0) (hκ : κ ≠ 0) (hG : G ≠ 0) (hG_deg : G.totalDegree ≤ r)
    (hBJ_dvd : B * numJac B A₁ A₂ ∣ MvPolynomial.C κ * G ^ E)
    (hφ0 : φ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)) =
      algebraMap _ _ A₁ / algebraMap _ _ B)
    (hφ1 : φ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1)) =
      algebraMap _ _ A₂ / algebraMap _ _ B)
    (hF₁ : (φ.trans (cremonaOfPolyAut Θ)) (sweepFieldEmbedding
        (graphCurve_wronskian_ne (by omega : 3 ≤ q.natDegree)) hpar hu
        (Ψ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)))) =
      algebraMap _ _ F₁)
    (hF₂ : (φ.trans (cremonaOfPolyAut Θ)) (sweepFieldEmbedding
        (graphCurve_wronskian_ne (by omega : 3 ≤ q.natDegree)) hpar hu
        (Ψ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1)))) =
      algebraMap _ _ F₂) :
    ¬ IsPlanarKellerPair F₁ F₂ := by
  obtain ⟨hdq', _⟩ := deriv_natDegree_and_leadingCoeff_charZero (f := q) (by omega)
  obtain ⟨hdq'', _⟩ :=
    deriv_natDegree_and_leadingCoeff_charZero (f := q.derivative) (by rw [hdq']; omega)
  have hwr := graphCurve_wronskian_ne (by omega : 3 ≤ q.natDegree)
  have hW_eq : (Polynomial.X : Polynomial K).derivative * q.derivative.derivative -
      q.derivative * (Polynomial.X : Polynomial K).derivative.derivative =
      q.derivative.derivative := by
    simp [Polynomial.derivative_X, Polynomial.derivative_one]
  have himm : IsRelPrime (Polynomial.X : Polynomial K).derivative q.derivative := by
    rw [Polynomial.derivative_X]; exact isRelPrime_one_left
  exact not_isPlanarKellerPair_of_boundedPreSupportWithAut_arbitrary_postCremona
    hwr hpar hu himm huv hsf_q'' (by rw [hW_eq]) (by rw [hdq'', hdq']; omega)
    φ Ψ Θ hB hκ hG hG_deg hBJ_dvd hφ0 hφ1 hF₁ hF₂

/-! ### Section 4: Infinite Arbitrary-Order Odd-Jacobian Oblique Case B2 Pre-Cremona Family Against 100% of `Ψ ∈ Cr₂(K)` -/

/-- **Infinite Parametric Odd-Jacobian-Order Non-Bi-Fibered Oblique Infinite-Center Case B2
Pre-Cremona Family (`oddJacobianObliqueArbitraryOrderB2Cremona K k`, `k : ℕ`)**:
for `k = 0`, recovers `oddJacobianObliqueB2Cremona K` from `SweepEliminantAndObliqueExclusion.lean`;
for general `k : ℕ` (`a = 2 k + 1`), sends `(γ, w)` via `transverseRulingAffineShearAut` followed by
`GL₂(ℤ)` monomial blow-up `((-1, -1), (2 k + 1, 2 k + 2))⁻¹`. -/
noncomputable def oddJacobianObliqueArbitraryOrderB2Cremona (K : Type*) [Field K] (k : ℕ) :
    FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K) :=
  (cremonaOfPolyAut (transverseRulingAffineShearAut K)).trans
    (laurentMonomialCremona K (-1) (-1) ((2 * k + 1 : ℕ) : ℤ) ((2 * k + 2 : ℕ) : ℤ)
      (Or.inr (by push_cast; ring))).symm

private lemma gammaOrdPoly_pow_local {K : Type*} [Field K]
    {P : MvPolynomial (Fin 2) K} (hP : P ≠ 0) (n : ℕ) :
    gammaOrdPoly (P ^ n) = n * gammaOrdPoly P := by
  induction n with
  | zero =>
      rw [pow_zero, Nat.zero_mul]
      unfold gammaOrdPoly
      rw [map_one, Polynomial.natTrailingDegree_one]
  | succ m ih =>
      rw [pow_succ, gammaOrdPoly_mul (pow_ne_zero m hP) hP, ih]
      ring

/-- **Simultaneous Multi-Property Strict-Separation Witness for
`oddJacobianObliqueArbitraryOrderB2Cremona K k` (`∀ k : ℕ`)**:
1. **Infinite-center Case B2**: `transportedValuation φ (X 0) = -1 < 0` (escaping finite-center
   exclusions);
2. **Genuinely non-bi-fibered oblique denominator on `(γ, w)`**: `D = γ (w + γ + 1)` cannot factor
   as `f₁(γ) f₂(w)` (escaping fibered and bi-fibered exclusions);
3. **Odd rational Jacobian `γ`-order `2 k - 1`**:
   `Odd ((gammaOrdPoly (numJac D Ax Ay) : ℤ) - 3 * (gammaOrdPoly D : ℤ))` (escaping even-parity
   exclusions for every `k : ℕ`);
4. **Unbounded forward pole multiplicity & Jacobian exponent on `(x, y)`**:
   `φ(X 0) = 1 / (x^(2 k + 2) y)`, `φ(X 1) = (x^(4 k + 3) y² - x^(2 k + 2) y - 1) / (x^(2 k + 2) y)`,
   with `¬ Squarefree B` and `numJac B A₁ A₂ = - (x^(6 k + 4) y²)`. -/
theorem oddJacobianObliqueArbitraryOrderB2Cremona_witness
    {K : Type*} [Field K] [CharZero K] (k : ℕ) :
    let am := algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
    let φ := oddJacobianObliqueArbitraryOrderB2Cremona K k
    let a : ℕ := 2 * k + 1
    let Lf : MvPolynomial (Fin 2) K := X 1 + X 0 + 1
    let D : MvPolynomial (Fin 2) K := X 0 * Lf
    let Ax : MvPolynomial (Fin 2) K := 1
    let Ay : MvPolynomial (Fin 2) K := (X 0) ^ (a + 1) * Lf ^ (a + 2)
    let B : MvPolynomial (Fin 2) K := (X 0) ^ (a + 1) * X 1
    let A₁ : MvPolynomial (Fin 2) K := 1
    let A₂ : MvPolynomial (Fin 2) K := (X 0) ^ (2 * a + 1) * (X 1) ^ 2 - (X 0) ^ (a + 1) * X 1 - 1
    D ≠ 0 ∧
      φ.symm (am (X 0)) = am Ax / am D ∧
      φ.symm (am (X 1)) = am Ay / am D ∧
      transportedValuation φ (am (X 0)) = -1 ∧
      Odd ((gammaOrdPoly (numJac D Ax Ay) : ℤ) - 3 * (gammaOrdPoly D : ℤ)) ∧
      (¬ ∃ f₁ f₂ : Polynomial K,
        D = Polynomial.aeval (X (0 : Fin 2)) f₁ * Polynomial.aeval (X (1 : Fin 2)) f₂) ∧
      B ≠ 0 ∧
      ¬ Squarefree B ∧
      φ (am (X 0)) = am A₁ / am B ∧
      φ (am (X 1)) = am A₂ / am B ∧
      numJac B A₁ A₂ = - ((X 0) ^ (3 * a + 1) * (X 1) ^ 2) := by
  intro am φ a Lf D Ax Ay B A₁ A₂
  have hinj : Function.Injective am := IsFractionRing.injective _ _
  have hLf_ev : evalGammaZero Lf ≠ 0 := by
    dsimp only [Lf]
    have h : evalGammaZero (X 1 + X 0 + 1 : MvPolynomial (Fin 2) K) = Polynomial.X + 1 := by
      simp [evalGammaZero]
    rw [h]; intro h0
    have := congrArg (fun P => P.coeff 0) h0
    simp at this
  obtain ⟨hLf_ne, hLf_ord⟩ := evalGammaZero_ne_zero_iff_gammaOrdPoly_eq_zero.mp hLf_ev
  have hX0_ne : (X (0 : Fin 2) : MvPolynomial (Fin 2) K) ≠ 0 := MvPolynomial.X_ne_zero 0
  have hX1_ne : (X (1 : Fin 2) : MvPolynomial (Fin 2) K) ≠ 0 := MvPolynomial.X_ne_zero 1
  have hD_ne : D ≠ 0 := mul_ne_zero hX0_ne hLf_ne
  have hB_ne : B ≠ 0 := mul_ne_zero (pow_ne_zero (a + 1) hX0_ne) hX1_ne
  have hx0F : am (X 0) ≠ 0 := fun h0 => hX0_ne (hinj (h0.trans (map_zero am).symm))
  have hx1F : am (X 1) ≠ 0 := fun h0 => hX1_ne (hinj (h0.trans (map_zero am).symm))
  have hLfF : am Lf ≠ 0 := fun h0 => hLf_ne (hinj (h0.trans (map_zero am).symm))
  let SH := transverseRulingAffineShearAut K
  have hdet : (-1 : ℤ) * ((2 * k + 2 : ℕ) : ℤ) - (-1) * ((2 * k + 1 : ℕ) : ℤ) = 1 ∨
      (-1 : ℤ) * ((2 * k + 2 : ℕ) : ℤ) - (-1) * ((2 * k + 1 : ℕ) : ℤ) = -1 :=
    Or.inr (by push_cast; ring)
  let LM := laurentMonomialCremona K (-1) (-1) ((2 * k + 1 : ℕ) : ℤ) ((2 * k + 2 : ℕ) : ℤ) hdet
  have ha_2k2 : a + 1 = 2 * k + 2 := rfl
  have hSH0 : (cremonaOfPolyAut SH).symm (am (X 0)) = am (X 0) := by
    simp [am, cremonaOfPolyAut_symm_algebraMap, SH, transverseRulingAffineShearAut]
  have hSH1 : (cremonaOfPolyAut SH).symm (am (X 1)) = am Lf := by
    simp [am, cremonaOfPolyAut_symm_algebraMap, SH, transverseRulingAffineShearAut, Lf]
  have hsymm0 : φ.symm (am (X 0)) = am Ax / am D := by
    change (cremonaOfPolyAut SH).symm (LM (am (X 0))) = _
    rw [laurentMonomialCremona_X_zero, zpow_neg_one, zpow_neg_one,
      map_mul, map_inv₀, map_inv₀, hSH0, hSH1]
    dsimp only [Ax, D, am] at hx0F hLfF ⊢
    rw [map_one, map_mul]
    field_simp [hx0F, hLfF]
  have hsymm1 : φ.symm (am (X 1)) = am Ay / am D := by
    change (cremonaOfPolyAut SH).symm (LM (am (X 1))) = _
    rw [laurentMonomialCremona_X_one, zpow_natCast, zpow_natCast,
      map_mul, map_pow, map_pow, hSH0, hSH1]
    have hexp1 : 2 * k + 1 = a := rfl
    have hexp2 : 2 * k + 2 = a + 1 := ha_2k2.symm
    rw [hexp1, hexp2]
    dsimp only [Ay, D, am] at hx0F hLfF ⊢
    simp only [map_mul, map_pow]
    rw [pow_succ (am (X 0)) a, pow_succ (am Lf) (a + 1)]
    field_simp [hx0F, hLfF]
    ring
  have hord_D : gammaOrdPoly D = 1 := by
    dsimp only [D]
    rw [gammaOrdPoly_mul hX0_ne hLf_ne, gammaOrdPoly_X_zero, hLf_ord]
  have hord_Ax : gammaOrdPoly Ax = 0 := by
    dsimp only [Ax]; unfold gammaOrdPoly; rw [map_one, Polynomial.natTrailingDegree_one]
  have hv0 : transportedValuation φ (am (X 0)) = -1 := by
    unfold transportedValuation
    rw [gammaValuation_eq_sub (one_ne_zero : Ax ≠ 0) hD_ne hsymm0, hord_Ax, hord_D]
    norm_num
  have hp00 : pderiv (0 : Fin 2) (X 0 : MvPolynomial (Fin 2) K) = 1 := by simp [pderiv_X]
  have hp11 : pderiv (1 : Fin 2) (X 1 : MvPolynomial (Fin 2) K) = 1 := by simp [pderiv_X]
  have hp01 : pderiv (0 : Fin 2) (X 1 : MvPolynomial (Fin 2) K) = 0 := by simp [pderiv_X]
  have hp10 : pderiv (1 : Fin 2) (X 0 : MvPolynomial (Fin 2) K) = 0 := by simp [pderiv_X]
  have hp0Lf : pderiv (0 : Fin 2) Lf = 1 := by dsimp [Lf]; simp [pderiv_X]
  have hp1Lf : pderiv (1 : Fin 2) Lf = 1 := by dsimp [Lf]; simp [pderiv_X]
  have hJ_D : numJac D Ax Ay = - ((X 0) ^ (a + 1) * Lf ^ (a + 2)) := by
    dsimp only [D, Ax, Ay]
    have hd0_X : pderiv (0 : Fin 2) ((X 0 : MvPolynomial (Fin 2) K) ^ (a + 1)) =
        ((a + 1 : ℕ) : MvPolynomial (Fin 2) K) * (X 0) ^ a := by
      rw [Derivation.leibniz_pow, hp00, smul_eq_mul, mul_one, Nat.add_sub_cancel, nsmul_eq_mul]
    have hd1_X : pderiv (1 : Fin 2) ((X 0 : MvPolynomial (Fin 2) K) ^ (a + 1)) = 0 := by
      rw [Derivation.leibniz_pow, hp10, smul_zero, smul_zero]
    have hd0_L : pderiv (0 : Fin 2) (Lf ^ (a + 2)) =
        ((a + 2 : ℕ) : MvPolynomial (Fin 2) K) * Lf ^ (a + 1) := by
      rw [Derivation.leibniz_pow, hp0Lf, smul_eq_mul, mul_one,
        show a + 2 - 1 = a + 1 by omega, nsmul_eq_mul]
    have hd1_L : pderiv (1 : Fin 2) (Lf ^ (a + 2)) =
        ((a + 2 : ℕ) : MvPolynomial (Fin 2) K) * Lf ^ (a + 1) := by
      rw [Derivation.leibniz_pow, hp1Lf, smul_eq_mul, mul_one,
        show a + 2 - 1 = a + 1 by omega, nsmul_eq_mul]
    unfold numJac jacobianBracket
    simp only [Derivation.leibniz, pderiv_one, hp00, hp10, hp0Lf, hp1Lf,
      hd0_X, hd1_X, hd0_L, hd1_L, smul_eq_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
    have hpowX : (X 0 : MvPolynomial (Fin 2) K) ^ (a + 1) = (X 0) ^ a * X 0 := pow_succ (X 0) a
    have hpowL : Lf ^ (a + 2) = Lf ^ (a + 1) * Lf := pow_succ Lf (a + 1)
    rw [hpowX, hpowL]
    ring
  have hord_J : gammaOrdPoly (numJac D Ax Ay) = a + 1 := by
    rw [hJ_D]
    have hneg_eq : -((X (0 : Fin 2)) ^ (a + 1) * Lf ^ (a + 2)) =
        (-1 : MvPolynomial (Fin 2) K) * ((X 0) ^ (a + 1) * Lf ^ (a + 2)) := by ring
    have hm1_ev : evalGammaZero (-1 : MvPolynomial (Fin 2) K) ≠ 0 := by simp [evalGammaZero]
    obtain ⟨hm1_ne, hm1_ord⟩ := evalGammaZero_ne_zero_iff_gammaOrdPoly_eq_zero.mp hm1_ev
    rw [hneg_eq,
      gammaOrdPoly_mul hm1_ne (mul_ne_zero (pow_ne_zero (a + 1) hX0_ne) (pow_ne_zero (a + 2) hLf_ne)),
      gammaOrdPoly_mul (pow_ne_zero (a + 1) hX0_ne) (pow_ne_zero (a + 2) hLf_ne),
      hm1_ord, gammaOrdPoly_pow_local hX0_ne (a + 1), gammaOrdPoly_X_zero,
      gammaOrdPoly_pow_local hLf_ne (a + 2), hLf_ord]
    omega
  have hodd_J : Odd ((gammaOrdPoly (numJac D Ax Ay) : ℤ) - 3 * (gammaOrdPoly D : ℤ)) := by
    rw [hord_J, hord_D]
    dsimp only [a]
    refine ⟨(k : ℤ) - 1, ?_⟩
    push_cast
    ring
  have hnot_bifib : ¬ ∃ f₁ f₂ : Polynomial K,
      D = Polynomial.aeval (X (0 : Fin 2)) f₁ * Polynomial.aeval (X (1 : Fin 2)) f₂ :=
    (oddJacobianObliqueB2Cremona_witness (K := K)).2.2.2.2.2.1
  have hnsfB : ¬ Squarefree B := by
    intro hsf
    have h2 : (X 0 : MvPolynomial (Fin 2) K) * X 0 ∣ B := by
      dsimp only [B]
      refine dvd_mul_of_dvd_left ?_ _
      rw [← sq]
      exact pow_dvd_pow (X 0) (by dsimp only [a]; omega : 2 ≤ a + 1)
    have hu0 : IsUnit (X 0 : MvPolynomial (Fin 2) K) := hsf (X 0) h2
    rw [MvPolynomial.isUnit_iff_eq_C_of_isReduced] at hu0
    rcases hu0 with ⟨c, _, hc⟩
    have hev0 := congrArg (MvPolynomial.eval ![(0 : K), 0]) hc
    have hev1 := congrArg (MvPolynomial.eval ![(1 : K), 0]) hc
    simp at hev0 hev1
    exact zero_ne_one (hev0.trans hev1.symm)
  -- Forward coordinates φ(X 0) = A₁ / B and φ(X 1) = A₂ / B, plus numJac B A₁ A₂.
  have hε : (-1 : ℤ) * ((2 * k + 2 : ℕ) : ℤ) - (-1) * ((2 * k + 1 : ℕ) : ℤ) = -1 := by
    push_cast; ring
  have hLM_symm0 : LM.symm (am (X 0)) = ((am (X 0)) ^ (a + 1))⁻¹ * (am (X 1))⁻¹ := by
    have h0 := laurentMonomialCremona_symm_X_zero K (-1) (-1)
      ((2 * k + 1 : ℕ) : ℤ) ((2 * k + 2 : ℕ) : ℤ) hdet
    dsimp only at h0
    rw [h0, hε]
    have he1 : (-1 : ℤ) * ((2 * k + 2 : ℕ) : ℤ) = -((a + 1 : ℕ) : ℤ) := by
      rw [ha_2k2]; ring
    have he2 : -(-1 : ℤ) * (-1 : ℤ) = -1 := by norm_num
    rw [he1, he2, zpow_neg, zpow_natCast, zpow_neg_one]
  have hLM_symm1 : LM.symm (am (X 1)) = (am (X 0)) ^ a * am (X 1) := by
    have h1 := laurentMonomialCremona_symm_X_one K (-1) (-1)
      ((2 * k + 1 : ℕ) : ℤ) ((2 * k + 2 : ℕ) : ℤ) hdet
    dsimp only at h1
    rw [h1, hε]
    have he1 : -(-1 : ℤ) * ((2 * k + 1 : ℕ) : ℤ) = (a : ℤ) := by dsimp only [a]; ring
    have he2 : (-1 : ℤ) * (-1 : ℤ) = 1 := by norm_num
    rw [he1, he2, zpow_natCast, zpow_one]
  have hφ0 : φ (am (X 0)) = am A₁ / am B := by
    change LM.symm (cremonaOfPolyAut SH (am (X 0))) = _
    rw [cremonaOfPolyAut_algebraMap]
    have hSH_f0 : SH (X 0) = X 0 := by dsimp only [SH, transverseRulingAffineShearAut]; simp
    rw [hSH_f0, hLM_symm0]
    dsimp only [A₁, B, am] at hx0F hx1F ⊢
    simp only [map_one, map_mul, map_pow]
    have hpow_ne : am (X 0) ^ (a + 1) ≠ 0 := pow_ne_zero (a + 1) hx0F
    field_simp [hpow_ne, hx1F]
  have hφ1 : φ (am (X 1)) = am A₂ / am B := by
    change LM.symm (cremonaOfPolyAut SH (am (X 1))) = _
    rw [cremonaOfPolyAut_algebraMap]
    have hSH_f1 : SH (X 1) = X 1 - X 0 - 1 := by
      dsimp only [SH, transverseRulingAffineShearAut]; simp
    rw [hSH_f1, map_sub, map_sub, map_one, map_sub, map_sub, map_one, hLM_symm1, hLM_symm0]
    dsimp only [A₂, B, am] at hx0F hx1F ⊢
    simp only [map_sub, map_mul, map_pow, map_one]
    have hpow_ne : am (X 0) ^ (a + 1) ≠ 0 := pow_ne_zero (a + 1) hx0F
    have hpow2a : am (X 0) ^ (2 * a + 1) = am (X 0) ^ a * am (X 0) ^ (a + 1) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow2a]
    field_simp [hpow_ne, hx1F]
    ring
  have hJ_B : numJac B A₁ A₂ = - ((X 0) ^ (3 * a + 1) * (X 1) ^ 2) := by
    dsimp only [B, A₁, A₂]
    have hd0_Xa1 : pderiv (0 : Fin 2) ((X 0 : MvPolynomial (Fin 2) K) ^ (a + 1)) =
        ((a + 1 : ℕ) : MvPolynomial (Fin 2) K) * (X 0) ^ a := by
      rw [Derivation.leibniz_pow, hp00, smul_eq_mul, mul_one, Nat.add_sub_cancel, nsmul_eq_mul]
    have hd1_Xa1 : pderiv (1 : Fin 2) ((X 0 : MvPolynomial (Fin 2) K) ^ (a + 1)) = 0 := by
      rw [Derivation.leibniz_pow, hp10, smul_zero, smul_zero]
    have hd0_X2a1 : pderiv (0 : Fin 2) ((X 0 : MvPolynomial (Fin 2) K) ^ (2 * a + 1)) =
        ((2 * a + 1 : ℕ) : MvPolynomial (Fin 2) K) * (X 0) ^ (2 * a) := by
      rw [Derivation.leibniz_pow, hp00, smul_eq_mul, mul_one, Nat.add_sub_cancel, nsmul_eq_mul]
    have hd1_X2a1 : pderiv (1 : Fin 2) ((X 0 : MvPolynomial (Fin 2) K) ^ (2 * a + 1)) = 0 := by
      rw [Derivation.leibniz_pow, hp10, smul_zero, smul_zero]
    have hd0_Y2 : pderiv (0 : Fin 2) ((X 1 : MvPolynomial (Fin 2) K) ^ 2) = 0 := by
      rw [sq, Derivation.leibniz, hp01, smul_zero, zero_add]
    have hd1_Y2 : pderiv (1 : Fin 2) ((X 1 : MvPolynomial (Fin 2) K) ^ 2) = 2 * X 1 := by
      simp only [sq, Derivation.leibniz, hp11, smul_eq_mul]; ring
    unfold numJac jacobianBracket
    simp only [map_sub, Derivation.leibniz, pderiv_one, hp01, hp11,
      hd0_Xa1, hd1_Xa1, hd0_X2a1, hd1_X2a1, hd0_Y2, hd1_Y2,
      smul_eq_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    have hp1 : (X 0 : MvPolynomial (Fin 2) K) ^ (a + 1) = (X 0) ^ a * X 0 := pow_succ (X 0) a
    have hp2 : (X 0 : MvPolynomial (Fin 2) K) ^ (2 * a + 1) = (X 0) ^ (2 * a) * X 0 :=
      pow_succ (X 0) (2 * a)
    have hp3 : (X 0 : MvPolynomial (Fin 2) K) ^ (3 * a + 1) =
        (X 0) ^ a * (X 0) ^ (2 * a) * X 0 := by
      rw [← pow_add, ← pow_succ]; congr 1; omega
    rw [hp1, hp2, hp3]
    ring
  exact ⟨hD_ne, hsymm0, hsymm1, hv0, hodd_J, hnot_bifib, hB_ne, hnsfB, hφ0, hφ1, hJ_B⟩

/-- **Unconditional All-`k`, All-`Θ ∈ Aut(K[x, y])`, 100% Arbitrary-Depth Post-Cremona
(`∀ Ψ ∈ Cr₂(K)`) Exclusion of `oddJacobianObliqueArbitraryOrderB2Cremona K k` Across ALL Immersed
Curves with `1 ≤ deg(p' q'' - q' p'')`**:
requires zero squarefreeness of `W_{pq}`, zero `K`-rational inflections, zero non-concurrency, and
zero hypotheses on `Ψ ∈ Cr₂(K)`. -/
theorem not_isPlanarKellerPair_of_oddJacobianObliqueArbitraryOrderPre_arbitrary_postCremona
    {K : Type*} [Field K] [CharZero K]
    {p q u v : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0)
    (himm : IsRelPrime p.derivative q.derivative)
    (huv : IsRelPrime u v)
    (hW_deg : 1 ≤ (p.derivative * q.derivative.derivative -
      q.derivative * p.derivative.derivative).natDegree)
    (k : ℕ)
    (Θ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K)
    (Ψ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    {F₁ F₂ : MvPolynomial (Fin 2) K}
    (hF₁ : ((oddJacobianObliqueArbitraryOrderB2Cremona K k).trans (cremonaOfPolyAut Θ))
        (sweepFieldEmbedding hwr hpar hu
          (Ψ (algebraMap (MvPolynomial (Fin 2) K)
            (FractionRing (MvPolynomial (Fin 2) K)) (X 0)))) =
      algebraMap _ _ F₁)
    (hF₂ : ((oddJacobianObliqueArbitraryOrderB2Cremona K k).trans (cremonaOfPolyAut Θ))
        (sweepFieldEmbedding hwr hpar hu
          (Ψ (algebraMap (MvPolynomial (Fin 2) K)
            (FractionRing (MvPolynomial (Fin 2) K)) (X 1)))) =
      algebraMap _ _ F₂) :
    ¬ IsPlanarKellerPair F₁ F₂ := by
  intro hK
  set φ := oddJacobianObliqueArbitraryOrderB2Cremona K k
  set a : ℕ := 2 * k + 1
  obtain ⟨_, _, _, _, _, _, hB_ne, _, hφ0, hφ1, hJ_B⟩ :=
    oddJacobianObliqueArbitraryOrderB2Cremona_witness (K := K) k
  have hK_symm : IsPlanarKellerPair (Θ.symm F₁) (Θ.symm F₂) :=
    (isPlanarKellerPair_algEquiv_iff Θ.symm F₁ F₂).mpr hK
  have hF₁' : φ (sweepFieldEmbedding hwr hpar hu
      (Ψ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)))) =
      algebraMap _ _ (Θ.symm F₁) := by
    have h := congrArg (cremonaOfPolyAut Θ).symm hF₁
    rw [AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply, cremonaOfPolyAut_symm_algebraMap] at h
    exact h
  have hF₂' : φ (sweepFieldEmbedding hwr hpar hu
      (Ψ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1)))) =
      algebraMap _ _ (Θ.symm F₂) := by
    have h := congrArg (cremonaOfPolyAut Θ).symm hF₂
    rw [AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply, cremonaOfPolyAut_symm_algebraMap] at h
    exact h
  let L := AlgebraicClosure K
  let iKL : K →+* L := algebraMap K L
  set B : MvPolynomial (Fin 2) K := (X 0) ^ (a + 1) * X 1
  set A₁ : MvPolynomial (Fin 2) K := 1
  set A₂ : MvPolynomial (Fin 2) K :=
    (X 0) ^ (2 * a + 1) * (X 1) ^ 2 - (X 0) ^ (a + 1) * X 1 - 1
  obtain ⟨hwrL, hparL, huL, hφL0, hφL1, hFL₁, hFL₂, hKL⟩ :=
    direct_twoSided_cremona_baseChange iKL hwr hpar hu φ Ψ hφ0 hφ1 hF₁' hF₂' hK_symm
  let pL := p.map iKL
  let qL := q.map iKL
  let uL := u.map iKL
  let vL := v.map iKL
  let φL := baseChangeCremona iKL φ
  let ΨL := baseChangeCremona iKL Ψ
  let BL := MvPolynomial.map iKL B
  let A₁L := MvPolynomial.map iKL A₁
  let A₂L := MvPolynomial.map iKL A₂
  have hBL_eq : BL = (X 0 : MvPolynomial (Fin 2) L) ^ (a + 1) * X 1 := by
    dsimp only [BL, B]; simp [MvPolynomial.map_X]
  have hA₂L_eq : A₂L = (X 0 : MvPolynomial (Fin 2) L) ^ (2 * a + 1) * (X 1) ^ 2 -
      (X 0) ^ (a + 1) * X 1 - 1 := by
    dsimp only [A₂L, A₂]; simp [MvPolynomial.map_X]
  have hJL_eq : numJac BL A₁L A₂L =
      - ((X 0 : MvPolynomial (Fin 2) L) ^ (3 * a + 1) * (X 1) ^ 2) := by
    rw [numJac_map_ringHom, hJ_B]
    dsimp only [a]
    simp [MvPolynomial.map_X]
  have hBL_ne : BL ≠ 0 :=
    fun h0 => hB_ne (MvPolynomial.map_injective iKL iKL.injective (h0.trans (map_zero _).symm))
  -- Pick any root α ∈ L = AlgebraicClosure K of WL = pL' qL'' - qL' pL''.
  set WL := pL.derivative * qL.derivative.derivative - qL.derivative * pL.derivative.derivative
  have hWL_deg : 1 ≤ WL.natDegree := by
    have hmap : WL = (p.derivative * q.derivative.derivative -
        q.derivative * p.derivative.derivative).map iKL := by
      dsimp only [WL, pL, qL]
      simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.derivative_map]
    rw [hmap, Polynomial.natDegree_map_eq_of_injective iKL.injective]
    exact hW_deg
  have hWL_deg_ne0 : WL.degree ≠ 0 := by
    intro hd0
    have hnd0 : WL.natDegree = 0 :=
      Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq hd0)
    omega
  obtain ⟨α, hα_root⟩ := IsAlgClosed.exists_root WL hWL_deg_ne0
  -- Check that F_α = A₂L - C α * BL is nonzero, non-unit, and has eval ![0, 0] = -1.
  set F_α : MvPolynomial (Fin 2) L := A₂L - MvPolynomial.C α * BL
  have ha1_ne : a + 1 ≠ 0 := by omega
  have h2a1_ne : 2 * a + 1 ≠ 0 := by omega
  have hev00 : MvPolynomial.eval ![(0 : L), 0] F_α = -1 := by
    dsimp only [F_α]
    rw [hA₂L_eq, hBL_eq]
    simp [zero_pow ha1_ne, zero_pow h2a1_ne]
  have hFα_ne : F_α ≠ 0 := by
    intro h0; rw [h0, map_zero] at hev00; norm_num at hev00
  have hFα_nu : ¬ IsUnit F_α := by
    intro huF
    rw [MvPolynomial.isUnit_iff_eq_C_of_isReduced] at huF
    rcases huF with ⟨c, _, hc⟩
    have hc0 : MvPolynomial.eval ![(0 : L), 0] F_α = c := by rw [hc]; simp
    have hc1 : MvPolynomial.eval ![(1 : L), 1] F_α = c := by rw [hc]; simp
    have hc2 : MvPolynomial.eval ![(1 : L), -1] F_α = c := by rw [hc]; simp
    dsimp only [F_α] at hc1 hc2
    rw [hA₂L_eq, hBL_eq] at hc1 hc2
    simp only [map_sub, map_mul, map_pow, map_one, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one] at hc1 hc2
    have h2zero : (2 : L) = 0 := by linear_combination hc1 + hc2 - 2 * (hev00.symm.trans hc0)
    exact two_ne_zero h2zero
  obtain ⟨π, hπ_irr, hπ_fiber⟩ := WfDvdMonoid.exists_irreducible_factor hFα_nu hFα_ne
  -- Neither X 0 nor X 1 is divisible by π because eval ![0, 0] F_α = -1 ≠ 0.
  have hπ_ndvd_X : ∀ j : Fin 2, ¬ (π ∣ (X j : MvPolynomial (Fin 2) L)) := by
    intro j hπX
    rcases hπX with ⟨Q₀, hXj_eq⟩
    have hQ₀_ne : Q₀ ≠ 0 := fun h0 => MvPolynomial.X_ne_zero j (by rw [hXj_eq, h0, mul_zero])
    have hπ_deg : 1 ≤ π.totalDegree := by
      by_contra hle
      have hd0 : π.totalDegree = 0 := by omega
      have hπc := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hd0
      have hc_ne : π.coeff 0 ≠ 0 := fun h0 => hπ_irr.ne_zero (by rw [hπc, h0, map_zero])
      exact hπ_irr.not_isUnit (hπc ▸ (IsUnit.mk0 (π.coeff 0) hc_ne).map MvPolynomial.C)
    have hsum : 1 = π.totalDegree + Q₀.totalDegree := by
      have htd := congrArg MvPolynomial.totalDegree hXj_eq
      rw [MvPolynomial.totalDegree_X,
        MvPolynomial.totalDegree_mul_of_isDomain hπ_irr.ne_zero hQ₀_ne] at htd
      exact htd
    have hQ₀_c : Q₀ = MvPolynomial.C (Q₀.coeff 0) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (by omega)
    have hc_ne : Q₀.coeff 0 ≠ 0 := fun h0 => hQ₀_ne (by rw [hQ₀_c, h0, map_zero])
    have hevX := congrArg (MvPolynomial.eval ![(0 : L), 0]) hXj_eq
    rw [hQ₀_c] at hevX
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, MvPolynomial.eval_X, map_mul,
      MvPolynomial.eval_C, Matrix.cons_val_zero, Matrix.cons_val_one] at hevX
    · have hπ0 : MvPolynomial.eval ![(0 : L), 0] π = 0 :=
        (mul_eq_zero.mp hevX.symm).resolve_right hc_ne
      rcases hπ_fiber with ⟨R₀, hR₀⟩
      have hevF := congrArg (MvPolynomial.eval ![(0 : L), 0]) hR₀
      rw [hev00, map_mul, hπ0, zero_mul] at hevF
      norm_num at hevF
    · have hπ0 : MvPolynomial.eval ![(0 : L), 0] π = 0 :=
        (mul_eq_zero.mp hevX.symm).resolve_right hc_ne
      rcases hπ_fiber with ⟨R₀, hR₀⟩
      have hevF := congrArg (MvPolynomial.eval ![(0 : L), 0]) hR₀
      rw [hev00, map_mul, hπ0, zero_mul] at hevF
      norm_num at hevF
  have hπ_nBL : ¬ (π ∣ BL) := by
    rw [hBL_eq]
    intro hdvd
    rcases hπ_irr.prime.dvd_or_dvd hdvd with h0 | h1
    · exact hπ_ndvd_X 0 (hπ_irr.prime.dvd_of_dvd_pow h0)
    · exact hπ_ndvd_X 1 h1
  have hπ_nJ : ¬ (π ∣ numJac BL A₁L A₂L) := by
    rw [hJL_eq]
    intro hdvd
    rcases hπ_irr.prime.dvd_or_dvd (dvd_neg.mp hdvd) with h0 | h1
    · exact hπ_ndvd_X 0 (hπ_irr.prime.dvd_of_dvd_pow h0)
    · exact hπ_ndvd_X 1 (hπ_irr.prime.dvd_of_dvd_pow h1)
  have himm_α : pL.derivative.eval α ≠ 0 ∨ qL.derivative.eval α ≠ 0 := by
    have h := eval_ne_zero_or_ne_zero_of_isRelPrime iKL himm α
    simpa only [pL, qL, Polynomial.derivative_map] using h
  have huv_α : uL.eval α ≠ 0 ∨ vL.eval α ≠ 0 :=
    eval_ne_zero_or_ne_zero_of_isRelPrime iKL huv α
  exact not_isPlanarKellerPair_of_uncontracted_inflection_fiber_arbitrary_postCremona
    hwrL hparL huL α himm_α huv_α hα_root φL ΨL
    hBL_ne hφL0 hφL1 hπ_irr hπ_fiber hπ_nBL hπ_nJ hFL₁ hFL₂ hKL

/-- **Universal Graph-Curve (`deg q ≥ 3`, Zero Squarefreeness Needed!) Exclusion Against
`oddJacobianObliqueArbitraryOrderB2Cremona K k ∘ Θ` and 100% of `Ψ ∈ Cr₂(K)`**:
for **every** `[Field K] [CharZero K]`, **every** polynomial `q ∈ K[w]` with `3 ≤ q.natDegree`
(with zero squarefreeness, zero rational-inflection, and zero non-concurrency hypotheses),
**every** `k : ℕ`, **every** `Θ ∈ Aut(K[x, y])`, and **100% of arbitrary-depth post-Cremona maps
`Ψ ∈ Cr₂(K)`**, `¬ IsPlanarKellerPair F₁ F₂`. -/
theorem not_isPlanarKellerPair_of_oddJacobianObliqueArbitraryOrderPre_arbitrary_postCremona_graphCurve
    {K : Type*} [Field K] [CharZero K]
    {q u v : Polynomial K}
    (hq_deg : 3 ≤ q.natDegree)
    (hpar : (Polynomial.X : Polynomial K).derivative * v = q.derivative * u) (hu : u ≠ 0)
    (huv : IsRelPrime u v)
    (k : ℕ)
    (Θ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K)
    (Ψ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    {F₁ F₂ : MvPolynomial (Fin 2) K}
    (hF₁ : ((oddJacobianObliqueArbitraryOrderB2Cremona K k).trans (cremonaOfPolyAut Θ))
        (sweepFieldEmbedding (graphCurve_wronskian_ne hq_deg) hpar hu
          (Ψ (algebraMap (MvPolynomial (Fin 2) K)
            (FractionRing (MvPolynomial (Fin 2) K)) (X 0)))) =
      algebraMap _ _ F₁)
    (hF₂ : ((oddJacobianObliqueArbitraryOrderB2Cremona K k).trans (cremonaOfPolyAut Θ))
        (sweepFieldEmbedding (graphCurve_wronskian_ne hq_deg) hpar hu
          (Ψ (algebraMap (MvPolynomial (Fin 2) K)
            (FractionRing (MvPolynomial (Fin 2) K)) (X 1)))) =
      algebraMap _ _ F₂) :
    ¬ IsPlanarKellerPair F₁ F₂ := by
  obtain ⟨hdq', _⟩ := deriv_natDegree_and_leadingCoeff_charZero (f := q) (by omega)
  obtain ⟨hdq'', _⟩ :=
    deriv_natDegree_and_leadingCoeff_charZero (f := q.derivative) (by rw [hdq']; omega)
  have hwr := graphCurve_wronskian_ne hq_deg
  have hW_eq : (Polynomial.X : Polynomial K).derivative * q.derivative.derivative -
      q.derivative * (Polynomial.X : Polynomial K).derivative.derivative =
      q.derivative.derivative := by
    simp [Polynomial.derivative_X, Polynomial.derivative_one]
  have himm : IsRelPrime (Polynomial.X : Polynomial K).derivative q.derivative := by
    rw [Polynomial.derivative_X]; exact isRelPrime_one_left
  refine not_isPlanarKellerPair_of_oddJacobianObliqueArbitraryOrderPre_arbitrary_postCremona
    hwr hpar hu himm huv ?_ k Θ Ψ hF₁ hF₂
  rw [hW_eq, hdq'', hdq']
  omega

end

end TruthMines.PlanarJacobianCremona
