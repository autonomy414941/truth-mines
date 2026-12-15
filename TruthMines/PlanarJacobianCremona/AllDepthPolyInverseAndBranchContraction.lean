import TruthMines.PlanarJacobianCremona.CremonaContractedFactor

/-!
# All-Depth Branch-Curve Contraction and Arbitrary-Depth Polynomial-Inverse Post-Cremona Exclusions

Building on `CremonaContractedFactor.lean` (`Step A`), this compact structural module establishes
depth-independent contraction and elimination theorems for arbitrary two-sided plane Cremona
compositions `F = Ψ ∘ T ∘ Φ` (`Φ, Ψ ∈ Cr₂(K)`) around any non-collinear curve tangent sweep
`T(γ, w) = (p(w) + γ u(w), q(w) + γ v(w))` over any characteristic-zero field `K`:

1. **Base-Point Pullback Disjointness (`not_common_dvd_cremona_inverse_pullback_of_isPlanarKellerPair`)**:
   For any reduced triple `(M, R₁, R₂)` in `L[u₁, u₂]` (`M ≠ 0`, no non-unit dividing all three)
   and any planar Keller pair `(F₁, F₂)`, no irreducible `π ∈ L[x, y]` divides all three of
   `M(F₁, F₂), R₁(F₁, F₂), R₂(F₁, F₂)`.
2. **All-Depth Branch-Curve Contraction (`allDepth_Qgamma_prime_contracts_to_branchCurve`, `Step B1`)**:
   For **every** arbitrary-depth pair `(Φ, Ψ) ∈ Cr₂(L) × Cr₂(L)` and **every** irreducible factor
   `π ∣ Q_γ` with `¬ π ∣ G₀`, `¬ π ∣ M(F₁, F₂)` holds and there exist an irreducible factor
   `f ∣ numJac M R₁ R₂` (`¬ f ∣ M`) and a parameter `w₀ ∈ L` such that `π ∣ f(F₁, F₂)`,
   `f ∣ R₁ - C (p(w₀)) * M`, `f ∣ R₂ - C (q(w₀)) * M`, and `π ∣ W₁ - C w₀ * G₀`.
3. **Bivariate Characteristic-Zero `Squarefree` Base-Change
   (`squarefree_mvPoly_map_of_squarefree_charZero`)** and **All-Depth Polynomial-Inverse Exclusions
   (`not_isPlanarKellerPair_of_allDepth_polyInverse_disjoint_branchCurve`,
    `not_isPlanarKellerPair_of_allDepth_polyInverse_squarefree_jacobian`)**:
   Unconditionally excludes **100% of arbitrary-depth polynomial-inverse post-Cremona maps
   `Ψ ∈ Cr₂(K)`** (`Ψ⁻¹ = (R₁, R₂)`) whenever either no contracted curve of `Ψ⁻¹` lands on
   `𝒦(AlgebraicClosure K)` or `Squarefree ([R₁, R₂])` — with **no** de Jonquières or depth-1
   hypothesis — against **100% of arbitrary-depth pre-Cremona maps `Φ ∈ Cr₂(K)`**, illustrated by an
   explicit cross-fibration 3-stage `monomial ∘ translation ∘ monomial` witness
   `crossFibrationThreeStagePolyInverseCremona` outside every depth-1 de Jonquières family.
-/

set_option autoImplicit false

namespace TruthMines.PlanarJacobianCremona

open MvPolynomial TruthMines.JacobianConjecture

noncomputable section

/-! ### 1. Base-Point Pullback Disjointness for Reduced Cremona Inverse Triples -/

/-- No irreducible polynomial `π ∈ L[x, y]` can simultaneously divide `M(F₁, F₂)`, `R₁(F₁, F₂)`,
and `R₂(F₁, F₂)` when `(F₁, F₂)` is a planar Keller pair and `(M, R₁, R₂)` has no common non-unit
factor (`M ≠ 0`). -/
theorem not_common_dvd_cremona_inverse_pullback_of_isPlanarKellerPair
    {L : Type*} [Field L] [CharZero L]
    {M R₁ R₂ F₁ F₂ π : MvPolynomial (Fin 2) L}
    (hM : M ≠ 0)
    (hprim : ∀ d : MvPolynomial (Fin 2) L, d ∣ M → d ∣ R₁ → d ∣ R₂ → IsUnit d)
    (hK : IsPlanarKellerPair F₁ F₂)
    (hπ_irr : Irreducible π) :
    ¬ (π ∣ MvPolynomial.aeval ![F₁, F₂] M ∧
       π ∣ MvPolynomial.aeval ![F₁, F₂] R₁ ∧
       π ∣ MvPolynomial.aeval ![F₁, F₂] R₂) := by
  rintro ⟨hπM, hπR₁, hπR₂⟩
  let am := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 2) L)
    (FractionRing (MvPolynomial (Fin 2) L))
  have hMF : am M ≠ 0 := fun h0 => hM (hinj (h0.trans (map_zero am).symm))
  obtain ⟨P₁, Q₁, hQ₁, hrel_PQ, hrep⟩ := exists_relPrime_div_rep (am R₁ / am M)
  have hQ₁F : am Q₁ ≠ 0 := fun h0 => hQ₁ (hinj (h0.trans (map_zero am).symm))
  have hcross : R₁ * Q₁ = P₁ * M := by
    apply hinj
    rw [map_mul, map_mul]
    exact (div_eq_div_iff hMF hQ₁F).mp hrep
  have hQ₁_dvd_M : Q₁ ∣ M := by
    have hufd : ∀ {Q A B : MvPolynomial (Fin 2) L}, Q ≠ 0 → IsRelPrime Q A → Q ∣ A * B → Q ∣ B := by
      intro Q A B hQ_ne
      induction Q using WfDvdMonoid.induction_on_irreducible generalizing B with
      | zero => exact absurd rfl hQ_ne
      | unit _ hu => intro _ _; exact hu.dvd
      | mul b q hb_ne hq_irr ih =>
        intro hrel hdvd
        have hq_not_A : ¬ (q ∣ A) :=
          fun hqA => hq_irr.not_isUnit (hrel (dvd_mul_right q b) hqA)
        have hq_AB : q ∣ A * B := dvd_trans (dvd_mul_right q b) hdvd
        have hq_B : q ∣ B := (hq_irr.prime.dvd_or_dvd hq_AB).resolve_left hq_not_A
        rcases hq_B with ⟨B', rfl⟩
        have hb_AB' : b ∣ A * B' :=
          (mul_dvd_mul_iff_left hq_irr.ne_zero).mp (by simpa [mul_left_comm, mul_assoc] using hdvd)
        have hrel_b : IsRelPrime b A :=
          fun d hdb hdA => hrel (dvd_mul_of_dvd_right hdb q) hdA
        exact mul_dvd_mul_left q (ih hb_ne hrel_b hb_AB')
    exact hufd hQ₁ hrel_PQ.symm ⟨R₁, by rw [← hcross, mul_comm]⟩
  rcases hQ₁_dvd_M with ⟨D₁, hM_eq'⟩
  have hM_eq : M = D₁ * Q₁ := by rw [hM_eq', mul_comm]
  have hR₁_eq : R₁ = D₁ * P₁ := by
    apply mul_right_cancel₀ hQ₁
    rw [hcross, hM_eq]; ring
  have hrel_D₁_R₂ : IsRelPrime D₁ R₂ := by
    intro d hdD hdR₂
    exact hprim d (hM_eq ▸ dvd_mul_of_dvd_left hdD Q₁) (hR₁_eq ▸ dvd_mul_of_dvd_left hdD P₁) hdR₂
  have hrel_PQ_F := isRelPrime_aeval_of_isPlanarKellerPair hK hrel_PQ
  have hrel_DR_F := isRelPrime_aeval_of_isPlanarKellerPair hK hrel_D₁_R₂
  rw [hM_eq, map_mul] at hπM
  rw [hR₁_eq, map_mul] at hπR₁
  rcases hπ_irr.prime.dvd_or_dvd hπM with hπD | hπQ
  · exact hπ_irr.not_isUnit (hrel_DR_F hπD hπR₂)
  · rcases hπ_irr.prime.dvd_or_dvd hπR₁ with hπD | hπP
    · exact hπ_irr.not_isUnit (hrel_DR_F hπD hπR₂)
    · exact hπ_irr.not_isUnit (hrel_PQ_F hπP hπQ)

/-! ### 2. All-Depth Branch-Curve Contraction Theorem (`Step B1`) -/

/-- If an irreducible polynomial `π ∈ L[x, y]` divides `J(F₁, F₂)` for `J ≠ 0`, then `π` divides
`f(F₁, F₂)` for at least one irreducible factor `f ∣ J` in `L[u₁, u₂]`. -/
theorem exists_irreducible_factor_of_dvd_aeval
    {L : Type*} [Field L]
    {F₁ F₂ J π : MvPolynomial (Fin 2) L}
    (hJ : J ≠ 0) (hπ_irr : Irreducible π)
    (hdvd : π ∣ MvPolynomial.aeval ![F₁, F₂] J) :
    ∃ f : MvPolynomial (Fin 2) L,
      Irreducible f ∧ f ∣ J ∧ π ∣ MvPolynomial.aeval ![F₁, F₂] f := by
  induction J using WfDvdMonoid.induction_on_irreducible with
  | zero => exact absurd rfl hJ
  | unit u hu =>
    have huF : IsUnit (MvPolynomial.aeval ![F₁, F₂] u) :=
      hu.map (MvPolynomial.aeval ![F₁, F₂]).toRingHom.toMonoidHom
    exact absurd (isUnit_of_dvd_unit hdvd huF) hπ_irr.not_isUnit
  | mul a q ha_ne hq_irr ih =>
    rw [map_mul] at hdvd
    rcases hπ_irr.prime.dvd_or_dvd hdvd with hπq | hπa
    · exact ⟨q, hq_irr, dvd_mul_right q a, hπq⟩
    · obtain ⟨f, hf_irr, hfa, hπf⟩ := ih ha_ne hπa
      exact ⟨f, hf_irr, dvd_mul_of_dvd_right hfa q, hπf⟩

private theorem bivHomog_sub_C {L : Type*} [Field L]
    (n : ℕ) (f : Polynomial L) (hf : f.natDegree ≤ n)
    {G₀ : MvPolynomial (Fin 2) L} (hG₀ : G₀ ≠ 0) (W₁ : MvPolynomial (Fin 2) L) (c : L) :
    bivHomog n (f - Polynomial.C c) G₀ W₁ =
      bivHomog n f G₀ W₁ - MvPolynomial.C c * G₀ ^ n := by
  let am := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 2) L)
    (FractionRing (MvPolynomial (Fin 2) L))
  have hdeg_sub : (f - Polynomial.C c).natDegree ≤ n :=
    le_trans (Polynomial.natDegree_sub_le f (Polynomial.C c)) (by simp [hf])
  have h1 := bivHomog_frac_eval n (f - Polynomial.C c) hdeg_sub hG₀ W₁
  have h2 := bivHomog_frac_eval n f hf hG₀ W₁
  dsimp only at h1 h2
  apply hinj
  change am (bivHomog n (f - Polynomial.C c) G₀ W₁) = am (bivHomog n f G₀ W₁ - MvPolynomial.C c * G₀ ^ n)
  rw [h1, map_sub am, h2, map_mul, map_pow, map_sub, Polynomial.aeval_C]
  have hC : am (MvPolynomial.C c) = algebraMap L _ c := by
    rw [IsScalarTower.algebraMap_apply L (MvPolynomial (Fin 2) L), MvPolynomial.algebraMap_eq]
  rw [hC]
  ring

/-- **All-Depth Branch-Curve Contraction Theorem (`Step B1`)**:
for any non-collinear primitive sweep `(p, q, u₀, v₀, au, bv)` over an algebraically closed
characteristic-zero field `L`, any arbitrary-depth `Ψ ∈ Cr₂(L)` with reduced inverse
`Ψ⁻¹ = (R₁ / M, R₂ / M)` (`M ≠ 0`), any planar Keller pair `(F₁, F₂)`, and any irreducible factor
`π ∣ Q_γ` with `¬ π ∣ G₀`, `¬ π ∣ M(F₁, F₂)` holds and there exist an irreducible factor
`f ∣ numJac M R₁ R₂` (`¬ f ∣ M`) and `w₀ : L` such that `π ∣ f(F₁, F₂)`,
`f ∣ R₁ - C (p(w₀)) * M`, `f ∣ R₂ - C (q(w₀)) * M`, and `π ∣ W₁ - C w₀ * G₀`. -/
theorem allDepth_Qgamma_prime_contracts_to_branchCurve
    {L : Type*} [Field L] [CharZero L] [IsAlgClosed L]
    {p q u₀ v₀ au bv : Polynomial L}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v₀ = q.derivative * u₀) (hu₀ : u₀ ≠ 0)
    (hbez : au * u₀ + bv * v₀ = 1)
    (Ψ : FractionRing (MvPolynomial (Fin 2) L) ≃ₐ[L] FractionRing (MvPolynomial (Fin 2) L))
    {M R₁ R₂ F₁ F₂ G₀ W₁ G₂ Q₂ Q_γ B_W₀ π : MvPolynomial (Fin 2) L}
    (hM : M ≠ 0)
    (hprim : ∀ d : MvPolynomial (Fin 2) L, d ∣ M → d ∣ R₁ → d ∣ R₂ → IsUnit d)
    (hΨ_inv0 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
        (X 0)) =
      algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) R₁ /
        algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) M)
    (hΨ_inv1 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
        (X 1)) =
      algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) R₂ /
        algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) M)
    (hK : IsPlanarKellerPair F₁ F₂)
    (hG₀ : G₀ ≠ 0)
    (hMF_G₂ : MvPolynomial.aeval ![F₁, F₂] M =
      G₀ ^ ((v₀ * p - u₀ * q).natDegree - max u₀.natDegree v₀.natDegree) * G₂)
    (hQ₂_GJ : Q₂ ∣ G₀ * MvPolynomial.aeval ![F₁, F₂] (numJac M R₁ R₂))
    (hQ₂_W : Q₂ = B_W₀ * Q_γ)
    (hcram_p :
      let d := (v₀ * p - u₀ * q).natDegree
      let m_uv := max u₀.natDegree v₀.natDegree
      let W₀ := u₀ * v₀.derivative - v₀ * u₀.derivative
      bivHomog m_uv u₀ G₀ W₁ * Q_γ =
        G₂ * bivHomog (d - 1 + m_uv - W₀.natDegree) p G₀ W₁ -
          G₀ ^ (2 * m_uv - 1 - W₀.natDegree) * MvPolynomial.aeval ![F₁, F₂] R₁)
    (hcram_q :
      let d := (v₀ * p - u₀ * q).natDegree
      let m_uv := max u₀.natDegree v₀.natDegree
      let W₀ := u₀ * v₀.derivative - v₀ * u₀.derivative
      bivHomog m_uv v₀ G₀ W₁ * Q_γ =
        G₂ * bivHomog (d - 1 + m_uv - W₀.natDegree) q G₀ W₁ -
          G₀ ^ (2 * m_uv - 1 - W₀.natDegree) * MvPolynomial.aeval ![F₁, F₂] R₂)
    (hπ_irr : Irreducible π) (hπ_Q : π ∣ Q_γ) (hπ_G₀ : ¬ π ∣ G₀) :
    ¬ (π ∣ MvPolynomial.aeval ![F₁, F₂] M) ∧
    ∃ (f : MvPolynomial (Fin 2) L) (w₀ : L),
      Irreducible f ∧ f ∣ numJac M R₁ R₂ ∧ ¬ (f ∣ M) ∧
      π ∣ MvPolynomial.aeval ![F₁, F₂] f ∧
      f ∣ R₁ - MvPolynomial.C (p.eval w₀) * M ∧
      f ∣ R₂ - MvPolynomial.C (q.eval w₀) * M ∧
      π ∣ W₁ - MvPolynomial.C w₀ * G₀ := by
  let d := (v₀ * p - u₀ * q).natDegree
  let m_uv := max u₀.natDegree v₀.natDegree
  let W₀ := u₀ * v₀.derivative - v₀ * u₀.derivative
  let n_pq := d - 1 + m_uv - W₀.natDegree
  let n_0 := 2 * m_uv - 1 - W₀.natDegree
  let M_F := MvPolynomial.aeval ![F₁, F₂] M
  let R₁_F := MvPolynomial.aeval ![F₁, F₂] R₁
  let R₂_F := MvPolynomial.aeval ![F₁, F₂] R₂
  obtain ⟨⟨hm_pos, hm_le⟩, _, ⟨_, hW₀_hi⟩, ⟨hp_deg_le, hq_deg_le⟩, _⟩ :=
    exact_velocity_wronskian_degree_laws hwr hpar hu₀ hbez
  have hexp_sum : (d - m_uv) + n_0 = n_pq := by
    dsimp only [n_pq, n_0, d, m_uv, W₀]; omega
  have hmul_p : G₀ ^ (d - m_uv) * bivHomog m_uv u₀ G₀ W₁ * Q_γ =
      M_F * bivHomog n_pq p G₀ W₁ - G₀ ^ n_pq * R₁_F := by
    have h1 := congrArg (fun z => G₀ ^ (d - m_uv) * z) hcram_p
    have hpow : G₀ ^ (d - m_uv) * G₀ ^ n_0 = G₀ ^ n_pq := by rw [← pow_add, hexp_sum]
    have hM_eq : G₀ ^ (d - m_uv) * G₂ = M_F := hMF_G₂.symm
    calc G₀ ^ (d - m_uv) * bivHomog m_uv u₀ G₀ W₁ * Q_γ
        = G₀ ^ (d - m_uv) * (bivHomog m_uv u₀ G₀ W₁ * Q_γ) := by ring
      _ = G₀ ^ (d - m_uv) * (G₂ * bivHomog n_pq p G₀ W₁ - G₀ ^ n_0 * R₁_F) := h1
      _ = (G₀ ^ (d - m_uv) * G₂) * bivHomog n_pq p G₀ W₁ -
            (G₀ ^ (d - m_uv) * G₀ ^ n_0) * R₁_F := by ring
      _ = M_F * bivHomog n_pq p G₀ W₁ - G₀ ^ n_pq * R₁_F := by rw [hM_eq, hpow]
  have hmul_q : G₀ ^ (d - m_uv) * bivHomog m_uv v₀ G₀ W₁ * Q_γ =
      M_F * bivHomog n_pq q G₀ W₁ - G₀ ^ n_pq * R₂_F := by
    have h1 := congrArg (fun z => G₀ ^ (d - m_uv) * z) hcram_q
    have hpow : G₀ ^ (d - m_uv) * G₀ ^ n_0 = G₀ ^ n_pq := by rw [← pow_add, hexp_sum]
    have hM_eq : G₀ ^ (d - m_uv) * G₂ = M_F := hMF_G₂.symm
    calc G₀ ^ (d - m_uv) * bivHomog m_uv v₀ G₀ W₁ * Q_γ
        = G₀ ^ (d - m_uv) * (bivHomog m_uv v₀ G₀ W₁ * Q_γ) := by ring
      _ = G₀ ^ (d - m_uv) * (G₂ * bivHomog n_pq q G₀ W₁ - G₀ ^ n_0 * R₂_F) := h1
      _ = (G₀ ^ (d - m_uv) * G₂) * bivHomog n_pq q G₀ W₁ -
            (G₀ ^ (d - m_uv) * G₀ ^ n_0) * R₂_F := by ring
      _ = M_F * bivHomog n_pq q G₀ W₁ - G₀ ^ n_pq * R₂_F := by rw [hM_eq, hpow]
  have hnot_π_MF : ¬ (π ∣ M_F) := by
    intro hπM
    have h1 : π ∣ G₀ ^ n_pq * R₁_F := by
      have hrew : G₀ ^ n_pq * R₁_F =
          M_F * bivHomog n_pq p G₀ W₁ - G₀ ^ (d - m_uv) * bivHomog m_uv u₀ G₀ W₁ * Q_γ := by
        linear_combination hmul_p
      rw [hrew]
      exact dvd_sub (dvd_mul_of_dvd_left hπM _) (dvd_mul_of_dvd_right hπ_Q _)
    have h2 : π ∣ G₀ ^ n_pq * R₂_F := by
      have hrew : G₀ ^ n_pq * R₂_F =
          M_F * bivHomog n_pq q G₀ W₁ - G₀ ^ (d - m_uv) * bivHomog m_uv v₀ G₀ W₁ * Q_γ := by
        linear_combination hmul_q
      rw [hrew]
      exact dvd_sub (dvd_mul_of_dvd_left hπM _) (dvd_mul_of_dvd_right hπ_Q _)
    have hπR₁ : π ∣ R₁_F :=
      (hπ_irr.prime.dvd_or_dvd h1).resolve_left (fun hp => hπ_G₀ (hπ_irr.prime.dvd_of_dvd_pow hp))
    have hπR₂ : π ∣ R₂_F :=
      (hπ_irr.prime.dvd_or_dvd h2).resolve_left (fun hp => hπ_G₀ (hπ_irr.prime.dvd_of_dvd_pow hp))
    exact not_common_dvd_cremona_inverse_pullback_of_isPlanarKellerPair hM hprim hK hπ_irr
      ⟨hπM, hπR₁, hπR₂⟩
  refine ⟨hnot_π_MF, ?_⟩
  have hπ_Q₂ : π ∣ Q₂ := hQ₂_W ▸ dvd_mul_of_dvd_right hπ_Q B_W₀
  have hπ_JF : π ∣ MvPolynomial.aeval ![F₁, F₂] (numJac M R₁ R₂) :=
    (hπ_irr.prime.dvd_or_dvd (dvd_trans hπ_Q₂ hQ₂_GJ)).resolve_left hπ_G₀
  obtain ⟨f, hf_irr, hfJ, hπ_fF⟩ :=
    exists_irreducible_factor_of_dvd_aeval
      (numJac_ne_zero_of_cremona Ψ hM hΨ_inv0 hΨ_inv1) hπ_irr hπ_JF
  have hfM : ¬ (f ∣ M) :=
    fun h => hnot_π_MF (dvd_trans hπ_fF (map_dvd (MvPolynomial.aeval ![F₁, F₂]) h))
  obtain ⟨U₀, V₀, hfR₁, hfR₂⟩ :=
    cremona_finite_contraction_of_irreducible_dvd_numJac Ψ hf_irr hfJ hfM hΨ_inv0 hΨ_inv1
  have hπ_sub₁ : π ∣ R₁_F - MvPolynomial.C U₀ * M_F := by
    have hev : MvPolynomial.aeval ![F₁, F₂] (R₁ - MvPolynomial.C U₀ * M) =
        R₁_F - MvPolynomial.C U₀ * M_F := by
      simp [R₁_F, M_F, MvPolynomial.algebraMap_eq]
    rw [← hev]
    exact dvd_trans hπ_fF (map_dvd (MvPolynomial.aeval ![F₁, F₂]) hfR₁)
  have hπ_sub₂ : π ∣ R₂_F - MvPolynomial.C V₀ * M_F := by
    have hev : MvPolynomial.aeval ![F₁, F₂] (R₂ - MvPolynomial.C V₀ * M) =
        R₂_F - MvPolynomial.C V₀ * M_F := by
      simp [R₂_F, M_F, MvPolynomial.algebraMap_eq]
    rw [← hev]
    exact dvd_trans hπ_fF (map_dvd (MvPolynomial.aeval ![F₁, F₂]) hfR₂)
  have hπ_bhp : π ∣ bivHomog n_pq (p - Polynomial.C U₀) G₀ W₁ := by
    have hprod : M_F * bivHomog n_pq (p - Polynomial.C U₀) G₀ W₁ =
        G₀ ^ (d - m_uv) * bivHomog m_uv u₀ G₀ W₁ * Q_γ +
          G₀ ^ n_pq * (R₁_F - MvPolynomial.C U₀ * M_F) := by
      rw [bivHomog_sub_C n_pq p hp_deg_le hG₀ W₁ U₀]
      linear_combination -hmul_p
    have hdvd : π ∣ M_F * bivHomog n_pq (p - Polynomial.C U₀) G₀ W₁ := by
      rw [hprod]
      exact dvd_add (dvd_mul_of_dvd_right hπ_Q _) (dvd_mul_of_dvd_right hπ_sub₁ _)
    exact (hπ_irr.prime.dvd_or_dvd hdvd).resolve_left hnot_π_MF
  have hπ_bhq : π ∣ bivHomog n_pq (q - Polynomial.C V₀) G₀ W₁ := by
    have hprod : M_F * bivHomog n_pq (q - Polynomial.C V₀) G₀ W₁ =
        G₀ ^ (d - m_uv) * bivHomog m_uv v₀ G₀ W₁ * Q_γ +
          G₀ ^ n_pq * (R₂_F - MvPolynomial.C V₀ * M_F) := by
      rw [bivHomog_sub_C n_pq q hq_deg_le hG₀ W₁ V₀]
      linear_combination -hmul_q
    have hdvd : π ∣ M_F * bivHomog n_pq (q - Polynomial.C V₀) G₀ W₁ := by
      rw [hprod]
      exact dvd_add (dvd_mul_of_dvd_right hπ_Q _) (dvd_mul_of_dvd_right hπ_sub₂ _)
    exact (hπ_irr.prime.dvd_or_dvd hdvd).resolve_left hnot_π_MF
  have hex_w₀ : ∃ w₀ : L, π ∣ W₁ - MvPolynomial.C w₀ * G₀ := by
    have hextract : ∀ (g : Polynomial L), g ≠ 0 → g.natDegree ≤ n_pq →
        π ∣ bivHomog n_pq g G₀ W₁ → ∃ w₀ : L, π ∣ W₁ - MvPolynomial.C w₀ * G₀ := by
      intro g hg hdeg hdvd
      rw [bivHomog_raise_deg hdeg le_rfl G₀ W₁] at hdvd
      have hdvd' : π ∣ bivHomog g.natDegree g G₀ W₁ :=
        (hπ_irr.prime.dvd_or_dvd hdvd).resolve_left
          (fun hp => hπ_G₀ (hπ_irr.prime.dvd_of_dvd_pow hp))
      exact exists_const_ratio_of_dvd_bivHomog_algClosed hπ_irr hπ_G₀ hg hdvd'
    by_cases hpU : p - Polynomial.C U₀ ≠ 0
    · have hp_le' : (p - Polynomial.C U₀).natDegree ≤ n_pq := by
        refine le_trans (Polynomial.natDegree_sub_le p (Polynomial.C U₀)) ?_
        rw [Polynomial.natDegree_C, Nat.max_zero]
        exact hp_deg_le
      exact hextract _ hpU hp_le' hπ_bhp
    · push Not at hpU
      have hqV : q - Polynomial.C V₀ ≠ 0 := by
        intro hq0
        have hp_eq : p = Polynomial.C U₀ := sub_eq_zero.mp hpU
        have hq_eq : q = Polynomial.C V₀ := sub_eq_zero.mp hq0
        apply hwr
        simp [hp_eq, hq_eq]
      have hq_le' : (q - Polynomial.C V₀).natDegree ≤ n_pq := by
        refine le_trans (Polynomial.natDegree_sub_le q (Polynomial.C V₀)) ?_
        rw [Polynomial.natDegree_C, Nat.max_zero]
        exact hq_deg_le
      exact hextract _ hqV hq_le' hπ_bhq
  obtain ⟨w₀, hπ_w₀⟩ := hex_w₀
  have heval_eq : ∀ (g : Polynomial L) (c : L), g.natDegree ≤ n_pq →
      π ∣ bivHomog n_pq (g - Polynomial.C c) G₀ W₁ → c = g.eval w₀ := by
    intro g c hdeg hdvd_sub
    rw [bivHomog_sub_C n_pq g hdeg hG₀ W₁ c] at hdvd_sub
    have hmod : π ∣ bivHomog n_pq g G₀ W₁ - MvPolynomial.C (g.eval w₀) * G₀ ^ n_pq :=
      dvd_trans hπ_w₀ (bivHomog_mod_linear_factor n_pq g hdeg G₀ W₁ w₀)
    have hdiff : π ∣ MvPolynomial.C (g.eval w₀ - c) * G₀ ^ n_pq := by
      have hrew : MvPolynomial.C (g.eval w₀ - c) * G₀ ^ n_pq =
          (bivHomog n_pq g G₀ W₁ - MvPolynomial.C c * G₀ ^ n_pq) -
            (bivHomog n_pq g G₀ W₁ - MvPolynomial.C (g.eval w₀) * G₀ ^ n_pq) := by
        rw [map_sub]; ring
      rw [hrew]
      exact dvd_sub hdvd_sub hmod
    have hC_dvd : π ∣ MvPolynomial.C (g.eval w₀ - c) :=
      (hπ_irr.prime.dvd_or_dvd hdiff).resolve_right
        (fun hp => hπ_G₀ (hπ_irr.prime.dvd_of_dvd_pow hp))
    by_contra hne
    have hne' : g.eval w₀ - c ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    exact hπ_irr.not_isUnit (isUnit_of_dvd_unit hC_dvd ((isUnit_iff_ne_zero.mpr hne').map MvPolynomial.C))
  have hU₀ := heval_eq p U₀ hp_deg_le hπ_bhp
  have hV₀ := heval_eq q V₀ hq_deg_le hπ_bhq
  subst hU₀ hV₀
  exact ⟨f, w₀, hf_irr, hfJ, hfM, hπ_fF, hfR₁, hfR₂, hπ_w₀⟩

/-! ### 3. Bivariate Characteristic-Zero `Squarefree` Base-Change -/

/-- Coprimality in `K[u₁, u₂]` is preserved under arbitrary field extensions `iKL : K →+* L`. -/
theorem isRelPrime_mvPoly_map_of_isRelPrime
    {K L : Type*} [Field K] [Field L] (iKL : K →+* L)
    {Q₁ Q₂ : MvPolynomial (Fin 2) K} (hQ : IsRelPrime Q₁ Q₂) :
    IsRelPrime (MvPolynomial.map iKL Q₁) (MvPolynomial.map iKL Q₂) := by
  obtain ⟨⟨A₁, B₁, R₁, hR₁_ne, hEq₁⟩, ⟨A₂, B₂, R₂, hR₂_ne, hEq₂⟩⟩ :=
    exists_univariate_eliminants_of_isRelPrime hQ
  intro d hd₁ hd₂
  by_contra hd_nu
  have hinj_KL : Function.Injective (MvPolynomial.map iKL : MvPolynomial (Fin 2) K →+* MvPolynomial (Fin 2) L) :=
    MvPolynomial.map_injective iKL iKL.injective
  have hd_ne : d ≠ 0 := by
    rintro rfl
    rw [zero_dvd_iff] at hd₁ hd₂
    have h1 : Q₁ = 0 := hinj_KL (hd₁.trans (map_zero _).symm)
    have h2 : Q₂ = 0 := hinj_KL (hd₂.trans (map_zero _).symm)
    subst h1 h2
    exact not_isUnit_zero (hQ dvd_rfl dvd_rfl)
  let Lbar := AlgebraicClosure L
  let ι : L →+* Lbar := algebraMap L Lbar
  let jKL : K →+* Lbar := ι.comp iKL
  have hinj_L : Function.Injective (MvPolynomial.map ι : MvPolynomial (Fin 2) L →+* MvPolynomial (Fin 2) Lbar) :=
    MvPolynomial.map_injective ι ι.injective
  have hdbar_ne : MvPolynomial.map ι d ≠ 0 :=
    fun h0 => hd_ne (hinj_L (h0.trans (map_zero _).symm))
  have hdbar_nu : ¬ IsUnit (MvPolynomial.map ι d) := by
    intro hu
    rw [MvPolynomial.isUnit_iff_eq_C_of_isReduced] at hu
    rcases hu with ⟨cL, _, hcL_eq⟩
    have hd_eq_C : d = MvPolynomial.C (MvPolynomial.constantCoeff d) := by
      apply hinj_L
      rw [hcL_eq, MvPolynomial.map_C]
      have h0 := congrArg MvPolynomial.constantCoeff hcL_eq
      rw [MvPolynomial.constantCoeff_map, MvPolynomial.constantCoeff_C] at h0
      rw [← h0]
    have hc0 : MvPolynomial.constantCoeff d ≠ 0 :=
      fun h0 => hd_ne (by rw [hd_eq_C, h0, map_zero])
    exact hd_nu (hd_eq_C ▸ (Ne.isUnit hc0).map MvPolynomial.C)
  obtain ⟨π, hπ_irr, hπ_d⟩ := WfDvdMonoid.exists_irreducible_factor hdbar_nu hdbar_ne
  have hπ₁ : π ∣ MvPolynomial.map jKL Q₁ := by
    have hmap : MvPolynomial.map ι (MvPolynomial.map iKL Q₁) = MvPolynomial.map jKL Q₁ :=
      MvPolynomial.map_map iKL ι Q₁
    rw [← hmap]; exact dvd_trans hπ_d (map_dvd (MvPolynomial.map ι) hd₁)
  have hπ₂ : π ∣ MvPolynomial.map jKL Q₂ := by
    have hmap : MvPolynomial.map ι (MvPolynomial.map iKL Q₂) = MvPolynomial.map jKL Q₂ :=
      MvPolynomial.map_map iKL ι Q₂
    rw [← hmap]; exact dvd_trans hπ_d (map_dvd (MvPolynomial.map ι) hd₂)
  have hπ_R₁ : π ∣ Polynomial.aeval (X (0 : Fin 2) : MvPolynomial (Fin 2) Lbar) (R₁.map jKL) := by
    have heq := congrArg (MvPolynomial.map jKL) hEq₁
    rw [map_add, map_mul, map_mul, map_aeval_X_poly_ringHom] at heq
    rw [← heq]
    exact dvd_add (dvd_mul_of_dvd_right hπ₁ _) (dvd_mul_of_dvd_right hπ₂ _)
  have hπ_R₂ : π ∣ Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) Lbar) (R₂.map jKL) := by
    have heq := congrArg (MvPolynomial.map jKL) hEq₂
    rw [map_add, map_mul, map_mul, map_aeval_X_poly_ringHom] at heq
    rw [← heq]
    exact dvd_add (dvd_mul_of_dvd_right hπ₁ _) (dvd_mul_of_dvd_right hπ₂ _)
  have hR₁_ne' : R₁.map jKL ≠ 0 :=
    fun h0 => hR₁_ne (Polynomial.map_injective jKL jKL.injective (h0.trans (Polynomial.map_zero _).symm))
  have hR₂_ne' : R₂.map jKL ≠ 0 :=
    fun h0 => hR₂_ne (Polynomial.map_injective jKL jKL.injective (h0.trans (Polynomial.map_zero _).symm))
  obtain ⟨α, hα⟩ := exists_dvd_sub_C_of_prime_dvd_aeval hπ_irr.prime hR₁_ne' hπ_R₁
  obtain ⟨β, hβ⟩ := exists_dvd_sub_C_of_prime_dvd_aeval hπ_irr.prime hR₂_ne' hπ_R₂
  have hπ_jb := dvd_jacobianBracket_of_dvd_sub_C hα hβ
  have hjb_one : jacobianBracket (X 0 : MvPolynomial (Fin 2) Lbar) (X 1) = 1 := by
    unfold jacobianBracket; simp [pderiv_X]
  rw [hjb_one] at hπ_jb
  exact hπ_irr.not_isUnit (isUnit_of_dvd_one hπ_jb)

/-- Squarefreeness in `K[u₁, u₂]` (`[Field K] [CharZero K]`) is preserved under arbitrary field
extensions `iKL : K →+* L`. -/
theorem squarefree_mvPoly_map_of_squarefree_charZero
    {K L : Type*} [Field K] [CharZero K] [Field L] (iKL : K →+* L)
    {P : MvPolynomial (Fin 2) K} (hP : Squarefree P) :
    Squarefree (MvPolynomial.map iKL P) := by
  have hsq_irr : ∀ {q : MvPolynomial (Fin 2) K}, Irreducible q →
      Squarefree (MvPolynomial.map iKL q) := by
    intro q hq r hr
    have hq_td : 0 < q.totalDegree := by
      by_contra hle
      have htd0 : q.totalDegree = 0 := Nat.eq_zero_of_not_pos hle
      have hqc := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp htd0
      have hc : q.coeff 0 ≠ 0 := fun h0 => hq.ne_zero (by rw [hqc, h0, map_zero])
      exact hq.not_isUnit (hqc ▸ (Ne.isUnit hc).map MvPolynomial.C)
    have hcop_deriv : ∀ {idx : Fin 2}, pderiv idx q ≠ 0 → IsRelPrime q (pderiv idx q) := by
      intro idx hdi
      refine (Irreducible.isRelPrime_iff_not_dvd hq).mpr ?_
      rintro ⟨Q, hQ⟩
      have hQ_ne : Q ≠ 0 := fun h0 => hdi (by simp [hQ, h0])
      have hlt := totalDegree_pderiv_lt_of_ne_zero hdi
      have htd_mul := MvPolynomial.totalDegree_mul_of_isDomain hq.ne_zero hQ_ne
      rw [← hQ] at htd_mul
      omega
    rcases hr with ⟨s, hs⟩
    have hr_q : r ∣ MvPolynomial.map iKL q := ⟨r * s, by linear_combination hs⟩
    have hr_pderiv : ∀ idx : Fin 2, r ∣ pderiv idx (MvPolynomial.map iKL q) := by
      intro idx
      rw [hs, Derivation.leibniz, Derivation.leibniz]
      simp only [smul_eq_mul]
      exact ⟨(pderiv idx r * 2) * s + r * pderiv idx s, by ring⟩
    rcases exists_pderiv_ne_zero_of_totalDegree_pos hq_td with hd0 | hd1
    · have hrel := isRelPrime_mvPoly_map_of_isRelPrime iKL (hcop_deriv hd0)
      rw [← pderiv_map_ringHom] at hrel
      exact hrel hr_q (hr_pderiv 0)
    · have hrel := isRelPrime_mvPoly_map_of_isRelPrime iKL (hcop_deriv hd1)
      rw [← pderiv_map_ringHom] at hrel
      exact hrel hr_q (hr_pderiv 1)
  have hsq_mul : ∀ {A B : MvPolynomial (Fin 2) L},
      Squarefree A → Squarefree B → IsRelPrime A B → Squarefree (A * B) := by
    intro A B hA hB hrel r hr
    by_contra hr_nu
    have hA_ne : A ≠ 0 := fun h0 => not_squarefree_zero (h0 ▸ hA)
    have hB_ne : B ≠ 0 := fun h0 => not_squarefree_zero (h0 ▸ hB)
    have hr_ne : r ≠ 0 := by
      rintro rfl
      exact mul_ne_zero hA_ne hB_ne (zero_dvd_iff.mp (by simpa using hr))
    obtain ⟨ϖ, hϖ_irr, hϖ_r⟩ := WfDvdMonoid.exists_irreducible_factor hr_nu hr_ne
    have hϖ_sq : ϖ * ϖ ∣ A * B := dvd_trans (mul_dvd_mul hϖ_r hϖ_r) hr
    have hϖ_ab : ϖ ∣ A * B := dvd_trans ⟨ϖ, by ring⟩ hϖ_sq
    rcases hϖ_irr.prime.dvd_or_dvd hϖ_ab with hϖA | hϖB
    · have hnϖB : ¬ (ϖ ∣ B) := fun hϖB => hϖ_irr.not_isUnit (hrel hϖA hϖB)
      rcases hϖA with ⟨A', rfl⟩
      have hϖ_rem : ϖ ∣ A' * B :=
        (mul_dvd_mul_iff_left hϖ_irr.ne_zero).mp (by simpa [mul_assoc] using hϖ_sq)
      have hϖA' : ϖ ∣ A' := (hϖ_irr.prime.dvd_or_dvd hϖ_rem).resolve_right hnϖB
      exact hϖ_irr.not_isUnit (hA ϖ (mul_dvd_mul_left ϖ hϖA'))
    · have hnϖA : ¬ (ϖ ∣ A) := fun hϖA => hϖ_irr.not_isUnit (hrel hϖA hϖB)
      rcases hϖB with ⟨B', rfl⟩
      have hϖ_rem : ϖ ∣ A * B' :=
        (mul_dvd_mul_iff_left hϖ_irr.ne_zero).mp (by simpa [mul_left_comm, mul_assoc] using hϖ_sq)
      have hϖB' : ϖ ∣ B' := (hϖ_irr.prime.dvd_or_dvd hϖ_rem).resolve_left hnϖA
      exact hϖ_irr.not_isUnit (hB ϖ (mul_dvd_mul_left ϖ hϖB'))
  revert hP
  refine WfDvdMonoid.induction_on_irreducible P ?_ ?_ ?_
  · intro h0; exact False.elim (not_squarefree_zero h0)
  · intro u hu _; exact (hu.map (MvPolynomial.map iKL).toMonoidHom).squarefree
  · intro b q _ hq ih hqb
    have hsq_b : Squarefree b := Squarefree.of_mul_right hqb
    have hrel_qb : IsRelPrime q b := by
      intro d hdq hdb
      by_contra hd_nu
      have hassoc : Associated q d := (hq.dvd_iff.mp hdq).resolve_left hd_nu
      exact hq.not_isUnit (hqb q (mul_dvd_mul_left q (dvd_trans hassoc.dvd hdb)))
    rw [map_mul]
    exact hsq_mul (hsq_irr hq) (ih hsq_b) (isRelPrime_mvPoly_map_of_isRelPrime iKL hrel_qb)

/-! ### 4. All-Depth Polynomial-Inverse Post-Cremona Exclusions & Cross-Fibration 3-Stage Witness -/

/-- Over an algebraically closed characteristic-zero field `L`, any two-sided Cremona Keller
candidate `F = Ψ ∘ T ∘ Φ` with polynomial inverse `Ψ⁻¹(u₁, u₂) = (R₁, R₂)` (`M = 1`) forces
`Φ(γ) = Γ ∈ L[x, y]`, `Φ(w) = W ∈ L[x, y]`, and a guaranteed irreducible factor `π₀ ∣ Γ`
together with an irreducible `f ∣ [R₁, R₂]` and `w₀ : L` satisfying
`f ∣ R₁ - C (p(w₀))`, `f ∣ R₂ - C (q(w₀))`, and `π₀ ∣ W - C w₀`. -/
private theorem allDepth_polyInverse_algClosed_obstruction
    {L : Type*} [Field L] [CharZero L] [IsAlgClosed L]
    {p q u₀ v₀ au bv : Polynomial L}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v₀ = q.derivative * u₀) (hu₀ : u₀ ≠ 0)
    (hbez : au * u₀ + bv * v₀ = 1)
    (φ Ψ : FractionRing (MvPolynomial (Fin 2) L) ≃ₐ[L] FractionRing (MvPolynomial (Fin 2) L))
    {R₁ R₂ F₁ F₂ : MvPolynomial (Fin 2) L}
    (hΨ0 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
        (X 0)) =
      algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) R₁)
    (hΨ1 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
        (X 1)) =
      algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) R₂)
    (hF₁ : algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) F₁ =
      φ (sweepFieldEmbedding hwr hpar hu₀
        (Ψ (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 0)))))
    (hF₂ : algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) F₂ =
      φ (sweepFieldEmbedding hwr hpar hu₀
        (Ψ (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 1)))))
    (hK : IsPlanarKellerPair F₁ F₂) :
    ∃ (π₀ f : MvPolynomial (Fin 2) L) (w₀ : L),
      Irreducible π₀ ∧ Irreducible f ∧
      f ∣ jacobianBracket R₁ R₂ ∧
      f ∣ R₁ - MvPolynomial.C (p.eval w₀) ∧
      f ∣ R₂ - MvPolynomial.C (q.eval w₀) ∧
      π₀ * π₀ ∣ MvPolynomial.aeval ![F₁, F₂] (jacobianBracket R₁ R₂) := by
  let am := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 2) L)
    (FractionRing (MvPolynomial (Fin 2) L))
  have hΨ0' : Ψ.symm (am (X 0)) = am R₁ / am 1 := by rw [map_one, div_one]; exact hΨ0
  have hΨ1' : Ψ.symm (am (X 1)) = am R₂ / am 1 := by rw [map_one, div_one]; exact hΨ1
  obtain ⟨W₁, G₀, hG₀, hrel_WG, hφ_w⟩ := exists_relPrime_div_rep (φ (am (X 1)))
  obtain ⟨⟨_, hm_le⟩, _, ⟨hW₀_lo, _⟩, _, _⟩ :=
    exact_velocity_wronskian_degree_laws hwr hpar hu₀ hbez
  obtain ⟨G₂, Q₂, Q_γ, ⟨hMF_G₂, _⟩, _, _, hQ₂_pull, _, hQ₂_GJ, ⟨hQ₂_W, hQγ_ne, _, _⟩,
      ⟨hcram_p, hcram_q⟩⟩ :=
    universal_reduced_sweepEliminant_cramer_bezout
      hwr hpar hu₀ hbez φ Ψ one_ne_zero hΨ0' hΨ1' hF₁ hF₂ hK hG₀ hrel_WG.symm hφ_w
  have hMF_one : MvPolynomial.aeval ![F₁, F₂] (1 : MvPolynomial (Fin 2) L) = 1 := map_one _
  have hG₀_unit : IsUnit G₀ := by
    have hpos : 1 ≤ (v₀ * p - u₀ * q).natDegree - max u₀.natDegree v₀.natDegree := by omega
    have hdvd_pow : G₀ ∣ G₀ ^ ((v₀ * p - u₀ * q).natDegree - max u₀.natDegree v₀.natDegree) :=
      dvd_pow_self G₀ (by omega)
    have hdvd_one : G₀ ∣ 1 := by
      rw [← hMF_one, hMF_G₂]
      exact dvd_mul_of_dvd_left hdvd_pow G₂
    exact isUnit_of_dvd_one hdvd_one
  let W₀ := u₀ * v₀.derivative - v₀ * u₀.derivative
  let m_uv := max u₀.natDegree v₀.natDegree
  have hW₀_ne : W₀ ≠ 0 := velocity_wronskian_ne_zero hwr hpar hu₀
  have hpull_γ := reducedEliminant_Qgamma_pullback_eq φ hW₀_ne (by omega) hG₀ hφ_w hQ₂_W hQ₂_pull
  dsimp only at hpull_γ
  rw [hMF_one, map_one, map_one, mul_one] at hpull_γ
  have hQγ_nu : ¬ IsUnit Q_γ := by
    intro hQu
    have htot_u : IsUnit (Q_γ * G₀ ^ (W₀.natDegree - (m_uv - 1))) :=
      hQu.mul (hG₀_unit.pow _)
    rcases exists_eq_C_of_isUnit_mvPoly htot_u with ⟨c_tot, hc_ne, htot_eq⟩
    rw [htot_eq] at hpull_γ
    have hC_alg : am (MvPolynomial.C c_tot) = algebraMap L _ c_tot := by
      rw [IsScalarTower.algebraMap_apply L (MvPolynomial (Fin 2) L), MvPolynomial.algebraMap_eq]
    rw [hC_alg, AlgEquiv.commutes, ← hC_alg, ← map_neg] at hpull_γ
    have hpoly : MvPolynomial.C c_tot = -(X 0 : MvPolynomial (Fin 2) L) := hinj hpull_γ
    have hcc := congrArg MvPolynomial.constantCoeff hpoly
    simp at hcc
    exact hc_ne hcc
  obtain ⟨π₀, hπ₀_irr, hπ₀_Q⟩ := WfDvdMonoid.exists_irreducible_factor hQγ_nu hQγ_ne
  have hπ₀_G₀ : ¬ (π₀ ∣ G₀) :=
    fun h => hπ₀_irr.not_isUnit (isUnit_of_dvd_unit h hG₀_unit)
  have hprim1 : ∀ d : MvPolynomial (Fin 2) L, d ∣ 1 → d ∣ R₁ → d ∣ R₂ → IsUnit d :=
    fun _ hd _ _ => isUnit_of_dvd_one hd
  obtain ⟨_, f, w₀, hf_irr, hfJ, _, _, hfR₁, hfR₂, hπ₀_w₀⟩ :=
    allDepth_Qgamma_prime_contracts_to_branchCurve
      hwr hpar hu₀ hbez Ψ one_ne_zero hprim1 hΨ0' hΨ1' hK hG₀
      hMF_G₂ hQ₂_GJ hQ₂_W hcram_p hcram_q hπ₀_irr hπ₀_Q hπ₀_G₀
  have hnumJac1 : numJac (1 : MvPolynomial (Fin 2) L) R₁ R₂ = jacobianBracket R₁ R₂ := by
    unfold numJac jacobianBracket; simp
  rw [hnumJac1] at hfJ
  rw [mul_one] at hfR₁ hfR₂
  rcases exists_eq_C_of_isUnit_mvPoly hG₀_unit with ⟨c₀, hc₀_ne, hG₀_eq⟩
  let W : MvPolynomial (Fin 2) L := MvPolynomial.C c₀⁻¹ * W₁
  let Γ : MvPolynomial (Fin 2) L := -(Q_γ * G₀ ^ (W₀.natDegree - (m_uv - 1)))
  have hφ_X0 : φ (am (X 0)) = am Γ := by
    apply φ.symm.injective
    rw [AlgEquiv.symm_apply_apply]
    dsimp only [Γ]
    rw [map_neg, map_neg, hpull_γ, neg_neg]
  have hφ_X1 : φ (am (X 1)) = am W := by
    rw [hφ_w, hG₀_eq]
    dsimp only [W]
    rw [map_mul]
    have hc_am : ∀ a : L, am (MvPolynomial.C a) = algebraMap L _ a := fun a => by
      rw [IsScalarTower.algebraMap_apply L (MvPolynomial (Fin 2) L), MvPolynomial.algebraMap_eq]
    rw [hc_am, hc_am, map_inv₀, inv_mul_eq_div]
  have hφ_poly : ∀ P : MvPolynomial (Fin 2) L, φ (am P) = am (MvPolynomial.aeval ![Γ, W] P) := by
    let hom1 : MvPolynomial (Fin 2) L →ₐ[L] FractionRing (MvPolynomial (Fin 2) L) :=
      φ.toAlgHom.comp (IsScalarTower.toAlgHom L (MvPolynomial (Fin 2) L) _)
    let hom2 : MvPolynomial (Fin 2) L →ₐ[L] FractionRing (MvPolynomial (Fin 2) L) :=
      (IsScalarTower.toAlgHom L (MvPolynomial (Fin 2) L) _).comp (MvPolynomial.aeval ![Γ, W])
    have heq : hom1 = hom2 := by
      apply MvPolynomial.algHom_ext; intro i
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
      · simpa [hom1, hom2, am] using hφ_X0
      · simpa [hom1, hom2, am] using hφ_X1
    exact fun P => congrArg (fun ψ => ψ P) heq
  have hF_comp : ∀ Q : MvPolynomial (Fin 2) L,
      am (MvPolynomial.aeval ![F₁, F₂] Q) = φ (sweepFieldEmbedding hwr hpar hu₀ (Ψ (am Q))) := by
    let hom1 : MvPolynomial (Fin 2) L →ₐ[L] FractionRing (MvPolynomial (Fin 2) L) :=
      (IsScalarTower.toAlgHom L (MvPolynomial (Fin 2) L) _).comp (MvPolynomial.aeval ![F₁, F₂])
    let hom2 : MvPolynomial (Fin 2) L →ₐ[L] FractionRing (MvPolynomial (Fin 2) L) :=
      φ.toAlgHom.comp ((sweepFieldEmbedding hwr hpar hu₀).comp
        (Ψ.toAlgHom.comp (IsScalarTower.toAlgHom L (MvPolynomial (Fin 2) L) _)))
    have heq : hom1 = hom2 := by
      apply MvPolynomial.algHom_ext; intro i
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
      · simpa [hom1, hom2, am] using hF₁
      · simpa [hom1, hom2, am] using hF₂
    exact fun Q => congrArg (fun ψ => ψ Q) heq
  have hR₁_GW : MvPolynomial.aeval ![F₁, F₂] R₁ = MvPolynomial.aeval ![Γ, W] (sweepT₁ p u₀) := by
    apply hinj
    have hΨR₁ : Ψ (am R₁) = am (X 0) := by rw [← hΨ0, AlgEquiv.apply_symm_apply]
    rw [hF_comp R₁, hΨR₁, sweepFieldEmbedding_algebraMap, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, hφ_poly]
  have hR₂_GW : MvPolynomial.aeval ![F₁, F₂] R₂ = MvPolynomial.aeval ![Γ, W] (sweepT₂ q v₀) := by
    apply hinj
    have hΨR₂ : Ψ (am R₂) = am (X 1) := by rw [← hΨ1, AlgEquiv.apply_symm_apply]
    rw [hF_comp R₂, hΨR₂, sweepFieldEmbedding_algebraMap, MvPolynomial.aeval_X,
      Matrix.cons_val_one, Matrix.cons_val_zero, hφ_poly]
  have hjb_eq : MvPolynomial.aeval ![F₁, F₂] (jacobianBracket R₁ R₂) * jacobianBracket F₁ F₂ =
      Γ * MvPolynomial.aeval ![Γ, W]
          (Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) L) W₀) *
        jacobianBracket Γ W := by
    have h1 := congrArg₂ jacobianBracket hR₁_GW hR₂_GW
    rw [jacobianBracket_aeval, jacobianBracket_aeval, jacobianBracket_sweep hpar,
      map_mul, MvPolynomial.aeval_X, Matrix.cons_val_zero] at h1
    exact h1
  have hπ₀_Γ : π₀ ∣ Γ := by
    dsimp only [Γ]
    exact (dvd_mul_of_dvd_left hπ₀_Q _).neg_right
  have hπ₀_W : π₀ ∣ W - MvPolynomial.C w₀ := by
    have hrew : W - MvPolynomial.C w₀ = MvPolynomial.C c₀⁻¹ * (W₁ - MvPolynomial.C w₀ * G₀) := by
      dsimp only [W]
      rw [hG₀_eq]
      calc MvPolynomial.C c₀⁻¹ * W₁ - MvPolynomial.C w₀
          = MvPolynomial.C c₀⁻¹ * W₁ - MvPolynomial.C w₀ * MvPolynomial.C (c₀⁻¹ * c₀) := by
            rw [inv_mul_cancel₀ hc₀_ne, map_one, mul_one]
        _ = MvPolynomial.C c₀⁻¹ * (W₁ - MvPolynomial.C w₀ * MvPolynomial.C c₀) := by
            rw [map_mul]; ring
    rw [hrew]
    exact dvd_mul_of_dvd_right hπ₀_w₀ _
  have hπ₀_jbGW : π₀ ∣ jacobianBracket Γ W := by
    have hπ₀_Γ0 : π₀ ∣ Γ - MvPolynomial.C (0 : L) := by rw [map_zero, sub_zero]; exact hπ₀_Γ
    exact dvd_jacobianBracket_of_dvd_sub_C hπ₀_Γ0 hπ₀_W
  have hsq_rhs : π₀ * π₀ ∣
      MvPolynomial.aeval ![F₁, F₂] (jacobianBracket R₁ R₂) * jacobianBracket F₁ F₂ := by
    rw [hjb_eq]
    have hrew : Γ * MvPolynomial.aeval ![Γ, W]
          (Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) L) W₀) *
        jacobianBracket Γ W =
      (Γ * jacobianBracket Γ W) *
        MvPolynomial.aeval ![Γ, W]
          (Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) L) W₀) := by ring
    rw [hrew]
    exact dvd_mul_of_dvd_left (mul_dvd_mul hπ₀_Γ hπ₀_jbGW) _
  rcases hK with ⟨uK, huK⟩
  rw [huK] at hsq_rhs
  have huK_unit : IsUnit (MvPolynomial.C (uK : L) : MvPolynomial (Fin 2) L) :=
    uK.isUnit.map MvPolynomial.C.toMonoidHom
  rcases huK_unit with ⟨vU, hvU⟩
  rcases hsq_rhs with ⟨H, hH⟩
  have hsq_JF : π₀ * π₀ ∣ MvPolynomial.aeval ![F₁, F₂] (jacobianBracket R₁ R₂) := by
    refine ⟨H * ↑vU⁻¹, ?_⟩
    have hmul := congrArg (fun z => z * (↑vU⁻¹ : MvPolynomial (Fin 2) L)) hH
    rw [← hvU, mul_assoc, Units.mul_inv, mul_one] at hmul
    linear_combination hmul
  exact ⟨π₀, f, w₀, hπ₀_irr, hf_irr, hfJ, hfR₁, hfR₂, hsq_JF⟩

/-- **All-Depth Exclusion of Polynomial-Inverse Post-Cremona Maps Disjoint from the Base Curve**:
over any characteristic-zero field `K`, if `Ψ ∈ Cr₂(K)` has polynomial inverse
`Ψ⁻¹(u₁, u₂) = (R₁, R₂)` whose contracted curves over `L = AlgebraicClosure K` never land on
`(p(w₀), q(w₀)) ∈ 𝒦(L)`, then for **100% of arbitrary-depth pre-Cremona maps `Φ ∈ Cr₂(K)`**,
`F = Ψ ∘ T ∘ Φ` is **never** a planar Keller pair. -/
theorem not_isPlanarKellerPair_of_allDepth_polyInverse_disjoint_branchCurve
    {K : Type*} [Field K] [CharZero K]
    {p q u v : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0)
    (φ Ψ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    {R₁ R₂ F₁ F₂ : MvPolynomial (Fin 2) K}
    (hΨ0 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
        (X 0)) =
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) R₁)
    (hΨ1 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
        (X 1)) =
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) R₂)
    (hdisj :
      let iKL := algebraMap K (AlgebraicClosure K)
      ∀ (f : MvPolynomial (Fin 2) (AlgebraicClosure K)) (w₀ : AlgebraicClosure K),
        Irreducible f →
        f ∣ jacobianBracket (MvPolynomial.map iKL R₁) (MvPolynomial.map iKL R₂) →
        ¬ (f ∣ MvPolynomial.map iKL R₁ - MvPolynomial.C ((p.map iKL).eval w₀) ∧
           f ∣ MvPolynomial.map iKL R₂ - MvPolynomial.C ((q.map iKL).eval w₀)))
    (hF₁ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₁ =
      φ (sweepFieldEmbedding hwr hpar hu
        (Ψ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)))))
    (hF₂ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₂ =
      φ (sweepFieldEmbedding hwr hpar hu
        (Ψ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1))))) :
    ¬ IsPlanarKellerPair F₁ F₂ := by
  intro hK
  let iKL := algebraMap K (AlgebraicClosure K)
  let amK := algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
  let amL := algebraMap (MvPolynomial (Fin 2) (AlgebraicClosure K))
    (FractionRing (MvPolynomial (Fin 2) (AlgebraicClosure K)))
  obtain ⟨hwrL, u₀, v₀, au, bv, hpar₀, hu₀, hbez, φL', hFL₁, hFL₂, hKL⟩ :=
    twoSided_cremona_algClosed_transfer hwr hpar hu φ Ψ hF₁ hF₂ hK
  let ΨL := baseChangeCremona iKL Ψ
  have hΨL : ∀ (j : Fin 2) (R : MvPolynomial (Fin 2) K),
      Ψ.symm (amK (X j)) = amK R → ΨL.symm (amL (X j)) = amL (MvPolynomial.map iKL R) := by
    intro j R hR
    have h1 : amL (X j) = baseChangeFracHom iKL (amK (X j)) := by
      rw [baseChangeFracHom_algebraMap, MvPolynomial.map_X]
    rw [h1, baseChangeCremona_symm_fracHom, hR, baseChangeFracHom_algebraMap]
  obtain ⟨_, f, w₀, _, hf_irr, hfJ, hfR₁, hfR₂, _⟩ :=
    allDepth_polyInverse_algClosed_obstruction
      hwrL hpar₀ hu₀ hbez φL' ΨL (hΨL 0 R₁ hΨ0) (hΨL 1 R₂ hΨ1) hFL₁ hFL₂ hKL
  exact hdisj f w₀ hf_irr hfJ ⟨hfR₁, hfR₂⟩

/-- **Unconditional All-Depth Exclusion of Squarefree-Jacobian Polynomial-Inverse Post-Cremona
Transformations**:
over any characteristic-zero field `K`, if `Ψ ∈ Cr₂(K)` of **arbitrary stage depth** has polynomial
inverse `Ψ⁻¹(u₁, u₂) = (R₁, R₂)` with `Squarefree (jacobianBracket R₁ R₂)` (with **no** de Jonquières
or fibration assumption, and even when contracted curves of `Ψ⁻¹` land on `𝒦`), then for **100% of
arbitrary-depth pre-Cremona maps `Φ ∈ Cr₂(K)`** and **100% of non-collinear curve sweeps**,
`F = Ψ ∘ T ∘ Φ` is **never** a planar Keller pair. -/
theorem not_isPlanarKellerPair_of_allDepth_polyInverse_squarefree_jacobian
    {K : Type*} [Field K] [CharZero K]
    {p q u v : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0)
    (φ Ψ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    {R₁ R₂ F₁ F₂ : MvPolynomial (Fin 2) K}
    (hsqJ : Squarefree (jacobianBracket R₁ R₂))
    (hΨ0 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
        (X 0)) =
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) R₁)
    (hΨ1 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
        (X 1)) =
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) R₂)
    (hF₁ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₁ =
      φ (sweepFieldEmbedding hwr hpar hu
        (Ψ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)))))
    (hF₂ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₂ =
      φ (sweepFieldEmbedding hwr hpar hu
        (Ψ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1))))) :
    ¬ IsPlanarKellerPair F₁ F₂ := by
  intro hK
  let iKL := algebraMap K (AlgebraicClosure K)
  let amK := algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
  let amL := algebraMap (MvPolynomial (Fin 2) (AlgebraicClosure K))
    (FractionRing (MvPolynomial (Fin 2) (AlgebraicClosure K)))
  obtain ⟨hwrL, u₀, v₀, au, bv, hpar₀, hu₀, hbez, φL', hFL₁, hFL₂, hKL⟩ :=
    twoSided_cremona_algClosed_transfer hwr hpar hu φ Ψ hF₁ hF₂ hK
  let ΨL := baseChangeCremona iKL Ψ
  have hΨL : ∀ (j : Fin 2) (R : MvPolynomial (Fin 2) K),
      Ψ.symm (amK (X j)) = amK R → ΨL.symm (amL (X j)) = amL (MvPolynomial.map iKL R) := by
    intro j R hR
    have h1 : amL (X j) = baseChangeFracHom iKL (amK (X j)) := by
      rw [baseChangeFracHom_algebraMap, MvPolynomial.map_X]
    rw [h1, baseChangeCremona_symm_fracHom, hR, baseChangeFracHom_algebraMap]
  obtain ⟨π₀, _, _, hπ₀_irr, _, _, _, _, hsq_dvd⟩ :=
    allDepth_polyInverse_algClosed_obstruction
      hwrL hpar₀ hu₀ hbez φL' ΨL (hΨL 0 R₁ hΨ0) (hΨL 1 R₂ hΨ1) hFL₁ hFL₂ hKL
  have hsqL : Squarefree (jacobianBracket (MvPolynomial.map iKL R₁) (MvPolynomial.map iKL R₂)) := by
    rw [jacobianBracket_map_ringHom]
    exact squarefree_mvPoly_map_of_squarefree_charZero iKL hsqJ
  have hsqFL : Squarefree
      (MvPolynomial.aeval ![MvPolynomial.map iKL F₁, MvPolynomial.map iKL F₂]
        (jacobianBracket (MvPolynomial.map iKL R₁) (MvPolynomial.map iKL R₂))) :=
    squarefree_aeval_of_squarefree hKL hsqL
  exact hπ₀_irr.not_isUnit (hsqFL π₀ hsq_dvd)

/-- **Cross-Fibration 3-Stage `monomial ∘ translation ∘ monomial` Polynomial-Inverse Cremona
Transformation**:
`Ψ_cf⁻¹ = M₂ ∘ TS ∘ M₁` where `M₁(u₁, u₂) = (u₁, u₁ u₂)` blows up `{u₁ = 0}`,
`TS(z₁, z₂) = (z₁ + 1, z₂ + 1)` shifts `(0, 0) ↦ (1, 1)`, and `M₂(w₁, w₂) = (w₁ w₂, w₂)` switches
axes to blow up the hyperbola `{u₁ u₂ + 1 = 0}`, yielding
`Ψ_cf⁻¹(u₁, u₂) = ((u₁ + 1)(u₁ u₂ + 1), u₁ u₂ + 1)` with mixed-degree non-pencil Jacobian
`[R₁, R₂] = u₁ (u₁ u₂ + 1)` outside every depth-1 de Jonquières family. -/
noncomputable def crossFibrationThreeStagePolyInverseCremona (K : Type*) [Field K] :
    FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K) :=
  let M₁ := laurentMonomialCremona K 1 0 1 1 (Or.inl (by norm_num))
  let M₂ := laurentMonomialCremona K 1 1 0 1 (Or.inl (by norm_num))
  ((M₂.trans (cremonaOfPolyAut (speyerDiagonalTranslationAut K))).trans M₁).symm

/-- **Satisfiability & Separation Witness (`crossFibrationThreeStagePolyInverseCremona_witness`)**:
verifies the explicit polynomial inverse `(R₁, R₂) = ((u₁ + 1)(u₁ u₂ + 1), u₁ u₂ + 1)`, exact
mixed-degree Jacobian `[R₁, R₂] = u₁ (u₁ u₂ + 1)`, and `Squarefree ([R₁, R₂])` for
`crossFibrationThreeStagePolyInverseCremona K`. -/
theorem crossFibrationThreeStagePolyInverseCremona_witness {K : Type*} [Field K] [CharZero K] :
    let am := algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
    let Ψ := crossFibrationThreeStagePolyInverseCremona K
    let R₁ : MvPolynomial (Fin 2) K := (X 0 + 1) * (X 0 * X 1 + 1)
    let R₂ : MvPolynomial (Fin 2) K := X 0 * X 1 + 1
    Ψ.symm (am (X 0)) = am R₁ ∧
    Ψ.symm (am (X 1)) = am R₂ ∧
    jacobianBracket R₁ R₂ = X 0 * (X 0 * X 1 + 1) ∧
    Squarefree (jacobianBracket R₁ R₂) := by
  intro am Ψ R₁ R₂
  let M₁ := laurentMonomialCremona K 1 0 1 1 (Or.inl (by norm_num))
  let M₂ := laurentMonomialCremona K 1 1 0 1 (Or.inl (by norm_num))
  let TS := speyerDiagonalTranslationAut K
  have hM₁_0 : M₁ (am (X 0)) = am (X 0) := by
    have h := laurentMonomialCremona_X_zero K 1 0 1 1 (Or.inl (by norm_num))
    dsimp only at h; simpa using h
  have hM₁_1 : M₁ (am (X 1)) = am (X 0 * X 1) := by
    have h := laurentMonomialCremona_X_one K 1 0 1 1 (Or.inl (by norm_num))
    dsimp only at h; simpa [map_mul] using h
  have hM₂_0 : M₂ (am (X 0)) = am (X 0 * X 1) := by
    have h := laurentMonomialCremona_X_zero K 1 1 0 1 (Or.inl (by norm_num))
    dsimp only at h; simpa [map_mul] using h
  have hM₂_1 : M₂ (am (X 1)) = am (X 1) := by
    have h := laurentMonomialCremona_X_one K 1 1 0 1 (Or.inl (by norm_num))
    dsimp only at h; simpa using h
  have hM₁_poly : ∀ P : MvPolynomial (Fin 2) K,
      M₁ (am P) = am (MvPolynomial.aeval ![X 0, X 0 * X 1] P) := by
    let hom1 : MvPolynomial (Fin 2) K →ₐ[K] FractionRing (MvPolynomial (Fin 2) K) :=
      M₁.toAlgHom.comp (IsScalarTower.toAlgHom K (MvPolynomial (Fin 2) K) _)
    let hom2 : MvPolynomial (Fin 2) K →ₐ[K] FractionRing (MvPolynomial (Fin 2) K) :=
      (IsScalarTower.toAlgHom K (MvPolynomial (Fin 2) K) _).comp
        (MvPolynomial.aeval ![X 0, X 0 * X 1])
    have heq : hom1 = hom2 := by
      apply MvPolynomial.algHom_ext; intro i
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
      · simpa [hom1, hom2, am] using hM₁_0
      · simpa [hom1, hom2, am] using hM₁_1
    exact fun P => congrArg (fun ψ => ψ P) heq
  have hΨ0 : Ψ.symm (am (X 0)) = am R₁ := by
    change M₁ (cremonaOfPolyAut TS (M₂ (am (X 0)))) = am R₁
    rw [hM₂_0, cremonaOfPolyAut_algebraMap]
    have hTS0 : TS (X 0 * X 1) = (X 0 + 1) * (X 1 + 1) := by
      simp [TS, speyerDiagonalTranslationAut]
    rw [hTS0, hM₁_poly]
    congr 1; simp [R₁]
  have hΨ1 : Ψ.symm (am (X 1)) = am R₂ := by
    change M₁ (cremonaOfPolyAut TS (M₂ (am (X 1)))) = am R₂
    rw [hM₂_1, cremonaOfPolyAut_algebraMap]
    have hTS1 : TS (X 1) = X 1 + 1 := by simp [TS, speyerDiagonalTranslationAut]
    rw [hTS1, hM₁_poly]
    congr 1; simp [R₂]
  have hjb : jacobianBracket R₁ R₂ = X 0 * (X 0 * X 1 + 1) := by
    have hp00 : pderiv (0 : Fin 2) (X 0 : MvPolynomial (Fin 2) K) = 1 := by simp [pderiv_X]
    have hp11 : pderiv (1 : Fin 2) (X 1 : MvPolynomial (Fin 2) K) = 1 := by simp [pderiv_X]
    have hp01 : pderiv (0 : Fin 2) (X 1 : MvPolynomial (Fin 2) K) = 0 := by simp [pderiv_X]
    have hp10 : pderiv (1 : Fin 2) (X 0 : MvPolynomial (Fin 2) K) = 0 := by simp [pderiv_X]
    dsimp only [R₁, R₂]
    unfold jacobianBracket
    simp only [map_add, Derivation.leibniz, pderiv_one, hp00, hp11, hp01, hp10, smul_eq_mul]
    ring
  have hsq : Squarefree (jacobianBracket R₁ R₂) := by
    rw [hjb]
    let J : MvPolynomial (Fin 2) K := X 0 * (X 0 * X 1 + 1)
    change Squarefree J
    intro r hr
    rcases hr with ⟨s, hs⟩
    have hr_J : r ∣ J := ⟨r * s, by linear_combination hs⟩
    have hr_d : ∀ idx : Fin 2, r ∣ pderiv idx J := fun idx => by
      rw [hs, Derivation.leibniz, Derivation.leibniz]
      simp only [smul_eq_mul]
      exact ⟨(pderiv idx r * 2) * s + r * pderiv idx s, by ring⟩
    have hbez1 : (- (2 : MvPolynomial (Fin 2) K) * X 1) * J + pderiv 0 J +
        (2 * X 1 ^ 2) * pderiv 1 J = 1 := by
      have hp00 : pderiv (0 : Fin 2) (X 0 : MvPolynomial (Fin 2) K) = 1 := by simp [pderiv_X]
      have hp11 : pderiv (1 : Fin 2) (X 1 : MvPolynomial (Fin 2) K) = 1 := by simp [pderiv_X]
      have hp01 : pderiv (0 : Fin 2) (X 1 : MvPolynomial (Fin 2) K) = 0 := by simp [pderiv_X]
      have hp10 : pderiv (1 : Fin 2) (X 0 : MvPolynomial (Fin 2) K) = 0 := by simp [pderiv_X]
      dsimp only [J]
      simp only [map_add, Derivation.leibniz, pderiv_one, hp00, hp11, hp01, hp10, smul_eq_mul]
      ring
    have hr_one : r ∣ (1 : MvPolynomial (Fin 2) K) := by
      rw [← hbez1]
      exact dvd_add (dvd_add (dvd_mul_of_dvd_right hr_J _) (hr_d 0))
        (dvd_mul_of_dvd_right (hr_d 1) _)
    exact isUnit_of_dvd_one hr_one
  exact ⟨hΨ0, hΨ1, hjb, hsq⟩

/-- **Unconditional Exclusion of the Cross-Fibration 3-Stage Polynomial-Inverse Post-Cremona Map**
against **100% of arbitrary-depth pre-Cremona maps `Φ ∈ Cr₂(K)`** and **100% of non-collinear curve
sweeps**. -/
theorem not_isPlanarKellerPair_of_arbitrary_preCremona_crossFibrationThreeStagePost
    {K : Type*} [Field K] [CharZero K]
    {p q u v : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0)
    (φ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    {F₁ F₂ : MvPolynomial (Fin 2) K}
    (hF₁ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₁ =
      φ (sweepFieldEmbedding hwr hpar hu
        (crossFibrationThreeStagePolyInverseCremona K
          (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)))))
    (hF₂ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₂ =
      φ (sweepFieldEmbedding hwr hpar hu
        (crossFibrationThreeStagePolyInverseCremona K
          (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1))))) :
    ¬ IsPlanarKellerPair F₁ F₂ := by
  obtain ⟨hΨ0, hΨ1, _, hsq⟩ := crossFibrationThreeStagePolyInverseCremona_witness (K := K)
  exact not_isPlanarKellerPair_of_allDepth_polyInverse_squarefree_jacobian
    hwr hpar hu φ (crossFibrationThreeStagePolyInverseCremona K) hsq hΨ0 hΨ1 hF₁ hF₂

end

end TruthMines.PlanarJacobianCremona
