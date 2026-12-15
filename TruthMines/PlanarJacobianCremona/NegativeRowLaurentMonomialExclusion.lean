import TruthMines.PlanarJacobianCremona.NegativeRowMonomialHelpers

/-!
# Unconditional Exclusion of Negative-Row and Mixed-Pole `GL₂(ℤ)` Post-Cremona Transformations

Building on `LaurentMonomialPostQuotientLaw.lean` and `NegativeRowMonomialHelpers.lean`, this module
proves the **100% unconditional exclusion** (across all non-collinear polynomial curves `(p, q)` of
any degree, all nonzero tangent-parallel velocities `(u, v)`, and all arbitrary-depth pre-Cremona
maps `Φ ∈ Cr₂(K)`) of every `GL₂(ℤ)` post-Cremona transformation `Ψ` whose inverse
`Ψ⁻¹(u₁, u₂) = (u₁^{α₁} u₂^{β₁}, u₁^{α₂} u₂^{β₂})` has a negative / mixed-pole row dominating the
common denominator (`R₂ = 1` or `R₁ = 1`, i.e.,
`(α₂ ≤ 0 ∧ β₂ ≤ 0 ∧ α₂ ≤ α₁ ∧ β₂ ≤ β₁) ∨ (α₁ ≤ 0 ∧ β₁ ≤ 0 ∧ α₁ ≤ α₂ ∧ β₁ ≤ β₂)`), together with
its full two-sided double coset `Aut(𝔸²_K) ∘ Ψ ∘ Aff₂(K)` and explicit degree-5 mixed-pole witness
`Ψ⁻¹(u₁, u₂) = (u₁² u₂, u₁⁻³ u₂⁻²)`.
-/

set_option autoImplicit false

namespace TruthMines.PlanarJacobianCremona

open MvPolynomial TruthMines.JacobianConjecture

noncomputable section

private theorem not_isPlanarKellerPair_of_arbitrary_preCremona_monomialR2One_deg_u0_zero_algClosed
    {L : Type*} [Field L] [CharZero L] [IsAlgClosed L]
    {p q u₀ v₀ au bv : Polynomial L}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v₀ = q.derivative * u₀) (hu₀ : u₀ ≠ 0)
    (hbez : au * u₀ + bv * v₀ = 1) (hu₀_deg0 : u₀.natDegree = 0)
    (φ Ψ : FractionRing (MvPolynomial (Fin 2) L) ≃ₐ[L] FractionRing (MvPolynomial (Fin 2) L))
    (p₁ p₂ r₁₁ r₁₂ : ℕ)
    (hunimod : (p₁ : ℤ) * (r₁₂ : ℤ) - (p₂ : ℤ) * (r₁₁ : ℤ) = 1 ∨
      (p₁ : ℤ) * (r₁₂ : ℤ) - (p₂ : ℤ) * (r₁₁ : ℤ) = -1)
    {F₁ F₂ : MvPolynomial (Fin 2) L}
    (hΨ_inv0 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
        (X 0)) =
      algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
          ((X 0 : MvPolynomial (Fin 2) L) ^ r₁₁ * (X 1) ^ r₁₂) /
        algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
          ((X 0 : MvPolynomial (Fin 2) L) ^ p₁ * (X 1) ^ p₂))
    (hΨ_inv1 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
        (X 1)) =
      algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) 1 /
        algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
          ((X 0 : MvPolynomial (Fin 2) L) ^ p₁ * (X 1) ^ p₂))
    (hF₁ : algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) F₁ =
      φ (sweepFieldEmbedding hwr hpar hu₀ (Ψ (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 0)))))
    (hF₂ : algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) F₂ =
      φ (sweepFieldEmbedding hwr hpar hu₀ (Ψ (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 1))))) :
    ¬ IsPlanarKellerPair F₁ F₂ := by
  intro hK
  let am := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
  have hinj : Function.Injective am := IsFractionRing.injective _ _
  have hirr_X0 : Irreducible (X 0 : MvPolynomial (Fin 2) L) := by
    have heq : (X 0 : MvPolynomial (Fin 2) L) =
        MvPolynomial.C 1 * X 0 + MvPolynomial.C 0 * X 1 + MvPolynomial.C 0 := by simp
    rw [heq]; exact irreducible_linear_mvPoly (Or.inl one_ne_zero)
  have hirr_X1 : Irreducible (X 1 : MvPolynomial (Fin 2) L) := by
    have heq : (X 1 : MvPolynomial (Fin 2) L) =
        MvPolynomial.C 0 * X 0 + MvPolynomial.C 1 * X 1 + MvPolynomial.C 0 := by simp
    rw [heq]; exact irreducible_linear_mvPoly (Or.inr one_ne_zero)
  have hsqF₁_pair := squarefree_aeval_of_irreducible hK hirr_X0
  have hsqF₁ : Squarefree F₁ := by simpa using hsqF₁_pair.1
  have hnuF₁ : ¬ IsUnit F₁ := by simpa using hsqF₁_pair.2
  have hF₁_ne : F₁ ≠ 0 := fun h0 => not_squarefree_zero (h0 ▸ hsqF₁)
  have hsqF₂_pair := squarefree_aeval_of_irreducible hK hirr_X1
  have hsqF₂ : Squarefree F₂ := by simpa using hsqF₂_pair.1
  have hnuF₂ : ¬ IsUnit F₂ := by simpa using hsqF₂_pair.2
  have hF₂_ne : F₂ ≠ 0 := fun h0 => not_squarefree_zero (h0 ▸ hsqF₂)
  have hrel_F₁F₂ : IsRelPrime F₁ F₂ := isRelPrime_of_isPlanarKellerPair hK
  obtain ⟨hfin_ge3, hfin_le_d⟩ :=
    arbitrary_twoSided_cremona_exact_finrank_bounds hwr hpar hu₀ φ Ψ hF₁ hF₂ hK
  let d := (v₀ * p - u₀ * q).natDegree
  have hd_ge3 : 3 ≤ d := le_trans hfin_ge3 hfin_le_d
  obtain ⟨⟨hm_pos, hm_le⟩, _, ⟨hW₀_lo, _⟩, _, _⟩ :=
    exact_velocity_wronskian_degree_laws hwr hpar hu₀ hbez
  obtain ⟨g_ne, hgt⟩ := natDegree_sub_mul_gt_max_of_wronskian hwr hpar hu₀
  let m_uv := max u₀.natDegree v₀.natDegree
  have hm_lt : m_uv < d := hgt
  let W₀ := u₀ * v₀.derivative - v₀ * u₀.derivative
  have hW₀_ne : W₀ ≠ 0 := velocity_wronskian_ne_zero hwr hpar hu₀
  let c_u : L := u₀.coeff 0
  have hu₀_C : u₀ = Polynomial.C c_u := Polynomial.eq_C_of_natDegree_eq_zero hu₀_deg0
  have hc_u_ne : c_u ≠ 0 := fun h0 => hu₀ (by rw [hu₀_C, h0, map_zero])
  have hv₀_deg : v₀.natDegree = m_uv := by dsimp [m_uv]; rw [hu₀_deg0, Nat.zero_max]
  have hv₀_ne : v₀ ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hv₀_deg; omega
  have hv₀'_ne : v₀.derivative ≠ 0 := fun h0 => by
    have hc := eq_C_of_derivative_eq_zero h0
    rw [hc, Polynomial.natDegree_C] at hv₀_deg; omega
  obtain ⟨_, hv₀'_deg, _⟩ := natDegree_and_leadingCoeff_derivative_of_ne_zero hv₀'_ne
  have hW₀_deg : W₀.natDegree = m_uv - 1 := by
    have hW₀_eq : W₀ = Polynomial.C c_u * v₀.derivative := by
      dsimp [W₀]; rw [hu₀_C, Polynomial.derivative_C, mul_zero, sub_zero]
    rw [hW₀_eq, Polynomial.natDegree_C_mul hc_u_ne, hv₀'_deg, hv₀_deg]
  have hp_deg : p.natDegree = d - m_uv := by
    have hg_deriv : (v₀ * p - u₀ * q).derivative = v₀.derivative * p := by
      have hpar_C : p.derivative * v₀ = q.derivative * Polynomial.C c_u := by
        rw [← hu₀_C]; exact hpar
      rw [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_mul,
        hu₀_C, Polynomial.derivative_C, zero_mul, zero_add]
      linear_combination hpar_C
    have hg'_ne : (v₀ * p - u₀ * q).derivative ≠ 0 := fun h0 => by
      have hc := eq_C_of_derivative_eq_zero h0
      dsimp [d] at hd_ge3; rw [hc, Polynomial.natDegree_C] at hd_ge3; omega
    obtain ⟨_, hg'_deg, _⟩ := natDegree_and_leadingCoeff_derivative_of_ne_zero hg'_ne
    have hp_ne : p ≠ 0 := fun h0 => hg'_ne (by rw [hg_deriv, h0, mul_zero])
    rw [hg_deriv, Polynomial.natDegree_mul hv₀'_ne hp_ne, hv₀'_deg, hv₀_deg] at hg'_deg
    dsimp [d]; omega
  have hp_ne : p ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hp_deg; omega
  obtain ⟨W₁, G₀, hG₀, hrel_GW_symm, hφ_w⟩ := exists_relPrime_div_rep (φ (am (X 1)))
  have hrel_GW : IsRelPrime G₀ W₁ := hrel_GW_symm.symm
  have hΨ_inv1' : Ψ.symm (am (X 1)) =
      am ((X 0 : MvPolynomial (Fin 2) L) ^ 0 * (X 1) ^ 0) /
        am ((X 0 : MvPolynomial (Fin 2) L) ^ p₁ * (X 1) ^ p₂) := by
    simpa only [pow_zero, one_mul] using hΨ_inv1
  obtain ⟨G₂, Q₂, Q_γ, Λ₀, Λ₁, ⟨hMF_G₂, hG₂_ne⟩, ⟨hstar1, _⟩,
      ⟨_, hQ₂_W, hQγ_ne, _, _⟩, hQ₂_pull, ⟨hBu_Qγ_raw, _⟩, _,
      ⟨hI_star, hII_star, _⟩⟩ :=
    laurentMonomial_reducedEliminant_quotient_law hwr hpar hu₀ hbez φ Ψ
      p₁ p₂ r₁₁ r₁₂ 0 0 hΨ_inv0 hΨ_inv1' hF₁ hF₂ hK hG₀ hrel_GW hφ_w
  let B_g := bivHomog d (v₀ * p - u₀ * q) G₀ W₁
  let B_v := bivHomog m_uv v₀ G₀ W₁
  let B_p₀ := bivHomog (d - m_uv) p G₀ W₁
  have hrel_G_Bg : IsRelPrime G₀ B_g :=
    isRelPrime_bivHomog_of_coeff_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr g_ne) hrel_GW
  have hrel_G_Bv : IsRelPrime G₀ B_v :=
    isRelPrime_bivHomog_of_coeff_ne_zero
      (by rw [← hv₀_deg]; exact Polynomial.leadingCoeff_ne_zero.mpr hv₀_ne) hrel_GW
  have hrel_G_Bp₀ : IsRelPrime G₀ B_p₀ :=
    isRelPrime_bivHomog_of_coeff_ne_zero
      (by rw [← hp_deg]; exact Polynomial.leadingCoeff_ne_zero.mpr hp_ne) hrel_GW
  have hBu_eq : bivHomog m_uv u₀ G₀ W₁ = MvPolynomial.C c_u * G₀ ^ m_uv := by
    rw [hu₀_C,
      bivHomog_raise_deg (Nat.zero_le m_uv) (by simp : (Polynomial.C c_u).natDegree ≤ 0) G₀ W₁,
      Nat.sub_zero]
    unfold bivHomog; simp; ring
  have hR₂F_one : F₁ ^ 0 * F₂ ^ 0 = 1 := by simp
  have hstar1' : G₂ * B_g = (F₁ ^ r₁₁ * F₂ ^ r₁₂) * B_v - MvPolynomial.C c_u * G₀ ^ m_uv := by
    have h := hstar1
    rw [hR₂F_one, one_mul, hBu_eq] at h
    exact h
  have hBu_Qγ : MvPolynomial.C c_u * Q_γ + (F₁ ^ r₁₁ * F₂ ^ r₁₂) = G₂ * B_p₀ := by
    have h := hBu_Qγ_raw
    have hn_pq : d - 1 + m_uv - W₀.natDegree = d := by omega
    have hn_0 : 2 * m_uv - 1 - W₀.natDegree = m_uv := by omega
    rw [hn_pq, hn_0, hBu_eq,
      bivHomog_raise_deg (by omega : d - m_uv ≤ d) (le_of_eq hp_deg) G₀ W₁,
      show d - (d - m_uv) = m_uv by omega] at h
    apply mul_left_cancel₀ (pow_ne_zero m_uv hG₀)
    dsimp [B_p₀]
    linear_combination h
  let ε : ℤ := ((r₁₁ : ℤ) - (p₁ : ℤ)) * (((0 : ℕ) : ℤ) - (p₂ : ℤ)) -
      ((r₁₂ : ℤ) - (p₂ : ℤ)) * (((0 : ℕ) : ℤ) - (p₁ : ℤ))
  have hε_eq : ε = (p₁ : ℤ) * (r₁₂ : ℤ) - (p₂ : ℤ) * (r₁₁ : ℤ) := by dsimp [ε]; ring
  have hε_ne : (ε : L) ≠ 0 := by
    rw [hε_eq]
    rcases hunimod with h1 | hm1
    · rw [h1, Int.cast_one]; exact one_ne_zero
    · rw [hm1, Int.cast_neg, Int.cast_one]; exact neg_ne_zero.mpr one_ne_zero
  have hQ₂_dvd_Qγ : Q_γ ∣ Q₂ := ⟨bivHomog W₀.natDegree W₀ G₀ W₁, by rw [hQ₂_W]; ring⟩
  have hQγ_dvd_G : Q_γ ∣ G₀ ^ m_uv := by
    have hII := hII_star
    rw [hR₂F_one, mul_one, hBu_eq] at hII
    have hQ₂_dvd : Q₂ ∣ G₀ ^ m_uv := by
      refine ⟨MvPolynomial.C ((ε : L) * c_u)⁻¹ *
        (MvPolynomial.C (((r₁₂ : ℤ) - (p₂ : ℤ) : ℤ) : L) * Λ₀ -
          MvPolynomial.C (((r₁₁ : ℤ) - (p₁ : ℤ) : ℤ) : L) * Λ₁), ?_⟩
      have hc_inv : (MvPolynomial.C ((ε : L) * c_u)⁻¹ : MvPolynomial (Fin 2) L) *
          (MvPolynomial.C (ε : L) * MvPolynomial.C c_u) = 1 := by
        rw [← MvPolynomial.C_mul, ← MvPolynomial.C_mul,
          inv_mul_cancel₀ (mul_ne_zero hε_ne hc_u_ne), map_one]
      calc G₀ ^ m_uv
          = (MvPolynomial.C ((ε : L) * c_u)⁻¹ * (MvPolynomial.C (ε : L) * MvPolynomial.C c_u)) *
              G₀ ^ m_uv := by rw [hc_inv, one_mul]
        _ = MvPolynomial.C ((ε : L) * c_u)⁻¹ *
              (MvPolynomial.C (ε : L) * (MvPolynomial.C c_u * G₀ ^ m_uv)) := by ring
        _ = MvPolynomial.C ((ε : L) * c_u)⁻¹ *
              (Q₂ * (MvPolynomial.C (((r₁₂ : ℤ) - (p₂ : ℤ) : ℤ) : L) * Λ₀ -
                MvPolynomial.C (((r₁₁ : ℤ) - (p₁ : ℤ) : ℤ) : L) * Λ₁)) := by
              rw [← hII]
        _ = _ := by ring
    exact dvd_trans hQ₂_dvd_Qγ hQ₂_dvd
  have hQγ_dvd_R₁ : Q_γ ∣ F₁ ^ r₁₁ * F₂ ^ r₁₂ := by
    have hQ₂_dvd_RB : Q₂ ∣ (F₁ ^ r₁₁ * F₂ ^ r₁₂) * B_v := by
      refine ⟨MvPolynomial.C (ε : L)⁻¹ *
        (MvPolynomial.C (((0 : ℕ) : ℤ) - (p₂ : ℤ) : L) * Λ₀ -
          MvPolynomial.C (((0 : ℕ) : ℤ) - (p₁ : ℤ) : L) * Λ₁), ?_⟩
      have hc_inv : (MvPolynomial.C (ε : L)⁻¹ : MvPolynomial (Fin 2) L) *
          MvPolynomial.C (ε : L) = 1 := by
        rw [← MvPolynomial.C_mul, inv_mul_cancel₀ hε_ne, map_one]
      have hI := hI_star
      calc (F₁ ^ r₁₁ * F₂ ^ r₁₂) * B_v
          = (MvPolynomial.C (ε : L)⁻¹ * MvPolynomial.C (ε : L)) *
              ((F₁ ^ r₁₁ * F₂ ^ r₁₂) * B_v) := by rw [hc_inv, one_mul]
        _ = MvPolynomial.C (ε : L)⁻¹ *
              (MvPolynomial.C (ε : L) * (F₁ ^ r₁₁ * F₂ ^ r₁₂) * B_v) := by ring
        _ = MvPolynomial.C (ε : L)⁻¹ *
              (Q₂ * (MvPolynomial.C ((((0 : ℕ) : ℤ) - (p₂ : ℤ) : ℤ) : L) * Λ₀ -
                MvPolynomial.C ((((0 : ℕ) : ℤ) - (p₁ : ℤ) : ℤ) : L) * Λ₁)) := by
              rw [← hI]
        _ = _ := by push_cast; ring
    have hrel_Qγ_Bv : IsRelPrime Q_γ B_v := fun δ hδQ hδBv =>
      hrel_G_Bv.pow_left (dvd_trans hδQ hQγ_dvd_G) hδBv
    exact hrel_Qγ_Bv.dvd_of_dvd_mul_right (dvd_trans hQ₂_dvd_Qγ hQ₂_dvd_RB)
  -- Boundary reduction when `p₁ = 0` or `p₂ = 0`
  rcases Nat.eq_zero_or_pos p₁ with rfl | hp₁_pos
  · have hprod1 : p₂ * r₁₁ = 1 := by
      have hz : - ((p₂ * r₁₁ : ℕ) : ℤ) = 1 ∨ - ((p₂ * r₁₁ : ℕ) : ℤ) = -1 := by
        simpa [Nat.cast_mul] using hunimod
      omega
    have hp₂1 : p₂ = 1 ∧ r₁₁ = 1 :=
      ⟨Nat.eq_one_of_mul_eq_one_right hprod1, Nat.eq_one_of_mul_eq_one_left hprod1⟩
    rcases hp₂1 with ⟨rfl, rfl⟩
    rcases Nat.eq_zero_or_pos r₁₂ with rfl | hr₁₂_pos
    · exact not_isPlanarKellerPair_of_arbitrary_preCremona_postPGL3 hwr hpar hu₀ φ Ψ
        (isPGL3Cremona_of_R2_one_0110 Ψ hΨ_inv0 hΨ_inv1) hF₁ hF₂ hK
    · exact not_boundary_unit_exp_of_R2_one_deg_u0_zero hm_pos hm_lt hr₁₂_pos hc_u_ne
        hsqF₂ hnuF₂ hF₂_ne hG₀ hG₂_ne hrel_G_Bg
        (by simpa using hMF_G₂) (by rw [mul_comm (F₂ ^ r₁₂)]; simpa using hstar1')
        (by rw [mul_comm (F₂ ^ r₁₂)]; simpa using hBu_Qγ) hQγ_dvd_G
  rcases Nat.eq_zero_or_pos p₂ with rfl | hp₂_pos
  · have hprod1 : p₁ * r₁₂ = 1 := by
      have hz : ((p₁ * r₁₂ : ℕ) : ℤ) = 1 ∨ ((p₁ * r₁₂ : ℕ) : ℤ) = -1 := by
        simpa [Nat.cast_mul] using hunimod
      omega
    have hp₁1 : p₁ = 1 ∧ r₁₂ = 1 :=
      ⟨Nat.eq_one_of_mul_eq_one_right hprod1, Nat.eq_one_of_mul_eq_one_left hprod1⟩
    rcases hp₁1 with ⟨rfl, rfl⟩
    rcases Nat.eq_zero_or_pos r₁₁ with rfl | hr₁₁_pos
    · exact not_isPlanarKellerPair_of_arbitrary_preCremona_postPGL3 hwr hpar hu₀ φ Ψ
        (isPGL3Cremona_of_R2_one_1001 Ψ hΨ_inv0 hΨ_inv1) hF₁ hF₂ hK
    · exact not_boundary_unit_exp_of_R2_one_deg_u0_zero hm_pos hm_lt hr₁₁_pos hc_u_ne
        hsqF₁ hnuF₁ hF₁_ne hG₀ hG₂_ne hrel_G_Bg
        (by simpa using hMF_G₂) (by simpa using hstar1') (by simpa using hBu_Qγ) hQγ_dvd_G
  -- Interior case: `1 ≤ p₁` and `1 ≤ p₂`, so `R₁_F ∣ Q_γ` and `Q_γ ∣ R₁_F`
  have hF₁r_dvd : F₁ ^ r₁₁ ∣ Q_γ := by
    rcases Nat.eq_zero_or_pos r₁₁ with rfl | hr₁₁_pos
    · simp
    · exact pow_dvd_of_squarefree_irreducible_pow_dvd hF₁_ne hsqF₁ r₁₁
        (fun σ hσ hσ_F₁ => prime_pow_dvd_Qgamma_of_R2_one_deg_u0_zero
          hp₁_pos hp₂_pos hr₁₁_pos hd_ge3 hm_pos hm_lt hunimod hc_u_ne
          hsqF₁ hsqF₂ hnuF₂ hF₂_ne hG₀ hG₂_ne hQγ_ne hrel_F₁F₂
          hrel_G_Bg hrel_G_Bv hrel_G_Bp₀ hMF_G₂ hstar1' hBu_Qγ hQγ_dvd_G hσ hσ_F₁)
  have hF₂r_dvd : F₂ ^ r₁₂ ∣ Q_γ := by
    rcases Nat.eq_zero_or_pos r₁₂ with rfl | hr₁₂_pos
    · simp
    · have hunimod_sw : (p₂ : ℤ) * (r₁₁ : ℤ) - (p₁ : ℤ) * (r₁₂ : ℤ) = 1 ∨
          (p₂ : ℤ) * (r₁₁ : ℤ) - (p₁ : ℤ) * (r₁₂ : ℤ) = -1 := by
        rcases hunimod with h1 | hm1
        · exact Or.inr (by omega)
        · exact Or.inl (by omega)
      have hMF_sw : F₂ ^ p₂ * F₁ ^ p₁ = G₀ ^ (d - m_uv) * G₂ := by
        rw [mul_comm]; exact hMF_G₂
      have hstar1_sw : G₂ * B_g = (F₂ ^ r₁₂ * F₁ ^ r₁₁) * B_v - MvPolynomial.C c_u * G₀ ^ m_uv := by
        rw [mul_comm (F₂ ^ r₁₂)]; exact hstar1'
      have hBu_sw : MvPolynomial.C c_u * Q_γ + (F₂ ^ r₁₂ * F₁ ^ r₁₁) = G₂ * B_p₀ := by
        rw [mul_comm (F₂ ^ r₁₂)]; exact hBu_Qγ
      exact pow_dvd_of_squarefree_irreducible_pow_dvd hF₂_ne hsqF₂ r₁₂
        (fun τ hτ hτ_F₂ => prime_pow_dvd_Qgamma_of_R2_one_deg_u0_zero
          hp₂_pos hp₁_pos hr₁₂_pos hd_ge3 hm_pos hm_lt hunimod_sw hc_u_ne
          hsqF₂ hsqF₁ hnuF₁ hF₁_ne hG₀ hG₂_ne hQγ_ne hrel_F₁F₂.symm
          hrel_G_Bg hrel_G_Bv hrel_G_Bp₀ hMF_sw hstar1_sw hBu_sw hQγ_dvd_G hτ hτ_F₂)
  have hrel_R₁_pow : IsRelPrime (F₁ ^ r₁₁) (F₂ ^ r₁₂) :=
    hrel_F₁F₂.pow_left.pow_right
  have hR₁_dvd_Qγ : F₁ ^ r₁₁ * F₂ ^ r₁₂ ∣ Q_γ := hrel_R₁_pow.mul_dvd hF₁r_dvd hF₂r_dvd
  rcases hQγ_dvd_R₁ with ⟨U_r, hR₁_eq_QU⟩
  rcases hR₁_dvd_Qγ with ⟨V_r, hQ_eq_RV⟩
  have hUV_one : U_r * V_r = 1 := by
    apply mul_left_cancel₀ hQγ_ne
    calc Q_γ * (U_r * V_r) = (Q_γ * U_r) * V_r := (mul_assoc Q_γ U_r V_r).symm
      _ = Q_γ := by rw [← hR₁_eq_QU, ← hQ_eq_RV]
      _ = Q_γ * 1 := (mul_one Q_γ).symm
  have hu_Ur : IsUnit U_r := isUnit_iff_exists_inv.mpr ⟨V_r, hUV_one⟩
  obtain ⟨c_r, _, hUr_C⟩ := exists_eq_C_of_isUnit_mvPoly hu_Ur
  rw [hUr_C] at hR₁_eq_QU
  obtain ⟨hMF_sym, hR₁_sym⟩ :=
    symm_MF_and_R1F_of_R2_one hwr hpar hu₀ φ Ψ p₁ p₂ r₁₁ r₁₂ hΨ_inv0 hΨ_inv1 hF₁ hF₂
  have hQγ_pull_raw :=
    reducedEliminant_Qgamma_pullback_eq φ hW₀_ne hW₀_lo hG₀ hφ_w hQ₂_W hQ₂_pull
  dsimp only at hQγ_pull_raw
  have hk0 : W₀.natDegree - (m_uv - 1) = 0 := by omega
  rw [hk0, pow_zero, mul_one, hMF_sym] at hQγ_pull_raw
  have hC_sym : φ.symm (am (MvPolynomial.C c_r)) = am (MvPolynomial.C c_r) := by
    have hCa : am (MvPolynomial.C c_r) = algebraMap L _ c_r := by
      rw [IsScalarTower.algebraMap_apply L (MvPolynomial (Fin 2) L), MvPolynomial.algebraMap_eq]
    rw [hCa, AlgEquiv.commutes]
  have hT₂_am_ne : am (sweepT₂ q v₀) ≠ 0 := fun h0 =>
    sweepT₂_ne_zero_of_wronskian hwr (hinj (h0.trans (map_zero am).symm))
  have hR₁_pull := congrArg (fun P => φ.symm (am P)) hR₁_eq_QU
  change φ.symm (am (F₁ ^ r₁₁ * F₂ ^ r₁₂)) = am (sweepT₁ p u₀) * (am (sweepT₂ q v₀))⁻¹ at hR₁_sym
  change φ.symm (am Q_γ) = - am (X 0) * (am (sweepT₂ q v₀))⁻¹ at hQγ_pull_raw
  rw [hR₁_sym, map_mul, map_mul, hQγ_pull_raw, hC_sym] at hR₁_pull
  have hT₁_eq : sweepT₁ p u₀ = - MvPolynomial.C c_r * X 0 := by
    apply hinj
    apply mul_right_cancel₀ (inv_ne_zero hT₂_am_ne)
    rw [hR₁_pull, map_mul, map_neg]
    ring
  let ev₀ : MvPolynomial (Fin 2) L →ₐ[L] Polynomial L :=
    MvPolynomial.aeval ![(0 : Polynomial L), Polynomial.X]
  have hev₀_eq := congrArg ev₀ hT₁_eq
  have hev₀_T₁ : ev₀ (sweepT₁ p u₀) = p := by
    dsimp [ev₀, sweepT₁]; simp [aeval_const_X_aeval_X1_negRow]
  have hev₀_X0 : ev₀ (X 0) = 0 := by dsimp [ev₀]; simp
  rw [hev₀_T₁, map_mul, hev₀_X0, mul_zero] at hev₀_eq
  apply hwr
  rw [hev₀_eq, Polynomial.derivative_zero, Polynomial.derivative_zero, zero_mul, mul_zero]

/-- **Unconditional All-Curve, All-Velocity Exclusion for Monomial-Inverse `R₂ = 1` Post-Cremona
Maps Over Algebraically Closed Fields `L`**:
For any `Ψ ∈ Cr₂(L)` with `Ψ⁻¹(X₀, X₁) = (X₀^{r₁₁} X₁^{r₁₂} / (X₀^{p₁} X₁^{p₂}), 1 / (X₀^{p₁} X₁^{p₂}))`
and unimodular exponents `|p₁ r₁₂ - p₂ r₁₁| = 1`, excludes **100% of `φ ∈ Cr₂(L)`**, all
non-collinear polynomial curves `(p, q)`, and all primitive coprime velocities `(u₀, v₀)`. -/
theorem not_isPlanarKellerPair_of_arbitrary_preCremona_monomialR2One_algClosed
    {L : Type*} [Field L] [CharZero L] [IsAlgClosed L]
    {p q u₀ v₀ au bv : Polynomial L}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v₀ = q.derivative * u₀) (hu₀ : u₀ ≠ 0)
    (hbez : au * u₀ + bv * v₀ = 1)
    (φ Ψ : FractionRing (MvPolynomial (Fin 2) L) ≃ₐ[L] FractionRing (MvPolynomial (Fin 2) L))
    (p₁ p₂ r₁₁ r₁₂ : ℕ)
    (hunimod : (p₁ : ℤ) * (r₁₂ : ℤ) - (p₂ : ℤ) * (r₁₁ : ℤ) = 1 ∨
      (p₁ : ℤ) * (r₁₂ : ℤ) - (p₂ : ℤ) * (r₁₁ : ℤ) = -1)
    {F₁ F₂ : MvPolynomial (Fin 2) L}
    (hΨ_inv0 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
        (X 0)) =
      algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
          ((X 0 : MvPolynomial (Fin 2) L) ^ r₁₁ * (X 1) ^ r₁₂) /
        algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
          ((X 0 : MvPolynomial (Fin 2) L) ^ p₁ * (X 1) ^ p₂))
    (hΨ_inv1 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
        (X 1)) =
      algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) 1 /
        algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
          ((X 0 : MvPolynomial (Fin 2) L) ^ p₁ * (X 1) ^ p₂))
    (hF₁ : algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) F₁ =
      φ (sweepFieldEmbedding hwr hpar hu₀ (Ψ (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 0)))))
    (hF₂ : algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) F₂ =
      φ (sweepFieldEmbedding hwr hpar hu₀ (Ψ (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 1))))) :
    ¬ IsPlanarKellerPair F₁ F₂ := by
  rcases Nat.eq_zero_or_pos u₀.natDegree with hu₀_0 | hu₀_pos
  · exact not_isPlanarKellerPair_of_arbitrary_preCremona_monomialR2One_deg_u0_zero_algClosed
      hwr hpar hu₀ hbez hu₀_0 φ Ψ p₁ p₂ r₁₁ r₁₂ hunimod hΨ_inv0 hΨ_inv1 hF₁ hF₂
  intro hK
  let am := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
  obtain ⟨⟨_, _⟩, _, ⟨hW₀_lo, _⟩, _, _⟩ :=
    exact_velocity_wronskian_degree_laws hwr hpar hu₀ hbez
  let d := (v₀ * p - u₀ * q).natDegree
  let m_uv := max u₀.natDegree v₀.natDegree
  let W₀ := u₀ * v₀.derivative - v₀ * u₀.derivative
  have hW₀_ne : W₀ ≠ 0 := velocity_wronskian_ne_zero hwr hpar hu₀
  obtain ⟨W₁, G₀, hG₀, hrel_GW_symm, hφ_w⟩ := exists_relPrime_div_rep (φ (am (X 1)))
  have hrel_GW : IsRelPrime G₀ W₁ := hrel_GW_symm.symm
  have hΨ_inv1' : Ψ.symm (am (X 1)) =
      am ((X 0 : MvPolynomial (Fin 2) L) ^ 0 * (X 1) ^ 0) /
        am ((X 0 : MvPolynomial (Fin 2) L) ^ p₁ * (X 1) ^ p₂) := by
    simpa only [pow_zero, one_mul] using hΨ_inv1
  obtain ⟨G₂, Q₂, Q_γ, Λ₀, Λ₁, ⟨hMF_G₂, _⟩, _,
      ⟨_, hQ₂_W, hQγ_ne, _, hQ₂_dvd_GJ⟩, hQ₂_pull, ⟨_, hBv_Qγ_raw⟩, _,
      ⟨_, hII_star, _⟩⟩ :=
    laurentMonomial_reducedEliminant_quotient_law hwr hpar hu₀ hbez φ Ψ
      p₁ p₂ r₁₁ r₁₂ 0 0 hΨ_inv0 hΨ_inv1' hF₁ hF₂ hK hG₀ hrel_GW hφ_w
  let ε : ℤ := ((r₁₁ : ℤ) - (p₁ : ℤ)) * (((0 : ℕ) : ℤ) - (p₂ : ℤ)) -
      ((r₁₂ : ℤ) - (p₂ : ℤ)) * (((0 : ℕ) : ℤ) - (p₁ : ℤ))
  have hε_eq : ε = (p₁ : ℤ) * (r₁₂ : ℤ) - (p₂ : ℤ) * (r₁₁ : ℤ) := by dsimp [ε]; ring
  have hε_ne : (ε : L) ≠ 0 := by
    rw [hε_eq]
    rcases hunimod with h1 | hm1
    · rw [h1, Int.cast_one]; exact one_ne_zero
    · rw [hm1, Int.cast_neg, Int.cast_one]; exact neg_ne_zero.mpr one_ne_zero
  have hR₂F_one : F₁ ^ 0 * F₂ ^ 0 = 1 := by simp
  have hQ₂_dvd_Bu : Q₂ ∣ bivHomog m_uv u₀ G₀ W₁ := by
    have hII := hII_star
    rw [hR₂F_one, mul_one] at hII
    refine ⟨MvPolynomial.C (ε : L)⁻¹ *
      (MvPolynomial.C (((r₁₂ : ℤ) - (p₂ : ℤ) : ℤ) : L) * Λ₀ -
        MvPolynomial.C (((r₁₁ : ℤ) - (p₁ : ℤ) : ℤ) : L) * Λ₁), ?_⟩
    have hc_inv : (MvPolynomial.C (ε : L)⁻¹ : MvPolynomial (Fin 2) L) *
        MvPolynomial.C (ε : L) = 1 := by
      rw [← MvPolynomial.C_mul, inv_mul_cancel₀ hε_ne, map_one]
    calc bivHomog m_uv u₀ G₀ W₁
        = (MvPolynomial.C (ε : L)⁻¹ * MvPolynomial.C (ε : L)) * bivHomog m_uv u₀ G₀ W₁ := by
            rw [hc_inv, one_mul]
      _ = MvPolynomial.C (ε : L)⁻¹ * (MvPolynomial.C (ε : L) * bivHomog m_uv u₀ G₀ W₁) := by ring
      _ = MvPolynomial.C (ε : L)⁻¹ *
            (Q₂ * (MvPolynomial.C (((r₁₂ : ℤ) - (p₂ : ℤ) : ℤ) : L) * Λ₀ -
              MvPolynomial.C (((r₁₁ : ℤ) - (p₁ : ℤ) : ℤ) : L) * Λ₁)) := by rw [← hII]
      _ = _ := by ring
  have hBW_dvd_Bu : bivHomog W₀.natDegree W₀ G₀ W₁ ∣ bivHomog m_uv u₀ G₀ W₁ :=
    dvd_trans ⟨Q_γ, hQ₂_W⟩ hQ₂_dvd_Bu
  by_cases hu_lt_v : u₀.natDegree < v₀.natDegree
  · -- Case 1: `1 ≤ deg u₀ < deg v₀`, so `H` has two distinct roots `β₁ ≠ β₂` with `u₀(β_i) ≠ 0`
    obtain ⟨D_wu, H, hD_ne, hH_ne, hW_DH, hdeg_D, hH_cop⟩ :=
      exists_wronskian_coprime_quotient_algClosed hu₀_pos hbez hW₀_ne
    have hW_deg := natDegree_wronskian_of_lt hu₀ hu_lt_v
    have hWH_deg : (u₀ * v₀.derivative - v₀ * u₀.derivative).natDegree =
        D_wu.natDegree + H.natDegree := by
      rw [hW_DH, Polynomial.natDegree_mul hD_ne hH_ne]
    have hv_le_H : v₀.natDegree ≤ H.natDegree := by omega
    obtain ⟨SH, hSH_len, hH_fac⟩ := exists_list_linear_factors_algClosed H hH_ne
    rcases SH with _ | ⟨β₁, SH'⟩
    · simp only [List.length_nil] at hSH_len; omega
    have hH_β₁ : Polynomial.eval β₁ H = 0 := by
      rw [hH_fac]; simp [List.map_cons, List.prod_cons]
    have hnot_all_β₁ : ¬ (∀ β ∈ (β₁ :: SH'), β = β₁) := by
      intro hall
      have hprod_eq : ∀ L_s : List L, (∀ β ∈ L_s, β = β₁) →
          (L_s.map (fun β => Polynomial.X - Polynomial.C β)).prod =
            (Polynomial.X - Polynomial.C β₁) ^ L_s.length := by
        intro L_s hLs
        induction L_s with
        | nil => simp
        | cons b bs ih =>
          have hb : b = β₁ := hLs b (by simp)
          simp only [List.map_cons, List.prod_cons, List.length_cons, hb,
            ih (fun x hx => hLs x (List.mem_cons_of_mem b hx)), pow_succ, mul_comm]
      have hH_pow : H = Polynomial.C H.leadingCoeff *
          (Polynomial.X - Polynomial.C β₁) ^ H.natDegree := by
        calc H = Polynomial.C H.leadingCoeff *
                ((β₁ :: SH').map (fun β => Polynomial.X - Polynomial.C β)).prod := hH_fac
          _ = Polynomial.C H.leadingCoeff *
                (Polynomial.X - Polynomial.C β₁) ^ (β₁ :: SH').length := by
              rw [hprod_eq (β₁ :: SH') hall]
          _ = Polynomial.C H.leadingCoeff *
                (Polynomial.X - Polynomial.C β₁) ^ H.natDegree := by rw [hSH_len]
      have hdvd_W : (Polynomial.X - Polynomial.C β₁) ^ v₀.natDegree ∣
          u₀ * v₀.derivative - v₀ * u₀.derivative := by
        refine ⟨D_wu * Polynomial.C H.leadingCoeff *
          (Polynomial.X - Polynomial.C β₁) ^ (H.natDegree - v₀.natDegree), ?_⟩
        have hpow_split : (Polynomial.X - Polynomial.C β₁) ^ H.natDegree =
            (Polynomial.X - Polynomial.C β₁) ^ v₀.natDegree *
              (Polynomial.X - Polynomial.C β₁) ^ (H.natDegree - v₀.natDegree) := by
          rw [← pow_add, Nat.add_sub_of_le hv_le_H]
        calc u₀ * v₀.derivative - v₀ * u₀.derivative = D_wu * H := hW_DH
          _ = D_wu * (Polynomial.C H.leadingCoeff *
                (Polynomial.X - Polynomial.C β₁) ^ H.natDegree) := by nth_rw 1 [hH_pow]
          _ = _ := by rw [hpow_split]; ring
      exact not_pow_dvd_wronskian_of_eval_ne_zero β₁ (hH_cop β₁ hH_β₁) hu_lt_v hdvd_W
    push Not at hnot_all_β₁
    rcases hnot_all_β₁ with ⟨β₂, hβ₂_mem, hβ₂_ne⟩
    have hH_β₂ : Polynomial.eval β₂ H = 0 := by
      have hmem_map : (Polynomial.X - Polynomial.C β₂ : Polynomial L) ∈
          (β₁ :: SH').map (fun β => Polynomial.X - Polynomial.C β) :=
        List.mem_map.mpr ⟨β₂, hβ₂_mem, rfl⟩
      rcases List.dvd_prod hmem_map with ⟨Q_s, hQs⟩
      rw [hH_fac, hQs]
      simp [Polynomial.eval_mul, Polynomial.eval_sub]
    have hW_β₁ : Polynomial.eval β₁ W₀ = 0 := by
      dsimp [W₀]; rw [hW_DH, Polynomial.eval_mul, hH_β₁, mul_zero]
    have hW_β₂ : Polynomial.eval β₂ W₀ = 0 := by
      dsimp [W₀]; rw [hW_DH, Polynomial.eval_mul, hH_β₂, mul_zero]
    have hu_lin1 := isUnit_linear_factor_of_wronskian_root_dvd_bivHomog_negRow
      (le_max_left u₀.natDegree v₀.natDegree) hrel_GW hBW_dvd_Bu β₁ hW_β₁ (hH_cop β₁ hH_β₁)
    have hu_lin2 := isUnit_linear_factor_of_wronskian_root_dvd_bivHomog_negRow
      (le_max_left u₀.natDegree v₀.natDegree) hrel_GW hBW_dvd_Bu β₂ hW_β₂ (hH_cop β₂ hH_β₂)
    exact not_two_distinct_linear_W1_units_negRow φ hG₀ hφ_w hβ₂_ne hu_lin1 hu_lin2
  · -- Case 2: `deg u₀ = m_uv ≥ 1` (`deg v₀ ≤ deg u₀`)
    have hu₀_max : u₀.natDegree = m_uv := by dsimp [m_uv]; omega
    have hrel_G_Bu : IsRelPrime G₀ (bivHomog m_uv u₀ G₀ W₁) :=
      isRelPrime_bivHomog_of_coeff_ne_zero
        (by rw [← hu₀_max]; exact Polynomial.leadingCoeff_ne_zero.mpr hu₀) hrel_GW
    have hQγ_dvd_Q₂ : Q_γ ∣ Q₂ := ⟨bivHomog W₀.natDegree W₀ G₀ W₁, by rw [hQ₂_W]; ring⟩
    have hu_Qγ : IsUnit Q_γ := by
      by_contra hnu_Qγ
      obtain ⟨σ, hσ, hσ_Qγ⟩ := WfDvdMonoid.exists_irreducible_factor hnu_Qγ hQγ_ne
      have hσ_Bu : σ ∣ bivHomog m_uv u₀ G₀ W₁ :=
        dvd_trans hσ_Qγ (dvd_trans hQγ_dvd_Q₂ hQ₂_dvd_Bu)
      have hnσG : ¬ (σ ∣ G₀) := fun hσG => hσ.not_isUnit (hrel_G_Bu hσG hσ_Bu)
      have hσ_GJ := dvd_trans hσ_Qγ (dvd_trans hQγ_dvd_Q₂ hQ₂_dvd_GJ)
      have hσ_J : σ ∣ MvPolynomial.aeval ![F₁, F₂]
          (numJac ((X 0 : MvPolynomial (Fin 2) L) ^ p₁ * (X 1) ^ p₂)
            ((X 0) ^ r₁₁ * (X 1) ^ r₁₂) 1) := by
        have h1 : ((X 0 : MvPolynomial (Fin 2) L) ^ 0 * (X 1) ^ 0) = 1 := by simp
        rw [← h1]
        exact (hσ.prime.dvd_or_dvd hσ_GJ).resolve_left hnσG
      have hσ_MF : σ ∣ G₀ ^ (d - m_uv) * G₂ := by
        rw [← hMF_G₂]
        exact irreducible_dvd_MF_of_dvd_numJac_monomial_one hunimod hσ hσ_J
      have hσ_G₂ : σ ∣ G₂ :=
        (hσ.prime.dvd_or_dvd hσ_MF).resolve_left
          (fun h => hnσG (hσ.prime.dvd_of_dvd_pow h))
      have hBv_Qγ := hBv_Qγ_raw
      rw [hR₂F_one, mul_one] at hBv_Qγ
      have hσ_Gpow : σ ∣ G₀ ^ (2 * m_uv - 1 - W₀.natDegree) := by
        have hsub : G₀ ^ (2 * m_uv - 1 - W₀.natDegree) =
            G₂ * bivHomog (d - 1 + m_uv - W₀.natDegree) q G₀ W₁ -
              bivHomog m_uv v₀ G₀ W₁ * Q_γ := by
          linear_combination hBv_Qγ
        rw [hsub]
        exact dvd_sub (dvd_mul_of_dvd_left hσ_G₂ _) (dvd_mul_of_dvd_right hσ_Qγ _)
      exact hnσG (hσ.prime.dvd_of_dvd_pow hσ_Gpow)
    obtain ⟨hMF_sym, _⟩ :=
      symm_MF_and_R1F_of_R2_one hwr hpar hu₀ φ Ψ p₁ p₂ r₁₁ r₁₂ hΨ_inv0 hΨ_inv1 hF₁ hF₂
    have hQγ_pull :=
      reducedEliminant_Qgamma_pullback_eq φ hW₀_ne hW₀_lo hG₀ hφ_w hQ₂_W hQ₂_pull
    dsimp only at hQγ_pull
    rw [hMF_sym] at hQγ_pull
    by_cases hW_min : W₀.natDegree = m_uv - 1
    · have hk0 : W₀.natDegree - (m_uv - 1) = 0 := by omega
      rw [hk0, pow_zero, mul_one] at hQγ_pull
      exact not_isUnit_Qgamma_of_k_zero_inv_sweepT2 hwr φ hQγ_pull hu_Qγ
    · have hW_ge_m : m_uv ≤ W₀.natDegree := by dsimp [W₀, m_uv] at hW₀_lo hW_min ⊢; omega
      obtain ⟨D_wu, H, hD_ne, hH_ne, hW_DH, hdeg_D, hH_cop⟩ :=
        exists_wronskian_coprime_quotient_algClosed hu₀_pos hbez hW₀_ne
      have hWH_deg : W₀.natDegree = D_wu.natDegree + H.natDegree := by
        dsimp [W₀]; rw [hW_DH, Polynomial.natDegree_mul hD_ne hH_ne]
      obtain ⟨SH, hSH_len, hH_fac⟩ := exists_list_linear_factors_algClosed H hH_ne
      rcases SH with _ | ⟨β₁, SH'⟩
      · simp only [List.length_nil] at hSH_len; omega
      have hH_β₁ : Polynomial.eval β₁ H = 0 := by
        rw [hH_fac]; simp [List.map_cons, List.prod_cons]
      have hW_β₁ : Polynomial.eval β₁ W₀ = 0 := by
        dsimp [W₀]; rw [hW_DH, Polynomial.eval_mul, hH_β₁, mul_zero]
      have hu_lin1 := isUnit_linear_factor_of_wronskian_root_dvd_bivHomog_negRow
        (le_max_left u₀.natDegree v₀.natDegree) hrel_GW hBW_dvd_Bu β₁ hW_β₁ (hH_cop β₁ hH_β₁)
      exact not_isUnit_Qgamma_and_linear_W1_of_inv_sweepT2 hwr (W₀.natDegree - (m_uv - 1))
        φ hG₀ hφ_w hQγ_pull hu_Qγ β₁ hu_lin1

/-- **Unconditional All-Curve, All-Velocity Exclusion for Monomial-Inverse `R₁ = 1` Post-Cremona
Maps Over Algebraically Closed Fields `L`**:
Coordinate transposition `(U, V) ↦ (V, U)` reduces `R₁ = 1` directly to `R₂ = 1`. -/
theorem not_isPlanarKellerPair_of_arbitrary_preCremona_monomialR1One_algClosed
    {L : Type*} [Field L] [CharZero L] [IsAlgClosed L]
    {p q u₀ v₀ au bv : Polynomial L}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v₀ = q.derivative * u₀) (hu₀ : u₀ ≠ 0)
    (hbez : au * u₀ + bv * v₀ = 1)
    (φ Ψ : FractionRing (MvPolynomial (Fin 2) L) ≃ₐ[L] FractionRing (MvPolynomial (Fin 2) L))
    (p₁ p₂ r₂₁ r₂₂ : ℕ)
    (hunimod : (p₁ : ℤ) * (r₂₂ : ℤ) - (p₂ : ℤ) * (r₂₁ : ℤ) = 1 ∨
      (p₁ : ℤ) * (r₂₂ : ℤ) - (p₂ : ℤ) * (r₂₁ : ℤ) = -1)
    {F₁ F₂ : MvPolynomial (Fin 2) L}
    (hΨ_inv0 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
        (X 0)) =
      algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) 1 /
        algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
          ((X 0 : MvPolynomial (Fin 2) L) ^ p₁ * (X 1) ^ p₂))
    (hΨ_inv1 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
        (X 1)) =
      algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
          ((X 0 : MvPolynomial (Fin 2) L) ^ r₂₁ * (X 1) ^ r₂₂) /
        algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
          ((X 0 : MvPolynomial (Fin 2) L) ^ p₁ * (X 1) ^ p₂))
    (hF₁ : algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) F₁ =
      φ (sweepFieldEmbedding hwr hpar hu₀ (Ψ (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 0)))))
    (hF₂ : algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) F₂ =
      φ (sweepFieldEmbedding hwr hpar hu₀ (Ψ (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 1))))) :
    ¬ IsPlanarKellerPair F₁ F₂ := by
  let am := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
  have hv₀ : v₀ ≠ 0 := by
    intro hv0
    rw [hv0, mul_zero] at hpar
    have hq'0 : q.derivative = 0 := (mul_eq_zero.mp hpar.symm).resolve_right hu₀
    apply hwr
    rw [hq'0, Polynomial.derivative_zero, mul_zero, zero_mul]
  have hwr_sw : q.derivative * p.derivative.derivative ≠
      p.derivative * q.derivative.derivative := hwr.symm
  have hpar_sw : q.derivative * u₀ = p.derivative * v₀ := hpar.symm
  have hbez_sw : bv * v₀ + au * u₀ = 1 := by linear_combination hbez
  let swapHom : MvPolynomial (Fin 2) L →ₐ[L] MvPolynomial (Fin 2) L :=
    MvPolynomial.aeval ![X 1, X 0]
  have hswap_idem : swapHom.comp swapHom = AlgHom.id L (MvPolynomial (Fin 2) L) := by
    apply MvPolynomial.algHom_ext; intro i
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> simp [swapHom]
  let α_sw : MvPolynomial (Fin 2) L ≃ₐ[L] MvPolynomial (Fin 2) L :=
    AlgEquiv.ofAlgHom swapHom swapHom hswap_idem hswap_idem
  let Ψ_sw := Ψ.trans (cremonaOfPolyAut α_sw)
  have hα_symm0 : (cremonaOfPolyAut α_sw).symm (am (X 0)) = am (X 1) := by
    apply (cremonaOfPolyAut α_sw).injective
    rw [AlgEquiv.apply_symm_apply, cremonaOfPolyAut_algebraMap]
    simp [α_sw, swapHom, am]
  have hα_symm1 : (cremonaOfPolyAut α_sw).symm (am (X 1)) = am (X 0) := by
    apply (cremonaOfPolyAut α_sw).injective
    rw [AlgEquiv.apply_symm_apply, cremonaOfPolyAut_algebraMap]
    simp [α_sw, swapHom, am]
  have hΨ_sw_inv0 : Ψ_sw.symm (am (X 0)) =
      am ((X 0 : MvPolynomial (Fin 2) L) ^ r₂₁ * (X 1) ^ r₂₂) /
        am ((X 0 : MvPolynomial (Fin 2) L) ^ p₁ * (X 1) ^ p₂) := by
    change Ψ.symm ((cremonaOfPolyAut α_sw).symm (am (X 0))) = _
    rw [hα_symm0]; exact hΨ_inv1
  have hΨ_sw_inv1 : Ψ_sw.symm (am (X 1)) =
      am 1 / am ((X 0 : MvPolynomial (Fin 2) L) ^ p₁ * (X 1) ^ p₂) := by
    change Ψ.symm ((cremonaOfPolyAut α_sw).symm (am (X 1))) = _
    rw [hα_symm1]; exact hΨ_inv0
  have hsweep_sw : ∀ z : FractionRing (MvPolynomial (Fin 2) L),
      sweepFieldEmbedding hwr_sw hpar_sw hv₀ (cremonaOfPolyAut α_sw z) =
        sweepFieldEmbedding hwr hpar hu₀ z := by
    let hom1 : FractionRing (MvPolynomial (Fin 2) L) →+* FractionRing (MvPolynomial (Fin 2) L) :=
      (sweepFieldEmbedding hwr_sw hpar_sw hv₀).toRingHom.comp (cremonaOfPolyAut α_sw).toRingHom
    let hom2 : FractionRing (MvPolynomial (Fin 2) L) →+* FractionRing (MvPolynomial (Fin 2) L) :=
      (sweepFieldEmbedding hwr hpar hu₀).toRingHom
    have heq : hom1 = hom2 := by
      apply IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial (Fin 2) L))
      apply MvPolynomial.ringHom_ext
      · intro c_s
        change sweepFieldEmbedding hwr_sw hpar_sw hv₀
            (cremonaOfPolyAut α_sw (am (MvPolynomial.C c_s))) =
          sweepFieldEmbedding hwr hpar hu₀ (am (MvPolynomial.C c_s))
        rw [cremonaOfPolyAut_algebraMap, sweepFieldEmbedding_algebraMap,
          sweepFieldEmbedding_algebraMap]
        simp [α_sw, swapHom]
      · intro i
        change sweepFieldEmbedding hwr_sw hpar_sw hv₀ (cremonaOfPolyAut α_sw (am (X i))) =
          sweepFieldEmbedding hwr hpar hu₀ (am (X i))
        rw [cremonaOfPolyAut_algebraMap, sweepFieldEmbedding_algebraMap,
          sweepFieldEmbedding_algebraMap]
        rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
          simp [α_sw, swapHom, sweepT₁, sweepT₂]
    exact fun z => congrArg (fun ψ => ψ z) heq
  have hF₁_sw : am F₁ = φ (sweepFieldEmbedding hwr_sw hpar_sw hv₀ (Ψ_sw (am (X 0)))) := by
    change am F₁ = φ (sweepFieldEmbedding hwr_sw hpar_sw hv₀
      (cremonaOfPolyAut α_sw (Ψ (am (X 0)))))
    rw [hsweep_sw]; exact hF₁
  have hF₂_sw : am F₂ = φ (sweepFieldEmbedding hwr_sw hpar_sw hv₀ (Ψ_sw (am (X 1)))) := by
    change am F₂ = φ (sweepFieldEmbedding hwr_sw hpar_sw hv₀
      (cremonaOfPolyAut α_sw (Ψ (am (X 1)))))
    rw [hsweep_sw]; exact hF₂
  exact not_isPlanarKellerPair_of_arbitrary_preCremona_monomialR2One_algClosed
    hwr_sw hpar_sw hv₀ hbez_sw φ Ψ_sw p₁ p₂ r₂₁ r₂₂ hunimod hΨ_sw_inv0 hΨ_sw_inv1 hF₁_sw hF₂_sw

universe u

/-- **Universal General-Field Descent for `GL₂(ℤ)` Post-Cremona Exclusions**:
Reduces exclusion of `laurentMonomialCremona K a b c d hdet` over any characteristic-zero field `K`
(across all curves, all nonzero tangent-parallel velocities, and all `φ ∈ Cr₂(K)`) to primitive
coprime velocities `(u₀, v₀)` over `L = AlgebraicClosure K`. -/
theorem not_isPlanarKellerPair_of_algClosed_laurentMonomial
    {K : Type u} [Field K] [CharZero K]
    (a b c d : ℤ) (hdet : a * d - b * c = 1 ∨ a * d - b * c = -1)
    (hexcl_algClosed :
      ∀ {L : Type u} [Field L] [CharZero L] [IsAlgClosed L]
        {p q u₀ v₀ au bv : Polynomial L}
        (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
        (hpar : p.derivative * v₀ = q.derivative * u₀) (hu₀ : u₀ ≠ 0)
        (_hbez : au * u₀ + bv * v₀ = 1)
        (φ : FractionRing (MvPolynomial (Fin 2) L) ≃ₐ[L] FractionRing (MvPolynomial (Fin 2) L))
        {F₁ F₂ : MvPolynomial (Fin 2) L},
        algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) F₁ =
          φ (sweepFieldEmbedding hwr hpar hu₀
            (laurentMonomialCremona L a b c d hdet
              (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
                (X 0)))) →
        algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) F₂ =
          φ (sweepFieldEmbedding hwr hpar hu₀
            (laurentMonomialCremona L a b c d hdet
              (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
                (X 1)))) →
        ¬ IsPlanarKellerPair F₁ F₂)
    {p q u v : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0)
    (φ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    {F₁ F₂ : MvPolynomial (Fin 2) K}
    (hF₁ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₁ =
      φ (sweepFieldEmbedding hwr hpar hu (laurentMonomialCremona K a b c d hdet
          (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)))))
    (hF₂ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₂ =
      φ (sweepFieldEmbedding hwr hpar hu (laurentMonomialCremona K a b c d hdet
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
            map_add, map_mul, MvPolynomial.map_X, map_aeval_X_poly_negRow]; rfl
        · simp only [MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero, sweepT₂,
            map_add, map_mul, MvPolynomial.map_X, map_aeval_X_poly_negRow]; rfl
    exact fun z => congrArg (fun ψ => ψ z) heq
  let ΨK := laurentMonomialCremona K a b c d hdet
  let ΨL := laurentMonomialCremona L a b c d hdet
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
      rw [pderiv_map_mvPoly_negRow, pderiv_map_mvPoly_negRow,
        pderiv_map_mvPoly_negRow, pderiv_map_mvPoly_negRow,
        map_sub, map_mul, map_mul]
    rw [hmap_jb, huK, MvPolynomial.map_C]; rfl
  obtain ⟨dv, u₀, v₀, au, bv, hdv_ne, hu₀, huL_eq, hvL_eq, hpar₀, hbez⟩ :=
    exists_primitive_velocity hparL huL
  let φL' := (velocityScalingCremona dv hdv_ne).trans φL
  have hFL₁ : amL (MvPolynomial.map iKL F₁) =
      φL' (sweepFieldEmbedding hwrL hpar₀ hu₀ (ΨL (amL (X 0)))) := by
    change amL (MvPolynomial.map iKL F₁) =
      φL (velocityScalingCremona dv hdv_ne (sweepFieldEmbedding hwrL hpar₀ hu₀ (ΨL (amL (X 0)))))
    rw [← sweepFieldEmbedding_eq_velocityScalingCremona_comp hwrL hparL huL hdv_ne hu₀
        huL_eq hvL_eq hpar₀,
      ← hΨ0_bc, hsweep_comm,
      show φL (baseChangeFracHom iKL _) = baseChangeFracHom iKL (φ _) from
        baseChangeCremona_fracHom iKL φ _,
      ← hF₁, baseChangeFracHom_algebraMap]
  have hFL₂ : amL (MvPolynomial.map iKL F₂) =
      φL' (sweepFieldEmbedding hwrL hpar₀ hu₀ (ΨL (amL (X 1)))) := by
    change amL (MvPolynomial.map iKL F₂) =
      φL (velocityScalingCremona dv hdv_ne (sweepFieldEmbedding hwrL hpar₀ hu₀ (ΨL (amL (X 1)))))
    rw [← sweepFieldEmbedding_eq_velocityScalingCremona_comp hwrL hparL huL hdv_ne hu₀
        huL_eq hvL_eq hpar₀,
      ← hΨ1_bc, hsweep_comm,
      show φL (baseChangeFracHom iKL _) = baseChangeFracHom iKL (φ _) from
        baseChangeCremona_fracHom iKL φ _,
      ← hF₂, baseChangeFracHom_algebraMap]
  exact hexcl_algClosed hwrL hpar₀ hu₀ hbez φL' hFL₁ hFL₂ hKL


/-- **Unconditional General-Field Exclusion of Negative-Row & Mixed-Pole `GL₂(ℤ)` Post-Cremona
Transformations**:
Over any characteristic-zero field `K`, for **every** `(a, b, c, d)` with `a d - b c = ± 1` whose
inverse exponents `α₁ = δ d`, `β₁ = -δ b`, `α₂ = -δ c`, `β₂ = δ a` (`δ = a d - b c`) satisfy either
`R₂ = 1` (`α₂ ≤ 0 ∧ β₂ ≤ 0 ∧ α₂ ≤ α₁ ∧ β₂ ≤ β₁`) or `R₁ = 1`
(`α₁ ≤ 0 ∧ β₁ ≤ 0 ∧ α₁ ≤ α₂ ∧ β₁ ≤ β₂`), **100% of `φ ∈ Cr₂(K)`**, all non-collinear polynomial
curves `(p, q)`, and all nonzero tangent-parallel velocities `(u, v)` are excluded. -/
theorem not_isPlanarKellerPair_of_arbitrary_preCremona_negativeRowLaurentMonomial
    {K : Type*} [Field K] [CharZero K]
    (a b c d : ℤ) (hdet : a * d - b * c = 1 ∨ a * d - b * c = -1)
    (hrow :
      (-(a * d - b * c) * c ≤ 0 ∧ (a * d - b * c) * a ≤ 0 ∧
        -(a * d - b * c) * c ≤ (a * d - b * c) * d ∧
        (a * d - b * c) * a ≤ -(a * d - b * c) * b) ∨
      ((a * d - b * c) * d ≤ 0 ∧ -(a * d - b * c) * b ≤ 0 ∧
        (a * d - b * c) * d ≤ -(a * d - b * c) * c ∧
        -(a * d - b * c) * b ≤ (a * d - b * c) * a))
    {p q u v : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0)
    (φ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    {F₁ F₂ : MvPolynomial (Fin 2) K}
    (hF₁ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₁ =
      φ (sweepFieldEmbedding hwr hpar hu (laurentMonomialCremona K a b c d hdet
          (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)))))
    (hF₂ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₂ =
      φ (sweepFieldEmbedding hwr hpar hu (laurentMonomialCremona K a b c d hdet
          (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1))))) :
    ¬ IsPlanarKellerPair F₁ F₂ := by
  refine not_isPlanarKellerPair_of_algClosed_laurentMonomial a b c d hdet
    (fun {L} _ _ _ {p' q' u₀ v₀ au bv} hwr' hpar' hu₀' hbez' φ' {G₁ G₂} hG₁ hG₂ => ?_)
    hwr hpar hu φ hF₁ hF₂
  let am := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
  have hinj : Function.Injective am := IsFractionRing.injective _ _
  have hX0_ne : am (X 0) ≠ 0 :=
    fun h0 => MvPolynomial.X_ne_zero (0 : Fin 2) (hinj (h0.trans (map_zero am).symm))
  have hX1_ne : am (X 1) ≠ 0 :=
    fun h0 => MvPolynomial.X_ne_zero (1 : Fin 2) (hinj (h0.trans (map_zero am).symm))
  let α₁ : ℤ := (a * d - b * c) * d
  let β₁ : ℤ := -(a * d - b * c) * b
  let α₂ : ℤ := -(a * d - b * c) * c
  let β₂ : ℤ := (a * d - b * c) * a
  have hdet_inv : α₁ * β₂ - β₁ * α₂ = 1 ∨ α₁ * β₂ - β₁ * α₂ = -1 := by
    have hcube : α₁ * β₂ - β₁ * α₂ = (a * d - b * c) * (a * d - b * c) * (a * d - b * c) := by
      dsimp [α₁, β₁, α₂, β₂]; ring
    rw [hcube]
    rcases hdet with h1 | hm1
    · left; rw [h1]; norm_num
    · right; rw [hm1]; norm_num
  rcases hrow with ⟨hα₂, hβ₂, hα₂₁, hβ₂₁⟩ | ⟨hα₁, hβ₁, hα₁₂, hβ₁₂⟩
  · let p₁ : ℕ := (-α₂).toNat
    let p₂ : ℕ := (-β₂).toNat
    let r₁₁ : ℕ := (α₁ - α₂).toNat
    let r₁₂ : ℕ := (β₁ - β₂).toNat
    have hp₁ : (p₁ : ℤ) = -α₂ := Int.toNat_of_nonneg (by dsimp [α₂]; omega)
    have hp₂ : (p₂ : ℤ) = -β₂ := Int.toNat_of_nonneg (by dsimp [β₂]; omega)
    have hr₁₁ : (r₁₁ : ℤ) = α₁ - α₂ := Int.toNat_of_nonneg (by dsimp [α₁, α₂]; omega)
    have hr₁₂ : (r₁₂ : ℤ) = β₁ - β₂ := Int.toNat_of_nonneg (by dsimp [β₁, β₂]; omega)
    have hunimod : (p₁ : ℤ) * (r₁₂ : ℤ) - (p₂ : ℤ) * (r₁₁ : ℤ) = 1 ∨
        (p₁ : ℤ) * (r₁₂ : ℤ) - (p₂ : ℤ) * (r₁₁ : ℤ) = -1 := by
      have hid : (p₁ : ℤ) * (r₁₂ : ℤ) - (p₂ : ℤ) * (r₁₁ : ℤ) = α₁ * β₂ - β₁ * α₂ := by
        rw [hp₁, hp₂, hr₁₁, hr₁₂]; ring
      rwa [hid]
    have hinv0 : (laurentMonomialCremona L a b c d hdet).symm (am (X 0)) =
        am ((X 0 : MvPolynomial (Fin 2) L) ^ r₁₁ * (X 1) ^ r₁₂) /
          am ((X 0 : MvPolynomial (Fin 2) L) ^ p₁ * (X 1) ^ p₂) := by
      dsimp [am]
      rw [laurentMonomialCremona_symm_X_zero,
        zpow_sub_natCast_mul_eq_div hX0_ne hX1_ne
          (by dsimp [α₁] at hr₁₁ hp₁; omega : (a * d - b * c) * d = (r₁₁ : ℤ) - p₁)
          (by dsimp [β₁] at hr₁₂ hp₂; omega : -(a * d - b * c) * b = (r₁₂ : ℤ) - p₂)]
      simp only [am, map_mul, map_pow]
    have hinv1 : (laurentMonomialCremona L a b c d hdet).symm (am (X 1)) =
        am 1 / am ((X 0 : MvPolynomial (Fin 2) L) ^ p₁ * (X 1) ^ p₂) := by
      dsimp [am]
      rw [laurentMonomialCremona_symm_X_one,
        zpow_sub_natCast_mul_eq_div hX0_ne hX1_ne
          (by dsimp [α₂] at hp₁; omega : -(a * d - b * c) * c = ((0 : ℕ) : ℤ) - p₁)
          (by dsimp [β₂] at hp₂; omega : (a * d - b * c) * a = ((0 : ℕ) : ℤ) - p₂)]
      simp only [am, pow_zero, one_mul, map_one, map_mul, map_pow]
    exact not_isPlanarKellerPair_of_arbitrary_preCremona_monomialR2One_algClosed
      hwr' hpar' hu₀' hbez' φ' (laurentMonomialCremona L a b c d hdet)
      p₁ p₂ r₁₁ r₁₂ hunimod hinv0 hinv1 hG₁ hG₂
  · let p₁ : ℕ := (-α₁).toNat
    let p₂ : ℕ := (-β₁).toNat
    let r₂₁ : ℕ := (α₂ - α₁).toNat
    let r₂₂ : ℕ := (β₂ - β₁).toNat
    have hp₁ : (p₁ : ℤ) = -α₁ := Int.toNat_of_nonneg (by dsimp [α₁]; omega)
    have hp₂ : (p₂ : ℤ) = -β₁ := Int.toNat_of_nonneg (by dsimp [β₁]; omega)
    have hr₂₁ : (r₂₁ : ℤ) = α₂ - α₁ := Int.toNat_of_nonneg (by dsimp [α₁, α₂]; omega)
    have hr₂₂ : (r₂₂ : ℤ) = β₂ - β₁ := Int.toNat_of_nonneg (by dsimp [β₁, β₂]; omega)
    have hunimod : (p₁ : ℤ) * (r₂₂ : ℤ) - (p₂ : ℤ) * (r₂₁ : ℤ) = 1 ∨
        (p₁ : ℤ) * (r₂₂ : ℤ) - (p₂ : ℤ) * (r₂₁ : ℤ) = -1 := by
      have hid : (p₁ : ℤ) * (r₂₂ : ℤ) - (p₂ : ℤ) * (r₂₁ : ℤ) = -(α₁ * β₂ - β₁ * α₂) := by
        rw [hp₁, hp₂, hr₂₁, hr₂₂]; ring
      rw [hid]
      rcases hdet_inv with h1 | hm1
      · right; rw [h1]
      · left; rw [hm1]; norm_num
    have hinv0 : (laurentMonomialCremona L a b c d hdet).symm (am (X 0)) =
        am 1 / am ((X 0 : MvPolynomial (Fin 2) L) ^ p₁ * (X 1) ^ p₂) := by
      dsimp [am]
      rw [laurentMonomialCremona_symm_X_zero,
        zpow_sub_natCast_mul_eq_div hX0_ne hX1_ne
          (by dsimp [α₁] at hp₁; omega : (a * d - b * c) * d = ((0 : ℕ) : ℤ) - p₁)
          (by dsimp [β₁] at hp₂; omega : -(a * d - b * c) * b = ((0 : ℕ) : ℤ) - p₂)]
      simp only [am, pow_zero, one_mul, map_one, map_mul, map_pow]
    have hinv1 : (laurentMonomialCremona L a b c d hdet).symm (am (X 1)) =
        am ((X 0 : MvPolynomial (Fin 2) L) ^ r₂₁ * (X 1) ^ r₂₂) /
          am ((X 0 : MvPolynomial (Fin 2) L) ^ p₁ * (X 1) ^ p₂) := by
      dsimp [am]
      rw [laurentMonomialCremona_symm_X_one,
        zpow_sub_natCast_mul_eq_div hX0_ne hX1_ne
          (by dsimp [α₂] at hr₂₁ hp₁; omega : -(a * d - b * c) * c = (r₂₁ : ℤ) - p₁)
          (by dsimp [β₂] at hr₂₂ hp₂; omega : (a * d - b * c) * a = (r₂₂ : ℤ) - p₂)]
      simp only [am, map_mul, map_pow]
    exact not_isPlanarKellerPair_of_arbitrary_preCremona_monomialR1One_algClosed
      hwr' hpar' hu₀' hbez' φ' (laurentMonomialCremona L a b c d hdet)
      p₁ p₂ r₂₁ r₂₂ hunimod hinv0 hinv1 hG₁ hG₂

/-- **Unconditional Full Double-Coset Exclusion `Aut(𝔸²_K) ∘ Ψ ∘ Aff₂(K)` for All Negative-Row /
Mixed-Pole `GL₂(ℤ)` Post-Cremona Transformations**:
Upgrades `not_isPlanarKellerPair_of_arbitrary_preCremona_negativeRowLaurentMonomial` to the full
two-sided double coset `Aut(𝔸²_K) ∘ Ψ ∘ Aff₂(K)` across **100% of `φ ∈ Cr₂(K)`**. -/
theorem not_isPlanarKellerPair_of_arbitrary_preCremona_negativeRowLaurentMonomialWithFullAff
    {K : Type*} [Field K] [CharZero K]
    (a b c d : ℤ) (hdet : a * d - b * c = 1 ∨ a * d - b * c = -1)
    (hrow :
      (-(a * d - b * c) * c ≤ 0 ∧ (a * d - b * c) * a ≤ 0 ∧
        -(a * d - b * c) * c ≤ (a * d - b * c) * d ∧
        (a * d - b * c) * a ≤ -(a * d - b * c) * b) ∨
      ((a * d - b * c) * d ≤ 0 ∧ -(a * d - b * c) * b ≤ 0 ∧
        (a * d - b * c) * d ≤ -(a * d - b * c) * c ∧
        -(a * d - b * c) * b ≤ (a * d - b * c) * a))
    {p q u v : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0)
    (φ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    (α_post α_aff : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K)
    (haff : IsAffinePolyAut α_aff)
    {F₁ F₂ : MvPolynomial (Fin 2) K}
    (hF₁ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₁ =
      φ (sweepFieldEmbedding hwr hpar hu
        (((cremonaOfPolyAut α_post).trans
            ((laurentMonomialCremona K a b c d hdet).trans (cremonaOfPolyAut α_aff)))
          (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)))))
    (hF₂ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₂ =
      φ (sweepFieldEmbedding hwr hpar hu
        (((cremonaOfPolyAut α_post).trans
            ((laurentMonomialCremona K a b c d hdet).trans (cremonaOfPolyAut α_aff)))
          (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1))))) :
    ¬ IsPlanarKellerPair F₁ F₂ :=
  not_isPlanarKellerPair_of_postAut_preAff_conjugate
    (laurentMonomialCremona K a b c d hdet)
    (fun {_ _ _ _} hwr' hpar' hu' φ' {_ _} hG₁ hG₂ =>
      not_isPlanarKellerPair_of_arbitrary_preCremona_negativeRowLaurentMonomial
        a b c d hdet hrow hwr' hpar' hu' φ' hG₁ hG₂)
    hwr hpar hu φ α_post α_aff haff hF₁ hF₂

/-- **Speyer Canonical Tangent-Sweep Corollary for Negative-Row / Mixed-Pole `GL₂(ℤ)` Double Cosets**:
Applies `not_isPlanarKellerPair_of_arbitrary_preCremona_negativeRowLaurentMonomialWithFullAff` to
any canonical tangent sweep `(p(w) + γ p'(w), q(w) + γ q'(w))` (`p' q'' ≠ q' p''`). -/
theorem speyer_canonical_arbitrary_preCremona_negativeRowLaurentMonomialWithFullAff_exclusion
    {K : Type*} [Field K] [CharZero K]
    (a b c d : ℤ) (hdet : a * d - b * c = 1 ∨ a * d - b * c = -1)
    (hrow :
      (-(a * d - b * c) * c ≤ 0 ∧ (a * d - b * c) * a ≤ 0 ∧
        -(a * d - b * c) * c ≤ (a * d - b * c) * d ∧
        (a * d - b * c) * a ≤ -(a * d - b * c) * b) ∨
      ((a * d - b * c) * d ≤ 0 ∧ -(a * d - b * c) * b ≤ 0 ∧
        (a * d - b * c) * d ≤ -(a * d - b * c) * c ∧
        -(a * d - b * c) * b ≤ (a * d - b * c) * a))
    {p q : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (φ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    (α_post α_aff : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K)
    (haff : IsAffinePolyAut α_aff)
    {F₁ F₂ : MvPolynomial (Fin 2) K}
    (hF₁ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₁ =
      φ (sweepFieldEmbedding hwr (mul_comm p.derivative q.derivative)
        (fun h0 => hwr (by rw [h0, zero_mul, Polynomial.derivative_zero, mul_zero]))
        (((cremonaOfPolyAut α_post).trans
            ((laurentMonomialCremona K a b c d hdet).trans (cremonaOfPolyAut α_aff)))
          (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)))))
    (hF₂ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₂ =
      φ (sweepFieldEmbedding hwr (mul_comm p.derivative q.derivative)
        (fun h0 => hwr (by rw [h0, zero_mul, Polynomial.derivative_zero, mul_zero]))
        (((cremonaOfPolyAut α_post).trans
            ((laurentMonomialCremona K a b c d hdet).trans (cremonaOfPolyAut α_aff)))
          (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1))))) :
    ¬ IsPlanarKellerPair F₁ F₂ :=
  not_isPlanarKellerPair_of_arbitrary_preCremona_negativeRowLaurentMonomialWithFullAff
    a b c d hdet hrow hwr (mul_comm p.derivative q.derivative)
    (fun h0 => hwr (by rw [h0, zero_mul, Polynomial.derivative_zero, mul_zero]))
    φ α_post α_aff haff hF₁ hF₂

/-- **Concrete Non-Vacuity Witness (`Ψ(U, V) = (U² V, U⁻³ V⁻²)`, `Ψ⁻¹(u₁, u₂) = (u₁² u₂, u₁⁻³ u₂⁻²)`)**:
Unconditional exclusion of the degree-5 mixed-pole `GL₂(ℤ)` involution (`M = u₁³ u₂²`,
`R₁ = u₁⁵ u₂³`, `R₂ = 1`, outside `PGL₃(K)` and outside all de Jonquières families) and its full
double coset `Aut(𝔸²_K) ∘ Ψ ∘ Aff₂(K)` across **100% of `φ ∈ Cr₂(K)`**. -/
theorem not_isPlanarKellerPair_mixedPoleNegativeRow_example
    {K : Type*} [Field K] [CharZero K]
    {p q u v : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0)
    (φ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    (α_post α_aff : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K)
    (haff : IsAffinePolyAut α_aff)
    {F₁ F₂ : MvPolynomial (Fin 2) K}
    (hF₁ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₁ =
      φ (sweepFieldEmbedding hwr hpar hu
        (((cremonaOfPolyAut α_post).trans
            ((laurentMonomialCremona K 2 1 (-3) (-2) (Or.inr (by norm_num))).trans
              (cremonaOfPolyAut α_aff)))
          (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)))))
    (hF₂ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₂ =
      φ (sweepFieldEmbedding hwr hpar hu
        (((cremonaOfPolyAut α_post).trans
            ((laurentMonomialCremona K 2 1 (-3) (-2) (Or.inr (by norm_num))).trans
              (cremonaOfPolyAut α_aff)))
          (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1))))) :
    ¬ IsPlanarKellerPair F₁ F₂ :=
  not_isPlanarKellerPair_of_arbitrary_preCremona_negativeRowLaurentMonomialWithFullAff
    2 1 (-3) (-2) (Or.inr (by norm_num)) (Or.inl (by norm_num))
    hwr hpar hu φ α_post α_aff haff hF₁ hF₂

end

end TruthMines.PlanarJacobianCremona
