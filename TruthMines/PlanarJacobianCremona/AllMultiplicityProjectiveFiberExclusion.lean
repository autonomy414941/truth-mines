import TruthMines.PlanarJacobianCremona.FiberAffineEliminantQuotient

/-!
# All-Multiplicity Projective-Fiber De Jonquières Post-Cremona Exclusions (`Ψ_m(U, V) = (1/U, V / U^m)`)

Building on `FiberAffineEliminantQuotient.lean`, this module resolves the arbitrary-multiplicity
non-squarefree projective-fiber de Jonquières post-Cremona family
`Ψ_m(U, V) = (1/U, V / U^m)` (`M = u₁^m`, `m ≥ 1`, where `M` has arbitrary multiplicity `m`) and
its pencil-preserving double-coset conjugates `Aut(𝔸²_K) ∘ Ψ_m ∘ Aff₂^(U)(K)` against **100% of
arbitrary-depth pre-Cremona maps `Φ ∈ Cr₂(K)`**:

1. **`not_isPlanarKellerPair_of_arbitrary_preCremona_allMultiplicityProjectiveFiberPost_algClosed`**:
   over any characteristic-zero algebraically closed field `L`, for **every** multiplicity `m ≥ 2`
   and **every** non-collinear sweep with `deg u₀ = 0`, combines the fiber-affine eliminant
   quotient law `Q₂ · (D₁ W₁ - W₁ E₁) = - B_{u₀}(G₀, W₁)` with the three-term ultrametric minimum
   law on `G₂ B_g + F₂ B_{u₀} = F₁^(m - 1) B_{v₀}` to force uniform prime exponents
   `G₀ = C c₀ · F₁^a₀` (`D₁ G₀ = 0`), eliminating `m_uv ≥ 2` via linear factor splitting of
   `B_{W₀}` and `m_uv = 1` (`d ≥ 3`, `m = d · a₀`) via Euler homogeneous differentiation of `B_p`.
2. Companion descent and `Aut(𝔸²_K) ∘ Ψ_m ∘ Aff₂^(U)(K)` double-coset theorems over arbitrary
   characteristic-zero fields `K` are proved in `AllMultiplicityProjectiveFiberWithAut.lean`.
-/

namespace TruthMines.PlanarJacobianCremona

open MvPolynomial
open TruthMines.JacobianConjecture

noncomputable section

private theorem isRelPrime_X0_X1_mvPoly {K : Type*} [Field K] :
    IsRelPrime (X 0 : MvPolynomial (Fin 2) K) (X 1) := by
  have hirr0 : Irreducible (X 0 : MvPolynomial (Fin 2) K) := by
    have heq : (X 0 : MvPolynomial (Fin 2) K) =
        MvPolynomial.C 1 * X 0 + MvPolynomial.C 0 * X 1 + MvPolynomial.C 0 := by simp
    rw [heq]
    exact irreducible_linear_mvPoly (Or.inl one_ne_zero)
  intro d hd0 hd1
  rcases hirr0.dvd_iff.mp hd0 with hu | hassoc
  · exact hu
  · exfalso
    have h01 : (X 0 : MvPolynomial (Fin 2) K) ∣ X 1 := dvd_trans hassoc.dvd hd1
    rcases h01 with ⟨Q, hQ⟩
    have hev := congrArg (MvPolynomial.aeval ![(0 : K), 1]) hQ
    simp at hev

theorem isRelPrime_of_isPlanarKellerPair {K : Type*} [Field K] [CharZero K]
    {F₁ F₂ : MvPolynomial (Fin 2) K} (hK : IsPlanarKellerPair F₁ F₂) :
    IsRelPrime F₁ F₂ := by
  simpa using isRelPrime_aeval_of_isPlanarKellerPair hK (isRelPrime_X0_X1_mvPoly (K := K))

theorem not_isPlanarKellerPair_of_arbitrary_preCremona_allMultiplicityProjectiveFiberPost_algClosed
    {L : Type*} [Field L] [CharZero L] [IsAlgClosed L]
    {p q u₀ v₀ au bv : Polynomial L}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v₀ = q.derivative * u₀) (hu₀ : u₀ ≠ 0)
    (hbez : au * u₀ + bv * v₀ = 1)
    (m : ℕ) (hm : 2 ≤ m) (hu₀_deg0 : u₀.natDegree = 0)
    (φ : FractionRing (MvPolynomial (Fin 2) L) ≃ₐ[L] FractionRing (MvPolynomial (Fin 2) L))
    {F₁ F₂ : MvPolynomial (Fin 2) L}
    (hF₁ : algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) F₁ =
      φ (sweepFieldEmbedding hwr hpar hu₀
        (laurentMonomialCremona L (-1) 0 (-(m : ℤ)) 1 (Or.inr (by ring))
          (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 0)))))
    (hF₂ : algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) F₂ =
      φ (sweepFieldEmbedding hwr hpar hu₀
        (laurentMonomialCremona L (-1) 0 (-(m : ℤ)) 1 (Or.inr (by ring))
          (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 1))))) :
    ¬ IsPlanarKellerPair F₁ F₂ := by
  intro hK
  let am := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 2) L)
    (FractionRing (MvPolynomial (Fin 2) L))
  let Ψm := laurentMonomialCremona L (-1) 0 (-(m : ℤ)) 1 (Or.inr (by ring))
  let M : MvPolynomial (Fin 2) L := (X 0) ^ m
  let R₁ : MvPolynomial (Fin 2) L := (X 0) ^ (m - 1)
  let R₂ : MvPolynomial (Fin 2) L := X 1
  have hX0_ne : (X 0 : MvPolynomial (Fin 2) L) ≠ 0 := MvPolynomial.X_ne_zero 0
  have hM : M ≠ 0 := pow_ne_zero m hX0_ne
  have hX0F_ne : am (X 0) ≠ 0 := fun h0 => hX0_ne (hinj (h0.trans (map_zero am).symm))
  have hΨ_inv0 : Ψm.symm (am (X 0)) = am R₁ / am M := by
    change (laurentMonomialCremona L (-1) 0 (-(m : ℤ)) 1 (Or.inr (by ring))).symm (am (X 0)) = _
    dsimp [am, M, R₁]
    rw [laurentMonomialCremona_symm_X_zero]
    have h1 : ((-1 : ℤ) * 1 - 0 * -(m : ℤ)) * 1 = -1 := by ring
    have h2 : -((-1 : ℤ) * 1 - 0 * -(m : ℤ)) * 0 = 0 := by ring
    rw [h1, h2, zpow_neg_one, zpow_zero, mul_one]
    have hm_split : m = (m - 1) + 1 := by omega
    nth_rw 2 [hm_split]
    rw [pow_succ, map_mul, map_pow]
    field_simp [hX0F_ne]
  have hΨ_inv1 : Ψm.symm (am (X 1)) = am R₂ / am M := by
    change (laurentMonomialCremona L (-1) 0 (-(m : ℤ)) 1 (Or.inr (by ring))).symm (am (X 1)) = _
    dsimp [am, M, R₂]
    rw [laurentMonomialCremona_symm_X_one]
    have h1 : -((-1 : ℤ) * 1 - 0 * -(m : ℤ)) * -(m : ℤ) = -(m : ℤ) := by ring
    have h2 : ((-1 : ℤ) * 1 - 0 * -(m : ℤ)) * -1 = 1 := by ring
    rw [h1, h2, zpow_neg, zpow_natCast, zpow_one, map_pow]
    field_simp [hX0F_ne]
  have hirr_X0 : Irreducible (X 0 : MvPolynomial (Fin 2) L) := by
    have heq : (X 0 : MvPolynomial (Fin 2) L) =
        MvPolynomial.C 1 * X 0 + MvPolynomial.C 0 * X 1 + MvPolynomial.C 0 := by simp
    rw [heq]
    exact irreducible_linear_mvPoly (Or.inl one_ne_zero)
  have hsqF₁_pair := squarefree_aeval_of_irreducible hK hirr_X0
  have hsqF₁ : Squarefree F₁ := by simpa using hsqF₁_pair.1
  have hnuF₁ : ¬ IsUnit F₁ := by simpa using hsqF₁_pair.2
  have hF₁_ne : F₁ ≠ 0 := fun h0 => not_squarefree_zero (h0 ▸ hsqF₁)
  have hrel_F₁F₂ : IsRelPrime F₁ F₂ := isRelPrime_of_isPlanarKellerPair hK
  obtain ⟨hfin_ge3, hfin_le_d⟩ :=
    arbitrary_twoSided_cremona_exact_finrank_bounds hwr hpar hu₀ φ Ψm hF₁ hF₂ hK
  have hd_ge3 : 3 ≤ (v₀ * p - u₀ * q).natDegree := le_trans hfin_ge3 hfin_le_d
  obtain ⟨W₁, G₀, hG₀, hrel_GW_symm, hφ_w⟩ := exists_relPrime_div_rep (φ (am (X 1)))
  have hrel_GW : IsRelPrime G₀ W₁ := hrel_GW_symm.symm
  obtain ⟨G₂, Q₂, Q_γ, ⟨hMF_G₂, hG₂_ne⟩, ⟨hstar1, _⟩, ⟨_, hQ₂_ne⟩,
      hQ₂_pull, hdual_bal, _, ⟨hQ₂_W, hQγ_ne, hrel_G_BW₀, _⟩, ⟨hBu_Qγ, _⟩⟩ :=
    universal_reduced_sweepEliminant_cramer_bezout hwr hpar hu₀ hbez φ Ψm
      hM hΨ_inv0 hΨ_inv1 hF₁ hF₂ hK hG₀ hrel_GW hφ_w
  obtain ⟨⟨hm_pos, _⟩, _, _, _, _⟩ :=
    exact_velocity_wronskian_degree_laws hwr hpar hu₀ hbez
  obtain ⟨g_ne, _⟩ := natDegree_sub_mul_gt_max_of_wronskian hwr hpar hu₀
  let d := (v₀ * p - u₀ * q).natDegree
  let m_uv := max u₀.natDegree v₀.natDegree
  let W₀ := u₀ * v₀.derivative - v₀ * u₀.derivative
  have hW₀_ne : W₀ ≠ 0 := velocity_wronskian_ne_zero hwr hpar hu₀
  let c_u : L := u₀.coeff 0
  have hu₀_C : u₀ = Polynomial.C c_u := Polynomial.eq_C_of_natDegree_eq_zero hu₀_deg0
  have hc_u_ne : c_u ≠ 0 := fun h0 => hu₀ (by rw [hu₀_C, h0, map_zero])
  have hv₀_deg : v₀.natDegree = m_uv := by
    dsimp [m_uv]; rw [hu₀_deg0, Nat.zero_max]
  have hv₀_ne : v₀ ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hv₀_deg; omega
  have hv₀'_ne : v₀.derivative ≠ 0 := fun h0 => by
    have hc := eq_C_of_derivative_eq_zero h0
    rw [hc, Polynomial.natDegree_C] at hv₀_deg; omega
  obtain ⟨_, hv₀'_deg, _⟩ := natDegree_and_leadingCoeff_derivative_of_ne_zero hv₀'_ne
  have hW₀_eq : W₀ = Polynomial.C c_u * v₀.derivative := by
    dsimp [W₀]; rw [hu₀_C, Polynomial.derivative_C, mul_zero, sub_zero]
  have hW₀_deg : W₀.natDegree = m_uv - 1 := by
    rw [hW₀_eq, Polynomial.natDegree_C_mul hc_u_ne, hv₀'_deg, hv₀_deg]
  have hrel_G_Bg : IsRelPrime G₀ (bivHomog d (v₀ * p - u₀ * q) G₀ W₁) :=
    isRelPrime_bivHomog_of_coeff_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr g_ne) hrel_GW
  have hrel_G_Bv : IsRelPrime G₀ (bivHomog m_uv v₀ G₀ W₁) :=
    isRelPrime_bivHomog_of_coeff_ne_zero
      (by rw [← hv₀_deg]; exact Polynomial.leadingCoeff_ne_zero.mpr hv₀_ne) hrel_GW
  have hBu_eq : bivHomog m_uv u₀ G₀ W₁ = MvPolynomial.C c_u * G₀ ^ m_uv := by
    rw [hu₀_C,
      bivHomog_raise_deg (Nat.zero_le m_uv) (by simp : (Polynomial.C c_u).natDegree ≤ 0) G₀ W₁,
      Nat.sub_zero]
    unfold bivHomog
    simp
    ring
  have hMF_eq : MvPolynomial.aeval ![F₁, F₂] M = F₁ ^ m := by dsimp [M]; simp
  have hR₁F_eq : MvPolynomial.aeval ![F₁, F₂] R₁ = F₁ ^ (m - 1) := by dsimp [R₁]; simp
  have hR₂F_eq : MvPolynomial.aeval ![F₁, F₂] R₂ = F₂ := by dsimp [R₂]; simp
  have hF₁m_G₂ : F₁ ^ m = G₀ ^ (d - m_uv) * G₂ := by rw [← hMF_eq]; exact hMF_G₂
  have hstar1' : G₂ * bivHomog d (v₀ * p - u₀ * q) G₀ W₁ =
      F₁ ^ (m - 1) * bivHomog m_uv v₀ G₀ W₁ - F₂ * (MvPolynomial.C c_u * G₀ ^ m_uv) := by
    have h := hstar1
    rw [hR₁F_eq, hR₂F_eq] at h
    change G₂ * bivHomog d (v₀ * p - u₀ * q) G₀ W₁ =
      F₁ ^ (m - 1) * bivHomog m_uv v₀ G₀ W₁ - F₂ * bivHomog m_uv u₀ G₀ W₁ at h
    rw [hBu_eq] at h
    exact h
  rcases hK with ⟨κ, hκ⟩
  have hK' : IsPlanarKellerPair F₁ F₂ := ⟨κ, hκ⟩
  let κ_inv : L := ↑κ⁻¹
  have hC_cancel : (MvPolynomial.C κ_inv : MvPolynomial (Fin 2) L) * jacobianBracket F₁ F₂ = 1 := by
    rw [hκ, ← MvPolynomial.C_mul]
    change (MvPolynomial.C ((↑κ⁻¹ : L) * (↑κ : L)) : MvPolynomial (Fin 2) L) = 1
    rw [Units.inv_mul, map_one]
  let D₁ := kellerDualDerivation κ_inv F₁ F₂ 1
  have hD₁_F₁ : D₁ F₁ = 0 := by
    change MvPolynomial.C κ_inv * jacobianBracket F₁ F₁ = 0
    unfold jacobianBracket; ring
  have hbal1 := hdual_bal κ_inv hC_cancel 1
  have hM_poly :
      Polynomial.aeval (X 0 : MvPolynomial (Fin 2) L) ((Polynomial.X : Polynomial L) ^ m) = M := by
    dsimp [M]; simp
  have hR₁_poly :
      Polynomial.aeval (X 0 : MvPolynomial (Fin 2) L)
        ((Polynomial.X : Polynomial L) ^ (m - 1)) = R₁ := by
    dsimp [R₁]; simp
  have hR₂_poly :
      Polynomial.aeval (X 0 : MvPolynomial (Fin 2) L) (1 : Polynomial L) * X 1 +
        Polynomial.aeval (X 0 : MvPolynomial (Fin 2) L) (0 : Polynomial L) = R₂ := by
    dsimp [R₂]; simp
  have hMF_poly :
      MvPolynomial.aeval ![F₁, F₂]
        (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) L)
          ((Polynomial.X : Polynomial L) ^ m)) =
      G₀ ^ ((v₀ * p - u₀ * q).natDegree - max u₀.natDegree v₀.natDegree) * G₂ := by
    rw [hM_poly]; exact hMF_G₂
  have hbal1_poly := hbal1
  rw [← hM_poly, ← hR₁_poly, ← hR₂_poly] at hbal1_poly
  obtain ⟨E₁, hE₁, hquot, _, _⟩ :=
    fiberAffineDeJonquieres_reducedEliminant_quotient_law hwr hpar hu₀
      (pow_ne_zero m (Polynomial.X_ne_zero : (Polynomial.X : Polynomial L) ≠ 0))
      hK' hG₀ hG₂_ne hMF_poly hQ₂_W κ_inv hbal1_poly
  simp only [map_one, one_mul] at hquot
  -- Step 1: Exact support coincidence (`π ∣ G₀ ↔ π ∣ F₁` for irreducible `π`)
  have hsupp_GF : ∀ π : MvPolynomial (Fin 2) L, Irreducible π → π ∣ G₀ → π ∣ F₁ := by
    intro π hπ hπG
    have hdm_split : d - m_uv = 1 + (d - m_uv - 1) := by omega
    have hπ_Fm : π ∣ F₁ ^ m := by
      rw [hF₁m_G₂, hdm_split, pow_add, pow_one]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hπG _) _
    exact hπ.prime.dvd_of_dvd_pow hπ_Fm
  have hsupp_FG : ∀ σ : MvPolynomial (Fin 2) L, Irreducible σ → σ ∣ F₁ → σ ∣ G₀ := by
    intro σ hσ hσF
    by_contra hnσG
    have hm1_split : m - 1 = 1 + (m - 2) := by omega
    have hσ_Fm1 : σ ∣ F₁ ^ (m - 1) := by
      rw [hm1_split, pow_add, pow_one]; exact dvd_mul_of_dvd_left hσF _
    have hm_split : m = 1 + (m - 1) := by omega
    have hσ_Fm : σ ∣ G₀ ^ (d - m_uv) * G₂ := by
      rw [← hF₁m_G₂, hm_split, pow_add, pow_one]; exact dvd_mul_of_dvd_left hσF _
    have hσ_G₂ : σ ∣ G₂ :=
      (hσ.prime.dvd_or_dvd hσ_Fm).resolve_left
        (fun h => hnσG (hσ.prime.dvd_of_dvd_pow h))
    have hσ_term : σ ∣ F₂ * (MvPolynomial.C c_u * G₀ ^ m_uv) := by
      have : F₂ * (MvPolynomial.C c_u * G₀ ^ m_uv) =
          F₁ ^ (m - 1) * bivHomog m_uv v₀ G₀ W₁ -
            G₂ * bivHomog d (v₀ * p - u₀ * q) G₀ W₁ := by
        linear_combination hstar1'
      rw [this]
      exact dvd_sub (dvd_mul_of_dvd_left hσ_Fm1 _) (dvd_mul_of_dvd_left hσ_G₂ _)
    rcases hσ.prime.dvd_or_dvd hσ_term with hσF₂ | hσCuG
    · exact hσ.not_isUnit (hrel_F₁F₂ hσF hσF₂)
    · rcases hσ.prime.dvd_or_dvd hσCuG with hσCu | hσGpow
      · exact hσ.not_isUnit
          (isUnit_of_dvd_unit hσCu
            (Units.map MvPolynomial.C.toMonoidHom (Units.mk0 c_u hc_u_ne)).isUnit)
      · exact hnσG (hσ.prime.dvd_of_dvd_pow hσGpow)
  -- Step 2: Uniform prime-exponent law via `pow_mul_not_dvd_add_min_two_mvPoly`
  have hexp_law : ∀ π : MvPolynomial (Fin 2) L, Irreducible π → π ∣ F₁ →
      ∃ (a : ℕ) (G₀' : MvPolynomial (Fin 2) L),
        1 ≤ a ∧ G₀ = π ^ a * G₀' ∧ ¬ (π ∣ G₀') ∧
        ((d * a = m ∧ d ≤ m) ∨ (a = 1 ∧ d - m_uv = 1 ∧ m < d)) := by
    intro π hπ hπF
    obtain ⟨a, G₀', hGeq, hnG'⟩ := exists_pow_mul_not_dvd_mvPoly hπ hG₀
    have ha_pos : 1 ≤ a := by
      by_contra ha0
      have : a = 0 := by omega
      rw [this, pow_zero, one_mul] at hGeq
      exact hnG' (hGeq ▸ hsupp_FG π hπ hπF)
    obtain ⟨b, G₂', hG₂eq, hnG₂'⟩ := exists_pow_mul_not_dvd_mvPoly hπ hG₂_ne
    rcases hπF with ⟨S₁, hF₁_fac⟩
    have hnS₁ : ¬ (π ∣ S₁) := by
      rintro ⟨K₀, rfl⟩
      exact hπ.not_isUnit (hsqF₁ π ⟨K₀, by rw [hF₁_fac]; ring⟩)
    have hπG : π ∣ G₀ := by
      have : a = 1 + (a - 1) := by omega
      rw [hGeq, this, pow_add, pow_one, mul_assoc]; exact dvd_mul_right π _
    have hab_eq : (d - m_uv) * a + b = m := by
      have h1 : π ^ m * S₁ ^ m =
          π ^ ((d - m_uv) * a + b) * (G₀' ^ (d - m_uv) * G₂') := by
        calc π ^ m * S₁ ^ m = F₁ ^ m := by rw [hF₁_fac, mul_pow]
          _ = G₀ ^ (d - m_uv) * G₂ := hF₁m_G₂
          _ = (π ^ a * G₀') ^ (d - m_uv) * (π ^ b * G₂') := by rw [hGeq, hG₂eq]
          _ = π ^ ((d - m_uv) * a + b) * (G₀' ^ (d - m_uv) * G₂') := by
                rw [mul_pow, ← pow_mul, pow_add, mul_comm a (d - m_uv)]; ring
      have hnL : ¬ (π ∣ S₁ ^ m) := fun hd => hnS₁ (hπ.prime.dvd_of_dvd_pow hd)
      have hnR : ¬ (π ∣ G₀' ^ (d - m_uv) * G₂') := fun hd =>
        (hπ.prime.dvd_or_dvd hd).elim
          (fun h => hnG' (hπ.prime.dvd_of_dvd_pow h)) hnG₂'
      exact (pow_mul_not_dvd_unique_mvPoly hπ hnL hnR h1).symm
    have hnBg : ¬ (π ∣ bivHomog d (v₀ * p - u₀ * q) G₀ W₁) :=
      fun hd => hπ.not_isUnit (hrel_G_Bg hπG hd)
    have hnBv : ¬ (π ∣ bivHomog m_uv v₀ G₀ W₁) :=
      fun hd => hπ.not_isUnit (hrel_G_Bv hπG hd)
    have hnF₂ : ¬ (π ∣ F₂) :=
      fun hd => hπ.not_isUnit (hrel_F₁F₂ ⟨S₁, hF₁_fac⟩ hd)
    have hA_fac : G₂ * bivHomog d (v₀ * p - u₀ * q) G₀ W₁ =
        π ^ b * (G₂' * bivHomog d (v₀ * p - u₀ * q) G₀ W₁) := by
      rw [hG₂eq]; ring
    have hnA : ¬ (π ∣ G₂' * bivHomog d (v₀ * p - u₀ * q) G₀ W₁) :=
      fun hd => (hπ.prime.dvd_or_dvd hd).elim hnG₂' hnBg
    have hB_fac : F₂ * (MvPolynomial.C c_u * G₀ ^ m_uv) =
        π ^ (m_uv * a) * (F₂ * MvPolynomial.C c_u * G₀' ^ m_uv) := by
      rw [hGeq, mul_pow, ← pow_mul, mul_comm a m_uv]; ring
    have hnB : ¬ (π ∣ F₂ * MvPolynomial.C c_u * G₀' ^ m_uv) := by
      intro hd
      rcases hπ.prime.dvd_or_dvd hd with hFC | hGpow
      · rcases hπ.prime.dvd_or_dvd hFC with hF₂d | hCd
        · exact hnF₂ hF₂d
        · exact hπ.not_isUnit
            (isUnit_of_dvd_unit hCd
              (Units.map MvPolynomial.C.toMonoidHom (Units.mk0 c_u hc_u_ne)).isUnit)
      · exact hnG' (hπ.prime.dvd_of_dvd_pow hGpow)
    have hC_fac : F₁ ^ (m - 1) * bivHomog m_uv v₀ G₀ W₁ =
        π ^ (m - 1) * (S₁ ^ (m - 1) * bivHomog m_uv v₀ G₀ W₁) := by
      rw [hF₁_fac, mul_pow]; ring
    have hnC : ¬ (π ∣ S₁ ^ (m - 1) * bivHomog m_uv v₀ G₀ W₁) :=
      fun hd => (hπ.prime.dvd_or_dvd hd).elim
        (fun h => hnS₁ (hπ.prime.dvd_of_dvd_pow h)) hnBv
    have hsum : G₂ * bivHomog d (v₀ * p - u₀ * q) G₀ W₁ +
        F₂ * (MvPolynomial.C c_u * G₀ ^ m_uv) =
        F₁ ^ (m - 1) * bivHomog m_uv v₀ G₀ W₁ := by
      linear_combination hstar1'
    have hmin := pow_mul_not_dvd_add_min_two_mvPoly hπ hA_fac hnA hB_fac hnB hC_fac hnC hsum
    have hdm_ge1 : 1 ≤ d - m_uv := by omega
    have hda_ge1 : 1 ≤ (d - m_uv) * a := Nat.mul_le_mul hdm_ge1 ha_pos
    refine ⟨a, G₀', ha_pos, hGeq, hnG', ?_⟩
    rcases hmin with ⟨hb_eq, _⟩ | ⟨hb_eq, hlt⟩ | ⟨heq3, hlt3⟩
    · left
      have hda : d * a = m := by
        have hsplit_d : (d - m_uv) * a + m_uv * a = d * a := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : m_uv ≤ d)]
        omega
      exact ⟨hda, by calc d = d * 1 := (Nat.mul_one d).symm
        _ ≤ d * a := Nat.mul_le_mul_left d ha_pos
        _ = m := hda⟩
    · right
      have hda1 : (d - m_uv) * a = 1 := by omega
      have ha1 : a = 1 := Nat.eq_one_of_mul_eq_one_left hda1
      have hdm1 : d - m_uv = 1 := Nat.eq_one_of_mul_eq_one_right hda1
      rw [ha1, mul_one] at hlt
      exact ⟨ha1, hdm1, by omega⟩
    · omega
  obtain ⟨π₀, hπ₀, hπ₀_F₁⟩ := WfDvdMonoid.exists_irreducible_factor hnuF₁ hF₁_ne
  obtain ⟨a₀, _, ha₀_pos, _, _, hcase₀⟩ := hexp_law π₀ hπ₀ hπ₀_F₁
  have hexp_unif : ∀ π : MvPolynomial (Fin 2) L, Irreducible π → π ∣ F₁ →
      ∃ G₀' : MvPolynomial (Fin 2) L, G₀ = π ^ a₀ * G₀' ∧ ¬ (π ∣ G₀') := by
    intro π hπ hπF
    obtain ⟨a, G₀', _, hGeq, hnG', hcase⟩ := hexp_law π hπ hπF
    have ha_eq : a = a₀ := by
      rcases hcase₀ with ⟨hda₀, hdlm⟩ | ⟨ha₀1, _, hmld⟩
      · rcases hcase with ⟨hda, _⟩ | ⟨_, _, hmld'⟩
        · exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < d) (hda.trans hda₀.symm)
        · omega
      · rcases hcase with ⟨_, hdlm'⟩ | ⟨ha1, _, _⟩
        · omega
        · omega
    rw [ha_eq] at hGeq
    exact ⟨G₀', hGeq, hnG'⟩
  obtain ⟨c₀, hc₀_ne, hG₀_F₁⟩ :=
    eq_C_mul_pow_of_squarefree_same_exponent hsqF₁ hF₁_ne hG₀ hsupp_GF hexp_unif
  have hD₁_const : ∀ c : L, D₁ (MvPolynomial.C c) = 0 := fun c => by
    rw [← MvPolynomial.algebraMap_eq]; exact D₁.map_algebraMap c
  have hD₁_G₀ : D₁ G₀ = 0 := by
    rw [hG₀_F₁, Derivation.leibniz, derivation_pow_eq D₁ F₁ a₀, hD₁_F₁, hD₁_const]
    simp
  have hE₁_zero : E₁ = 0 := by
    apply mul_left_cancel₀ hG₀
    rw [← hE₁, hD₁_G₀, mul_zero]
  have hQ₂_D₁W₁ :
      Q₂ * D₁ W₁ = - MvPolynomial.C (c_u * c₀ ^ m_uv) * F₁ ^ (a₀ * m_uv) := by
    have hq := hquot
    change Q₂ * (D₁ W₁ - W₁ * E₁) = - bivHomog m_uv u₀ G₀ W₁ at hq
    rw [hE₁_zero, mul_zero, sub_zero, hBu_eq, hG₀_F₁, mul_pow, ← pow_mul,
      ← map_pow, ← mul_assoc, ← MvPolynomial.C_mul] at hq
    linear_combination hq
  have hRHS_ne : - MvPolynomial.C (c_u * c₀ ^ m_uv) * F₁ ^ (a₀ * m_uv) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (MvPolynomial.C_ne_zero.mpr
      (mul_ne_zero hc_u_ne (pow_ne_zero m_uv hc₀_ne))))
      (pow_ne_zero (a₀ * m_uv) hF₁_ne)
  have hQ₂_dvd_Fpow : Q₂ ∣ F₁ ^ (a₀ * m_uv) := by
    have hc_inv : (MvPolynomial.C (-(c_u * c₀ ^ m_uv))⁻¹ : MvPolynomial (Fin 2) L) *
        (- MvPolynomial.C (c_u * c₀ ^ m_uv)) = 1 := by
      rw [← map_neg, ← MvPolynomial.C_mul,
        inv_mul_cancel₀ (neg_ne_zero.mpr (mul_ne_zero hc_u_ne (pow_ne_zero m_uv hc₀_ne))),
        map_one]
    refine ⟨MvPolynomial.C (-(c_u * c₀ ^ m_uv))⁻¹ * D₁ W₁, ?_⟩
    calc F₁ ^ (a₀ * m_uv)
        = (MvPolynomial.C (-(c_u * c₀ ^ m_uv))⁻¹ * (- MvPolynomial.C (c_u * c₀ ^ m_uv))) *
            F₁ ^ (a₀ * m_uv) := by rw [hc_inv, one_mul]
      _ = MvPolynomial.C (-(c_u * c₀ ^ m_uv))⁻¹ *
            (- MvPolynomial.C (c_u * c₀ ^ m_uv) * F₁ ^ (a₀ * m_uv)) := by ring
      _ = MvPolynomial.C (-(c_u * c₀ ^ m_uv))⁻¹ * (Q₂ * D₁ W₁) := by rw [← hQ₂_D₁W₁]
      _ = Q₂ * (MvPolynomial.C (-(c_u * c₀ ^ m_uv))⁻¹ * D₁ W₁) := by ring
  have hBW₀_unit : IsUnit (bivHomog W₀.natDegree W₀ G₀ W₁) := by
    by_contra hnu
    have hne : bivHomog W₀.natDegree W₀ G₀ W₁ ≠ 0 :=
      fun h0 => hQ₂_ne (by rw [hQ₂_W, h0, zero_mul])
    obtain ⟨ϖ, hϖ, hϖ_BW₀⟩ := WfDvdMonoid.exists_irreducible_factor hnu hne
    have hϖ_Fpow : ϖ ∣ F₁ ^ (a₀ * m_uv) :=
      dvd_trans hϖ_BW₀ (dvd_trans ⟨Q_γ, hQ₂_W⟩ hQ₂_dvd_Fpow)
    have hϖ_F₁ : ϖ ∣ F₁ := hϖ.prime.dvd_of_dvd_pow hϖ_Fpow
    exact hϖ.not_isUnit (hrel_G_BW₀ (hsupp_FG ϖ hϖ hϖ_F₁) hϖ_BW₀)
  by_cases hm_uv1 : m_uv = 1
  · -- Subcase `m_uv = 1` (`d ≥ 3`, `d - m_uv ≥ 2`, so `m = d * a₀`, `G₂ = C c₂ * F₁ ^ a₀`)
    have hm_da₀ : d * a₀ = m := by
      rcases hcase₀ with ⟨hda₀, _⟩ | ⟨_, hdm1, _⟩
      · exact hda₀
      · dsimp [d] at hdm1; omega
    have hG₂_F₁ : G₂ = MvPolynomial.C (c₀ ^ (d - 1))⁻¹ * F₁ ^ a₀ := by
      have h1 := hF₁m_G₂
      rw [hm_uv1, ← hm_da₀, hG₀_F₁, mul_pow, ← pow_mul, ← map_pow] at h1
      have hsplit_da : d * a₀ = a₀ * (d - 1) + a₀ := by
        calc d * a₀ = ((d - 1) + 1) * a₀ := by congr 1; omega
          _ = a₀ * (d - 1) + a₀ := by ring
      rw [hsplit_da, pow_add] at h1
      have hc_cancel : (MvPolynomial.C (c₀ ^ (d - 1))⁻¹ : MvPolynomial (Fin 2) L) *
          MvPolynomial.C (c₀ ^ (d - 1)) = 1 := by
        rw [← MvPolynomial.C_mul, inv_mul_cancel₀ (pow_ne_zero (d - 1) hc₀_ne), map_one]
      have h2 : MvPolynomial.C (c₀ ^ (d - 1)) * G₂ = F₁ ^ a₀ := by
        apply mul_left_cancel₀ (pow_ne_zero (a₀ * (d - 1)) hF₁_ne)
        linear_combination -h1
      calc G₂ = (MvPolynomial.C (c₀ ^ (d - 1))⁻¹ * MvPolynomial.C (c₀ ^ (d - 1))) * G₂ := by
            rw [hc_cancel, one_mul]
        _ = MvPolynomial.C (c₀ ^ (d - 1))⁻¹ * (MvPolynomial.C (c₀ ^ (d - 1)) * G₂) := by ring
        _ = MvPolynomial.C (c₀ ^ (d - 1))⁻¹ * F₁ ^ a₀ := by rw [h2]
    have hp_deg : p.natDegree = d - 1 := by
      have hg_deriv : (v₀ * p - u₀ * q).derivative = v₀.derivative * p := by
        have hpar_C : p.derivative * v₀ = q.derivative * Polynomial.C c_u := by
          rw [← hu₀_C]; exact hpar
        rw [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_mul,
          hu₀_C, Polynomial.derivative_C, zero_mul, zero_add]
        linear_combination hpar_C
      have hg'_ne : (v₀ * p - u₀ * q).derivative ≠ 0 := fun h0 => by
        have hc := eq_C_of_derivative_eq_zero h0
        rw [hc, Polynomial.natDegree_C] at hd_ge3; omega
      obtain ⟨_, hg'_deg, _⟩ := natDegree_and_leadingCoeff_derivative_of_ne_zero hg'_ne
      have hp_ne : p ≠ 0 := fun h0 => hg'_ne (by rw [hg_deriv, h0, mul_zero])
      rw [hg_deriv, Polynomial.natDegree_mul hv₀'_ne hp_ne, hv₀'_deg, hv₀_deg, hm_uv1] at hg'_deg
      dsimp [d]; omega
    have hp'_ne : p.derivative ≠ 0 := fun h0 => by
      have hc := eq_C_of_derivative_eq_zero h0
      rw [hc, Polynomial.natDegree_C] at hp_deg
      dsimp [d] at hp_deg; omega
    obtain ⟨_, hp'_deg, _⟩ := natDegree_and_leadingCoeff_derivative_of_ne_zero hp'_ne
    have hW₀_deg0 : W₀.natDegree = 0 := by rw [hW₀_deg, hm_uv1]
    obtain ⟨c_W, hc_W_ne, hBW₀_C⟩ := exists_eq_C_of_isUnit_mvPoly hBW₀_unit
    have hBu_Qγ' :
        MvPolynomial.C c_u * Q_γ =
          G₂ * bivHomog (d - 1) p G₀ W₁ - F₁ ^ (m - 1) := by
      have h1 := hBu_Qγ
      rw [hR₁F_eq] at h1
      change bivHomog m_uv u₀ G₀ W₁ * Q_γ =
        G₂ * bivHomog (d - 1 + m_uv - W₀.natDegree) p G₀ W₁ -
          G₀ ^ (2 * m_uv - 1 - W₀.natDegree) * F₁ ^ (m - 1) at h1
      have hn_pq : d - 1 + m_uv - W₀.natDegree = d := by omega
      have hn_0 : 2 * m_uv - 1 - W₀.natDegree = 1 := by omega
      rw [hn_pq, hn_0, hBu_eq, hm_uv1, pow_one,
        bivHomog_raise_deg (by dsimp [d] at hd_ge3 ⊢; omega : d - 1 ≤ d) (le_of_eq hp_deg) G₀ W₁,
        show d - (d - 1) = 1 by dsimp [d] at hd_ge3 ⊢; omega, pow_one] at h1
      apply mul_left_cancel₀ hG₀
      linear_combination h1
    have hrem_pos : 1 ≤ m - 1 - a₀ := by
      dsimp [d] at hd_ge3 hm_da₀
      have : 3 * a₀ ≤ d * a₀ := Nat.mul_le_mul_right a₀ hd_ge3
      omega
    have hm1_split : m - 1 = a₀ + (m - 1 - a₀) := by omega
    have hFpow_dvd_Qγ : F₁ ^ a₀ ∣ Q_γ := by
      have hCu_inv : (MvPolynomial.C c_u⁻¹ : MvPolynomial (Fin 2) L) * MvPolynomial.C c_u = 1 := by
        rw [← MvPolynomial.C_mul, inv_mul_cancel₀ hc_u_ne, map_one]
      refine ⟨MvPolynomial.C c_u⁻¹ *
        (MvPolynomial.C (c₀ ^ (d - 1))⁻¹ * bivHomog (d - 1) p G₀ W₁ -
          F₁ ^ (m - 1 - a₀)), ?_⟩
      have hrel := hBu_Qγ'
      rw [hG₂_F₁, hm1_split, pow_add] at hrel
      calc Q_γ = (MvPolynomial.C c_u⁻¹ * MvPolynomial.C c_u) * Q_γ := by rw [hCu_inv, one_mul]
        _ = MvPolynomial.C c_u⁻¹ * (MvPolynomial.C c_u * Q_γ) := by ring
        _ = MvPolynomial.C c_u⁻¹ *
              (MvPolynomial.C (c₀ ^ (d - 1))⁻¹ * F₁ ^ a₀ * bivHomog (d - 1) p G₀ W₁ -
                F₁ ^ a₀ * F₁ ^ (m - 1 - a₀)) := by rw [hrel]
        _ = _ := by ring
    rcases hFpow_dvd_Qγ with ⟨U_γ, hQγ_fac⟩
    have hQ₂_m1 := hQ₂_D₁W₁
    rw [hm_uv1, mul_one, pow_one, hQ₂_W, hBW₀_C, hQγ_fac] at hQ₂_m1
    have hU_eq :
        U_γ * (MvPolynomial.C c_W * D₁ W₁) = MvPolynomial.C (-(c_u * c₀)) := by
      rw [map_neg]
      apply mul_left_cancel₀ (pow_ne_zero a₀ hF₁_ne)
      linear_combination hQ₂_m1
    have hU_unit : IsUnit U_γ :=
      isUnit_of_mul_isUnit_left (y := MvPolynomial.C c_W * D₁ W₁)
        (hU_eq ▸ (Units.map MvPolynomial.C.toMonoidHom
          (Units.mk0 (-(c_u * c₀)) (neg_ne_zero.mpr (mul_ne_zero hc_u_ne hc₀_ne)))).isUnit)
    obtain ⟨c_U, hc_U_ne, hU_C⟩ := exists_eq_C_of_isUnit_mvPoly hU_unit
    have hD₁W₁_ne : D₁ W₁ ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at hQ₂_D₁W₁; exact hRHS_ne hQ₂_D₁W₁.symm
    have hBp_rel :
        MvPolynomial.C (c₀ ^ (d - 1))⁻¹ * bivHomog (d - 1) p G₀ W₁ =
          MvPolynomial.C (c_u * c_U) + F₁ ^ (m - 1 - a₀) := by
      apply mul_left_cancel₀ (pow_ne_zero a₀ hF₁_ne)
      have hrel := hBu_Qγ'
      rw [hQγ_fac, hU_C, hG₂_F₁, hm1_split, pow_add] at hrel
      rw [MvPolynomial.C_mul]
      linear_combination -hrel
    have hD₁_Bp_rel := congrArg D₁ hBp_rel
    rw [Derivation.leibniz, hD₁_const, smul_eq_mul, smul_eq_mul, mul_zero, add_zero,
      map_add, hD₁_const, derivation_pow_eq D₁ F₁ (m - 1 - a₀), hD₁_F₁, mul_zero,
      smul_zero, add_zero] at hD₁_Bp_rel
    have hD₁_Bp0 : D₁ (bivHomog (d - 1) p G₀ W₁) = 0 :=
      (mul_eq_zero.mp hD₁_Bp_rel).resolve_left
        (MvPolynomial.C_ne_zero.mpr (inv_ne_zero (pow_ne_zero (d - 1) hc₀_ne)))
    have heuler := derivation_bivHomog_euler D₁ (d - 1)
      (by dsimp [d] at hd_ge3 ⊢; omega) p G₀ W₁
    simp only [hD₁_Bp0, hD₁_G₀, mul_zero, zero_mul, zero_add, sub_zero,
      show d - 1 - 1 = d - 2 by omega] at heuler
    have hBp'_0 : bivHomog (d - 2) p.derivative G₀ W₁ = 0 :=
      (mul_eq_zero.mp heuler.symm).resolve_left (mul_ne_zero hG₀ hD₁W₁_ne)
    have hfrac := bivHomog_frac_eval (d - 2) p.derivative
      (by rw [hp'_deg, hp_deg]; omega) hG₀ W₁
    dsimp only at hfrac
    rw [hBp'_0, map_zero] at hfrac
    have hG₀F : am G₀ ≠ 0 := fun h0 => hG₀ (hinj (h0.trans (map_zero am).symm))
    have haev0 : Polynomial.aeval (φ (am (X 1))) p.derivative = 0 := by
      rw [hφ_w]
      exact (mul_eq_zero.mp hfrac.symm).resolve_left (pow_ne_zero (d - 2) hG₀F)
    have haev_X1 : am (Polynomial.aeval (X 1 : MvPolynomial (Fin 2) L) p.derivative) = 0 := by
      have hsym := congrArg φ.symm haev0
      rw [map_zero] at hsym
      have hcomm : ∀ f : Polynomial L,
          φ.symm (Polynomial.aeval (φ (am (X 1))) f) =
            am (Polynomial.aeval (X 1 : MvPolynomial (Fin 2) L) f) := by
        intro f
        induction f using Polynomial.induction_on' with
        | add f₁ f₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
        | monomial n c =>
          simp only [Polynomial.aeval_monomial, map_mul, map_pow, φ.symm_apply_apply]
          congr 1
          rw [AlgEquiv.commutes, MvPolynomial.algebraMap_eq,
            IsScalarTower.algebraMap_apply L (MvPolynomial (Fin 2) L), MvPolynomial.algebraMap_eq]
      rw [← hcomm]; exact hsym
    exact hp'_ne (aeval_X_one_injective
      ((hinj (haev_X1.trans (map_zero am).symm)).trans (map_zero _).symm))
  · -- Subcase `2 ≤ m_uv`: `W₀` has a root `β ∈ L`, so `W₁ = C β * G₀ + C c₁`, hence `D₁ W₁ = 0`!
    have hW₀_pos : 0 < W₀.natDegree := by omega
    obtain ⟨β, hβ_root⟩ := IsAlgClosed.exists_root W₀
      (by rw [Polynomial.degree_eq_natDegree hW₀_ne]; exact_mod_cast ne_of_gt hW₀_pos)
    have hβ_eval : W₀.eval β = 0 := hβ_root
    have hdvd_lin := bivHomog_mod_linear_factor W₀.natDegree W₀ (le_refl _) G₀ W₁ β
    rw [hβ_eval, map_zero, zero_mul, sub_zero] at hdvd_lin
    have hlin_unit : IsUnit (W₁ - MvPolynomial.C β * G₀) :=
      isUnit_of_dvd_unit hdvd_lin hBW₀_unit
    obtain ⟨c₁, _, hlin_C⟩ := exists_eq_C_of_isUnit_mvPoly hlin_unit
    have hW₁_eq : W₁ = MvPolynomial.C β * G₀ + MvPolynomial.C c₁ := by
      linear_combination hlin_C
    have hD₁W₁_0 : D₁ W₁ = 0 := by
      rw [hW₁_eq, map_add, Derivation.leibniz, hD₁_G₀, hD₁_const, hD₁_const]
      simp
    rw [hD₁W₁_0, mul_zero] at hQ₂_D₁W₁
    exact hRHS_ne hQ₂_D₁W₁.symm

end

end TruthMines.PlanarJacobianCremona
