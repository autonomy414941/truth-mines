import TruthMines.PlanarJacobianCremona.RationalFiberAffineDeJonquieresDegU0Zero

/-!
# Unconditional Exclusion of Arbitrary-Multiplicity Rational-Inverse Fiber-Affine De Jonquières Post-Cremona Transformations

Assembles `RationalFiberAffineDeJonquieresPullback` and `RationalFiberAffineDeJonquieresDegU0Zero`
with the `1 ≤ deg u₀` Wronskian-quotient and `(Bv_Qgamma)` unit-`Q_γ` exclusions, general-field
descent to `[Field K] [CharZero K]`, full two-sided double-coset conjugation
`Aut(𝔸²_K) ∘ Ψ ∘ Aff₂(K)`, the `GL₂(ℤ)` polynomial fiber-multiplier family `Ψ(U, V) = (U, U^m V)`,
and a non-squarefree concrete witness `D(X) = X^2 * (X + 1)^2`.
-/

set_option autoImplicit false

namespace TruthMines.PlanarJacobianCremona

open MvPolynomial TruthMines.JacobianConjecture

noncomputable section

/-- Reusable Wronskian divisibility exclusion when `1 ≤ deg u₀ < deg v₀`: `B_{W₀}(G₀, W₁)` never
divides `B_{u₀}(G₀, W₁)` for a reduced pullback `φ(w) = W₁ / G₀` of `φ ∈ Cr₂(L)`. -/
theorem not_bivHomog_wronskian_dvd_u0_of_lt_algClosed
    {L : Type*} [Field L] [CharZero L] [IsAlgClosed L]
    {u₀ v₀ au bv : Polynomial L}
    (hu₀ : u₀ ≠ 0) (hu₀_pos : 1 ≤ u₀.natDegree) (hu_lt_v : u₀.natDegree < v₀.natDegree)
    (hbez : au * u₀ + bv * v₀ = 1)
    (hW₀_ne : u₀ * v₀.derivative - v₀ * u₀.derivative ≠ 0)
    (φ : FractionRing (MvPolynomial (Fin 2) L) ≃ₐ[L] FractionRing (MvPolynomial (Fin 2) L))
    {G₀ W₁ : MvPolynomial (Fin 2) L}
    (hG₀ : G₀ ≠ 0) (hrel_GW : IsRelPrime G₀ W₁)
    (hφ_w : φ (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 1)) =
      algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) W₁ /
        algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) G₀)
    (hBW_dvd_Bu :
      bivHomog (u₀ * v₀.derivative - v₀ * u₀.derivative).natDegree
        (u₀ * v₀.derivative - v₀ * u₀.derivative) G₀ W₁ ∣
      bivHomog (max u₀.natDegree v₀.natDegree) u₀ G₀ W₁) :
    False := by
  let W₀ := u₀ * v₀.derivative - v₀ * u₀.derivative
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
      calc u₀ * v₀.derivative - v₀ * u₀.derivative
          = D_wu * H := hW_DH
        _ = D_wu * (Polynomial.C H.leadingCoeff *
              (Polynomial.X - Polynomial.C β₁) ^ H.natDegree) := by nth_rw 1 [hH_pow]
        _ = (Polynomial.X - Polynomial.C β₁) ^ v₀.natDegree *
              (D_wu * Polynomial.C H.leadingCoeff *
                (Polynomial.X - Polynomial.C β₁) ^ (H.natDegree - v₀.natDegree)) := by
            rw [hpow_split]; ring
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

/-- **Unconditional Algebraic-Closure Exclusion of Arbitrary Pre-Cremona `φ ∈ Cr₂(L)` ×
Arbitrary-Multiplicity Rational-Inverse Fiber-Affine De Jonquières Post-Cremona `Ψ` Across All
Curves and Primitive Velocities**. -/
theorem not_isPlanarKellerPair_of_arbitrary_preCremona_rationalFiberAffineDeJonquieres_algClosed
    {L : Type*} [Field L] [CharZero L] [IsAlgClosed L]
    {p q u₀ v₀ au bv D_poly b_poly : Polynomial L}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v₀ = q.derivative * u₀) (hu₀ : u₀ ≠ 0)
    (hbez : au * u₀ + bv * v₀ = 1)
    {α₀ β₀ γ₀ δ₀ c_a : L}
    (hdet : α₀ * δ₀ - β₀ * γ₀ ≠ 0) (hc_a : c_a ≠ 0)
    (hD : D_poly ≠ 0)
    (hpoles : γ₀ = 0 ∨ D_poly.natDegree = 0 ∨
      (Polynomial.C γ₀ * Polynomial.X + Polynomial.C δ₀) ∣ D_poly)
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
  by_cases hD0 : D_poly.natDegree = 0
  · exact not_isPlanarKellerPair_of_rationalDeJonquieres_deg_D_zero_algClosed
      hwr hpar hu₀ hdet hc_a hD hD0 φ Ψ hΨ_inv0 hΨ_inv1 hF₁ hF₂
  have hpoles_pos : γ₀ = 0 ∨ (Polynomial.C γ₀ * Polynomial.X + Polynomial.C δ₀) ∣ D_poly := by
    rcases hpoles with h1 | h2 | h3
    · exact Or.inl h1
    · exact False.elim (hD0 h2)
    · exact Or.inr h3
  by_cases hu0 : u₀.natDegree = 0
  · exact not_isPlanarKellerPair_of_rationalDeJonquieres_deg_u0_zero_algClosed
      hwr hpar hu₀ hbez hu0 hdet hc_a hD hpoles_pos φ Ψ hΨ_inv0 hΨ_inv1 hF₁ hF₂
  have hu₀_pos : 1 ≤ u₀.natDegree := by omega
  intro hK
  let am := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
  let m_poly : Polynomial L := (Polynomial.C γ₀ * Polynomial.X + Polynomial.C δ₀) * D_poly
  let r₁_poly : Polynomial L := (Polynomial.C α₀ * Polynomial.X + Polynomial.C β₀) * D_poly
  have hLm_ne : Polynomial.C γ₀ * Polynomial.X + Polynomial.C δ₀ ≠ 0 := by
    intro h0
    have hδ0 : δ₀ = 0 := by simpa using congrArg (Polynomial.eval 0) h0
    have hγ0 : γ₀ = 0 := by simpa [hδ0] using congrArg (Polynomial.eval 1) h0
    exact hdet (by rw [hγ0, hδ0]; ring)
  have hm_ne : m_poly ≠ 0 := mul_ne_zero hLm_ne hD
  let M : MvPolynomial (Fin 2) L := Polynomial.aeval (X 0) m_poly
  let R₁ : MvPolynomial (Fin 2) L := Polynomial.aeval (X 0) r₁_poly
  let R₂ : MvPolynomial (Fin 2) L := MvPolynomial.C c_a * X 1 + Polynomial.aeval (X 0) b_poly
  have hM : M ≠ 0 := fun h0 => hm_ne (aeval_X_zero_injective (h0.trans (map_zero _).symm))
  obtain ⟨W₁, G₀, hG₀, hrel_GW_symm, hφ_w⟩ := exists_relPrime_div_rep (φ (am (X 1)))
  have hrel_GW : IsRelPrime G₀ W₁ := hrel_GW_symm.symm
  obtain ⟨G₂, Q₂, Q_γ, ⟨hMF_G₂, hG₂_ne⟩, _, _, hQ₂_pull, hdual_bal, hQ₂_dvd_GJ,
      ⟨hQ₂_W, hQγ_ne, _, _⟩, ⟨_, hBv_Qγ⟩⟩ :=
    universal_reduced_sweepEliminant_cramer_bezout hwr hpar hu₀ hbez φ Ψ
      hM hΨ_inv0 hΨ_inv1 hF₁ hF₂ hK hG₀ hrel_GW hφ_w
  obtain ⟨_, _, ⟨hW₀_ge, _⟩, _, _⟩ :=
    exact_velocity_wronskian_degree_laws hwr hpar hu₀ hbez
  let d := (v₀ * p - u₀ * q).natDegree
  let m_uv := max u₀.natDegree v₀.natDegree
  let W₀ := u₀ * v₀.derivative - v₀ * u₀.derivative
  have hW₀_ne : W₀ ≠ 0 := velocity_wronskian_ne_zero hwr hpar hu₀
  rcases hK with ⟨κ, hκ⟩
  have hK' : IsPlanarKellerPair F₁ F₂ := ⟨κ, hκ⟩
  let κ_inv : L := ↑κ⁻¹
  have hC_cancel : (MvPolynomial.C κ_inv : MvPolynomial (Fin 2) L) * jacobianBracket F₁ F₂ = 1 := by
    rw [hκ, ← MvPolynomial.C_mul]
    change (MvPolynomial.C ((↑κ⁻¹ : L) * (↑κ : L)) : MvPolynomial (Fin 2) L) = 1
    rw [Units.inv_mul, map_one]
  have hbal1 := hdual_bal κ_inv hC_cancel 1
  have hCa_poly :
      (MvPolynomial.C c_a : MvPolynomial (Fin 2) L) =
        Polynomial.aeval (X 0 : MvPolynomial (Fin 2) L) (Polynomial.C c_a) := by
    rw [Polynomial.aeval_C, MvPolynomial.algebraMap_eq]
  rw [hCa_poly] at hbal1
  obtain ⟨_, _, _, hQ₂_dvd_caBu, hBW_dvd_caBu⟩ :=
    fiberAffineDeJonquieres_reducedEliminant_quotient_law hwr hpar hu₀ hm_ne
      hK' hG₀ hG₂_ne hMF_G₂ hQ₂_W κ_inv hbal1
  rw [Polynomial.aeval_C, MvPolynomial.algebraMap_eq] at hQ₂_dvd_caBu hBW_dvd_caBu
  have cancel_ca : ∀ {A B : MvPolynomial (Fin 2) L}, A ∣ MvPolynomial.C c_a * B → A ∣ B := by
    intro A B ⟨T, hT⟩
    refine ⟨MvPolynomial.C c_a⁻¹ * T, ?_⟩
    have hc_inv : (MvPolynomial.C c_a⁻¹ : MvPolynomial (Fin 2) L) * MvPolynomial.C c_a = 1 := by
      rw [← MvPolynomial.C_mul, inv_mul_cancel₀ hc_a, map_one]
    calc B = (MvPolynomial.C c_a⁻¹ * MvPolynomial.C c_a) * B := by rw [hc_inv, one_mul]
      _ = MvPolynomial.C c_a⁻¹ * (MvPolynomial.C c_a * B) := by ring
      _ = MvPolynomial.C c_a⁻¹ * (A * T) := by rw [hT]
      _ = A * (MvPolynomial.C c_a⁻¹ * T) := by ring
  have hQ₂_dvd_Bu : Q₂ ∣ bivHomog m_uv u₀ G₀ W₁ := cancel_ca hQ₂_dvd_caBu
  have hBW_dvd_Bu : bivHomog W₀.natDegree W₀ G₀ W₁ ∣ bivHomog m_uv u₀ G₀ W₁ :=
    cancel_ca hBW_dvd_caBu
  by_cases hu_lt_v : u₀.natDegree < v₀.natDegree
  · exact not_bivHomog_wronskian_dvd_u0_of_lt_algClosed hu₀ hu₀_pos hu_lt_v hbez hW₀_ne
      φ hG₀ hrel_GW hφ_w hBW_dvd_Bu
  · -- Subcase `u₀.natDegree = m_uv ≥ 1`: prove `IsUnit Q_γ` via `(Bv_Qgamma)`, then pull back!
    have hu₀_max : u₀.natDegree = m_uv := by dsimp [m_uv]; omega
    have hrel_G_Bu : IsRelPrime G₀ (bivHomog m_uv u₀ G₀ W₁) :=
      isRelPrime_bivHomog_of_coeff_ne_zero
        (by rw [← hu₀_max]; exact Polynomial.leadingCoeff_ne_zero.mpr hu₀) hrel_GW
    have haev_X0_F1 : ∀ f : Polynomial L,
        MvPolynomial.aeval ![F₁, F₂] (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) L) f) =
          Polynomial.aeval F₁ f := by
      intro f; rw [← Polynomial.aeval_algHom_apply]; simp
    have hMF_eq : MvPolynomial.aeval ![F₁, F₂] M = Polynomial.aeval F₁ m_poly := haev_X0_F1 m_poly
    have hR₂F_eq : MvPolynomial.aeval ![F₁, F₂] R₂ =
        MvPolynomial.C c_a * F₂ + Polynomial.aeval F₁ b_poly := by
      dsimp [R₂]; rw [map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
        MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero, haev_X0_F1 b_poly]
    have hQγ_dvd_Q₂ : Q_γ ∣ Q₂ := ⟨bivHomog W₀.natDegree W₀ G₀ W₁, by rw [hQ₂_W]; ring⟩
    have hQγ_dvd_Bu : Q_γ ∣ bivHomog m_uv u₀ G₀ W₁ := dvd_trans hQγ_dvd_Q₂ hQ₂_dvd_Bu
    have hu_Qγ : IsUnit Q_γ := by
      by_contra hnu_Qγ
      obtain ⟨σ, hσ, hσ_Qγ⟩ := WfDvdMonoid.exists_irreducible_factor hnu_Qγ hQγ_ne
      have hnσ_G₀ : ¬ (σ ∣ G₀) :=
        fun hd => hσ.not_isUnit (hrel_G_Bu hd (dvd_trans hσ_Qγ hQγ_dvd_Bu))
      have hσ_GJ : σ ∣ G₀ * MvPolynomial.aeval ![F₁, F₂] (numJac M R₁ R₂) :=
        dvd_trans hσ_Qγ (dvd_trans hQγ_dvd_Q₂ hQ₂_dvd_GJ)
      have hσ_JF : σ ∣ MvPolynomial.aeval ![F₁, F₂] (numJac M R₁ R₂) :=
        (hσ.prime.dvd_or_dvd hσ_GJ).resolve_left hnσ_G₀
      have hJF_eq : MvPolynomial.aeval ![F₁, F₂] (numJac M R₁ R₂) =
          MvPolynomial.C (c_a * (α₀ * δ₀ - β₀ * γ₀)) * (Polynomial.aeval F₁ D_poly) ^ 2 := by
        dsimp [M, R₁, R₂, m_poly, r₁_poly]
        rw [numJac_rationalFiberAffineDeJonquieres, map_mul, map_pow,
          MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, haev_X0_F1 D_poly]
      rw [hJF_eq] at hσ_JF
      have hnσ_C : ¬ (σ ∣ MvPolynomial.C (c_a * (α₀ * δ₀ - β₀ * γ₀))) :=
        fun hd => hσ.not_isUnit (isUnit_of_dvd_unit hd
          (IsUnit.map MvPolynomial.C (Ne.isUnit (mul_ne_zero hc_a hdet))))
      have hσ_DF : σ ∣ Polynomial.aeval F₁ D_poly :=
        hσ.prime.dvd_of_dvd_pow ((hσ.prime.dvd_or_dvd hσ_JF).resolve_left hnσ_C)
      obtain ⟨ρ, hσ_lin⟩ := exists_dvd_sub_C_of_prime_dvd_aeval hσ.prime hD hσ_DF
      have hσ_MF : σ ∣ G₀ ^ (d - m_uv) * G₂ := by
        rw [← hMF_G₂, hMF_eq]
        dsimp [m_poly]; rw [map_mul]
        exact dvd_mul_of_dvd_right hσ_DF _
      have hσ_G₂ : σ ∣ G₂ :=
        (hσ.prime.dvd_or_dvd hσ_MF).resolve_left (fun h => hnσ_G₀ (hσ.prime.dvd_of_dvd_pow h))
      have hσ_GR₂ : σ ∣ G₀ ^ (2 * m_uv - 1 - W₀.natDegree) *
          (MvPolynomial.C c_a * F₂ + Polynomial.aeval F₁ b_poly) := by
        have hrel : G₀ ^ (2 * m_uv - 1 - W₀.natDegree) *
            (MvPolynomial.C c_a * F₂ + Polynomial.aeval F₁ b_poly) =
          G₂ * bivHomog (d - 1 + m_uv - W₀.natDegree) q G₀ W₁ -
            bivHomog m_uv v₀ G₀ W₁ * Q_γ := by
          have hb := hBv_Qγ
          rw [hR₂F_eq] at hb
          linear_combination hb
        rw [hrel]
        exact dvd_sub (dvd_mul_of_dvd_left hσ_G₂ _) (dvd_mul_of_dvd_right hσ_Qγ _)
      have hσ_R₂ : σ ∣ MvPolynomial.C c_a * F₂ + Polynomial.aeval F₁ b_poly :=
        (hσ.prime.dvd_or_dvd hσ_GR₂).resolve_left (fun h => hnσ_G₀ (hσ.prime.dvd_of_dvd_pow h))
      exact hσ.not_isUnit
        ((squarefree_and_isRelPrime_shifted_fiber_ratdj hK' hc_a b_poly ρ).2.2.2 hσ_lin hσ_R₂)
    obtain ⟨A_M, B_M, hBM_ne, _, hev₀_BM, hMF_sym⟩ :=
      symm_MF_of_rationalFiberAffineDeJonquieres hwr hpar hu₀ hdet hD φ Ψ hΨ_inv0 hF₁
    have hpull := reducedEliminant_Qgamma_pullback_eq φ hW₀_ne hW₀_ge hG₀ hφ_w hQ₂_W hQ₂_pull
    dsimp only at hpull
    rw [hMF_eq, hMF_sym] at hpull
    by_cases hW₀_min : W₀.natDegree = m_uv - 1
    · have hk0 : W₀.natDegree - (m_uv - 1) = 0 := by omega
      rw [hk0, pow_zero, mul_one] at hpull
      exact not_isUnit_Qgamma_of_k_zero_rationalDeJonq φ hBM_ne hev₀_BM hpull hu_Qγ
    · have hW₀_ge_m : m_uv ≤ W₀.natDegree := by dsimp [W₀, m_uv] at hW₀_ge hW₀_min ⊢; omega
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
      have hu_lin := isUnit_linear_factor_of_wronskian_root_dvd_bivHomog_negRow
        (le_max_left u₀.natDegree v₀.natDegree) hrel_GW hBW_dvd_Bu β₁ hW_β₁ (hH_cop β₁ hH_β₁)
      exact not_isUnit_Qgamma_and_linear_W1_of_rationalDeJonq
        (W₀.natDegree - (m_uv - 1)) φ hG₀ hBM_ne hev₀_BM hφ_w hpull hu_Qγ β₁ hu_lin

private theorem pderiv_map_mvPoly_ratdj {K L : Type*} [CommRing K] [CommRing L] (iKL : K →+* L)
    (i : Fin 2) (P : MvPolynomial (Fin 2) K) :
    MvPolynomial.pderiv i (MvPolynomial.map iKL P) =
      MvPolynomial.map iKL (MvPolynomial.pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.map_C, pderiv_C, pderiv_C, map_zero]
  | add P₁ P₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂, map_add, map_add]
  | mul_X P₁ j ih =>
    rw [map_mul, MvPolynomial.map_X, Derivation.leibniz, Derivation.leibniz,
      map_add, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      map_mul, map_mul, MvPolynomial.map_X, ih]
    by_cases hij : j = i
    · subst hij
      have hpK : pderiv j (X j : MvPolynomial (Fin 2) K) = 1 := by simp [pderiv_X]
      have hpL : pderiv j (X j : MvPolynomial (Fin 2) L) = 1 := by simp [pderiv_X]
      rw [hpK, hpL, map_one]
    · have hpK : pderiv i (X j : MvPolynomial (Fin 2) K) = 0 := by simp [pderiv_X, hij]
      have hpL : pderiv i (X j : MvPolynomial (Fin 2) L) = 0 := by simp [pderiv_X, hij]
      rw [hpK, hpL, map_zero]

private theorem map_aeval_X_poly_ratdj {K L : Type*} [CommRing K] [CommRing L] (iKL : K →+* L)
    (j : Fin 2) (f : Polynomial K) :
    MvPolynomial.map iKL (Polynomial.aeval (X j : MvPolynomial (Fin 2) K) f) =
      Polynomial.aeval (X j : MvPolynomial (Fin 2) L) (f.map iKL) := by
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂, Polynomial.map_add, map_add]
  | monomial n c =>
    rw [Polynomial.aeval_monomial, Polynomial.map_monomial, Polynomial.aeval_monomial]
    simp [MvPolynomial.algebraMap_eq]

/-- **Unconditional General-Field Exclusion of Arbitrary Pre-Cremona `φ ∈ Cr₂(K)` ×
Arbitrary-Multiplicity Rational-Inverse Fiber-Affine De Jonquières Post-Cremona `Ψ` Across All
Curves, Velocities, and Characteristic-Zero Fields `K`**. -/
theorem not_isPlanarKellerPair_of_arbitrary_preCremona_rationalFiberAffineDeJonquieres
    {K : Type*} [Field K] [CharZero K]
    {p q u v D_poly b_poly : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0)
    {α₀ β₀ γ₀ δ₀ c_a : K}
    (hdet : α₀ * δ₀ - β₀ * γ₀ ≠ 0) (hc_a : c_a ≠ 0)
    (hD : D_poly ≠ 0)
    (hpoles : γ₀ = 0 ∨ D_poly.natDegree = 0 ∨
      (Polynomial.C γ₀ * Polynomial.X + Polynomial.C δ₀) ∣ D_poly)
    (φ Ψ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    {F₁ F₂ : MvPolynomial (Fin 2) K}
    (hΨ_inv0 : Ψ.symm
        (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)) =
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
          (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K)
            ((Polynomial.C α₀ * Polynomial.X + Polynomial.C β₀) * D_poly)) /
        algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
          (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K)
            ((Polynomial.C γ₀ * Polynomial.X + Polynomial.C δ₀) * D_poly)))
    (hΨ_inv1 : Ψ.symm
        (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1)) =
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
          (MvPolynomial.C c_a * X 1 +
            Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K) b_poly) /
        algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
          (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K)
            ((Polynomial.C γ₀ * Polynomial.X + Polynomial.C δ₀) * D_poly)))
    (hF₁ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₁ =
      φ (sweepFieldEmbedding hwr hpar hu
        (Ψ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)))))
    (hF₂ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₂ =
      φ (sweepFieldEmbedding hwr hpar hu
        (Ψ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1))))) :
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
  let DL := D_poly.map iKL
  let bL := b_poly.map iKL
  have hdetL : iKL α₀ * iKL δ₀ - iKL β₀ * iKL γ₀ ≠ 0 := by
    rw [← map_mul, ← map_mul, ← map_sub]
    exact fun h0 => hdet (iKL.injective (h0.trans (map_zero iKL).symm))
  have hcaL : iKL c_a ≠ 0 := fun h0 => hc_a (iKL.injective (h0.trans (map_zero iKL).symm))
  have hDL : DL ≠ 0 := fun h0 =>
    hD (Polynomial.map_injective iKL iKL.injective (h0.trans (Polynomial.map_zero iKL).symm))
  have hpolesL : iKL γ₀ = 0 ∨ DL.natDegree = 0 ∨
      (Polynomial.C (iKL γ₀) * Polynomial.X + Polynomial.C (iKL δ₀)) ∣ DL := by
    rcases hpoles with hγ0 | hdeg0 | ⟨Qd, hQd⟩
    · exact Or.inl (by rw [hγ0, map_zero])
    · exact Or.inr (Or.inl (by rw [Polynomial.natDegree_map_eq_of_injective iKL.injective, hdeg0]))
    · refine Or.inr (Or.inr ⟨Qd.map iKL, ?_⟩)
      dsimp [DL]
      rw [hQd, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_mul,
        Polynomial.map_C, Polynomial.map_X, Polynomial.map_C]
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
  let ΨL := baseChangeCremona iKL Ψ
  have hmap_linD : ∀ a b : K,
      ((Polynomial.C a * Polynomial.X + Polynomial.C b) * D_poly).map iKL =
        (Polynomial.C (iKL a) * Polynomial.X + Polynomial.C (iKL b)) * DL := by
    intro a b
    dsimp [DL]
    rw [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_X, Polynomial.map_C]
  have hΨL_inv0 : ΨL.symm (amL (X 0)) =
      amL (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) L)
          ((Polynomial.C (iKL α₀) * Polynomial.X + Polynomial.C (iKL β₀)) * DL)) /
        amL (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) L)
          ((Polynomial.C (iKL γ₀) * Polynomial.X + Polynomial.C (iKL δ₀)) * DL)) := by
    have h1 : baseChangeFracHom iKL (amK (X 0)) = amL (X 0) := by
      rw [baseChangeFracHom_algebraMap, MvPolynomial.map_X]
    rw [← h1, show ΨL.symm (baseChangeFracHom iKL (amK (X 0))) =
      baseChangeFracHom iKL (Ψ.symm (amK (X 0))) from baseChangeCremona_symm_fracHom iKL Ψ _,
      hΨ_inv0, map_div₀, baseChangeFracHom_algebraMap, baseChangeFracHom_algebraMap,
      map_aeval_X_poly_ratdj, map_aeval_X_poly_ratdj, hmap_linD, hmap_linD]
  have hΨL_inv1 : ΨL.symm (amL (X 1)) =
      amL (MvPolynomial.C (iKL c_a) * X 1 +
          Polynomial.aeval (X 0 : MvPolynomial (Fin 2) L) bL) /
        amL (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) L)
          ((Polynomial.C (iKL γ₀) * Polynomial.X + Polynomial.C (iKL δ₀)) * DL)) := by
    have h1 : baseChangeFracHom iKL (amK (X 1)) = amL (X 1) := by
      rw [baseChangeFracHom_algebraMap, MvPolynomial.map_X]
    rw [← h1, show ΨL.symm (baseChangeFracHom iKL (amK (X 1))) =
      baseChangeFracHom iKL (Ψ.symm (amK (X 1))) from baseChangeCremona_symm_fracHom iKL Ψ _,
      hΨ_inv1, map_div₀, baseChangeFracHom_algebraMap, baseChangeFracHom_algebraMap]
    congr 1
    · simp only [bL, map_add, map_mul, MvPolynomial.map_C, MvPolynomial.map_X,
        map_aeval_X_poly_ratdj]
      rfl
    · rw [map_aeval_X_poly_ratdj, hmap_linD]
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
            map_add, map_mul, MvPolynomial.map_X, map_aeval_X_poly_ratdj]; rfl
        · simp only [MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero, sweepT₂,
            map_add, map_mul, MvPolynomial.map_X, map_aeval_X_poly_ratdj]; rfl
    exact fun z => congrArg (fun ψ => ψ z) heq
  have hKL : IsPlanarKellerPair (MvPolynomial.map iKL F₁) (MvPolynomial.map iKL F₂) := by
    rcases hK with ⟨uK, huK⟩
    refine ⟨Units.map iKL.toMonoidHom uK, ?_⟩
    have hmap_jb :
        jacobianBracket (MvPolynomial.map iKL F₁) (MvPolynomial.map iKL F₂) =
          MvPolynomial.map iKL (jacobianBracket F₁ F₂) := by
      unfold jacobianBracket
      rw [pderiv_map_mvPoly_ratdj, pderiv_map_mvPoly_ratdj,
        pderiv_map_mvPoly_ratdj, pderiv_map_mvPoly_ratdj,
        map_sub, map_mul, map_mul]
    rw [hmap_jb, huK, MvPolynomial.map_C]; rfl
  obtain ⟨d, u₀, v₀, au, bv, hd_ne, hu₀, huL_eq, hvL_eq, hpar₀, hbez⟩ :=
    exists_primitive_velocity hparL huL
  let φL' := (velocityScalingCremona d hd_ne).trans φL
  have hFL₁ : amL (MvPolynomial.map iKL F₁) =
      φL' (sweepFieldEmbedding hwrL hpar₀ hu₀ (ΨL (amL (X 0)))) := by
    have h0 : amL (X 0) = baseChangeFracHom iKL (amK (X 0)) := by
      rw [baseChangeFracHom_algebraMap, MvPolynomial.map_X]
    change amL (MvPolynomial.map iKL F₁) =
      φL (velocityScalingCremona d hd_ne (sweepFieldEmbedding hwrL hpar₀ hu₀ (ΨL (amL (X 0)))))
    rw [← sweepFieldEmbedding_eq_velocityScalingCremona_comp hwrL hparL huL hd_ne hu₀
        huL_eq hvL_eq hpar₀,
      h0, show ΨL (baseChangeFracHom iKL (amK (X 0))) =
        baseChangeFracHom iKL (Ψ (amK (X 0))) from baseChangeCremona_fracHom iKL Ψ _,
      hsweep_comm,
      show φL (baseChangeFracHom iKL _) = baseChangeFracHom iKL (φ _) from
        baseChangeCremona_fracHom iKL φ _,
      ← hF₁, baseChangeFracHom_algebraMap]
  have hFL₂ : amL (MvPolynomial.map iKL F₂) =
      φL' (sweepFieldEmbedding hwrL hpar₀ hu₀ (ΨL (amL (X 1)))) := by
    have h1 : amL (X 1) = baseChangeFracHom iKL (amK (X 1)) := by
      rw [baseChangeFracHom_algebraMap, MvPolynomial.map_X]
    change amL (MvPolynomial.map iKL F₂) =
      φL (velocityScalingCremona d hd_ne (sweepFieldEmbedding hwrL hpar₀ hu₀ (ΨL (amL (X 1)))))
    rw [← sweepFieldEmbedding_eq_velocityScalingCremona_comp hwrL hparL huL hd_ne hu₀
        huL_eq hvL_eq hpar₀,
      h1, show ΨL (baseChangeFracHom iKL (amK (X 1))) =
        baseChangeFracHom iKL (Ψ (amK (X 1))) from baseChangeCremona_fracHom iKL Ψ _,
      hsweep_comm,
      show φL (baseChangeFracHom iKL _) = baseChangeFracHom iKL (φ _) from
        baseChangeCremona_fracHom iKL φ _,
      ← hF₂, baseChangeFracHom_algebraMap]
  exact not_isPlanarKellerPair_of_arbitrary_preCremona_rationalFiberAffineDeJonquieres_algClosed
    hwrL hpar₀ hu₀ hbez hdetL hcaL hDL hpolesL φL' ΨL hΨL_inv0 hΨL_inv1 hFL₁ hFL₂ hKL

/-- **Unconditional Full-`Aff₂(K)` Double-Coset Exclusion (`Aut(𝔸²_K) ∘ Ψ ∘ Aff₂(K)`) for Every
Arbitrary-Multiplicity Rational-Inverse Fiber-Affine De Jonquières Post-Cremona `Ψ` Across All
Curves, Velocities, and 100% of `φ ∈ Cr₂(K)`**. -/
theorem not_isPlanarKellerPair_of_arbitrary_preCremona_rationalFiberAffineDeJonquieresWithFullAff
    {K : Type*} [Field K] [CharZero K]
    {D_poly b_poly : Polynomial K} {α₀ β₀ γ₀ δ₀ c_a : K}
    (hdet : α₀ * δ₀ - β₀ * γ₀ ≠ 0) (hc_a : c_a ≠ 0) (hD : D_poly ≠ 0)
    (hpoles : γ₀ = 0 ∨ D_poly.natDegree = 0 ∨
      (Polynomial.C γ₀ * Polynomial.X + Polynomial.C δ₀) ∣ D_poly)
    (Ψ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    (hΨ_inv0 : Ψ.symm
        (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)) =
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
          (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K)
            ((Polynomial.C α₀ * Polynomial.X + Polynomial.C β₀) * D_poly)) /
        algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
          (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K)
            ((Polynomial.C γ₀ * Polynomial.X + Polynomial.C δ₀) * D_poly)))
    (hΨ_inv1 : Ψ.symm
        (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1)) =
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
          (MvPolynomial.C c_a * X 1 +
            Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K) b_poly) /
        algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
          (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K)
            ((Polynomial.C γ₀ * Polynomial.X + Polynomial.C δ₀) * D_poly)))
    {p q u v : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0)
    (φ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    (α_post α_aff : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K)
    (haff : IsAffinePolyAut α_aff)
    {F₁ F₂ : MvPolynomial (Fin 2) K}
    (hF₁ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₁ =
      φ (sweepFieldEmbedding hwr hpar hu
        (((cremonaOfPolyAut α_post).trans (Ψ.trans (cremonaOfPolyAut α_aff)))
          (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)))))
    (hF₂ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₂ =
      φ (sweepFieldEmbedding hwr hpar hu
        (((cremonaOfPolyAut α_post).trans (Ψ.trans (cremonaOfPolyAut α_aff)))
          (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1))))) :
    ¬ IsPlanarKellerPair F₁ F₂ :=
  not_isPlanarKellerPair_of_postAut_preAff_conjugate Ψ
    (fun {_ _ _ _} hwr' hpar' hu' φ' {_ _} h1 h2 =>
      not_isPlanarKellerPair_of_arbitrary_preCremona_rationalFiberAffineDeJonquieres
        hwr' hpar' hu' hdet hc_a hD hpoles φ' Ψ hΨ_inv0 hΨ_inv1 h1 h2)
    hwr hpar hu φ α_post α_aff haff hF₁ hF₂

/-- **Unconditional `GL₂(ℤ)` Polynomial Fiber-Multiplier Exclusion (`Ψ(U, V) = (U, U^m V)`, All
`m : ℕ`)**: excludes `laurentMonomialCremona K 1 0 (m : ℤ) 1` and its full two-sided double coset
`Aut(𝔸²_K) ∘ Ψ ∘ Aff₂(K)` across 100% of curves, velocities, and `φ ∈ Cr₂(K)`. -/
theorem not_isPlanarKellerPair_of_arbitrary_preCremona_polynomialFiberMultiplierMonomialWithFullAff
    {K : Type*} [Field K] [CharZero K]
    {p q u v : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0)
    (m : ℕ)
    (φ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    (α_post α_aff : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K)
    (haff : IsAffinePolyAut α_aff)
    {F₁ F₂ : MvPolynomial (Fin 2) K}
    (hF₁ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₁ =
      φ (sweepFieldEmbedding hwr hpar hu
        (((cremonaOfPolyAut α_post).trans
          ((laurentMonomialCremona K 1 0 (m : ℤ) 1 (Or.inl (by ring))).trans
            (cremonaOfPolyAut α_aff)))
          (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)))))
    (hF₂ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₂ =
      φ (sweepFieldEmbedding hwr hpar hu
        (((cremonaOfPolyAut α_post).trans
          ((laurentMonomialCremona K 1 0 (m : ℤ) 1 (Or.inl (by ring))).trans
            (cremonaOfPolyAut α_aff)))
          (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1))))) :
    ¬ IsPlanarKellerPair F₁ F₂ := by
  let am := algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
  have hinj : Function.Injective am := IsFractionRing.injective _ _
  let Ψm := laurentMonomialCremona K 1 0 (m : ℤ) 1 (Or.inl (by ring))
  have hX0_ne : (X 0 : MvPolynomial (Fin 2) K) ≠ 0 := MvPolynomial.X_ne_zero 0
  have hX0_am_ne : am (X 0) ≠ 0 := fun h0 => hX0_ne (hinj (h0.trans (map_zero am).symm))
  have hXm_am_ne : am ((X 0 : MvPolynomial (Fin 2) K) ^ m) ≠ 0 := by
    rw [map_pow]; exact pow_ne_zero m hX0_am_ne
  have hinv0 : Ψm.symm (am (X 0)) =
      am (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K)
          ((Polynomial.C (1 : K) * Polynomial.X + Polynomial.C 0) * Polynomial.X ^ m)) /
        am (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K)
          ((Polynomial.C (0 : K) * Polynomial.X + Polynomial.C 1) * Polynomial.X ^ m)) := by
    change (laurentMonomialCremona K 1 0 (m : ℤ) 1 (Or.inl (by ring))).symm (am (X 0)) = _
    dsimp [am]
    rw [laurentMonomialCremona_symm_X_zero]
    have h1 : ((1 : ℤ) * 1 - 0 * (m : ℤ)) * 1 = 1 := by ring
    have h2 : -((1 : ℤ) * 1 - 0 * (m : ℤ)) * 0 = 0 := by ring
    rw [h1, h2, zpow_one, zpow_zero, mul_one]
    simp only [map_zero, zero_mul, add_zero, zero_add, map_one, one_mul,
      map_mul, map_pow, Polynomial.aeval_X]
    exact (mul_div_cancel_right₀ (am (X 0)) (by rw [← map_pow]; exact hXm_am_ne)).symm
  have hinv1 : Ψm.symm (am (X 1)) =
      am (MvPolynomial.C (1 : K) * X 1 +
          Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K) (0 : Polynomial K)) /
        am (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K)
          ((Polynomial.C (0 : K) * Polynomial.X + Polynomial.C 1) * Polynomial.X ^ m)) := by
    change (laurentMonomialCremona K 1 0 (m : ℤ) 1 (Or.inl (by ring))).symm (am (X 1)) = _
    dsimp [am]
    rw [laurentMonomialCremona_symm_X_one]
    have h1 : -((1 : ℤ) * 1 - 0 * (m : ℤ)) * (m : ℤ) = -(m : ℤ) := by ring
    have h2 : ((1 : ℤ) * 1 - 0 * (m : ℤ)) * 1 = 1 := by ring
    rw [h1, h2, zpow_neg, zpow_natCast, zpow_one]
    simp only [map_zero, zero_mul, add_zero, zero_add, map_one, one_mul,
      map_pow, Polynomial.aeval_X, inv_mul_eq_div]
  exact not_isPlanarKellerPair_of_arbitrary_preCremona_rationalFiberAffineDeJonquieresWithFullAff
    (by norm_num : (1 : K) * 1 - 0 * 0 ≠ 0) one_ne_zero
    (pow_ne_zero m (Polynomial.X_ne_zero : (Polynomial.X : Polynomial K) ≠ 0))
    (Or.inl rfl) Ψm hinv0 hinv1 hwr hpar hu φ α_post α_aff haff hF₁ hF₂

/-- **Unconditional `GL₂(ℤ)` First-Coordinate Polynomial Fiber-Multiplier Exclusion
(`Ψ'(U, V) = (U V^m, V)`, All `m : ℕ`)**: excludes `laurentMonomialCremona K 1 (m : ℤ) 0 1` and its
full two-sided double coset `Aut(𝔸²_K) ∘ Ψ' ∘ Aff₂(K)` across 100% of curves, velocities, and
`φ ∈ Cr₂(K)`. -/
theorem not_isPlanarKellerPair_of_arbitrary_preCremona_polynomialFiberMultiplierFirstCoordWithFullAff
    {K : Type*} [Field K] [CharZero K]
    {p q u v : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0)
    (m : ℕ)
    (φ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    (α_post α_aff : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K)
    (haff : IsAffinePolyAut α_aff)
    {F₁ F₂ : MvPolynomial (Fin 2) K}
    (hF₁ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₁ =
      φ (sweepFieldEmbedding hwr hpar hu
        (((cremonaOfPolyAut α_post).trans
          ((laurentMonomialCremona K 1 (m : ℤ) 0 1 (Or.inl (by ring))).trans
            (cremonaOfPolyAut α_aff)))
          (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)))))
    (hF₂ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₂ =
      φ (sweepFieldEmbedding hwr hpar hu
        (((cremonaOfPolyAut α_post).trans
          ((laurentMonomialCremona K 1 (m : ℤ) 0 1 (Or.inl (by ring))).trans
            (cremonaOfPolyAut α_aff)))
          (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1))))) :
    ¬ IsPlanarKellerPair F₁ F₂ := by
  refine not_isPlanarKellerPair_of_postAut_preAff_conjugate
    (laurentMonomialCremona K 1 (m : ℤ) 0 1 (Or.inl (by ring)))
    (fun {p' q' u' v'} hwr' hpar' hu' φ' {G₁ G₂} h1 h2 => ?_)
    hwr hpar hu φ α_post α_aff haff hF₁ hF₂
  let am := algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
  let σ_sw : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K :=
    AlgEquiv.ofAlgHom
      (MvPolynomial.aeval ![X 1, X 0])
      (MvPolynomial.aeval ![X 1, X 0])
      (by apply MvPolynomial.algHom_ext; intro i; rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> simp)
      (by apply MvPolynomial.algHom_ext; intro i; rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> simp)
  have hσ_aff : IsAffinePolyAut σ_sw := by
    refine ⟨0, 1, 0, 1, 0, 0, by norm_num, ?_, ?_⟩
    · change MvPolynomial.aeval ![X 1, X 0] (X 0) = _; simp
    · change MvPolynomial.aeval ![X 1, X 0] (X 1) = _; simp
  have hσ0 : σ_sw (X 0) = X 1 := by change MvPolynomial.aeval ![X 1, X 0] (X 0) = X 1; simp
  have hσ1 : σ_sw (X 1) = X 0 := by change MvPolynomial.aeval ![X 1, X 0] (X 1) = X 0; simp
  have hconj0 :
      ((cremonaOfPolyAut σ_sw).trans
        ((laurentMonomialCremona K 1 0 (m : ℤ) 1 (Or.inl (by ring))).trans
          (cremonaOfPolyAut σ_sw))) (am (X 0)) =
      laurentMonomialCremona K 1 (m : ℤ) 0 1 (Or.inl (by ring)) (am (X 0)) := by
    change cremonaOfPolyAut σ_sw
      (laurentMonomialCremona K 1 0 (m : ℤ) 1 (Or.inl (by ring))
        (cremonaOfPolyAut σ_sw (am (X 0)))) = _
    dsimp [am]
    rw [cremonaOfPolyAut_algebraMap, hσ0, laurentMonomialCremona_X_one,
      laurentMonomialCremona_X_zero, map_mul, map_zpow₀, map_zpow₀,
      cremonaOfPolyAut_algebraMap, cremonaOfPolyAut_algebraMap, hσ0, hσ1, mul_comm]
  have hconj1 :
      ((cremonaOfPolyAut σ_sw).trans
        ((laurentMonomialCremona K 1 0 (m : ℤ) 1 (Or.inl (by ring))).trans
          (cremonaOfPolyAut σ_sw))) (am (X 1)) =
      laurentMonomialCremona K 1 (m : ℤ) 0 1 (Or.inl (by ring)) (am (X 1)) := by
    change cremonaOfPolyAut σ_sw
      (laurentMonomialCremona K 1 0 (m : ℤ) 1 (Or.inl (by ring))
        (cremonaOfPolyAut σ_sw (am (X 1)))) = _
    dsimp [am]
    rw [cremonaOfPolyAut_algebraMap, hσ1, laurentMonomialCremona_X_zero,
      laurentMonomialCremona_X_one, map_mul, map_zpow₀, map_zpow₀,
      cremonaOfPolyAut_algebraMap, cremonaOfPolyAut_algebraMap, hσ0, hσ1, mul_comm]
  rw [← hconj0] at h1
  rw [← hconj1] at h2
  exact not_isPlanarKellerPair_of_arbitrary_preCremona_polynomialFiberMultiplierMonomialWithFullAff
    hwr' hpar' hu' m φ' σ_sw σ_sw hσ_aff h1 h2

/-- Non-squarefree concrete witness `D(X) = X^2 * (X + 1)^2` (`¬ Squarefree D`), confirming that
`not_isPlanarKellerPair_of_arbitrary_preCremona_rationalFiberAffineDeJonquieresWithFullAff`
non-vacuously excludes repeated-pole rational-inverse de Jonquières maps outside
`SquarefreePolyInverseDeJonquieres.lean`. -/
theorem repeatedPoleRationalDeJonquieres_witness
    {K : Type*} [Field K] [CharZero K] :
    let D_poly : Polynomial K := Polynomial.X ^ 2 * (Polynomial.X + 1) ^ 2
    D_poly ≠ 0 ∧ ¬ Squarefree D_poly ∧
    ∀ {p q u v b_poly : Polynomial K}
      (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
      (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0)
      (φ Ψ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
      (α_post α_aff : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K)
      {F₁ F₂ : MvPolynomial (Fin 2) K},
      IsAffinePolyAut α_aff →
      Ψ.symm (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)) =
        algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
            (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K) (Polynomial.X * D_poly)) /
          algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
            (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K) D_poly) →
      Ψ.symm (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1)) =
        algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
            (X 1 + Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K) b_poly) /
          algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
            (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K) D_poly) →
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₁ =
        φ (sweepFieldEmbedding hwr hpar hu
          (((cremonaOfPolyAut α_post).trans (Ψ.trans (cremonaOfPolyAut α_aff)))
            (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)))) →
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₂ =
        φ (sweepFieldEmbedding hwr hpar hu
          (((cremonaOfPolyAut α_post).trans (Ψ.trans (cremonaOfPolyAut α_aff)))
            (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1)))) →
      ¬ IsPlanarKellerPair F₁ F₂ := by
  intro D_poly
  have hX1_ne : (Polynomial.X + 1 : Polynomial K) ≠ 0 := by
    intro h0
    have h1 : (1 : K) = 0 := by simpa using congrArg (Polynomial.eval 0) h0
    exact one_ne_zero h1
  have hD_ne : D_poly ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 Polynomial.X_ne_zero) (pow_ne_zero 2 hX1_ne)
  refine ⟨hD_ne, ?_, ?_⟩
  · intro hsq
    have huX : IsUnit (Polynomial.X : Polynomial K) :=
      hsq Polynomial.X ⟨(Polynomial.X + 1) ^ 2, by dsimp [D_poly]; ring⟩
    have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit huX
    rw [Polynomial.natDegree_X] at hdeg0
    exact one_ne_zero hdeg0
  · intro p q u v b_poly hwr hpar hu φ Ψ α_post α_aff F₁ F₂ haff hinv0 hinv1 hF₁ hF₂
    have hinv0' : Ψ.symm
        (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)) =
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
          (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K)
            ((Polynomial.C (1 : K) * Polynomial.X + Polynomial.C 0) * D_poly)) /
        algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
          (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K)
            ((Polynomial.C (0 : K) * Polynomial.X + Polynomial.C 1) * D_poly)) := by
      simpa using hinv0
    have hinv1' : Ψ.symm
        (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1)) =
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
          (MvPolynomial.C (1 : K) * X 1 +
            Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K) b_poly) /
        algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
          (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K)
            ((Polynomial.C (0 : K) * Polynomial.X + Polynomial.C 1) * D_poly)) := by
      simpa using hinv1
    exact not_isPlanarKellerPair_of_arbitrary_preCremona_rationalFiberAffineDeJonquieresWithFullAff
      (by norm_num : (1 : K) * 1 - 0 * 0 ≠ 0) one_ne_zero hD_ne (Or.inl rfl)
      Ψ hinv0' hinv1' hwr hpar hu φ α_post α_aff haff hF₁ hF₂

end

end TruthMines.PlanarJacobianCremona
