import TruthMines.PlanarJacobianCremona.UnconditionalAllMultiplicityWithFullAff

/-!
# Unconditional Exclusion of Arbitrary Pre-Cremona `Φ ∈ Cr₂(K)` × Affine Blow-Up Post-Cremona `Aut(𝔸²_K) ∘ Ψ_blow ∘ Aff₂(K)`

This module resolves the polynomial-inverse **affine blow-up / blow-down post-Cremona double coset**
`Aut(𝔸²_K) ∘ Ψ_blow ∘ Aff₂(K)` where `Ψ_blow(U, V) = (U, V / U)` (`originBlowupCremona K =
laurentMonomialCremona K 1 0 (-1) 1`, whose inverse `Ψ_blow⁻¹(u₁, u₂) = (u₁, u₁ u₂)` is a
polynomial birational morphism with `M = 1`, lying strictly outside `PGL₃(K)`, `Ψ_Cr`, and `Ψ_m`)
across **100% of pre-Cremona transformations `Φ ∈ Cr₂(K)`**, **100% of non-collinear polynomial
curves `(p(w), q(w))` of any degree**, and **100% of nonzero tangent-parallel velocities
`(u(w), v(w))`** over any characteristic-zero field `K`:

1. From `M = 1`, `1 = G₀^(d - m_uv) · G₂` (`d - m_uv ≥ 1`) forces `IsUnit G₀`, while the universal
   inverse-pullback quotient law `reducedEliminant_Qgamma_pullback_eq` forces both `W = φ(w)` and
   `Γ = φ(γ)` into `L[x, y]`, yielding `F₁ = p(W) + Γ u₀(W)`, `F₁ F₂ = q(W) + Γ v₀(W)`,
   `F₁ ∣ g(W)`, and `C κ · F₁ = Γ · W₀(W) · [Γ, W]`.
2. For every irreducible factor `π ∣ F₁`, `π ∣ g(W)` selects a root `α ∈ L` of `g` with
   `π ∣ (W - C α)`, and Bézout elimination `au(α) u₀(α) + bv(α) v₀(α) = 1` yields `c_α ∈ L` with
   `π ∣ (Γ - C c_α)`, whence `π ∣ [Γ, W]` (`dvd_jacobianBracket_of_dvd_sub_C`).
3. Squarefreeness of `F₁` forces `F₁ ∣ [Γ, W]`, cancelling `F₁` from `C κ · F₁ = Γ · W₀(W) · [Γ, W]`
   to force `IsUnit Γ`, contradicting transcendence of `φ(γ)`.
-/

namespace TruthMines.PlanarJacobianCremona

open MvPolynomial
open TruthMines.JacobianConjecture

noncomputable section

private theorem dvd_aeval_sub_C_eval {L : Type*} [Field L]
    (W : MvPolynomial (Fin 2) L) (α : L) (f : Polynomial L) :
    (W - MvPolynomial.C α) ∣
      (Polynomial.aeval W f - MvPolynomial.C (Polynomial.eval α f)) := by
  have hroot : Polynomial.IsRoot (f - Polynomial.C (Polynomial.eval α f)) α := by
    simp [Polynomial.IsRoot]
  obtain ⟨q_p, hq_p⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
  refine ⟨Polynomial.aeval W q_p, ?_⟩
  have h1 := congrArg (Polynomial.aeval W) hq_p
  simpa only [map_sub, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
    MvPolynomial.algebraMap_eq] using h1

private theorem aeval_prod_linear_factors {L : Type*} [Field L]
    (W : MvPolynomial (Fin 2) L) (S : List L) :
    Polynomial.aeval W ((S.map (fun α => Polynomial.X - Polynomial.C α)).prod) =
      (S.map (fun α => W - MvPolynomial.C α)).prod := by
  induction S with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.prod_cons, map_mul, map_sub,
      Polynomial.aeval_X, Polynomial.aeval_C, MvPolynomial.algebraMap_eq, ih]

/-- **Unconditional Exclusion of Arbitrary Pre-Cremona `φ ∈ Cr₂(L)` × Affine Blow-Up Post-Cremona
`Ψ_blow(U, V) = (U, V / U)` Over Algebraically Closed Fields `L`**:
Excludes **100% of `φ ∈ Cr₂(L)`** across **all** non-collinear polynomial curves `(p, q)` and
primitive coprime velocities `(u₀, v₀)`. -/
theorem not_isPlanarKellerPair_of_arbitrary_preCremona_affineBlowupPost_algClosed
    {L : Type*} [Field L] [CharZero L] [IsAlgClosed L]
    {p q u₀ v₀ au bv : Polynomial L}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v₀ = q.derivative * u₀) (hu₀ : u₀ ≠ 0)
    (hbez : au * u₀ + bv * v₀ = 1)
    (φ : FractionRing (MvPolynomial (Fin 2) L) ≃ₐ[L] FractionRing (MvPolynomial (Fin 2) L))
    {F₁ F₂ : MvPolynomial (Fin 2) L}
    (hF₁ : algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) F₁ =
      φ (sweepFieldEmbedding hwr hpar hu₀
        (laurentMonomialCremona L 1 0 (-1) 1 (Or.inl (by ring))
          (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 0)))))
    (hF₂ : algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) F₂ =
      φ (sweepFieldEmbedding hwr hpar hu₀
        (laurentMonomialCremona L 1 0 (-1) 1 (Or.inl (by ring))
          (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 1))))) :
    ¬ IsPlanarKellerPair F₁ F₂ := by
  intro hK
  let am := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
  have hinj : Function.Injective am := IsFractionRing.injective _ _
  let Ψb := laurentMonomialCremona L 1 0 (-1) 1 (Or.inl (by ring))
  let M : MvPolynomial (Fin 2) L := 1
  let R₁ : MvPolynomial (Fin 2) L := X 0
  let R₂ : MvPolynomial (Fin 2) L := X 0 * X 1
  have hM : M ≠ 0 := one_ne_zero
  have hΨ_inv0 : Ψb.symm (am (X 0)) = am R₁ / am M := by
    change (laurentMonomialCremona L 1 0 (-1) 1 (Or.inl (by ring))).symm (am (X 0)) = _
    dsimp [am, M, R₁]
    rw [laurentMonomialCremona_symm_X_zero]
    have h1 : ((1 : ℤ) * 1 - 0 * -1) * 1 = 1 := by ring
    have h2 : -((1 : ℤ) * 1 - 0 * -1) * 0 = 0 := by ring
    rw [h1, h2, zpow_one, zpow_zero, mul_one, map_one, div_one]
  have hΨ_inv1 : Ψb.symm (am (X 1)) = am R₂ / am M := by
    change (laurentMonomialCremona L 1 0 (-1) 1 (Or.inl (by ring))).symm (am (X 1)) = _
    dsimp [am, M, R₂]
    rw [laurentMonomialCremona_symm_X_one]
    have h1 : -((1 : ℤ) * 1 - 0 * -1) * -1 = 1 := by ring
    have h2 : ((1 : ℤ) * 1 - 0 * -1) * 1 = 1 := by ring
    rw [h1, h2, zpow_one, zpow_one, map_mul, map_one, div_one]
  obtain ⟨⟨_, hm_uv_le⟩, _, ⟨hW₀_ge, _⟩, _, _⟩ :=
    exact_velocity_wronskian_degree_laws hwr hpar hu₀ hbez
  obtain ⟨W₁, G₀, hG₀, hrel_GW_symm, hφ_w⟩ := exists_relPrime_div_rep (φ (am (X 1)))
  have hrel_GW : IsRelPrime G₀ W₁ := hrel_GW_symm.symm
  obtain ⟨G₂, Q₂, Q_γ, ⟨hMF_G₂, _⟩, _, _, hQ₂_pull, _, ⟨_, ⟨hQ₂_W, _, _, _⟩, _⟩⟩ :=
    universal_reduced_sweepEliminant_cramer_bezout hwr hpar hu₀ hbez φ Ψb
      hM hΨ_inv0 hΨ_inv1 hF₁ hF₂ hK hG₀ hrel_GW hφ_w
  let d := (v₀ * p - u₀ * q).natDegree
  let m_uv := max u₀.natDegree v₀.natDegree
  let W₀ := u₀ * v₀.derivative - v₀ * u₀.derivative
  have hW₀_ne : W₀ ≠ 0 := velocity_wronskian_ne_zero hwr hpar hu₀
  have hMF_one : MvPolynomial.aeval ![F₁, F₂] M = 1 := by dsimp [M]; simp
  have hd_sub_pos : 1 ≤ d - m_uv := by
    have hd_ge2 : W₀.natDegree + 2 ≤ d :=
      (exact_velocity_wronskian_degree_laws hwr hpar hu₀ hbez).2.1
    dsimp [d, m_uv, W₀] at hm_uv_le hd_ge2 ⊢; omega
  have hu_G₀ : IsUnit G₀ := by
    have h1 : G₀ ^ (d - m_uv) * G₂ = 1 := by
      calc G₀ ^ (d - m_uv) * G₂ = MvPolynomial.aeval ![F₁, F₂] M := hMF_G₂.symm
        _ = 1 := hMF_one
    have hd_split : d - m_uv = 1 + (d - m_uv - 1) := by omega
    rw [hd_split, pow_add, pow_one, mul_assoc] at h1
    exact ⟨{ val := G₀, inv := G₀ ^ (d - m_uv - 1) * G₂, val_inv := h1,
             inv_val := by rw [mul_comm]; exact h1 }, rfl⟩
  obtain ⟨g₀, hg₀_ne, hG₀_C⟩ := exists_eq_C_of_isUnit_mvPoly hu_G₀
  let W : MvPolynomial (Fin 2) L := MvPolynomial.C g₀⁻¹ * W₁
  have hφ_W : φ (am (X 1)) = am W := by
    have hφ_w' : φ (am (X 1)) = am W₁ / am G₀ := hφ_w
    have hg_am : am (MvPolynomial.C g₀) ≠ 0 :=
      fun h0 => hg₀_ne (MvPolynomial.C_eq_zero.mp (hinj (h0.trans (map_zero am).symm)))
    have hinv_am : am (MvPolynomial.C g₀⁻¹) = (am (MvPolynomial.C g₀))⁻¹ := by
      apply mul_left_cancel₀ hg_am
      rw [← map_mul, ← MvPolynomial.C_mul, mul_inv_cancel₀ hg₀_ne, map_one, map_one,
        mul_inv_cancel₀ hg_am]
    dsimp [W]
    rw [hφ_w', hG₀_C, map_mul, hinv_am, div_eq_mul_inv, mul_comm]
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
  -- Helper: `φ (am (Polynomial.aeval (X 1) f)) = am (Polynomial.aeval W f)`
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
    have hp0 : p = 0 := by
      have h := congrArg ev₀ h0
      simpa [ev₀, sweepT₁, h_aev] using h
    have hpu0 : p + u₀ = 0 := by
      have h := congrArg ev₁ h0
      simpa [ev₁, sweepT₁, h_aev] using h
    rw [hp0, zero_add] at hpu0
    exact hu₀ hpu0
  have hT₁_am_ne : am (sweepT₁ p u₀) ≠ 0 :=
    fun h0 => hT₁_ne (hinj (h0.trans (map_zero am).symm))
  have h1_am : am F₁ = φ (am (sweepT₁ p u₀)) := by
    have h := hF₁
    change am F₁ = φ (sweepFieldEmbedding hwr hpar hu₀ (Ψb (am (X 0)))) at h
    rw [h, show Ψb (am (X 0)) = am (X 0) ^ (1 : ℤ) * am (X 1) ^ (0 : ℤ) from
      laurentMonomialCremona_X_zero L 1 0 (-1) 1 (Or.inl (by ring)),
      zpow_one, zpow_zero, mul_one]
    dsimp only [am]
    rw [sweepFieldEmbedding_algebraMap]
    simp
  have hF₁_eq : F₁ = Polynomial.aeval W p + Γ * Polynomial.aeval W u₀ := by
    apply hinj
    rw [h1_am]
    simp only [sweepT₁, map_add, map_mul, hφ_Γ, hφ_poly]
  have hF₁F₂_eq : F₁ * F₂ = Polynomial.aeval W q + Γ * Polynomial.aeval W v₀ := by
    apply hinj
    have h2 : am F₂ = φ ((am (sweepT₁ p u₀))⁻¹ * am (sweepT₂ q v₀)) := by
      have h := hF₂
      change am F₂ = φ (sweepFieldEmbedding hwr hpar hu₀ (Ψb (am (X 1)))) at h
      rw [h, show Ψb (am (X 1)) = am (X 0) ^ (-1 : ℤ) * am (X 1) ^ (1 : ℤ) from
        laurentMonomialCremona_X_one L 1 0 (-1) 1 (Or.inl (by ring)),
        zpow_neg_one, zpow_one, map_mul, map_inv₀]
      dsimp only [am]
      rw [sweepFieldEmbedding_algebraMap, sweepFieldEmbedding_algebraMap]
      simp
    rw [map_mul, h1_am, h2, ← map_mul, mul_inv_cancel_left₀ hT₁_am_ne]
    simp only [sweepT₂, map_add, map_mul, hφ_Γ, hφ_poly]
  rcases hK with ⟨κ, hκ⟩
  have hK' : IsPlanarKellerPair F₁ F₂ := ⟨κ, hκ⟩
  have hirr_X0 : Irreducible (X 0 : MvPolynomial (Fin 2) L) := by
    have heq : (X 0 : MvPolynomial (Fin 2) L) =
        MvPolynomial.C 1 * X 0 + MvPolynomial.C 0 * X 1 + MvPolynomial.C 0 := by simp
    rw [heq]; exact irreducible_linear_mvPoly (Or.inl one_ne_zero)
  have hsqF₁ : Squarefree F₁ := by simpa using (squarefree_aeval_of_irreducible hK' hirr_X0).1
  have hF₁_ne : F₁ ≠ 0 := by
    intro h0; rw [h0] at hκ
    unfold jacobianBracket at hκ
    simp only [map_zero, zero_mul, sub_self] at hκ
    exact κ.ne_zero (MvPolynomial.C_eq_zero.mp hκ.symm)
  -- Master cleared Jacobian identity: `C κ * F₁ = Γ * W₀(W) * [Γ, W]`
  have hjb_FF : jacobianBracket F₁ (F₁ * F₂) = MvPolynomial.C (κ : L) * F₁ := by
    have haev := jacobianBracket_aeval F₁ F₂ (X 0) (X 0 * X 1)
    have h01 : jacobianBracket (X 0 : MvPolynomial (Fin 2) L) (X 0 * X 1) = X 0 := by
      unfold jacobianBracket
      simp [Derivation.leibniz, pderiv_X]
    simpa only [map_mul, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      h01, hκ, mul_comm F₁] using haev
  have hjb_sweep := cleared_denominator_sweep_jacobian_identity
    (A := Γ) (B := (1 : MvPolynomial (Fin 2) L)) (W := W) (F₁ := F₁) (F₂ := F₁ * F₂)
    hpar (one_ne_zero : (1 : MvPolynomial (Fin 2) L) ≠ 0)
    (by rw [one_mul, one_mul, hF₁_eq]) (by rw [one_mul, one_mul, hF₁F₂_eq])
  have hjb_1W : jacobianBracket (1 : MvPolynomial (Fin 2) L) W = 0 := by
    unfold jacobianBracket; simp
  rw [one_pow, one_mul, one_mul, hjb_1W, mul_zero, sub_zero, hjb_FF] at hjb_sweep
  -- Eliminate `Γ` to get `F₁ ∣ g(W)` where `g = v₀ * p - u₀ * q ≠ 0`
  let g_poly := v₀ * p - u₀ * q
  have hg_ne : g_poly ≠ 0 := (natDegree_sub_mul_gt_max_of_wronskian hwr hpar hu₀).1
  have hF₁_dvd_gW : F₁ ∣ Polynomial.aeval W g_poly := by
    refine ⟨Polynomial.aeval W v₀ - F₂ * Polynomial.aeval W u₀, ?_⟩
    have h1 : Polynomial.aeval W g_poly =
        Polynomial.aeval W v₀ * Polynomial.aeval W p -
          Polynomial.aeval W u₀ * Polynomial.aeval W q := by
      dsimp [g_poly]; simp only [map_sub, map_mul]
    rw [h1]
    linear_combination
      Polynomial.aeval W v₀ * hF₁_eq.symm - Polynomial.aeval W u₀ * hF₁F₂_eq.symm
  -- Every irreducible factor `π ∣ F₁` divides `[Γ, W]`
  have hF₁_dvd_jb : F₁ ∣ jacobianBracket Γ W := by
    refine dvd_of_squarefree_of_forall_irreducible_dvd hF₁_ne hsqF₁ ?_
    intro π hπ hπ_F₁
    have hπ_gW : π ∣ Polynomial.aeval W g_poly := dvd_trans hπ_F₁ hF₁_dvd_gW
    obtain ⟨Sg, _, hg_fac⟩ := exists_list_linear_factors_algClosed g_poly hg_ne
    have hgW_fac : Polynomial.aeval W g_poly =
        MvPolynomial.C g_poly.leadingCoeff *
          (Sg.map (fun α => W - MvPolynomial.C α)).prod := by
      conv_lhs => rw [hg_fac]
      rw [map_mul, Polynomial.aeval_C, MvPolynomial.algebraMap_eq, aeval_prod_linear_factors]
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
    have hπ_p := dvd_trans hπ_Lf (dvd_aeval_sub_C_eval W α p)
    have hπ_q := dvd_trans hπ_Lf (dvd_aeval_sub_C_eval W α q)
    have hπ_u := dvd_trans hπ_Lf (dvd_aeval_sub_C_eval W α u₀)
    have hπ_v := dvd_trans hπ_Lf (dvd_aeval_sub_C_eval W α v₀)
    have hbez_α : Polynomial.eval α au * Polynomial.eval α u₀ +
        Polynomial.eval α bv * Polynomial.eval α v₀ = 1 := by
      have h := congrArg (Polynomial.eval α) hbez
      simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one] using h
    let a_α := Polynomial.eval α au
    let b_α := Polynomial.eval α bv
    let c_α := - (a_α * Polynomial.eval α p + b_α * Polynomial.eval α q)
    have hπ_Γ : π ∣ (Γ - MvPolynomial.C c_α) := by
      have hlin : Γ - MvPolynomial.C c_α =
          MvPolynomial.C a_α * F₁ + MvPolynomial.C b_α * (F₁ * F₂) -
          MvPolynomial.C a_α * (Polynomial.aeval W p - MvPolynomial.C (Polynomial.eval α p)) -
          MvPolynomial.C b_α * (Polynomial.aeval W q - MvPolynomial.C (Polynomial.eval α q)) -
          MvPolynomial.C a_α * Γ *
            (Polynomial.aeval W u₀ - MvPolynomial.C (Polynomial.eval α u₀)) -
          MvPolynomial.C b_α * Γ *
            (Polynomial.aeval W v₀ - MvPolynomial.C (Polynomial.eval α v₀)) := by
        have hbez_C : MvPolynomial.C a_α * MvPolynomial.C (Polynomial.eval α u₀) +
            MvPolynomial.C b_α * MvPolynomial.C (Polynomial.eval α v₀) =
            (1 : MvPolynomial (Fin 2) L) := by
          rw [← MvPolynomial.C_mul, ← MvPolynomial.C_mul, ← MvPolynomial.C_add, hbez_α, map_one]
        dsimp [c_α]
        rw [hF₁F₂_eq, hF₁_eq, map_neg, map_add, map_mul, map_mul]
        linear_combination - Γ * hbez_C
      rw [hlin]
      refine dvd_sub (dvd_sub (dvd_sub (dvd_sub ?_ ?_) ?_) ?_) ?_
      · exact dvd_add (dvd_mul_of_dvd_right hπ_F₁ _)
          (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hπ_F₁ F₂) _)
      · exact dvd_mul_of_dvd_right hπ_p _
      · exact dvd_mul_of_dvd_right hπ_q _
      · exact dvd_mul_of_dvd_right hπ_u _
      · exact dvd_mul_of_dvd_right hπ_v _
    exact dvd_jacobianBracket_of_dvd_sub_C hπ_Γ hπ_Lf
  rcases hF₁_dvd_jb with ⟨S_jb, hS_jb⟩
  have hunit_eq : Γ * (Polynomial.aeval W W₀ * S_jb) = MvPolynomial.C (κ : L) := by
    apply mul_left_cancel₀ hF₁_ne
    calc F₁ * (Γ * (Polynomial.aeval W W₀ * S_jb))
        = Γ * Polynomial.aeval W W₀ * (F₁ * S_jb) := by ring
      _ = Γ * Polynomial.aeval W W₀ * jacobianBracket Γ W := by rw [← hS_jb]
      _ = F₁ * MvPolynomial.C (κ : L) := by rw [← hjb_sweep, mul_comm]
  have hu_Γ : IsUnit Γ := by
    have hu_C : IsUnit (MvPolynomial.C (κ : L) : MvPolynomial (Fin 2) L) :=
      IsUnit.map MvPolynomial.C κ.isUnit
    rw [← hunit_eq] at hu_C
    exact isUnit_of_mul_isUnit_left hu_C
  obtain ⟨γ₀, _, hΓ_C⟩ := exists_eq_C_of_isUnit_mvPoly hu_Γ
  have hCa : am (MvPolynomial.C γ₀) = algebraMap L _ γ₀ := by
    rw [IsScalarTower.algebraMap_apply L (MvPolynomial (Fin 2) L), MvPolynomial.algebraMap_eq]
  have hX0_C : (X 0 : MvPolynomial (Fin 2) L) = MvPolynomial.C γ₀ := by
    apply hinj
    have h1 := congrArg φ.symm hφ_Γ
    rw [φ.symm_apply_apply, hΓ_C, hCa, AlgEquiv.commutes, ← hCa] at h1
    exact h1
  have he0 := congrArg (MvPolynomial.aeval ![(0 : L), 0]) hX0_C
  have he1 := congrArg (MvPolynomial.aeval ![(1 : L), 0]) hX0_C
  simp only [MvPolynomial.aeval_X, Matrix.cons_val_zero, MvPolynomial.aeval_C] at he0 he1
  exact zero_ne_one (he0.trans he1.symm)

private theorem pderiv_map_mvPoly_blow {K L : Type*} [CommRing K] [CommRing L] (iKL : K →+* L)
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

private theorem map_aeval_X_poly_blow {K L : Type*} [CommRing K] [CommRing L] (iKL : K →+* L)
    (j : Fin 2) (f : Polynomial K) :
    MvPolynomial.map iKL (Polynomial.aeval (X j : MvPolynomial (Fin 2) K) f) =
      Polynomial.aeval (X j : MvPolynomial (Fin 2) L) (f.map iKL) := by
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂, Polynomial.map_add, map_add]
  | monomial n c =>
    rw [Polynomial.aeval_monomial, Polynomial.map_monomial, Polynomial.aeval_monomial]
    simp [MvPolynomial.algebraMap_eq]

/-- **Unconditional General-Field Exclusion of Arbitrary Pre-Cremona `φ ∈ Cr₂(K)` × Affine Blow-Up
Post-Cremona `Ψ_blow(U, V) = (U, V / U)` Across All Curves and Velocities**. -/
theorem not_isPlanarKellerPair_of_arbitrary_preCremona_affineBlowupPost
    {K : Type*} [Field K] [CharZero K]
    {p q u v : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0)
    (φ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    {F₁ F₂ : MvPolynomial (Fin 2) K}
    (hF₁ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₁ =
      φ (sweepFieldEmbedding hwr hpar hu
        (laurentMonomialCremona K 1 0 (-1) 1 (Or.inl (by ring))
          (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)))))
    (hF₂ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₂ =
      φ (sweepFieldEmbedding hwr hpar hu
        (laurentMonomialCremona K 1 0 (-1) 1 (Or.inl (by ring))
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
            map_add, map_mul, MvPolynomial.map_X, map_aeval_X_poly_blow]; rfl
        · simp only [MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero, sweepT₂,
            map_add, map_mul, MvPolynomial.map_X, map_aeval_X_poly_blow]; rfl
    exact fun z => congrArg (fun ψ => ψ z) heq
  let ΨK := laurentMonomialCremona K 1 0 (-1) 1 (Or.inl (by ring))
  let ΨL := laurentMonomialCremona L 1 0 (-1) 1 (Or.inl (by ring))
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
      rw [pderiv_map_mvPoly_blow, pderiv_map_mvPoly_blow,
        pderiv_map_mvPoly_blow, pderiv_map_mvPoly_blow,
        map_sub, map_mul, map_mul]
    rw [hmap_jb, huK, MvPolynomial.map_C]; rfl
  obtain ⟨d, u₀, v₀, au, bv, hd_ne, hu₀, huL_eq, hvL_eq, hpar₀, hbez⟩ :=
    exists_primitive_velocity hparL huL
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
  exact not_isPlanarKellerPair_of_arbitrary_preCremona_affineBlowupPost_algClosed
    hwrL hpar₀ hu₀ hbez φL' hFL₁ hFL₂ hKL

/-- **Unconditional Full-`Aff₂(K)` Double-Coset Exclusion (`Aut(𝔸²_K) ∘ Ψ_blow ∘ Aff₂(K)`)
Across All Curves, All Velocities, and 100% of `φ ∈ Cr₂(K)`**. -/
theorem not_isPlanarKellerPair_of_arbitrary_preCremona_affineBlowupWithFullAff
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
          ((laurentMonomialCremona K 1 0 (-1) 1 (Or.inl (by ring))).trans
            (cremonaOfPolyAut α_aff)))
          (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)))))
    (hF₂ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₂ =
      φ (sweepFieldEmbedding hwr hpar hu
        (((cremonaOfPolyAut α_post).trans
          ((laurentMonomialCremona K 1 0 (-1) 1 (Or.inl (by ring))).trans
            (cremonaOfPolyAut α_aff)))
          (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1))))) :
    ¬ IsPlanarKellerPair F₁ F₂ :=
  not_isPlanarKellerPair_of_postAut_preAff_conjugate
    (laurentMonomialCremona K 1 0 (-1) 1 (Or.inl (by ring)))
    (fun {_ _ _ _} hwr' hpar' hu' φ' {_ _} h1 h2 =>
      not_isPlanarKellerPair_of_arbitrary_preCremona_affineBlowupPost hwr' hpar' hu' φ' h1 h2)
    hwr hpar hu φ α_post α_aff haff hF₁ hF₂

/-- **Speyer's Canonical Planar Tangent Sweep Exclusion Against 100% of `φ ∈ Cr₂(K)` and
100% of `Aut(𝔸²_K) ∘ Ψ_blow ∘ Aff₂(K)` Across All Non-Collinear Polynomial Curves of Any
Degree**. -/
theorem speyer_canonical_arbitrary_preCremona_affineBlowupWithFullAff_exclusion
    {K : Type*} [Field K] [CharZero K]
    {p q : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hp' : p.derivative ≠ 0)
    (φ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    (α_post α_aff : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K)
    (haff : IsAffinePolyAut α_aff)
    {F₁ F₂ : MvPolynomial (Fin 2) K}
    (hF₁ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₁ =
      φ (sweepFieldEmbedding hwr (mul_comm p.derivative q.derivative) hp'
        (((cremonaOfPolyAut α_post).trans
          ((laurentMonomialCremona K 1 0 (-1) 1 (Or.inl (by norm_num))).trans
            (cremonaOfPolyAut α_aff)))
          (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)))))
    (hF₂ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₂ =
      φ (sweepFieldEmbedding hwr (mul_comm p.derivative q.derivative) hp'
        (((cremonaOfPolyAut α_post).trans
          ((laurentMonomialCremona K 1 0 (-1) 1 (Or.inl (by norm_num))).trans
            (cremonaOfPolyAut α_aff)))
          (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1))))) :
    ¬ IsPlanarKellerPair F₁ F₂ :=
  not_isPlanarKellerPair_of_arbitrary_preCremona_affineBlowupWithFullAff
    hwr (mul_comm p.derivative q.derivative) hp' φ α_post α_aff haff hF₁ hF₂

end

end TruthMines.PlanarJacobianCremona
