import TruthMines.PlanarJacobianCremona.AllMultiplicityProjectiveFiberWithAut

/-!
# Reduced-Eliminant `Q_γ` Pullback Identity, Unit-`Q_γ` Criterion, and All-Multiplicity Linear-Velocity & Bidirectional Exclusions

Building on `FiberAffineEliminantQuotient.lean`, `AllMultiplicityProjectiveFiberExclusion.lean`,
and `AllMultiplicityProjectiveFiberWithAut.lean`, this module establishes:

1. **`reducedEliminant_Qgamma_pullback_eq`**: for **every** pair `(φ, Ψ) ∈ Cr₂(L) × Cr₂(L)`, the
   Wronskian-free reduced derivative factor `Q_γ` (`Q₂ = B_{W₀}(G₀, W₁) · Q_γ`) satisfies the exact
   rational pullback law
   `φ⁻¹(Q_γ · G₀^(deg W₀ - (m_uv - 1))) = - γ · φ⁻¹(M(F₁, F₂))`.
2. **`not_isUnit_Qgamma_mul_G0_pow_of_projectiveFiber`** and **`numJac_projectiveFiber_eq`**:
   for every projective-fiber post-Cremona `Ψ_m(U, V) = (1/U, V / U^m)` (`m ≥ 1`), the product
   `Q_γ · G₀^(deg W₀ - (m_uv - 1))` is never a unit in `L[x, y]`, and
   `numJac (X 0 ^ m) (X 0 ^ (m - 1)) (X 1) = - X 0 ^ (2 * m - 2)` (`m ≥ 2`).
3. **`isUnit_Qgamma_of_natDegree_u0_eq_max`**: whenever `deg u₀ = max(deg u₀, deg v₀)` (`m ≥ 2`),
   `Q_γ` is a unit in `L[x, y]`, forcing `deg W₀ > m_uv - 1` and `¬ IsUnit G₀`.
4. **`not_isPlanarKellerPair_of_arbitrary_preCremona_allMultiplicityProjectiveFiber_deg_v0_zero_algClosed`**
   and **`not_isPlanarKellerPair_of_arbitrary_preCremona_allMultiplicityProjectiveFiber_linearVelocity_algClosed`**:
   unconditional exclusion of **all multiplicities `m ≥ 2`** across **100% of `φ ∈ Cr₂(L)`**
   whenever `deg v₀ = 0` (`v ∣ u`) or `max(deg u₀, deg v₀) ≤ 1` (linear primitive velocity,
   invariant under the full 2D affine group `Aff₂(L)`).
-/

namespace TruthMines.PlanarJacobianCremona

open MvPolynomial
open TruthMines.JacobianConjecture

noncomputable section

private theorem symm_aeval_apply_X1 {L : Type*} [Field L]
    (φ : FractionRing (MvPolynomial (Fin 2) L) ≃ₐ[L] FractionRing (MvPolynomial (Fin 2) L))
    (f : Polynomial L) :
    φ.symm (Polynomial.aeval
        (φ (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 1))) f) =
      algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
        (Polynomial.aeval (X 1 : MvPolynomial (Fin 2) L) f) := by
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
  | monomial n c =>
    simp only [Polynomial.aeval_monomial, map_mul, map_pow, φ.symm_apply_apply]
    congr 1
    rw [AlgEquiv.commutes, MvPolynomial.algebraMap_eq,
      IsScalarTower.algebraMap_apply L (MvPolynomial (Fin 2) L), MvPolynomial.algebraMap_eq]

/-- **Universal Reduced-Eliminant `Q_γ` Pullback Identity Across `Cr₂(L) × Cr₂(L)`**:
For every two-sided Cremona pair `(φ, Ψ)` with `Q₂ = B_{W₀}(G₀, W₁) · Q_γ` and
`φ(w) = W₁ / G₀`, cancelling `φ⁻¹(B_{W₀}) = φ⁻¹(G₀)^(deg W₀) · W₀(w)` from `φ⁻¹(Q₂)` yields
`φ⁻¹(Q_γ · G₀^(deg W₀ - (m_uv - 1))) = - γ · φ⁻¹(M(F₁, F₂))`. -/
theorem reducedEliminant_Qgamma_pullback_eq
    {L : Type*} [Field L]
    (φ : FractionRing (MvPolynomial (Fin 2) L) ≃ₐ[L] FractionRing (MvPolynomial (Fin 2) L))
    {W₀ : Polynomial L} (hW₀_ne : W₀ ≠ 0)
    {m_uv : ℕ} (hm_W : m_uv - 1 ≤ W₀.natDegree)
    {G₀ W₁ Q₂ Q_γ M_F : MvPolynomial (Fin 2) L} (hG₀ : G₀ ≠ 0)
    (hφ_w : φ (algebraMap (MvPolynomial (Fin 2) L)
        (FractionRing (MvPolynomial (Fin 2) L)) (X 1)) =
      algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) W₁ /
        algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) G₀)
    (hQ₂_W : Q₂ = bivHomog W₀.natDegree W₀ G₀ W₁ * Q_γ)
    (hQ₂_pull :
      φ.symm (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) Q₂) =
        - φ.symm (algebraMap (MvPolynomial (Fin 2) L)
            (FractionRing (MvPolynomial (Fin 2) L)) G₀) ^ (m_uv - 1) *
          φ.symm (algebraMap (MvPolynomial (Fin 2) L)
            (FractionRing (MvPolynomial (Fin 2) L)) M_F) *
          algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
            (X 0 * Polynomial.aeval (X 1 : MvPolynomial (Fin 2) L) W₀)) :
    let am := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
    φ.symm (am (Q_γ * G₀ ^ (W₀.natDegree - (m_uv - 1)))) =
      - am (X 0) * φ.symm (am M_F) := by
  intro am
  have hinj : Function.Injective am := IsFractionRing.injective _ _
  have hG₀_sym : φ.symm (am G₀) ≠ 0 := fun h0 =>
    hG₀ (hinj ((φ.symm.injective (h0.trans (map_zero φ.symm).symm)).trans (map_zero am).symm))
  have hW₀_X1_ne : Polynomial.aeval (X 1 : MvPolynomial (Fin 2) L) W₀ ≠ 0 := fun h0 =>
    hW₀_ne (aeval_X_one_injective (h0.trans (map_zero _).symm))
  have hW₀_am_ne : am (Polynomial.aeval (X 1 : MvPolynomial (Fin 2) L) W₀) ≠ 0 := fun h0 =>
    hW₀_X1_ne (hinj (h0.trans (map_zero am).symm))
  have hBW₀_eval := bivHomog_frac_eval W₀.natDegree W₀ (le_refl _) hG₀ W₁
  dsimp only at hBW₀_eval
  rw [← hφ_w] at hBW₀_eval
  have hBW₀_sym := congrArg φ.symm hBW₀_eval
  rw [map_mul, map_pow, symm_aeval_apply_X1] at hBW₀_sym
  have hsplit : W₀.natDegree = (m_uv - 1) + (W₀.natDegree - (m_uv - 1)) := by omega
  have hQ₂_sym : φ.symm (am Q₂) =
      (φ.symm (am G₀) ^ (m_uv - 1) * am (Polynomial.aeval (X 1 : MvPolynomial (Fin 2) L) W₀)) *
        φ.symm (am (Q_γ * G₀ ^ (W₀.natDegree - (m_uv - 1)))) := by
    dsimp [am] at hBW₀_sym ⊢
    rw [hQ₂_W, map_mul, map_mul, hBW₀_sym]
    nth_rw 1 [hsplit]
    rw [pow_add, map_mul, map_mul, map_pow, map_pow]
    ring
  have hQ₂_rhs : φ.symm (am Q₂) =
      (φ.symm (am G₀) ^ (m_uv - 1) * am (Polynomial.aeval (X 1 : MvPolynomial (Fin 2) L) W₀)) *
        (- am (X 0) * φ.symm (am M_F)) := by
    rw [hQ₂_pull, map_mul]
    ring
  exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero (m_uv - 1) hG₀_sym) hW₀_am_ne)
    (hQ₂_sym.symm.trans hQ₂_rhs)

/-- Explicit inverse Jacobian numerator of the projective-fiber post-Cremona
`Ψ_m(U, V) = (1/U, V / U^m)` (`M = u₁^m, R₁ = u₁^(m - 1), R₂ = u₂`, `m ≥ 2`):
`numJac (X 0 ^ m) (X 0 ^ (m - 1)) (X 1) = - X 0 ^ (2 * m - 2)`. -/
theorem numJac_projectiveFiber_eq {L : Type*} [Field L] (m : ℕ) (hm : 2 ≤ m) :
    numJac ((X 0 : MvPolynomial (Fin 2) L) ^ m) ((X 0) ^ (m - 1)) (X 1) =
      - (X 0) ^ (2 * m - 2) := by
  have hX0_ne : (X 0 : MvPolynomial (Fin 2) L) ≠ 0 := MvPolynomial.X_ne_zero 0
  apply mul_left_cancel₀ (pow_ne_zero m hX0_ne)
  rw [numJac_eq_det]
  simp only [pderiv_pow_mvPoly, pderiv_X, Pi.single_apply]
  simp only [show ¬ ((0 : Fin 2) = 1) by decide,
    show ¬ ((1 : Fin 2) = 0) by decide,
    ↓reduceIte, mul_one, mul_zero, sub_zero, zero_mul]
  let Z : MvPolynomial (Fin 2) L := (X 0) ^ (m - 2)
  have hZm : (X 0 : MvPolynomial (Fin 2) L) ^ m = Z * (X 0) ^ 2 := by
    dsimp [Z]; rw [← pow_add]; congr 1; omega
  have hZm1 : (X 0 : MvPolynomial (Fin 2) L) ^ (m - 1) = Z * X 0 := by
    dsimp [Z]; rw [← pow_succ]; congr 1; omega
  have hZ2m : (X 0 : MvPolynomial (Fin 2) L) ^ (2 * m - 2) = Z ^ 2 * (X 0) ^ 2 := by
    dsimp [Z]; rw [← pow_mul, ← pow_add]; congr 1; omega
  have hZm11 : (X 0 : MvPolynomial (Fin 2) L) ^ (m - 1 - 1) = Z := rfl
  have hm_cast : ((m - 1 : ℕ) : MvPolynomial (Fin 2) L) = (m : MvPolynomial (Fin 2) L) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  rw [hZm11, hZm1, hZm, hZ2m, hm_cast]
  ring

private theorem aeval_const_X_aeval_X1 {L : Type*} [Field L] (c : Polynomial L)
    (f : Polynomial L) :
    MvPolynomial.aeval ![c, (Polynomial.X : Polynomial L)]
      (Polynomial.aeval (X 1 : MvPolynomial (Fin 2) L) f) = f := by
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
  | monomial n a =>
    simp [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq, Polynomial.C_mul_X_pow_eq_monomial]

/-- **Non-Unitness of `Q_γ · G₀^(deg W₀ - (m_uv - 1))` for Projective-Fiber Post-Cremona `Ψ_m`**:
For every `m ≥ 1`, `Q_γ · G₀^(deg W₀ - (m_uv - 1))` is **never** a unit in `L[x, y]`; if it were
constant `C c₀` (`c₀ ≠ 0`), pulling back via `φ⁻¹` would yield `C c₀ · (p(w) + γ u₀(w))^m = - γ`,
whose `γ = 0` specialization forces `p(w) = 0` and vanishes the curve Wronskian. -/
theorem not_isUnit_Qgamma_mul_G0_pow_of_projectiveFiber
    {L : Type*} [Field L] [CharZero L]
    {p q u₀ v₀ : Polynomial L}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v₀ = q.derivative * u₀) (hu₀ : u₀ ≠ 0)
    (m k : ℕ)
    (φ : FractionRing (MvPolynomial (Fin 2) L) ≃ₐ[L] FractionRing (MvPolynomial (Fin 2) L))
    {F₁ Q_γ G₀ : MvPolynomial (Fin 2) L}
    (hF₁ : algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) F₁ =
      φ (sweepFieldEmbedding hwr hpar hu₀
        (laurentMonomialCremona L (-1) 0 (-(m : ℤ)) 1 (Or.inr (by ring))
          (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 0)))))
    (hpull :
      let am := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
      φ.symm (am (Q_γ * G₀ ^ k)) = - am (X 0) * φ.symm (am (F₁ ^ m))) :
    ¬ IsUnit (Q_γ * G₀ ^ k) := by
  intro hu_prod
  let am := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
  have hinj : Function.Injective am := IsFractionRing.injective _ _
  let ev₀ : MvPolynomial (Fin 2) L →ₐ[L] Polynomial L :=
    MvPolynomial.aeval ![(0 : Polynomial L), Polynomial.X]
  let ev₁ : MvPolynomial (Fin 2) L →ₐ[L] Polynomial L :=
    MvPolynomial.aeval ![(1 : Polynomial L), Polynomial.X]
  have hev₀_T₁ : ev₀ (sweepT₁ p u₀) = p := by
    dsimp [ev₀, sweepT₁]
    simp [aeval_const_X_aeval_X1]
  have hev₁_T₁ : ev₁ (sweepT₁ p u₀) = p + u₀ := by
    dsimp [ev₁, sweepT₁]
    simp [aeval_const_X_aeval_X1]
  have hT₁_ne : sweepT₁ p u₀ ≠ 0 := by
    intro h0
    have hp0 : p = 0 := by rw [← hev₀_T₁, h0, map_zero]
    have hpu0 : p + u₀ = 0 := by rw [← hev₁_T₁, h0, map_zero]
    rw [hp0, zero_add] at hpu0
    exact hu₀ hpu0
  have hT₁_am_ne : am (sweepT₁ p u₀) ≠ 0 := fun h0 =>
    hT₁_ne (hinj (h0.trans (map_zero am).symm))
  have hF₁_sym : φ.symm (am F₁) = (am (sweepT₁ p u₀))⁻¹ := by
    have h1 := congrArg φ.symm hF₁
    rw [φ.symm_apply_apply] at h1
    dsimp [am] at h1 ⊢
    rw [h1, laurentMonomialCremona_X_zero, zpow_neg_one, zpow_zero, mul_one,
      map_inv₀, sweepFieldEmbedding_algebraMap]
    simp
  have hFm_sym : φ.symm (am (F₁ ^ m)) = (am ((sweepT₁ p u₀) ^ m))⁻¹ := by
    rw [map_pow, map_pow, hF₁_sym, inv_pow, map_pow]
  obtain ⟨c₀, hc₀_ne, hprod_C⟩ := exists_eq_C_of_isUnit_mvPoly hu_prod
  have hpull' : φ.symm (am (Q_γ * G₀ ^ k)) = - am (X 0) * φ.symm (am (F₁ ^ m)) := hpull
  have hC_sym : φ.symm (am (MvPolynomial.C c₀)) = am (MvPolynomial.C c₀) := by
    have hCa : am (MvPolynomial.C c₀) = algebraMap L _ c₀ := by
      rw [IsScalarTower.algebraMap_apply L (MvPolynomial (Fin 2) L), MvPolynomial.algebraMap_eq]
    rw [hCa, AlgEquiv.commutes]
  rw [hprod_C, hC_sym, hFm_sym] at hpull'
  have hT₁m_am_ne : am ((sweepT₁ p u₀) ^ m) ≠ 0 := by
    rw [map_pow]; exact pow_ne_zero m hT₁_am_ne
  have hcleared_am :
      am (MvPolynomial.C c₀ * (sweepT₁ p u₀) ^ m) = am (- X 0) := by
    rw [map_mul, map_neg, hpull', mul_assoc, inv_mul_cancel₀ hT₁m_am_ne, mul_one]
  have hcleared : MvPolynomial.C c₀ * (sweepT₁ p u₀) ^ m = - X 0 := hinj hcleared_am
  have hev₀_eq := congrArg ev₀ hcleared
  have hev₀_C : ev₀ (MvPolynomial.C c₀) = Polynomial.C c₀ := by
    dsimp [ev₀]; rw [MvPolynomial.aeval_C, Polynomial.algebraMap_eq]
  have hev₀_X0 : ev₀ (X 0) = 0 := by dsimp [ev₀]; simp
  rw [map_mul, map_pow, hev₀_C, hev₀_T₁, map_neg, hev₀_X0, neg_zero] at hev₀_eq
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp only [pow_zero, mul_one] at hev₀_eq
    exact hc₀_ne (Polynomial.C_eq_zero.mp hev₀_eq)
  · have hpm0 : p ^ m = 0 :=
      (mul_eq_zero.mp hev₀_eq).resolve_left (Polynomial.C_ne_zero.mpr hc₀_ne)
    have hp0 : p = 0 := eq_zero_of_pow_eq_zero hpm0
    apply hwr
    rw [hp0, Polynomial.derivative_zero, Polynomial.derivative_zero, zero_mul, mul_zero]

/-- **Unit-`Q_γ` Criterion When `deg u₀ = max(deg u₀, deg v₀)`**:
Whenever `m ≥ 2` and `u₀.natDegree = max u₀.natDegree v₀.natDegree`, the Wronskian-free reduced
derivative factor `Q_γ` (`Q₂ = B_{W₀} · Q_γ`) has no irreducible factors and is therefore a unit in
`L[x, y]`. -/
theorem isUnit_Qgamma_of_natDegree_u0_eq_max
    {L : Type*} [Field L]
    {u₀ : Polynomial L} (hu₀ : u₀ ≠ 0)
    {m d m_uv k₀ : ℕ} (hm : 2 ≤ m)
    (hu₀_max : u₀.natDegree = m_uv)
    {F₁ F₂ G₀ W₁ G₂ Q_γ B_g B_v B_p : MvPolynomial (Fin 2) L}
    (hsqF₁ : Squarefree F₁) (hrel_F₁F₂ : IsRelPrime F₁ F₂)
    (hrel_GW : IsRelPrime G₀ W₁)
    (hrel_uv : IsRelPrime (bivHomog m_uv u₀ G₀ W₁) B_v)
    (hBu_ne : bivHomog m_uv u₀ G₀ W₁ ≠ 0)
    (hQγ_ne : Q_γ ≠ 0) (hG₂_ne : G₂ ≠ 0)
    (hF₁m_G₂ : F₁ ^ m = G₀ ^ (d - m_uv) * G₂)
    (hstar1 : G₂ * B_g = F₁ ^ (m - 1) * B_v - F₂ * bivHomog m_uv u₀ G₀ W₁)
    (hBu_Qγ : bivHomog m_uv u₀ G₀ W₁ * Q_γ = G₂ * B_p - G₀ ^ k₀ * F₁ ^ (m - 1))
    (hQγ_dvd_Bu : Q_γ ∣ bivHomog m_uv u₀ G₀ W₁)
    (hQγ_dvd_GF : Q_γ ∣ G₀ * (- F₁ ^ (2 * m - 2))) :
    IsUnit Q_γ := by
  by_contra hnu
  obtain ⟨σ, hσ, hσ_Qγ⟩ := WfDvdMonoid.exists_irreducible_factor hnu hQγ_ne
  have hσ_Bu : σ ∣ bivHomog m_uv u₀ G₀ W₁ := dvd_trans hσ_Qγ hQγ_dvd_Bu
  have hrel_G_Bu : IsRelPrime G₀ (bivHomog m_uv u₀ G₀ W₁) :=
    isRelPrime_bivHomog_of_coeff_ne_zero
      (by rw [← hu₀_max]; exact Polynomial.leadingCoeff_ne_zero.mpr hu₀) hrel_GW
  have hnσG : ¬ (σ ∣ G₀) := fun hσG => hσ.not_isUnit (hrel_G_Bu hσG hσ_Bu)
  have hσ_GF : σ ∣ G₀ * (- F₁ ^ (2 * m - 2)) := dvd_trans hσ_Qγ hQγ_dvd_GF
  have hσ_negF : σ ∣ - F₁ ^ (2 * m - 2) := (hσ.prime.dvd_or_dvd hσ_GF).resolve_left hnσG
  have hσ_Fpow : σ ∣ F₁ ^ (2 * m - 2) := by
    rcases hσ_negF with ⟨W, hW⟩
    exact ⟨-W, by linear_combination -hW⟩
  have hσ_F₁ : σ ∣ F₁ := hσ.prime.dvd_of_dvd_pow hσ_Fpow
  rcases hσ_F₁ with ⟨S₁, hF₁_eq⟩
  have hnσS₁ : ¬ (σ ∣ S₁) := by
    intro ⟨S₁', hS⟩
    refine hσ.not_isUnit (hsqF₁ σ ⟨S₁', ?_⟩)
    rw [hF₁_eq, hS]; ring
  obtain ⟨b, G₂', hG₂_eq, hnσG₂'⟩ := exists_pow_mul_not_dvd_mvPoly hσ hG₂_ne
  have hb_eq : b = m := by
    have h1 : σ ^ m * S₁ ^ m = σ ^ b * (G₀ ^ (d - m_uv) * G₂') := by
      calc σ ^ m * S₁ ^ m = (σ * S₁) ^ m := (mul_pow σ S₁ m).symm
        _ = F₁ ^ m := by rw [← hF₁_eq]
        _ = G₀ ^ (d - m_uv) * (σ ^ b * G₂') := by rw [hF₁m_G₂, hG₂_eq]
        _ = σ ^ b * (G₀ ^ (d - m_uv) * G₂') := by ring
    exact (pow_mul_not_dvd_unique_mvPoly hσ
      (fun h => hnσS₁ (hσ.prime.dvd_of_dvd_pow h))
      (fun hd => (hσ.prime.dvd_or_dvd hd).elim
        (fun h => hnσG (hσ.prime.dvd_of_dvd_pow h)) hnσG₂') h1).symm
  rw [hb_eq] at hG₂_eq
  obtain ⟨c, U', hBu_eq, hnσU'⟩ := exists_pow_mul_not_dvd_mvPoly hσ hBu_ne
  have hnσBv : ¬ (σ ∣ B_v) := fun hσBv => hσ.not_isUnit (hrel_uv hσ_Bu hσBv)
  have hnσF₂ : ¬ (σ ∣ F₂) := fun hσF₂ => hσ.not_isUnit (hrel_F₁F₂ ⟨S₁, hF₁_eq⟩ hσF₂)
  have hm_split : m = (m - 1) + 1 := by omega
  have hG₂_split : G₂ = σ ^ (m - 1) * (σ * G₂') := by
    rw [hG₂_eq]; nth_rw 1 [hm_split]; rw [pow_succ]; ring
  have hc_eq : c = m - 1 := by
    have hF₂Bu : σ ^ c * (F₂ * U') = σ ^ (m - 1) * (S₁ ^ (m - 1) * B_v - σ * (G₂' * B_g)) := by
      have hsub : F₂ * bivHomog m_uv u₀ G₀ W₁ = F₁ ^ (m - 1) * B_v - G₂ * B_g := by
        linear_combination hstar1
      calc σ ^ c * (F₂ * U') = F₂ * (σ ^ c * U') := by ring
        _ = F₂ * bivHomog m_uv u₀ G₀ W₁ := by rw [← hBu_eq]
        _ = (σ * S₁) ^ (m - 1) * B_v - (σ ^ (m - 1) * (σ * G₂')) * B_g := by
              rw [hsub, hF₁_eq, hG₂_split]
        _ = σ ^ (m - 1) * (S₁ ^ (m - 1) * B_v - σ * (G₂' * B_g)) := by
              rw [mul_pow]; ring
    have hn_lhs : ¬ (σ ∣ F₂ * U') :=
      fun hd => (hσ.prime.dvd_or_dvd hd).elim hnσF₂ hnσU'
    have hn_rhs : ¬ (σ ∣ S₁ ^ (m - 1) * B_v - σ * (G₂' * B_g)) := by
      intro hd
      have hdiv_prod : σ ∣ S₁ ^ (m - 1) * B_v := by
        have hadd : S₁ ^ (m - 1) * B_v =
            (S₁ ^ (m - 1) * B_v - σ * (G₂' * B_g)) + σ * (G₂' * B_g) := by ring
        rw [hadd]
        exact dvd_add hd (dvd_mul_right σ _)
      exact (hσ.prime.dvd_or_dvd hdiv_prod).elim
        (fun h => hnσS₁ (hσ.prime.dvd_of_dvd_pow h)) hnσBv
    exact pow_mul_not_dvd_unique_mvPoly hσ hn_lhs hn_rhs hF₂Bu
  rw [hc_eq] at hBu_eq
  have hQγ_rel : U' * Q_γ = σ * (G₂' * B_p) - G₀ ^ k₀ * S₁ ^ (m - 1) := by
    apply mul_left_cancel₀ (pow_ne_zero (m - 1) hσ.ne_zero)
    have h1 := hBu_Qγ
    rw [hBu_eq, hG₂_split, hF₁_eq, mul_pow] at h1
    linear_combination h1
  have hσ_GS : σ ∣ G₀ ^ k₀ * S₁ ^ (m - 1) := by
    have hsub : G₀ ^ k₀ * S₁ ^ (m - 1) = σ * (G₂' * B_p) - U' * Q_γ := by
      linear_combination hQγ_rel
    rw [hsub]
    exact dvd_sub (dvd_mul_right σ _) (dvd_mul_of_dvd_right hσ_Qγ U')
  exact (hσ.prime.dvd_or_dvd hσ_GS).elim
    (fun h => hnσG (hσ.prime.dvd_of_dvd_pow h))
    (fun h => hnσS₁ (hσ.prime.dvd_of_dvd_pow h))

/-- **All-Multiplicity Exclusion When `deg u₀ = max(deg u₀, deg v₀)` and
`deg W₀ = max(deg u₀, deg v₀) - 1`**:
Under these hypotheses (`m ≥ 2`), `Q_γ` is a unit while `deg W₀ - (m_uv - 1) = 0`, contradicting
`not_isUnit_Qgamma_mul_G0_pow_of_projectiveFiber`. -/
theorem not_isPlanarKellerPair_of_arbitrary_preCremona_allMultiplicityProjectiveFiber_u0_max_W0_min_algClosed
    {L : Type*} [Field L] [CharZero L] [IsAlgClosed L]
    {p q u₀ v₀ au bv : Polynomial L}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v₀ = q.derivative * u₀) (hu₀ : u₀ ≠ 0)
    (hbez : au * u₀ + bv * v₀ = 1)
    (m : ℕ) (hm : 2 ≤ m)
    (hu₀_max : u₀.natDegree = max u₀.natDegree v₀.natDegree)
    (hW₀_min : (u₀ * v₀.derivative - v₀ * u₀.derivative).natDegree =
      max u₀.natDegree v₀.natDegree - 1)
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
  have hrel_F₁F₂ : IsRelPrime F₁ F₂ := isRelPrime_of_isPlanarKellerPair hK
  obtain ⟨W₁, G₀, hG₀, hrel_GW_symm, hφ_w⟩ := exists_relPrime_div_rep (φ (am (X 1)))
  have hrel_GW : IsRelPrime G₀ W₁ := hrel_GW_symm.symm
  obtain ⟨G₂, Q₂, Q_γ, ⟨hMF_G₂, hG₂_ne⟩, ⟨hstar1, hrel_uv⟩, _,
      hQ₂_pull, hdual_bal, ⟨hQ₂_dvd_GJ, ⟨hQ₂_W, hQγ_ne, _, _⟩, ⟨hBu_Qγ, _⟩⟩⟩ :=
    universal_reduced_sweepEliminant_cramer_bezout hwr hpar hu₀ hbez φ Ψm
      hM hΨ_inv0 hΨ_inv1 hF₁ hF₂ hK hG₀ hrel_GW hφ_w
  let d := (v₀ * p - u₀ * q).natDegree
  let m_uv := max u₀.natDegree v₀.natDegree
  let W₀ := u₀ * v₀.derivative - v₀ * u₀.derivative
  have hW₀_ne : W₀ ≠ 0 := velocity_wronskian_ne_zero hwr hpar hu₀
  have hMF_eq : MvPolynomial.aeval ![F₁, F₂] M = F₁ ^ m := by dsimp [M]; simp
  have hR₁F_eq : MvPolynomial.aeval ![F₁, F₂] R₁ = F₁ ^ (m - 1) := by dsimp [R₁]; simp
  have hR₂F_eq : MvPolynomial.aeval ![F₁, F₂] R₂ = F₂ := by dsimp [R₂]; simp
  have hF₁m_G₂ : F₁ ^ m = G₀ ^ (d - m_uv) * G₂ := by rw [← hMF_eq]; exact hMF_G₂
  have hBu_ne : bivHomog m_uv u₀ G₀ W₁ ≠ 0 := by
    intro h0
    have hfrac := bivHomog_frac_eval m_uv u₀ (le_of_eq hu₀_max) hG₀ W₁
    dsimp only at hfrac
    rw [h0, map_zero, ← hφ_w] at hfrac
    have hG₀F : am G₀ ≠ 0 := fun h => hG₀ (hinj (h.trans (map_zero am).symm))
    have haev0 : Polynomial.aeval (φ (am (X 1))) u₀ = 0 :=
      (mul_eq_zero.mp hfrac.symm).resolve_left (pow_ne_zero m_uv hG₀F)
    have hsym := congrArg φ.symm haev0
    rw [map_zero, symm_aeval_apply_X1] at hsym
    exact hu₀ (aeval_X_one_injective ((hinj (hsym.trans (map_zero am).symm)).trans (map_zero _).symm))
  rcases hK with ⟨κ, hκ⟩
  have hK' : IsPlanarKellerPair F₁ F₂ := ⟨κ, hκ⟩
  let κ_inv : L := ↑κ⁻¹
  have hC_cancel : (MvPolynomial.C κ_inv : MvPolynomial (Fin 2) L) * jacobianBracket F₁ F₂ = 1 := by
    rw [hκ, ← MvPolynomial.C_mul]
    change (MvPolynomial.C ((↑κ⁻¹ : L) * (↑κ : L)) : MvPolynomial (Fin 2) L) = 1
    rw [Units.inv_mul, map_one]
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
  obtain ⟨_, _, _, hQ₂_dvd_Bu, _⟩ :=
    fiberAffineDeJonquieres_reducedEliminant_quotient_law hwr hpar hu₀
      (pow_ne_zero m (Polynomial.X_ne_zero : (Polynomial.X : Polynomial L) ≠ 0))
      hK' hG₀ hG₂_ne hMF_poly hQ₂_W κ_inv hbal1_poly
  simp only [map_one, one_mul] at hQ₂_dvd_Bu
  have hQγ_dvd_Q₂ : Q_γ ∣ Q₂ := ⟨bivHomog W₀.natDegree W₀ G₀ W₁, by rw [hQ₂_W]; ring⟩
  have hQγ_dvd_Bu : Q_γ ∣ bivHomog m_uv u₀ G₀ W₁ := dvd_trans hQγ_dvd_Q₂ hQ₂_dvd_Bu
  have hQγ_dvd_GF : Q_γ ∣ G₀ * (- F₁ ^ (2 * m - 2)) := by
    have hJ : MvPolynomial.aeval ![F₁, F₂] (numJac M R₁ R₂) = - F₁ ^ (2 * m - 2) := by
      dsimp [M, R₁, R₂]
      rw [numJac_projectiveFiber_eq m hm, map_neg, map_pow, MvPolynomial.aeval_X,
        Matrix.cons_val_zero]
    have hdvd : Q₂ ∣ G₀ * MvPolynomial.aeval ![F₁, F₂] (numJac M R₁ R₂) := hQ₂_dvd_GJ
    rw [hJ] at hdvd
    exact dvd_trans hQγ_dvd_Q₂ hdvd
  have hstar1' : G₂ * bivHomog d (v₀ * p - u₀ * q) G₀ W₁ =
      F₁ ^ (m - 1) * bivHomog m_uv v₀ G₀ W₁ - F₂ * bivHomog m_uv u₀ G₀ W₁ := by
    have h := hstar1
    rw [hR₁F_eq, hR₂F_eq] at h
    exact h
  have hBu_Qγ' : bivHomog m_uv u₀ G₀ W₁ * Q_γ =
      G₂ * bivHomog (d - 1 + m_uv - W₀.natDegree) p G₀ W₁ -
        G₀ ^ (2 * m_uv - 1 - W₀.natDegree) * F₁ ^ (m - 1) := by
    have h := hBu_Qγ
    rw [hR₁F_eq] at h
    exact h
  have hu_Qγ : IsUnit Q_γ :=
    isUnit_Qgamma_of_natDegree_u0_eq_max hu₀ hm hu₀_max hsqF₁ hrel_F₁F₂ hrel_GW hrel_uv
      hBu_ne hQγ_ne hG₂_ne hF₁m_G₂ hstar1' hBu_Qγ' hQγ_dvd_Bu hQγ_dvd_GF
  have hpull := reducedEliminant_Qgamma_pullback_eq φ hW₀_ne (le_of_eq hW₀_min.symm)
    hG₀ hφ_w hQ₂_W hQ₂_pull
  dsimp only at hpull
  have hk0 : W₀.natDegree - (m_uv - 1) = 0 := by dsimp [W₀, m_uv]; omega
  rw [hk0, hMF_eq] at hpull
  have hu_prod : IsUnit (Q_γ * G₀ ^ 0) := by simpa only [pow_zero, mul_one] using hu_Qγ
  exact not_isUnit_Qgamma_mul_G0_pow_of_projectiveFiber hwr hpar hu₀ m 0 φ hF₁ hpull hu_prod

/-- **All-Multiplicity Exclusion of Swapped-Divisibility Sweeps (`deg v₀ = 0`, `m ≥ 2`) Over `L`**:
Excludes **100% of `φ ∈ Cr₂(L)`** against `Ψ_m(U, V) = (1/U, V / U^m)` for **all `m ≥ 2`**
whenever `v₀.natDegree = 0`. -/
theorem not_isPlanarKellerPair_of_arbitrary_preCremona_allMultiplicityProjectiveFiber_deg_v0_zero_algClosed
    {L : Type*} [Field L] [CharZero L] [IsAlgClosed L]
    {p q u₀ v₀ au bv : Polynomial L}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v₀ = q.derivative * u₀) (hu₀ : u₀ ≠ 0)
    (hbez : au * u₀ + bv * v₀ = 1)
    (m : ℕ) (hm : 2 ≤ m) (hv₀_deg0 : v₀.natDegree = 0)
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
  have hu₀_max : u₀.natDegree = max u₀.natDegree v₀.natDegree := by
    rw [hv₀_deg0, Nat.max_zero]
  have hW₀_ne : u₀ * v₀.derivative - v₀ * u₀.derivative ≠ 0 :=
    velocity_wronskian_ne_zero hwr hpar hu₀
  let c_v : L := v₀.coeff 0
  have hv₀_C : v₀ = Polynomial.C c_v := Polynomial.eq_C_of_natDegree_eq_zero hv₀_deg0
  have hW₀_eq : u₀ * v₀.derivative - v₀ * u₀.derivative =
      Polynomial.C (- c_v) * u₀.derivative := by
    rw [hv₀_C, Polynomial.derivative_C, mul_zero, zero_sub, map_neg, neg_mul]
  have hc_ne : - c_v ≠ 0 := fun h0 =>
    hW₀_ne (by rw [hW₀_eq, h0, map_zero, zero_mul])
  have hu₀'_ne : u₀.derivative ≠ 0 := fun h0 =>
    hW₀_ne (by rw [hW₀_eq, h0, mul_zero])
  obtain ⟨_, hu₀'_deg, _⟩ := natDegree_and_leadingCoeff_derivative_of_ne_zero hu₀'_ne
  have hW₀_min : (u₀ * v₀.derivative - v₀ * u₀.derivative).natDegree =
      max u₀.natDegree v₀.natDegree - 1 := by
    rw [hW₀_eq, Polynomial.natDegree_C_mul hc_ne, hu₀'_deg, ← hu₀_max]
  exact not_isPlanarKellerPair_of_arbitrary_preCremona_allMultiplicityProjectiveFiber_u0_max_W0_min_algClosed
    hwr hpar hu₀ hbez m hm hu₀_max hW₀_min φ hF₁ hF₂

/-- **All-Multiplicity Exclusion of Linear-Velocity Sweeps (`deg u₀ ≤ 1, deg v₀ ≤ 1`, `m ≥ 2`)**:
Excludes **100% of `φ ∈ Cr₂(L)`** against `Ψ_m(U, V) = (1/U, V / U^m)` for **all `m ≥ 2`**
whenever `u₀.natDegree ≤ 1` and `v₀.natDegree ≤ 1` (covering all generalized cuspidal curves
`(w^r, w^(r+1))` and invariant under the entire full 2D affine group `Aff₂(L)`). -/
theorem not_isPlanarKellerPair_of_arbitrary_preCremona_allMultiplicityProjectiveFiber_linearVelocity_algClosed
    {L : Type*} [Field L] [CharZero L] [IsAlgClosed L]
    {p q u₀ v₀ au bv : Polynomial L}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v₀ = q.derivative * u₀) (hu₀ : u₀ ≠ 0)
    (hbez : au * u₀ + bv * v₀ = 1)
    (m : ℕ) (hm : 2 ≤ m)
    (hu₀_le1 : u₀.natDegree ≤ 1) (hv₀_le1 : v₀.natDegree ≤ 1)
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
  by_cases hu₀_deg0 : u₀.natDegree = 0
  · exact not_isPlanarKellerPair_of_arbitrary_preCremona_allMultiplicityProjectiveFiberPost_algClosed
      hwr hpar hu₀ hbez m hm hu₀_deg0 φ hF₁ hF₂
  have hu₀_deg1 : u₀.natDegree = 1 := by omega
  have hmax1 : max u₀.natDegree v₀.natDegree = 1 := by omega
  have hu₀_max : u₀.natDegree = max u₀.natDegree v₀.natDegree := by omega
  have hu₀'' : u₀.derivative.derivative = 0 := by
    have hle := Polynomial.natDegree_derivative_le u₀
    have hd0 : u₀.derivative.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, Polynomial.derivative_C]
  have hv₀'' : v₀.derivative.derivative = 0 := by
    have hle := Polynomial.natDegree_derivative_le v₀
    have hd0 : v₀.derivative.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, Polynomial.derivative_C]
  have hW₀_deriv0 : (u₀ * v₀.derivative - v₀ * u₀.derivative).derivative = 0 := by
    rw [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_mul,
      hu₀'', hv₀'']
    ring
  have hW₀_min : (u₀ * v₀.derivative - v₀ * u₀.derivative).natDegree =
      max u₀.natDegree v₀.natDegree - 1 := by
    rw [eq_C_of_derivative_eq_zero hW₀_deriv0, Polynomial.natDegree_C, hmax1]
  exact not_isPlanarKellerPair_of_arbitrary_preCremona_allMultiplicityProjectiveFiber_u0_max_W0_min_algClosed
    hwr hpar hu₀ hbez m hm hu₀_max hW₀_min φ hF₁ hF₂

end

end TruthMines.PlanarJacobianCremona
