import TruthMines.PlanarJacobianCremona.AlgebraicPicardObstruction

/-!
# Divisorial Multiplicity Bijection, Second-Order Tangential Contraction (`Step B2`), and All-Depth Squarefree-`numJac` Rational Cremona Exclusions

Building on `CremonaContractedFactor.lean` (`Step A`), `AllDepthPolyInverseAndBranchContraction.lean`
(`Step B1`), and `AlgebraicPicardObstruction.lean`, this module proves:
1. `pow_dvd_aeval_iff_pow_dvd_of_irreducible_of_isPlanarKellerPair`: exact divisorial multiplicity
   preservation `π ^ k ∣ P(F₁, F₂) ↔ f ^ k ∣ P` under any planar Keller pair `(F₁, F₂)`.
2. `allDepth_Qgamma_prime_secondOrder_tangential_contraction` (`Step B2`): across **all**
   `(Φ, Ψ) ∈ Cr₂(L) × Cr₂(L)`, every irreducible `π ∣ Q_γ` with `¬ π ∣ G₀` forces an irreducible
   `f ∣ numJac M R₁ R₂` (`¬ f ∣ M`) and `w₀ ∈ L` with second-order tangential contraction along `𝒦`
   and `f * f ∣ numJac M R₁ R₂`.
3. `not_isUnit_Qgamma_mul_G0_pow_universal` and `not_isUnit_Qgamma_of_squarefree_denom`: `Q_γ` is
   never a unit whenever `Squarefree M` holds, across all non-collinear curves `(p, q)`.
4. `not_isPlanarKellerPair_of_allDepth_squarefree_denom_nonTangential` and
   `not_isPlanarKellerPair_of_allDepth_squarefree_denom_and_numJac`, plus the multi-stage rational
   witness `twoStageInversionShiftInversionCremona` (`M = (u₁ + 1)(u₂ + 1)`).
-/

set_option autoImplicit false

namespace TruthMines.PlanarJacobianCremona

open MvPolynomial TruthMines.JacobianConjecture

noncomputable section

/-! ### 1. Exact Divisorial Multiplicity Bijection and Primitive-Triple Base Change -/

/-- Over any characteristic-zero field `K`, pullback under `(F₁, F₂)` preserves prime-power
divisibility without ramification: `π ^ k ∣ P(F₁, F₂) ↔ f ^ k ∣ P`. -/
theorem pow_dvd_aeval_iff_pow_dvd_of_irreducible_of_isPlanarKellerPair
    {K : Type*} [Field K] [CharZero K]
    {F₁ F₂ f π : MvPolynomial (Fin 2) K}
    (hK : IsPlanarKellerPair F₁ F₂) (hf_irr : Irreducible f) (hπ_irr : Irreducible π)
    (hπ_f : π ∣ MvPolynomial.aeval ![F₁, F₂] f) (P : MvPolynomial (Fin 2) K) (k : ℕ) :
    π ^ k ∣ MvPolynomial.aeval ![F₁, F₂] P ↔ f ^ k ∣ P := by
  constructor
  · induction k generalizing P with
    | zero =>
      intro _
      rw [pow_zero]
      exact one_dvd P
    | succ k ih =>
      intro hpow
      have hπ_P : π ∣ MvPolynomial.aeval ![F₁, F₂] P :=
        dvd_trans (by rw [pow_succ']; exact dvd_mul_right π (π ^ k)) hpow
      have hf_P : f ∣ P := by
        by_contra hnf
        have hrel : IsRelPrime f P := (Irreducible.isRelPrime_iff_not_dvd hf_irr).mpr hnf
        have hrel_F := isRelPrime_aeval_of_isPlanarKellerPair hK hrel
        exact hπ_irr.not_isUnit (hrel_F hπ_f hπ_P)
      rcases hf_P with ⟨P', rfl⟩
      have hsq_fF : Squarefree (MvPolynomial.aeval ![F₁, F₂] f) :=
        (squarefree_aeval_of_irreducible hK hf_irr).1
      rcases hπ_f with ⟨Qf, hQf⟩
      have hnπ_Qf : ¬ (π ∣ Qf) := by
        rintro ⟨Qf', rfl⟩
        apply hπ_irr.not_isUnit
        refine hsq_fF π ⟨Qf', ?_⟩
        rw [hQf]; ring
      have hcancel : π ^ k ∣ Qf * MvPolynomial.aeval ![F₁, F₂] P' := by
        rcases hpow with ⟨S, hS⟩
        refine ⟨S, mul_left_cancel₀ hπ_irr.ne_zero ?_⟩
        have hLHS : π * (Qf * MvPolynomial.aeval ![F₁, F₂] P') =
            (π * Qf) * MvPolynomial.aeval ![F₁, F₂] P' := by ring
        have hRHS : π ^ (k + 1) * S = π * (π ^ k * S) := by rw [pow_succ']; ring
        rw [hLHS, ← hQf, ← map_mul, hS, hRHS]
      have hπk_P' : π ^ k ∣ MvPolynomial.aeval ![F₁, F₂] P' := by
        have hcop_cancel : ∀ (m : ℕ) {B : MvPolynomial (Fin 2) K},
            π ^ m ∣ Qf * B → π ^ m ∣ B := by
          intro m
          induction m with
          | zero => intro B _; rw [pow_zero]; exact one_dvd B
          | succ m ihm =>
            intro B hm_dvd
            have hπ_QB : π ∣ Qf * B :=
              dvd_trans (by rw [pow_succ']; exact dvd_mul_right π (π ^ m)) hm_dvd
            have hπ_B : π ∣ B := (hπ_irr.prime.dvd_or_dvd hπ_QB).resolve_left hnπ_Qf
            rcases hπ_B with ⟨B', rfl⟩
            rcases hm_dvd with ⟨T, hT⟩
            have hm_QB' : π ^ m ∣ Qf * B' := by
              refine ⟨T, mul_left_cancel₀ hπ_irr.ne_zero ?_⟩
              calc π * (Qf * B') = Qf * (π * B') := by ring
                _ = π ^ (m + 1) * T := hT
                _ = π * (π ^ m * T) := by rw [pow_succ']; ring
            rw [pow_succ']
            exact mul_dvd_mul_left π (ihm hm_QB')
        exact hcop_cancel k hcancel
      rw [pow_succ']
      exact mul_dvd_mul_left f (ih P' hπk_P')
  · intro hfk
    have hmap : (MvPolynomial.aeval ![F₁, F₂] f) ^ k ∣ MvPolynomial.aeval ![F₁, F₂] P := by
      rw [← map_pow]
      exact map_dvd (MvPolynomial.aeval ![F₁, F₂]) hfk
    exact dvd_trans (pow_dvd_pow_of_dvd hπ_f k) hmap

/-- Primitivity of a reduced inverse triple `(M, R₁, R₂)` (`M ≠ 0`, no common non-unit divisor) is
preserved under arbitrary field extensions `iKL : K →+* L`. -/
theorem isPrimTriple_mvPoly_map
    {K L : Type*} [Field K] [Field L] (iKL : K →+* L)
    {M R₁ R₂ : MvPolynomial (Fin 2) K}
    (hM : M ≠ 0)
    (hprim : ∀ d : MvPolynomial (Fin 2) K, d ∣ M → d ∣ R₁ → d ∣ R₂ → IsUnit d) :
    ∀ d : MvPolynomial (Fin 2) L,
      d ∣ MvPolynomial.map iKL M →
      d ∣ MvPolynomial.map iKL R₁ →
      d ∣ MvPolynomial.map iKL R₂ → IsUnit d := by
  let amK := algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
  have hinjK := IsFractionRing.injective (MvPolynomial (Fin 2) K)
    (FractionRing (MvPolynomial (Fin 2) K))
  have hMF : amK M ≠ 0 := fun h0 => hM (hinjK (h0.trans (map_zero amK).symm))
  obtain ⟨P₁, Q₁, hQ₁, hrel_PQ, hrep⟩ := exists_relPrime_div_rep (amK R₁ / amK M)
  have hQ₁F : amK Q₁ ≠ 0 := fun h0 => hQ₁ (hinjK (h0.trans (map_zero amK).symm))
  have hcross : R₁ * Q₁ = P₁ * M := by
    apply hinjK
    rw [map_mul, map_mul]
    exact (div_eq_div_iff hMF hQ₁F).mp hrep
  have hQ₁_dvd_M : Q₁ ∣ M := by
    have hufd : ∀ {Q A B : MvPolynomial (Fin 2) K}, Q ≠ 0 → IsRelPrime Q A → Q ∣ A * B → Q ∣ B := by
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
  have hrel_DR₂ : IsRelPrime D₁ R₂ :=
    fun d hdD hdR₂ =>
      hprim d (hM_eq ▸ dvd_mul_of_dvd_left hdD Q₁) (hR₁_eq ▸ dvd_mul_of_dvd_left hdD P₁) hdR₂
  have hrel_PQ_L := isRelPrime_mvPoly_map_of_isRelPrime iKL hrel_PQ
  have hrel_DR₂_L := isRelPrime_mvPoly_map_of_isRelPrime iKL hrel_DR₂
  intro d hdM hdR₁ hdR₂
  by_contra hd_nu
  have hML_ne : MvPolynomial.map iKL M ≠ 0 :=
    fun h0 => hM (MvPolynomial.map_injective iKL iKL.injective (h0.trans (map_zero _).symm))
  have hd_ne : d ≠ 0 := fun h0 => hML_ne (zero_dvd_iff.mp (h0 ▸ hdM))
  obtain ⟨ϖ, hϖ_irr, hϖ_d⟩ := WfDvdMonoid.exists_irreducible_factor hd_nu hd_ne
  have hϖM : ϖ ∣ MvPolynomial.map iKL D₁ * MvPolynomial.map iKL Q₁ := by
    rw [← map_mul, ← hM_eq]; exact dvd_trans hϖ_d hdM
  have hϖR₁ : ϖ ∣ MvPolynomial.map iKL D₁ * MvPolynomial.map iKL P₁ := by
    rw [← map_mul, ← hR₁_eq]; exact dvd_trans hϖ_d hdR₁
  have hϖR₂ : ϖ ∣ MvPolynomial.map iKL R₂ := dvd_trans hϖ_d hdR₂
  rcases hϖ_irr.prime.dvd_or_dvd hϖM with hϖD | hϖQ
  · exact hϖ_irr.not_isUnit (hrel_DR₂_L hϖD hϖR₂)
  · rcases hϖ_irr.prime.dvd_or_dvd hϖR₁ with hϖD | hϖP
    · exact hϖ_irr.not_isUnit (hrel_DR₂_L hϖD hϖR₂)
    · exact hϖ_irr.not_isUnit (hrel_PQ_L hϖP hϖQ)

/-! ### 2. Tangential Contraction Expansion and Quadratic `numJac` Divisibility -/

/-- Translation invariance of `numJac` along constant multiples of the denominator `M`:
`numJac M (R₁ - C c₁ * M) (R₂ - C c₂ * M) = numJac M R₁ R₂`. -/
theorem numJac_sub_const_mul {R : Type*} [CommRing R]
    (M R₁ R₂ : MvPolynomial (Fin 2) R) (c₁ c₂ : R) :
    numJac M (R₁ - MvPolynomial.C c₁ * M) (R₂ - MvPolynomial.C c₂ * M) = numJac M R₁ R₂ := by
  unfold numJac jacobianBracket
  simp only [map_sub, Derivation.leibniz, pderiv_C, smul_eq_mul]
  ring

/-- Exact first-order contracted-factor expansion of `numJac`:
`numJac M (f * A₁) (f * A₂) = f * (M * (A₁ * [f, A₂] - A₂ * [f, A₁]) + f * numJac M A₁ A₂)`. -/
theorem numJac_mul_factor {R : Type*} [CommRing R]
    (M f A₁ A₂ : MvPolynomial (Fin 2) R) :
    numJac M (f * A₁) (f * A₂) =
      f * (M * (A₁ * jacobianBracket f A₂ - A₂ * jacobianBracket f A₁) +
        f * numJac M A₁ A₂) := by
  unfold numJac jacobianBracket
  simp only [Derivation.leibniz, smul_eq_mul]
  ring

/-- **Quadratic `numJac` Divisibility from Second-Order Tangential Contraction**:
over any field `L`, if `f ≠ 0` satisfies `f ∣ R₁ - C c₁ * M`, `f ∣ R₂ - C c₂ * M`, and
`f * f ∣ C a₁ * (R₁ - C c₁ * M) + C a₂ * (R₂ - C c₂ * M)` for some `(a₁, a₂) ≠ (0, 0)` in `L²`,
then `f * f ∣ numJac M R₁ R₂`. -/
theorem sq_dvd_numJac_of_tangential_contraction
    {L : Type*} [Field L]
    {M R₁ R₂ f : MvPolynomial (Fin 2) L} {c₁ c₂ a₁ a₂ : L}
    (hf_ne : f ≠ 0)
    (hf₁ : f ∣ R₁ - MvPolynomial.C c₁ * M)
    (hf₂ : f ∣ R₂ - MvPolynomial.C c₂ * M)
    (ha : a₁ ≠ 0 ∨ a₂ ≠ 0)
    (htan : f * f ∣
      MvPolynomial.C a₁ * (R₁ - MvPolynomial.C c₁ * M) +
        MvPolynomial.C a₂ * (R₂ - MvPolynomial.C c₂ * M)) :
    f * f ∣ numJac M R₁ R₂ := by
  rcases hf₁ with ⟨A₁, hA₁⟩
  rcases hf₂ with ⟨A₂, hA₂⟩
  rw [← numJac_sub_const_mul M R₁ R₂ c₁ c₂, hA₁, hA₂, numJac_mul_factor]
  have hf_comb : f ∣ MvPolynomial.C a₁ * A₁ + MvPolynomial.C a₂ * A₂ := by
    rcases htan with ⟨B, hB⟩
    refine ⟨B, mul_left_cancel₀ hf_ne ?_⟩
    rw [hA₁, hA₂] at hB
    linear_combination hB
  have hf_br : f ∣ A₁ * jacobianBracket f A₂ - A₂ * jacobianBracket f A₁ := by
    rcases ha with ha₁ | ha₂
    · rcases hf_comb with ⟨B, hB⟩
      have hA₁_eq : A₁ = MvPolynomial.C (-a₁⁻¹ * a₂) * A₂ + MvPolynomial.C a₁⁻¹ * B * f := by
        have hm := congrArg (fun z => MvPolynomial.C a₁⁻¹ * z) hB
        have h1 : MvPolynomial.C a₁⁻¹ * (MvPolynomial.C a₁ * A₁) = A₁ := by
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ ha₁, map_one, one_mul]
        simp only [mul_add, h1] at hm
        have h2 : MvPolynomial.C a₁⁻¹ * (MvPolynomial.C a₂ * A₂) =
            - (MvPolynomial.C (-a₁⁻¹ * a₂) * A₂) := by
          rw [← mul_assoc, ← map_mul]; simp [map_neg, map_mul]
        rw [h2] at hm
        linear_combination hm
      rw [hA₁_eq]
      refine ⟨MvPolynomial.C a₁⁻¹ * B * jacobianBracket f A₂ -
          A₂ * jacobianBracket f (MvPolynomial.C a₁⁻¹ * B), ?_⟩
      unfold jacobianBracket
      simp only [map_add, Derivation.leibniz, pderiv_C, smul_eq_mul]
      ring
    · rcases hf_comb with ⟨B, hB⟩
      have hA₂_eq : A₂ = MvPolynomial.C (-a₂⁻¹ * a₁) * A₁ + MvPolynomial.C a₂⁻¹ * B * f := by
        have hm := congrArg (fun z => MvPolynomial.C a₂⁻¹ * z) hB
        have h1 : MvPolynomial.C a₂⁻¹ * (MvPolynomial.C a₂ * A₂) = A₂ := by
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ ha₂, map_one, one_mul]
        simp only [mul_add, h1] at hm
        have h2 : MvPolynomial.C a₂⁻¹ * (MvPolynomial.C a₁ * A₁) =
            - (MvPolynomial.C (-a₂⁻¹ * a₁) * A₁) := by
          rw [← mul_assoc, ← map_mul]; simp [map_neg, map_mul]
        rw [h2] at hm
        linear_combination hm
      rw [hA₂_eq]
      refine ⟨A₁ * jacobianBracket f (MvPolynomial.C a₂⁻¹ * B) -
          MvPolynomial.C a₂⁻¹ * B * jacobianBracket f A₁, ?_⟩
      unfold jacobianBracket
      simp only [map_add, Derivation.leibniz, pderiv_C, smul_eq_mul]
      ring
  exact mul_dvd_mul_left f (dvd_add (dvd_mul_of_dvd_right hf_br M) (dvd_mul_right f _))

/-! ### 3. All-Depth Second-Order Tangential Branch-Curve Contraction (`Step B2`) -/

private theorem bivHomog_linear_sub {L : Type*} [Field L]
    (n : ℕ) (a b : L) (f₁ f₂ : Polynomial L)
    (hf₁ : f₁.natDegree ≤ n) (hf₂ : f₂.natDegree ≤ n)
    {G₀ : MvPolynomial (Fin 2) L} (hG₀ : G₀ ≠ 0) (W₁ : MvPolynomial (Fin 2) L) :
    bivHomog n (Polynomial.C a * f₁ - Polynomial.C b * f₂) G₀ W₁ =
      MvPolynomial.C a * bivHomog n f₁ G₀ W₁ - MvPolynomial.C b * bivHomog n f₂ G₀ W₁ := by
  let am := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 2) L)
    (FractionRing (MvPolynomial (Fin 2) L))
  have hdeg : (Polynomial.C a * f₁ - Polynomial.C b * f₂).natDegree ≤ n :=
    le_trans (Polynomial.natDegree_sub_le _ _)
      (max_le (le_trans (Polynomial.natDegree_C_mul_le a f₁) hf₁)
              (le_trans (Polynomial.natDegree_C_mul_le b f₂) hf₂))
  apply hinj
  rw [map_sub am, map_mul am, map_mul am,
    bivHomog_frac_eval n _ hdeg hG₀ W₁,
    bivHomog_frac_eval n f₁ hf₁ hG₀ W₁,
    bivHomog_frac_eval n f₂ hf₂ hG₀ W₁]
  simp only [map_sub, map_mul, Polynomial.aeval_C]
  have hC : ∀ c : L, am (MvPolynomial.C c) = algebraMap L _ c := fun c => by
    rw [IsScalarTower.algebraMap_apply L (MvPolynomial (Fin 2) L), MvPolynomial.algebraMap_eq]
  rw [hC, hC]
  ring

private theorem bivHomog_sub_C_local {L : Type*} [Field L]
    (n : ℕ) (f : Polynomial L) (hf : f.natDegree ≤ n)
    {G₀ : MvPolynomial (Fin 2) L} (hG₀ : G₀ ≠ 0) (W₁ : MvPolynomial (Fin 2) L) (c : L) :
    bivHomog n (f - Polynomial.C c) G₀ W₁ =
      bivHomog n f G₀ W₁ - MvPolynomial.C c * G₀ ^ n := by
  let am := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 2) L)
    (FractionRing (MvPolynomial (Fin 2) L))
  have hdeg_sub : (f - Polynomial.C c).natDegree ≤ n :=
    le_trans (Polynomial.natDegree_sub_le f (Polynomial.C c)) (by simp [hf])
  apply hinj
  rw [map_sub am, map_mul am, map_pow am,
    bivHomog_frac_eval n (f - Polynomial.C c) hdeg_sub hG₀ W₁,
    bivHomog_frac_eval n f hf hG₀ W₁,
    map_sub, Polynomial.aeval_C]
  have hC : am (MvPolynomial.C c) = algebraMap L _ c := by
    rw [IsScalarTower.algebraMap_apply L (MvPolynomial (Fin 2) L), MvPolynomial.algebraMap_eq]
  rw [hC]; ring

private theorem bivHomog_sq_dvd_of_eval_and_deriv_eq_zero {L : Type*} [Field L]
    {n : ℕ} {f : Polynomial L} (hdeg : f.natDegree ≤ n)
    {β : L} (h0 : f.eval β = 0) (h1 : f.derivative.eval β = 0)
    {G₀ W₁ : MvPolynomial (Fin 2) L} (hG₀ : G₀ ≠ 0) :
    (W₁ - MvPolynomial.C β * G₀) ^ 2 ∣ bivHomog n f G₀ W₁ := by
  by_cases hf : f = 0
  · subst hf
    have hzero : bivHomog n (0 : Polynomial L) G₀ W₁ = 0 := by
      unfold bivHomog; simp
    rw [hzero]; exact dvd_zero _
  · obtain ⟨g, hg_eq⟩ := Polynomial.dvd_iff_isRoot.mpr h0
    have hg_ne : g ≠ 0 := fun h => hf (by rw [hg_eq, h, mul_zero])
    have hg_eval0 : g.eval β = 0 := by
      have hdf := congrArg Polynomial.derivative hg_eq
      rw [Polynomial.derivative_mul, Polynomial.derivative_sub,
        Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, one_mul] at hdf
      have hev := congrArg (Polynomial.eval β) hdf
      simpa [h1] using hev.symm
    obtain ⟨h, hh_eq⟩ := Polynomial.dvd_iff_isRoot.mpr hg_eval0
    have hh_ne : h ≠ 0 := fun h0' => hg_ne (by rw [hh_eq, h0', mul_zero])
    have hX_ne : (Polynomial.X - Polynomial.C β : Polynomial L) ≠ 0 :=
      Polynomial.X_sub_C_ne_zero β
    have hf_deg : f.natDegree = h.natDegree + 2 := by
      rw [hg_eq, hh_eq,
        Polynomial.natDegree_mul hX_ne (mul_ne_zero hX_ne hh_ne),
        Polynomial.natDegree_mul hX_ne hh_ne, Polynomial.natDegree_X_sub_C]
      omega
    have hh_le : h.natDegree ≤ n - 2 := by omega
    refine ⟨bivHomog (n - 2) h G₀ W₁, ?_⟩
    let am := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
    have hinj := IsFractionRing.injective (MvPolynomial (Fin 2) L)
      (FractionRing (MvPolynomial (Fin 2) L))
    have hG₀F : am G₀ ≠ 0 := fun h0' => hG₀ (hinj (h0'.trans (map_zero am).symm))
    apply hinj
    rw [RingHom.map_mul, RingHom.map_pow,
      bivHomog_frac_eval n f hdeg hG₀ W₁,
      bivHomog_frac_eval (n - 2) h hh_le hG₀ W₁]
    have hf_aeval :
        Polynomial.aeval (am W₁ / am G₀) f =
          (am W₁ / am G₀ - am (MvPolynomial.C β)) ^ 2 *
            Polynomial.aeval (am W₁ / am G₀) h := by
      nth_rw 1 [hg_eq]
      rw [hh_eq]
      simp only [map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
      have hCβ : algebraMap L (FractionRing (MvPolynomial (Fin 2) L)) β = am (MvPolynomial.C β) := by
        rw [IsScalarTower.algebraMap_apply L (MvPolynomial (Fin 2) L), MvPolynomial.algebraMap_eq]
      rw [hCβ]; ring
    rw [hf_aeval, RingHom.map_sub, RingHom.map_mul]
    have hsplit : (am G₀) ^ n = (am G₀) ^ 2 * (am G₀) ^ (n - 2) := by
      rw [← pow_add]; congr 1; omega
    have hstep' : am G₀ * (am W₁ / am G₀ - am (MvPolynomial.C β)) =
        am W₁ - am (MvPolynomial.C β) * am G₀ := by
      rw [mul_sub, mul_div_cancel₀ _ hG₀F]; ring
    rw [hsplit]
    calc (am G₀) ^ 2 * (am G₀) ^ (n - 2) *
          ((am W₁ / am G₀ - am (MvPolynomial.C β)) ^ 2 *
            Polynomial.aeval (am W₁ / am G₀) h)
        = (am G₀ * (am W₁ / am G₀ - am (MvPolynomial.C β))) ^ 2 *
            ((am G₀) ^ (n - 2) * Polynomial.aeval (am W₁ / am G₀) h) := by ring
      _ = (am W₁ - am (MvPolynomial.C β) * am G₀) ^ 2 *
            ((am G₀) ^ (n - 2) * Polynomial.aeval (am W₁ / am G₀) h) := by rw [hstep']

/-- **All-Depth Second-Order Tangential Branch-Curve Contraction (`Step B2`)**:
for any non-collinear primitive sweep `(p, q, u₀, v₀, au, bv)` over an algebraically closed
characteristic-zero field `L`, any arbitrary-depth `Ψ ∈ Cr₂(L)` with reduced inverse
`Ψ⁻¹ = (R₁ / M, R₂ / M)` (`M ≠ 0`), any planar Keller pair `(F₁, F₂)`, and any irreducible factor
`π ∣ Q_γ` with `¬ π ∣ G₀`, there exist an irreducible factor `f ∣ numJac M R₁ R₂` (`¬ f ∣ M`) and
`w₀ : L` such that `{f = 0}` contracts to `(p(w₀), q(w₀)) ∈ 𝒦(L)` to **second order along the
tangent direction** of `𝒦` and appears with multiplicity `≥ 2` in `numJac M R₁ R₂`:
`f * f ∣ C (v₀.eval w₀) * (R₁ - C (p.eval w₀) * M) - C (u₀.eval w₀) * (R₂ - C (q.eval w₀) * M)`
and `f * f ∣ numJac M R₁ R₂`. -/
theorem allDepth_Qgamma_prime_secondOrder_tangential_contraction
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
      π ∣ W₁ - MvPolynomial.C w₀ * G₀ ∧
      f * f ∣ MvPolynomial.C (v₀.eval w₀) * (R₁ - MvPolynomial.C (p.eval w₀) * M) -
        MvPolynomial.C (u₀.eval w₀) * (R₂ - MvPolynomial.C (q.eval w₀) * M) ∧
      f * f ∣ numJac M R₁ R₂ := by
  obtain ⟨hnot_π_MF, f, w₀, hf_irr, hfJ, hfM, hπ_fF, hfR₁, hfR₂, hπ_w₀⟩ :=
    allDepth_Qgamma_prime_contracts_to_branchCurve
      hwr hpar hu₀ hbez Ψ hM hprim hΨ_inv0 hΨ_inv1 hK hG₀
      hMF_G₂ hQ₂_GJ hQ₂_W hcram_p hcram_q hπ_irr hπ_Q hπ_G₀
  refine ⟨hnot_π_MF, f, w₀, hf_irr, hfJ, hfM, hπ_fF, hfR₁, hfR₂, hπ_w₀, ?_⟩
  let d := (v₀ * p - u₀ * q).natDegree
  let m_uv := max u₀.natDegree v₀.natDegree
  let W₀ := u₀ * v₀.derivative - v₀ * u₀.derivative
  let n_pq := d - 1 + m_uv - W₀.natDegree
  let n_0 := 2 * m_uv - 1 - W₀.natDegree
  let M_F := MvPolynomial.aeval ![F₁, F₂] M
  let R₁_F := MvPolynomial.aeval ![F₁, F₂] R₁
  let R₂_F := MvPolynomial.aeval ![F₁, F₂] R₂
  obtain ⟨⟨_, hm_le⟩, _, ⟨_, hW₀_hi⟩, ⟨hp_deg_le, hq_deg_le⟩, _⟩ :=
    exact_velocity_wronskian_degree_laws hwr hpar hu₀ hbez
  have hexp_sum : (d - m_uv) + n_0 = n_pq := by dsimp only [n_pq, n_0, d, m_uv, W₀]; omega
  have hmul_p : G₀ ^ (d - m_uv) * bivHomog m_uv u₀ G₀ W₁ * Q_γ =
      M_F * bivHomog n_pq p G₀ W₁ - G₀ ^ n_pq * R₁_F := by
    have h1 := congrArg (fun z => G₀ ^ (d - m_uv) * z) hcram_p
    have hpow : G₀ ^ (d - m_uv) * G₀ ^ n_0 = G₀ ^ n_pq := by rw [← pow_add, hexp_sum]
    calc G₀ ^ (d - m_uv) * bivHomog m_uv u₀ G₀ W₁ * Q_γ
        = G₀ ^ (d - m_uv) * (bivHomog m_uv u₀ G₀ W₁ * Q_γ) := by ring
      _ = G₀ ^ (d - m_uv) * (G₂ * bivHomog n_pq p G₀ W₁ - G₀ ^ n_0 * R₁_F) := h1
      _ = (G₀ ^ (d - m_uv) * G₂) * bivHomog n_pq p G₀ W₁ -
            (G₀ ^ (d - m_uv) * G₀ ^ n_0) * R₁_F := by ring
      _ = M_F * bivHomog n_pq p G₀ W₁ - G₀ ^ n_pq * R₁_F := by rw [← hMF_G₂, hpow]
  have hmul_q : G₀ ^ (d - m_uv) * bivHomog m_uv v₀ G₀ W₁ * Q_γ =
      M_F * bivHomog n_pq q G₀ W₁ - G₀ ^ n_pq * R₂_F := by
    have h1 := congrArg (fun z => G₀ ^ (d - m_uv) * z) hcram_q
    have hpow : G₀ ^ (d - m_uv) * G₀ ^ n_0 = G₀ ^ n_pq := by rw [← pow_add, hexp_sum]
    calc G₀ ^ (d - m_uv) * bivHomog m_uv v₀ G₀ W₁ * Q_γ
        = G₀ ^ (d - m_uv) * (bivHomog m_uv v₀ G₀ W₁ * Q_γ) := by ring
      _ = G₀ ^ (d - m_uv) * (G₂ * bivHomog n_pq q G₀ W₁ - G₀ ^ n_0 * R₂_F) := h1
      _ = (G₀ ^ (d - m_uv) * G₂) * bivHomog n_pq q G₀ W₁ -
            (G₀ ^ (d - m_uv) * G₀ ^ n_0) * R₂_F := by ring
      _ = M_F * bivHomog n_pq q G₀ W₁ - G₀ ^ n_pq * R₂_F := by rw [← hMF_G₂, hpow]
  let P_norm : Polynomial L :=
    Polynomial.C (v₀.eval w₀) * (p - Polynomial.C (p.eval w₀)) -
      Polynomial.C (u₀.eval w₀) * (q - Polynomial.C (q.eval w₀))
  let V_norm : Polynomial L :=
    Polynomial.C (v₀.eval w₀) * u₀ - Polynomial.C (u₀.eval w₀) * v₀
  have hp_sub_le : (p - Polynomial.C (p.eval w₀)).natDegree ≤ n_pq := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
    rw [Polynomial.natDegree_C, Nat.max_zero]
    exact hp_deg_le
  have hq_sub_le : (q - Polynomial.C (q.eval w₀)).natDegree ≤ n_pq := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
    rw [Polynomial.natDegree_C, Nat.max_zero]
    exact hq_deg_le
  have hP_le : P_norm.natDegree ≤ n_pq :=
    le_trans (Polynomial.natDegree_sub_le _ _)
      (max_le (le_trans (Polynomial.natDegree_C_mul_le _ _) hp_sub_le)
              (le_trans (Polynomial.natDegree_C_mul_le _ _) hq_sub_le))
  have hP_ev0 : P_norm.eval w₀ = 0 := by simp [P_norm]
  have hP_dev0 : P_norm.derivative.eval w₀ = 0 := by
    have hpar_ev := congrArg (Polynomial.eval w₀) hpar
    simp only [Polynomial.eval_mul] at hpar_ev
    dsimp only [P_norm]
    simp only [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_C,
      zero_mul, zero_add, sub_zero, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
    linear_combination hpar_ev
  have hsq_bP : π ^ 2 ∣ bivHomog n_pq P_norm G₀ W₁ :=
    dvd_trans (pow_dvd_pow_of_dvd hπ_w₀ 2)
      (bivHomog_sq_dvd_of_eval_and_deriv_eq_zero hP_le hP_ev0 hP_dev0 hG₀)
  have hV_le : V_norm.natDegree ≤ m_uv :=
    le_trans (Polynomial.natDegree_sub_le _ _)
      (max_le (le_trans (Polynomial.natDegree_C_mul_le _ _) (le_max_left _ _))
              (le_trans (Polynomial.natDegree_C_mul_le _ _) (le_max_right _ _)))
  have hV_ev0 : V_norm.eval w₀ = 0 := by simp [V_norm]; ring
  have hπ_bV : π ∣ bivHomog m_uv V_norm G₀ W₁ := by
    have hmod := bivHomog_mod_linear_factor m_uv V_norm hV_le G₀ W₁ w₀
    rw [hV_ev0, map_zero, zero_mul, sub_zero] at hmod
    exact dvd_trans hπ_w₀ hmod
  have hsq_bVQ : π ^ 2 ∣ G₀ ^ (d - m_uv) * bivHomog m_uv V_norm G₀ W₁ * Q_γ := by
    rw [sq]
    refine ⟨G₀ ^ (d - m_uv) * (Classical.choose hπ_bV) * (Classical.choose hπ_Q), ?_⟩
    have h1 := Classical.choose_spec hπ_bV
    have h2 := Classical.choose_spec hπ_Q
    nth_rw 1 [h1, h2]
    ring
  let T_comb : MvPolynomial (Fin 2) L :=
    MvPolynomial.C (v₀.eval w₀) * (R₁ - MvPolynomial.C (p.eval w₀) * M) -
      MvPolynomial.C (u₀.eval w₀) * (R₂ - MvPolynomial.C (q.eval w₀) * M)
  have hcomb_eq : G₀ ^ n_pq * MvPolynomial.aeval ![F₁, F₂] T_comb =
      M_F * bivHomog n_pq P_norm G₀ W₁ -
        G₀ ^ (d - m_uv) * bivHomog m_uv V_norm G₀ W₁ * Q_γ := by
    have haev : MvPolynomial.aeval ![F₁, F₂] T_comb =
        MvPolynomial.C (v₀.eval w₀) * (R₁_F - MvPolynomial.C (p.eval w₀) * M_F) -
          MvPolynomial.C (u₀.eval w₀) * (R₂_F - MvPolynomial.C (q.eval w₀) * M_F) := by
      dsimp only [T_comb, R₁_F, R₂_F, M_F]
      simp [MvPolynomial.algebraMap_eq]
    rw [haev]
    have hbP := bivHomog_linear_sub n_pq (v₀.eval w₀) (u₀.eval w₀)
      (p - Polynomial.C (p.eval w₀)) (q - Polynomial.C (q.eval w₀)) hp_sub_le hq_sub_le hG₀ W₁
    have hbV := bivHomog_linear_sub m_uv (v₀.eval w₀) (u₀.eval w₀)
      u₀ v₀ (le_max_left _ _) (le_max_right _ _) hG₀ W₁
    change G₀ ^ n_pq * _ = M_F * bivHomog n_pq (Polynomial.C (v₀.eval w₀) * _ - _) G₀ W₁ -
      G₀ ^ (d - m_uv) * bivHomog m_uv (Polynomial.C (v₀.eval w₀) * u₀ - _) G₀ W₁ * Q_γ
    rw [hbP, hbV,
      bivHomog_sub_C_local n_pq p hp_deg_le hG₀ W₁ (p.eval w₀),
      bivHomog_sub_C_local n_pq q hq_deg_le hG₀ W₁ (q.eval w₀)]
    linear_combination
      MvPolynomial.C (v₀.eval w₀) * hmul_p - MvPolynomial.C (u₀.eval w₀) * hmul_q
  have hsq_G_T : π ^ 2 ∣ G₀ ^ n_pq * MvPolynomial.aeval ![F₁, F₂] T_comb := by
    rw [hcomb_eq]
    exact dvd_sub (dvd_mul_of_dvd_right hsq_bP M_F) hsq_bVQ
  have hnot_π_Gpow : ¬ (π ∣ G₀ ^ n_pq) :=
    fun hp => hπ_G₀ (hπ_irr.prime.dvd_of_dvd_pow hp)
  have hsq_TF : π ^ 2 ∣ MvPolynomial.aeval ![F₁, F₂] T_comb := by
    have hπ_TF : π ∣ MvPolynomial.aeval ![F₁, F₂] T_comb :=
      (hπ_irr.prime.dvd_or_dvd (dvd_trans (by rw [sq]; exact dvd_mul_right π π) hsq_G_T)).resolve_left
        hnot_π_Gpow
    rcases hπ_TF with ⟨T', hT'⟩
    rcases hsq_G_T with ⟨S, hS⟩
    have hπ_GT' : π ∣ G₀ ^ n_pq * T' := by
      refine ⟨S, mul_left_cancel₀ hπ_irr.ne_zero ?_⟩
      rw [hT'] at hS
      calc π * (G₀ ^ n_pq * T') = G₀ ^ n_pq * (π * T') := by ring
        _ = π ^ 2 * S := hS
        _ = π * (π * S) := by ring
    have hπ_T' : π ∣ T' := (hπ_irr.prime.dvd_or_dvd hπ_GT').resolve_left hnot_π_Gpow
    rw [hT', sq]
    exact mul_dvd_mul_left π hπ_T'
  have hfsq_T : f * f ∣ T_comb := by
    rw [← sq]
    exact (pow_dvd_aeval_iff_pow_dvd_of_irreducible_of_isPlanarKellerPair
      hK hf_irr hπ_irr hπ_fF T_comb 2).mp hsq_TF
  refine ⟨hfsq_T, ?_⟩
  have ha_nz : v₀.eval w₀ ≠ 0 ∨ -u₀.eval w₀ ≠ 0 := by
    by_contra hboth
    push Not at hboth
    have hu_ev : u₀.eval w₀ = 0 := neg_eq_zero.mp hboth.2
    have hbez_ev := congrArg (Polynomial.eval w₀) hbez
    simp [hboth.1, hu_ev] at hbez_ev
  have hfsq_T' : f * f ∣
      MvPolynomial.C (v₀.eval w₀) * (R₁ - MvPolynomial.C (p.eval w₀) * M) +
        MvPolynomial.C (-u₀.eval w₀) * (R₂ - MvPolynomial.C (q.eval w₀) * M) := by
    simpa only [T_comb, map_neg, neg_mul, sub_eq_add_neg] using hfsq_T
  exact sq_dvd_numJac_of_tangential_contraction hf_irr.ne_zero hfR₁ hfR₂ ha_nz hfsq_T'

/-! ### 4. Universal Non-Unitness of `Q_γ` under `Squarefree M` and All-Depth Rational Exclusions -/

/-- Across `Cr₂(L) × Cr₂(L)`, `Q_γ * G₀ ^ k` is never a unit whenever
`φ⁻¹(Q_γ * G₀ ^ k) = - γ * φ⁻¹(M(F₁, F₂))`. -/
theorem not_isUnit_Qgamma_mul_G0_pow_universal
    {L : Type*} [Field L] [CharZero L]
    {p q u₀ v₀ : Polynomial L}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v₀ = q.derivative * u₀) (hu₀ : u₀ ≠ 0)
    (φ Ψ : FractionRing (MvPolynomial (Fin 2) L) ≃ₐ[L] FractionRing (MvPolynomial (Fin 2) L))
    {M F₁ F₂ Q_γ G₀ : MvPolynomial (Fin 2) L}
    (hM : M ≠ 0)
    (hF₁ : algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) F₁ =
      φ (sweepFieldEmbedding hwr hpar hu₀
        (Ψ (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 0)))))
    (hF₂ : algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) F₂ =
      φ (sweepFieldEmbedding hwr hpar hu₀
        (Ψ (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 1)))))
    (hK : IsPlanarKellerPair F₁ F₂)
    (k : ℕ)
    (hpull :
      let am := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
      φ.symm (am (Q_γ * G₀ ^ k)) = - am (X 0) * φ.symm (am (MvPolynomial.aeval ![F₁, F₂] M))) :
    ¬ IsUnit (Q_γ * G₀ ^ k) := by
  intro hu_prod
  let am := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 2) L)
    (FractionRing (MvPolynomial (Fin 2) L))
  let M_F := MvPolynomial.aeval ![F₁, F₂] M
  have hMF_ne : M_F ≠ 0 :=
    fun h0 => hM (aeval_injective_of_isPlanarKellerPair hK (h0.trans (map_zero _).symm))
  have hMFF_ne : am M_F ≠ 0 := fun h0 => hMF_ne (hinj (h0.trans (map_zero am).symm))
  have hMs_ne : φ.symm (am M_F) ≠ 0 :=
    fun h0 => hMFF_ne (φ.symm.injective (h0.trans (map_zero _).symm))
  have hS_eq : kellerSubfield F₁ F₂ =
      Subfield.map φ.toRingEquiv.toRingHom (tangentSweepSubfield p q u₀ v₀) :=
    kellerSubfield_eq_map_sweepSubfield_of_twoSided_cremona hwr hpar hu₀ φ Ψ hF₁ hF₂
  have hMF_mem : am M_F ∈ kellerSubfield F₁ F₂ :=
    (mem_kellerSubfield_iff hK _).mpr ⟨M, 1, one_ne_zero, by dsimp [am, M_F]; simp⟩
  rw [hS_eq] at hMF_mem
  rcases hMF_mem with ⟨z_M, hz_M, hz_M_eq⟩
  have hsymm_M : φ.symm (am M_F) = z_M := by
    rw [← hz_M_eq]; exact φ.symm_apply_apply z_M
  have hneg_Ms_mem : - φ.symm (am M_F) ∈ tangentSweepSubfield p q u₀ v₀ := by
    rw [hsymm_M]; exact Subfield.neg_mem _ hz_M
  have hneg_Ms_ne : - φ.symm (am M_F) ≠ 0 := neg_ne_zero.mpr hMs_ne
  obtain ⟨m_val, hm_val⟩ :=
    even_gammaValuation_of_mem_sweepSubfield hwr hpar hu₀ hneg_Ms_mem hneg_Ms_ne
  rcases exists_eq_C_of_isUnit_mvPoly hu_prod with ⟨c₀, hc₀_ne, hC_eq⟩
  have hsymm_C : φ.symm (am (Q_γ * G₀ ^ k)) = am (MvPolynomial.C c₀) := by
    rw [hC_eq]
    have hCa : am (MvPolynomial.C c₀) = algebraMap L _ c₀ := by
      rw [IsScalarTower.algebraMap_apply L (MvPolynomial (Fin 2) L), MvPolynomial.algebraMap_eq]
    rw [hCa, AlgEquiv.commutes]
  have hval_lhs : gammaValuation (φ.symm (am (Q_γ * G₀ ^ k))) = 0 := by
    rw [hsymm_C]
    have hCc_ne : (MvPolynomial.C c₀ : MvPolynomial (Fin 2) L) ≠ 0 :=
      MvPolynomial.C_ne_zero.mpr hc₀_ne
    rw [gammaValuation_algebraMap hCc_ne]
    have h_ev : evalGammaZero (MvPolynomial.C c₀ : MvPolynomial (Fin 2) L) ≠ 0 := by
      have : evalGammaZero (MvPolynomial.C c₀ : MvPolynomial (Fin 2) L) = Polynomial.C c₀ := by
        simp [evalGammaZero]
      rw [this]; exact Polynomial.C_ne_zero.mpr hc₀_ne
    rw [(evalGammaZero_ne_zero_iff_gammaOrdPoly_eq_zero.mp h_ev).2]
    norm_num
  have hX0F_ne : am (X 0) ≠ 0 :=
    fun h0 => MvPolynomial.X_ne_zero (0 : Fin 2) (hinj (h0.trans (map_zero am).symm))
  have hpull_eq : φ.symm (am (Q_γ * G₀ ^ k)) = (- φ.symm (am M_F)) * am (X 0) := by
    have h := hpull; dsimp only at h; rw [h]; ring
  rw [hpull_eq, gammaValuation_mul hneg_Ms_ne hX0F_ne, hm_val, gammaValuation_X_zero] at hval_lhs
  omega

/-- **Universal Non-Unitness of `Q_γ` under `Squarefree M`**:
whenever `Squarefree M` holds, `Q_γ` itself is never a unit in `L[x, y]` across **all**
non-collinear curves `(p, q)` (including `deg W₀ ≥ m_uv`). -/
theorem not_isUnit_Qgamma_of_squarefree_denom
    {L : Type*} [Field L] [CharZero L]
    {p q u₀ v₀ au bv : Polynomial L}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v₀ = q.derivative * u₀) (hu₀ : u₀ ≠ 0)
    (hbez : au * u₀ + bv * v₀ = 1)
    (φ Ψ : FractionRing (MvPolynomial (Fin 2) L) ≃ₐ[L] FractionRing (MvPolynomial (Fin 2) L))
    {M F₁ F₂ Q_γ G₀ G₂ : MvPolynomial (Fin 2) L}
    (hM : M ≠ 0) (hsqM : Squarefree M)
    (hF₁ : algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) F₁ =
      φ (sweepFieldEmbedding hwr hpar hu₀
        (Ψ (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 0)))))
    (hF₂ : algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) F₂ =
      φ (sweepFieldEmbedding hwr hpar hu₀
        (Ψ (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 1)))))
    (hK : IsPlanarKellerPair F₁ F₂)
    (hG₀ : G₀ ≠ 0)
    (hMF_G₂ : MvPolynomial.aeval ![F₁, F₂] M =
      G₀ ^ ((v₀ * p - u₀ * q).natDegree - max u₀.natDegree v₀.natDegree) * G₂)
    (hpull :
      let W₀ := u₀ * v₀.derivative - v₀ * u₀.derivative
      let m_uv := max u₀.natDegree v₀.natDegree
      let am := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
      φ.symm (am (Q_γ * G₀ ^ (W₀.natDegree - (m_uv - 1)))) =
        - am (X 0) * φ.symm (am (MvPolynomial.aeval ![F₁, F₂] M))) :
    ¬ IsUnit Q_γ := by
  intro hQ_unit
  let d := (v₀ * p - u₀ * q).natDegree
  let m_uv := max u₀.natDegree v₀.natDegree
  let W₀ := u₀ * v₀.derivative - v₀ * u₀.derivative
  let k := W₀.natDegree - (m_uv - 1)
  have hnu_prod := not_isUnit_Qgamma_mul_G0_pow_universal hwr hpar hu₀ φ Ψ hM hF₁ hF₂ hK k hpull
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hkz : k = 0 := by omega
    exact hnu_prod (by rw [hkz, pow_zero, mul_one]; exact hQ_unit)
  have hG₀_nu : ¬ IsUnit G₀ :=
    fun hGu => hnu_prod (hQ_unit.mul (hGu.pow k))
  obtain ⟨⟨hm_pos, _⟩, hW₀_add2, _, _, _⟩ :=
    exact_velocity_wronskian_degree_laws hwr hpar hu₀ hbez
  have hdm_ge2 : 2 ≤ d - m_uv := by dsimp only [d, m_uv, W₀, k] at hk_pos hW₀_add2 hm_pos ⊢; omega
  obtain ⟨π, hπ_irr, hπ_G₀⟩ := WfDvdMonoid.exists_irreducible_factor hG₀_nu hG₀
  have hsq_MF : Squarefree (MvPolynomial.aeval ![F₁, F₂] M) :=
    squarefree_aeval_of_squarefree hK hsqM
  have hπ_sq : π * π ∣ MvPolynomial.aeval ![F₁, F₂] M := by
    have h1 : π * π ∣ G₀ ^ 2 := by rw [sq]; exact mul_dvd_mul hπ_G₀ hπ_G₀
    have h2 : G₀ ^ 2 ∣ G₀ ^ (d - m_uv) := pow_dvd_pow G₀ hdm_ge2
    exact dvd_trans h1 (dvd_trans h2 ⟨G₂, hMF_G₂⟩)
  exact hπ_irr.not_isUnit (hsq_MF π hπ_sq)

/-- Core algebraically closed second-order tangential branch-contraction obstruction for arbitrary
two-sided Cremona pairs `(φ, Ψ) ∈ Cr₂(L) × Cr₂(L)` whose reduced inverse `(R₁ / M, R₂ / M)` has
`Squarefree M`. -/
private theorem allDepth_squarefree_denom_algClosed_obstruction
    {L : Type*} [Field L] [CharZero L] [IsAlgClosed L]
    {p q u₀ v₀ au bv : Polynomial L}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v₀ = q.derivative * u₀) (hu₀ : u₀ ≠ 0)
    (hbez : au * u₀ + bv * v₀ = 1)
    (φ Ψ : FractionRing (MvPolynomial (Fin 2) L) ≃ₐ[L] FractionRing (MvPolynomial (Fin 2) L))
    {M R₁ R₂ F₁ F₂ : MvPolynomial (Fin 2) L}
    (hM : M ≠ 0) (hsqM : Squarefree M)
    (hprim : ∀ d : MvPolynomial (Fin 2) L, d ∣ M → d ∣ R₁ → d ∣ R₂ → IsUnit d)
    (hΨ0 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
        (X 0)) =
      algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) R₁ /
        algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) M)
    (hΨ1 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
        (X 1)) =
      algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) R₂ /
        algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) M)
    (hF₁ : algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) F₁ =
      φ (sweepFieldEmbedding hwr hpar hu₀
        (Ψ (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 0)))))
    (hF₂ : algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) F₂ =
      φ (sweepFieldEmbedding hwr hpar hu₀
        (Ψ (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 1)))))
    (hK : IsPlanarKellerPair F₁ F₂) :
    ∃ (f : MvPolynomial (Fin 2) L) (w₀ : L),
      Irreducible f ∧ f ∣ numJac M R₁ R₂ ∧ ¬ (f ∣ M) ∧
      f ∣ R₁ - MvPolynomial.C (p.eval w₀) * M ∧
      f ∣ R₂ - MvPolynomial.C (q.eval w₀) * M ∧
      f * f ∣ MvPolynomial.C (v₀.eval w₀) * (R₁ - MvPolynomial.C (p.eval w₀) * M) -
        MvPolynomial.C (u₀.eval w₀) * (R₂ - MvPolynomial.C (q.eval w₀) * M) ∧
      f * f ∣ numJac M R₁ R₂ := by
  let am := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
  obtain ⟨W₁, G₀, hG₀, hrel_WG, hφ_w⟩ := exists_relPrime_div_rep (φ (am (X 1)))
  have hrel_GW : IsRelPrime G₀ W₁ := hrel_WG.symm
  obtain ⟨_, _, ⟨hW₀_lo, _⟩, _, _⟩ := exact_velocity_wronskian_degree_laws hwr hpar hu₀ hbez
  obtain ⟨G₂, Q₂, Q_γ, ⟨hMF_G₂, _⟩, ⟨hstar1, _⟩, _, hQ₂_pull, hdual_bal, hQ₂_GJ,
      ⟨hQ₂_W, hQγ_ne, _, _⟩, ⟨hcram_p, hcram_q⟩⟩ :=
    universal_reduced_sweepEliminant_cramer_bezout
      hwr hpar hu₀ hbez φ Ψ hM hΨ0 hΨ1 hF₁ hF₂ hK hG₀ hrel_GW hφ_w
  have hW₀_ne : u₀ * v₀.derivative - v₀ * u₀.derivative ≠ 0 :=
    velocity_wronskian_ne_zero hwr hpar hu₀
  have hpull_γ := reducedEliminant_Qgamma_pullback_eq φ hW₀_ne hW₀_lo hG₀ hφ_w hQ₂_W hQ₂_pull
  have hQγ_nu := not_isUnit_Qgamma_of_squarefree_denom
    hwr hpar hu₀ hbez φ Ψ hM hsqM hF₁ hF₂ hK hG₀ hMF_G₂ hpull_γ
  obtain ⟨π₀, hπ₀_irr, hπ₀_Q⟩ := WfDvdMonoid.exists_irreducible_factor hQγ_nu hQγ_ne
  have hrel_GQ₂ : IsRelPrime G₀ Q₂ :=
    (universal_reduced_sweepEliminant_squarefree_coprime
      hwr hpar hu₀ hbez hsqM hK hG₀ hrel_GW hMF_G₂ hstar1 hdual_bal hQ₂_GJ).1
  have hπ₀_G₀ : ¬ (π₀ ∣ G₀) :=
    fun h => hπ₀_irr.not_isUnit (hrel_GQ₂ h (hQ₂_W ▸ dvd_mul_of_dvd_right hπ₀_Q _))
  obtain ⟨_, f, w₀, hf_irr, hfJ, hfM, _, hfR₁, hfR₂, _, hfsq_T, hfsq_J⟩ :=
    allDepth_Qgamma_prime_secondOrder_tangential_contraction
      hwr hpar hu₀ hbez Ψ hM hprim hΨ0 hΨ1 hK hG₀ hMF_G₂ hQ₂_GJ hQ₂_W hcram_p hcram_q
      hπ₀_irr hπ₀_Q hπ₀_G₀
  exact ⟨f, w₀, hf_irr, hfJ, hfM, hfR₁, hfR₂, hfsq_T, hfsq_J⟩

/-- **All-Depth Exclusion of Squarefree-Denominator Rational Post-Cremona Maps Without Second-Order
Tangential Branch Contractions**. -/
theorem not_isPlanarKellerPair_of_allDepth_squarefree_denom_nonTangential
    {K : Type*} [Field K] [CharZero K] {p q u v : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0)
    (φ Ψ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    {M R₁ R₂ F₁ F₂ : MvPolynomial (Fin 2) K}
    (hM : M ≠ 0) (hsqM : Squarefree M)
    (hprim : ∀ d : MvPolynomial (Fin 2) K, d ∣ M → d ∣ R₁ → d ∣ R₂ → IsUnit d)
    (hΨ0 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)) =
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) R₁ /
        algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) M)
    (hΨ1 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1)) =
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) R₂ /
        algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) M)
    (hno_tan :
      let iKL := algebraMap K (AlgebraicClosure K)
      let ML := MvPolynomial.map iKL M
      let R₁L := MvPolynomial.map iKL R₁
      let R₂L := MvPolynomial.map iKL R₂
      ∀ (f : MvPolynomial (Fin 2) (AlgebraicClosure K)) (w₀ : AlgebraicClosure K),
        Irreducible f → ¬ (f ∣ ML) → f * f ∣ numJac ML R₁L R₂L →
        ¬ (f ∣ R₁L - MvPolynomial.C ((p.map iKL).eval w₀) * ML ∧
           f ∣ R₂L - MvPolynomial.C ((q.map iKL).eval w₀) * ML))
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
  have hML : MvPolynomial.map iKL M ≠ 0 :=
    fun h0 => hM (MvPolynomial.map_injective iKL iKL.injective (h0.trans (map_zero _).symm))
  have hsqML : Squarefree (MvPolynomial.map iKL M) :=
    squarefree_mvPoly_map_of_squarefree_charZero iKL hsqM
  have hprimL := isPrimTriple_mvPoly_map iKL hM hprim
  have hΨL : ∀ (j : Fin 2) (R : MvPolynomial (Fin 2) K),
      Ψ.symm (amK (X j)) = amK R / amK M →
        ΨL.symm (amL (X j)) = amL (MvPolynomial.map iKL R) / amL (MvPolynomial.map iKL M) := by
    intro j R hR
    have h1 : amL (X j) = baseChangeFracHom iKL (amK (X j)) := by
      rw [baseChangeFracHom_algebraMap, MvPolynomial.map_X]
    rw [h1, baseChangeCremona_symm_fracHom, hR, map_div₀,
      baseChangeFracHom_algebraMap, baseChangeFracHom_algebraMap]
  obtain ⟨f, w₀, hf_irr, _, hfM, hfR₁, hfR₂, _, hfsq_J⟩ :=
    allDepth_squarefree_denom_algClosed_obstruction
      hwrL hpar₀ hu₀ hbez φL' ΨL hML hsqML hprimL (hΨL 0 R₁ hΨ0) (hΨL 1 R₂ hΨ1) hFL₁ hFL₂ hKL
  exact hno_tan f w₀ hf_irr hfM hfsq_J ⟨hfR₁, hfR₂⟩

/-- **Unconditional All-Depth Exclusion of Rational Post-Cremona Maps with `Squarefree M` and
`Squarefree (numJac M R₁ R₂)`**. -/
theorem not_isPlanarKellerPair_of_allDepth_squarefree_denom_and_numJac
    {K : Type*} [Field K] [CharZero K] {p q u v : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0)
    (φ Ψ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    {M R₁ R₂ F₁ F₂ : MvPolynomial (Fin 2) K}
    (hM : M ≠ 0) (hsqM : Squarefree M) (hsqJ : Squarefree (numJac M R₁ R₂))
    (hprim : ∀ d : MvPolynomial (Fin 2) K, d ∣ M → d ∣ R₁ → d ∣ R₂ → IsUnit d)
    (hΨ0 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)) =
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) R₁ /
        algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) M)
    (hΨ1 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1)) =
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) R₂ /
        algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) M)
    (hF₁ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₁ =
      φ (sweepFieldEmbedding hwr hpar hu
        (Ψ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)))))
    (hF₂ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₂ =
      φ (sweepFieldEmbedding hwr hpar hu
        (Ψ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1))))) :
    ¬ IsPlanarKellerPair F₁ F₂ := by
  refine not_isPlanarKellerPair_of_allDepth_squarefree_denom_nonTangential
    hwr hpar hu φ Ψ hM hsqM hprim hΨ0 hΨ1 ?_ hF₁ hF₂
  intro iKL ML R₁L R₂L f _ hf_irr _ hfsq_J _
  have hsqJL : Squarefree (numJac ML R₁L R₂L) := by
    dsimp only [ML, R₁L, R₂L]
    rw [numJac_map_ringHom]
    exact squarefree_mvPoly_map_of_squarefree_charZero iKL hsqJ
  exact absurd (hsqJL f hfsq_J) hf_irr.not_isUnit

/-! ### 5. Multi-Stage Bivariate-Pole Rational Post-Cremona Witness `τ ∘ (+1, +1) ∘ τ` -/

/-- **Two-Stage Inversion–Translation–Inversion Rational Plane Cremona Transformation**:
`Ψ_isi = (τ ∘ TS ∘ τ)⁻¹ ∈ Cr₂(K)` (`M = (u₁ + 1)(u₂ + 1)`, `R₁ = u₁(u₂ + 1)`, `R₂ = u₂(u₁ + 1)`). -/
noncomputable def twoStageInversionShiftInversionCremona (K : Type*) [Field K] :
    FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K) :=
  let τ := laurentMonomialCremona K (-1) 0 0 (-1) (Or.inl (by norm_num))
  ((τ.trans (cremonaOfPolyAut (speyerDiagonalTranslationAut K))).trans τ).symm

private theorem isRelPrime_X0_add_one_X1_add_one {K : Type*} [Field K] :
    IsRelPrime (X 0 + 1 : MvPolynomial (Fin 2) K) (X 1 + 1) := by
  intro d hd0 hd1
  by_contra hnu
  let L := AlgebraicClosure K
  let ι : K →+* L := algebraMap K L
  have hd_ne : d ≠ 0 := by
    rintro rfl
    have hev := congrArg (MvPolynomial.aeval ![(0 : K), 0]) (zero_dvd_iff.mp hd0); simp at hev
  have hdL_ne : MvPolynomial.map ι d ≠ 0 :=
    fun h0 => hd_ne (MvPolynomial.map_injective ι ι.injective (h0.trans (map_zero _).symm))
  have hdL_nu : ¬ IsUnit (MvPolynomial.map ι d) := by
    intro hu
    rw [MvPolynomial.isUnit_iff_eq_C_of_isReduced] at hu
    rcases hu with ⟨_, _, hc_eq⟩
    have hd_C : d = MvPolynomial.C (MvPolynomial.constantCoeff d) := by
      apply MvPolynomial.map_injective ι ι.injective
      rw [hc_eq, MvPolynomial.map_C]
      have hc0 := congrArg MvPolynomial.constantCoeff hc_eq
      rw [MvPolynomial.constantCoeff_map, MvPolynomial.constantCoeff_C] at hc0
      rw [← hc0]
    exact hnu (hd_C ▸ (Ne.isUnit (fun h0 => hd_ne (by rw [hd_C, h0, map_zero]))).map MvPolynomial.C)
  obtain ⟨π, hπ_irr, hπ_d⟩ := WfDvdMonoid.exists_irreducible_factor hdL_nu hdL_ne
  have hπ0 : π ∣ (X 0 : MvPolynomial (Fin 2) L) - MvPolynomial.C (-1 : L) := by
    have hm : MvPolynomial.map ι (X 0 + 1 : MvPolynomial (Fin 2) K) = X 0 - MvPolynomial.C (-1 : L) := by
      simp [map_neg, sub_neg_eq_add]
    rw [← hm]; exact dvd_trans hπ_d (map_dvd (MvPolynomial.map ι) hd0)
  have hπ1 : π ∣ (X 1 : MvPolynomial (Fin 2) L) - MvPolynomial.C (-1 : L) := by
    have hm : MvPolynomial.map ι (X 1 + 1 : MvPolynomial (Fin 2) K) = X 1 - MvPolynomial.C (-1 : L) := by
      simp [map_neg, sub_neg_eq_add]
    rw [← hm]; exact dvd_trans hπ_d (map_dvd (MvPolynomial.map ι) hd1)
  have hjb := dvd_jacobianBracket_of_dvd_sub_C hπ0 hπ1
  have hjb1 : jacobianBracket (X 0 : MvPolynomial (Fin 2) L) (X 1) = 1 := by
    unfold jacobianBracket; simp [pderiv_X]
  exact hπ_irr.not_isUnit (isUnit_of_dvd_one (hjb1 ▸ hjb))

private theorem inv_add_one_inv {F : Type*} [Field F] {z : F} (hz : z ≠ 0) :
    (z⁻¹ + 1)⁻¹ = z / (z + 1) := by
  have h1 : z⁻¹ + 1 = (z + 1) / z := by field_simp; ring
  rw [h1, inv_div]

private theorem witness_poly_props {K : Type*} [Field K] :
    let M : MvPolynomial (Fin 2) K := (X 0 + 1) * (X 1 + 1)
    let R₁ : MvPolynomial (Fin 2) K := X 0 * (X 1 + 1)
    let R₂ : MvPolynomial (Fin 2) K := X 1 * (X 0 + 1)
    M ≠ 0 ∧ ¬ IsUnit M ∧ Squarefree M ∧ numJac M R₁ R₂ = M ∧
    (∀ d : MvPolynomial (Fin 2) K, d ∣ M → d ∣ R₁ → d ∣ R₂ → IsUnit d) := by
  intro M R₁ R₂
  have hrel01 : IsRelPrime (X 0 + 1 : MvPolynomial (Fin 2) K) (X 1 + 1) :=
    isRelPrime_X0_add_one_X1_add_one
  have hp00 : pderiv (0 : Fin 2) (X 0 : MvPolynomial (Fin 2) K) = 1 := by simp [pderiv_X]
  have hp11 : pderiv (1 : Fin 2) (X 1 : MvPolynomial (Fin 2) K) = 1 := by simp [pderiv_X]
  have hp01 : pderiv (0 : Fin 2) (X 1 : MvPolynomial (Fin 2) K) = 0 := by simp [pderiv_X]
  have hp10 : pderiv (1 : Fin 2) (X 0 : MvPolynomial (Fin 2) K) = 0 := by simp [pderiv_X]
  have hsqM : Squarefree M := by
    intro r hr
    rcases hr with ⟨s, hs⟩
    have hr_d : ∀ idx : Fin 2, r ∣ pderiv idx M := fun idx => by
      rw [hs, Derivation.leibniz, Derivation.leibniz]; simp only [smul_eq_mul]
      exact ⟨(pderiv idx r * 2) * s + r * pderiv idx s, by ring⟩
    have hd0 : pderiv (0 : Fin 2) M = X 1 + 1 := by
      dsimp only [M]; simp only [map_add, Derivation.leibniz, pderiv_one, hp00, hp01, smul_eq_mul]; ring
    have hd1 : pderiv (1 : Fin 2) M = X 0 + 1 := by
      dsimp only [M]; simp only [map_add, Derivation.leibniz, pderiv_one, hp11, hp10, smul_eq_mul]; ring
    exact hrel01 (hd1 ▸ hr_d 1) (hd0 ▸ hr_d 0)
  have hM_ne : M ≠ 0 := fun h0 => not_squarefree_zero (h0 ▸ hsqM)
  have hM_nu : ¬ IsUnit M := by
    intro hu
    rcases exists_eq_C_of_isUnit_mvPoly hu with ⟨c, hc_ne, hc_eq⟩
    have hev := congrArg (MvPolynomial.aeval ![(-1 : K), 0]) hc_eq
    simp [M] at hev; exact hc_ne hev.symm
  have hJ_eq : numJac M R₁ R₂ = M := by
    dsimp only [M, R₁, R₂]; unfold numJac jacobianBracket
    simp only [map_add, Derivation.leibniz, pderiv_one, hp00, hp11, hp01, hp10, smul_eq_mul]; ring
  have hprim : ∀ d : MvPolynomial (Fin 2) K, d ∣ M → d ∣ R₁ → d ∣ R₂ → IsUnit d := by
    intro d hdM hdR₁ hdR₂
    have h0 : (X 0 + 1 : MvPolynomial (Fin 2) K) = M - R₂ := by dsimp only [M, R₂]; ring
    have h1 : (X 1 + 1 : MvPolynomial (Fin 2) K) = M - R₁ := by dsimp only [M, R₁]; ring
    exact hrel01 (h0 ▸ dvd_sub hdM hdR₂) (h1 ▸ dvd_sub hdM hdR₁)
  exact ⟨hM_ne, hM_nu, hsqM, hJ_eq, hprim⟩

/-- **Satisfiability & Separation Witness (`twoStageInversionShiftInversionCremona_witness`)**. -/
theorem twoStageInversionShiftInversionCremona_witness {K : Type*} [Field K] [CharZero K] :
    let am := algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
    let Ψ := twoStageInversionShiftInversionCremona K
    let M : MvPolynomial (Fin 2) K := (X 0 + 1) * (X 1 + 1)
    let R₁ : MvPolynomial (Fin 2) K := X 0 * (X 1 + 1)
    let R₂ : MvPolynomial (Fin 2) K := X 1 * (X 0 + 1)
    M ≠ 0 ∧ ¬ IsUnit M ∧ Squarefree M ∧
    numJac M R₁ R₂ = M ∧ Squarefree (numJac M R₁ R₂) ∧
    (∀ d : MvPolynomial (Fin 2) K, d ∣ M → d ∣ R₁ → d ∣ R₂ → IsUnit d) ∧
    Ψ.symm (am (X 0)) = am R₁ / am M ∧
    Ψ.symm (am (X 1)) = am R₂ / am M := by
  intro am Ψ M R₁ R₂
  obtain ⟨hM_ne, hM_nu, hsqM, hJ_eq, hprim⟩ := witness_poly_props (K := K)
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 2) K)
    (FractionRing (MvPolynomial (Fin 2) K))
  let τ := laurentMonomialCremona K (-1) 0 0 (-1) (Or.inl (by norm_num))
  let TS := speyerDiagonalTranslationAut K
  have hX0F : am (X 0) ≠ 0 :=
    fun h0 => MvPolynomial.X_ne_zero (0 : Fin 2) (hinj (h0.trans (map_zero am).symm))
  have hX1F : am (X 1) ≠ 0 :=
    fun h0 => MvPolynomial.X_ne_zero (1 : Fin 2) (hinj (h0.trans (map_zero am).symm))
  have hX01F : am (X 0 + 1) ≠ 0 := fun h0 => by
    have hev := congrArg (MvPolynomial.aeval ![(0 : K), 0]) (hinj (h0.trans (map_zero am).symm)); simp at hev
  have hX11F : am (X 1 + 1) ≠ 0 := fun h0 => by
    have hev := congrArg (MvPolynomial.aeval ![(0 : K), 0]) (hinj (h0.trans (map_zero am).symm)); simp at hev
  have hτ0 : τ (am (X 0)) = (am (X 0))⁻¹ := by
    simpa using laurentMonomialCremona_X_zero K (-1) 0 0 (-1) (Or.inl (by norm_num))
  have hτ1 : τ (am (X 1)) = (am (X 1))⁻¹ := by
    simpa using laurentMonomialCremona_X_one K (-1) 0 0 (-1) (Or.inl (by norm_num))
  have hΨ0 : Ψ.symm (am (X 0)) = am R₁ / am M := by
    change τ (cremonaOfPolyAut TS (τ (am (X 0)))) = am R₁ / am M
    rw [hτ0, map_inv₀, cremonaOfPolyAut_algebraMap]
    have hTS0 : TS (X 0) = X 0 + 1 := by simp [TS, speyerDiagonalTranslationAut]
    rw [hTS0, map_inv₀, RingHom.map_add am, RingHom.map_one am, map_add τ, map_one τ]
    change (τ (am (X 0)) + 1)⁻¹ = am R₁ / am M
    rw [hτ0, inv_add_one_inv hX0F, ← RingHom.map_one am, ← RingHom.map_add am]
    dsimp only [R₁, M]; rw [map_mul am, map_mul am, mul_div_mul_right _ _ hX11F]
  have hΨ1 : Ψ.symm (am (X 1)) = am R₂ / am M := by
    change τ (cremonaOfPolyAut TS (τ (am (X 1)))) = am R₂ / am M
    rw [hτ1, map_inv₀, cremonaOfPolyAut_algebraMap]
    have hTS1 : TS (X 1) = X 1 + 1 := by simp [TS, speyerDiagonalTranslationAut]
    rw [hTS1, map_inv₀, RingHom.map_add am, RingHom.map_one am, map_add τ, map_one τ]
    change (τ (am (X 1)) + 1)⁻¹ = am R₂ / am M
    rw [hτ1, inv_add_one_inv hX1F, ← RingHom.map_one am, ← RingHom.map_add am]
    dsimp only [R₂, M]
    rw [map_mul am, map_mul am, mul_comm (am (X 0 + 1)) (am (X 1 + 1)), mul_div_mul_right _ _ hX01F]
  exact ⟨hM_ne, hM_nu, hsqM, hJ_eq, hJ_eq ▸ hsqM, hprim, hΨ0, hΨ1⟩

/-- **Unconditional Exclusion of the Two-Stage Rational Post-Cremona Map `τ ∘ (+1, +1) ∘ τ`**. -/
theorem not_isPlanarKellerPair_of_arbitrary_preCremona_twoStageInversionShiftInversionPost
    {K : Type*} [Field K] [CharZero K]
    {p q u v : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0)
    (φ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    {F₁ F₂ : MvPolynomial (Fin 2) K}
    (hF₁ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₁ =
      φ (sweepFieldEmbedding hwr hpar hu
        (twoStageInversionShiftInversionCremona K
          (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)))))
    (hF₂ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₂ =
      φ (sweepFieldEmbedding hwr hpar hu
        (twoStageInversionShiftInversionCremona K
          (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1))))) :
    ¬ IsPlanarKellerPair F₁ F₂ := by
  obtain ⟨hM_ne, _, hsqM, _, hsqJ, hprim, hΨ0, hΨ1⟩ :=
    twoStageInversionShiftInversionCremona_witness (K := K)
  exact not_isPlanarKellerPair_of_allDepth_squarefree_denom_and_numJac
    hwr hpar hu φ (twoStageInversionShiftInversionCremona K)
    hM_ne hsqM hsqJ hprim hΨ0 hΨ1 hF₁ hF₂

end

end TruthMines.PlanarJacobianCremona
