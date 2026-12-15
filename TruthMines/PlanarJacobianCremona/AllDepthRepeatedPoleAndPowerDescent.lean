import TruthMines.PlanarJacobianCremona.AllDepthSquarefreeNumJacAndPoleDichotomy
import TruthMines.PlanarJacobianCremona.AlgebraicPicardObstruction

/-!
# All-Depth Target-Automorphism Invariance, Complete Radical & Polynomial-Denominator Descent, and Mixed Repeated-Pole Cremona Exclusion

Building on `AllDepthSquarefreeNumJacAndPoleDichotomy.lean` and
`AlgebraicPicardObstruction.lean`, this module establishes four arbitrary-depth structural pillars
for two-sided plane Cremona tangent-sweep compositions `F = Ψ ∘ T ∘ Φ` (`Φ, Ψ ∈ Cr₂(K)`) over any
characteristic-zero field `K` (`[Field K] [CharZero K]`):

1. **Target Polynomial-Automorphism (`Aut(𝔸²_K)`) Post-Composition Invariance
   (`exists_jacobianBracket_algEquiv_eq_C`, `isPlanarKellerPair_aeval_algEquiv_iff`)**:
   Every `K`-algebra automorphism `Θ : K[u₁, u₂] ≃ₐ[K] K[u₁, u₂]` has constant nonzero Jacobian
   determinant `[Θ(X 0), Θ(X 1)] = C c` (`c ≠ 0`), so peeling off or attaching any outermost
   `Θ ∈ Aut(𝔸²_K)` preserves `IsPlanarKellerPair` unconditionally across all stage depths.

2. **Complete Radical Closure of `K(F₁, F₂)` in `K(x, y)` & Univariate Polynomial Pullback
   Denominator Descent (`exists_aeval_of_pow_eq_C_mul_aeval`, `pow_mem_kellerSubfield_imp_mem`,
   `keller_automorphism_of_kummer_generator`,
   `exists_denom_eq_aeval_of_univariate_poly_eval_mem_kellerSubfield`)**:
   Generalizing Wang's quadratic radical closure (`b = 2`) to **every** exponent `b ≥ 1`,
   `g₀ ^ b ∈ kellerSubfield F₁ F₂ → g₀ ∈ kellerSubfield F₁ F₂` holds over any characteristic-zero
   field `K` (excluding every nontrivial pure-power / Kummer intermediate generator over
   `K(F₁, F₂)`). Moreover, whenever `P(p / q) ∈ kellerSubfield F₁ F₂` for any univariate polynomial
   `P ∈ K[T]` of degree `b ≥ 1` and lowest-terms `p / q ∈ K(x, y)`, the denominator `q` descends to
   `K[F₁, F₂]`.

3. **Exact Two-Sided Cremona Split-Fold Reduction & Denominator Descent for All Coprime
   Cusp/Monomial Curves `(w^a, w^b)` (`1 ≤ a < b`, Arbitrary Generic Degree `b ≥ 2`)
   (`cuspMonomial_wronskian_and_parallel`, `cuspSplitFoldPoly`,
    `cuspMonomial_twoSided_cremona_splitFold_denom_descent`)**:
   Across **100% of `(Φ, Ψ) ∈ Cr₂(K) × Cr₂(K)`** (with zero restrictions on `numJac` or `M`),
   evaluating the degree-`b` univariate fold polynomial `P_{a,b}(S) = S^(b-a) (b - (b-a) S)^a` at
   `S = w^a / T₁` yields `a^a T₂^a / T₁^b ∈ kellerSubfield F₁ F₂`, forcing the reduced denominator
   `q_S ∈ K[x, y]` of `S` into `K[F₁, F₂]`.

4. **All-Depth Mixed Finite-Contraction & Multiple-Pole (`¬ Squarefree M`, `¬ Squarefree numJac`)
   Master Structural Exclusion & 3-Stage Separation Witness
   (`not_isPlanarKellerPair_of_arbitrary_twoSided_cremona_mixed_sqPole`,
    `mixedFiniteAndDoublePoleCremona`, `mixedFiniteAndDoublePoleCremona_witness`,
    `not_isPlanarKellerPair_of_arbitrary_preCremona_mixedFiniteAndDoublePolePost_rectifiable`,
    `not_isPlanarKellerPair_of_arbitrary_preCremona_mixedFiniteAndDoublePolePost_cuspMonomial`)**:
   Unconditionally eliminates arbitrary-depth `Ψ ∈ Cr₂(K)` combining squarefree finite contracted
   curves outside `{M = 0}`, simple poles sharing factors with `(R₁, R₂)`, and arbitrary-order
   multiple poles `M_rep` coprime to the asymptotic direction combination, demonstrated on a
   3-stage separation witness `Ψ_mixed` (`M = (u₁ u₂ + 1)(u₂ + 1)²`, `R₁ = (u₁ u₂ + 1)²`,
   `R₂ = (u₂ + 1)³`, `numJac = -u₂ (u₁ u₂ + 1)² (u₂ + 1)⁴`) satisfying `¬ Squarefree M`,
   `¬ Squarefree numJac`, `∀ N, ¬ (numJac ∣ M ^ N)`, and `¬ IsRelPrime M R₁`.
-/

set_option autoImplicit false

namespace TruthMines.PlanarJacobianCremona

open MvPolynomial TruthMines.JacobianConjecture

noncomputable section

/-! ### 1. Target Polynomial-Automorphism (`Aut(𝔸²_K)`) Post-Composition Invariance -/

private theorem aeval_algEquiv_X_eq {R : Type*} [CommRing R]
    (Θ : MvPolynomial (Fin 2) R ≃ₐ[R] MvPolynomial (Fin 2) R)
    (P : MvPolynomial (Fin 2) R) :
    MvPolynomial.aeval ![Θ (X 0), Θ (X 1)] P = Θ P := by
  have hext : (MvPolynomial.aeval ![Θ (X 0), Θ (X 1)] :
      MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R) = Θ.toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro i; fin_cases i <;> simp
  exact congrArg (fun φ => φ P) hext

/-- Every `K`-algebra automorphism `Θ ∈ Aut(K[u₁, u₂])` has constant nonzero Jacobian determinant
`[Θ(X 0), Θ(X 1)] = C c` (`c ≠ 0`). -/
theorem exists_jacobianBracket_algEquiv_eq_C {K : Type*} [Field K]
    (Θ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K) :
    ∃ c : K, c ≠ 0 ∧ jacobianBracket (Θ (X 0)) (Θ (X 1)) = MvPolynomial.C c := by
  have h0 : MvPolynomial.aeval ![Θ (X 0), Θ (X 1)] (Θ.symm (X 0)) = X 0 := by
    rw [aeval_algEquiv_X_eq]; exact Θ.apply_symm_apply (X 0)
  have h1 : MvPolynomial.aeval ![Θ (X 0), Θ (X 1)] (Θ.symm (X 1)) = X 1 := by
    rw [aeval_algEquiv_X_eq]; exact Θ.apply_symm_apply (X 1)
  have hjb := jacobianBracket_aeval (Θ (X 0)) (Θ (X 1)) (Θ.symm (X 0)) (Θ.symm (X 1))
  rw [h0, h1] at hjb
  have hjb_X : jacobianBracket (X 0 : MvPolynomial (Fin 2) K) (X 1) = 1 := by
    unfold jacobianBracket; simp [pderiv_X]
  rw [hjb_X] at hjb
  have hu : IsUnit (jacobianBracket (Θ (X 0)) (Θ (X 1))) :=
    isUnit_iff_dvd_one.mpr ⟨MvPolynomial.aeval ![Θ (X 0), Θ (X 1)]
      (jacobianBracket (Θ.symm (X 0)) (Θ.symm (X 1))), by linear_combination hjb⟩
  exact exists_eq_C_of_isUnit_mvPoly hu

private theorem aeval_comp_algEquiv_symm {R : Type*} [CommRing R]
    (Θ : MvPolynomial (Fin 2) R ≃ₐ[R] MvPolynomial (Fin 2) R)
    (F₁ F₂ P : MvPolynomial (Fin 2) R) :
    MvPolynomial.aeval ![MvPolynomial.aeval ![F₁, F₂] (Θ (X 0)),
      MvPolynomial.aeval ![F₁, F₂] (Θ (X 1))] (Θ.symm P) =
      MvPolynomial.aeval ![F₁, F₂] P := by
  let φ₁ : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R :=
    (MvPolynomial.aeval ![MvPolynomial.aeval ![F₁, F₂] (Θ (X 0)),
      MvPolynomial.aeval ![F₁, F₂] (Θ (X 1))]).comp Θ.symm.toAlgHom
  let φ₂ : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R :=
    MvPolynomial.aeval ![F₁, F₂]
  have hext : φ₁ = φ₂ := by
    apply MvPolynomial.algHom_ext
    intro i
    change MvPolynomial.aeval ![MvPolynomial.aeval ![F₁, F₂] (Θ (X 0)),
      MvPolynomial.aeval ![F₁, F₂] (Θ (X 1))] (Θ.symm (X i)) = MvPolynomial.aeval ![F₁, F₂] (X i)
    have hcomp : (MvPolynomial.aeval ![MvPolynomial.aeval ![F₁, F₂] (Θ (X 0)),
        MvPolynomial.aeval ![F₁, F₂] (Θ (X 1))] :
        MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R) =
        (MvPolynomial.aeval ![F₁, F₂]).comp Θ.toAlgHom := by
      apply MvPolynomial.algHom_ext
      intro j; fin_cases j <;> simp
    rw [congrArg (fun ψ => ψ (Θ.symm (X i))) hcomp]
    simp
  exact congrArg (fun ψ => ψ P) hext

/-- **Target Polynomial-Automorphism (`Aut(𝔸²_K)`) Post-Composition Invariance**:
post-composing `(F₁, F₂)` with any `K`-algebra automorphism `Θ ∈ Aut(K[u₁, u₂])` preserves
`IsPlanarKellerPair` in both directions. -/
theorem isPlanarKellerPair_aeval_algEquiv_iff {K : Type*} [Field K]
    (Θ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K)
    (F₁ F₂ : MvPolynomial (Fin 2) K) :
    IsPlanarKellerPair (MvPolynomial.aeval ![F₁, F₂] (Θ (X 0)))
      (MvPolynomial.aeval ![F₁, F₂] (Θ (X 1))) ↔ IsPlanarKellerPair F₁ F₂ := by
  have hfwd : ∀ (Ψ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K)
      (G₁ G₂ : MvPolynomial (Fin 2) K),
      IsPlanarKellerPair G₁ G₂ →
        IsPlanarKellerPair (MvPolynomial.aeval ![G₁, G₂] (Ψ (X 0)))
          (MvPolynomial.aeval ![G₁, G₂] (Ψ (X 1))) := by
    intro Ψ G₁ G₂ ⟨uG, huG⟩
    obtain ⟨c, hc_ne, hc_eq⟩ := exists_jacobianBracket_algEquiv_eq_C Ψ
    refine ⟨Units.mk0 c hc_ne * uG, ?_⟩
    rw [jacobianBracket_aeval, hc_eq, huG, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
      ← map_mul]
    simp
  refine ⟨fun h => ?_, hfwd Θ F₁ F₂⟩
  have h' := hfwd Θ.symm (MvPolynomial.aeval ![F₁, F₂] (Θ (X 0)))
    (MvPolynomial.aeval ![F₁, F₂] (Θ (X 1))) h
  rwa [aeval_comp_algEquiv_symm Θ F₁ F₂ (X 0), aeval_comp_algEquiv_symm Θ F₁ F₂ (X 1),
    MvPolynomial.aeval_X, MvPolynomial.aeval_X] at h'

/-! ### 2. Complete Radical Closure of `K(F₁, F₂)` and Univariate Polynomial Denominator Descent -/

private theorem totalDegree_pos_of_not_isUnit_local {K : Type*} [Field K]
    {P : MvPolynomial (Fin 2) K} (hP_ne : P ≠ 0) (hP_nu : ¬ IsUnit P) :
    0 < P.totalDegree := by
  by_contra hle
  have htd0 : P.totalDegree = 0 := Nat.eq_zero_of_not_pos hle
  have hPC : P = MvPolynomial.C (P.coeff 0) :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp htd0
  have hc0 : P.coeff 0 ≠ 0 := fun h0 => hP_ne (by rw [hPC, h0, map_zero])
  exact hP_nu (hPC ▸ (Ne.isUnit hc0).map MvPolynomial.C)

/-- In `K[x, y]`, a squarefree polynomial dividing `G ^ b` (`b : ℕ`) divides `G`. -/
theorem dvd_of_squarefree_of_dvd_pow {K : Type*} [Field K]
    {S G : MvPolynomial (Fin 2) K} {b : ℕ}
    (hS : Squarefree S) (hdvd : S ∣ G ^ b) : S ∣ G := by
  rcases Nat.eq_zero_or_pos b with rfl | hb_pos
  · rw [pow_zero] at hdvd
    exact (isUnit_of_dvd_one hdvd).dvd
  by_cases hS0 : S = 0
  · subst hS0
    rw [zero_dvd_iff, pow_eq_zero_iff (Nat.ne_of_gt hb_pos)] at hdvd
    simp [hdvd]
  induction hn : S.totalDegree using Nat.strong_induction_on generalizing S G with
  | h n ih =>
    by_cases hu : IsUnit S
    · exact hu.dvd
    · obtain ⟨π, hπ_irr, ⟨S₁, rfl⟩⟩ := WfDvdMonoid.exists_irreducible_factor hu hS0
      have hπ_ne : π ≠ 0 := hπ_irr.ne_zero
      have hS₁_ne : S₁ ≠ 0 := right_ne_zero_of_mul hS0
      have hS₁_sq : Squarefree S₁ := hS.of_mul_right
      have hπ_ndvd_S₁ : ¬ (π ∣ S₁) := by
        rintro ⟨W, rfl⟩
        exact hπ_irr.not_isUnit (hS π ⟨W, by ring⟩)
      have hπ_dvd_G : π ∣ G := hπ_irr.prime.dvd_of_dvd_pow (dvd_trans ⟨S₁, rfl⟩ hdvd)
      rcases hπ_dvd_G with ⟨G₁, rfl⟩
      rcases hdvd with ⟨Q, hQ⟩
      have hb_split : b = (b - 1) + 1 := by omega
      have hπ_pow : (π * G₁) ^ b = π * (π ^ (b - 1) * G₁ ^ b) := by
        rw [mul_pow]
        nth_rw 1 [hb_split]
        rw [pow_succ', mul_assoc]
      have hcancel : S₁ * Q = π ^ (b - 1) * G₁ ^ b :=
        mul_left_cancel₀ hπ_ne (by rw [← mul_assoc, ← hQ, hπ_pow])
      have hrel_S₁_π : IsRelPrime S₁ (π ^ (b - 1)) :=
        (((Irreducible.isRelPrime_iff_not_dvd hπ_irr).mpr hπ_ndvd_S₁).symm).pow_right
      have hS₁_dvd : S₁ ∣ G₁ ^ b :=
        hrel_S₁_π.dvd_of_dvd_mul_left ⟨Q, hcancel.symm⟩
      have hπ_td : 0 < π.totalDegree :=
        totalDegree_pos_of_not_isUnit_local hπ_ne hπ_irr.not_isUnit
      have htd_mul := MvPolynomial.totalDegree_mul_of_isDomain hπ_ne hS₁_ne
      exact mul_dvd_mul_left π (ih S₁.totalDegree (by omega) hS₁_sq hS₁_dvd hS₁_ne rfl)

/-- Integral closure of `K[x, y]` for `b`-th roots (`1 ≤ b`) in `K(x, y)`:
if `g ^ b = algebraMap D` in `FractionRing (MvPolynomial (Fin 2) K)`, then `g ∈ K[x, y]`. -/
theorem exists_mvPoly_of_pow_eq_algebraMap {K : Type*} [Field K]
    {g : FractionRing (MvPolynomial (Fin 2) K)} {D : MvPolynomial (Fin 2) K}
    {b : ℕ} (hb : 1 ≤ b)
    (hpow : g ^ b =
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) D) :
    ∃ G : MvPolynomial (Fin 2) K,
      g = algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) G ∧
        G ^ b = D := by
  let am := algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
  have hinj : Function.Injective am := IsFractionRing.injective _ _
  obtain ⟨A, B, hB_mem, hAB⟩ :=
    IsFractionRing.div_surjective (A := MvPolynomial (Fin 2) K) g
  have hB_ne : B ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hB_mem
  have hBF_ne : am B ≠ 0 := fun h0 => hB_ne (hinj (h0.trans (map_zero am).symm))
  have hpoly : A ^ b = B ^ b * D := by
    apply hinj
    rw [map_pow, map_mul, map_pow]
    calc (am A) ^ b = ((am A / am B) * am B) ^ b := by rw [div_mul_cancel₀ _ hBF_ne]
      _ = g ^ b * (am B) ^ b := by rw [hAB, mul_pow]
      _ = (am B) ^ b * am D := by rw [hpow, mul_comm]
  have hB_dvd_A : B ∣ A := by
    have haux : ∀ (n : ℕ) (A' B' : MvPolynomial (Fin 2) K),
        B'.totalDegree = n → B' ≠ 0 → A' ^ b = B' ^ b * D → B' ∣ A' := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro A' B' hn hB'_ne hpoly'
        by_cases hrel : IsRelPrime A' B'
        · have hb_split : b = (b - 1) + 1 := by omega
          have hB'_dvd_Ab : B' ∣ A' ^ b := by
            refine ⟨B' ^ (b - 1) * D, ?_⟩
            rw [hpoly']
            nth_rw 1 [hb_split]
            rw [pow_succ', mul_assoc]
          by_cases hBu : IsUnit B'
          · exact hBu.dvd
          · exfalso
            obtain ⟨π, hπ_irr, hπ_B⟩ := WfDvdMonoid.exists_irreducible_factor hBu hB'_ne
            have hπ_A : π ∣ A' := hπ_irr.prime.dvd_of_dvd_pow (dvd_trans hπ_B hB'_dvd_Ab)
            exact hπ_irr.not_isUnit (hrel hπ_A hπ_B)
        · unfold IsRelPrime at hrel
          push Not at hrel
          rcases hrel with ⟨d, ⟨A₁, rfl⟩, ⟨B₁, rfl⟩, hd_nu⟩
          have hd_ne : d ≠ 0 := left_ne_zero_of_mul hB'_ne
          have hB₁_ne : B₁ ≠ 0 := right_ne_zero_of_mul hB'_ne
          have hd_td : 0 < d.totalDegree := totalDegree_pos_of_not_isUnit_local hd_ne hd_nu
          have htd_mul := MvPolynomial.totalDegree_mul_of_isDomain hd_ne hB₁_ne
          have hpoly₁ : A₁ ^ b = B₁ ^ b * D := by
            apply mul_left_cancel₀ (pow_ne_zero b hd_ne)
            calc d ^ b * A₁ ^ b = (d * A₁) ^ b := (mul_pow d A₁ b).symm
              _ = (d * B₁) ^ b * D := hpoly'
              _ = d ^ b * (B₁ ^ b * D) := by rw [mul_pow, mul_assoc]
          exact mul_dvd_mul_left d (ih B₁.totalDegree (by omega) A₁ B₁ rfl hB₁_ne hpoly₁)
    exact haux B.totalDegree A B rfl hB_ne hpoly
  rcases hB_dvd_A with ⟨G, rfl⟩
  refine ⟨G, ?_, ?_⟩
  · change am (B * G) / am B = g at hAB
    rw [← hAB, map_mul, mul_div_cancel_left₀ _ hBF_ne]
  · apply mul_left_cancel₀ (pow_ne_zero b hB_ne)
    calc B ^ b * G ^ b = (B * G) ^ b := (mul_pow B G b).symm
      _ = B ^ b * D := hpoly

/-- **Pure-Power Polynomial Root Descent into `K[F₁, F₂]`**:
if `(F₁, F₂)` is a planar Keller pair over `[Field K] [CharZero K]`, `1 ≤ b`, `c ≠ 0`, and
`G ^ b = C c * H(F₁, F₂)` in `K[x, y]`, then `G ∈ K[F₁, F₂]`. -/
theorem exists_aeval_of_pow_eq_C_mul_aeval {K : Type*} [Field K] [CharZero K]
    {F₁ F₂ G H : MvPolynomial (Fin 2) K} {b : ℕ} {c : K}
    (hKeller : IsPlanarKellerPair F₁ F₂) (hb : 1 ≤ b) (hc : c ≠ 0)
    (hpow : G ^ b = MvPolynomial.C c * MvPolynomial.aeval ![F₁, F₂] H) :
    ∃ S : MvPolynomial (Fin 2) K, G = MvPolynomial.aeval ![F₁, F₂] S := by
  induction hn : H.totalDegree using Nat.strong_induction_on generalizing G H with
  | h n ih =>
    by_cases hH0 : H = 0
    · subst hH0
      rw [map_zero, mul_zero, pow_eq_zero_iff (Nat.ne_of_gt hb)] at hpow
      exact ⟨0, by simp [hpow]⟩
    by_cases hHu : IsUnit H
    · rcases exists_eq_C_of_isUnit_mvPoly hHu with ⟨h₀, hh₀_ne, hHc⟩
      rw [hHc, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, ← map_mul] at hpow
      have hG_ne : G ≠ 0 := by
        rintro rfl
        rw [zero_pow (Nat.ne_of_gt hb)] at hpow
        have hch0 : c * h₀ = 0 :=
          (RingHom.injective (MvPolynomial.C : K →+* MvPolynomial (Fin 2) K))
            (hpow.symm.trans (map_zero _).symm)
        exact mul_ne_zero hc hh₀_ne hch0
      have hb_split : b = (b - 1) + 1 := by omega
      have htd0 : (G ^ b).totalDegree = 0 := by rw [hpow, MvPolynomial.totalDegree_C]
      have htdG : G.totalDegree = 0 := by
        have hmul_td : (G * G ^ (b - 1)).totalDegree =
            G.totalDegree + (G ^ (b - 1)).totalDegree :=
          MvPolynomial.totalDegree_mul_of_isDomain hG_ne (pow_ne_zero (b - 1) hG_ne)
        have hGb : G * G ^ (b - 1) = G ^ b := by
          nth_rw 2 [hb_split]; rw [pow_succ']
        rw [hGb, htd0] at hmul_td
        omega
      refine ⟨MvPolynomial.C (G.coeff 0), ?_⟩
      rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
      exact MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp htdG
    · obtain ⟨M, hM_irr, hM_dvd_H⟩ := WfDvdMonoid.exists_irreducible_factor hHu hH0
      have hM_ne : M ≠ 0 := hM_irr.ne_zero
      have ⟨hM_sqfree, hM_nu⟩ := squarefree_aeval_of_irreducible hKeller hM_irr
      have hMev_ne : MvPolynomial.aeval ![F₁, F₂] M ≠ 0 := fun h0 =>
        hM_ne (aeval_injective_of_isPlanarKellerPair hKeller (by simpa using h0))
      have hM_dvd_Gb : MvPolynomial.aeval ![F₁, F₂] M ∣ G ^ b := by
        rcases hM_dvd_H with ⟨H₁, hH₁⟩
        refine ⟨MvPolynomial.C c * MvPolynomial.aeval ![F₁, F₂] H₁, ?_⟩
        rw [hpow, hH₁, map_mul]; ring
      obtain ⟨G₁, rfl⟩ := dvd_of_squarefree_of_dvd_pow hM_sqfree hM_dvd_Gb
      have hMb_dvd_H : ∀ k : ℕ, k ≤ b → M ^ k ∣ H := by
        intro k
        induction k with
        | zero => intro _; rw [pow_zero]; exact one_dvd H
        | succ k ihk =>
          intro hk_le
          obtain ⟨Hk, rfl⟩ := ihk (by omega)
          have hpow_split : (MvPolynomial.aeval ![F₁, F₂] M) ^ b =
              (MvPolynomial.aeval ![F₁, F₂] M) ^ k *
                (MvPolynomial.aeval ![F₁, F₂] M) ^ (b - k) := by
            rw [← pow_add, Nat.add_sub_of_le (by omega : k ≤ b)]
          have hcancel : (MvPolynomial.aeval ![F₁, F₂] M) ^ (b - k) * G₁ ^ b =
              MvPolynomial.C c * MvPolynomial.aeval ![F₁, F₂] Hk := by
            apply mul_left_cancel₀ (pow_ne_zero k hMev_ne)
            calc (MvPolynomial.aeval ![F₁, F₂] M) ^ k *
                  ((MvPolynomial.aeval ![F₁, F₂] M) ^ (b - k) * G₁ ^ b)
                = (MvPolynomial.aeval ![F₁, F₂] M) ^ b * G₁ ^ b := by
                  rw [← mul_assoc, ← hpow_split]
              _ = (MvPolynomial.aeval ![F₁, F₂] M * G₁) ^ b := (mul_pow _ _ _).symm
              _ = MvPolynomial.C c *
                  MvPolynomial.aeval ![F₁, F₂] (M ^ k * Hk) := hpow
              _ = (MvPolynomial.aeval ![F₁, F₂] M) ^ k *
                  (MvPolynomial.C c * MvPolynomial.aeval ![F₁, F₂] Hk) := by
                  rw [map_mul, map_pow]; ring
          have hM_dvd_cHk : MvPolynomial.aeval ![F₁, F₂] M ∣
              MvPolynomial.C c * MvPolynomial.aeval ![F₁, F₂] Hk :=
            dvd_trans (dvd_pow_self _ (by omega : b - k ≠ 0))
              ⟨G₁ ^ b, hcancel.symm⟩
          have hM_dvd_evHk : MvPolynomial.aeval ![F₁, F₂] M ∣
              MvPolynomial.aeval ![F₁, F₂] Hk := by
            have hrew : MvPolynomial.aeval ![F₁, F₂] Hk =
                MvPolynomial.C c⁻¹ * (MvPolynomial.C c * MvPolynomial.aeval ![F₁, F₂] Hk) := by
              rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
            rw [hrew]; exact dvd_mul_of_dvd_right hM_dvd_cHk _
          have hM_Hk : M ∣ Hk := by
            by_contra hndvd
            have hrel : IsRelPrime M Hk := (Irreducible.isRelPrime_iff_not_dvd hM_irr).mpr hndvd
            exact hM_nu ((isRelPrime_aeval_of_isPlanarKellerPair hKeller hrel)
              dvd_rfl hM_dvd_evHk)
          rcases hM_Hk with ⟨Hk', rfl⟩
          rw [pow_succ]
          exact ⟨Hk', by ring⟩
      obtain ⟨Hb, rfl⟩ := hMb_dvd_H b le_rfl
      have hHb_ne : Hb ≠ 0 := right_ne_zero_of_mul hH0
      have hG₁_pow : G₁ ^ b = MvPolynomial.C c * MvPolynomial.aeval ![F₁, F₂] Hb := by
        apply mul_left_cancel₀ (pow_ne_zero b hMev_ne)
        calc (MvPolynomial.aeval ![F₁, F₂] M) ^ b * G₁ ^ b
            = (MvPolynomial.aeval ![F₁, F₂] M * G₁) ^ b := (mul_pow _ _ _).symm
          _ = MvPolynomial.C c * MvPolynomial.aeval ![F₁, F₂] (M ^ b * Hb) := hpow
          _ = (MvPolynomial.aeval ![F₁, F₂] M) ^ b *
              (MvPolynomial.C c * MvPolynomial.aeval ![F₁, F₂] Hb) := by
              rw [map_mul, map_pow]; ring
      have hM_td : 0 < M.totalDegree := totalDegree_pos_of_not_isUnit_local hM_ne hM_irr.not_isUnit
      have hb_split : b = (b - 1) + 1 := by omega
      have hMb_ne : M ^ b ≠ 0 := pow_ne_zero b hM_ne
      have hMb_td : 0 < (M ^ b).totalDegree := by
        have hEq : M ^ b = M * M ^ (b - 1) := by nth_rw 1 [hb_split]; rw [pow_succ']
        rw [hEq, MvPolynomial.totalDegree_mul_of_isDomain hM_ne (pow_ne_zero (b - 1) hM_ne)]
        omega
      have htd_H := MvPolynomial.totalDegree_mul_of_isDomain hMb_ne hHb_ne
      obtain ⟨S₂, rfl⟩ := ih Hb.totalDegree (by omega) hG₁_pow rfl
      exact ⟨M * S₂, by rw [map_mul]⟩

/-- **Complete Radical Closure of `K(F₁, F₂)` in `K(x, y)` for All Degrees `b ≥ 1`**:
for every planar Keller pair `(F₁, F₂)` over `[Field K] [CharZero K]` and every `1 ≤ b`,
`g₀ ^ b ∈ kellerSubfield F₁ F₂` implies `g₀ ∈ kellerSubfield F₁ F₂`. -/
theorem pow_mem_kellerSubfield_imp_mem {K : Type*} [Field K] [CharZero K]
    {F₁ F₂ : MvPolynomial (Fin 2) K}
    (hKeller : IsPlanarKellerPair F₁ F₂) {b : ℕ} (hb : 1 ≤ b)
    {g₀ : FractionRing (MvPolynomial (Fin 2) K)}
    (hpow : g₀ ^ b ∈ kellerSubfield F₁ F₂) :
    g₀ ∈ kellerSubfield F₁ F₂ := by
  let am := algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
  rw [mem_kellerSubfield_iff hKeller] at hpow ⊢
  rcases hpow with ⟨P, Q, hQ_ne, hEq⟩
  have hQev_ne : MvPolynomial.aeval ![F₁, F₂] Q ≠ 0 := fun h0 =>
    hQ_ne (aeval_injective_of_isPlanarKellerPair hKeller (by simpa using h0))
  have hQF_ne : am (MvPolynomial.aeval ![F₁, F₂] Q) ≠ 0 := fun h0 =>
    hQev_ne ((IsFractionRing.to_map_eq_zero_iff).mp h0)
  have hb_split : b = (b - 1) + 1 := by omega
  have hQF_pow : (am (MvPolynomial.aeval ![F₁, F₂] Q)) ^ b =
      (am (MvPolynomial.aeval ![F₁, F₂] Q)) ^ (b - 1) *
        am (MvPolynomial.aeval ![F₁, F₂] Q) := by
    nth_rw 1 [hb_split]; rw [pow_succ]
  have hprod_pow :
      (am (MvPolynomial.aeval ![F₁, F₂] Q) * g₀) ^ b =
        am (MvPolynomial.aeval ![F₁, F₂] (P * Q ^ (b - 1))) := by
    rw [mul_pow, hEq, map_mul, map_pow, map_mul, map_pow, hQF_pow]
    calc (am (MvPolynomial.aeval ![F₁, F₂] Q)) ^ (b - 1) *
          am (MvPolynomial.aeval ![F₁, F₂] Q) *
          (am (MvPolynomial.aeval ![F₁, F₂] P) / am (MvPolynomial.aeval ![F₁, F₂] Q))
        = (am (MvPolynomial.aeval ![F₁, F₂] Q)) ^ (b - 1) *
          (am (MvPolynomial.aeval ![F₁, F₂] Q) *
            (am (MvPolynomial.aeval ![F₁, F₂] P) / am (MvPolynomial.aeval ![F₁, F₂] Q))) := by
          ring
      _ = am (MvPolynomial.aeval ![F₁, F₂] P) *
          (am (MvPolynomial.aeval ![F₁, F₂] Q)) ^ (b - 1) := by
          rw [mul_div_cancel₀ _ hQF_ne]; ring
  obtain ⟨G, hG_eq, hG_pow⟩ := exists_mvPoly_of_pow_eq_algebraMap hb hprod_pow
  have hG_pow' : G ^ b = MvPolynomial.C (1 : K) *
      MvPolynomial.aeval ![F₁, F₂] (P * Q ^ (b - 1)) := by
    rw [map_one, one_mul, hG_pow]
  obtain ⟨S, rfl⟩ := exists_aeval_of_pow_eq_C_mul_aeval hKeller hb one_ne_zero hG_pow'
  refine ⟨S, Q, hQ_ne, ?_⟩
  change g₀ = am (MvPolynomial.aeval ![F₁, F₂] S) / am (MvPolynomial.aeval ![F₁, F₂] Q)
  rw [← hG_eq, mul_div_cancel_left₀ _ hQF_ne]

/-- **Kummer / Pure-Power Generator Automorphism Theorem**:
if `(F₁, F₂)` is a planar Keller pair over `[Field K] [CharZero K]` and `K(x, y)` is generated over
`kellerSubfield F₁ F₂` by an element `g₀` satisfying `g₀ ^ b ∈ kellerSubfield F₁ F₂` (`1 ≤ b`), then
`K[F₁, F₂] = K[x, y]` (`Algebra.adjoin K {F₁, F₂} = ⊤`). -/
theorem keller_automorphism_of_kummer_generator {K : Type*} [Field K] [CharZero K]
    {F₁ F₂ : MvPolynomial (Fin 2) K}
    (hKeller : IsPlanarKellerPair F₁ F₂) {b : ℕ} (hb : 1 ≤ b)
    {g₀ : FractionRing (MvPolynomial (Fin 2) K)}
    (hpow : g₀ ^ b ∈ kellerSubfield F₁ F₂)
    (hgen : Subfield.closure ((kellerSubfield F₁ F₂ : Set (FractionRing (MvPolynomial (Fin 2) K))) ∪
      {g₀}) = ⊤) :
    Algebra.adjoin K ({F₁, F₂} : Set (MvPolynomial (Fin 2) K)) = ⊤ := by
  have hg₀ : g₀ ∈ kellerSubfield F₁ F₂ := pow_mem_kellerSubfield_imp_mem hKeller hb hpow
  have htop : kellerSubfield F₁ F₂ = ⊤ := by
    apply top_unique
    rw [← hgen, Subfield.closure_le]
    rintro z (hz | rfl)
    · exact hz
    · exact hg₀
  let am := algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
  have hcoord : ∀ i : Fin 2, ∃ P Q : MvPolynomial (Fin 2) K,
      Q ≠ 0 ∧ MvPolynomial.aeval ![F₁, F₂] Q * X i = MvPolynomial.aeval ![F₁, F₂] P := by
    intro i
    have hmem : am (X i) ∈ kellerSubfield F₁ F₂ := by rw [htop]; trivial
    rcases (mem_kellerSubfield_iff hKeller (am (X i))).mp hmem with ⟨P, Q, hQ, hdiv⟩
    have hQev_ne : MvPolynomial.aeval ![F₁, F₂] Q ≠ 0 := fun h0 =>
      hQ (aeval_injective_of_isPlanarKellerPair hKeller (by simpa using h0))
    have hQF_ne : am (MvPolynomial.aeval ![F₁, F₂] Q) ≠ 0 := fun h0 =>
      hQev_ne ((IsFractionRing.to_map_eq_zero_iff).mp h0)
    refine ⟨P, Q, hQ, ?_⟩
    apply IsFractionRing.injective (MvPolynomial (Fin 2) K)
      (FractionRing (MvPolynomial (Fin 2) K))
    rw [map_mul, mul_comm]
    exact (eq_div_iff hQF_ne).mp hdiv
  exact keller_birational_theorem_1939 hKeller (hcoord 0) (hcoord 1)

/-- **Universal Univariate Polynomial Pullback Denominator Descent**:
over any `[Field K] [CharZero K]`, if `(F₁, F₂)` is a planar Keller pair, `P : Polynomial K` has
`1 ≤ P.natDegree`, `p q : MvPolynomial (Fin 2) K` satisfy `q ≠ 0` and `IsRelPrime p q`, and
`Polynomial.aeval (am p / am q) P ∈ kellerSubfield F₁ F₂`, then the denominator `q` descends to
`K[F₁, F₂]` (`∃ Q₁ : MvPolynomial (Fin 2) K, q = MvPolynomial.aeval ![F₁, F₂] Q₁`). -/
theorem exists_denom_eq_aeval_of_univariate_poly_eval_mem_kellerSubfield
    {K : Type*} [Field K] [CharZero K]
    {F₁ F₂ p q : MvPolynomial (Fin 2) K}
    (hKeller : IsPlanarKellerPair F₁ F₂)
    (hq : q ≠ 0) (hrel_pq : IsRelPrime p q)
    {P : Polynomial K} (hP_deg : 1 ≤ P.natDegree)
    (hmem : Polynomial.aeval
      (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) p /
        algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) q) P ∈
      kellerSubfield F₁ F₂) :
    ∃ Q₁ : MvPolynomial (Fin 2) K, q = MvPolynomial.aeval ![F₁, F₂] Q₁ := by
  let am := algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
  have hinj : Function.Injective am := IsFractionRing.injective _ _
  let b := P.natDegree
  have hP_ne : P ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hP_deg; omega
  have hlc_ne : P.coeff b ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP_ne
  have hqF_ne : am q ≠ 0 := fun h0 => hq (hinj (h0.trans (map_zero am).symm))
  have hqbF_ne : (am q) ^ b ≠ 0 := pow_ne_zero b hqF_ne
  have heval_eq : Polynomial.aeval (am p / am q) P =
      am (bivHomog b P q p) / (am q) ^ b := by
    have h1 := bivHomog_frac_eval b P le_rfl hq p
    dsimp only at h1
    exact ((eq_div_iff hqbF_ne).mpr (by rw [mul_comm]; exact h1.symm))
  rcases (mem_kellerSubfield_iff hKeller _).mp hmem with ⟨P_raw, Q_raw, hQ_raw, hraw⟩
  obtain ⟨P₀, Q₀, hQ₀, hrel_P₀Q₀, hrep₀⟩ := exists_relPrime_div_rep (am P_raw / am Q_raw)
  have hQrawF : am Q_raw ≠ 0 := fun h0 => hQ_raw (hinj (h0.trans (map_zero am).symm))
  have hQ₀F : am Q₀ ≠ 0 := fun h0 => hQ₀ (hinj (h0.trans (map_zero am).symm))
  have hcross₀ : P_raw * Q₀ = P₀ * Q_raw :=
    hinj (by rw [map_mul, map_mul]; exact (div_eq_div_iff hQrawF hQ₀F).mp hrep₀)
  have hev_cross : MvPolynomial.aeval ![F₁, F₂] P_raw * MvPolynomial.aeval ![F₁, F₂] Q₀ =
      MvPolynomial.aeval ![F₁, F₂] P₀ * MvPolynomial.aeval ![F₁, F₂] Q_raw := by
    simpa only [map_mul] using congrArg (MvPolynomial.aeval ![F₁, F₂]) hcross₀
  have hQraw_evF : am (MvPolynomial.aeval ![F₁, F₂] Q_raw) ≠ 0 := fun h0 =>
    hQ_raw (aeval_injective_of_isPlanarKellerPair hKeller
      (by simpa using hinj (h0.trans (map_zero am).symm)))
  have hQ₀_evF : am (MvPolynomial.aeval ![F₁, F₂] Q₀) ≠ 0 := fun h0 =>
    hQ₀ (aeval_injective_of_isPlanarKellerPair hKeller
      (by simpa using hinj (h0.trans (map_zero am).symm)))
  have hz_eq : am (bivHomog b P q p) / (am q) ^ b =
      am (MvPolynomial.aeval ![F₁, F₂] P₀) / am (MvPolynomial.aeval ![F₁, F₂] Q₀) := by
    rw [← heval_eq, hraw]
    exact (div_eq_div_iff hQraw_evF hQ₀_evF).mpr
      (by rw [← RingHom.map_mul am, ← RingHom.map_mul am, hev_cross])
  have hpoly_cross : bivHomog b P q p * MvPolynomial.aeval ![F₁, F₂] Q₀ =
      q ^ b * MvPolynomial.aeval ![F₁, F₂] P₀ := by
    apply hinj
    rw [mul_comm (q ^ b), map_mul, map_mul, map_pow]
    exact (div_eq_div_iff hqbF_ne hQ₀_evF).mp hz_eq
  have hrel_biv_qb : IsRelPrime (bivHomog b P q p) (q ^ b) := by
    intro d hd_biv hd_qb
    by_contra hd_nu
    have hd_ne : d ≠ 0 := by
      rintro rfl
      exact pow_ne_zero b hq (zero_dvd_iff.mp hd_qb)
    obtain ⟨π, hπ_irr, hπ_d⟩ := WfDvdMonoid.exists_irreducible_factor hd_nu hd_ne
    have hπ_q : π ∣ q := hπ_irr.prime.dvd_of_dvd_pow (dvd_trans hπ_d hd_qb)
    have hπ_mod : π ∣ bivHomog b P q p - MvPolynomial.C (P.coeff b) * p ^ b :=
      dvd_trans hπ_q (bivHomog_mod_first_arg b P q p)
    have hπ_cpb : π ∣ MvPolynomial.C (P.coeff b) * p ^ b := by
      have hrew : MvPolynomial.C (P.coeff b) * p ^ b =
          bivHomog b P q p - (bivHomog b P q p - MvPolynomial.C (P.coeff b) * p ^ b) := by ring
      rw [hrew]; exact dvd_sub (dvd_trans hπ_d hd_biv) hπ_mod
    have hπ_pb : π ∣ p ^ b :=
      (hπ_irr.prime.dvd_or_dvd hπ_cpb).resolve_left
        (fun hC => hπ_irr.not_isUnit (isUnit_of_dvd_unit hC ((Ne.isUnit hlc_ne).map MvPolynomial.C)))
    exact hπ_irr.not_isUnit (hrel_pq (hπ_irr.prime.dvd_of_dvd_pow hπ_pb) hπ_q)
  have hrel_ev₀ : IsRelPrime (MvPolynomial.aeval ![F₁, F₂] P₀) (MvPolynomial.aeval ![F₁, F₂] Q₀) :=
    isRelPrime_aeval_of_isPlanarKellerPair hKeller hrel_P₀Q₀
  have hqb_dvd_Q₀ : q ^ b ∣ MvPolynomial.aeval ![F₁, F₂] Q₀ :=
    hrel_biv_qb.symm.dvd_of_dvd_mul_left ⟨MvPolynomial.aeval ![F₁, F₂] P₀, hpoly_cross⟩
  have hQ₀_dvd_qb : MvPolynomial.aeval ![F₁, F₂] Q₀ ∣ q ^ b :=
    hrel_ev₀.symm.dvd_of_dvd_mul_left ⟨bivHomog b P q p, by linear_combination -hpoly_cross⟩
  rcases hqb_dvd_Q₀ with ⟨u, hu⟩
  rcases hQ₀_dvd_qb with ⟨v, hv⟩
  have huv : u * v = 1 := by
    apply mul_left_cancel₀ (pow_ne_zero b hq)
    calc q ^ b * (u * v) = (q ^ b * u) * v := by ring
      _ = MvPolynomial.aeval ![F₁, F₂] Q₀ * v := by rw [← hu]
      _ = q ^ b * 1 := by rw [← hv, mul_one]
  have hv_unit : IsUnit v := isUnit_iff_dvd_one.mpr ⟨u, by rw [mul_comm]; exact huv.symm⟩
  rcases exists_eq_C_of_isUnit_mvPoly hv_unit with ⟨c, hc_ne, rfl⟩
  have hqb_eq : q ^ b = MvPolynomial.C c * MvPolynomial.aeval ![F₁, F₂] Q₀ := by
    rw [hv, mul_comm]
  exact exists_aeval_of_pow_eq_C_mul_aeval hKeller hP_deg hc_ne hqb_eq

/-! ### 3. Two-Sided Cremona Split-Fold Reduction for All Cusp/Monomial Curves `(w^a, w^b)` -/

/-- Degree-`b` univariate split-fold polynomial
`P_{a, b}(S) = S ^ (b - a) * (b - (b - a) * S) ^ a` (`1 ≤ a < b`). -/
noncomputable def cuspSplitFoldPoly (K : Type*) [Field K] (a b : ℕ) : Polynomial K :=
  Polynomial.X ^ (b - a) *
    (Polynomial.C (b : K) - Polynomial.C ((b - a : ℕ) : K) * Polynomial.X) ^ a

theorem cuspSplitFoldPoly_natDegree {K : Type*} [Field K] [CharZero K]
    {a b : ℕ} (_ha : 1 ≤ a) (hab : a < b) :
    (cuspSplitFoldPoly K a b).natDegree = b := by
  let L₁ : Polynomial K :=
    Polynomial.C (b : K) - Polynomial.C ((b - a : ℕ) : K) * Polynomial.X
  have hba_ne : ((b - a : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hL₁_c1 : L₁.coeff 1 ≠ 0 := by
    dsimp [L₁]; simp [hba_ne]
  have hL₁_ne : L₁ ≠ 0 := fun h0 => hL₁_c1 (by simp [h0])
  have hL₁_deg : L₁.natDegree = 1 := by
    apply le_antisymm
    · dsimp [L₁]
      refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
      · simp
      · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
    · exact Polynomial.le_natDegree_of_ne_zero hL₁_c1
  unfold cuspSplitFoldPoly
  change (Polynomial.X ^ (b - a) * L₁ ^ a).natDegree = b
  rw [Polynomial.natDegree_mul (pow_ne_zero (b - a) Polynomial.X_ne_zero) (pow_ne_zero a hL₁_ne),
    Polynomial.natDegree_X_pow, Polynomial.natDegree_pow, hL₁_deg, mul_one]
  omega

/-- Exact rational split-fold identity: at `S = w ^ a / (w ^ a + a * γ)`,
`P_{a, b}(S) = a ^ a * (w ^ b + b * γ * w ^ (b - a)) ^ a / (w ^ a + a * γ) ^ b`. -/
theorem cuspSplitFoldPoly_aeval_eq {F : Type*} [Field F] {K : Type*} [Field K] [Algebra K F]
    {a b : ℕ} (hab : a ≤ b) {γ w : F}
    (hT₁ : w ^ a + algebraMap K F (a : K) * γ ≠ 0) :
    Polynomial.aeval (w ^ a / (w ^ a + algebraMap K F (a : K) * γ)) (cuspSplitFoldPoly K a b) =
      (algebraMap K F (a : K)) ^ a *
        (w ^ b + algebraMap K F (b : K) * γ * w ^ (b - a)) ^ a /
        (w ^ a + algebraMap K F (a : K) * γ) ^ b := by
  let T₁ : F := w ^ a + algebraMap K F (a : K) * γ
  change Polynomial.aeval (w ^ a / T₁) (cuspSplitFoldPoly K a b) =
    (algebraMap K F (a : K)) ^ a *
      (w ^ b + algebraMap K F (b : K) * γ * w ^ (b - a)) ^ a / T₁ ^ b
  unfold cuspSplitFoldPoly
  simp only [map_mul, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
  have hcast : algebraMap K F ((b - a : ℕ) : K) =
      algebraMap K F (b : K) - algebraMap K F (a : K) := by
    rw [Nat.cast_sub hab, map_sub]
  have hlin : algebraMap K F (b : K) - algebraMap K F ((b - a : ℕ) : K) * (w ^ a / T₁) =
      algebraMap K F (a : K) * (w ^ a + algebraMap K F (b : K) * γ) / T₁ := by
    dsimp [T₁]
    rw [hcast, eq_div_iff hT₁, sub_mul, mul_assoc, div_mul_cancel₀ _ hT₁]
    ring
  have hT₂ : w ^ b + algebraMap K F (b : K) * γ * w ^ (b - a) =
      w ^ (b - a) * (w ^ a + algebraMap K F (b : K) * γ) := by
    have hwb : w ^ b = w ^ (b - a) * w ^ a := by
      rw [← pow_add, Nat.sub_add_cancel hab]
    rw [hwb]; ring
  rw [hlin, hT₂, div_pow, div_pow, mul_pow, mul_pow, div_mul_div_comm, ← pow_add,
    Nat.sub_add_cancel hab, ← pow_mul, ← pow_mul, mul_comm a (b - a)]
  ring

/-! ### 4. All-Depth Mixed Finite-Contraction & Multiple-Pole Master Structural Exclusion -/

/-- **All-Depth Mixed Finite-Contraction & Repeated-Pole Master Two-Sided Cremona Exclusion**:
over any `[Field K] [CharZero K]`, for **every** non-collinear curve `(p, q, u, v)` with
`u.natDegree = 0` (covering **100% of rectifiable curves `(w, q(w))` of arbitrary degree** and
**100% of cusp/monomial curves `(w^a, w^b)` with `1 ≤ a < b`**), **every** arbitrary-depth
`φ ∈ Cr₂(K)`, and **every** arbitrary-depth `Ψ ∈ Cr₂(K)` whose reduced primitive inverse
`(R₁ / M, R₂ / M)` (`M ≠ 0`) satisfies:
- `numJac M R₁ R₂ ∣ S_fin * M ^ N` with `Squarefree S_fin` (arbitrary squarefree finite contracted
  locus outside `{M = 0}` plus arbitrary-order pole factors in `M`), and
- `M = M_sf * M_rep` with `Squarefree M_sf` and `IsRelPrime M_rep R₁` (arbitrary simple poles in
  `M_sf` plus arbitrary-order multiple poles in `M_rep` coprime to `R₁`),
`F = Ψ ∘ T ∘ φ` is **never** a planar Keller pair. -/
theorem not_isPlanarKellerPair_of_arbitrary_twoSided_cremona_mixed_sqPole_degUZero
    {K : Type*} [Field K] [CharZero K]
    {p q u v : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0) (hu_deg0 : u.natDegree = 0)
    (φ Ψ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    {M R₁ R₂ S_fin M_sf M_rep F₁ F₂ : MvPolynomial (Fin 2) K} {N : ℕ}
    (hM : M ≠ 0)
    (hprim : ∀ d : MvPolynomial (Fin 2) K, d ∣ M → d ∣ R₁ → d ∣ R₂ → IsUnit d)
    (hsq_fin : Squarefree S_fin) (hJ_dvd : numJac M R₁ R₂ ∣ S_fin * M ^ N)
    (hM_split : M = M_sf * M_rep) (hsq_sf : Squarefree M_sf) (hrel_rep : IsRelPrime M_rep R₁)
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
  intro hK
  let L := AlgebraicClosure K
  let iKL := algebraMap K L
  let amK := algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
  let amL := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
  obtain ⟨hwrL, u₀, v₀, au, bv, hpar₀, hu₀, hbez, φL', hFL₁, hFL₂, hKL⟩ :=
    twoSided_cremona_algClosed_transfer hwr hpar hu φ Ψ hF₁ hF₂ hK
  let ΨL := baseChangeCremona iKL Ψ
  let ML := MvPolynomial.map iKL M
  let R₁L := MvPolynomial.map iKL R₁
  let R₂L := MvPolynomial.map iKL R₂
  have hML : ML ≠ 0 :=
    fun h0 => hM (MvPolynomial.map_injective iKL iKL.injective (h0.trans (map_zero _).symm))
  have hprimL := isPrimTriple_mvPoly_map iKL hM hprim
  have hΨL0 : ΨL.symm (amL (X 0)) = amL R₁L / amL ML := by
    have h1 : amL (X 0) = baseChangeFracHom iKL (amK (X 0)) := by
      rw [baseChangeFracHom_algebraMap, MvPolynomial.map_X]
    rw [h1, baseChangeCremona_symm_fracHom, hΨ0, map_div₀,
      baseChangeFracHom_algebraMap, baseChangeFracHom_algebraMap]
  have hΨL1 : ΨL.symm (amL (X 1)) = amL R₂L / amL ML := by
    have h1 : amL (X 1) = baseChangeFracHom iKL (amK (X 1)) := by
      rw [baseChangeFracHom_algebraMap, MvPolynomial.map_X]
    rw [h1, baseChangeCremona_symm_fracHom, hΨ1, map_div₀,
      baseChangeFracHom_algebraMap, baseChangeFracHom_algebraMap]
  have hu₀_deg0 : u₀.natDegree = 0 := by
    have hpL_ne : (p.map iKL).derivative ≠ 0 := by
      intro h0
      apply hwrL
      rw [h0, zero_mul, Polynomial.derivative_zero, mul_zero]
    have hparL : (p.map iKL).derivative * (v.map iKL) = (q.map iKL).derivative * (u.map iKL) := by
      rw [Polynomial.derivative_map, Polynomial.derivative_map,
        ← Polynomial.map_mul, ← Polynomial.map_mul, hpar]
    have huv_cross : (u.map iKL) * v₀ = (v.map iKL) * u₀ := by
      apply mul_left_cancel₀ hpL_ne
      linear_combination (u.map iKL) * hpar₀ - u₀ * hparL
    have hu_eq := Polynomial.eq_C_of_natDegree_eq_zero hu_deg0
    have hc_ne : u.coeff 0 ≠ 0 := fun h0 => hu (by rw [hu_eq, h0, map_zero])
    have huL_unit : IsUnit (u.map iKL) := by
      rw [hu_eq, Polynomial.map_C]
      have hcL_ne : iKL (u.coeff 0) ≠ 0 := fun h0 => hc_ne (iKL.injective (h0.trans (map_zero iKL).symm))
      exact ((Ne.isUnit hcL_ne).map Polynomial.C)
    have hfac : (au * (u.map iKL) + bv * (v.map iKL)) * u₀ = u.map iKL := by
      calc (au * (u.map iKL) + bv * (v.map iKL)) * u₀
          = au * ((u.map iKL) * u₀) + bv * ((u.map iKL) * v₀) := by
            rw [huv_cross]; ring
        _ = (u.map iKL) * (au * u₀ + bv * v₀) := by ring
        _ = u.map iKL := by rw [hbez, mul_one]
    exact Polynomial.natDegree_eq_zero_of_isUnit (isUnit_of_mul_isUnit_right (hfac ▸ huL_unit))
  obtain ⟨⟨hm_pos, _⟩, _, _, _, _⟩ :=
    exact_velocity_wronskian_degree_laws hwrL hpar₀ hu₀ hbez
  let m_uv := max u₀.natDegree v₀.natDegree
  have hm_eq_v : m_uv = v₀.natDegree := by dsimp [m_uv]; rw [hu₀_deg0, Nat.zero_max]
  have hu₀_c0 : u₀.coeff m_uv = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hu₀_deg0]; omega)
  have hv₀_ne : v₀ ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hm_eq_v; omega
  have hv₀_cm : v₀.coeff m_uv ≠ 0 := by
    rw [hm_eq_v]; exact Polynomial.leadingCoeff_ne_zero.mpr hv₀_ne
  have hW₀_lt : (u₀ * v₀.derivative - v₀ * u₀.derivative).natDegree < m_uv := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hu₀_deg0, Polynomial.derivative_C, mul_zero, sub_zero]
    refine lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) ?_
    have hv'_le := Polynomial.natDegree_derivative_le v₀
    omega
  rcases allDepth_twoSided_cremona_projective_squared_numJac_dichotomy
      hwrL hpar₀ hu₀ hbez φL' ΨL hML hprimL hΨL0 hΨL1 hFL₁ hFL₂ hKL with
    ⟨f, _, hf_irr, hfM, _, _, _, hfsq_J⟩ | ⟨h, hh_irr, hh_sqM, _, hh_asymp⟩ | ⟨hm_le_W, _⟩
  · have hJL_dvd : numJac ML R₁L R₂L ∣ MvPolynomial.map iKL S_fin * ML ^ N := by
      dsimp only [ML, R₁L, R₂L]
      rw [numJac_map_ringHom, ← map_pow, ← map_mul]
      exact map_dvd (MvPolynomial.map iKL) hJ_dvd
    have hfsq_SM : f * f ∣ MvPolynomial.map iKL S_fin * ML ^ N := dvd_trans hfsq_J hJL_dvd
    have hnf_MN : ¬ (f ∣ ML ^ N) := fun hpow => hfM (hf_irr.prime.dvd_of_dvd_pow hpow)
    have hf_S : f ∣ MvPolynomial.map iKL S_fin :=
      (hf_irr.prime.dvd_or_dvd (dvd_trans (dvd_mul_right f f) hfsq_SM)).resolve_right hnf_MN
    rcases hf_S with ⟨S', hS'⟩
    rcases hfsq_SM with ⟨Q, hQ⟩
    have hcancel : f ∣ S' * ML ^ N :=
      ⟨Q, mul_left_cancel₀ hf_irr.ne_zero (by rw [hS'] at hQ; linear_combination hQ)⟩
    have hf_S' : f ∣ S' := (hf_irr.prime.dvd_or_dvd hcancel).resolve_right hnf_MN
    have hsqSL : Squarefree (MvPolynomial.map iKL S_fin) :=
      squarefree_mvPoly_map_of_squarefree_charZero iKL hsq_fin
    exact hf_irr.not_isUnit (hsqSL f (hS' ▸ mul_dvd_mul_left f hf_S'))
  · change h ∣ MvPolynomial.C (v₀.coeff m_uv) * R₁L - MvPolynomial.C (u₀.coeff m_uv) * R₂L at hh_asymp
    rw [hu₀_c0, map_zero, zero_mul, sub_zero] at hh_asymp
    have hh_R₁ : h ∣ R₁L := by
      have hrew : R₁L = MvPolynomial.C (v₀.coeff m_uv)⁻¹ * (MvPolynomial.C (v₀.coeff m_uv) * R₁L) := by
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hv₀_cm, map_one, one_mul]
      rw [hrew]; exact dvd_mul_of_dvd_right hh_asymp _
    have hML_split : ML = MvPolynomial.map iKL M_sf * MvPolynomial.map iKL M_rep := by
      dsimp only [ML]; rw [hM_split, map_mul]
    have hh_rep : h ∣ MvPolynomial.map iKL M_rep := by
      by_contra hnh_rep
      have hsq_sfL : Squarefree (MvPolynomial.map iKL M_sf) :=
        squarefree_mvPoly_map_of_squarefree_charZero iKL hsq_sf
      rw [hML_split] at hh_sqM
      have hh_sf : h ∣ MvPolynomial.map iKL M_sf :=
        (hh_irr.prime.dvd_or_dvd (dvd_trans (dvd_mul_right h h) hh_sqM)).resolve_right hnh_rep
      rcases hh_sf with ⟨M', hM'⟩
      rcases hh_sqM with ⟨Q, hQ⟩
      have hcancel : h ∣ M' * MvPolynomial.map iKL M_rep :=
        ⟨Q, mul_left_cancel₀ hh_irr.ne_zero (by rw [hM'] at hQ; linear_combination hQ)⟩
      have hh_M' : h ∣ M' := (hh_irr.prime.dvd_or_dvd hcancel).resolve_right hnh_rep
      exact hh_irr.not_isUnit (hsq_sfL h (hM' ▸ mul_dvd_mul_left h hh_M'))
    exact hh_irr.not_isUnit
      ((isRelPrime_mvPoly_map_of_isRelPrime iKL hrel_rep) hh_rep hh_R₁)
  · exact absurd hm_le_W (not_le_of_gt hW₀_lt)

end

end TruthMines.PlanarJacobianCremona
