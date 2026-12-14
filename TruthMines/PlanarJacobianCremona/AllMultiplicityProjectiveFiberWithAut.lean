import TruthMines.PlanarJacobianCremona.AllMultiplicityProjectiveFiberExclusion

/-!
# General-Field Descent and `Aut(𝔸²_K) ∘ Ψ_m ∘ Aff₂^(U)(K)` Exclusions for All Multiplicities `m ≥ 1`

Building on `AllMultiplicityProjectiveFiberExclusion.lean`, this module descends the
all-multiplicity projective-fiber de Jonquières post-Cremona exclusion `Ψ_m(U, V) = (1/U, V / U^m)`
(`m ≥ 1`) from `AlgebraicClosure K` to arbitrary characteristic-zero fields `K` and transfers it
across all post-compositions in `Aut(𝔸²_K)` and vertical-pencil-preserving affine pre-compositions:

1. **`not_isPlanarKellerPair_of_arbitrary_preCremona_allMultiplicityProjectiveFiberPost`**:
   unified exclusion over **any** `[Field K] [CharZero K]` for **all** `m ≥ 1` (`m ≤ 2 ∨ u ∣ v`).
2. **`not_isPlanarKellerPair_of_postAut_preVerticalPencilAff_conjugate`** and
   **`not_isPlanarKellerPair_of_arbitrary_preCremona_allMultiplicityProjectiveFiberWithAut`**:
   double-coset exclusion of `Aut(𝔸²_K) ∘ Ψ_m ∘ Aff₂^(U)(K)` against 100% of `φ ∈ Cr₂(K)`.
3. **`speyer_graph_arbitrary_preCremona_allMultiplicityProjectiveFiberWithAut_exclusion`** and
   **`speyer_monomial_arbitrary_preCremona_allMultiplicityProjectiveFiberWithAut_exclusion`**:
   unconditional exclusion across **all** multiplicities `m ≥ 1` and **100% of `φ ∈ Cr₂(K)`** for
   all polynomial graph curves `(c₁ w + c₀, q(w))` and all non-collinear monomial curves
   `(w^r, w^s)` (`1 ≤ r < s`, smooth or cuspidal).
-/

namespace TruthMines.PlanarJacobianCremona

open MvPolynomial
open TruthMines.JacobianConjecture

noncomputable section

private theorem pderiv_map_mvPoly_amp {K L : Type*} [CommRing K] [CommRing L] (iKL : K →+* L)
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

private theorem map_aeval_X_poly_amp {K L : Type*} [CommRing K] [CommRing L] (iKL : K →+* L)
    (j : Fin 2) (f : Polynomial K) :
    MvPolynomial.map iKL (Polynomial.aeval (X j : MvPolynomial (Fin 2) K) f) =
      Polynomial.aeval (X j : MvPolynomial (Fin 2) L) (f.map iKL) := by
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂, Polynomial.map_add, map_add]
  | monomial n c =>
    rw [Polynomial.aeval_monomial, Polynomial.map_monomial, Polynomial.aeval_monomial]
    simp [MvPolynomial.algebraMap_eq]

/-- **Unconditional Exclusion of Arbitrary Pre-Cremona `φ ∈ Cr₂(K)` × All-Multiplicity
Projective-Fiber De Jonquières Post-Cremona `Ψ_m(U, V) = (1/U, V / U^m)` (`m ≥ 1`)**:
Over **any** characteristic-zero field `K`, for **every** multiplicity `m ≥ 1` (`m ≤ 2`
unconditionally for all curves/velocities, and all `m ≥ 1` whenever `u ∣ v`) and **100% of
arbitrary-depth pre-Cremona maps `φ ∈ Cr₂(K)`**, `F = Ψ_m ∘ T ∘ Φ` is **never** a planar Keller
pair. -/
theorem not_isPlanarKellerPair_of_arbitrary_preCremona_allMultiplicityProjectiveFiberPost
    {K : Type*} [Field K] [CharZero K]
    {p q u v : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0)
    (m : ℕ) (hm : 1 ≤ m) (hm_or_dvd : m ≤ 2 ∨ u ∣ v)
    (φ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    {F₁ F₂ : MvPolynomial (Fin 2) K}
    (hF₁ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₁ =
      φ (sweepFieldEmbedding hwr hpar hu
        (laurentMonomialCremona K (-1) 0 (-(m : ℤ)) 1 (Or.inr (by ring))
          (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)))))
    (hF₂ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₂ =
      φ (sweepFieldEmbedding hwr hpar hu
        (laurentMonomialCremona K (-1) 0 (-(m : ℤ)) 1 (Or.inr (by ring))
          (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1))))) :
    ¬ IsPlanarKellerPair F₁ F₂ := by
  by_cases hm1 : m = 1
  · subst hm1
    exact not_isPlanarKellerPair_of_arbitrary_preCremona_standardProjectivePost
      hwr hpar hu φ hF₁ hF₂
  by_cases hm2 : m = 2
  · subst hm2
    exact not_isPlanarKellerPair_of_arbitrary_preCremona_quadraticProjectiveFiberPost
      hwr hpar hu φ hF₁ hF₂
  have hm_ge2 : 2 ≤ m := by omega
  have hdvd_uv : u ∣ v := hm_or_dvd.resolve_left (by omega)
  rcases hdvd_uv with ⟨h_uv, hv_eq⟩
  intro hK
  let amK := algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
  let L := AlgebraicClosure K
  let iKL : K →+* L := algebraMap K L
  let amL := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
  let pL := p.map iKL
  let qL := q.map iKL
  let uL := u.map iKL
  let vL := v.map iKL
  let v₀ : Polynomial L := h_uv.map iKL
  let u₀ : Polynomial L := 1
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
  have huL_eq : uL = uL * u₀ := by dsimp [u₀]; ring
  have hvL_eq : vL = uL * v₀ := by
    dsimp [vL, uL, v₀]; rw [hv_eq, Polynomial.map_mul]
  have hpar₀ : pL.derivative * v₀ = qL.derivative * u₀ := by
    apply mul_left_cancel₀ huL
    calc uL * (pL.derivative * v₀) = pL.derivative * (uL * v₀) := by ring
      _ = pL.derivative * vL := by rw [← hvL_eq]
      _ = qL.derivative * uL := hparL
      _ = uL * (qL.derivative * u₀) := by dsimp [u₀]; ring
  have hu₀ : u₀ ≠ 0 := one_ne_zero
  have hbez : (1 : Polynomial L) * u₀ + 0 * v₀ = 1 := by dsimp [u₀]; ring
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
            map_add, map_mul, MvPolynomial.map_X, map_aeval_X_poly_amp]; rfl
        · simp only [MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero, sweepT₂,
            map_add, map_mul, MvPolynomial.map_X, map_aeval_X_poly_amp]; rfl
    exact fun z => congrArg (fun ψ => ψ z) heq
  let ΨK := laurentMonomialCremona K (-1) 0 (-(m : ℤ)) 1 (Or.inr (by ring))
  let ΨL := laurentMonomialCremona L (-1) 0 (-(m : ℤ)) 1 (Or.inr (by ring))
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
  let φL' := (velocityScalingCremona uL huL).trans φL
  have hFL₁ : amL (MvPolynomial.map iKL F₁) =
      φL' (sweepFieldEmbedding hwrL hpar₀ hu₀ (ΨL (amL (X 0)))) := by
    change amL (MvPolynomial.map iKL F₁) =
      φL (velocityScalingCremona uL huL (sweepFieldEmbedding hwrL hpar₀ hu₀ (ΨL (amL (X 0)))))
    rw [← sweepFieldEmbedding_eq_velocityScalingCremona_comp hwrL hparL huL huL hu₀
        huL_eq hvL_eq hpar₀,
      ← hΨ0_bc, hsweep_comm,
      show φL (baseChangeFracHom iKL _) = baseChangeFracHom iKL (φ _) from
        baseChangeCremona_fracHom iKL φ _,
      ← hF₁, baseChangeFracHom_algebraMap]
  have hFL₂ : amL (MvPolynomial.map iKL F₂) =
      φL' (sweepFieldEmbedding hwrL hpar₀ hu₀ (ΨL (amL (X 1)))) := by
    change amL (MvPolynomial.map iKL F₂) =
      φL (velocityScalingCremona uL huL (sweepFieldEmbedding hwrL hpar₀ hu₀ (ΨL (amL (X 1)))))
    rw [← sweepFieldEmbedding_eq_velocityScalingCremona_comp hwrL hparL huL huL hu₀
        huL_eq hvL_eq hpar₀,
      ← hΨ1_bc, hsweep_comm,
      show φL (baseChangeFracHom iKL _) = baseChangeFracHom iKL (φ _) from
        baseChangeCremona_fracHom iKL φ _,
      ← hF₂, baseChangeFracHom_algebraMap]
  have hKL : IsPlanarKellerPair (MvPolynomial.map iKL F₁) (MvPolynomial.map iKL F₂) := by
    rcases hK with ⟨uK, huK⟩
    refine ⟨Units.map iKL.toMonoidHom uK, ?_⟩
    have hmap_jb :
        jacobianBracket (MvPolynomial.map iKL F₁) (MvPolynomial.map iKL F₂) =
          MvPolynomial.map iKL (jacobianBracket F₁ F₂) := by
      unfold jacobianBracket
      rw [pderiv_map_mvPoly_amp, pderiv_map_mvPoly_amp,
        pderiv_map_mvPoly_amp, pderiv_map_mvPoly_amp,
        map_sub, map_mul, map_mul]
    rw [hmap_jb, huK, MvPolynomial.map_C]
    rfl
  exact not_isPlanarKellerPair_of_arbitrary_preCremona_allMultiplicityProjectiveFiberPost_algClosed
    hwrL hpar₀ hu₀ hbez m hm_ge2 Polynomial.natDegree_one φL' hFL₁ hFL₂ hKL

/-- Vertical-pencil-preserving affine polynomial automorphism
`α_aff(U, V) = (a₁₁ U + a₁₀, a₂₁ U + a₂₂ V + a₂₀)` (`a₁₁ * a₂₂ ≠ 0`). -/
def IsVerticalPencilAffinePolyAut {K : Type*} [Field K]
    (α : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K) : Prop :=
  ∃ a₁₁ a₁₀ a₂₁ a₂₂ a₂₀ : K,
    a₁₁ * a₂₂ ≠ 0 ∧
    α (X 0) = MvPolynomial.C a₁₁ * X 0 + MvPolynomial.C a₁₀ ∧
    α (X 1) = MvPolynomial.C a₂₁ * X 0 + MvPolynomial.C a₂₂ * X 1 + MvPolynomial.C a₂₀

/-- **General Double-Coset Transfer `Aut(𝔸²_K) ∘ Ψ ∘ Aff₂^(U)(K)` Preserving `u ∣ v`**. -/
theorem not_isPlanarKellerPair_of_postAut_preVerticalPencilAff_conjugate
    {K : Type*} [Field K] [CharZero K]
    (Ψ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    (P_vel : Polynomial K → Polynomial K → Prop)
    (hP_vel : ∀ {u v : Polynomial K} {a₁₁ a₂₁ a₂₂ : K},
      a₁₁ ≠ 0 → P_vel u v →
        P_vel (Polynomial.C a₁₁ * u) (Polynomial.C a₂₁ * u + Polynomial.C a₂₂ * v))
    (hΨ_excl :
      ∀ {p' q' u' v' : Polynomial K}
        (hwr' : p'.derivative * q'.derivative.derivative ≠
          q'.derivative * p'.derivative.derivative)
        (hpar' : p'.derivative * v' = q'.derivative * u') (hu' : u' ≠ 0)
        (_hP : P_vel u' v')
        (φ' : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K]
          FractionRing (MvPolynomial (Fin 2) K))
        {G₁ G₂ : MvPolynomial (Fin 2) K},
        algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) G₁ =
          φ' (sweepFieldEmbedding hwr' hpar' hu'
            (Ψ (algebraMap (MvPolynomial (Fin 2) K)
              (FractionRing (MvPolynomial (Fin 2) K)) (X 0)))) →
        algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) G₂ =
          φ' (sweepFieldEmbedding hwr' hpar' hu'
            (Ψ (algebraMap (MvPolynomial (Fin 2) K)
              (FractionRing (MvPolynomial (Fin 2) K)) (X 1)))) →
        ¬ IsPlanarKellerPair G₁ G₂)
    {p q u v : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0) (hP : P_vel u v)
    (φ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    (α_post α_aff : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K)
    (haff : IsVerticalPencilAffinePolyAut α_aff)
    {F₁ F₂ : MvPolynomial (Fin 2) K}
    (hF₁ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₁ =
      φ (sweepFieldEmbedding hwr hpar hu
        (((cremonaOfPolyAut α_post).trans (Ψ.trans (cremonaOfPolyAut α_aff)))
          (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)))))
    (hF₂ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₂ =
      φ (sweepFieldEmbedding hwr hpar hu
        (((cremonaOfPolyAut α_post).trans (Ψ.trans (cremonaOfPolyAut α_aff)))
          (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1))))) :
    ¬ IsPlanarKellerPair F₁ F₂ := by
  intro hK
  let am := algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
  let Ψ_aff := Ψ.trans (cremonaOfPolyAut α_aff)
  let A₀ := α_post.symm (X 0)
  let A₁ := α_post.symm (X 1)
  let G₁ := MvPolynomial.aeval ![F₁, F₂] A₀
  let G₂ := MvPolynomial.aeval ![F₁, F₂] A₁
  have hα_eq : ∀ P : MvPolynomial (Fin 2) K,
      MvPolynomial.aeval ![α_post (X 0), α_post (X 1)] P = α_post P := by
    let p1 : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K :=
      MvPolynomial.aeval ![α_post (X 0), α_post (X 1)]
    have hp : p1 = α_post.toAlgHom := by
      apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [p1]
    exact fun P => congrArg (fun ψ => ψ P) hp
  have haev_am : ∀ P : MvPolynomial (Fin 2) K,
      am (MvPolynomial.aeval ![F₁, F₂] P) =
        φ (sweepFieldEmbedding hwr hpar hu (Ψ_aff (am (α_post P)))) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a =>
      have h1 : MvPolynomial.aeval ![F₁, F₂] (MvPolynomial.C a) = MvPolynomial.C a :=
        MvPolynomial.aeval_C _ a
      have h2 : α_post (MvPolynomial.C a) = MvPolynomial.C a := by
        rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, MvPolynomial.algebraMap_eq]
      have hCa : am (MvPolynomial.C a) = algebraMap K _ a := by
        rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 2) K), MvPolynomial.algebraMap_eq]
      rw [h1, h2, hCa, AlgEquiv.commutes, AlgHom.commutes, AlgEquiv.commutes]
    | add P₁ P₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
    | mul_X P₁ j ih =>
      fin_cases j
      · simp only [Fin.zero_eta, map_mul, MvPolynomial.aeval_X, Matrix.cons_val_zero, ih]
        congr 1
        have hX0_aut : cremonaOfPolyAut α_post (am (X 0)) = am (α_post (X 0)) :=
          cremonaOfPolyAut_algebraMap α_post (X 0)
        change am F₁ = φ (sweepFieldEmbedding hwr hpar hu (Ψ_aff (am (α_post (X 0)))))
        rw [← hX0_aut]; exact hF₁
      · simp only [Fin.mk_one, map_mul, MvPolynomial.aeval_X, Matrix.cons_val_one,
          Matrix.cons_val_zero, ih]
        congr 1
        have hX1_aut : cremonaOfPolyAut α_post (am (X 1)) = am (α_post (X 1)) :=
          cremonaOfPolyAut_algebraMap α_post (X 1)
        change am F₂ = φ (sweepFieldEmbedding hwr hpar hu (Ψ_aff (am (α_post (X 1)))))
        rw [← hX1_aut]; exact hF₂
  have hG₁ : am G₁ = φ (sweepFieldEmbedding hwr hpar hu (Ψ_aff (am (X 0)))) := by
    dsimp [G₁, A₀]; rw [haev_am, AlgEquiv.apply_symm_apply]
  have hG₂ : am G₂ = φ (sweepFieldEmbedding hwr hpar hu (Ψ_aff (am (X 1)))) := by
    dsimp [G₂, A₁]; rw [haev_am, AlgEquiv.apply_symm_apply]
  have hA_id0 : MvPolynomial.aeval ![α_post (X 0), α_post (X 1)] A₀ = X 0 := by
    rw [hα_eq]; exact α_post.apply_symm_apply (X 0)
  have hA_id1 : MvPolynomial.aeval ![α_post (X 0), α_post (X 1)] A₁ = X 1 := by
    rw [hα_eq]; exact α_post.apply_symm_apply (X 1)
  have hjb_one := jacobianBracket_aeval (α_post (X 0)) (α_post (X 1)) A₀ A₁
  rw [hA_id0, hA_id1,
    show jacobianBracket (X 0 : MvPolynomial (Fin 2) K) (X 1) = 1 by
      unfold jacobianBracket; simp [pderiv_X]] at hjb_one
  have hu_ev : IsUnit (MvPolynomial.aeval ![α_post (X 0), α_post (X 1)]
      (jacobianBracket A₀ A₁)) :=
    ⟨{ val := MvPolynomial.aeval ![α_post (X 0), α_post (X 1)] (jacobianBracket A₀ A₁)
       inv := jacobianBracket (α_post (X 0)) (α_post (X 1))
       val_inv := hjb_one.symm
       inv_val := by rw [mul_comm]; exact hjb_one.symm }, rfl⟩
  have hu_jbA : IsUnit (jacobianBracket A₀ A₁) := by
    rw [hα_eq] at hu_ev
    rcases hu_ev with ⟨u_ev, hu_eq⟩
    exact ⟨Units.map α_post.symm.toRingEquiv.toRingHom.toMonoidHom u_ev, by
      change α_post.symm (u_ev : MvPolynomial (Fin 2) K) = _
      rw [hu_eq, AlgEquiv.symm_apply_apply]⟩
  rw [MvPolynomial.isUnit_iff_eq_C_of_isReduced] at hu_jbA
  rcases hu_jbA with ⟨cA, hcA_u, hjbA_eq⟩
  rcases hK with ⟨κu, hjbF⟩
  have hKG : IsPlanarKellerPair G₁ G₂ := by
    refine ⟨hcA_u.unit * κu, ?_⟩
    dsimp [G₁, G₂]
    rw [jacobianBracket_aeval, hjbA_eq, hjbF, MvPolynomial.aeval_C,
      MvPolynomial.algebraMap_eq, ← map_mul]
  rcases haff with ⟨a₁₁, a₁₀, a₂₁, a₂₂, a₂₀, hdet, hα0, hα1⟩
  have ha₁₁_ne : a₁₁ ≠ 0 := left_ne_zero_of_mul hdet
  let p' : Polynomial K := Polynomial.C a₁₁ * p + Polynomial.C a₁₀
  let q' : Polynomial K := Polynomial.C a₂₁ * p + Polynomial.C a₂₂ * q + Polynomial.C a₂₀
  let u' : Polynomial K := Polynomial.C a₁₁ * u
  let v' : Polynomial K := Polynomial.C a₂₁ * u + Polynomial.C a₂₂ * v
  have hp'_d : p'.derivative = Polynomial.C a₁₁ * p.derivative := by
    dsimp [p']
    rw [Polynomial.derivative_add, Polynomial.derivative_C_mul, Polynomial.derivative_C, add_zero]
  have hq'_d : q'.derivative = Polynomial.C a₂₁ * p.derivative + Polynomial.C a₂₂ * q.derivative := by
    dsimp [q']
    rw [Polynomial.derivative_add, Polynomial.derivative_add,
      Polynomial.derivative_C_mul, Polynomial.derivative_C_mul,
      Polynomial.derivative_C, add_zero]
  have hp'_dd : p'.derivative.derivative = Polynomial.C a₁₁ * p.derivative.derivative := by
    rw [hp'_d, Polynomial.derivative_C_mul]
  have hq'_dd : q'.derivative.derivative =
      Polynomial.C a₂₁ * p.derivative.derivative + Polynomial.C a₂₂ * q.derivative.derivative := by
    rw [hq'_d, Polynomial.derivative_add,
      Polynomial.derivative_C_mul, Polynomial.derivative_C_mul]
  have hwr' : p'.derivative * q'.derivative.derivative ≠
      q'.derivative * p'.derivative.derivative := by
    intro h0
    have hdiff0 := sub_eq_zero.mpr h0
    have hfac : p'.derivative * q'.derivative.derivative -
        q'.derivative * p'.derivative.derivative =
        Polynomial.C (a₁₁ * a₂₂) *
          (p.derivative * q.derivative.derivative - q.derivative * p.derivative.derivative) := by
      rw [hp'_dd, hq'_dd, hp'_d, hq'_d]
      simp only [Polynomial.C_mul]
      ring
    rw [hfac] at hdiff0
    rcases mul_eq_zero.mp hdiff0 with hC0 | hwr0
    · exact hdet (Polynomial.C_eq_zero.mp hC0)
    · exact hwr (sub_eq_zero.mp hwr0)
  have hpar' : p'.derivative * v' = q'.derivative * u' := by
    apply sub_eq_zero.mp
    have hfac : p'.derivative * v' - q'.derivative * u' =
        Polynomial.C (a₁₁ * a₂₂) * (p.derivative * v - q.derivative * u) := by
      dsimp [u', v']
      rw [hp'_d, hq'_d]
      simp only [Polynomial.C_mul]
      ring
    rw [hfac, sub_eq_zero.mpr hpar, mul_zero]
  have hu' : u' ≠ 0 := mul_ne_zero (Polynomial.C_ne_zero.mpr ha₁₁_ne) hu
  have hP' : P_vel u' v' := hP_vel ha₁₁_ne hP
  have hsweep_aff : ∀ z : FractionRing (MvPolynomial (Fin 2) K),
      sweepFieldEmbedding hwr hpar hu (cremonaOfPolyAut α_aff z) =
        sweepFieldEmbedding hwr' hpar' hu' z := by
    let hom1 : FractionRing (MvPolynomial (Fin 2) K) →+* FractionRing (MvPolynomial (Fin 2) K) :=
      (sweepFieldEmbedding hwr hpar hu).toRingHom.comp (cremonaOfPolyAut α_aff).toRingHom
    let hom2 : FractionRing (MvPolynomial (Fin 2) K) →+* FractionRing (MvPolynomial (Fin 2) K) :=
      (sweepFieldEmbedding hwr' hpar' hu').toRingHom
    have heq : hom1 = hom2 := by
      apply IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial (Fin 2) K))
      apply MvPolynomial.ringHom_ext
      · intro c
        change sweepFieldEmbedding hwr hpar hu (cremonaOfPolyAut α_aff (am (MvPolynomial.C c))) =
          sweepFieldEmbedding hwr' hpar' hu' (am (MvPolynomial.C c))
        have hCa : am (MvPolynomial.C c) = algebraMap K _ c := by
          rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 2) K), MvPolynomial.algebraMap_eq]
        rw [hCa, AlgEquiv.commutes, AlgHom.commutes, AlgHom.commutes]
      · intro i
        change sweepFieldEmbedding hwr hpar hu (cremonaOfPolyAut α_aff (am (X i))) =
          sweepFieldEmbedding hwr' hpar' hu' (am (X i))
        rw [cremonaOfPolyAut_algebraMap, sweepFieldEmbedding_algebraMap,
          sweepFieldEmbedding_algebraMap]
        congr 1
        fin_cases i
        · simp only [Fin.zero_eta, hα0, map_add, map_mul,
            MvPolynomial.aeval_C, MvPolynomial.aeval_X, Matrix.cons_val_zero,
            MvPolynomial.algebraMap_eq, sweepT₁, sweepT₂, p', u',
            Polynomial.aeval_C]
          ring
        · simp only [Fin.mk_one, hα1, map_add, map_mul,
            MvPolynomial.aeval_C, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
            MvPolynomial.algebraMap_eq, sweepT₁, sweepT₂, q', v',
            Polynomial.aeval_C]
          ring
    exact fun z => congrArg (fun ψ => ψ z) heq
  have hG₁' : am G₁ = φ (sweepFieldEmbedding hwr' hpar' hu' (Ψ (am (X 0)))) := by
    rw [hG₁]; change φ (sweepFieldEmbedding hwr hpar hu (cremonaOfPolyAut α_aff (Ψ (am (X 0))))) = _
    rw [hsweep_aff]
  have hG₂' : am G₂ = φ (sweepFieldEmbedding hwr' hpar' hu' (Ψ (am (X 1)))) := by
    rw [hG₂]; change φ (sweepFieldEmbedding hwr hpar hu (cremonaOfPolyAut α_aff (Ψ (am (X 1))))) = _
    rw [hsweep_aff]
  exact hΨ_excl hwr' hpar' hu' hP' φ hG₁' hG₂' hKG

/-- **Unconditional Exclusion of Arbitrary Pre-Cremona `φ ∈ Cr₂(K)` × All Pencil-Preserving
Double-Coset Conjugates `Aut(𝔸²_K) ∘ Ψ_m ∘ Aff₂^(U)(K)` (`m ≥ 1`)**. -/
theorem not_isPlanarKellerPair_of_arbitrary_preCremona_allMultiplicityProjectiveFiberWithAut
    {K : Type*} [Field K] [CharZero K]
    {p q u v : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0)
    (m : ℕ) (hm : 1 ≤ m) (hm_or_dvd : m ≤ 2 ∨ u ∣ v)
    (φ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    (α_post α_aff : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K)
    (haff : IsVerticalPencilAffinePolyAut α_aff)
    {F₁ F₂ : MvPolynomial (Fin 2) K}
    (hF₁ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₁ =
      φ (sweepFieldEmbedding hwr hpar hu
        (((cremonaOfPolyAut α_post).trans
          ((laurentMonomialCremona K (-1) 0 (-(m : ℤ)) 1 (Or.inr (by ring))).trans
            (cremonaOfPolyAut α_aff)))
          (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)))))
    (hF₂ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₂ =
      φ (sweepFieldEmbedding hwr hpar hu
        (((cremonaOfPolyAut α_post).trans
          ((laurentMonomialCremona K (-1) 0 (-(m : ℤ)) 1 (Or.inr (by ring))).trans
            (cremonaOfPolyAut α_aff)))
          (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1))))) :
    ¬ IsPlanarKellerPair F₁ F₂ := by
  refine not_isPlanarKellerPair_of_postAut_preVerticalPencilAff_conjugate
    (laurentMonomialCremona K (-1) 0 (-(m : ℤ)) 1 (Or.inr (by ring)))
    (fun u₀ v₀ => m ≤ 2 ∨ u₀ ∣ v₀)
    (fun {u₀ v₀ a₁₁ a₂₁ a₂₂} ha₁₁ hcond => ?_)
    (fun {_ _ _ _} hwr' hpar' hu' hcond' φ' {_ _} h1 h2 =>
      not_isPlanarKellerPair_of_arbitrary_preCremona_allMultiplicityProjectiveFiberPost
        hwr' hpar' hu' m hm hcond' φ' h1 h2)
    hwr hpar hu hm_or_dvd φ α_post α_aff haff hF₁ hF₂
  rcases hcond with hle2 | ⟨h_uv, hv_eq⟩
  · exact Or.inl hle2
  · refine Or.inr ⟨Polynomial.C a₁₁⁻¹ * (Polynomial.C a₂₁ + Polynomial.C a₂₂ * h_uv), ?_⟩
    rw [hv_eq]
    have hc : (Polynomial.C a₁₁ : Polynomial K) * Polynomial.C a₁₁⁻¹ = 1 := by
      rw [← Polynomial.C_mul, mul_inv_cancel₀ ha₁₁, map_one]
    calc Polynomial.C a₂₁ * u₀ + Polynomial.C a₂₂ * (u₀ * h_uv)
        = (Polynomial.C a₁₁ * Polynomial.C a₁₁⁻¹) *
            (Polynomial.C a₂₁ * u₀ + Polynomial.C a₂₂ * (u₀ * h_uv)) := by rw [hc, one_mul]
      _ = (Polynomial.C a₁₁ * u₀) *
            (Polynomial.C a₁₁⁻¹ * (Polynomial.C a₂₁ + Polynomial.C a₂₂ * h_uv)) := by ring

/-- **Speyer's Canonical Planar Tangent Sweep Exclusion Against Arbitrary `φ ∈ Cr₂(K)` and
All-Multiplicity Projective-Fiber De Jonquières Post-Cremona `Aut(𝔸²_K) ∘ Ψ_m ∘ Aff₂^(U)(K)`
(`m ≥ 1`) for All Polynomial Graph Curves `(p(w), q(w))` (`deg p ≤ 1`) of Any Degree**. -/
theorem speyer_graph_arbitrary_preCremona_allMultiplicityProjectiveFiberWithAut_exclusion
    {K : Type*} [Field K] [CharZero K]
    {p q : Polynomial K} (hp_deg : p.natDegree ≤ 1)
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hp' : p.derivative ≠ 0)
    (m : ℕ) (hm : 1 ≤ m)
    (φ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    (α_post α_aff : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K)
    (haff : IsVerticalPencilAffinePolyAut α_aff)
    {F₁ F₂ : MvPolynomial (Fin 2) K}
    (hF₁ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₁ =
      φ (sweepFieldEmbedding hwr (mul_comm p.derivative q.derivative) hp'
        (((cremonaOfPolyAut α_post).trans
          ((laurentMonomialCremona K (-1) 0 (-(m : ℤ)) 1 (Or.inr (by norm_num))).trans
            (cremonaOfPolyAut α_aff)))
          (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)))))
    (hF₂ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₂ =
      φ (sweepFieldEmbedding hwr (mul_comm p.derivative q.derivative) hp'
        (((cremonaOfPolyAut α_post).trans
          ((laurentMonomialCremona K (-1) 0 (-(m : ℤ)) 1 (Or.inr (by norm_num))).trans
            (cremonaOfPolyAut α_aff)))
          (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1))))) :
    ¬ IsPlanarKellerPair F₁ F₂ := by
  have hp'_deg0 : p.derivative.natDegree = 0 := by
    have hle := Polynomial.natDegree_derivative_le p
    omega
  have hp'_C : p.derivative = Polynomial.C (p.derivative.coeff 0) :=
    Polynomial.eq_C_of_natDegree_eq_zero hp'_deg0
  have hc_ne : p.derivative.coeff 0 ≠ 0 := fun h0 =>
    hp' (by rw [hp'_C, h0, map_zero])
  have hdvd : p.derivative ∣ q.derivative := by
    rw [hp'_C]
    refine ⟨Polynomial.C (p.derivative.coeff 0)⁻¹ * q.derivative, ?_⟩
    rw [← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hc_ne, map_one, one_mul]
  exact not_isPlanarKellerPair_of_arbitrary_preCremona_allMultiplicityProjectiveFiberWithAut
    hwr (mul_comm p.derivative q.derivative) hp' m hm (Or.inr hdvd) φ α_post α_aff haff hF₁ hF₂

/-- **Speyer's Canonical Planar Tangent Sweep Exclusion Against Arbitrary `φ ∈ Cr₂(K)` and
All-Multiplicity Projective-Fiber De Jonquières Post-Cremona `Aut(𝔸²_K) ∘ Ψ_m ∘ Aff₂^(U)(K)`
(`m ≥ 1`) for All Non-Collinear Monomial Curves `(w^r, w^s)` (`1 ≤ r < s`, Smooth or Cuspidal)**. -/
theorem speyer_monomial_arbitrary_preCremona_allMultiplicityProjectiveFiberWithAut_exclusion
    {K : Type*} [Field K] [CharZero K]
    {p q : Polynomial K} (r s : ℕ) (hr : 1 ≤ r) (hrs : r < s)
    (hp_eq : p = Polynomial.X ^ r) (hq_eq : q = Polynomial.X ^ s)
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpr : p.derivative ≠ 0)
    (m : ℕ) (hm : 1 ≤ m)
    (φ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    (α_post α_aff : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K)
    (haff : IsVerticalPencilAffinePolyAut α_aff)
    {F₁ F₂ : MvPolynomial (Fin 2) K}
    (hF₁ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₁ =
      φ (sweepFieldEmbedding hwr (mul_comm p.derivative q.derivative) hpr
        (((cremonaOfPolyAut α_post).trans
          ((laurentMonomialCremona K (-1) 0 (-(m : ℤ)) 1 (Or.inr (by norm_num))).trans
            (cremonaOfPolyAut α_aff)))
          (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)))))
    (hF₂ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₂ =
      φ (sweepFieldEmbedding hwr (mul_comm p.derivative q.derivative) hpr
        (((cremonaOfPolyAut α_post).trans
          ((laurentMonomialCremona K (-1) 0 (-(m : ℤ)) 1 (Or.inr (by norm_num))).trans
            (cremonaOfPolyAut α_aff)))
          (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1))))) :
    ¬ IsPlanarKellerPair F₁ F₂ := by
  have hr_ne : (r : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdvd : p.derivative ∣ q.derivative := by
    rw [hp_eq, hq_eq, Polynomial.derivative_X_pow, Polynomial.derivative_X_pow]
    have hsplit : s - 1 = (r - 1) + (s - r) := by omega
    rw [hsplit, pow_add]
    refine ⟨Polynomial.C ((r : K)⁻¹ * (s : K)) * Polynomial.X ^ (s - r), ?_⟩
    have hc : Polynomial.C (r : K) * Polynomial.C ((r : K)⁻¹ * (s : K)) =
        Polynomial.C (s : K) := by
      rw [← Polynomial.C_mul, ← mul_assoc, mul_inv_cancel₀ hr_ne, one_mul]
    calc Polynomial.C (s : K) * (Polynomial.X ^ (r - 1) * Polynomial.X ^ (s - r))
        = (Polynomial.C (r : K) * Polynomial.C ((r : K)⁻¹ * (s : K))) *
            (Polynomial.X ^ (r - 1) * Polynomial.X ^ (s - r)) := by rw [hc]
      _ = Polynomial.C (r : K) * Polynomial.X ^ (r - 1) *
            (Polynomial.C ((r : K)⁻¹ * (s : K)) * Polynomial.X ^ (s - r)) := by ring
  exact not_isPlanarKellerPair_of_arbitrary_preCremona_allMultiplicityProjectiveFiberWithAut
    hwr (mul_comm p.derivative q.derivative) hpr m hm (Or.inr hdvd) φ α_post α_aff haff hF₁ hF₂

end

end TruthMines.PlanarJacobianCremona
