import TruthMines.PlanarJacobianCremona.UnconditionalAllMultiplicityProjectiveFiber

/-!
# General-Field & Full-`Aff₂(K)` Unconditional All-Multiplicity Projective-Fiber Exclusions

Building on `UnconditionalAllMultiplicityProjectiveFiber.lean`, this module descends the
all-multiplicity exclusion of `Ψ_m(U, V) = (1/U, V / U^m)` to arbitrary characteristic-zero fields
`K` (`[Field K] [CharZero K]`) and conjugates on the right by the **entire 2D affine group
`Aff₂(K) = GL₂(K) ⋉ K²`** and on the left by **`Aut(𝔸²_K)`** — with **zero** divisibility or
degree restrictions on the curve `(p, q)` or tangent-parallel velocity `(u, v)`:

1. **`not_isPlanarKellerPair_of_arbitrary_preCremona_allMultiplicityProjectiveFiber_unconditional`**:
   excludes **100% of `φ ∈ Cr₂(K)`** against `Ψ_m` for **all `m ≥ 1`**, **all** non-collinear
   curves `(p, q)`, and **all** nonzero tangent-parallel velocities `(u, v)`.
2. **`not_isPlanarKellerPair_of_arbitrary_preCremona_allMultiplicityProjectiveFiberWithFullAff_unconditional`**:
   excludes **100% of `φ ∈ Cr₂(K)`** against **100% of `Aut(𝔸²_K) ∘ Ψ_m ∘ Aff₂(K)`** for **all
   `m ≥ 1`**, **all** non-collinear curves `(p, q)`, and **all** nonzero tangent-parallel
   velocities `(u, v)`.
3. **`speyer_canonical_arbitrary_preCremona_allMultiplicityProjectiveFiberWithFullAff_exclusion`**:
   Speyer's canonical planar tangent sweep `(p(w) + γ p'(w), q(w) + γ q'(w))` is unconditionally
   excluded across **100% of non-collinear polynomial curves `(p, q)` of any degree**, **100% of
   `φ ∈ Cr₂(K)`**, and **100% of `Aut(𝔸²_K) ∘ Ψ_m ∘ Aff₂(K)` (`m ≥ 1`)**.
-/

namespace TruthMines.PlanarJacobianCremona

open MvPolynomial
open TruthMines.JacobianConjecture

noncomputable section

private theorem pderiv_map_mvPoly_uncond {K L : Type*} [CommRing K] [CommRing L] (iKL : K →+* L)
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

private theorem map_aeval_X_poly_uncond {K L : Type*} [CommRing K] [CommRing L] (iKL : K →+* L)
    (j : Fin 2) (f : Polynomial K) :
    MvPolynomial.map iKL (Polynomial.aeval (X j : MvPolynomial (Fin 2) K) f) =
      Polynomial.aeval (X j : MvPolynomial (Fin 2) L) (f.map iKL) := by
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂, Polynomial.map_add, map_add]
  | monomial n c =>
    rw [Polynomial.aeval_monomial, Polynomial.map_monomial, Polynomial.aeval_monomial]
    simp [MvPolynomial.algebraMap_eq]

/-- **Unconditional General-Field Exclusion of Arbitrary Pre-Cremona `φ ∈ Cr₂(K)` ×
All-Multiplicity Projective-Fiber De Jonquières Post-Cremona `Ψ_m(U, V) = (1/U, V / U^m)`
(`m ≥ 1`) Across All Curves and Velocities**:
Over **any** characteristic-zero field `K`, excludes **100% of `φ ∈ Cr₂(K)`** for **every**
`m ≥ 1`, **every** non-collinear polynomial curve `(p, q)`, and **every** nonzero
tangent-parallel velocity `(u, v)`. -/
theorem not_isPlanarKellerPair_of_arbitrary_preCremona_allMultiplicityProjectiveFiber_unconditional
    {K : Type*} [Field K] [CharZero K]
    {p q u v : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0)
    (m : ℕ) (hm : 1 ≤ m)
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
  by_cases hm_le2 : m ≤ 2
  · exact not_isPlanarKellerPair_of_arbitrary_preCremona_allMultiplicityProjectiveFiberPost
      hwr hpar hu m hm (Or.inl hm_le2) φ hF₁ hF₂
  have hm_ge2 : 2 ≤ m := by omega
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
            map_add, map_mul, MvPolynomial.map_X, map_aeval_X_poly_uncond]; rfl
        · simp only [MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero, sweepT₂,
            map_add, map_mul, MvPolynomial.map_X, map_aeval_X_poly_uncond]; rfl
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
  have hKL : IsPlanarKellerPair (MvPolynomial.map iKL F₁) (MvPolynomial.map iKL F₂) := by
    rcases hK with ⟨uK, huK⟩
    refine ⟨Units.map iKL.toMonoidHom uK, ?_⟩
    have hmap_jb :
        jacobianBracket (MvPolynomial.map iKL F₁) (MvPolynomial.map iKL F₂) =
          MvPolynomial.map iKL (jacobianBracket F₁ F₂) := by
      unfold jacobianBracket
      rw [pderiv_map_mvPoly_uncond, pderiv_map_mvPoly_uncond,
        pderiv_map_mvPoly_uncond, pderiv_map_mvPoly_uncond,
        map_sub, map_mul, map_mul]
    rw [hmap_jb, huK, MvPolynomial.map_C]
    rfl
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
  exact not_isPlanarKellerPair_of_arbitrary_preCremona_allMultiplicityProjectiveFiber_unconditional_algClosed
    hwrL hpar₀ hu₀ hbez m hm_ge2 φL' hFL₁ hFL₂ hKL

/-- **Unconditional Full-`Aff₂(K)` Double-Coset Exclusion (`Aut(𝔸²_K) ∘ Ψ_m ∘ Aff₂(K)`) Across All
Multiplicities `m ≥ 1`, All Curves, All Velocities, and 100% of `φ ∈ Cr₂(K)`**:
Over **any** characteristic-zero field `K`, excludes **100% of `φ ∈ Cr₂(K)`** against **every**
double-coset conjugate `(cremonaOfPolyAut α_post).trans (Ψ_m.trans (cremonaOfPolyAut α_aff))`
(`α_post ∈ Aut(𝔸²_K)`, `α_aff ∈ Aff₂(K)`) for **every** `m ≥ 1`, **every** non-collinear curve
`(p, q)`, and **every** nonzero tangent-parallel velocity `(u, v)`. -/
theorem not_isPlanarKellerPair_of_arbitrary_preCremona_allMultiplicityProjectiveFiberWithFullAff_unconditional
    {K : Type*} [Field K] [CharZero K]
    {p q u v : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0)
    (m : ℕ) (hm : 1 ≤ m)
    (φ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    (α_post α_aff : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K)
    (haff : IsAffinePolyAut α_aff)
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
    ¬ IsPlanarKellerPair F₁ F₂ :=
  not_isPlanarKellerPair_of_postAut_preAff_conjugate
    (laurentMonomialCremona K (-1) 0 (-(m : ℤ)) 1 (Or.inr (by ring)))
    (fun {_ _ _ _} hwr' hpar' hu' φ' {_ _} h1 h2 =>
      not_isPlanarKellerPair_of_arbitrary_preCremona_allMultiplicityProjectiveFiber_unconditional
        hwr' hpar' hu' m hm φ' h1 h2)
    hwr hpar hu φ α_post α_aff haff hF₁ hF₂

/-- **Speyer's Canonical Planar Tangent Sweep Exclusion Against 100% of `φ ∈ Cr₂(K)` and
100% of `Aut(𝔸²_K) ∘ Ψ_m ∘ Aff₂(K)` (`m ≥ 1`) Across All Non-Collinear Polynomial Curves of Any
Degree**. -/
theorem speyer_canonical_arbitrary_preCremona_allMultiplicityProjectiveFiberWithFullAff_exclusion
    {K : Type*} [Field K] [CharZero K]
    {p q : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hp' : p.derivative ≠ 0)
    (m : ℕ) (hm : 1 ≤ m)
    (φ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    (α_post α_aff : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K)
    (haff : IsAffinePolyAut α_aff)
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
    ¬ IsPlanarKellerPair F₁ F₂ :=
  not_isPlanarKellerPair_of_arbitrary_preCremona_allMultiplicityProjectiveFiberWithFullAff_unconditional
    hwr (mul_comm p.derivative q.derivative) hp' m hm φ α_post α_aff haff hF₁ hF₂

end

end TruthMines.PlanarJacobianCremona
