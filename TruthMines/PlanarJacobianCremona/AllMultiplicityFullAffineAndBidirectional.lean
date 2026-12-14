import TruthMines.PlanarJacobianCremona.ProjectiveFiberUnitQuotientExclusion

/-!
# General-Field Bidirectional (`u ∣ v ∨ v ∣ u`) & Full-`Aff₂(K)` Linear-Velocity All-Multiplicity Exclusions

Building on `ProjectiveFiberUnitQuotientExclusion.lean`, this module descends the swapped-divisibility
(`deg v₀ = 0`) and linear-primitive-velocity (`max(deg u₀, deg v₀) ≤ 1`) exclusions for
`Ψ_m(U, V) = (1/U, V / U^m)` across **all multiplicities `m ≥ 1`** to arbitrary characteristic-zero
fields `K` and transfers them across the **entire 2D affine group `Aff₂(K) = GL₂(K) ⋉ K²`**:

1. **`not_isPlanarKellerPair_of_arbitrary_preCremona_allMultiplicityProjectiveFiber_bidirectional`**:
   excludes **100% of `φ ∈ Cr₂(K)`** against `Ψ_m` for **all `m ≥ 1`** whenever
   `m ≤ 2 ∨ u ∣ v ∨ v ∣ u ∨ HasLinearPrimitiveVelocity u v`.
2. **`not_isPlanarKellerPair_of_postAut_preAff_predicate_conjugate`** and
   **`not_isPlanarKellerPair_of_arbitrary_preCremona_allMultiplicityProjectiveFiberFullAff`**:
   excludes **100% of `φ ∈ Cr₂(K)`** against the **full double coset
   `Aut(𝔸²_K) ∘ Ψ_m ∘ Aff₂(K)`** across **all `m ≥ 1`** whenever
   `m ≤ 2 ∨ HasLinearPrimitiveVelocity u v`.
3. **`speyer_consecutive_monomial_arbitrary_preCremona_allMultiplicityFullAff_exclusion`**,
   **`speyer_any_monomial_arbitrary_preCremona_allMultiplicityWithAut_exclusion`**, and
   **`speyer_any_graph_arbitrary_preCremona_allMultiplicityWithAut_exclusion`**:
   unconditional all-multiplicity exclusions for all consecutive monomial curves `(w^r, w^(r+1))` /
   `(w^(r+1), w^r)` (including `(w^2, w^3)`) under **full `Aff₂(K)`**, and for all distinct-exponent
   monomial curves `(w^r, w^s)` (`r ≠ s`) and graph curves (`deg p ≤ 1 ∨ deg q ≤ 1`) in either
   coordinate order.
-/

namespace TruthMines.PlanarJacobianCremona

open MvPolynomial
open TruthMines.JacobianConjecture

noncomputable section

/-- Primitive tangent-parallel velocity of degree `≤ 1` after factoring out a nonzero common
polynomial divisor `d ∈ K[w] \ {0}` (`u = d * u₁, v = d * v₁`, `deg u₁ ≤ 1, deg v₁ ≤ 1`).
This condition is invariant under the entire 2D linear/affine group `GL₂(K)`. -/
def HasLinearPrimitiveVelocity {K : Type*} [Field K] (u v : Polynomial K) : Prop :=
  ∃ d u₁ v₁ : Polynomial K,
    d ≠ 0 ∧ u = d * u₁ ∧ v = d * v₁ ∧ u₁.natDegree ≤ 1 ∧ v₁.natDegree ≤ 1

theorem hasLinearPrimitiveVelocity_of_linearComb {K : Type*} [Field K]
    {u v : Polynomial K} (hlin : HasLinearPrimitiveVelocity u v)
    (a₁₁ a₁₂ a₂₁ a₂₂ : K) :
    HasLinearPrimitiveVelocity
      (Polynomial.C a₁₁ * u + Polynomial.C a₁₂ * v)
      (Polynomial.C a₂₁ * u + Polynomial.C a₂₂ * v) := by
  rcases hlin with ⟨d, u₁, v₁, hd, hu, hv, hu₁, hv₁⟩
  refine ⟨d, Polynomial.C a₁₁ * u₁ + Polynomial.C a₁₂ * v₁,
    Polynomial.C a₂₁ * u₁ + Polynomial.C a₂₂ * v₁, hd,
    by rw [hu, hv]; ring, by rw [hu, hv]; ring, ?_, ?_⟩
  · exact le_trans (Polynomial.natDegree_add_le _ _)
      (max_le (le_trans (Polynomial.natDegree_C_mul_le _ _) hu₁)
        (le_trans (Polynomial.natDegree_C_mul_le _ _) hv₁))
  · exact le_trans (Polynomial.natDegree_add_le _ _)
      (max_le (le_trans (Polynomial.natDegree_C_mul_le _ _) hu₁)
        (le_trans (Polynomial.natDegree_C_mul_le _ _) hv₁))

private theorem pderiv_map_mvPoly_bidir {K L : Type*} [CommRing K] [CommRing L] (iKL : K →+* L)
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

private theorem map_aeval_X_poly_bidir {K L : Type*} [CommRing K] [CommRing L] (iKL : K →+* L)
    (j : Fin 2) (f : Polynomial K) :
    MvPolynomial.map iKL (Polynomial.aeval (X j : MvPolynomial (Fin 2) K) f) =
      Polynomial.aeval (X j : MvPolynomial (Fin 2) L) (f.map iKL) := by
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂, Polynomial.map_add, map_add]
  | monomial n c =>
    rw [Polynomial.aeval_monomial, Polynomial.map_monomial, Polynomial.aeval_monomial]
    simp [MvPolynomial.algebraMap_eq]

/-- **Unified General-Field Exclusion of Arbitrary Pre-Cremona `φ ∈ Cr₂(K)` × All-Multiplicity
Projective-Fiber De Jonquières Post-Cremona `Ψ_m(U, V) = (1/U, V / U^m)` (`m ≥ 1`)**:
Over **any** characteristic-zero field `K`, excludes **100% of `φ ∈ Cr₂(K)`** for **every**
`m ≥ 1` whenever `m ≤ 2 ∨ u ∣ v ∨ v ∣ u ∨ HasLinearPrimitiveVelocity u v`. -/
theorem not_isPlanarKellerPair_of_arbitrary_preCremona_allMultiplicityProjectiveFiber_bidirectional
    {K : Type*} [Field K] [CharZero K]
    {p q u v : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0)
    (m : ℕ) (hm : 1 ≤ m)
    (hcond : m ≤ 2 ∨ u ∣ v ∨ v ∣ u ∨ HasLinearPrimitiveVelocity u v)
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
  rcases hcond with hm2 | h_uv | h_vu_or_lin
  · omega
  · exact not_isPlanarKellerPair_of_arbitrary_preCremona_allMultiplicityProjectiveFiberPost
      hwr hpar hu m hm (Or.inr h_uv) φ hF₁ hF₂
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
            map_add, map_mul, MvPolynomial.map_X, map_aeval_X_poly_bidir]; rfl
        · simp only [MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero, sweepT₂,
            map_add, map_mul, MvPolynomial.map_X, map_aeval_X_poly_bidir]; rfl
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
      rw [pderiv_map_mvPoly_bidir, pderiv_map_mvPoly_bidir,
        pderiv_map_mvPoly_bidir, pderiv_map_mvPoly_bidir,
        map_sub, map_mul, map_mul]
    rw [hmap_jb, huK, MvPolynomial.map_C]
    rfl
  rcases h_vu_or_lin with ⟨h_vu, hu_eq⟩ | ⟨d, u₁, v₁, hd_ne, hu_eq, hv_eq, hu₁_le1, hv₁_le1⟩
  · have hv : v ≠ 0 := fun hv0 => hu (by rw [hu_eq, hv0, zero_mul])
    have hvL : vL ≠ 0 := fun h0 =>
      hv (Polynomial.map_injective iKL iKL.injective (h0.trans (Polynomial.map_zero iKL).symm))
    let u₀ : Polynomial L := h_vu.map iKL
    let v₀ : Polynomial L := 1
    have huL_eq : uL = vL * u₀ := by dsimp [uL, vL, u₀]; rw [hu_eq, Polynomial.map_mul]
    have hvL_eq : vL = vL * v₀ := by dsimp [v₀]; ring
    have hu₀ : u₀ ≠ 0 := fun h0 => huL (by rw [huL_eq, h0, mul_zero])
    have hpar₀ : pL.derivative * v₀ = qL.derivative * u₀ := by
      apply mul_left_cancel₀ hvL
      calc vL * (pL.derivative * v₀) = pL.derivative * (vL * v₀) := by ring
        _ = pL.derivative * vL := by rw [← hvL_eq]
        _ = qL.derivative * uL := hparL
        _ = vL * (qL.derivative * u₀) := by rw [huL_eq]; ring
    have hbez : (0 : Polynomial L) * u₀ + 1 * v₀ = 1 := by dsimp [v₀]; ring
    let φL' := (velocityScalingCremona vL hvL).trans φL
    have hFL₁ : amL (MvPolynomial.map iKL F₁) =
        φL' (sweepFieldEmbedding hwrL hpar₀ hu₀ (ΨL (amL (X 0)))) := by
      change amL (MvPolynomial.map iKL F₁) =
        φL (velocityScalingCremona vL hvL (sweepFieldEmbedding hwrL hpar₀ hu₀ (ΨL (amL (X 0)))))
      rw [← sweepFieldEmbedding_eq_velocityScalingCremona_comp hwrL hparL huL hvL hu₀
          huL_eq hvL_eq hpar₀,
        ← hΨ0_bc, hsweep_comm,
        show φL (baseChangeFracHom iKL _) = baseChangeFracHom iKL (φ _) from
          baseChangeCremona_fracHom iKL φ _,
        ← hF₁, baseChangeFracHom_algebraMap]
    have hFL₂ : amL (MvPolynomial.map iKL F₂) =
        φL' (sweepFieldEmbedding hwrL hpar₀ hu₀ (ΨL (amL (X 1)))) := by
      change amL (MvPolynomial.map iKL F₂) =
        φL (velocityScalingCremona vL hvL (sweepFieldEmbedding hwrL hpar₀ hu₀ (ΨL (amL (X 1)))))
      rw [← sweepFieldEmbedding_eq_velocityScalingCremona_comp hwrL hparL huL hvL hu₀
          huL_eq hvL_eq hpar₀,
        ← hΨ1_bc, hsweep_comm,
        show φL (baseChangeFracHom iKL _) = baseChangeFracHom iKL (φ _) from
          baseChangeCremona_fracHom iKL φ _,
        ← hF₂, baseChangeFracHom_algebraMap]
    exact not_isPlanarKellerPair_of_arbitrary_preCremona_allMultiplicityProjectiveFiber_deg_v0_zero_algClosed
      hwrL hpar₀ hu₀ hbez m hm_ge2 Polynomial.natDegree_one φL' hFL₁ hFL₂ hKL
  · let dL := d.map iKL
    let u₁L := u₁.map iKL
    let v₁L := v₁.map iKL
    have hdL_ne : dL ≠ 0 := fun h0 =>
      hd_ne (Polynomial.map_injective iKL iKL.injective (h0.trans (Polynomial.map_zero iKL).symm))
    have huL_d : uL = dL * u₁L := by dsimp [uL, dL, u₁L]; rw [hu_eq, Polynomial.map_mul]
    have hvL_d : vL = dL * v₁L := by dsimp [vL, dL, v₁L]; rw [hv_eq, Polynomial.map_mul]
    have hu₁L_ne : u₁L ≠ 0 := fun h0 => huL (by rw [huL_d, h0, mul_zero])
    have hpar₁ : pL.derivative * v₁L = qL.derivative * u₁L := by
      apply mul_left_cancel₀ hdL_ne
      calc dL * (pL.derivative * v₁L) = pL.derivative * (dL * v₁L) := by ring
        _ = pL.derivative * vL := by rw [← hvL_d]
        _ = qL.derivative * uL := hparL
        _ = dL * (qL.derivative * u₁L) := by rw [huL_d]; ring
    obtain ⟨g, u₀, v₀, au, bv, hg_ne, hu₀, hu₁_g, hv₁_g, hpar₀, hbez⟩ :=
      exists_primitive_velocity hpar₁ hu₁L_ne
    have hdg_ne : dL * g ≠ 0 := mul_ne_zero hdL_ne hg_ne
    have huL_eq : uL = (dL * g) * u₀ := by rw [huL_d, hu₁_g, mul_assoc]
    have hvL_eq : vL = (dL * g) * v₀ := by rw [hvL_d, hv₁_g, mul_assoc]
    have hu₀_le1 : u₀.natDegree ≤ 1 := by
      have h1 : u₁L.natDegree = g.natDegree + u₀.natDegree := by
        rw [hu₁_g, Polynomial.natDegree_mul hg_ne hu₀]
      have h2 : u₁L.natDegree ≤ 1 := le_trans (Polynomial.natDegree_map_le) hu₁_le1
      omega
    have hv₀_le1 : v₀.natDegree ≤ 1 := by
      by_cases hv₀_0 : v₀ = 0
      · rw [hv₀_0, Polynomial.natDegree_zero]; omega
      · have h1 : v₁L.natDegree = g.natDegree + v₀.natDegree := by
          rw [hv₁_g, Polynomial.natDegree_mul hg_ne hv₀_0]
        have h2 : v₁L.natDegree ≤ 1 := le_trans (Polynomial.natDegree_map_le) hv₁_le1
        omega
    let φL' := (velocityScalingCremona (dL * g) hdg_ne).trans φL
    have hFL₁ : amL (MvPolynomial.map iKL F₁) =
        φL' (sweepFieldEmbedding hwrL hpar₀ hu₀ (ΨL (amL (X 0)))) := by
      change amL (MvPolynomial.map iKL F₁) =
        φL (velocityScalingCremona (dL * g) hdg_ne
          (sweepFieldEmbedding hwrL hpar₀ hu₀ (ΨL (amL (X 0)))))
      rw [← sweepFieldEmbedding_eq_velocityScalingCremona_comp hwrL hparL huL hdg_ne hu₀
          huL_eq hvL_eq hpar₀,
        ← hΨ0_bc, hsweep_comm,
        show φL (baseChangeFracHom iKL _) = baseChangeFracHom iKL (φ _) from
          baseChangeCremona_fracHom iKL φ _,
        ← hF₁, baseChangeFracHom_algebraMap]
    have hFL₂ : amL (MvPolynomial.map iKL F₂) =
        φL' (sweepFieldEmbedding hwrL hpar₀ hu₀ (ΨL (amL (X 1)))) := by
      change amL (MvPolynomial.map iKL F₂) =
        φL (velocityScalingCremona (dL * g) hdg_ne
          (sweepFieldEmbedding hwrL hpar₀ hu₀ (ΨL (amL (X 1)))))
      rw [← sweepFieldEmbedding_eq_velocityScalingCremona_comp hwrL hparL huL hdg_ne hu₀
          huL_eq hvL_eq hpar₀,
        ← hΨ1_bc, hsweep_comm,
        show φL (baseChangeFracHom iKL _) = baseChangeFracHom iKL (φ _) from
          baseChangeCremona_fracHom iKL φ _,
        ← hF₂, baseChangeFracHom_algebraMap]
    exact not_isPlanarKellerPair_of_arbitrary_preCremona_allMultiplicityProjectiveFiber_linearVelocity_algClosed
      hwrL hpar₀ hu₀ hbez m hm_ge2 hu₀_le1 hv₀_le1 φL' hFL₁ hFL₂ hKL


/-- **Universal Two-Sided Post-Conjugation Transfer (`Aut(𝔸²_K) ∘ Ψ ∘ Aff₂(K)`) Under a
`GL₂(K)`-Invariant Velocity Predicate `P_vel`**:
If `Ψ ∈ Cr₂(K)` never produces a planar Keller pair across `φ ∈ Cr₂(K)` whenever `P_vel u v` holds,
and `P_vel` is preserved by all invertible 2×2 linear combinations of `(u, v)`, then every double-coset
conjugate `(cremonaOfPolyAut α_post).trans (Ψ.trans (cremonaOfPolyAut α_aff))` with
`α_post ∈ Aut(𝔸²_K)` and `α_aff ∈ Aff₂(K)` is likewise excluded across **100% of `φ ∈ Cr₂(K)`**. -/
theorem not_isPlanarKellerPair_of_postAut_preAff_predicate_conjugate
    {K : Type*} [Field K] [CharZero K]
    (Ψ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    (P_vel : Polynomial K → Polynomial K → Prop)
    (hP_vel : ∀ {u₀ v₀ : Polynomial K} (a₁₁ a₁₂ a₂₁ a₂₂ : K),
      a₁₁ * a₂₂ - a₁₂ * a₂₁ ≠ 0 → P_vel u₀ v₀ →
      P_vel (Polynomial.C a₁₁ * u₀ + Polynomial.C a₁₂ * v₀)
        (Polynomial.C a₂₁ * u₀ + Polynomial.C a₂₂ * v₀))
    (hΨ_excl : ∀ {p' q' u' v' : Polynomial K}
      (hwr' : p'.derivative * q'.derivative.derivative ≠ q'.derivative * p'.derivative.derivative)
      (hpar' : p'.derivative * v' = q'.derivative * u') (hu' : u' ≠ 0),
      P_vel u' v' →
      ∀ (φ' : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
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
        have hX0_aut := cremonaOfPolyAut_algebraMap α_post (X 0)
        change am F₁ = φ (sweepFieldEmbedding hwr hpar hu (Ψ_aff (am (α_post (X 0)))))
        rw [← hX0_aut]; exact hF₁
      · simp only [Fin.mk_one, map_mul, MvPolynomial.aeval_X, Matrix.cons_val_one,
          Matrix.cons_val_zero, ih]
        congr 1
        have hX1_aut := cremonaOfPolyAut_algebraMap α_post (X 1)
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
  rcases haff with ⟨a₁₁, a₁₂, a₁₀, a₂₁, a₂₂, a₂₀, hdet, hα0, hα1⟩
  let p' : Polynomial K := Polynomial.C a₁₁ * p + Polynomial.C a₁₂ * q + Polynomial.C a₁₀
  let q' : Polynomial K := Polynomial.C a₂₁ * p + Polynomial.C a₂₂ * q + Polynomial.C a₂₀
  let u' : Polynomial K := Polynomial.C a₁₁ * u + Polynomial.C a₁₂ * v
  let v' : Polynomial K := Polynomial.C a₂₁ * u + Polynomial.C a₂₂ * v
  have hp'_d : p'.derivative = Polynomial.C a₁₁ * p.derivative + Polynomial.C a₁₂ * q.derivative := by
    dsimp [p']
    rw [Polynomial.derivative_add, Polynomial.derivative_add,
      Polynomial.derivative_C_mul, Polynomial.derivative_C_mul,
      Polynomial.derivative_C, add_zero]
  have hq'_d : q'.derivative = Polynomial.C a₂₁ * p.derivative + Polynomial.C a₂₂ * q.derivative := by
    dsimp [q']
    rw [Polynomial.derivative_add, Polynomial.derivative_add,
      Polynomial.derivative_C_mul, Polynomial.derivative_C_mul,
      Polynomial.derivative_C, add_zero]
  have hp'_dd : p'.derivative.derivative =
      Polynomial.C a₁₁ * p.derivative.derivative + Polynomial.C a₁₂ * q.derivative.derivative := by
    rw [hp'_d, Polynomial.derivative_add,
      Polynomial.derivative_C_mul, Polynomial.derivative_C_mul]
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
        Polynomial.C (a₁₁ * a₂₂ - a₁₂ * a₂₁) *
          (p.derivative * q.derivative.derivative - q.derivative * p.derivative.derivative) := by
      rw [hp'_dd, hq'_dd, hp'_d, hq'_d]
      simp only [Polynomial.C_sub, Polynomial.C_mul]; ring
    rw [hfac] at hdiff0
    rcases mul_eq_zero.mp hdiff0 with hC0 | hwr0
    · exact hdet (Polynomial.C_eq_zero.mp hC0)
    · exact hwr (sub_eq_zero.mp hwr0)
  have hpar' : p'.derivative * v' = q'.derivative * u' := by
    apply sub_eq_zero.mp
    have hfac : p'.derivative * v' - q'.derivative * u' =
        Polynomial.C (a₁₁ * a₂₂ - a₁₂ * a₂₁) * (p.derivative * v - q.derivative * u) := by
      dsimp [u', v']; rw [hp'_d, hq'_d]
      simp only [Polynomial.C_sub, Polynomial.C_mul]; ring
    rw [hfac, sub_eq_zero.mpr hpar, mul_zero]
  have hu' : u' ≠ 0 := by
    intro hu'0
    have hmul_p : (Polynomial.C a₁₁ * p.derivative + Polynomial.C a₁₂ * q.derivative) * u = 0 := by
      have : (Polynomial.C a₁₁ * p.derivative + Polynomial.C a₁₂ * q.derivative) * u =
          p.derivative * u' - Polynomial.C a₁₂ * (p.derivative * v - q.derivative * u) := by
        dsimp [u']; ring
      rw [this, hu'0, sub_eq_zero.mpr hpar, mul_zero, mul_zero, sub_zero]
    have hlin1 : Polynomial.C a₁₁ * p.derivative + Polynomial.C a₁₂ * q.derivative = 0 :=
      (mul_eq_zero.mp hmul_p).resolve_right hu
    have hlin2 : Polynomial.C a₁₁ * p.derivative.derivative +
        Polynomial.C a₁₂ * q.derivative.derivative = 0 := by
      have := congrArg Polynomial.derivative hlin1
      simpa only [Polynomial.derivative_add, Polynomial.derivative_C_mul,
        Polynomial.derivative_zero] using this
    have hW_ne : p.derivative * q.derivative.derivative -
        q.derivative * p.derivative.derivative ≠ 0 := sub_ne_zero.mpr hwr
    have ha₁₁_0 : a₁₁ = 0 := by
      have h1 : Polynomial.C a₁₁ *
          (p.derivative * q.derivative.derivative - q.derivative * p.derivative.derivative) = 0 := by
        have : Polynomial.C a₁₁ *
            (p.derivative * q.derivative.derivative - q.derivative * p.derivative.derivative) =
          (Polynomial.C a₁₁ * p.derivative + Polynomial.C a₁₂ * q.derivative) *
            q.derivative.derivative -
          (Polynomial.C a₁₁ * p.derivative.derivative +
            Polynomial.C a₁₂ * q.derivative.derivative) * q.derivative := by ring
        rw [this, hlin1, hlin2, zero_mul, zero_mul, sub_zero]
      exact Polynomial.C_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hW_ne)
    have ha₁₂_0 : a₁₂ = 0 := by
      have h2 : Polynomial.C a₁₂ *
          (p.derivative * q.derivative.derivative - q.derivative * p.derivative.derivative) = 0 := by
        have : Polynomial.C a₁₂ *
            (p.derivative * q.derivative.derivative - q.derivative * p.derivative.derivative) =
          p.derivative *
            (Polynomial.C a₁₁ * p.derivative.derivative +
              Polynomial.C a₁₂ * q.derivative.derivative) -
          p.derivative.derivative *
            (Polynomial.C a₁₁ * p.derivative + Polynomial.C a₁₂ * q.derivative) := by ring
        rw [this, hlin1, hlin2, mul_zero, mul_zero, sub_zero]
      exact Polynomial.C_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right hW_ne)
    apply hdet; rw [ha₁₁_0, ha₁₂_0]; ring
  have hP' : P_vel u' v' := hP_vel a₁₁ a₁₂ a₂₁ a₂₂ hdet hP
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
            MvPolynomial.aeval_C, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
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

/-- **General Post-Automorphism Transfer (`Aut(𝔸²_K) ∘ Ψ`) at Fixed Sweep Parameters**:
If `(p, q, u, v)` and `Ψ ∈ Cr₂(K)` never produce a planar Keller pair across any `φ ∈ Cr₂(K)`,
then `(cremonaOfPolyAut α_post).trans Ψ` never produces a planar Keller pair for any
`α_post ∈ Aut(𝔸²_K)` and `φ ∈ Cr₂(K)`. -/
theorem not_isPlanarKellerPair_of_postAut_conjugate
    {K : Type*} [Field K] [CharZero K]
    {p q u v : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0)
    (Ψ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    (hΨ_excl : ∀ (φ' : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K]
        FractionRing (MvPolynomial (Fin 2) K)) {G₁ G₂ : MvPolynomial (Fin 2) K},
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) G₁ =
        φ' (sweepFieldEmbedding hwr hpar hu
          (Ψ (algebraMap (MvPolynomial (Fin 2) K)
            (FractionRing (MvPolynomial (Fin 2) K)) (X 0)))) →
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) G₂ =
        φ' (sweepFieldEmbedding hwr hpar hu
          (Ψ (algebraMap (MvPolynomial (Fin 2) K)
            (FractionRing (MvPolynomial (Fin 2) K)) (X 1)))) →
      ¬ IsPlanarKellerPair G₁ G₂)
    (φ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    (α_post : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K)
    {F₁ F₂ : MvPolynomial (Fin 2) K}
    (hF₁ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₁ =
      φ (sweepFieldEmbedding hwr hpar hu
        (((cremonaOfPolyAut α_post).trans Ψ)
          (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)))))
    (hF₂ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₂ =
      φ (sweepFieldEmbedding hwr hpar hu
        (((cremonaOfPolyAut α_post).trans Ψ)
          (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1))))) :
    ¬ IsPlanarKellerPair F₁ F₂ := by
  intro hK
  let am := algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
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
        φ (sweepFieldEmbedding hwr hpar hu (Ψ (am (α_post P)))) := by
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
        have hX0_aut := cremonaOfPolyAut_algebraMap α_post (X 0)
        change am F₁ = φ (sweepFieldEmbedding hwr hpar hu (Ψ (am (α_post (X 0)))))
        rw [← hX0_aut]; exact hF₁
      · simp only [Fin.mk_one, map_mul, MvPolynomial.aeval_X, Matrix.cons_val_one,
          Matrix.cons_val_zero, ih]
        congr 1
        have hX1_aut := cremonaOfPolyAut_algebraMap α_post (X 1)
        change am F₂ = φ (sweepFieldEmbedding hwr hpar hu (Ψ (am (α_post (X 1)))))
        rw [← hX1_aut]; exact hF₂
  have hG₁ : am G₁ = φ (sweepFieldEmbedding hwr hpar hu (Ψ (am (X 0)))) := by
    dsimp [G₁, A₀]; rw [haev_am, AlgEquiv.apply_symm_apply]
  have hG₂ : am G₂ = φ (sweepFieldEmbedding hwr hpar hu (Ψ (am (X 1)))) := by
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
  exact hΨ_excl φ hG₁ hG₂ hKG

/-- **Full-`Aff₂(K)` Double-Coset Exclusion (`Aut(𝔸²_K) ∘ Ψ_m ∘ Aff₂(K)`) Across All
Multiplicities `m ≥ 1` (`m ≤ 2 ∨ HasLinearPrimitiveVelocity u v`)**:
Excludes **100% of `φ ∈ Cr₂(K)`** against the **entire** double coset
`Aut(𝔸²_K) ∘ Ψ_m ∘ Aff₂(K)` (allowing completely arbitrary oblique affine pencil directions
`a₁₁ U + a₁₂ V + a₁₀` before `Ψ_m` and arbitrary `Aut(𝔸²_K)` after `Ψ_m`) across **all `m ≥ 1`**
whenever `m ≤ 2 ∨ HasLinearPrimitiveVelocity u v`. -/
theorem not_isPlanarKellerPair_of_arbitrary_preCremona_allMultiplicityProjectiveFiberFullAff
    {K : Type*} [Field K] [CharZero K]
    {p q u v : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0)
    (m : ℕ) (hm : 1 ≤ m) (hcond : m ≤ 2 ∨ HasLinearPrimitiveVelocity u v)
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
    ¬ IsPlanarKellerPair F₁ F₂ := by
  refine not_isPlanarKellerPair_of_postAut_preAff_predicate_conjugate
    (laurentMonomialCremona K (-1) 0 (-(m : ℤ)) 1 (Or.inr (by ring)))
    (fun u₀ v₀ => m ≤ 2 ∨ HasLinearPrimitiveVelocity u₀ v₀)
    (fun a₁₁ a₁₂ a₂₁ a₂₂ _ hP =>
      hP.elim Or.inl (fun hlin => Or.inr (hasLinearPrimitiveVelocity_of_linearComb hlin a₁₁ a₁₂ a₂₁ a₂₂)))
    (fun {_ _ _ _} hwr' hpar' hu' hP' φ' {_ _} h1 h2 =>
      not_isPlanarKellerPair_of_arbitrary_preCremona_allMultiplicityProjectiveFiber_bidirectional
        hwr' hpar' hu' m hm (hP'.elim Or.inl (fun hlin => Or.inr (Or.inr (Or.inr hlin)))) φ' h1 h2)
    hwr hpar hu hcond φ α_post α_aff haff hF₁ hF₂

/-- **Speyer's Canonical Planar Tangent Sweep Exclusion Under Full `Aut(𝔸²_K) ∘ Ψ_m ∘ Aff₂(K)`
Across All Multiplicities `m ≥ 1` for All Consecutive Monomial Curves `(w^r, w^(r+1))` and
`(w^(r+1), w^r)` (`r ≥ 1`, Including the Semicubical Parabola `(w^2, w^3)` and `(w^3, w^2)`)**. -/
theorem speyer_consecutive_monomial_arbitrary_preCremona_allMultiplicityFullAff_exclusion
    {K : Type*} [Field K] [CharZero K]
    {p q : Polynomial K} (r : ℕ) (hr : 1 ≤ r)
    (hpq : (p = Polynomial.X ^ r ∧ q = Polynomial.X ^ (r + 1)) ∨
           (p = Polynomial.X ^ (r + 1) ∧ q = Polynomial.X ^ r))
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
    ¬ IsPlanarKellerPair F₁ F₂ := by
  have hd_ne : (Polynomial.X : Polynomial K) ^ (r - 1) ≠ 0 :=
    pow_ne_zero _ Polynomial.X_ne_zero
  have hpow_r : (Polynomial.X : Polynomial K) ^ r =
      Polynomial.X ^ (r - 1) * Polynomial.X := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_add, pow_one]
  have hlin : HasLinearPrimitiveVelocity p.derivative q.derivative := by
    rcases hpq with ⟨hp_eq, hq_eq⟩ | ⟨hp_eq, hq_eq⟩
    · refine ⟨Polynomial.X ^ (r - 1), Polynomial.C (r : K),
        Polynomial.C ((r + 1 : ℕ) : K) * Polynomial.X, hd_ne, ?_, ?_, ?_, ?_⟩
      · rw [hp_eq, Polynomial.derivative_X_pow]; ring
      · rw [hq_eq, Polynomial.derivative_X_pow, Nat.add_sub_cancel, hpow_r]; ring
      · exact (Polynomial.natDegree_C _).trans_le (by omega)
      · exact le_trans (Polynomial.natDegree_C_mul_le _ _)
          (by rw [Polynomial.natDegree_X])
    · refine ⟨Polynomial.X ^ (r - 1), Polynomial.C ((r + 1 : ℕ) : K) * Polynomial.X,
        Polynomial.C (r : K), hd_ne, ?_, ?_, ?_, ?_⟩
      · rw [hp_eq, Polynomial.derivative_X_pow, Nat.add_sub_cancel, hpow_r]; ring
      · rw [hq_eq, Polynomial.derivative_X_pow]; ring
      · exact le_trans (Polynomial.natDegree_C_mul_le _ _)
          (by rw [Polynomial.natDegree_X])
      · exact (Polynomial.natDegree_C _).trans_le (by omega)
  exact not_isPlanarKellerPair_of_arbitrary_preCremona_allMultiplicityProjectiveFiberFullAff
    hwr (mul_comm p.derivative q.derivative) hp' m hm (Or.inr hlin) φ α_post α_aff haff hF₁ hF₂

/-- **Bidirectional Monomial Curve Exclusion (`(w^r, w^s)` for ALL `1 ≤ r`, `1 ≤ s`, `r ≠ s` in
Either Coordinate Order) Against Arbitrary `φ ∈ Cr₂(K)` and `Aut(𝔸²_K) ∘ Ψ_m` (`m ≥ 1`)**. -/
theorem speyer_any_monomial_arbitrary_preCremona_allMultiplicityBidirectional_exclusion
    {K : Type*} [Field K] [CharZero K]
    {p q : Polynomial K} (r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s) (hrs : r ≠ s)
    (hp_eq : p = Polynomial.X ^ r) (hq_eq : q = Polynomial.X ^ s)
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hp' : p.derivative ≠ 0)
    (m : ℕ) (hm : 1 ≤ m)
    (φ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    (α_post : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K)
    {F₁ F₂ : MvPolynomial (Fin 2) K}
    (hF₁ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₁ =
      φ (sweepFieldEmbedding hwr (mul_comm p.derivative q.derivative) hp'
        (((cremonaOfPolyAut α_post).trans
          (laurentMonomialCremona K (-1) 0 (-(m : ℤ)) 1 (Or.inr (by norm_num))))
          (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)))))
    (hF₂ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₂ =
      φ (sweepFieldEmbedding hwr (mul_comm p.derivative q.derivative) hp'
        (((cremonaOfPolyAut α_post).trans
          (laurentMonomialCremona K (-1) 0 (-(m : ℤ)) 1 (Or.inr (by norm_num))))
          (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1))))) :
    ¬ IsPlanarKellerPair F₁ F₂ := by
  have hdvd : p.derivative ∣ q.derivative ∨ q.derivative ∣ p.derivative := by
    rcases lt_or_gt_of_ne hrs with hlt | hgt
    · left
      have hr_ne : (r : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [hp_eq, hq_eq, Polynomial.derivative_X_pow, Polynomial.derivative_X_pow,
        show s - 1 = (r - 1) + (s - r) by omega, pow_add]
      refine ⟨Polynomial.C ((r : K)⁻¹ * (s : K)) * Polynomial.X ^ (s - r), ?_⟩
      have hc : Polynomial.C (r : K) * Polynomial.C ((r : K)⁻¹ * (s : K)) =
          Polynomial.C (s : K) := by
        rw [← Polynomial.C_mul, ← mul_assoc, mul_inv_cancel₀ hr_ne, one_mul]
      calc Polynomial.C (s : K) * (Polynomial.X ^ (r - 1) * Polynomial.X ^ (s - r))
          = (Polynomial.C (r : K) * Polynomial.C ((r : K)⁻¹ * (s : K))) *
              (Polynomial.X ^ (r - 1) * Polynomial.X ^ (s - r)) := by rw [hc]
        _ = Polynomial.C (r : K) * Polynomial.X ^ (r - 1) *
              (Polynomial.C ((r : K)⁻¹ * (s : K)) * Polynomial.X ^ (s - r)) := by ring
    · right
      have hs_ne : (s : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [hp_eq, hq_eq, Polynomial.derivative_X_pow, Polynomial.derivative_X_pow,
        show r - 1 = (s - 1) + (r - s) by omega, pow_add]
      refine ⟨Polynomial.C ((s : K)⁻¹ * (r : K)) * Polynomial.X ^ (r - s), ?_⟩
      have hc : Polynomial.C (s : K) * Polynomial.C ((s : K)⁻¹ * (r : K)) =
          Polynomial.C (r : K) := by
        rw [← Polynomial.C_mul, ← mul_assoc, mul_inv_cancel₀ hs_ne, one_mul]
      calc Polynomial.C (r : K) * (Polynomial.X ^ (s - 1) * Polynomial.X ^ (r - s))
          = (Polynomial.C (s : K) * Polynomial.C ((s : K)⁻¹ * (r : K))) *
              (Polynomial.X ^ (s - 1) * Polynomial.X ^ (r - s)) := by rw [hc]
        _ = Polynomial.C (s : K) * Polynomial.X ^ (s - 1) *
              (Polynomial.C ((s : K)⁻¹ * (r : K)) * Polynomial.X ^ (r - s)) := by ring
  refine not_isPlanarKellerPair_of_postAut_conjugate hwr (mul_comm p.derivative q.derivative) hp'
    (laurentMonomialCremona K (-1) 0 (-(m : ℤ)) 1 (Or.inr (by norm_num)))
    (fun φ' {_ _} h1 h2 =>
      not_isPlanarKellerPair_of_arbitrary_preCremona_allMultiplicityProjectiveFiber_bidirectional
        hwr (mul_comm p.derivative q.derivative) hp' m hm
        (hdvd.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr (Or.inl h)))) φ' h1 h2)
    φ α_post hF₁ hF₂

/-- **Bidirectional Polynomial Graph Exclusion (`deg p ≤ 1 ∨ deg q ≤ 1` in Either Coordinate
Order) Against Arbitrary `φ ∈ Cr₂(K)` and `Aut(𝔸²_K) ∘ Ψ_m` (`m ≥ 1`)**. -/
theorem speyer_any_graph_arbitrary_preCremona_allMultiplicityBidirectional_exclusion
    {K : Type*} [Field K] [CharZero K]
    {p q : Polynomial K} (hdeg : p.natDegree ≤ 1 ∨ q.natDegree ≤ 1)
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hp' : p.derivative ≠ 0)
    (m : ℕ) (hm : 1 ≤ m)
    (φ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    (α_post : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K)
    {F₁ F₂ : MvPolynomial (Fin 2) K}
    (hF₁ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₁ =
      φ (sweepFieldEmbedding hwr (mul_comm p.derivative q.derivative) hp'
        (((cremonaOfPolyAut α_post).trans
          (laurentMonomialCremona K (-1) 0 (-(m : ℤ)) 1 (Or.inr (by norm_num))))
          (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)))))
    (hF₂ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₂ =
      φ (sweepFieldEmbedding hwr (mul_comm p.derivative q.derivative) hp'
        (((cremonaOfPolyAut α_post).trans
          (laurentMonomialCremona K (-1) 0 (-(m : ℤ)) 1 (Or.inr (by norm_num))))
          (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1))))) :
    ¬ IsPlanarKellerPair F₁ F₂ := by
  have hdvd : p.derivative ∣ q.derivative ∨ q.derivative ∣ p.derivative := by
    rcases hdeg with hp_deg | hq_deg
    · left
      have hp'_deg0 : p.derivative.natDegree = 0 := by
        have hle := Polynomial.natDegree_derivative_le p; omega
      have hp'_C : p.derivative = Polynomial.C (p.derivative.coeff 0) :=
        Polynomial.eq_C_of_natDegree_eq_zero hp'_deg0
      have hc_ne : p.derivative.coeff 0 ≠ 0 := fun h0 => hp' (by rw [hp'_C, h0, map_zero])
      rw [hp'_C]
      refine ⟨Polynomial.C (p.derivative.coeff 0)⁻¹ * q.derivative, ?_⟩
      rw [← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hc_ne, map_one, one_mul]
    · right
      have hq' : q.derivative ≠ 0 := fun hq0 =>
        hwr (by rw [hq0, Polynomial.derivative_zero, mul_zero, zero_mul])
      have hq'_deg0 : q.derivative.natDegree = 0 := by
        have hle := Polynomial.natDegree_derivative_le q; omega
      have hq'_C : q.derivative = Polynomial.C (q.derivative.coeff 0) :=
        Polynomial.eq_C_of_natDegree_eq_zero hq'_deg0
      have hc_ne : q.derivative.coeff 0 ≠ 0 := fun h0 => hq' (by rw [hq'_C, h0, map_zero])
      rw [hq'_C]
      refine ⟨Polynomial.C (q.derivative.coeff 0)⁻¹ * p.derivative, ?_⟩
      rw [← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hc_ne, map_one, one_mul]
  refine not_isPlanarKellerPair_of_postAut_conjugate hwr (mul_comm p.derivative q.derivative) hp'
    (laurentMonomialCremona K (-1) 0 (-(m : ℤ)) 1 (Or.inr (by norm_num)))
    (fun φ' {_ _} h1 h2 =>
      not_isPlanarKellerPair_of_arbitrary_preCremona_allMultiplicityProjectiveFiber_bidirectional
        hwr (mul_comm p.derivative q.derivative) hp' m hm
        (hdvd.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr (Or.inl h)))) φ' h1 h2)
    φ α_post hF₁ hF₂

end

end TruthMines.PlanarJacobianCremona
