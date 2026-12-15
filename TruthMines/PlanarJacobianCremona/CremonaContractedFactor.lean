import TruthMines.PlanarJacobianCremona.HigherDegreePostExclusion

/-!
# Universal Projective Contraction Theorem and Unit-`numJac` Exclusion for Arbitrary-Depth Plane Cremona Maps

This compact structural module establishes two depth-independent foundations for arbitrary
two-sided plane Cremona compositions `F = Ψ ∘ T ∘ Φ` (`Φ, Ψ ∈ Cr₂(K)`) around any non-collinear
planar curve tangent sweep `T(γ, w) = (p(w) + γ u(w), q(w) + γ v(w))` over any characteristic-zero
field `K`:

1. **Automatic Denominator Squarefreeness & Unconditional All-Depth Unit-`numJac` Exclusion**
   (`dvd_numJac_of_sq_dvd_denom`, `squarefree_denom_of_isUnit_numJac`,
    `twoSided_cremona_algClosed_transfer`,
    `not_isPlanarKellerPair_of_arbitrary_twoSided_cremona_isUnit_numJac`):
   In any commutative ring `R`, `h * h ∣ M` implies `h ∣ numJac M R₁ R₂` (with no coprimality
   hypothesis on `(M, R₁, R₂)`). Hence `IsUnit (numJac M R₁ R₂)` automatically forces
   `Squarefree M`. Together with canonical two-sided Cremona base-change transfer to
   `L = AlgebraicClosure K`, this eliminates **100% of arbitrary-depth post-Cremona maps
   `Ψ ∈ Cr₂(K)` whose inverse `(R₁ / M, R₂ / M)` has `IsUnit (numJac M R₁ R₂)`** against **100%
   of arbitrary-depth pre-Cremona maps `Φ ∈ Cr₂(K)`** — establishing the `deg(numJac) = 0` base
   case of blow-up induction without any `Squarefree M` assumption.

2. **Universal Projective Contraction Theorem
   (`cremona_projective_contraction_of_irreducible_dvd_numJac`)**:
   For **every** plane Cremona transformation `Ψ ∈ Cr₂(L)` of **arbitrary stage depth** over an
   algebraically closed characteristic-zero field `L`, with reduced inverse representation
   `Ψ⁻¹(u₁, u₂) = (R₁ / M, R₂ / M)` (`M ≠ 0`, no common irreducible factor dividing `M, R₁, R₂`),
   and **every** irreducible factor `f ∣ numJac M R₁ R₂`, the curve `{f = 0}` is contracted by
   `Ψ⁻¹` to a constant projective point `[c₀ : c₁ : c₂] ∈ ℙ²(L)`:
   `f ∣ C c₁ * M - C c₀ * R₁`, `f ∣ C c₂ * M - C c₀ * R₂`, and `f ∣ C c₂ * R₁ - C c₁ * R₂`.
-/

set_option autoImplicit false

namespace TruthMines.PlanarJacobianCremona

open MvPolynomial TruthMines.JacobianConjecture

noncomputable section

/-! ### 1. Automatic Squarefreeness of `M` when `IsUnit (numJac M R₁ R₂)` and Scaling Law -/

/-- Any repeated factor `h² ∣ M` divides `numJac M R₁ R₂` over an arbitrary commutative ring `R`,
with no coprimality requirement on `(M, R₁, R₂)`. -/
theorem dvd_numJac_of_sq_dvd_denom {R : Type*} [CommRing R]
    {M R₁ R₂ h : MvPolynomial (Fin 2) R} (hsq : h * h ∣ M) :
    h ∣ numJac M R₁ R₂ := by
  rcases hsq with ⟨M₀, rfl⟩
  refine ⟨h * M₀ * jacobianBracket R₁ R₂ -
      R₁ * ((pderiv 0 h * 2 * M₀ + h * pderiv 0 M₀) * pderiv 1 R₂ -
        (pderiv 1 h * 2 * M₀ + h * pderiv 1 M₀) * pderiv 0 R₂) -
      R₂ * (pderiv 0 R₁ * (pderiv 1 h * 2 * M₀ + h * pderiv 1 M₀) -
        pderiv 1 R₁ * (pderiv 0 h * 2 * M₀ + h * pderiv 0 M₀)), ?_⟩
  unfold numJac jacobianBracket
  simp only [Derivation.leibniz, smul_eq_mul]
  ring

/-- If `numJac M R₁ R₂` is a unit, then `M` is automatically `Squarefree`. -/
theorem squarefree_denom_of_isUnit_numJac {R : Type*} [CommRing R]
    {M R₁ R₂ : MvPolynomial (Fin 2) R} (hunit : IsUnit (numJac M R₁ R₂)) :
    Squarefree M :=
  fun _ hsq => isUnit_of_dvd_unit (dvd_numJac_of_sq_dvd_denom hsq) hunit

/-- Common-factor cubic scaling identity `numJac (g * M) (g * R₁) (g * R₂) = g³ * numJac M R₁ R₂`. -/
theorem numJac_mul_common {R : Type*} [CommRing R]
    (g M R₁ R₂ : MvPolynomial (Fin 2) R) :
    numJac (g * M) (g * R₁) (g * R₂) = g ^ 3 * numJac M R₁ R₂ := by
  unfold numJac jacobianBracket
  simp only [Derivation.leibniz, smul_eq_mul]
  ring

theorem pderiv_map_ringHom {K L : Type*} [CommRing K] [CommRing L] (iKL : K →+* L)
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

theorem jacobianBracket_map_ringHom {K L : Type*} [CommRing K] [CommRing L] (iKL : K →+* L)
    (P Q : MvPolynomial (Fin 2) K) :
    jacobianBracket (MvPolynomial.map iKL P) (MvPolynomial.map iKL Q) =
      MvPolynomial.map iKL (jacobianBracket P Q) := by
  unfold jacobianBracket
  rw [pderiv_map_ringHom, pderiv_map_ringHom, pderiv_map_ringHom, pderiv_map_ringHom,
    map_sub, map_mul, map_mul]

theorem numJac_map_ringHom {K L : Type*} [CommRing K] [CommRing L] (iKL : K →+* L)
    (M R₁ R₂ : MvPolynomial (Fin 2) K) :
    numJac (MvPolynomial.map iKL M) (MvPolynomial.map iKL R₁) (MvPolynomial.map iKL R₂) =
      MvPolynomial.map iKL (numJac M R₁ R₂) := by
  unfold numJac
  rw [jacobianBracket_map_ringHom, jacobianBracket_map_ringHom, jacobianBracket_map_ringHom]
  simp only [map_sub, map_mul]

theorem map_aeval_X_poly_ringHom {K L : Type*} [CommRing K] [CommRing L] (iKL : K →+* L)
    (j : Fin 2) (f : Polynomial K) :
    MvPolynomial.map iKL (Polynomial.aeval (X j : MvPolynomial (Fin 2) K) f) =
      Polynomial.aeval (X j : MvPolynomial (Fin 2) L) (f.map iKL) := by
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ =>
    rw [map_add, map_add, ih₁, ih₂, Polynomial.map_add, map_add]
  | monomial n c =>
    rw [Polynomial.aeval_monomial, Polynomial.map_monomial, Polynomial.aeval_monomial]
    simp [MvPolynomial.algebraMap_eq]

/-! ### 2. Universal Two-Sided Cremona Base-Change & Primitive-Velocity Transfer -/

/-- **Universal Two-Sided Cremona Base-Change & Primitive-Velocity Transfer**:
lifts any two-sided Cremona tangent-sweep Keller candidate `F = Ψ ∘ T ∘ Φ` over `[Field K]
[CharZero K]` simultaneously to `L = AlgebraicClosure K` with primitive Bézout velocity
`au * u₀ + bv * v₀ = 1` and `ΨL = baseChangeCremona (algebraMap K L) Ψ`. -/
theorem twoSided_cremona_algClosed_transfer
    {K : Type*} [Field K] [CharZero K]
    {p q u v : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0)
    (φ Ψ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    {F₁ F₂ : MvPolynomial (Fin 2) K}
    (hF₁ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₁ =
      φ (sweepFieldEmbedding hwr hpar hu
        (Ψ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)))))
    (hF₂ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₂ =
      φ (sweepFieldEmbedding hwr hpar hu
        (Ψ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1)))))
    (hK : IsPlanarKellerPair F₁ F₂) :
    let iKL := algebraMap K (AlgebraicClosure K)
    let amL := algebraMap (MvPolynomial (Fin 2) (AlgebraicClosure K))
      (FractionRing (MvPolynomial (Fin 2) (AlgebraicClosure K)))
    let pL := p.map iKL
    let qL := q.map iKL
    let ΨL := baseChangeCremona iKL Ψ
    ∃ (hwrL : pL.derivative * qL.derivative.derivative ≠ qL.derivative * pL.derivative.derivative)
      (u₀ v₀ au bv : Polynomial (AlgebraicClosure K))
      (hpar₀ : pL.derivative * v₀ = qL.derivative * u₀)
      (hu₀ : u₀ ≠ 0)
      (_ : au * u₀ + bv * v₀ = 1)
      (φL' : FractionRing (MvPolynomial (Fin 2) (AlgebraicClosure K)) ≃ₐ[AlgebraicClosure K]
        FractionRing (MvPolynomial (Fin 2) (AlgebraicClosure K))),
      amL (MvPolynomial.map iKL F₁) = φL' (sweepFieldEmbedding hwrL hpar₀ hu₀ (ΨL (amL (X 0)))) ∧
      amL (MvPolynomial.map iKL F₂) = φL' (sweepFieldEmbedding hwrL hpar₀ hu₀ (ΨL (amL (X 1)))) ∧
      IsPlanarKellerPair (MvPolynomial.map iKL F₁) (MvPolynomial.map iKL F₂) := by
  intro iKL amL pL qL ΨL
  let L := AlgebraicClosure K
  let amK := algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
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
      · intro c
        change sweepFieldEmbedding hwrL hparL huL (baseChangeFracHom iKL (amK (MvPolynomial.C c))) =
          baseChangeFracHom iKL (sweepFieldEmbedding hwr hpar hu (amK (MvPolynomial.C c)))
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
            map_add, map_mul, MvPolynomial.map_X, map_aeval_X_poly_ringHom]; rfl
        · simp only [MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero, sweepT₂,
            map_add, map_mul, MvPolynomial.map_X, map_aeval_X_poly_ringHom]; rfl
    exact fun z => congrArg (fun ψ => ψ z) heq
  have hΨ_bc : ∀ j : Fin 2, baseChangeFracHom iKL (Ψ (amK (X j))) = ΨL (amL (X j)) := by
    intro j
    rw [← baseChangeCremona_fracHom iKL Ψ (amK (X j)), baseChangeFracHom_algebraMap,
      MvPolynomial.map_X]
  obtain ⟨dL, u₀, v₀, au, bv, hdL, hu₀, huL_eq, hvL_eq, hpar₀, hbez⟩ :=
    exists_primitive_velocity hparL huL
  let φL' := (velocityScalingCremona dL hdL).trans φL
  have hFL : ∀ (j : Fin 2) (F : MvPolynomial (Fin 2) K),
      amK F = φ (sweepFieldEmbedding hwr hpar hu (Ψ (amK (X j)))) →
      amL (MvPolynomial.map iKL F) = φL' (sweepFieldEmbedding hwrL hpar₀ hu₀ (ΨL (amL (X j)))) := by
    intro j F hF
    change amL (MvPolynomial.map iKL F) =
      φL (velocityScalingCremona dL hdL (sweepFieldEmbedding hwrL hpar₀ hu₀ (ΨL (amL (X j)))))
    rw [← sweepFieldEmbedding_eq_velocityScalingCremona_comp hwrL hparL huL hdL hu₀
        huL_eq hvL_eq hpar₀,
      ← hΨ_bc j, hsweep_comm,
      show φL (baseChangeFracHom iKL _) = baseChangeFracHom iKL (φ _) from
        baseChangeCremona_fracHom iKL φ _,
      ← hF, baseChangeFracHom_algebraMap]
  have hKL : IsPlanarKellerPair (MvPolynomial.map iKL F₁) (MvPolynomial.map iKL F₂) := by
    rcases hK with ⟨uK, huK⟩
    refine ⟨Units.map iKL.toMonoidHom uK, ?_⟩
    rw [jacobianBracket_map_ringHom, huK, MvPolynomial.map_C]
    rfl
  exact ⟨hwrL, u₀, v₀, au, bv, hpar₀, hu₀, hbez, φL', hFL 0 F₁ hF₁, hFL 1 F₂ hF₂, hKL⟩

/-- **Unconditional All-Depth Exclusion of Unit-`numJac` Post-Cremona Transformations**
(`deg(numJac) = 0` blow-up induction base case over arbitrary characteristic-zero fields `K`,
with **no** `Squarefree M` or coprimality assumption):
if `Ψ ∈ Cr₂(K)` satisfies `Ψ⁻¹(u₁, u₂) = (R₁ / M, R₂ / M)` with `IsUnit (numJac M R₁ R₂)`, then
for **100% of arbitrary-depth pre-Cremona maps `Φ ∈ Cr₂(K)`** and **100% of non-collinear curve
sweeps**, `F = Ψ ∘ T ∘ Φ` is **never** a planar Keller pair. -/
theorem not_isPlanarKellerPair_of_arbitrary_twoSided_cremona_isUnit_numJac
    {K : Type*} [Field K] [CharZero K]
    {p q u v : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0)
    (φ Ψ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    {M R₁ R₂ F₁ F₂ : MvPolynomial (Fin 2) K}
    (hJ_unit : IsUnit (numJac M R₁ R₂))
    (hΨ_inv0 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
        (X 0)) =
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) R₁ /
        algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) M)
    (hΨ_inv1 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
        (X 1)) =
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
  let iKL := algebraMap K (AlgebraicClosure K)
  let amK := algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
  let amL := algebraMap (MvPolynomial (Fin 2) (AlgebraicClosure K))
    (FractionRing (MvPolynomial (Fin 2) (AlgebraicClosure K)))
  obtain ⟨hwrL, u₀, v₀, _, _, hpar₀, hu₀, _, φL', hFL₁, hFL₂, hKL⟩ :=
    twoSided_cremona_algClosed_transfer hwr hpar hu φ Ψ hF₁ hF₂ hK
  let ΨL := baseChangeCremona iKL Ψ
  let ML := MvPolynomial.map iKL M
  let R₁L := MvPolynomial.map iKL R₁
  let R₂L := MvPolynomial.map iKL R₂
  have hJL_unit : IsUnit (numJac ML R₁L R₂L) := by
    rw [numJac_map_ringHom]
    exact hJ_unit.map (MvPolynomial.map iKL).toMonoidHom
  have hsqML : Squarefree ML := squarefree_denom_of_isUnit_numJac hJL_unit
  have hΨL_inv : ∀ (j : Fin 2) (R : MvPolynomial (Fin 2) K),
      Ψ.symm (amK (X j)) = amK R / amK M →
      ΨL.symm (amL (X j)) = amL (MvPolynomial.map iKL R) / amL ML := by
    intro j R hinv
    have h1 : amL (X j) = baseChangeFracHom iKL (amK (X j)) := by
      rw [baseChangeFracHom_algebraMap, MvPolynomial.map_X]
    rw [h1, baseChangeCremona_symm_fracHom, hinv, map_div₀,
      baseChangeFracHom_algebraMap, baseChangeFracHom_algebraMap]
  exact not_isPlanarKellerPair_of_squarefree_denom_isUnit_numJac_algClosed
    hwrL hpar₀ hu₀ φL' ΨL hsqML hJL_unit
    (hΨL_inv 0 R₁ hΨ_inv0) (hΨL_inv 1 R₂ hΨ_inv1) hFL₁ hFL₂ hKL


/-! ### 3. Universal Projective Contraction Theorem for Arbitrary-Depth Plane Cremona Maps -/

/-- If an irreducible `f ∈ L[u₁, u₂]` over an algebraically closed field `L` does not divide `M`
and divides `bivHomog g.natDegree g M R` for `g ≠ 0`, then `f ∣ R - C α * M` for some `α : L`. -/
theorem exists_const_ratio_of_dvd_bivHomog_algClosed
    {L : Type*} [Field L] [IsAlgClosed L]
    {f M R : MvPolynomial (Fin 2) L} (hf_irr : Irreducible f) (hfM : ¬ f ∣ M)
    {g : Polynomial L} (hg : g ≠ 0) (hdvd : f ∣ bivHomog g.natDegree g M R) :
    ∃ α : L, f ∣ R - MvPolynomial.C α * M := by
  have hM : M ≠ 0 := fun h0 => hfM (h0 ▸ dvd_zero f)
  obtain ⟨S, hS_len, hg_eq⟩ := exists_list_linear_factors_algClosed g hg
  have hbh : bivHomog g.natDegree g M R =
      MvPolynomial.C g.leadingCoeff * M ^ (g.natDegree - S.length) *
        (S.map (fun α => R - MvPolynomial.C α * M)).prod := by
    nth_rw 2 [hg_eq]
    exact bivHomog_linear_factors_prod g.natDegree g.leadingCoeff S (by omega) hM R
  rw [hbh, hS_len, Nat.sub_self, pow_zero, mul_one] at hdvd
  have hlc_ne : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg
  have hC_unit : IsUnit (MvPolynomial.C g.leadingCoeff : MvPolynomial (Fin 2) L) :=
    (isUnit_iff_ne_zero.mpr hlc_ne).map MvPolynomial.C
  have hdvd_prod : f ∣ (S.map (fun α => R - MvPolynomial.C α * M)).prod := by
    rcases hf_irr.prime.dvd_or_dvd hdvd with hC | hp
    · exact absurd (isUnit_of_dvd_unit hC hC_unit) hf_irr.not_isUnit
    · exact hp
  have hlist : ∀ T : List L, f ∣ (T.map (fun α => R - MvPolynomial.C α * M)).prod →
      ∃ α : L, f ∣ R - MvPolynomial.C α * M := by
    intro T hT
    induction T with
    | nil =>
      rw [List.map_nil, List.prod_nil] at hT
      exact absurd (isUnit_of_dvd_one hT) hf_irr.not_isUnit
    | cons α S' ih =>
      rw [List.map_cons, List.prod_cons] at hT
      rcases hf_irr.prime.dvd_or_dvd hT with hhead | htail
      · exact ⟨α, hhead⟩
      · exact ih htail
  exact hlist S hdvd_prod

private theorem exists_const_ratio_coord_of_eliminant_pullback
    {L : Type*} [Field L] [IsAlgClosed L]
    {f M R₁ R₂ a b Na Nb : MvPolynomial (Fin 2) L} {ka kb : ℕ}
    (hf_irr : Irreducible f) (hfM : ¬ f ∣ M)
    (ha_ev : MvPolynomial.aeval
      ![algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) R₁ /
          algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) M,
        algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) R₂ /
          algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) M] a =
      algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) Na /
        (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) M) ^ ka)
    (hb_ev : MvPolynomial.aeval
      ![algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) R₁ /
          algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) M,
        algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) R₂ /
          algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) M] b =
      algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) Nb /
        (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) M) ^ kb)
    (hfNa : f ∣ Na) (hfNb : f ∣ Nb)
    (idx : Fin 2) {A B : MvPolynomial (Fin 2) L} {g : Polynomial L} (hg : g ≠ 0)
    (helim : A * a + B * b = Polynomial.aeval (X idx) g) :
    ∃ α : L, f ∣ (![R₁, R₂] idx) - MvPolynomial.C α * M := by
  let am := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 2) L)
    (FractionRing (MvPolynomial (Fin 2) L))
  have hM : M ≠ 0 := fun h0 => hfM (h0 ▸ dvd_zero f)
  have hMF : am M ≠ 0 := fun h0 => hM (hinj (h0.trans (map_zero am).symm))
  let ev : MvPolynomial (Fin 2) L →ₐ[L] FractionRing (MvPolynomial (Fin 2) L) :=
    MvPolynomial.aeval ![am R₁ / am M, am R₂ / am M]
  obtain ⟨kA, NA, hA_ev, _⟩ := exists_cleared_pderiv_aeval_div hM A
  obtain ⟨kB, NB, hB_ev, _⟩ := exists_cleared_pderiv_aeval_div hM B
  have hev_elim := congrArg ev helim
  have hev_rhs : ev (Polynomial.aeval (X idx) g) =
      Polynomial.aeval (am (![R₁, R₂] idx) / am M) g := by
    dsimp only [ev]
    rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
    rcases Fin.exists_fin_two.mp ⟨idx, rfl⟩ with rfl | rfl <;> simp
  rw [map_add, map_mul, map_mul, hA_ev, ha_ev, hB_ev, hb_ev, hev_rhs] at hev_elim
  have hbh := bivHomog_frac_eval g.natDegree g le_rfl hM (![R₁, R₂] idx)
  dsimp only at hbh
  have hclear : am (M ^ (kA + ka + kB + kb) * bivHomog g.natDegree g M (![R₁, R₂] idx)) =
      am (M ^ g.natDegree * (M ^ (kB + kb) * NA * Na + M ^ (kA + ka) * NB * Nb)) := by
    rw [map_mul, map_pow, hbh, ← hev_elim]
    have hM_kA : (am M) ^ kA ≠ 0 := pow_ne_zero kA hMF
    have hM_ka : (am M) ^ ka ≠ 0 := pow_ne_zero ka hMF
    have hM_kB : (am M) ^ kB ≠ 0 := pow_ne_zero kB hMF
    have hM_kb : (am M) ^ kb ≠ 0 := pow_ne_zero kb hMF
    simp only [map_mul, map_add, map_pow]
    dsimp only [am] at hM_kA hM_ka hM_kB hM_kb ⊢
    field_simp
    ring
  have hpoly := hinj hclear
  have hdvd_rhs : f ∣ M ^ g.natDegree * (M ^ (kB + kb) * NA * Na + M ^ (kA + ka) * NB * Nb) :=
    dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_right hfNa _) (dvd_mul_of_dvd_right hfNb _)) _
  rw [← hpoly] at hdvd_rhs
  have hdvd_bh : f ∣ bivHomog g.natDegree g M (![R₁, R₂] idx) :=
    (hf_irr.prime.dvd_or_dvd hdvd_rhs).resolve_left
      (fun hpow => hfM (hf_irr.prime.dvd_of_dvd_pow hpow))
  exact exists_const_ratio_of_dvd_bivHomog_algClosed hf_irr hfM hg hdvd_bh

/-- **Finite Affine Contraction Lemma**:
for any plane Cremona transformation `Ψ ∈ Cr₂(L)` over an algebraically closed field `L` with
`Ψ⁻¹(u₁, u₂) = (R₁ / M, R₂ / M)`, every irreducible factor `f ∣ numJac M R₁ R₂` with `¬ f ∣ M`
is contracted by `Ψ⁻¹` to a finite point `(α₁, α₂) ∈ 𝔸²(L)`:
`f ∣ R₁ - C α₁ * M` and `f ∣ R₂ - C α₂ * M`. -/
theorem cremona_finite_contraction_of_irreducible_dvd_numJac
    {L : Type*} [Field L] [IsAlgClosed L]
    (Ψ : FractionRing (MvPolynomial (Fin 2) L) ≃ₐ[L] FractionRing (MvPolynomial (Fin 2) L))
    {M R₁ R₂ f : MvPolynomial (Fin 2) L}
    (hf_irr : Irreducible f) (hfJ : f ∣ numJac M R₁ R₂) (hfM : ¬ f ∣ M)
    (hΨ0 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
        (X 0)) =
      algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) R₁ /
        algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) M)
    (hΨ1 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
        (X 1)) =
      algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) R₂ /
        algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) M) :
    ∃ α₁ α₂ : L, f ∣ R₁ - MvPolynomial.C α₁ * M ∧ f ∣ R₂ - MvPolynomial.C α₂ * M := by
  let am := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 2) L)
    (FractionRing (MvPolynomial (Fin 2) L))
  have hM : M ≠ 0 := fun h0 => hfM (h0 ▸ dvd_zero f)
  have hMF : am M ≠ 0 := fun h0 => hM (hinj (h0.trans (map_zero am).symm))
  let ev : MvPolynomial (Fin 2) L →ₐ[L] FractionRing (MvPolynomial (Fin 2) L) :=
    MvPolynomial.aeval ![am R₁ / am M, am R₂ / am M]
  have hsymm_am : ∀ P : MvPolynomial (Fin 2) L, Ψ.symm (am P) = ev P := by
    let hom1 : MvPolynomial (Fin 2) L →ₐ[L] FractionRing (MvPolynomial (Fin 2) L) :=
      Ψ.symm.toAlgHom.comp (IsScalarTower.toAlgHom L (MvPolynomial (Fin 2) L)
        (FractionRing (MvPolynomial (Fin 2) L)))
    have heq : hom1 = ev := by
      apply MvPolynomial.algHom_ext; intro i
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
      · simpa [hom1, ev, am] using hΨ0
      · simpa [hom1, ev, am] using hΨ1
    exact fun P => congrArg (fun ψ => ψ P) heq
  obtain ⟨a₀, b₀, hb₀, hrel₀, h0_rep⟩ := exists_relPrime_div_rep (Ψ (am (X 0)))
  obtain ⟨a₁, b₁, hb₁, hrel₁, h1_rep⟩ := exists_relPrime_div_rep (Ψ (am (X 1)))
  have hb₀F : am b₀ ≠ 0 := fun h0 => hb₀ (hinj (h0.trans (map_zero am).symm))
  have hb₁F : am b₁ ≠ 0 := fun h0 => hb₁ (hinj (h0.trans (map_zero am).symm))
  obtain ⟨ka₀, Na₀, ha₀_ev, _⟩ := exists_cleared_pderiv_aeval_div hM a₀
  obtain ⟨kb₀, Nb₀, hb₀_ev, _⟩ := exists_cleared_pderiv_aeval_div hM b₀
  obtain ⟨ka₁, Na₁, ha₁_ev, _⟩ := exists_cleared_pderiv_aeval_div hM a₁
  obtain ⟨kb₁, Nb₁, hb₁_ev, _⟩ := exists_cleared_pderiv_aeval_div hM b₁
  let E : MvPolynomial (Fin 2) L := b₀ * b₁
  let Bx : MvPolynomial (Fin 2) L := a₀ * b₁
  let By : MvPolynomial (Fin 2) L := a₁ * b₀
  have hEF : am E ≠ 0 := by dsimp only [E]; rw [map_mul]; exact mul_ne_zero hb₀F hb₁F
  let r := kb₀ + kb₁
  let R_E := Nb₀ * Nb₁
  have hMr : M ^ r ≠ 0 := pow_ne_zero r hM
  have hev_E : ev E = am R_E / am (M ^ r) := by
    change ev (b₀ * b₁) = am (Nb₀ * Nb₁) / am (M ^ (kb₀ + kb₁))
    rw [map_mul, hb₀_ev, hb₁_ev, div_mul_div_comm, ← map_mul, ← pow_add, map_pow]
  have hRE_eq : Ψ.symm (am E) = am R_E / (am M) ^ r := by
    rw [hsymm_am, hev_E, map_pow]
  have hsymmE_ne : Ψ.symm (am E) ≠ 0 :=
    fun h0 => hEF (Ψ.symm.injective (h0.trans (map_zero Ψ.symm).symm))
  have hev_Bx : ev Bx = am (X 0 * R_E) / am (M ^ r) := by
    rw [← hsymm_am Bx]
    have hX0 : Ψ (am (X 0)) = am Bx / am E := by
      rw [h0_rep]; dsimp only [Bx, E]; rw [map_mul, map_mul, mul_div_mul_right _ _ hb₁F]
    have h1 := congrArg Ψ.symm hX0
    rw [AlgEquiv.symm_apply_apply, map_div₀, eq_div_iff hsymmE_ne, hRE_eq] at h1
    rw [← h1, mul_div_assoc', ← map_mul, map_pow]
  have hev_By : ev By = am (X 1 * R_E) / am (M ^ r) := by
    rw [← hsymm_am By]
    have hX1 : Ψ (am (X 1)) = am By / am E := by
      rw [h1_rep]; dsimp only [By, E]
      rw [map_mul, map_mul, mul_comm (am b₀) (am b₁), mul_div_mul_right _ _ hb₀F]
    have h1 := congrArg Ψ.symm hX1
    rw [AlgEquiv.symm_apply_apply, map_div₀, eq_div_iff hsymmE_ne, hRE_eq] at h1
    rw [← h1, mul_div_assoc', ← map_mul, map_pow]
  have hdvd_numJac_pair : ∀ (F₁ F₂ S₁ S₂ : MvPolynomial (Fin 2) L),
      ev F₁ = am S₁ / am (M ^ r) → ev F₂ = am S₂ / am (M ^ r) →
      f ∣ numJac (M ^ r) S₁ S₂ := by
    intro F₁ F₂ S₁ S₂ h1 h2
    have hJ := cleared_numJac_aeval_div_eq_div hM hMr h1 h2
    dsimp only at hJ
    obtain ⟨kJ, NJ, hNJ, _⟩ := exists_cleared_pderiv_aeval_div hM (jacobianBracket F₁ F₂)
    change am (M ^ 3 * numJac (M ^ r) S₁ S₂) = ev (jacobianBracket F₁ F₂) *
      am ((M ^ r) ^ 3 * numJac M R₁ R₂) at hJ
    rw [hNJ, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero kJ hMF)] at hJ
    have hpoly : M ^ 3 * numJac (M ^ r) S₁ S₂ * M ^ kJ = NJ * ((M ^ r) ^ 3 * numJac M R₁ R₂) :=
      hinj (by simpa only [map_mul, map_pow] using hJ)
    have hdvd_prod : f ∣ M ^ (kJ + 3) * numJac (M ^ r) S₁ S₂ := by
      have hrew : M ^ (kJ + 3) * numJac (M ^ r) S₁ S₂ = M ^ 3 * numJac (M ^ r) S₁ S₂ * M ^ kJ := by
        ring
      rw [hrew, hpoly]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hfJ _) _
    exact (hf_irr.prime.dvd_or_dvd hdvd_prod).resolve_left
      (fun hpow => hfM (hf_irr.prime.dvd_of_dvd_pow hpow))
  have hd1 := hdvd_numJac_pair Bx By (X 0 * R_E) (X 1 * R_E) hev_Bx hev_By
  have hd2 := hdvd_numJac_pair E By R_E (X 1 * R_E) hev_E hev_By
  have hd3 := hdvd_numJac_pair E Bx R_E (X 0 * R_E) hev_E hev_Bx
  have hp00 : pderiv (0 : Fin 2) (X 0 : MvPolynomial (Fin 2) L) = 1 := by simp [pderiv_X]
  have hp11 : pderiv (1 : Fin 2) (X 1 : MvPolynomial (Fin 2) L) = 1 := by simp [pderiv_X]
  have hp01 : pderiv (0 : Fin 2) (X 1 : MvPolynomial (Fin 2) L) = 0 := by simp [pderiv_X]
  have hp10 : pderiv (1 : Fin 2) (X 0 : MvPolynomial (Fin 2) L) = 0 := by simp [pderiv_X]
  have halg : R_E * numJac (M ^ r) (X 0 * R_E) (X 1 * R_E) -
      (X 0 * R_E) * numJac (M ^ r) R_E (X 1 * R_E) +
      (X 1 * R_E) * numJac (M ^ r) R_E (X 0 * R_E) =
      R_E ^ 3 * M ^ r := by
    unfold numJac jacobianBracket
    simp only [Derivation.leibniz, hp00, hp11, hp01, hp10, smul_eq_mul]
    ring
  have hdvd_RE_Mr : f ∣ R_E ^ 3 * M ^ r := by
    rw [← halg]
    exact dvd_add (dvd_sub (dvd_mul_of_dvd_right hd1 _) (dvd_mul_of_dvd_right hd2 _))
      (dvd_mul_of_dvd_right hd3 _)
  have hdvd_RE : f ∣ R_E :=
    hf_irr.prime.dvd_of_dvd_pow ((hf_irr.prime.dvd_or_dvd hdvd_RE_Mr).resolve_right
      (fun hpow => hfM (hf_irr.prime.dvd_of_dvd_pow hpow)))
  have hbranch : ∀ (idx : Fin 2) (a b Na Nb : MvPolynomial (Fin 2) L) (ka kb : ℕ),
      b ≠ 0 → IsRelPrime a b → Ψ (am (X idx)) = am a / am b →
      ev a = am Na / (am M) ^ ka → ev b = am Nb / (am M) ^ kb → f ∣ Nb →
      ∃ α₁ α₂ : L, f ∣ R₁ - MvPolynomial.C α₁ * M ∧ f ∣ R₂ - MvPolynomial.C α₂ * M := by
    intro idx a b Na Nb ka kb hb hrel hrep ha_ev hb_ev hfNb
    have hbF : am b ≠ 0 := fun h0 => hb (hinj (h0.trans (map_zero am).symm))
    have hsymmb_ne : Ψ.symm (am b) ≠ 0 :=
      fun h0 => hbF (Ψ.symm.injective (h0.trans (map_zero Ψ.symm).symm))
    have h1 := congrArg Ψ.symm hrep
    rw [AlgEquiv.symm_apply_apply, map_div₀, eq_div_iff hsymmb_ne, hsymm_am, hsymm_am,
      ha_ev, hb_ev, mul_div_assoc', div_eq_div_iff (pow_ne_zero kb hMF) (pow_ne_zero ka hMF)] at h1
    have hpoly : X idx * Nb * M ^ ka = Na * M ^ kb :=
      hinj (by simpa only [map_mul, map_pow] using h1)
    have hfNa : f ∣ Na :=
      (hf_irr.prime.dvd_or_dvd (hpoly ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hfNb _) _)).resolve_right
        (fun hpow => hfM (hf_irr.prime.dvd_of_dvd_pow hpow))
    obtain ⟨⟨A₁, B₁, g₁, hg₁, helim₁⟩, ⟨A₂, B₂, g₂, hg₂, helim₂⟩⟩ :=
      exists_univariate_eliminants_of_isRelPrime hrel
    obtain ⟨α₁, hα₁⟩ := exists_const_ratio_coord_of_eliminant_pullback
      hf_irr hfM ha_ev hb_ev hfNa hfNb 0 hg₁ helim₁
    obtain ⟨α₂, hα₂⟩ := exists_const_ratio_coord_of_eliminant_pullback
      hf_irr hfM ha_ev hb_ev hfNa hfNb 1 hg₂ helim₂
    exact ⟨α₁, α₂, by simpa using hα₁, by simpa using hα₂⟩
  rcases hf_irr.prime.dvd_or_dvd hdvd_RE with hfNb₀ | hfNb₁
  · exact hbranch 0 a₀ b₀ Na₀ Nb₀ ka₀ kb₀ hb₀ hrel₀ h0_rep ha₀_ev hb₀_ev hfNb₀
  · exact hbranch 1 a₁ b₁ Na₁ Nb₁ ka₁ kb₁ hb₁ hrel₁ h1_rep ha₁_ev hb₁_ev hfNb₁

/-- **Universal Projective Contraction Theorem (`Step A`)**:
for **every** plane Cremona transformation `Ψ ∈ Cr₂(L)` of **arbitrary stage depth** over an
algebraically closed field `L`, with inverse `Ψ⁻¹(u₁, u₂) = (R₁ / M, R₂ / M)` (`M ≠ 0`), and
**every** irreducible factor `f ∣ numJac M R₁ R₂` not dividing all three of `(M, R₁, R₂)`, the
curve `{f = 0}` is contracted by `[M : R₁ : R₂]` to a non-zero projective point
`[c₀ : c₁ : c₂] ∈ ℙ²(L)`:
`f ∣ C c₁ * M - C c₀ * R₁`, `f ∣ C c₂ * M - C c₀ * R₂`, and `f ∣ C c₂ * R₁ - C c₁ * R₂`. -/
theorem cremona_projective_contraction_of_irreducible_dvd_numJac
    {L : Type*} [Field L] [IsAlgClosed L]
    (Ψ : FractionRing (MvPolynomial (Fin 2) L) ≃ₐ[L] FractionRing (MvPolynomial (Fin 2) L))
    {M R₁ R₂ f : MvPolynomial (Fin 2) L}
    (hM : M ≠ 0) (hf_irr : Irreducible f) (hfJ : f ∣ numJac M R₁ R₂)
    (hprim : ¬ (f ∣ M ∧ f ∣ R₁ ∧ f ∣ R₂))
    (hΨ0 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
        (X 0)) =
      algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) R₁ /
        algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) M)
    (hΨ1 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
        (X 1)) =
      algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) R₂ /
        algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) M) :
    ∃ c₀ c₁ c₂ : L,
      (c₀ ≠ 0 ∨ c₁ ≠ 0 ∨ c₂ ≠ 0) ∧
      f ∣ MvPolynomial.C c₁ * M - MvPolynomial.C c₀ * R₁ ∧
      f ∣ MvPolynomial.C c₂ * M - MvPolynomial.C c₀ * R₂ ∧
      f ∣ MvPolynomial.C c₂ * R₁ - MvPolynomial.C c₁ * R₂ := by
  by_cases hfM : f ∣ M
  · by_cases hfR₁ : f ∣ R₁
    · have _hfR₂ : ¬ f ∣ R₂ := fun hfR₂ => hprim ⟨hfM, hfR₁, hfR₂⟩
      refine ⟨0, 0, 1, Or.inr (Or.inr one_ne_zero), ?_, ?_, ?_⟩
      · simp [map_zero]
      · simpa [map_zero, map_one] using hfM
      · simpa [map_zero, map_one] using hfR₁
    · let am := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
      have hinj := IsFractionRing.injective (MvPolynomial (Fin 2) L)
        (FractionRing (MvPolynomial (Fin 2) L))
      have hR₁ : R₁ ≠ 0 := fun h0 => hfR₁ (h0 ▸ dvd_zero f)
      have hMF : am M ≠ 0 := fun h0 => hM (hinj (h0.trans (map_zero am).symm))
      have hR₁F : am R₁ ≠ 0 := fun h0 => hR₁ (hinj (h0.trans (map_zero am).symm))
      have hdet : (-1 : ℤ) * 1 - 0 * (-1) = 1 ∨ (-1 : ℤ) * 1 - 0 * (-1) = -1 :=
        Or.inr (by norm_num)
      let σ := laurentMonomialCremona L (-1) 0 (-1) 1 hdet
      let Ψ' := Ψ.trans σ
      have hΨ'0 : Ψ'.symm (am (X 0)) = am M / am R₁ := by
        change Ψ.symm (σ.symm (am (X 0))) = am M / am R₁
        have hσ0 := laurentMonomialCremona_symm_X_zero L (-1) 0 (-1) 1 hdet
        dsimp only at hσ0
        norm_num at hσ0
        rw [hσ0, map_inv₀, hΨ0, inv_div]
      have hΨ'1 : Ψ'.symm (am (X 1)) = am R₂ / am R₁ := by
        change Ψ.symm (σ.symm (am (X 1))) = am R₂ / am R₁
        have hσ1 := laurentMonomialCremona_symm_X_one L (-1) 0 (-1) 1 hdet
        dsimp only at hσ1
        norm_num at hσ1
        rw [hσ1, map_mul, map_inv₀, hΨ0, hΨ1, inv_div]
        dsimp only [am] at hMF hR₁F ⊢
        field_simp
      have hfJ' : f ∣ numJac R₁ M R₂ := by
        have hswap : numJac R₁ M R₂ = - numJac M R₁ R₂ := by
          unfold numJac jacobianBracket; ring
        rw [hswap]; exact hfJ.neg_right
      obtain ⟨_, α₂, _, h2⟩ :=
        cremona_finite_contraction_of_irreducible_dvd_numJac Ψ' hf_irr hfJ' hfR₁ hΨ'0 hΨ'1
      refine ⟨0, 1, α₂, Or.inr (Or.inl one_ne_zero), ?_, ?_, ?_⟩
      · simpa [map_zero, map_one] using hfM
      · simpa [map_zero] using dvd_mul_of_dvd_right hfM (MvPolynomial.C α₂)
      · have hrew : MvPolynomial.C α₂ * R₁ - MvPolynomial.C (1 : L) * R₂ =
            -(R₂ - MvPolynomial.C α₂ * R₁) := by rw [map_one]; ring
        rw [hrew]; exact h2.neg_right
  · obtain ⟨α₁, α₂, h1, h2⟩ :=
      cremona_finite_contraction_of_irreducible_dvd_numJac Ψ hf_irr hfJ hfM hΨ0 hΨ1
    refine ⟨1, α₁, α₂, Or.inl one_ne_zero, ?_, ?_, ?_⟩
    · have hrew : MvPolynomial.C α₁ * M - MvPolynomial.C (1 : L) * R₁ =
          -(R₁ - MvPolynomial.C α₁ * M) := by rw [map_one]; ring
      rw [hrew]; exact h1.neg_right
    · have hrew : MvPolynomial.C α₂ * M - MvPolynomial.C (1 : L) * R₂ =
          -(R₂ - MvPolynomial.C α₂ * M) := by rw [map_one]; ring
      rw [hrew]; exact h2.neg_right
    · have hrew : MvPolynomial.C α₂ * R₁ - MvPolynomial.C α₁ * R₂ =
          MvPolynomial.C α₂ * (R₁ - MvPolynomial.C α₁ * M) -
            MvPolynomial.C α₁ * (R₂ - MvPolynomial.C α₂ * M) := by ring
      rw [hrew]
      exact dvd_sub (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)

/-! ### 4. Universal Reduced-Eliminant `Q_γ` Pullback Identity Across `Cr₂(L) × Cr₂(L)` -/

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

end

end TruthMines.PlanarJacobianCremona
