import TruthMines.PlanarJacobianCremona.BiFiberedAndParityExclusion

/-!
# Sweep-Eliminant Integrality, Per-Factor Oblique Multiplicities, and Projective Post-Cremona Exclusions

Building on `BiFiberedAndParityExclusion.lean`, we attack the remaining non-bi-fibered transverse
odd-Jacobian-order double-infinity regime for two-sided Cremona tangent sweeps
`F = Ψ ∘ T ∘ Φ` (`Φ, Ψ ∈ Cr₂(K)`) over any characteristic-zero field `K`:

1. **Velocity-Scaling Cremona Equivalence & Primitive Sweep Reduction**:
   constructs the explicit fibered Cremona automorphism `velocityScalingCremona d hd ∈ Cr₂(K)`
   (`(γ, w) ↦ (γ d(w), w)`, inverse `(γ / d(w), w)`) and proves that every non-collinear sweep
   `T(p, q, u, v)` with `u = d u₀`, `v = d v₀` has
   `tangentSweepSubfield p q u v = Subfield.map (velocityScalingCremona d hd) (tangentSweepSubfield p q u₀ v₀)`
   and `sweepFieldEmbedding (p, q, u, v) = (velocityScalingCremona d hd) ∘ sweepFieldEmbedding (p, q, u₀, v₀)`.
   Consequently, every exclusion quantified over **all** `φ ∈ Cr₂(K)` reduces unconditionally
   to primitive velocity `(u₀, v₀)` (`au * u₀ + bv * v₀ = 1`) with zero `IsRelPrime u v` hypothesis.
2. **Per-Factor Oblique Denominator Divisibility, Fiber-Linear Non-Contraction, and Master Jacobian
   Multiplicity Balance in `L[γ, w]`**:
   - `aeval_primitive_denom_dvd_pow_preDenom`: for every coprime post-coordinate `P_i / Q_i`
     (`IsRelPrime P_i Q_i`), `Q_i(T₁, T₂) ∣ D ^ k`, forcing every transverse/oblique irreducible
     factor of `Q_i(T₁, T₂)` to divide `D(γ, w)`;
   - `fiberLinear_sweep_specialization_nonconstant`: no fiber-linear curve `a(w) γ + b(w) = 0`
     (`a ≠ 0`) can be contracted to a point `(α, β)` by a non-collinear sweep;
   - `oblique_factor_master_jacobian_dvd_balance`: for any prime `π ∈ K[γ, w]` transverse to both
     `{γ = 0}` and the `w`-Wronskian (`¬ (π ∣ X 0)` and `¬ (π ∣ aeval (X 1) (u v' - v u'))`),
     exact `π^m`-divisibility balances across `D³ · (numJac Q P₁ P₂)(T₁, T₂)` and
     `Q(T₁, T₂)³ · numJac(D, Ax, Ay)`.
3. **Universal Sweep-Eliminant Integrality & Keller-Derivation Divisibility Law**:
   for **every** `φ, Ψ ∈ Cr₂(K)` (with `Ψ⁻¹ = (R₁ / M, R₂ / M)`, `M ≠ 0`), proves that
   `M(F₁, F₂) · φ(w) = algebraMap Z` for an actual polynomial `Z ∈ K[x, y]` satisfying the cleared
   sweep eliminant `P(F₁, F₂, Z) = 0`, whose vertical derivative `P_Z(F₁, F₂, Z) ∈ K[x, y]` satisfies:
   - `φ⁻¹(P_Z(F₁, F₂, Z)) = - φ⁻¹(M(F₁, F₂))^(d - 1) · γ (u v' - v u')(w)`, so `P_Z ≠ 0`,
     `P_Z ∉ kellerSubfield F₁ F₂`, and `¬ IsUnit P_Z`;
   - `P_Z(F₁, F₂, Z)` divides `∑ k, (pderiv j (P.coeff k))(F₁, F₂) · Z^k` (`j = 0, 1`), immediately
     excluding all `φ ∈ Cr₂(K)` whenever `(P, P_Z, P_{u₁}, P_{u₂})` eliminates `(u₁, u₂)` over `K̄`.
4. **Unconditional Exclusion of Arbitrary Pre-Cremona `φ ∈ Cr₂(K)` × Projective Post-Cremona
   `Ψ ∈ Aut(𝔸²_K) ∘ PGL₃(K)` (Including Odd Jacobian Order & Genuinely Oblique Pole Cancellation)**:
   eliminates **100% of `φ ∈ Cr₂(K)`** (with zero center, parity, or fiberedness restrictions)
   against **every** `Ψ ∈ Aut(𝔸²_K) ∘ PGL₃(K)` across all non-collinear curves `(p, q, u, v)` of
   all degrees, accompanied by an explicit machine-checked strict separation witness
   (`oddJacobianObliqueB2Cremona_witness`).
-/

set_option autoImplicit false

namespace TruthMines.PlanarJacobianCremona

open MvPolynomial TruthMines.JacobianConjecture

/-! ### 1. Velocity-Scaling Cremona Equivalence & Primitive Sweep Reduction -/

section VelocityScalingCremona

private theorem aeval_velScale_ne_zero {K : Type*} [Field K]
    {d : Polynomial K} (hd : d ≠ 0) {P : MvPolynomial (Fin 2) K} (hP : P ≠ 0) :
    MvPolynomial.aeval
      ![X 0 * Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) K) d, X 1] P ≠ 0 := by
  intro hQ0
  have hbiv_eq : ∀ Q : MvPolynomial (Fin 2) K,
      bivToPolyPoly K
        (MvPolynomial.aeval
          ![X 0 * Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) K) d, X 1] Q) =
        (bivToPolyPoly K Q).comp (Polynomial.X * Polynomial.C d) := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C a =>
      have h1 : MvPolynomial.aeval
          ![X 0 * Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) K) d, X 1]
          (MvPolynomial.C a) = MvPolynomial.C a := by simp [MvPolynomial.algebraMap_eq]
      have h2 : bivToPolyPoly K (MvPolynomial.C a) = Polynomial.C (Polynomial.C a) := by
        rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]; rfl
      rw [h1, h2, Polynomial.C_comp]
    | add Q₁ Q₂ h1 h2 =>
      rw [map_add, map_add, map_add, Polynomial.add_comp, h1, h2]
    | mul_X Q₁ j ih =>
      fin_cases j
      · simp only [Fin.zero_eta, map_mul, MvPolynomial.aeval_X, Matrix.cons_val_zero,
          bivToPolyPoly_X_zero, bivToPolyPoly_aeval_X_one, Polynomial.mul_comp,
          Polynomial.X_comp, ih]
      · simp only [Fin.mk_one, map_mul, MvPolynomial.aeval_X, Matrix.cons_val_one,
          Matrix.cons_val_zero, bivToPolyPoly_X_one, Polynomial.mul_comp,
          Polynomial.C_comp, ih]
  have hFP_ne : bivToPolyPoly K P ≠ 0 :=
    fun h => hP ((bivToPolyPoly K).injective (h.trans (map_zero _).symm))
  have hev0 : (bivToPolyPoly K P).comp (Polynomial.X * Polynomial.C d) = 0 := by
    rw [← hbiv_eq, hQ0, map_zero]
  let n := (bivToPolyPoly K P).natDegree
  have hlc_ne : (bivToPolyPoly K P).coeff n ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hFP_ne
  have hcn := congrArg (fun T : Polynomial (Polynomial K) => T.coeff n) hev0
  rw [Polynomial.comp, Polynomial.eval₂_eq_sum_range, Polynomial.coeff_zero] at hcn
  have hterm : ∀ i ∈ Finset.range (n + 1),
      (Polynomial.C ((bivToPolyPoly K P).coeff i) * (Polynomial.X * Polynomial.C d) ^ i).coeff n =
        if i = n then (bivToPolyPoly K P).coeff n * d ^ n else 0 := by
    intro i _
    have hpow : (Polynomial.X * Polynomial.C d : Polynomial (Polynomial K)) ^ i =
        Polynomial.C (d ^ i) * Polynomial.X ^ i := by
      rw [mul_pow, mul_comm, Polynomial.C_pow]
    rw [hpow, ← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hin : i = n
    · subst hin; simp
    · have hni : n ≠ i := Ne.symm hin
      simp [hin, hni]
  rw [Polynomial.finsetSum_coeff, Finset.sum_congr rfl hterm,
    Finset.sum_ite_eq' (Finset.range (n + 1)) n] at hcn
  simp only [Finset.mem_range, lt_add_iff_pos_right, zero_lt_one, ↓reduceIte] at hcn
  exact mul_ne_zero hlc_ne (pow_ne_zero n hd) hcn

private noncomputable def velScaleFwdPolyHom {K : Type*} [Field K] (d : Polynomial K) :
    MvPolynomial (Fin 2) K →ₐ[K] FractionRing (MvPolynomial (Fin 2) K) :=
  (IsScalarTower.toAlgHom K (MvPolynomial (Fin 2) K)
    (FractionRing (MvPolynomial (Fin 2) K))).comp
      (MvPolynomial.aeval ![X 0 * Polynomial.aeval (X (1 : Fin 2)) d, X 1])

private noncomputable def velScaleInvPolyHom {K : Type*} [Field K] (d : Polynomial K) :
    MvPolynomial (Fin 2) K →ₐ[K] FractionRing (MvPolynomial (Fin 2) K) :=
  MvPolynomial.aeval
    ![algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0) /
        algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
          (Polynomial.aeval (X (1 : Fin 2)) d),
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1)]

private theorem velScaleFwdPolyHom_ne_zero {K : Type*} [Field K] {d : Polynomial K} (hd : d ≠ 0)
    {P : MvPolynomial (Fin 2) K} (hP : P ≠ 0) :
    velScaleFwdPolyHom d P ≠ 0 := by
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 2) K)
    (FractionRing (MvPolynomial (Fin 2) K))
  intro h0
  exact aeval_velScale_ne_zero hd hP (hinj (h0.trans (map_zero _).symm))

private noncomputable def velScaleFwdFracHom {K : Type*} [Field K]
    (d : Polynomial K) (hd : d ≠ 0) :
    FractionRing (MvPolynomial (Fin 2) K) →+* FractionRing (MvPolynomial (Fin 2) K) :=
  IsLocalization.lift (M := nonZeroDivisors (MvPolynomial (Fin 2) K))
    (g := (velScaleFwdPolyHom d).toRingHom)
    (fun y => isUnit_iff_ne_zero.mpr
      (velScaleFwdPolyHom_ne_zero hd (mem_nonZeroDivisors_iff_ne_zero.mp y.2)))

private theorem velScaleFwdFracHom_algebraMap {K : Type*} [Field K]
    {d : Polynomial K} (hd : d ≠ 0) (P : MvPolynomial (Fin 2) K) :
    velScaleFwdFracHom d hd
        (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) P) =
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
        (MvPolynomial.aeval ![X 0 * Polynomial.aeval (X (1 : Fin 2)) d, X 1] P) :=
  IsLocalization.lift_eq _ P

private theorem velScaleInvPolyHom_ne_zero {K : Type*} [Field K] {d : Polynomial K} (hd : d ≠ 0)
    {P : MvPolynomial (Fin 2) K} (hP : P ≠ 0) :
    velScaleInvPolyHom d P ≠ 0 := by
  let am := algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 2) K)
    (FractionRing (MvPolynomial (Fin 2) K))
  have hd_mv : Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) K) d ≠ 0 :=
    fun h0 => hd (aeval_X_one_injective (h0.trans (map_zero _).symm))
  have hdF : am (Polynomial.aeval (X (1 : Fin 2)) d) ≠ 0 :=
    fun h0 => hd_mv (hinj (h0.trans (map_zero am).symm))
  let fwd := velScaleFwdFracHom d hd
  have hX1_fix : ∀ f : Polynomial K,
      MvPolynomial.aeval ![X 0 * Polynomial.aeval (X (1 : Fin 2)) d, X 1]
          ((Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) K)) f) =
        (Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) K)) f := by
    intro f
    let p1 : Polynomial K →ₐ[K] MvPolynomial (Fin 2) K :=
      (MvPolynomial.aeval ![X 0 * Polynomial.aeval (X (1 : Fin 2)) d, X 1]).comp
        (Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) K))
    let p2 : Polynomial K →ₐ[K] MvPolynomial (Fin 2) K :=
      Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) K)
    have hp : p1 = p2 := by apply Polynomial.algHom_ext; simp [p1, p2]
    exact congrArg (fun ψ => ψ f) hp
  have hcomp_id : ∀ Q : MvPolynomial (Fin 2) K, fwd (velScaleInvPolyHom d Q) = am Q := by
    let hom1 : MvPolynomial (Fin 2) K →+* FractionRing (MvPolynomial (Fin 2) K) :=
      fwd.comp (velScaleInvPolyHom d).toRingHom
    let hom2 : MvPolynomial (Fin 2) K →+* FractionRing (MvPolynomial (Fin 2) K) := am
    have heq : hom1 = hom2 := by
      apply MvPolynomial.ringHom_ext
      · intro c
        change fwd (velScaleInvPolyHom d (MvPolynomial.C c)) = am (MvPolynomial.C c)
        have h1 : velScaleInvPolyHom d (MvPolynomial.C c) = am (MvPolynomial.C c) := by
          dsimp [velScaleInvPolyHom]; rw [MvPolynomial.aeval_C]; rfl
        rw [h1]
        dsimp [fwd, am]
        rw [velScaleFwdFracHom_algebraMap, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
      · intro i
        rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
        · change fwd (velScaleInvPolyHom d (X 0)) = am (X 0)
          have h1 : velScaleInvPolyHom d (X 0) =
              am (X 0) / am (Polynomial.aeval (X (1 : Fin 2)) d) := by
            simp [velScaleInvPolyHom, am]
          rw [h1, map_div₀]
          dsimp [fwd, am]
          rw [velScaleFwdFracHom_algebraMap, velScaleFwdFracHom_algebraMap, hX1_fix]
          simp only [MvPolynomial.aeval_X, Matrix.cons_val_zero, map_mul]
          exact mul_div_cancel_right₀ _ hdF
        · change fwd (velScaleInvPolyHom d (X 1)) = am (X 1)
          have h1 : velScaleInvPolyHom d (X 1) = am (X 1) := by simp [velScaleInvPolyHom, am]
          rw [h1]
          dsimp [fwd, am]
          rw [velScaleFwdFracHom_algebraMap]; simp
    exact fun Q => congrArg (fun ψ => ψ Q) heq
  intro h0
  have h1 := hcomp_id P
  rw [h0, map_zero] at h1
  exact hP (hinj (h1.symm.trans (map_zero am).symm))

private noncomputable def velScaleInvFracHom {K : Type*} [Field K]
    (d : Polynomial K) (hd : d ≠ 0) :
    FractionRing (MvPolynomial (Fin 2) K) →+* FractionRing (MvPolynomial (Fin 2) K) :=
  IsLocalization.lift (M := nonZeroDivisors (MvPolynomial (Fin 2) K))
    (g := (velScaleInvPolyHom d).toRingHom)
    (fun y => isUnit_iff_ne_zero.mpr
      (velScaleInvPolyHom_ne_zero hd (mem_nonZeroDivisors_iff_ne_zero.mp y.2)))

private theorem velScaleInvFracHom_algebraMap {K : Type*} [Field K]
    {d : Polynomial K} (hd : d ≠ 0) (P : MvPolynomial (Fin 2) K) :
    velScaleInvFracHom d hd
        (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) P) =
      velScaleInvPolyHom d P :=
  IsLocalization.lift_eq _ P

/-- Fibered Cremona automorphism `(γ, w) ↦ (γ · d(w), w)` in `Cr₂(K)` for any `d ∈ K[w] \ {0}`,
whose inverse sends `(γ, w) ↦ (γ / d(w), w)`. -/
noncomputable def velocityScalingCremona {K : Type*} [Field K] (d : Polynomial K) (hd : d ≠ 0) :
    FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K) :=
  AlgEquiv.ofRingEquiv
    (f := { toFun := velScaleFwdFracHom d hd
            invFun := velScaleInvFracHom d hd
            left_inv := fun z => by
              let am := algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
              have hinj := IsFractionRing.injective (MvPolynomial (Fin 2) K)
                (FractionRing (MvPolynomial (Fin 2) K))
              have hd_mv : Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) K) d ≠ 0 :=
                fun h0 => hd (aeval_X_one_injective (h0.trans (map_zero _).symm))
              have hdF : am (Polynomial.aeval (X (1 : Fin 2)) d) ≠ 0 :=
                fun h0 => hd_mv (hinj (h0.trans (map_zero am).symm))
              have hinv_X1 : velScaleInvFracHom d hd (am (Polynomial.aeval (X (1 : Fin 2)) d)) =
                  am (Polynomial.aeval (X (1 : Fin 2)) d) := by
                dsimp [am]
                rw [velScaleInvFracHom_algebraMap]
                let p1 : Polynomial K →ₐ[K] FractionRing (MvPolynomial (Fin 2) K) :=
                  (velScaleInvPolyHom d).comp (Polynomial.aeval (X (1 : Fin 2)))
                let p2 : Polynomial K →ₐ[K] FractionRing (MvPolynomial (Fin 2) K) :=
                  (IsScalarTower.toAlgHom K (MvPolynomial (Fin 2) K)
                    (FractionRing (MvPolynomial (Fin 2) K))).comp (Polynomial.aeval (X (1 : Fin 2)))
                have hp : p1 = p2 := by
                  apply Polynomial.algHom_ext; simp [p1, p2, velScaleInvPolyHom]
                exact congrArg (fun ψ => ψ d) hp
              have hcomp : (velScaleInvFracHom d hd).comp (velScaleFwdFracHom d hd) =
                  RingHom.id _ := by
                apply IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial (Fin 2) K))
                apply MvPolynomial.ringHom_ext
                · intro c
                  change velScaleInvFracHom d hd (velScaleFwdFracHom d hd (am (MvPolynomial.C c))) =
                    am (MvPolynomial.C c)
                  dsimp [am]
                  rw [velScaleFwdFracHom_algebraMap, MvPolynomial.aeval_C,
                    MvPolynomial.algebraMap_eq, velScaleInvFracHom_algebraMap]
                  dsimp [velScaleInvPolyHom]; rw [MvPolynomial.aeval_C]; rfl
                · intro i
                  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
                  · change velScaleInvFracHom d hd (velScaleFwdFracHom d hd (am (X 0))) = am (X 0)
                    dsimp [am]
                    rw [velScaleFwdFracHom_algebraMap]
                    simp only [MvPolynomial.aeval_X, Matrix.cons_val_zero, map_mul]
                    rw [hinv_X1, velScaleInvFracHom_algebraMap]
                    have h2 : velScaleInvPolyHom d (X 0) =
                        am (X 0) / am (Polynomial.aeval (X (1 : Fin 2)) d) := by
                      simp [velScaleInvPolyHom, am]
                    rw [h2]; exact div_mul_cancel₀ _ hdF
                  · change velScaleInvFracHom d hd (velScaleFwdFracHom d hd (am (X 1))) = am (X 1)
                    dsimp [am]
                    rw [velScaleFwdFracHom_algebraMap]
                    simp only [MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero]
                    rw [velScaleInvFracHom_algebraMap]
                    simp [velScaleInvPolyHom]
              exact congrArg (fun ψ => ψ z) hcomp
            right_inv := fun z => by
              let am := algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
              have hinj := IsFractionRing.injective (MvPolynomial (Fin 2) K)
                (FractionRing (MvPolynomial (Fin 2) K))
              have hd_mv : Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) K) d ≠ 0 :=
                fun h0 => hd (aeval_X_one_injective (h0.trans (map_zero _).symm))
              have hdF : am (Polynomial.aeval (X (1 : Fin 2)) d) ≠ 0 :=
                fun h0 => hd_mv (hinj (h0.trans (map_zero am).symm))
              have hX1_fix : MvPolynomial.aeval ![X 0 * Polynomial.aeval (X (1 : Fin 2)) d, X 1]
                  ((Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) K)) d) =
                  (Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) K)) d := by
                let p1 : Polynomial K →ₐ[K] MvPolynomial (Fin 2) K :=
                  (MvPolynomial.aeval ![X 0 * Polynomial.aeval (X (1 : Fin 2)) d, X 1]).comp
                    (Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) K))
                let p2 : Polynomial K →ₐ[K] MvPolynomial (Fin 2) K :=
                  Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) K)
                have hp : p1 = p2 := by apply Polynomial.algHom_ext; simp [p1, p2]
                exact congrArg (fun ψ => ψ d) hp
              have hcomp : (velScaleFwdFracHom d hd).comp (velScaleInvFracHom d hd) =
                  RingHom.id _ := by
                apply IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial (Fin 2) K))
                apply MvPolynomial.ringHom_ext
                · intro c
                  change velScaleFwdFracHom d hd (velScaleInvFracHom d hd (am (MvPolynomial.C c))) =
                    am (MvPolynomial.C c)
                  dsimp [am]
                  rw [velScaleInvFracHom_algebraMap]
                  have h1 : velScaleInvPolyHom d (MvPolynomial.C c) = am (MvPolynomial.C c) := by
                    dsimp [velScaleInvPolyHom]; rw [MvPolynomial.aeval_C]; rfl
                  rw [h1]; dsimp [am]
                  rw [velScaleFwdFracHom_algebraMap, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
                · intro i
                  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
                  · change velScaleFwdFracHom d hd (velScaleInvFracHom d hd (am (X 0))) = am (X 0)
                    dsimp [am]
                    rw [velScaleInvFracHom_algebraMap]
                    have h1 : velScaleInvPolyHom d (X 0) =
                        am (X 0) / am (Polynomial.aeval (X (1 : Fin 2)) d) := by
                      simp [velScaleInvPolyHom, am]
                    rw [h1, map_div₀]; dsimp [am]
                    rw [velScaleFwdFracHom_algebraMap, velScaleFwdFracHom_algebraMap, hX1_fix]
                    simp only [MvPolynomial.aeval_X, Matrix.cons_val_zero, map_mul]
                    exact mul_div_cancel_right₀ _ hdF
                  · change velScaleFwdFracHom d hd (velScaleInvFracHom d hd (am (X 1))) = am (X 1)
                    dsimp [am]
                    rw [velScaleInvFracHom_algebraMap]
                    have h1 : velScaleInvPolyHom d (X 1) = am (X 1) := by
                      simp [velScaleInvPolyHom, am]
                    rw [h1]; dsimp [am]
                    rw [velScaleFwdFracHom_algebraMap]; simp
              exact congrArg (fun ψ => ψ z) hcomp
            map_mul' := (velScaleFwdFracHom d hd).map_mul'
            map_add' := (velScaleFwdFracHom d hd).map_add' })
    (fun c => by
      change velScaleFwdFracHom d hd (algebraMap K (FractionRing (MvPolynomial (Fin 2) K)) c) = _
      have hc : algebraMap K (FractionRing (MvPolynomial (Fin 2) K)) c =
          algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
            (MvPolynomial.C c) := by
        rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 2) K), MvPolynomial.algebraMap_eq]
      rw [hc, velScaleFwdFracHom_algebraMap, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq])

theorem velocityScalingCremona_algebraMap {K : Type*} [Field K] {d : Polynomial K} (hd : d ≠ 0)
    (P : MvPolynomial (Fin 2) K) :
    velocityScalingCremona d hd
        (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) P) =
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
        (MvPolynomial.aeval ![X 0 * Polynomial.aeval (X (1 : Fin 2)) d, X 1] P) :=
  velScaleFwdFracHom_algebraMap hd P

/-- **Primitive Velocity Cremona Reduction**:
Every non-collinear sweep `T(p, q, u, v)` with `u = d u₀`, `v = d v₀` (`d ≠ 0`) factors on function
fields as `velocityScalingCremona d hd ∘ sweepFieldEmbedding (p, q, u₀, v₀)`. -/
theorem sweepFieldEmbedding_eq_velocityScalingCremona_comp
    {K : Type*} [Field K] [CharZero K]
    {p q u v d u₀ v₀ : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0)
    (hd : d ≠ 0) (hu₀ : u₀ ≠ 0) (hu_eq : u = d * u₀) (hv_eq : v = d * v₀)
    (hpar₀ : p.derivative * v₀ = q.derivative * u₀)
    (z : FractionRing (MvPolynomial (Fin 2) K)) :
    sweepFieldEmbedding hwr hpar hu z =
      velocityScalingCremona d hd (sweepFieldEmbedding hwr hpar₀ hu₀ z) := by
  let am := algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
  let hom1 : FractionRing (MvPolynomial (Fin 2) K) →+* FractionRing (MvPolynomial (Fin 2) K) :=
    (sweepFieldEmbedding hwr hpar hu).toRingHom
  let hom2 : FractionRing (MvPolynomial (Fin 2) K) →+* FractionRing (MvPolynomial (Fin 2) K) :=
    (velocityScalingCremona d hd).toAlgHom.toRingHom.comp
      (sweepFieldEmbedding hwr hpar₀ hu₀).toRingHom
  have hX1_fix : ∀ f : Polynomial K,
      MvPolynomial.aeval ![X 0 * Polynomial.aeval (X (1 : Fin 2)) d, X 1]
          ((Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) K)) f) =
        (Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) K)) f := by
    intro f
    let p1 : Polynomial K →ₐ[K] MvPolynomial (Fin 2) K :=
      (MvPolynomial.aeval ![X 0 * Polynomial.aeval (X (1 : Fin 2)) d, X 1]).comp
        (Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) K))
    let p2 : Polynomial K →ₐ[K] MvPolynomial (Fin 2) K :=
      Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) K)
    have hp : p1 = p2 := by apply Polynomial.algHom_ext; simp [p1, p2]
    exact congrArg (fun ψ => ψ f) hp
  have heq : hom1 = hom2 := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial (Fin 2) K))
    apply MvPolynomial.ringHom_ext
    · intro c
      change sweepFieldEmbedding hwr hpar hu (am (MvPolynomial.C c)) =
        velocityScalingCremona d hd (sweepFieldEmbedding hwr hpar₀ hu₀ (am (MvPolynomial.C c)))
      dsimp [am]
      rw [sweepFieldEmbedding_algebraMap, sweepFieldEmbedding_algebraMap,
        MvPolynomial.aeval_C, MvPolynomial.aeval_C,
        MvPolynomial.algebraMap_eq, velocityScalingCremona_algebraMap, MvPolynomial.aeval_C,
        MvPolynomial.algebraMap_eq]
    · intro i
      change sweepFieldEmbedding hwr hpar hu (am (X i)) =
        velocityScalingCremona d hd (sweepFieldEmbedding hwr hpar₀ hu₀ (am (X i)))
      dsimp [am]
      rw [sweepFieldEmbedding_algebraMap, sweepFieldEmbedding_algebraMap,
        velocityScalingCremona_algebraMap]
      congr 1
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
      · simp only [MvPolynomial.aeval_X, Matrix.cons_val_zero, sweepT₁,
          map_add, map_mul, hX1_fix, hu_eq]
        ring
      · simp only [MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero, sweepT₂,
          map_add, map_mul, hX1_fix, hv_eq]
        ring
  exact congrArg (fun ψ => ψ z) heq

/-- The sweep subfield `K(T₁, T₂)` of any velocity `(u, v) = (d u₀, d v₀)` is the image under
`velocityScalingCremona d hd ∈ Cr₂(K)` of the primitive sweep subfield `K(T_{1,0}, T_{2,0})`. -/
theorem tangentSweepSubfield_eq_map_velocityScalingCremona
    {K : Type*} [Field K]
    {p q u v d u₀ v₀ : Polynomial K}
    (hd : d ≠ 0) (hu_eq : u = d * u₀) (hv_eq : v = d * v₀) :
    tangentSweepSubfield p q u v =
      Subfield.map (velocityScalingCremona d hd).toRingEquiv.toRingHom
        (tangentSweepSubfield p q u₀ v₀) := by
  let am := algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
  let δ := velocityScalingCremona d hd
  have hX1_fix : ∀ f : Polynomial K,
      MvPolynomial.aeval
          ![X 0 * Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) K) d, X 1]
          ((Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) K)) f) =
        (Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) K)) f := by
    intro f
    induction f using Polynomial.induction_on' with
    | add f₁ f₂ h1 h2 => rw [map_add, map_add, h1, h2]
    | monomial n a =>
      simp only [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq, map_mul, map_pow,
        MvPolynomial.aeval_C, MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero]
  have hT1_eq : MvPolynomial.aeval
      ![X 0 * Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) K) d, X 1]
      (sweepT₁ p u₀) = sweepT₁ p u := by
    simp only [sweepT₁, map_add, map_mul, MvPolynomial.aeval_X, Matrix.cons_val_zero,
      hX1_fix, hu_eq]
    ring
  have hT2_eq : MvPolynomial.aeval
      ![X 0 * Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) K) d, X 1]
      (sweepT₂ q v₀) = sweepT₂ q v := by
    simp only [sweepT₂, map_add, map_mul, MvPolynomial.aeval_X, Matrix.cons_val_zero,
      hX1_fix, hv_eq]
    ring
  have hδ_aeval : ∀ P : MvPolynomial (Fin 2) K,
      δ (am (MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀] P)) =
        am (MvPolynomial.aeval ![sweepT₁ p u, sweepT₂ q v] P) := by
    intro P
    dsimp [δ, am]
    rw [velocityScalingCremona_algebraMap]
    congr 1
    induction P using MvPolynomial.induction_on with
    | C a => simp [MvPolynomial.algebraMap_eq]
    | add P₁ P₂ h1 h2 => rw [map_add, map_add, map_add, h1, h2]
    | mul_X P₁ j ih =>
      fin_cases j
      · simp only [Fin.zero_eta, map_mul, MvPolynomial.aeval_X, Matrix.cons_val_zero, ih, hT1_eq]
      · simp only [Fin.mk_one, map_mul, MvPolynomial.aeval_X, Matrix.cons_val_one,
          Matrix.cons_val_zero, ih, hT2_eq]
  apply le_antisymm
  · unfold tangentSweepSubfield
    rw [Subfield.closure_le]
    rintro _ ⟨P, rfl⟩
    exact ⟨am (MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀] P),
      Subfield.subset_closure ⟨P, rfl⟩, hδ_aeval P⟩
  · change Subfield.map δ.toRingEquiv.toRingHom (tangentSweepSubfield p q u₀ v₀) ≤
      tangentSweepSubfield p q u v
    rw [Subfield.map_le_iff_le_comap]
    unfold tangentSweepSubfield
    rw [Subfield.closure_le]
    rintro _ ⟨P, rfl⟩
    change δ (am (MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀] P)) ∈
      tangentSweepSubfield p q u v
    rw [hδ_aeval P]
    exact Subfield.subset_closure ⟨P, rfl⟩

end VelocityScalingCremona


/-! ### 2. Per-Factor Oblique Denominator Divisibility & Master Jacobian Multiplicity Balance -/

section PerFactorObliqueConstraints

/-- **Per-Factor Oblique Denominator Divisibility**:
Over an algebraically closed field `L` of characteristic zero, if `(p, q, u₀, v₀)` has primitive
velocity (`au * u₀ + bv * v₀ = 1`), `φ⁻¹ = (Ax / D, Ay / D)` (`D ≠ 0`), and a post-coordinate
`Ψ_i = P_i / Q_i` in lowest terms (`IsRelPrime P_i Q_i`, `Q_i ≠ 0`) composes with `T` and `φ` to a
polynomial `F_i ∈ L[x, y]`, then `Q_i(T₁, T₂)` divides a power `D ^ k` in `L[γ, w]`; in particular,
**every** irreducible transverse/oblique factor `π(γ, w)` of `Q_i(T₁, T₂)` must divide `D(γ, w)`. -/
theorem aeval_primitive_denom_dvd_pow_preDenom
    {L : Type*} [Field L] [CharZero L] [IsAlgClosed L]
    {p q u₀ v₀ au bv : Polynomial L}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar₀ : p.derivative * v₀ = q.derivative * u₀) (hu₀ : u₀ ≠ 0)
    (hbez : au * u₀ + bv * v₀ = 1)
    (φ : FractionRing (MvPolynomial (Fin 2) L) ≃ₐ[L] FractionRing (MvPolynomial (Fin 2) L))
    {Ax Ay D P Q F : MvPolynomial (Fin 2) L}
    (hD : D ≠ 0) (hQ : Q ≠ 0) (hRel : IsRelPrime P Q)
    (hφ0 : φ.symm (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
        (X 0)) =
      algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) Ax /
        algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) D)
    (hφ1 : φ.symm (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
        (X 1)) =
      algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) Ay /
        algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) D)
    (hF : algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) F =
      φ (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
          (MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀] P) /
        algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
          (MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀] Q))) :
    ∃ k : ℕ, MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀] Q ∣ D ^ k ∧
      ∀ π : MvPolynomial (Fin 2) L, Irreducible π →
        π ∣ MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀] Q → π ∣ D := by
  let am := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 2) L)
    (FractionRing (MvPolynomial (Fin 2) L))
  have hφ_symm_poly : ∀ G : MvPolynomial (Fin 2) L,
      φ.symm (am G) = MvPolynomial.aeval ![am Ax / am D, am Ay / am D] G := by
    let hom1 : MvPolynomial (Fin 2) L →ₐ[L] FractionRing (MvPolynomial (Fin 2) L) :=
      φ.symm.toAlgHom.comp (IsScalarTower.toAlgHom L (MvPolynomial (Fin 2) L)
        (FractionRing (MvPolynomial (Fin 2) L)))
    let hom2 : MvPolynomial (Fin 2) L →ₐ[L] FractionRing (MvPolynomial (Fin 2) L) :=
      MvPolynomial.aeval ![am Ax / am D, am Ay / am D]
    have heq : hom1 = hom2 := by
      apply MvPolynomial.algHom_ext; intro i
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
      · simpa [hom1, hom2, am] using hφ0
      · simpa [hom1, hom2, am] using hφ1
    exact fun G => congrArg (fun ψ => ψ G) heq
  obtain ⟨k, N, hevF, _⟩ := exists_cleared_pderiv_aeval_div hD F
  have hsymmF : φ.symm (am F) =
      am (MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀] P) /
        am (MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀] Q) := by
    rw [hF, AlgEquiv.symm_apply_apply]
  rw [hφ_symm_poly] at hsymmF
  have hDF : am D ≠ 0 := fun h0 => hD (hinj (h0.trans (map_zero am).symm))
  have hDkF : (am D) ^ k ≠ 0 := pow_ne_zero k hDF
  have hQT_ne : MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀] Q ≠ 0 :=
    fun h0 => hQ (aeval_sweep_injective hwr hpar₀ hu₀ (h0.trans (map_zero _).symm))
  have hQTF : am (MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀] Q) ≠ 0 :=
    fun h0 => hQT_ne (hinj (h0.trans (map_zero am).symm))
  have hcross : N * MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀] Q =
      D ^ k * MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀] P := by
    apply hinj
    have h1 : am N / (am D) ^ k =
        am (MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀] P) /
          am (MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀] Q) :=
      hevF.symm.trans hsymmF
    rw [div_eq_div_iff hDkF hQTF] at h1
    rw [map_mul, map_mul, map_pow, h1]
    ring
  have hRelT : IsRelPrime
      (MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀] Q)
      (MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀] P) :=
    (isRelPrime_aeval_primitive_sweep hwr hpar₀ hu₀ hbez hRel).symm
  have hdvd : MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀] Q ∣ D ^ k :=
    hRelT.dvd_of_dvd_mul_right ⟨N, by linear_combination hcross.symm⟩
  refine ⟨k, hdvd, fun π hπ hπQ => ?_⟩
  exact hπ.prime.dvd_of_dvd_pow (dvd_trans hπQ hdvd)

/-- **Fiber-Linear Oblique Non-Contraction**:
No fiber-linear curve `a(w) γ + b(w) = 0` (`a ≠ 0`) can map to a constant point `(α, β) ∈ K²`
under a non-collinear sweep `T(γ, w) = (p(w) + γ u(w), q(w) + γ v(w))`:
`a(w) (p(w) - α) = b(w) u(w)` and `a(w) (q(w) - β) = b(w) v(w)` are mutually incompatible. -/
theorem fiberLinear_sweep_specialization_nonconstant
    {K : Type*} [Field K] [CharZero K]
    {p q u v a b : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0) (ha : a ≠ 0)
    (α β : K)
    (h1 : a * (p - Polynomial.C α) = b * u)
    (h2 : a * (q - Polynomial.C β) = b * v) :
    False := by
  obtain ⟨_, hgt⟩ := natDegree_sub_mul_gt_max_of_wronskian hwr hpar hu
  have hcomb : a * ((v * p - u * q) - Polynomial.C α * v + Polynomial.C β * u) = 0 := by
    have : a * ((v * p - u * q) - Polynomial.C α * v + Polynomial.C β * u) =
        v * (a * (p - Polynomial.C α)) - u * (a * (q - Polynomial.C β)) := by ring
    rw [this, h1, h2]; ring
  have hlin_zero : (v * p - u * q) - Polynomial.C α * v + Polynomial.C β * u = 0 :=
    (mul_eq_zero.mp hcomb).resolve_left ha
  have heq : v * p - u * q = Polynomial.C α * v - Polynomial.C β * u := by
    linear_combination hlin_zero
  have hdeg_le : (Polynomial.C α * v - Polynomial.C β * u).natDegree ≤
      max u.natDegree v.natDegree := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
    · exact le_trans (Polynomial.natDegree_C_mul_le α v) (le_max_right _ _)
    · exact le_trans (Polynomial.natDegree_C_mul_le β u) (le_max_left _ _)
  rw [← heq] at hdeg_le
  omega

/-- **Oblique-Factor Master Jacobian Multiplicity Balance**:
For every irreducible polynomial `π ∈ K[γ, w]` transverse to `{γ = 0}` and the velocity Wronskian
(`¬ (π ∣ X 0)` and `¬ (π ∣ aeval (X 1) (u v' - v u'))`), `π^m` divides
`D³ · (numJac Q P₁ P₂)(T₁, T₂)` if and only if `π^m` divides `Q(T₁, T₂)³ · numJac(D, Ax, Ay)`. -/
theorem oblique_factor_master_jacobian_dvd_balance
    {K : Type*} [Field K] [CharZero K]
    {p q u v : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0)
    (φ Ψ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    {Ax Ay D P₁ P₂ Q F₁ F₂ : MvPolynomial (Fin 2) K}
    (hD : D ≠ 0) (hQ : Q ≠ 0)
    (hφ0 : φ.symm (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
        (X 0)) =
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) Ax /
        algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) D)
    (hφ1 : φ.symm (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
        (X 1)) =
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) Ay /
        algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) D)
    (hΨ0 : Ψ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)) =
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) P₁ /
        algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) Q)
    (hΨ1 : Ψ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1)) =
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) P₂ /
        algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) Q)
    (hF₁ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₁ =
      φ (sweepFieldEmbedding hwr hpar hu
        (Ψ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)))))
    (hF₂ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₂ =
      φ (sweepFieldEmbedding hwr hpar hu
        (Ψ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1)))))
    (hK : IsPlanarKellerPair F₁ F₂)
    {π : MvPolynomial (Fin 2) K} (hπ : Irreducible π)
    (hπ_not_gamma : ¬ (π ∣ X 0))
    (hπ_not_wronsk : ¬ (π ∣ Polynomial.aeval (X (1 : Fin 2))
      (u * v.derivative - v * u.derivative)))
    (m : ℕ) :
    π ^ m ∣ D ^ 3 * MvPolynomial.aeval ![sweepT₁ p u, sweepT₂ q v] (numJac Q P₁ P₂) ↔
      π ^ m ∣ (MvPolynomial.aeval ![sweepT₁ p u, sweepT₂ q v] Q) ^ 3 * numJac D Ax Ay := by
  rcases hK with ⟨κ, hκ⟩
  have hmaster := universal_twoSided_cremona_master_jacobian_identity
    hwr hpar hu φ Ψ hD hQ hφ0 hφ1 hΨ0 hΨ1 hF₁ hF₂ hκ
  have hrel_gW : IsRelPrime (π ^ m)
      (X 0 * Polynomial.aeval (X (1 : Fin 2)) (u * v.derivative - v * u.derivative)) := by
    refine IsRelPrime.pow_left ?_
    exact hπ.isRelPrime_iff_not_dvd.mpr (fun hdvd =>
      (hπ.prime.dvd_mul.mp hdvd).elim hπ_not_gamma hπ_not_wronsk)
  have hC_unit : IsUnit (MvPolynomial.C (↑κ : K) : MvPolynomial (Fin 2) K) :=
    ⟨Units.map MvPolynomial.C.toMonoidHom κ, rfl⟩
  have hrel_C : IsRelPrime (π ^ m) (MvPolynomial.C (↑κ : K)) := by
    refine IsRelPrime.pow_left ?_
    exact hπ.isRelPrime_iff_not_dvd.mpr
      (fun hdvd => hπ.not_isUnit (isUnit_of_dvd_unit hdvd hC_unit))
  constructor
  · intro hdvd_lhs
    have hdvd_rhs : π ^ m ∣ MvPolynomial.C (↑κ : K) *
        ((MvPolynomial.aeval ![sweepT₁ p u, sweepT₂ q v] Q) ^ 3 * numJac D Ax Ay) := by
      have : MvPolynomial.C (↑κ : K) *
          ((MvPolynomial.aeval ![sweepT₁ p u, sweepT₂ q v] Q) ^ 3 * numJac D Ax Ay) =
          D ^ 3 * MvPolynomial.aeval ![sweepT₁ p u, sweepT₂ q v] (numJac Q P₁ P₂) *
            (X 0 * Polynomial.aeval (X (1 : Fin 2)) (u * v.derivative - v * u.derivative)) := by
        rw [← mul_assoc (MvPolynomial.C (↑κ : K)), ← hmaster]
      rw [this]
      exact dvd_mul_of_dvd_left hdvd_lhs _
    exact hrel_C.dvd_of_dvd_mul_left hdvd_rhs
  · intro hdvd_rhs
    have hdvd_lhs : π ^ m ∣
        (X 0 * Polynomial.aeval (X (1 : Fin 2)) (u * v.derivative - v * u.derivative)) *
          (D ^ 3 * MvPolynomial.aeval ![sweepT₁ p u, sweepT₂ q v] (numJac Q P₁ P₂)) := by
      have : (X 0 * Polynomial.aeval (X (1 : Fin 2)) (u * v.derivative - v * u.derivative)) *
          (D ^ 3 * MvPolynomial.aeval ![sweepT₁ p u, sweepT₂ q v] (numJac Q P₁ P₂)) =
          MvPolynomial.C (↑κ : K) *
            ((MvPolynomial.aeval ![sweepT₁ p u, sweepT₂ q v] Q) ^ 3 * numJac D Ax Ay) := by
        rw [mul_comm, hmaster, mul_assoc]
      rw [this]
      exact dvd_mul_of_dvd_right hdvd_rhs _
    exact hrel_gW.dvd_of_dvd_mul_left hdvd_lhs

end PerFactorObliqueConstraints


/-! ### 3. Universal Sweep-Eliminant Integrality & Keller-Derivation Divisibility Law -/

section UniversalSweepEliminant

/-- Dual Keller derivation `D₀ = κ⁻¹ [·, F₂]`, defined over `[CommRing R]`. -/
noncomputable def kellerDualDerivation₀ {R : Type*} [CommRing R]
    (κ_inv : R) (F₂ : MvPolynomial (Fin 2) R) :
    Derivation R (MvPolynomial (Fin 2) R) (MvPolynomial (Fin 2) R) where
  toFun G := MvPolynomial.C κ_inv * jacobianBracket G F₂
  map_add' G₁ G₂ := by
    simp only [jacobianBracket, map_add]; ring
  map_smul' c G := by
    simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq,
      jacobianBracket, Derivation.leibniz, MvPolynomial.pderiv_C,
      Algebra.algebraMap_self, RingHom.id_apply]
    ring
  map_one_eq_zero' := by
    change MvPolynomial.C κ_inv * jacobianBracket 1 F₂ = 0
    simp [jacobianBracket]
  leibniz' G₁ G₂ := by
    change MvPolynomial.C κ_inv * jacobianBracket (G₁ * G₂) F₂ =
      G₁ * (MvPolynomial.C κ_inv * jacobianBracket G₂ F₂) +
      G₂ * (MvPolynomial.C κ_inv * jacobianBracket G₁ F₂)
    rw [jacobianBracket_mul_left]; ring

/-- Dual Keller derivation `D₁ = κ⁻¹ [F₁, ·]`, defined over `[CommRing R]`. -/
noncomputable def kellerDualDerivation₁ {R : Type*} [CommRing R]
    (κ_inv : R) (F₁ : MvPolynomial (Fin 2) R) :
    Derivation R (MvPolynomial (Fin 2) R) (MvPolynomial (Fin 2) R) where
  toFun G := MvPolynomial.C κ_inv * jacobianBracket F₁ G
  map_add' G₁ G₂ := by
    simp only [jacobianBracket, map_add]; ring
  map_smul' c G := by
    simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq,
      jacobianBracket, Derivation.leibniz, MvPolynomial.pderiv_C,
      Algebra.algebraMap_self, RingHom.id_apply]
    ring
  map_one_eq_zero' := by
    change MvPolynomial.C κ_inv * jacobianBracket F₁ 1 = 0
    simp [jacobianBracket]
  leibniz' G₁ G₂ := by
    change MvPolynomial.C κ_inv * jacobianBracket F₁ (G₁ * G₂) =
      G₁ * (MvPolynomial.C κ_inv * jacobianBracket F₁ G₂) +
      G₂ * (MvPolynomial.C κ_inv * jacobianBracket F₁ G₁)
    rw [jacobianBracket_mul_right]; ring

/-- Dual Keller derivation `D_j` (`j = 0`: `κ⁻¹ [·, F₂]`; `j = 1`: `κ⁻¹ [F₁, ·]`), defined over
`[CommRing R]` to avoid `Field → CommSemiring` diamond unification overhead. -/
noncomputable def kellerDualDerivation {R : Type*} [CommRing R]
    (κ_inv : R) (F₁ F₂ : MvPolynomial (Fin 2) R) (j : Fin 2) :
    Derivation R (MvPolynomial (Fin 2) R) (MvPolynomial (Fin 2) R) :=
  if j = 0 then kellerDualDerivation₀ κ_inv F₂ else kellerDualDerivation₁ κ_inv F₁

/-- **UFD Constant-Leading Integrality**:
If `z ∈ FractionRing (MvPolynomial (Fin 2) K)` satisfies `P.eval₂ algebraMap z = 0` for a
polynomial `P ∈ (MvPolynomial (Fin 2) K)[Z]` whose top coefficient `P.coeff P.natDegree` is a
nonzero scalar `C c` (`c ≠ 0`), then `z = algebraMap Z` for a polynomial `Z ∈ MvPolynomial (Fin 2) K`. -/
theorem exists_mvPoly_of_constant_leading_eval₂_eq_zero
    {K : Type*} [Field K]
    (P : Polynomial (MvPolynomial (Fin 2) K))
    {c : K} (hc : c ≠ 0)
    (hdeg : ∀ k > P.natDegree, P.coeff k = 0)
    (hlc : P.coeff P.natDegree = MvPolynomial.C c)
    {z : FractionRing (MvPolynomial (Fin 2) K)}
    (heval : P.eval₂ (algebraMap (MvPolynomial (Fin 2) K)
      (FractionRing (MvPolynomial (Fin 2) K))) z = 0) :
    ∃ Z : MvPolynomial (Fin 2) K,
      z = algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) Z ∧
      P.eval Z = 0 := by
  let am := algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 2) K)
    (FractionRing (MvPolynomial (Fin 2) K))
  let d := P.natDegree
  obtain ⟨A, B, hB_ne, hRel, hz_eq⟩ := exists_relPrime_div_rep z
  have hBF : am B ≠ 0 := fun h0 => hB_ne (hinj (h0.trans (map_zero am).symm))
  by_cases hd0 : d = 0
  · exfalso
    have hP_eq : P = Polynomial.C (MvPolynomial.C c) := by
      apply Polynomial.ext; intro k
      cases k with
      | zero =>
        rw [Polynomial.coeff_C]
        simpa [d, hd0] using hlc
      | succ k =>
        have hgt : k + 1 > P.natDegree := by omega
        rw [Polynomial.coeff_C, hdeg (k + 1) hgt]
        simp
    rw [hP_eq, Polynomial.eval₂_C] at heval
    exact MvPolynomial.C_ne_zero.mpr hc (hinj (heval.trans (map_zero am).symm))
  · have hcleared : am (∑ k ∈ Finset.range (d + 1), P.coeff k * A ^ k * B ^ (d - k)) = 0 := by
      have hBdF : (am B) ^ d ≠ 0 := pow_ne_zero d hBF
      have hsumF : (∑ k ∈ Finset.range (d + 1), am (P.coeff k) * z ^ k) * (am B) ^ d = 0 := by
        have h1 : P.eval₂ am z = ∑ k ∈ Finset.range (d + 1), am (P.coeff k) * z ^ k := by
          rw [Polynomial.eval₂_eq_sum_range]
        rw [← h1, heval, zero_mul]
      rw [← hsumF, Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl (fun k hk => ?_)
      have hk_le : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [hz_eq, div_pow, map_mul, map_mul, map_pow, map_pow]
      have hBkF : (am B) ^ k ≠ 0 := pow_ne_zero k hBF
      have hpow_split : (am B) ^ d = (am B) ^ k * (am B) ^ (d - k) := by
        rw [← pow_add, Nat.add_sub_of_le hk_le]
      rw [hpow_split]
      calc am (P.coeff k) * (am A) ^ k * (am B) ^ (d - k)
          = am (P.coeff k) * ((am A) ^ k / (am B) ^ k * ((am B) ^ k * (am B) ^ (d - k))) := by
            rw [← mul_assoc ((am A) ^ k / (am B) ^ k), div_mul_cancel₀ _ hBkF, mul_assoc]
        _ = am (P.coeff k) * ((am A) ^ k / (am B) ^ k) * ((am B) ^ k * (am B) ^ (d - k)) := by
            ring
    have hpoly0 : ∑ k ∈ Finset.range (d + 1), P.coeff k * A ^ k * B ^ (d - k) = 0 :=
      hinj (hcleared.trans (map_zero am).symm)
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, hlc] at hpoly0
    have hB_dvd_rest : B ∣ ∑ k ∈ Finset.range d, P.coeff k * A ^ k * B ^ (d - k) := by
      refine Finset.dvd_sum (fun k hk => ?_)
      have hk_lt : k < d := Finset.mem_range.mp hk
      have hpos : d - k = (d - k - 1) + 1 := by omega
      rw [hpos, pow_succ]
      exact ⟨P.coeff k * A ^ k * B ^ (d - k - 1), by ring⟩
    rcases hB_dvd_rest with ⟨S, hS⟩
    have hB_dvd_top : B ∣ MvPolynomial.C c * A ^ d :=
      ⟨-S, by linear_combination hpoly0 - hS⟩
    have hRel_Bd : IsRelPrime B (A ^ d) := hRel.symm.pow_right
    have hB_dvd_C : B ∣ MvPolynomial.C c := by
      rw [mul_comm] at hB_dvd_top
      exact hRel_Bd.dvd_of_dvd_mul_left hB_dvd_top
    have hC_unit : IsUnit (MvPolynomial.C c : MvPolynomial (Fin 2) K) :=
      ⟨Units.map MvPolynomial.C.toMonoidHom (Units.mk0 c hc), rfl⟩
    have hB_unit : IsUnit B := isUnit_of_dvd_unit hB_dvd_C hC_unit
    obtain ⟨b, hb_ne, rfl⟩ := exists_eq_C_of_isUnit_mvPoly hB_unit
    let Z : MvPolynomial (Fin 2) K := MvPolynomial.C b⁻¹ * A
    have hz_Z : z = am Z := by
      rw [hz_eq]
      dsimp only [Z]
      rw [map_mul]
      have hb_inv : (am (MvPolynomial.C b))⁻¹ = am (MvPolynomial.C b⁻¹) := by
        have hmul1 : am (MvPolynomial.C b) * am (MvPolynomial.C b⁻¹) = 1 := by
          rw [← map_mul, ← MvPolynomial.C_mul, mul_inv_cancel₀ hb_ne, map_one, map_one]
        exact inv_eq_of_mul_eq_one_right hmul1
      rw [div_eq_mul_inv, hb_inv, mul_comm]
    refine ⟨Z, hz_Z, ?_⟩
    apply hinj
    rw [map_zero, ← heval, hz_Z, Polynomial.eval_eq_sum_range, Polynomial.eval₂_eq_sum_range,
      map_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [map_mul, map_pow]

/-- Chain rule for applying a ring derivation `D : A → A` to a polynomial evaluation `Q.eval Z`. -/
theorem derivation_eval_poly {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    (D : Derivation R A A) (Q : Polynomial A) (Z : A) :
    D (Q.eval Z) =
      (∑ k ∈ Finset.range (Q.natDegree + 1), D (Q.coeff k) * Z ^ k) +
      Q.derivative.eval Z * D Z := by
  have hpow : ∀ (k : ℕ), D (Z ^ k) = (k : A) * Z ^ (k - 1) * D Z := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      cases k with
      | zero => simp
      | succ k =>
        rw [pow_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul, ih]
        have hsub : k + 1 - 1 = k := by omega
        have hsub2 : k + 1 + 1 - 1 = k + 1 := by omega
        rw [hsub, hsub2, pow_succ Z k]
        push_cast
        ring
  rw [Polynomial.eval_eq_sum_range, map_sum]
  have hderiv_eval : Q.derivative.eval Z * D Z =
      ∑ k ∈ Finset.range (Q.natDegree + 1), Q.coeff k * ((k : A) * Z ^ (k - 1) * D Z) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
    by_cases hd0 : Q.natDegree = 0
    · have hQC : Q = Polynomial.C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
      have hdQ0 : Q.derivative = 0 := by rw [hQC, Polynomial.derivative_C]
      simp [hd0, hdQ0]
    · have hdeg_lt : Q.derivative.natDegree < Q.natDegree := by
        have hle : Q.derivative.natDegree ≤ Q.natDegree - 1 := by
          refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (fun k hk => ?_)
          rw [Polynomial.coeff_derivative,
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
        omega
      rw [Polynomial.eval_eq_sum_range' hdeg_lt, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Polynomial.coeff_derivative]
      have hsub : k + 1 - 1 = k := by omega
      rw [hsub]
      push_cast
      ring
  rw [hderiv_eval, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hpow k]
  ring

/-- Homogenized univariate polynomial `∑_{k=0}^n (f.coeff k) · M^(n - k) · Z^k` in `A[Z]`
for any `f : Polynomial R` with `f.natDegree ≤ n` and `M ∈ A`. -/
noncomputable def homogPoly {R : Type*} [CommRing R]
    (n : ℕ) (f : Polynomial R) (M : MvPolynomial (Fin 2) R) :
    Polynomial (MvPolynomial (Fin 2) R) :=
  ∑ k ∈ Finset.range (n + 1),
    Polynomial.C (MvPolynomial.C (f.coeff k) * M ^ (n - k)) * Polynomial.X ^ k

/-- Universal cleared sweep eliminant `P(u₁, u₂, Z) ∈ (R[u₁, u₂])[Z]` of degree `d = (v p - u q).natDegree`:
`P(u₁, u₂, Z) = M^d g(Z / M) - R₁ M^(d - 1) v(Z / M) + R₂ M^(d - 1) u(Z / M)`. -/
noncomputable def sweepEliminant {R : Type*} [CommRing R]
    (p q u v : Polynomial R) (M R₁ R₂ : MvPolynomial (Fin 2) R) :
    Polynomial (MvPolynomial (Fin 2) R) :=
  let d := (v * p - u * q).natDegree
  homogPoly d (v * p - u * q) M -
    Polynomial.C R₁ * homogPoly (d - 1) v M +
    Polynomial.C R₂ * homogPoly (d - 1) u M

theorem homogPoly_eval₂_div {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (n : ℕ) (f : Polynomial R) (hdeg : f.natDegree ≤ n)
    (φ_hom : MvPolynomial (Fin 2) R →+* A)
    (hC : ∀ c : R, φ_hom (MvPolynomial.C c) = algebraMap R A c)
    {M : MvPolynomial (Fin 2) R} (w_val : A) :
    (homogPoly n f M).eval₂ φ_hom (φ_hom M * w_val) =
      (φ_hom M) ^ n * Polynomial.aeval w_val f := by
  unfold homogPoly
  rw [Polynomial.eval₂_finsetSum]
  have haeval : Polynomial.aeval w_val f =
      ∑ k ∈ Finset.range (n + 1), algebraMap R A (f.coeff k) * w_val ^ k := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range' (algebraMap R A) (Nat.lt_succ_of_le hdeg)]
  rw [haeval, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow,
    map_mul, map_pow, hC, mul_pow]
  have hpow : (φ_hom M) ^ (n - k) * (φ_hom M) ^ k = (φ_hom M) ^ n := by
    rw [← pow_add, Nat.sub_add_cancel hk_le]
  calc (algebraMap R A (f.coeff k) * (φ_hom M) ^ (n - k)) * ((φ_hom M) ^ k * w_val ^ k)
      = ((φ_hom M) ^ (n - k) * (φ_hom M) ^ k) * (algebraMap R A (f.coeff k) * w_val ^ k) := by
        ring
    _ = (φ_hom M) ^ n * (algebraMap R A (f.coeff k) * w_val ^ k) := by rw [hpow]

theorem derivative_homogPoly_eval₂_div {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (n : ℕ) (hn : 1 ≤ n) (f : Polynomial R) (hdeg : f.natDegree ≤ n)
    (φ_hom : MvPolynomial (Fin 2) R →+* A)
    (hC : ∀ c : R, φ_hom (MvPolynomial.C c) = algebraMap R A c)
    {M : MvPolynomial (Fin 2) R} (w_val : A) :
    (homogPoly n f M).derivative.eval₂ φ_hom (φ_hom M * w_val) =
      (φ_hom M) ^ (n - 1) * Polynomial.aeval w_val f.derivative := by
  unfold homogPoly
  rw [map_sum, Polynomial.eval₂_finsetSum, Finset.sum_range_succ']
  have h0 : Polynomial.derivative
      (Polynomial.C (MvPolynomial.C (f.coeff 0) * M ^ (n - 0)) * Polynomial.X ^ 0) = 0 := by
    simp only [pow_zero, mul_one, Polynomial.derivative_C]
  rw [h0, Polynomial.eval₂_zero, add_zero]
  have hcast_k1 : ∀ k : ℕ, algebraMap R A (k + 1 : R) = ((k + 1 : ℕ) : A) := fun k => by
    rw [map_add, map_natCast, map_one]; push_cast; rfl
  have haeval_d : Polynomial.aeval w_val f.derivative =
      ∑ k ∈ Finset.range n, algebraMap R A (f.coeff (k + 1)) * ((k + 1 : ℕ) : A) * w_val ^ k := by
    by_cases hf0 : f.derivative = 0
    · have hsum0 : ∑ k ∈ Finset.range n,
          algebraMap R A (f.coeff (k + 1)) * ((k + 1 : ℕ) : A) * w_val ^ k = 0 := by
        refine Finset.sum_eq_zero (fun k _ => ?_)
        have hc0 : f.derivative.coeff k = 0 := by simp [hf0]
        rw [Polynomial.coeff_derivative] at hc0
        have hcast : algebraMap R A (f.coeff (k + 1)) * ((k + 1 : ℕ) : A) =
            algebraMap R A (f.coeff (k + 1) * (k + 1 : R)) := by
          rw [map_mul, hcast_k1]
        rw [hcast, hc0, map_zero, zero_mul]
      rw [hf0, map_zero, hsum0]
    · have hdeg_d : f.derivative.natDegree < n := by
        have hle := Polynomial.natDegree_derivative_le f
        by_cases hfn0 : f.natDegree = 0
        · exfalso
          exact hf0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero hfn0, Polynomial.derivative_C])
        · omega
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range' (algebraMap R A) hdeg_d]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Polynomial.coeff_derivative, map_mul, hcast_k1]
  rw [haeval_d, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hk_lt : k < n := Finset.mem_range.mp hk
  have hd_term : Polynomial.derivative
      (Polynomial.C (MvPolynomial.C (f.coeff (k + 1)) * M ^ (n - (k + 1))) *
        Polynomial.X ^ (k + 1)) =
      Polynomial.C (MvPolynomial.C (f.coeff (k + 1)) * M ^ (n - (k + 1)) *
        ((k + 1 : ℕ) : MvPolynomial (Fin 2) R)) * Polynomial.X ^ k := by
    rw [Polynomial.derivative_C_mul_X_pow]
    simp [Polynomial.C_mul, mul_assoc]
  rw [hd_term, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow,
    map_mul, map_mul, map_pow, map_natCast, hC, mul_pow]
  have hpow : (φ_hom M) ^ (n - (k + 1)) * (φ_hom M) ^ k = (φ_hom M) ^ (n - 1) := by
    rw [← pow_add]
    congr 1
    omega
  calc (algebraMap R A (f.coeff (k + 1)) * (φ_hom M) ^ (n - (k + 1)) * ((k + 1 : ℕ) : A)) *
        ((φ_hom M) ^ k * w_val ^ k)
      = ((φ_hom M) ^ (n - (k + 1)) * (φ_hom M) ^ k) *
          (algebraMap R A (f.coeff (k + 1)) * ((k + 1 : ℕ) : A) * w_val ^ k) := by ring
    _ = (φ_hom M) ^ (n - 1) *
          (algebraMap R A (f.coeff (k + 1)) * ((k + 1 : ℕ) : A) * w_val ^ k) := by rw [hpow]

theorem sweepEliminant_coeff_high {R : Type*} [CommRing R]
    (p q u v : Polynomial R) (M R₁ R₂ : MvPolynomial (Fin 2) R)
    {k : ℕ} (hk : (v * p - u * q).natDegree < k) :
    (sweepEliminant p q u v M R₁ R₂).coeff k = 0 := by
  let d := (v * p - u * q).natDegree
  have hhom_zero : ∀ (n : ℕ) (f : Polynomial R), n < k → (homogPoly n f M).coeff k = 0 := by
    intro n f hnk
    unfold homogPoly
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero (fun j hj => ?_)
    have hj_lt : j < k := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hnk
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    simp [Ne.symm (ne_of_lt hj_lt)]
  unfold sweepEliminant
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
  rw [hhom_zero d _ hk, hhom_zero (d - 1) _ (by omega), hhom_zero (d - 1) _ (by omega)]
  simp

theorem sweepEliminant_coeff_top {K : Type*} [Field K] [CharZero K]
    {p q u v : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0)
    (M R₁ R₂ : MvPolynomial (Fin 2) K) :
    let d := (v * p - u * q).natDegree
    1 ≤ d ∧ (v * p - u * q).leadingCoeff ≠ 0 ∧
      (sweepEliminant p q u v M R₁ R₂).coeff d =
        MvPolynomial.C (v * p - u * q).leadingCoeff := by
  intro d
  obtain ⟨hg_ne, hgt⟩ := natDegree_sub_mul_gt_max_of_wronskian hwr hpar hu
  have hd_pos : 1 ≤ d := by dsimp [d]; omega
  have hlc_ne : (v * p - u * q).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg_ne
  refine ⟨hd_pos, hlc_ne, ?_⟩
  have hlow_zero : ∀ (f : Polynomial K), (homogPoly (d - 1) f M).coeff d = 0 := by
    intro f
    unfold homogPoly
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero (fun j hj => ?_)
    have hj_lt : j < d := by
      have := Finset.mem_range.mp hj
      omega
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    simp [Ne.symm (ne_of_lt hj_lt)]
  unfold sweepEliminant
  change (homogPoly d (v * p - u * q) M -
    Polynomial.C R₁ * homogPoly (d - 1) v M +
    Polynomial.C R₂ * homogPoly (d - 1) u M).coeff d = _
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
    hlow_zero, mul_zero, sub_zero, add_zero]
  unfold homogPoly
  rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single d]
  · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    simp only [↓reduceIte, mul_one, Nat.sub_self, pow_zero]
    rfl
  · intro j _ hjd
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    simp [Ne.symm hjd]
  · intro hnot
    exfalso; exact hnot (Finset.mem_range.mpr (Nat.lt_succ_self d))

/-- **Universal Sweep-Eliminant Integrality, Pullback Identity & Keller-Derivation Divisibility**:
For **every** non-collinear sweep `(p, q, u, v)`, **every** `φ, Ψ ∈ Cr₂(K)` (with
`Ψ⁻¹ = (R₁ / M, R₂ / M)`, `M ≠ 0`), and **every** planar Keller pair `(F₁, F₂)` realizing
`F = Ψ ∘ T ∘ Φ`:
1. `M(F₁, F₂) · φ(w) = algebraMap Z` for a polynomial `Z ∈ K[x, y]` satisfying
   `(P.map (aeval ![F₁, F₂])).eval Z = 0`;
2. `φ⁻¹(P_Z(F₁, F₂, Z)) = - φ⁻¹(M(F₁, F₂))^(d - 1) · γ (u v' - v u')(w)`;
3. `P_Z(F₁, F₂, Z) ≠ 0`, `algebraMap (P_Z(F₁, F₂, Z)) ∉ kellerSubfield F₁ F₂`, and
   `¬ IsUnit (P_Z(F₁, F₂, Z))`;
4. `P_Z(F₁, F₂, Z)` divides `∑ k ∈ range (P.natDegree + 1), (pderiv j (P.coeff k))(F₁, F₂) * Z ^ k`
   in `K[x, y]` for both `j = 0` and `j = 1`. -/
theorem universal_sweepEliminant_integrality_and_derivation_dvd
    {K : Type*} [Field K] [CharZero K]
    {p q u v : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0)
    (φ Ψ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    {M R₁ R₂ F₁ F₂ : MvPolynomial (Fin 2) K}
    (hM : M ≠ 0)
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
        (Ψ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1)))))
    (hK : IsPlanarKellerPair F₁ F₂) :
    let am := algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
    let evF := (MvPolynomial.aeval ![F₁, F₂]).toRingHom
    let P := sweepEliminant p q u v M R₁ R₂
    let d := (v * p - u * q).natDegree
    ∃ Z : MvPolynomial (Fin 2) K,
      am (MvPolynomial.aeval ![F₁, F₂] M) * φ (am (X 1)) = am Z ∧
      (P.map evF).eval Z = 0 ∧
      φ.symm (am ((P.derivative.map evF).eval Z)) =
        - (φ.symm (am (MvPolynomial.aeval ![F₁, F₂] M))) ^ (d - 1) *
          am (X 0 * Polynomial.aeval (X (1 : Fin 2)) (u * v.derivative - v * u.derivative)) ∧
      (P.derivative.map evF).eval Z ≠ 0 ∧
      am ((P.derivative.map evF).eval Z) ∉ kellerSubfield F₁ F₂ ∧
      ¬ IsUnit ((P.derivative.map evF).eval Z) ∧
      (∀ j : Fin 2,
        (P.derivative.map evF).eval Z ∣
          ∑ k ∈ Finset.range (P.natDegree + 1),
            MvPolynomial.aeval ![F₁, F₂] (pderiv j (P.coeff k)) * Z ^ k) := by
  intro am evF P d
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 2) K)
    (FractionRing (MvPolynomial (Fin 2) K))
  obtain ⟨_, hgt⟩ := natDegree_sub_mul_gt_max_of_wronskian hwr hpar hu
  obtain ⟨hd_pos, hlc_ne, hP_top⟩ := sweepEliminant_coeff_top hwr hpar hu M R₁ R₂
  have hMF_ne : MvPolynomial.aeval ![F₁, F₂] M ≠ 0 :=
    fun h0 => hM (aeval_injective_of_isPlanarKellerPair hK (h0.trans (map_zero _).symm))
  have hMFF_ne : am (MvPolynomial.aeval ![F₁, F₂] M) ≠ 0 :=
    fun h0 => hMF_ne (hinj (h0.trans (map_zero am).symm))
  have hφ_iota_poly : ∀ G : MvPolynomial (Fin 2) K,
      φ (sweepFieldEmbedding hwr hpar hu (Ψ (am G))) = am (MvPolynomial.aeval ![F₁, F₂] G) := by
    let hom1 : MvPolynomial (Fin 2) K →ₐ[K] FractionRing (MvPolynomial (Fin 2) K) :=
      φ.toAlgHom.comp ((sweepFieldEmbedding hwr hpar hu).comp
        (Ψ.toAlgHom.comp (IsScalarTower.toAlgHom K (MvPolynomial (Fin 2) K)
          (FractionRing (MvPolynomial (Fin 2) K)))))
    let hom2 : MvPolynomial (Fin 2) K →ₐ[K] FractionRing (MvPolynomial (Fin 2) K) :=
      (IsScalarTower.toAlgHom K (MvPolynomial (Fin 2) K)
        (FractionRing (MvPolynomial (Fin 2) K))).comp (MvPolynomial.aeval ![F₁, F₂])
    have heq : hom1 = hom2 := by
      apply MvPolynomial.algHom_ext; intro i
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
      · simpa [hom1, hom2, am] using hF₁.symm
      · simpa [hom1, hom2, am] using hF₂.symm
    exact fun G => congrArg (fun ψ => ψ G) heq
  have hφ_T₁ : φ (am (sweepT₁ p u)) =
      am (MvPolynomial.aeval ![F₁, F₂] R₁) / am (MvPolynomial.aeval ![F₁, F₂] M) := by
    have h1 : am (sweepT₁ p u) = sweepFieldEmbedding hwr hpar hu (am (X 0)) := by
      dsimp [am]; rw [sweepFieldEmbedding_algebraMap]; simp
    have h2 : am (X 0) = Ψ (am R₁ / am M) := by
      apply Ψ.symm.injective
      rw [AlgEquiv.symm_apply_apply, hΨ_inv0]
    rw [h1, h2, map_div₀, map_div₀, map_div₀, hφ_iota_poly, hφ_iota_poly]
  have hφ_T₂ : φ (am (sweepT₂ q v)) =
      am (MvPolynomial.aeval ![F₁, F₂] R₂) / am (MvPolynomial.aeval ![F₁, F₂] M) := by
    have h1 : am (sweepT₂ q v) = sweepFieldEmbedding hwr hpar hu (am (X 1)) := by
      dsimp [am]; rw [sweepFieldEmbedding_algebraMap]; simp
    have h2 : am (X 1) = Ψ (am R₂ / am M) := by
      apply Ψ.symm.injective
      rw [AlgEquiv.symm_apply_apply, hΨ_inv1]
    rw [h1, h2, map_div₀, map_div₀, map_div₀, hφ_iota_poly, hφ_iota_poly]
  let z_val : FractionRing (MvPolynomial (Fin 2) K) :=
    am (MvPolynomial.aeval ![F₁, F₂] M) * φ (am (X 1))
  let φ_hom : MvPolynomial (Fin 2) K →+* FractionRing (MvPolynomial (Fin 2) K) :=
    am.comp evF
  have hφ_hom_C : ∀ c : K, φ_hom (MvPolynomial.C c) = algebraMap K _ c := by
    intro c
    change am (MvPolynomial.aeval ![F₁, F₂] (MvPolynomial.C c)) = _
    rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
      IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 2) K), MvPolynomial.algebraMap_eq]
  have hdu : u.natDegree ≤ d - 1 := by
    have : u.natDegree < d := lt_of_le_of_lt (le_max_left _ _) hgt
    omega
  have hdv : v.natDegree ≤ d - 1 := by
    have : v.natDegree < d := lt_of_le_of_lt (le_max_right _ _) hgt
    omega
  have hX1_aeval : ∀ f : Polynomial K,
      Polynomial.aeval (φ (am (X 1))) f = φ (am (Polynomial.aeval (X (1 : Fin 2)) f)) := by
    intro f
    let p1 : Polynomial K →ₐ[K] FractionRing (MvPolynomial (Fin 2) K) :=
      Polynomial.aeval (φ (am (X 1)))
    let p2 : Polynomial K →ₐ[K] FractionRing (MvPolynomial (Fin 2) K) :=
      φ.toAlgHom.comp ((IsScalarTower.toAlgHom K (MvPolynomial (Fin 2) K)
        (FractionRing (MvPolynomial (Fin 2) K))).comp
          (Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) K)))
    have hp : p1 = p2 := by apply Polynomial.algHom_ext; simp [p1, p2, am]
    exact congrArg (fun ψ => ψ f) hp
  let PF : Polynomial (MvPolynomial (Fin 2) K) := P.map evF
  have hPF_eval₂ : PF.eval₂ am z_val = 0 := by
    rw [Polynomial.eval₂_map]
    change P.eval₂ φ_hom (φ_hom M * φ (am (X 1))) = 0
    unfold P sweepEliminant
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
      Polynomial.eval₂_C]
    rw [homogPoly_eval₂_div d (v * p - u * q) (le_refl _) φ_hom hφ_hom_C,
      homogPoly_eval₂_div (d - 1) v hdv φ_hom hφ_hom_C,
      homogPoly_eval₂_div (d - 1) u hdu φ_hom hφ_hom_C,
      hX1_aeval, hX1_aeval, hX1_aeval]
    have hMd : (φ_hom M) ^ d = (φ_hom M) * (φ_hom M) ^ (d - 1) := by
      have : d = 1 + (d - 1) := by omega
      nth_rw 1 [this]
      rw [pow_add, pow_one]
    have hR1 : φ_hom R₁ = φ (am (sweepT₁ p u)) * φ_hom M := by
      dsimp [φ_hom, evF]; rw [hφ_T₁, div_mul_cancel₀ _ hMFF_ne]
    have hR2 : φ_hom R₂ = φ (am (sweepT₂ q v)) * φ_hom M := by
      dsimp [φ_hom, evF]; rw [hφ_T₂, div_mul_cancel₀ _ hMFF_ne]
    rw [hMd, hR1, hR2]
    have hrel_gw : Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) K) (v * p - u * q) -
        sweepT₁ p u * Polynomial.aeval (X (1 : Fin 2)) v +
        sweepT₂ q v * Polynomial.aeval (X (1 : Fin 2)) u = 0 := by
      simp only [sweepT₁, sweepT₂, map_sub, map_mul]
      ring
    calc φ_hom M * (φ_hom M) ^ (d - 1) * φ (am (Polynomial.aeval (X 1) (v * p - u * q))) -
          φ (am (sweepT₁ p u)) * φ_hom M *
            ((φ_hom M) ^ (d - 1) * φ (am (Polynomial.aeval (X 1) v))) +
          φ (am (sweepT₂ q v)) * φ_hom M *
            ((φ_hom M) ^ (d - 1) * φ (am (Polynomial.aeval (X 1) u)))
        = (φ_hom M) * (φ_hom M) ^ (d - 1) *
            φ (am (Polynomial.aeval (X 1) (v * p - u * q) -
              sweepT₁ p u * Polynomial.aeval (X 1) v +
              sweepT₂ q v * Polynomial.aeval (X 1) u)) := by
          simp only [map_add, map_sub, map_mul]; ring
      _ = 0 := by rw [hrel_gw, map_zero, map_zero, mul_zero]
  have hPF_top : PF.coeff d = MvPolynomial.C (v * p - u * q).leadingCoeff := by
    dsimp [PF]
    rw [Polynomial.coeff_map, hP_top]
    change MvPolynomial.aeval ![F₁, F₂] (MvPolynomial.C (v * p - u * q).leadingCoeff) = _
    rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
  have hPF_high : ∀ k > d, PF.coeff k = 0 := by
    intro k hk
    dsimp [PF]
    rw [Polynomial.coeff_map, sweepEliminant_coeff_high p q u v M R₁ R₂ hk, map_zero]
  have hPF_deg : PF.natDegree = d := by
    apply le_antisymm
    · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (fun k hk => hPF_high k hk)
    · exact Polynomial.le_natDegree_of_ne_zero
        (hPF_top ▸ MvPolynomial.C_ne_zero.mpr hlc_ne)
  obtain ⟨Z, hz_eq, hPF_Z⟩ := exists_mvPoly_of_constant_leading_eval₂_eq_zero PF hlc_ne
    (fun k hk => hPF_high k (by rw [← hPF_deg]; exact hk))
    (by rw [hPF_deg]; exact hPF_top) hPF_eval₂
  have hd_pull : φ.symm (am ((P.derivative.map evF).eval Z)) =
      - (φ.symm (am (MvPolynomial.aeval ![F₁, F₂] M))) ^ (d - 1) *
        am (X 0 * Polynomial.aeval (X (1 : Fin 2)) (u * v.derivative - v * u.derivative)) := by
    have ham_eval : am ((P.derivative.map evF).eval Z) = P.derivative.eval₂ φ_hom z_val := by
      rw [← Polynomial.eval₂_map, hz_eq, Polynomial.eval_eq_sum_range,
        Polynomial.eval₂_eq_sum_range, map_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [map_mul, map_pow]
    rw [ham_eval]
    change φ.symm (P.derivative.eval₂ φ_hom (φ_hom M * φ (am (X 1)))) = _
    unfold P sweepEliminant
    simp only [Polynomial.derivative_add, Polynomial.derivative_sub,
      Polynomial.derivative_C_mul, Polynomial.eval₂_add, Polynomial.eval₂_sub,
      Polynomial.eval₂_mul, Polynomial.eval₂_C]
    have hd_ge2 : 2 ≤ d := by
      by_cases hdu0 : u.natDegree = 0
      · have hu_const : u = Polynomial.C (u.coeff 0) :=
          Polynomial.eq_C_of_natDegree_eq_zero hdu0
        have hu_d0 : u.derivative = 0 := by rw [hu_const, Polynomial.derivative_C]
        have hW_ne := velocity_wronskian_ne_zero hwr hpar hu
        rw [hu_d0, mul_zero, sub_zero] at hW_ne
        have hv'_ne : v.derivative ≠ 0 := right_ne_zero_of_mul hW_ne
        have hv_pos : 1 ≤ v.natDegree :=
          (natDegree_and_leadingCoeff_derivative_of_ne_zero hv'_ne).1
        have : v.natDegree < d := lt_of_le_of_lt (le_max_right _ _) hgt
        omega
      · have : u.natDegree < d := lt_of_le_of_lt (le_max_left _ _) hgt
        omega
    have hd1_pos : 1 ≤ d - 1 := by omega
    rw [derivative_homogPoly_eval₂_div d hd_pos (v * p - u * q) (le_refl _) φ_hom hφ_hom_C,
      derivative_homogPoly_eval₂_div (d - 1) hd1_pos v hdv φ_hom hφ_hom_C,
      derivative_homogPoly_eval₂_div (d - 1) hd1_pos u hdu φ_hom hφ_hom_C,
      hX1_aeval, hX1_aeval, hX1_aeval]
    have hMd1 : (φ_hom M) ^ (d - 1) = (φ_hom M) * (φ_hom M) ^ (d - 1 - 1) := by
      have : d - 1 = 1 + (d - 1 - 1) := by omega
      nth_rw 1 [this]
      rw [pow_add, pow_one]
    have hR1 : φ_hom R₁ = φ (am (sweepT₁ p u)) * φ_hom M := by
      dsimp [φ_hom, evF]; rw [hφ_T₁, div_mul_cancel₀ _ hMFF_ne]
    have hR2 : φ_hom R₂ = φ (am (sweepT₂ q v)) * φ_hom M := by
      dsimp [φ_hom, evF]; rw [hφ_T₂, div_mul_cancel₀ _ hMFF_ne]
    have hg_deriv : (v * p - u * q).derivative = v.derivative * p - u.derivative * q := by
      rw [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_mul]
      linear_combination hpar
    have hderiv_gw :
        Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) K) (v * p - u * q).derivative -
          sweepT₁ p u * Polynomial.aeval (X (1 : Fin 2)) v.derivative +
          sweepT₂ q v * Polynomial.aeval (X (1 : Fin 2)) u.derivative =
        - (X 0 * Polynomial.aeval (X (1 : Fin 2)) (u * v.derivative - v * u.derivative)) := by
      rw [hg_deriv]
      simp only [sweepT₁, sweepT₂, map_sub, map_mul]
      ring
    have hinside :
        (φ_hom M) ^ (d - 1) * φ (am (Polynomial.aeval (X 1) (v * p - u * q).derivative)) -
          φ_hom R₁ * ((φ_hom M) ^ (d - 1 - 1) * φ (am (Polynomial.aeval (X 1) v.derivative))) +
          φ_hom R₂ * ((φ_hom M) ^ (d - 1 - 1) * φ (am (Polynomial.aeval (X 1) u.derivative))) =
        (φ_hom M) ^ (d - 1) *
          φ (am (- (X 0 * Polynomial.aeval (X (1 : Fin 2))
            (u * v.derivative - v * u.derivative)))) := by
      rw [← hderiv_gw, hR1, hR2, hMd1]
      simp only [map_add, map_sub, map_mul]
      ring
    rw [hinside, map_mul, map_pow, AlgEquiv.symm_apply_apply, map_neg]
    dsimp [φ_hom, evF]
    ring
  have hS_eq : kellerSubfield F₁ F₂ =
      Subfield.map φ.toRingEquiv.toRingHom (tangentSweepSubfield p q u v) :=
    kellerSubfield_eq_map_sweepSubfield_of_twoSided_cremona hwr hpar hu φ Ψ hF₁ hF₂
  have hW_ne := velocity_wronskian_ne_zero hwr hpar hu
  have hgW_ne : (X 0 * Polynomial.aeval (X (1 : Fin 2))
      (u * v.derivative - v * u.derivative) : MvPolynomial (Fin 2) K) ≠ 0 :=
    mul_ne_zero (MvPolynomial.X_ne_zero 0)
      (fun h0 => hW_ne (aeval_X_one_injective (h0.trans (map_zero _).symm)))
  have hgWF_ne : am (X 0 * Polynomial.aeval (X (1 : Fin 2))
      (u * v.derivative - v * u.derivative)) ≠ 0 :=
    fun h0 => hgW_ne (hinj (h0.trans (map_zero am).symm))
  have hMF_symm_ne : φ.symm (am (MvPolynomial.aeval ![F₁, F₂] M)) ≠ 0 :=
    fun h0 => hMFF_ne (φ.symm.injective (h0.trans (map_zero _).symm))
  have hPZ_ne : (P.derivative.map evF).eval Z ≠ 0 := by
    intro h0
    have := hd_pull
    rw [h0, map_zero, map_zero] at this
    exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero (d - 1) hMF_symm_ne)) hgWF_ne this.symm
  have hPZ_not_mem : am ((P.derivative.map evF).eval Z) ∉ kellerSubfield F₁ F₂ := by
    intro hmem
    rw [hS_eq] at hmem
    rcases hmem with ⟨z_s, hz_s, hz_eq_PZ⟩
    have hsymm_eq : φ.symm (am ((P.derivative.map evF).eval Z)) = z_s := by
      rw [← hz_eq_PZ]; exact φ.symm_apply_apply z_s
    have hMF_mem_K : am (MvPolynomial.aeval ![F₁, F₂] M) ∈ kellerSubfield F₁ F₂ :=
      (mem_kellerSubfield_iff hK _).mpr ⟨M, 1, one_ne_zero, by dsimp [am]; simp⟩
    rw [hS_eq] at hMF_mem_K
    rcases hMF_mem_K with ⟨z_M, hz_M, hz_M_eq⟩
    have hsymm_M : φ.symm (am (MvPolynomial.aeval ![F₁, F₂] M)) = z_M := by
      rw [← hz_M_eq]; exact φ.symm_apply_apply z_M
    have hz_M_ne : z_M ≠ 0 := hsymm_M ▸ hMF_symm_ne
    have hgW_mem : am (X 0 * Polynomial.aeval (X (1 : Fin 2))
        (u * v.derivative - v * u.derivative)) ∈ tangentSweepSubfield p q u v := by
      have hdiv_eq : am (X 0 * Polynomial.aeval (X (1 : Fin 2))
          (u * v.derivative - v * u.derivative)) = - z_s / z_M ^ (d - 1) := by
        rw [← hsymm_eq, ← hsymm_M, hd_pull]
        have hpow_ne : z_M ^ (d - 1) ≠ 0 := pow_ne_zero (d - 1) hz_M_ne
        rw [← hsymm_M] at hpow_ne
        field_simp [hpow_ne]
      rw [hdiv_eq]
      exact Subfield.div_mem _ (Subfield.neg_mem _ hz_s) (Subfield.pow_mem _ hz_M (d - 1))
    have heven := even_gammaValuation_of_mem_sweepSubfield hwr hpar hu hgW_mem hgWF_ne
    have hval1 : gammaValuation (am (X 0 * Polynomial.aeval (X (1 : Fin 2))
        (u * v.derivative - v * u.derivative))) = 1 := by
      rw [gammaValuation_algebraMap hgW_ne,
        gammaOrdPoly_mul (MvPolynomial.X_ne_zero 0)
          (fun h0 => hW_ne (aeval_X_one_injective (h0.trans (map_zero _).symm))),
        gammaOrdPoly_X_zero]
      have hW_ev : evalGammaZero
          (Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) K)
            (u * v.derivative - v * u.derivative)) ≠ 0 := by
        have h : evalGammaZero
            (Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) K)
              (u * v.derivative - v * u.derivative)) = u * v.derivative - v * u.derivative := by
          let p1 : Polynomial K →ₐ[K] Polynomial K :=
            evalGammaZero.comp (Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) K))
          let p2 : Polynomial K →ₐ[K] Polynomial K := AlgHom.id K (Polynomial K)
          have hp : p1 = p2 := by apply Polynomial.algHom_ext; simp [p1, p2, evalGammaZero]
          exact congrArg (fun ψ => ψ (u * v.derivative - v * u.derivative)) hp
        rw [h]; exact hW_ne
      rw [(evalGammaZero_ne_zero_iff_gammaOrdPoly_eq_zero.mp hW_ev).2]
      norm_num
    rw [hval1] at heven
    rcases heven with ⟨m, hm⟩
    omega
  have hPZ_not_unit : ¬ IsUnit ((P.derivative.map evF).eval Z) := by
    intro hunit
    obtain ⟨c_u, _, hc_u_eq⟩ := exists_eq_C_of_isUnit_mvPoly hunit
    apply hPZ_not_mem
    rw [hc_u_eq]
    exact (mem_kellerSubfield_iff hK _).mpr
      ⟨(MvPolynomial.C c_u : MvPolynomial (Fin 2) K), 1, one_ne_zero, by dsimp [am]; simp⟩
  rcases hK with ⟨κ, hκ⟩
  let κ_inv : K := ↑κ⁻¹
  let D_keller := kellerDualDerivation κ_inv F₁ F₂
  have hD_aeval : ∀ (j : Fin 2) (Q_base : MvPolynomial (Fin 2) K),
      D_keller j (MvPolynomial.aeval ![F₁, F₂] Q_base) =
        MvPolynomial.aeval ![F₁, F₂] (pderiv j Q_base) := by
    intro j Q_base
    have hC_cancel :
        (MvPolynomial.C κ_inv : MvPolynomial (Fin 2) K) * MvPolynomial.C (↑κ : K) = 1 := by
      rw [← MvPolynomial.C_mul]
      change (MvPolynomial.C ((↑κ⁻¹ : K) * (↑κ : K)) : MvPolynomial (Fin 2) K) = 1
      rw [Units.inv_mul, map_one]
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
    · change MvPolynomial.C κ_inv * jacobianBracket (MvPolynomial.aeval ![F₁, F₂] Q_base) F₂ = _
      rw [jacobianBracket_X_right, hκ, ← mul_assoc, mul_comm (MvPolynomial.C κ_inv),
        mul_assoc, hC_cancel, mul_one]
    · change MvPolynomial.C κ_inv * jacobianBracket F₁ (MvPolynomial.aeval ![F₁, F₂] Q_base) = _
      rw [jacobianBracket_X_left, hκ, ← mul_assoc, mul_comm (MvPolynomial.C κ_inv),
        mul_assoc, hC_cancel, mul_one]
  have hdvd_j : ∀ j : Fin 2,
      (P.derivative.map evF).eval Z ∣
        ∑ k ∈ Finset.range (P.natDegree + 1),
          MvPolynomial.aeval ![F₁, F₂] (pderiv j (P.coeff k)) * Z ^ k := by
    intro j
    have hDZ0 : D_keller j (PF.eval Z) = 0 := by rw [hPF_Z, map_zero]
    rw [derivation_eval_poly (D_keller j) PF Z] at hDZ0
    have hPF_deriv : PF.derivative = P.derivative.map evF :=
      Polynomial.derivative_map P evF
    have hP_deg_eq : P.natDegree = d := by
      apply le_antisymm
      · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
          (fun k hk => sweepEliminant_coeff_high p q u v M R₁ R₂ hk)
      · exact Polynomial.le_natDegree_of_ne_zero
          (hP_top ▸ MvPolynomial.C_ne_zero.mpr hlc_ne)
    rw [hPF_deriv, hPF_deg, ← hP_deg_eq] at hDZ0
    have hsum_eq :
        ∑ k ∈ Finset.range (P.natDegree + 1), D_keller j (PF.coeff k) * Z ^ k =
        ∑ k ∈ Finset.range (P.natDegree + 1),
          MvPolynomial.aeval ![F₁, F₂] (pderiv j (P.coeff k)) * Z ^ k := by
      refine Finset.sum_congr rfl (fun k _ => ?_)
      dsimp [PF, evF]
      rw [Polynomial.coeff_map]
      change D_keller j (MvPolynomial.aeval ![F₁, F₂] (P.coeff k)) * Z ^ k = _
      rw [hD_aeval]
    rw [hsum_eq] at hDZ0
    exact ⟨- D_keller j Z, by linear_combination hDZ0⟩
  exact ⟨Z, hz_eq, hPF_Z, hd_pull, hPZ_ne, hPZ_not_mem, hPZ_not_unit, hdvd_j⟩

/-- **Zero-Dimensional Singular-Locus Sweep-Eliminant Exclusion (Arbitrary Pre-Cremona `φ ∈ Cr₂(L)`)**:
Over an algebraically closed field `L` of characteristic zero, if the cleared sweep eliminant
`P(u₁, u₂, Z)` and its three partial derivatives `(P, P_Z, P_{u₁}, P_{u₂})` generate nonzero
univariate eliminants `f₁(u₁) ≠ 0` and `f₂(u₂) ≠ 0` in `(L[u₁, u₂])[Z]` (i.e. the singular locus
of `{P = 0} ⊂ 𝔸³` is zero-dimensional over `𝔸²_{(u₁, u₂)}`), then `F = Ψ ∘ T ∘ Φ` is **never** a
planar Keller pair for **any** `φ ∈ Cr₂(L)`. -/
theorem not_isPlanarKellerPair_of_zeroDim_sweepEliminant_arbitrary_preCremona
    {L : Type*} [Field L] [CharZero L] [IsAlgClosed L]
    {p q u v : Polynomial L}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0)
    (φ Ψ : FractionRing (MvPolynomial (Fin 2) L) ≃ₐ[L] FractionRing (MvPolynomial (Fin 2) L))
    {M R₁ R₂ : MvPolynomial (Fin 2) L}
    (hM : M ≠ 0)
    (hΨ_inv0 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
        (X 0)) =
      algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) R₁ /
        algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) M)
    (hΨ_inv1 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
        (X 1)) =
      algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) R₂ /
        algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) M)
    {A₀ A_Z A₁ A₂ B₀ B_Z B₁ B₂ : Polynomial (MvPolynomial (Fin 2) L)}
    {f₁ f₂ : Polynomial L} (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0)
    (helim₁ :
      let P := sweepEliminant p q u v M R₁ R₂
      let P₁ : Polynomial (MvPolynomial (Fin 2) L) :=
        ∑ k ∈ Finset.range (P.natDegree + 1),
          Polynomial.C (MvPolynomial.pderiv (R := L) (0 : Fin 2) (P.coeff k)) * Polynomial.X ^ k
      let P₂ : Polynomial (MvPolynomial (Fin 2) L) :=
        ∑ k ∈ Finset.range (P.natDegree + 1),
          Polynomial.C (MvPolynomial.pderiv (R := L) (1 : Fin 2) (P.coeff k)) * Polynomial.X ^ k
      A₀ * P + A_Z * P.derivative + A₁ * P₁ + A₂ * P₂ =
        Polynomial.C (Polynomial.aeval (X (0 : Fin 2)) f₁))
    (helim₂ :
      let P := sweepEliminant p q u v M R₁ R₂
      let P₁ : Polynomial (MvPolynomial (Fin 2) L) :=
        ∑ k ∈ Finset.range (P.natDegree + 1),
          Polynomial.C (MvPolynomial.pderiv (R := L) (0 : Fin 2) (P.coeff k)) * Polynomial.X ^ k
      let P₂ : Polynomial (MvPolynomial (Fin 2) L) :=
        ∑ k ∈ Finset.range (P.natDegree + 1),
          Polynomial.C (MvPolynomial.pderiv (R := L) (1 : Fin 2) (P.coeff k)) * Polynomial.X ^ k
      B₀ * P + B_Z * P.derivative + B₁ * P₁ + B₂ * P₂ =
        Polynomial.C (Polynomial.aeval (X (1 : Fin 2)) f₂))
    {F₁ F₂ : MvPolynomial (Fin 2) L}
    (hF₁ : algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) F₁ =
      φ (sweepFieldEmbedding hwr hpar hu
        (Ψ (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 0)))))
    (hF₂ : algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) F₂ =
      φ (sweepFieldEmbedding hwr hpar hu
        (Ψ (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 1))))) :
    ¬ IsPlanarKellerPair F₁ F₂ := by
  intro hK
  let evF : MvPolynomial (Fin 2) L →+* MvPolynomial (Fin 2) L :=
    (MvPolynomial.aeval (R := L) ![F₁, F₂]).toRingHom
  let P := sweepEliminant p q u v M R₁ R₂
  obtain ⟨Z, _, hPF_Z, _, hPZ_ne, _, hPZ_not_unit, hdvd_j⟩ :=
    universal_sweepEliminant_integrality_and_derivation_dvd
      hwr hpar hu φ Ψ hM hΨ_inv0 hΨ_inv1 hF₁ hF₂ hK
  obtain ⟨ϖ, hϖ_irr, hϖ_dvd_PZ⟩ := WfDvdMonoid.exists_irreducible_factor hPZ_not_unit hPZ_ne
  let P_j : Fin 2 → Polynomial (MvPolynomial (Fin 2) L) := fun j =>
    ∑ k ∈ Finset.range (P.natDegree + 1),
      Polynomial.C (MvPolynomial.pderiv (R := L) j (P.coeff k)) * Polynomial.X ^ k
  have heval_Pj : ∀ j : Fin 2, ((P_j j).map evF).eval Z =
      ∑ k ∈ Finset.range (P.natDegree + 1),
        MvPolynomial.aeval ![F₁, F₂] (pderiv j (P.coeff k)) * Z ^ k := by
    intro j
    dsimp [P_j]
    rw [Polynomial.map_sum, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rfl
  have hϖ_Pj : ∀ j : Fin 2, ϖ ∣ ((P_j j).map evF).eval Z := fun j => by
    rw [heval_Pj]
    exact dvd_trans hϖ_dvd_PZ (hdvd_j j)
  have haeval_comp0 : MvPolynomial.aeval ![F₁, F₂]
      ((Polynomial.aeval (X (0 : Fin 2) : MvPolynomial (Fin 2) L)) f₁) =
      Polynomial.aeval F₁ f₁ := by
    let p1 : Polynomial L →ₐ[L] MvPolynomial (Fin 2) L :=
      (MvPolynomial.aeval ![F₁, F₂]).comp
        (Polynomial.aeval (X (0 : Fin 2) : MvPolynomial (Fin 2) L))
    let p2 : Polynomial L →ₐ[L] MvPolynomial (Fin 2) L := Polynomial.aeval F₁
    have hp : p1 = p2 := by apply Polynomial.algHom_ext; simp [p1, p2]
    exact congrArg (fun ψ => ψ f₁) hp
  have haeval_comp1 : MvPolynomial.aeval ![F₁, F₂]
      ((Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) L)) f₂) =
      Polynomial.aeval F₂ f₂ := by
    let p1 : Polynomial L →ₐ[L] MvPolynomial (Fin 2) L :=
      (MvPolynomial.aeval ![F₁, F₂]).comp
        (Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) L))
    let p2 : Polynomial L →ₐ[L] MvPolynomial (Fin 2) L := Polynomial.aeval F₂
    have hp : p1 = p2 := by apply Polynomial.algHom_ext; simp [p1, p2]
    exact congrArg (fun ψ => ψ f₂) hp
  have hϖ_f1 : ϖ ∣ Polynomial.aeval F₁ f₁ := by
    have hmap1 := congrArg (fun Q => (Q.map evF).eval Z) helim₁
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] at hmap1
    change ((A₀.map evF).eval Z) * ((P.map evF).eval Z) +
        ((A_Z.map evF).eval Z) * ((P.derivative.map evF).eval Z) +
        ((A₁.map evF).eval Z) * (((P_j 0).map evF).eval Z) +
        ((A₂.map evF).eval Z) * (((P_j 1).map evF).eval Z) =
      MvPolynomial.aeval ![F₁, F₂]
        ((Polynomial.aeval (X (0 : Fin 2) : MvPolynomial (Fin 2) L)) f₁) at hmap1
    rw [haeval_comp0, hPF_Z, mul_zero, zero_add] at hmap1
    rw [← hmap1]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right hϖ_dvd_PZ _)
      (dvd_mul_of_dvd_right (hϖ_Pj 0) _)) (dvd_mul_of_dvd_right (hϖ_Pj 1) _)
  have hϖ_f2 : ϖ ∣ Polynomial.aeval F₂ f₂ := by
    have hmap2 := congrArg (fun Q => (Q.map evF).eval Z) helim₂
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] at hmap2
    change ((B₀.map evF).eval Z) * ((P.map evF).eval Z) +
        ((B_Z.map evF).eval Z) * ((P.derivative.map evF).eval Z) +
        ((B₁.map evF).eval Z) * (((P_j 0).map evF).eval Z) +
        ((B₂.map evF).eval Z) * (((P_j 1).map evF).eval Z) =
      MvPolynomial.aeval ![F₁, F₂]
        ((Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) L)) f₂) at hmap2
    rw [haeval_comp1, hPF_Z, mul_zero, zero_add] at hmap2
    rw [← hmap2]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right hϖ_dvd_PZ _)
      (dvd_mul_of_dvd_right (hϖ_Pj 0) _)) (dvd_mul_of_dvd_right (hϖ_Pj 1) _)
  obtain ⟨α, hϖ_α⟩ := exists_dvd_sub_C_of_prime_dvd_aeval hϖ_irr.prime hf₁ hϖ_f1
  obtain ⟨β, hϖ_β⟩ := exists_dvd_sub_C_of_prime_dvd_aeval hϖ_irr.prime hf₂ hϖ_f2
  have hϖ_jb := dvd_jacobianBracket_of_dvd_sub_C hϖ_α hϖ_β
  rcases hK with ⟨κ, hκ⟩
  rw [hκ] at hϖ_jb
  exact hϖ_irr.not_isUnit (isUnit_of_dvd_unit hϖ_jb ⟨Units.map MvPolynomial.C.toMonoidHom κ, rfl⟩)

end UniversalSweepEliminant


/-! ### 4. Unconditional Exclusion of Arbitrary Pre-Cremona `φ ∈ Cr₂(K)` × Projective Post-Cremona
`Ψ ∈ Aut(𝔸²_K) ∘ PGL₃(K)` & Strict Separation Witness -/

section ProjectivePostCremonaExclusion

private theorem exists_list_linear_factorization_algClosed
    {L : Type*} [Field L] [IsAlgClosed L]
    (f : Polynomial L) (hf : f ≠ 0) :
    ∃ S : List L,
      S.length = f.natDegree ∧
      f = Polynomial.C f.leadingCoeff *
        (S.map (fun β => Polynomial.X - Polynomial.C β)).prod := by
  induction hn : f.natDegree using Nat.strong_induction_on generalizing f with
  | h n ih =>
    by_cases hdeg0 : f.degree = 0
    · have hfC : f = Polynomial.C (f.coeff 0) := Polynomial.eq_C_of_degree_eq_zero hdeg0
      have hnd0 : f.natDegree = 0 := by rw [hfC, Polynomial.natDegree_C]
      refine ⟨[], by simp [← hn, hnd0], ?_⟩
      rw [List.map_nil, List.prod_nil, mul_one]
      nth_rw 1 [hfC]
      rw [Polynomial.leadingCoeff, hnd0]
    · obtain ⟨β, hβ⟩ := IsAlgClosed.exists_root f hdeg0
      obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.mpr hβ
      have hQ_ne : Q ≠ 0 := fun h0 => hf (by simp [hQ, h0])
      have hX_ne : (Polynomial.X - Polynomial.C β : Polynomial L) ≠ 0 :=
        Polynomial.X_sub_C_ne_zero β
      have hnd : f.natDegree = 1 + Q.natDegree := by
        rw [hQ, Polynomial.natDegree_mul hX_ne hQ_ne, Polynomial.natDegree_X_sub_C]
      obtain ⟨S', hS'_len, hQ_eq⟩ := ih Q.natDegree (by rw [← hn, hnd]; omega) Q hQ_ne rfl
      have hlc : f.leadingCoeff = Q.leadingCoeff := by
        rw [hQ, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X_sub_C, one_mul]
      refine ⟨β :: S', ?_, ?_⟩
      · simp [hS'_len]; omega
      · rw [List.map_cons, List.prod_cons, hlc, hQ]
        nth_rw 1 [hQ_eq]
        ring

/-- Explicit bivariate homogenization `∑_{k=0}^n f_k A^(n - k) B^k` in `MvPolynomial (Fin 2) R`. -/
noncomputable def bivHomog {R : Type*} [CommRing R]
    (n : ℕ) (f : Polynomial R) (A B : MvPolynomial (Fin 2) R) :
    MvPolynomial (Fin 2) R :=
  ∑ k ∈ Finset.range (n + 1), MvPolynomial.C (f.coeff k) * A ^ (n - k) * B ^ k

private theorem homogPoly_X0_map_eval {R : Type*} [CommRing R]
    (n : ℕ) (f : Polynomial R) (F₁ F₂ Z : MvPolynomial (Fin 2) R) :
    ((homogPoly n f (X 0)).map (MvPolynomial.aeval (R := R) ![F₁, F₂]).toRingHom).eval Z =
      bivHomog n f F₁ Z := by
  unfold homogPoly bivHomog
  rw [Polynomial.map_sum, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  change MvPolynomial.aeval ![F₁, F₂] (MvPolynomial.C (f.coeff k) * (X 0) ^ (n - k)) * Z ^ k = _
  simp [map_mul, map_pow, MvPolynomial.algebraMap_eq]

private theorem derivative_homogPoly_X0_map_eval {R : Type*} [CommRing R]
    (n : ℕ) (hn : 1 ≤ n) (f : Polynomial R) (F₁ F₂ Z : MvPolynomial (Fin 2) R) :
    ((homogPoly n f (X 0)).derivative.map
        (MvPolynomial.aeval (R := R) ![F₁, F₂]).toRingHom).eval Z =
      bivHomog (n - 1) f.derivative F₁ Z := by
  unfold homogPoly bivHomog
  rw [map_sum, Polynomial.map_sum, Polynomial.eval_finsetSum, Finset.sum_range_succ']
  have h0 : (((Polynomial.C (MvPolynomial.C (f.coeff 0) * (X (0 : Fin 2)) ^ (n - 0)) *
      Polynomial.X ^ 0).derivative).map
        (MvPolynomial.aeval (R := R) ![F₁, F₂]).toRingHom).eval Z = 0 := by
    simp only [pow_zero, mul_one, Polynomial.derivative_C, Polynomial.map_zero,
      Polynomial.eval_zero]
  rw [h0, add_zero]
  have hsub : n - 1 + 1 = n := by omega
  rw [hsub]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hk_lt : k < n := Finset.mem_range.mp hk
  have hd_term : Polynomial.derivative
      (Polynomial.C (MvPolynomial.C (f.coeff (k + 1)) * (X (0 : Fin 2)) ^ (n - (k + 1))) *
        Polynomial.X ^ (k + 1)) =
      Polynomial.C (MvPolynomial.C (f.coeff (k + 1)) * (X (0 : Fin 2)) ^ (n - (k + 1)) *
        ((k + 1 : ℕ) : MvPolynomial (Fin 2) R)) * Polynomial.X ^ k := by
    rw [Polynomial.derivative_C_mul_X_pow]
    simp [Polynomial.C_mul, mul_assoc]
  rw [hd_term, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.coeff_derivative]
  change MvPolynomial.aeval ![F₁, F₂]
      (MvPolynomial.C (f.coeff (k + 1)) * (X 0) ^ (n - (k + 1)) * ((k + 1 : ℕ) : MvPolynomial (Fin 2) R)) *
      Z ^ k = _
  have hexp : n - (k + 1) = n - 1 - k := by omega
  simp only [map_mul, map_pow, map_add, map_natCast, map_one, MvPolynomial.aeval_C,
    MvPolynomial.algebraMap_eq, MvPolynomial.aeval_X, Matrix.cons_val_zero, hexp]
  push_cast
  ring

private theorem bivHomog_mul_scale {R : Type*} [CommRing R]
    (n : ℕ) (f : Polynomial R) (G₀ G₁ W₁ : MvPolynomial (Fin 2) R) :
    bivHomog n f (G₀ * G₁) (G₁ * W₁) = G₁ ^ n * bivHomog n f G₀ W₁ := by
  unfold bivHomog
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [mul_pow, mul_pow]
  have hpow : G₁ ^ (n - k) * G₁ ^ k = G₁ ^ n := by
    rw [← pow_add, Nat.sub_add_cancel hk_le]
  calc MvPolynomial.C (f.coeff k) * (G₀ ^ (n - k) * G₁ ^ (n - k)) * (G₁ ^ k * W₁ ^ k)
      = (G₁ ^ (n - k) * G₁ ^ k) * (MvPolynomial.C (f.coeff k) * G₀ ^ (n - k) * W₁ ^ k) := by
        ring
    _ = G₁ ^ n * (MvPolynomial.C (f.coeff k) * G₀ ^ (n - k) * W₁ ^ k) := by rw [hpow]

private theorem bivHomog_eval_frac {L : Type*} [Field L]
    (n : ℕ) (f : Polynomial L) (hdeg : f.natDegree ≤ n)
    {G₀ : MvPolynomial (Fin 2) L} (hG₀ : G₀ ≠ 0) (W₁ : MvPolynomial (Fin 2) L) :
    let am := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
    am (bivHomog n f G₀ W₁) = (am G₀) ^ n * Polynomial.aeval (am W₁ / am G₀) f := by
  intro am
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 2) L)
    (FractionRing (MvPolynomial (Fin 2) L))
  have hG₀F : am G₀ ≠ 0 := fun h0 => hG₀ (hinj (h0.trans (map_zero am).symm))
  unfold bivHomog
  rw [map_sum, Polynomial.aeval_def,
    Polynomial.eval₂_eq_sum_range' (algebraMap L _) (Nat.lt_succ_of_le hdeg), Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hG₀kF : (am G₀) ^ k ≠ 0 := pow_ne_zero k hG₀F
  have hC : am (MvPolynomial.C (f.coeff k)) = algebraMap L _ (f.coeff k) := by
    rw [IsScalarTower.algebraMap_apply L (MvPolynomial (Fin 2) L), MvPolynomial.algebraMap_eq]
  rw [map_mul, map_mul, map_pow, map_pow, hC, div_pow]
  have hsplit : (am G₀) ^ n = (am G₀) ^ (n - k) * (am G₀) ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hk_le]
  rw [hsplit]
  calc algebraMap L _ (f.coeff k) * (am G₀) ^ (n - k) * (am W₁) ^ k
      = (am G₀) ^ (n - k) * (algebraMap L _ (f.coeff k) *
          ((am W₁) ^ k / (am G₀) ^ k * (am G₀) ^ k)) := by
        rw [div_mul_cancel₀ _ hG₀kF]; ring
    _ = (am G₀) ^ (n - k) * (am G₀) ^ k *
          (algebraMap L _ (f.coeff k) * ((am W₁) ^ k / (am G₀) ^ k)) := by ring

private theorem bivHomog_mod_linear {R : Type*} [CommRing R]
    (n : ℕ) (f : Polynomial R) (hdeg : f.natDegree ≤ n)
    (G₀ W₁ : MvPolynomial (Fin 2) R) (β : R) :
    (W₁ - MvPolynomial.C β * G₀) ∣
      (bivHomog n f G₀ W₁ - MvPolynomial.C (f.eval β) * G₀ ^ n) := by
  unfold bivHomog
  have heval : MvPolynomial.C (f.eval β) * G₀ ^ n =
      ∑ k ∈ Finset.range (n + 1),
        MvPolynomial.C (f.coeff k) * G₀ ^ (n - k) * (MvPolynomial.C β * G₀) ^ k := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [map_mul, map_pow, mul_pow]
    have hpow : G₀ ^ (n - k) * G₀ ^ k = G₀ ^ n := by
      rw [← pow_add, Nat.sub_add_cancel hk_le]
    calc MvPolynomial.C (f.coeff k) * (MvPolynomial.C β) ^ k * G₀ ^ n
        = MvPolynomial.C (f.coeff k) * (MvPolynomial.C β) ^ k * (G₀ ^ (n - k) * G₀ ^ k) := by
          rw [hpow]
      _ = MvPolynomial.C (f.coeff k) * G₀ ^ (n - k) * ((MvPolynomial.C β) ^ k * G₀ ^ k) := by
          ring
  rw [heval, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum (fun k _ => ?_)
  have hsub_eq :
      MvPolynomial.C (f.coeff k) * G₀ ^ (n - k) * W₁ ^ k -
        MvPolynomial.C (f.coeff k) * G₀ ^ (n - k) * (MvPolynomial.C β * G₀) ^ k =
      MvPolynomial.C (f.coeff k) * G₀ ^ (n - k) * (W₁ ^ k - (MvPolynomial.C β * G₀) ^ k) := by
    ring
  rw [hsub_eq]
  exact dvd_mul_of_dvd_right (sub_dvd_pow_sub_pow W₁ (MvPolynomial.C β * G₀) k) _

private theorem totalDegree_jacobianBracket_le {L : Type*} [Field L]
    {A B : MvPolynomial (Fin 2) L}
    (hA : 1 ≤ A.totalDegree) (hB : 1 ≤ B.totalDegree) :
    (jacobianBracket A B).totalDegree ≤ A.totalDegree + B.totalDegree - 2 := by
  have hpA : ∀ i : Fin 2, (pderiv i A).totalDegree ≤ A.totalDegree - 1 := fun i => by
    by_cases h0 : pderiv i A = 0
    · simp [h0]
    · have := totalDegree_pderiv_lt_of_ne_zero h0; omega
  have hpB : ∀ i : Fin 2, (pderiv i B).totalDegree ≤ B.totalDegree - 1 := fun i => by
    by_cases h0 : pderiv i B = 0
    · simp [h0]
    · have := totalDegree_pderiv_lt_of_ne_zero h0; omega
  unfold jacobianBracket
  refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le ?_ ?_)
  · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    have h1 := hpA 0; have h2 := hpB 1; omega
  · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    have h1 := hpA 1; have h2 := hpB 0; omega

private theorem bivHomog_linear_list_prod {L : Type*} [Field L]
    (n : ℕ) (c : L) (S : List L) (hlen : S.length ≤ n)
    {G₀ : MvPolynomial (Fin 2) L} (hG₀ : G₀ ≠ 0) (W₁ : MvPolynomial (Fin 2) L) :
    bivHomog n (Polynomial.C c * (S.map (fun β => Polynomial.X - Polynomial.C β)).prod) G₀ W₁ =
      MvPolynomial.C c * G₀ ^ (n - S.length) *
        (S.map (fun β => W₁ - MvPolynomial.C β * G₀)).prod := by
  let am := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 2) L)
    (FractionRing (MvPolynomial (Fin 2) L))
  have hG₀F : am G₀ ≠ 0 := fun h0 => hG₀ (hinj (h0.trans (map_zero am).symm))
  have hprod_info : ∀ T : List L,
      (T.map (fun β => Polynomial.X - Polynomial.C β)).prod ≠ 0 ∧
      (T.map (fun β => Polynomial.X - Polynomial.C β)).prod.natDegree = T.length := by
    intro T
    induction T with
    | nil => simp
    | cons β S' ih =>
      rw [List.map_cons, List.prod_cons, List.length_cons]
      have hX : (Polynomial.X - Polynomial.C β : Polynomial L) ≠ 0 :=
        Polynomial.X_sub_C_ne_zero β
      refine ⟨mul_ne_zero hX ih.1, ?_⟩
      rw [Polynomial.natDegree_mul hX ih.1, Polynomial.natDegree_X_sub_C, ih.2]
      omega
  have hdeg_prod : (S.map (fun β => Polynomial.X - Polynomial.C β)).prod.natDegree = S.length :=
    (hprod_info S).2
  have hdeg_f :
      (Polynomial.C c * (S.map (fun β => Polynomial.X - Polynomial.C β)).prod).natDegree ≤ n := by
    refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
    omega
  apply hinj
  rw [bivHomog_eval_frac n _ hdeg_f hG₀ W₁, map_mul, Polynomial.aeval_C]
  have hlist_eval : ∀ T : List L,
      (am G₀) ^ T.length *
        Polynomial.aeval (am W₁ / am G₀)
          (T.map (fun β => Polynomial.X - Polynomial.C β)).prod =
      am ((T.map (fun β => W₁ - MvPolynomial.C β * G₀)).prod) := by
    intro T
    induction T with
    | nil => simp
    | cons β S' ih =>
      rw [List.length_cons, List.map_cons, List.prod_cons, List.map_cons, List.prod_cons,
        pow_succ, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, map_mul, ← ih]
      have hCβ : algebraMap L (FractionRing (MvPolynomial (Fin 2) L)) β =
          am (MvPolynomial.C β) := by
        rw [IsScalarTower.algebraMap_apply L (MvPolynomial (Fin 2) L), MvPolynomial.algebraMap_eq]
      rw [hCβ, map_sub, map_mul]
      have hstep : am G₀ * (am W₁ / am G₀ - am (MvPolynomial.C β)) =
          am W₁ - am (MvPolynomial.C β) * am G₀ := by
        rw [mul_sub, mul_div_cancel₀ _ hG₀F]; ring
      linear_combination
        (Polynomial.aeval (am W₁ / am G₀)
          (S'.map (fun β => Polynomial.X - Polynomial.C β)).prod) *
          (am G₀) ^ S'.length * hstep
  have hCc : algebraMap L (FractionRing (MvPolynomial (Fin 2) L)) c = am (MvPolynomial.C c) := by
    rw [IsScalarTower.algebraMap_apply L (MvPolynomial (Fin 2) L), MvPolynomial.algebraMap_eq]
  have hsplit : (am G₀) ^ n = (am G₀) ^ (n - S.length) * (am G₀) ^ S.length := by
    rw [← pow_add, Nat.sub_add_cancel hlen]
  rw [hCc, hsplit, map_mul, map_mul, map_pow]
  calc (am G₀) ^ (n - S.length) * (am G₀) ^ S.length *
        (am (MvPolynomial.C c) *
          Polynomial.aeval (am W₁ / am G₀)
            (S.map (fun β => Polynomial.X - Polynomial.C β)).prod)
      = am (MvPolynomial.C c) * (am G₀) ^ (n - S.length) *
          ((am G₀) ^ S.length *
            Polynomial.aeval (am W₁ / am G₀)
              (S.map (fun β => Polynomial.X - Polynomial.C β)).prod) := by ring
    _ = am (MvPolynomial.C c) * (am G₀) ^ (n - S.length) *
          am ((S.map (fun β => W₁ - MvPolynomial.C β * G₀)).prod) := by rw [hlist_eval S]

private theorem no_cubic_projective_jacobian_eq
    {L : Type*} [Field L] [CharZero L] [IsAlgClosed L]
    {p q u₀ v₀ au bv : Polynomial L}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v₀ = q.derivative * u₀)
    (hu₀ : u₀ ≠ 0) (hbez : au * u₀ + bv * v₀ = 1)
    (hd3 : (v₀ * p - u₀ * q).natDegree = 3)
    {G₀ G₁ W₁ : MvPolynomial (Fin 2) L}
    (hG₀_ne : G₀ ≠ 0) (hG₀_nu : ¬ IsUnit G₀)
    (hrel_G₀W₁ : IsRelPrime G₀ W₁)
    {c μ_c : L} (hμ : μ_c ≠ 0)
    (hF₂_elim :
      MvPolynomial.C c * bivHomog 2 u₀ G₀ W₁ =
        G₁ * bivHomog 4 ((u₀ * v₀.derivative - v₀ * u₀.derivative) * p) G₀ W₁ -
          bivHomog 3 (u₀ * v₀.derivative - v₀ * u₀.derivative) G₀ W₁)
    (hJB :
      jacobianBracket G₀ W₁ =
        MvPolynomial.C μ_c *
          bivHomog 4 ((u₀ * v₀.derivative - v₀ * u₀.derivative) * p) G₀ W₁)
    (hRHS_ne : bivHomog 4 ((u₀ * v₀.derivative - v₀ * u₀.derivative) * p) G₀ W₁ ≠ 0) :
    False := by
  let W₀ := u₀ * v₀.derivative - v₀ * u₀.derivative
  let g := v₀ * p - u₀ * q
  let f := W₀ * p
  have hW₀_ne : W₀ ≠ 0 := velocity_wronskian_ne_zero hwr hpar hu₀
  have hgd3 : g.natDegree = 3 := hd3
  have hp'_ne : p.derivative ≠ 0 := fun h0 => hwr (by rw [h0]; simp)
  have hp_ne : p ≠ 0 := fun h0 => hp'_ne (by rw [h0, Polynomial.derivative_zero])
  have hp_deg_pos : 1 ≤ p.natDegree :=
    (natDegree_and_leadingCoeff_derivative_of_ne_zero hp'_ne).1
  have hf_ne : f ≠ 0 := mul_ne_zero hW₀_ne hp_ne
  have hf_deg_pos : 1 ≤ f.natDegree := by
    dsimp [f]; rw [Polynomial.natDegree_mul hW₀_ne hp_ne]; omega
  obtain ⟨_, hgt⟩ := natDegree_sub_mul_gt_max_of_wronskian hwr hpar hu₀
  have hdu₀ : u₀.natDegree ≤ 2 := by
    have : u₀.natDegree < g.natDegree := lt_of_le_of_lt (le_max_left _ _) hgt
    omega
  have hg_deriv : g.derivative = v₀.derivative * p - u₀.derivative * q := by
    dsimp [g]
    rw [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_mul]
    linear_combination hpar
  have hf_eq_ug : f = u₀ * g.derivative - u₀.derivative * g := by
    dsimp [f, W₀, g]; rw [hg_deriv]; ring
  have hgd_deg : g.derivative.natDegree ≤ 2 := by
    have := Polynomial.natDegree_derivative_le g; omega
  have hf_deg_le4 : f.natDegree ≤ 4 := by
    rw [hf_eq_ug]
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
    · refine le_trans (Polynomial.natDegree_mul_le) ?_; omega
    · by_cases hu'0 : u₀.derivative = 0
      · simp [hu'0]
      · have hu'_deg : u₀.derivative.natDegree ≤ 1 := by
          have := (natDegree_and_leadingCoeff_derivative_of_ne_zero hu'0).1
          have := Polynomial.natDegree_derivative_le u₀
          omega
        refine le_trans (Polynomial.natDegree_mul_le) ?_; omega
  have hJB_ne : jacobianBracket G₀ W₁ ≠ 0 := by
    rw [hJB]; exact mul_ne_zero (MvPolynomial.C_ne_zero.mpr hμ) hRHS_ne
  have hδ₀_pos : 1 ≤ G₀.totalDegree := by
    by_contra hle
    have h0 := Nat.eq_zero_of_not_pos hle
    have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
    have hc0 : G₀.coeff 0 ≠ 0 := fun h => hG₀_ne (by rw [hC, h, map_zero])
    exact hG₀_nu (hC ▸ ⟨Units.map MvPolynomial.C.toMonoidHom (Units.mk0 _ hc0), rfl⟩)
  let R : L → MvPolynomial (Fin 2) L := fun β => W₁ - MvPolynomial.C β * G₀
  have hJB_R : ∀ β : L, jacobianBracket G₀ (R β) = jacobianBracket G₀ W₁ := fun β => by
    dsimp [R]
    unfold jacobianBracket
    simp only [map_sub, Derivation.leibniz, MvPolynomial.pderiv_C,
      Algebra.smul_def, Algebra.algebraMap_self, RingHom.id_apply]
    ring
  have hR_info : ∀ β : L, R β ≠ 0 ∧ 1 ≤ (R β).totalDegree := fun β => by
    have hne : R β ≠ 0 := fun h0 => by
      have := hJB_R β; rw [h0] at this
      simp [jacobianBracket] at this
      exact hJB_ne this.symm
    refine ⟨hne, ?_⟩
    by_contra hle
    have h0 := Nat.eq_zero_of_not_pos hle
    have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
    have := hJB_R β; rw [hC] at this
    simp [jacobianBracket] at this
    exact hJB_ne this.symm
  obtain ⟨S, hS_len, hf_prod⟩ := exists_list_linear_factorization_algClosed f hf_ne
  have hS_pos : 1 ≤ S.length := by omega
  have hS_le4 : S.length ≤ 4 := by omega
  have hlc_f_ne : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf_ne
  have hRHS_prod :
      MvPolynomial.C μ_c * bivHomog 4 f G₀ W₁ =
        MvPolynomial.C (μ_c * f.leadingCoeff) * G₀ ^ (4 - S.length) * (S.map R).prod := by
    have h1 := bivHomog_linear_list_prod 4 f.leadingCoeff S hS_le4 hG₀_ne W₁
    rw [← hf_prod] at h1
    rw [h1, map_mul]; ring
  have htd_pow_G₀ : ∀ m : ℕ, G₀ ^ m ≠ 0 ∧ (G₀ ^ m).totalDegree = m * G₀.totalDegree := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ]
      refine ⟨mul_ne_zero ih.1 hG₀_ne, ?_⟩
      rw [MvPolynomial.totalDegree_mul_of_isDomain ih.1 hG₀_ne, ih.2]
      ring
  have htd_list_R : ∀ T : List L,
      (T.map R).prod ≠ 0 ∧
      ((T.map R).prod).totalDegree = (T.map (fun β => (R β).totalDegree)).sum := by
    intro T
    induction T with
    | nil => simp
    | cons β T' ih =>
      rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons]
      refine ⟨mul_ne_zero (hR_info β).1 ih.1, ?_⟩
      rw [MvPolynomial.totalDegree_mul_of_isDomain (hR_info β).1 ih.1, ih.2]
  have htd_RHS :
      (jacobianBracket G₀ W₁).totalDegree =
        (4 - S.length) * G₀.totalDegree + (S.map (fun β => (R β).totalDegree)).sum := by
    rw [hJB, show bivHomog 4 ((u₀ * v₀.derivative - v₀ * u₀.derivative) * p) G₀ W₁ =
        bivHomog 4 f G₀ W₁ from rfl, hRHS_prod]
    have hC_ne : (MvPolynomial.C (μ_c * f.leadingCoeff) : MvPolynomial (Fin 2) L) ≠ 0 :=
      MvPolynomial.C_ne_zero.mpr (mul_ne_zero hμ hlc_f_ne)
    have hCG_ne :
        MvPolynomial.C (μ_c * f.leadingCoeff) * G₀ ^ (4 - S.length) ≠ 0 :=
      mul_ne_zero hC_ne (htd_pow_G₀ (4 - S.length)).1
    rw [MvPolynomial.totalDegree_mul_of_isDomain hCG_ne (htd_list_R S).1,
      MvPolynomial.totalDegree_mul_of_isDomain hC_ne (htd_pow_G₀ (4 - S.length)).1,
      MvPolynomial.totalDegree_C, zero_add, (htd_pow_G₀ (4 - S.length)).2, (htd_list_R S).2]
  cases S with
  | nil => simp at hS_pos
  | cons β₁ S' =>
    by_cases hlen3 : (β₁ :: S').length ≤ 3
    · have hJB_le := totalDegree_jacobianBracket_le hδ₀_pos (hR_info β₁).2
      rw [hJB_R β₁, htd_RHS, List.map_cons, List.sum_cons] at hJB_le
      have hrem_nonneg : 0 ≤ (S'.map (fun β => (R β).totalDegree)).sum := Nat.zero_le _
      have hcoeff_ge : 1 ≤ 4 - (β₁ :: S').length := by omega
      have hmul_ge : G₀.totalDegree ≤ (4 - (β₁ :: S').length) * G₀.totalDegree := by
        nlinarith
      omega
    · have hlen4 : (β₁ :: S').length = 4 := by omega
      by_cases hex_ne : ∃ β₂ ∈ S', β₂ ≠ β₁
      · rcases hex_ne with ⟨β₂, hβ₂_mem, hβ₂_ne⟩
        rcases List.append_of_mem hβ₂_mem with ⟨L₁, L₂, rfl⟩
        have hsum_ge :
            (R β₁).totalDegree + (R β₂).totalDegree ≤
              ((β₁ :: (L₁ ++ β₂ :: L₂)).map (fun β => (R β).totalDegree)).sum := by
          simp only [List.map_cons, List.map_append, List.sum_cons, List.sum_append]
          omega
        have hG₀_diff :
            G₀ = MvPolynomial.C (β₂ - β₁)⁻¹ * (R β₁ - R β₂) := by
          have hne_sub : β₂ - β₁ ≠ 0 := sub_ne_zero.mpr hβ₂_ne
          dsimp [R]
          calc G₀ = MvPolynomial.C ((β₂ - β₁)⁻¹ * (β₂ - β₁)) * G₀ := by
                rw [inv_mul_cancel₀ hne_sub, map_one, one_mul]
            _ = MvPolynomial.C (β₂ - β₁)⁻¹ *
                  ((W₁ - MvPolynomial.C β₁ * G₀) - (W₁ - MvPolynomial.C β₂ * G₀)) := by
                simp only [map_mul, map_sub]; ring
        have hδ₀_le_max : G₀.totalDegree ≤ max (R β₁).totalDegree (R β₂).totalDegree := by
          have h1 : G₀.totalDegree ≤ (R β₁ - R β₂).totalDegree := by
            conv_lhs => rw [hG₀_diff]
            refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
            rw [MvPolynomial.totalDegree_C, zero_add]
          exact le_trans h1 (MvPolynomial.totalDegree_sub _ _)
        by_cases hcmp : (R β₁).totalDegree ≤ (R β₂).totalDegree
        · have hδ₀_le : G₀.totalDegree ≤ (R β₂).totalDegree := by
            rw [max_eq_right hcmp] at hδ₀_le_max; exact hδ₀_le_max
          have hJB_le := totalDegree_jacobianBracket_le hδ₀_pos (hR_info β₁).2
          rw [hJB_R β₁, htd_RHS] at hJB_le
          have hR1_pos := (hR_info β₁).2
          omega
        · have hcmp' : (R β₂).totalDegree ≤ (R β₁).totalDegree := by omega
          have hδ₀_le : G₀.totalDegree ≤ (R β₁).totalDegree := by
            rw [max_eq_left hcmp'] at hδ₀_le_max; exact hδ₀_le_max
          have hJB_le := totalDegree_jacobianBracket_le hδ₀_pos (hR_info β₂).2
          rw [hJB_R β₂, htd_RHS] at hJB_le
          have hR2_pos := (hR_info β₂).2
          omega
      · push Not at hex_ne
        have hS'_len : S'.length = 3 := by simp at hlen4; omega
        have hS'_eq : S' = [β₁, β₁, β₁] := by
          rcases S' with _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | _⟩⟩⟩ <;> simp at hS'_len
          rw [hex_ne b2 (by simp), hex_ne b3 (by simp), hex_ne b4 (by simp)]
        subst hS'_eq
        have hf_pow4 : f = Polynomial.C f.leadingCoeff * (Polynomial.X - Polynomial.C β₁) ^ 4 := by
          rw [hf_prod]
          simp [pow_succ, mul_assoc]
        -- Any nonzero divisor h of f has only β₁ as roots, so h = C h.lc * (X - C β₁)^h.natDegree:
        have hpow_of_root_only : ∀ h : Polynomial L, h ≠ 0 →
            (∀ γ : L, h.eval γ = 0 → γ = β₁) →
            h = Polynomial.C h.leadingCoeff * (Polynomial.X - Polynomial.C β₁) ^ h.natDegree := by
          intro h hh_ne hroots
          obtain ⟨T, hT_len, hh_prod⟩ := exists_list_linear_factorization_algClosed h hh_ne
          have hT_all : ∀ γ ∈ T, γ = β₁ := by
            intro γ hγ_mem
            apply hroots γ
            rcases List.append_of_mem hγ_mem with ⟨A₁, A₂, rfl⟩
            rw [hh_prod]
            simp [Polynomial.eval_mul]
          have hT_prod_eq : ∀ U : List L, (∀ γ ∈ U, γ = β₁) →
              (U.map (fun γ => Polynomial.X - Polynomial.C γ)).prod =
                (Polynomial.X - Polynomial.C β₁) ^ U.length := by
            intro U
            induction U with
            | nil => intro _; simp
            | cons γ T' ih =>
              intro hU_all
              have hγ_eq : γ = β₁ := hU_all γ (by simp)
              have hT'_all : ∀ δ ∈ T', δ = β₁ := fun δ hδ => hU_all δ (by simp [hδ])
              rw [List.map_cons, List.prod_cons, List.length_cons, pow_succ, hγ_eq, ih hT'_all]
              ring
          rw [← hT_len, ← hT_prod_eq T hT_all, ← hh_prod]
        have hf_root_only : ∀ γ : L, f.eval γ = 0 → γ = β₁ := by
          intro γ hγ
          rw [hf_pow4, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
            Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hγ
          have hpow0 : (γ - β₁) ^ 4 = 0 := (mul_eq_zero.mp hγ).resolve_left hlc_f_ne
          exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hpow0)
        have hp_pow : p = Polynomial.C p.leadingCoeff *
            (Polynomial.X - Polynomial.C β₁) ^ p.natDegree := by
          refine hpow_of_root_only p hp_ne (fun γ hγ => hf_root_only γ ?_)
          dsimp [f]; rw [Polynomial.eval_mul, hγ, mul_zero]
        have hW₀_pow : W₀ = Polynomial.C W₀.leadingCoeff *
            (Polynomial.X - Polynomial.C β₁) ^ W₀.natDegree := by
          refine hpow_of_root_only W₀ hW₀_ne (fun γ hγ => hf_root_only γ ?_)
          dsimp [f]; rw [Polynomial.eval_mul, hγ, zero_mul]
        -- Since f.natDegree = 4 and f = u₀ g' - u₀' g with g.natDegree = 3, u₀.natDegree = 2:
        have hu₀_deg_eq2 : u₀.natDegree = 2 := by
          by_contra hne2
          have hu₀_le1 : u₀.natDegree ≤ 1 := by omega
          have hu'_le0 : (u₀.derivative * g).natDegree ≤ 3 := by
            by_cases hu'0 : u₀.derivative = 0
            · simp [hu'0]
            · have h1 := Polynomial.natDegree_derivative_le u₀
              have h2 := (natDegree_and_leadingCoeff_derivative_of_ne_zero hu'0).1
              have hu'0_deg : u₀.derivative.natDegree = 0 := by omega
              refine le_trans Polynomial.natDegree_mul_le ?_; omega
          have hug'_le3 : (u₀ * g.derivative).natDegree ≤ 3 :=
            le_trans Polynomial.natDegree_mul_le (by omega)
          have hf_le3 : f.natDegree ≤ 3 := by
            rw [hf_eq_ug]
            exact le_trans (Polynomial.natDegree_sub_le _ _) (max_le hug'_le3 hu'_le0)
          have hf_eq4 : f.natDegree = 4 := by rw [← hS_len, hlen4]
          omega
        -- u₀ divides p' (from p' v₀ = q' u₀ and au u₀ + bv v₀ = 1), so u₀ = C u_lc * (X - C β₁)^2:
        have hu₀_dvd_p' : u₀ ∣ p.derivative := by
          refine ⟨au * p.derivative + bv * q.derivative, ?_⟩
          calc p.derivative = (au * u₀ + bv * v₀) * p.derivative := by rw [hbez, one_mul]
            _ = au * p.derivative * u₀ + bv * (p.derivative * v₀) := by ring
            _ = u₀ * (au * p.derivative + bv * q.derivative) := by rw [hpar]; ring
        have hp'_pow : p.derivative =
            Polynomial.C (p.leadingCoeff * (p.natDegree : L)) *
              (Polynomial.X - Polynomial.C β₁) ^ (p.natDegree - 1) := by
          conv_lhs => rw [hp_pow]
          rw [Polynomial.derivative_C_mul]
          have hd_pow : ∀ m : ℕ,
              Polynomial.derivative ((Polynomial.X - Polynomial.C β₁ : Polynomial L) ^ m) =
                Polynomial.C (m : L) * (Polynomial.X - Polynomial.C β₁) ^ (m - 1) := by
            intro m
            induction m with
            | zero => simp
            | succ m ih =>
              cases m with
              | zero => simp
              | succ m =>
                rw [pow_succ, Polynomial.derivative_mul, ih]
                simp only [Polynomial.derivative_sub, Polynomial.derivative_X,
                  Polynomial.derivative_C, sub_zero, mul_one, Nat.add_sub_cancel]
                rw [pow_succ (Polynomial.X - Polynomial.C β₁) m]
                push_cast
                simp only [Polynomial.C_add, Polynomial.C_1]
                ring
          rw [hd_pow p.natDegree, ← mul_assoc, ← Polynomial.C_mul]
        have hp_deg_ge2 : 2 ≤ p.natDegree := by
          have hle := Polynomial.natDegree_le_of_dvd hu₀_dvd_p' hp'_ne
          have := Polynomial.natDegree_derivative_le p
          omega
        have hu₀_pow : u₀ = Polynomial.C u₀.leadingCoeff *
            (Polynomial.X - Polynomial.C β₁) ^ 2 := by
          rw [← hu₀_deg_eq2]
          refine hpow_of_root_only u₀ hu₀ (fun γ hγ => ?_)
          rcases hu₀_dvd_p' with ⟨Q_u, hQu⟩
          have hp'γ : p.derivative.eval γ = 0 := by
            rw [hQu, Polynomial.eval_mul, hγ, zero_mul]
          rw [hp'_pow, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
            Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hp'γ
          have hcoeff_ne : p.leadingCoeff * (p.natDegree : L) ≠ 0 :=
            mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp_ne)
              (Nat.cast_ne_zero.mpr (by omega))
          have hpow0 : (γ - β₁) ^ (p.natDegree - 1) = 0 :=
            (mul_eq_zero.mp hp'γ).resolve_left hcoeff_ne
          exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hpow0)
        -- W₀ has exact degree 1: W₀(β₁) = 0, while W₀'(β₁) = -2 u_lc v₀(β₁) ≠ 0:
        have hu₀_lc_ne : u₀.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hu₀
        have hu₀_ev : u₀.eval β₁ = 0 := by rw [hu₀_pow]; simp
        have hv₀_ev_ne : v₀.eval β₁ ≠ 0 := by
          intro hv0
          have h1 := congrArg (Polynomial.eval β₁) hbez
          simp [Polynomial.eval_add, Polynomial.eval_mul, hu₀_ev, hv0] at h1
        have hu₀'_eq : u₀.derivative =
            Polynomial.C (2 * u₀.leadingCoeff) * (Polynomial.X - Polynomial.C β₁) := by
          have hsq : u₀ = Polynomial.C u₀.leadingCoeff *
              ((Polynomial.X - Polynomial.C β₁) * (Polynomial.X - Polynomial.C β₁)) := by
            conv_lhs => rw [hu₀_pow]
            rw [sq]
          conv_lhs => rw [hsq]
          rw [Polynomial.derivative_C_mul, Polynomial.derivative_mul]
          simp only [Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C,
            sub_zero, one_mul, mul_one]
          rw [Polynomial.C_mul, Polynomial.C_ofNat]
          ring
        have hu₀''_eq : u₀.derivative.derivative = Polynomial.C (2 * u₀.leadingCoeff) := by
          rw [hu₀'_eq, Polynomial.derivative_C_mul]
          simp
        have hW₀_ev : W₀.eval β₁ = 0 := by
          dsimp [W₀]
          have hu₀'_ev : u₀.derivative.eval β₁ = 0 := by rw [hu₀'_eq]; simp
          simp [hu₀_ev, hu₀'_ev]
        have hW₀_deg_ge1 : 1 ≤ W₀.natDegree := by
          by_contra hle
          have h0 : W₀.natDegree = 0 := by omega
          have hW0_c : W₀ = Polynomial.C W₀.leadingCoeff := by
            conv_lhs => rw [hW₀_pow]
            rw [h0, pow_zero, mul_one]
          rw [hW0_c, Polynomial.eval_C] at hW₀_ev
          exact Polynomial.leadingCoeff_ne_zero.mpr hW₀_ne hW₀_ev
        have hW₀'_ev_ne : W₀.derivative.eval β₁ ≠ 0 := by
          have hW₀'_eq : W₀.derivative =
              u₀ * v₀.derivative.derivative - v₀ * u₀.derivative.derivative := by
            dsimp [W₀]
            rw [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_mul]
            ring
          rw [hW₀'_eq, hu₀''_eq, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul,
            hu₀_ev, zero_mul, zero_sub, Polynomial.eval_C, neg_ne_zero]
          exact mul_ne_zero hv₀_ev_ne (mul_ne_zero two_ne_zero hu₀_lc_ne)
        have hW₀_deg_eq1 : W₀.natDegree = 1 := by
          by_contra hne1
          have hge2 : 2 ≤ W₀.natDegree := by omega
          obtain ⟨k_rem, hk_eq⟩ : ∃ k_rem : ℕ, W₀.natDegree = k_rem + 2 :=
            ⟨W₀.natDegree - 2, by omega⟩
          have hW₀_split : W₀ =
              (Polynomial.C W₀.leadingCoeff * (Polynomial.X - Polynomial.C β₁) ^ k_rem) *
                ((Polynomial.X - Polynomial.C β₁) * (Polynomial.X - Polynomial.C β₁)) := by
            conv_lhs => rw [hW₀_pow]
            rw [hk_eq, pow_add, sq]; ring
          have hd_zero : W₀.derivative.eval β₁ = 0 := by
            conv_lhs => rw [hW₀_split]
            rw [Polynomial.derivative_mul, Polynomial.derivative_mul]
            simp
          exact hW₀'_ev_ne hd_zero
        -- Substitute homogenized u₀, W₀, f into hF₂_elim to contradict 1 ≤ (R β₁).totalDegree:
        have hbu₀ : bivHomog 2 u₀ G₀ W₁ = MvPolynomial.C u₀.leadingCoeff * (R β₁) ^ 2 := by
          have h1 := bivHomog_linear_list_prod 2 u₀.leadingCoeff [β₁, β₁] (by simp) hG₀_ne W₁
          have h2 : Polynomial.C u₀.leadingCoeff *
              (([β₁, β₁] : List L).map (fun β => Polynomial.X - Polynomial.C β)).prod = u₀ := by
            rw [hu₀_pow]; simp [sq]
          rw [h2] at h1
          simpa [R, sq] using h1
        have hbW₀ : bivHomog 3 W₀ G₀ W₁ =
            MvPolynomial.C W₀.leadingCoeff * G₀ ^ 2 * (R β₁) := by
          have h1 := bivHomog_linear_list_prod 3 W₀.leadingCoeff [β₁] (by simp) hG₀_ne W₁
          have h2 : Polynomial.C W₀.leadingCoeff *
              (([β₁] : List L).map (fun β => Polynomial.X - Polynomial.C β)).prod = W₀ := by
            rw [hW₀_pow, hW₀_deg_eq1]; simp
          rw [h2] at h1
          simpa [R] using h1
        have hbf : bivHomog 4 f G₀ W₁ = MvPolynomial.C f.leadingCoeff * (R β₁) ^ 4 := by
          have h1 := bivHomog_linear_list_prod 4 f.leadingCoeff [β₁, β₁, β₁, β₁]
            (by simp) hG₀_ne W₁
          have h2 : Polynomial.C f.leadingCoeff *
              (([β₁, β₁, β₁, β₁] : List L).map (fun β => Polynomial.X - Polynomial.C β)).prod =
                f := by
            rw [hf_pow4]; simp [pow_succ, mul_assoc]
          rw [h2] at h1
          simpa [R, pow_succ, mul_assoc] using h1
        have hrel_eq := hF₂_elim
        change MvPolynomial.C c * bivHomog 2 u₀ G₀ W₁ =
            G₁ * bivHomog 4 f G₀ W₁ - bivHomog 3 W₀ G₀ W₁ at hrel_eq
        rw [hbu₀, hbf, hbW₀] at hrel_eq
        have hR_factor :
            (R β₁) * ((R β₁) * (G₁ * MvPolynomial.C f.leadingCoeff * (R β₁) ^ 2 -
              MvPolynomial.C c * MvPolynomial.C u₀.leadingCoeff)) =
            (R β₁) * (MvPolynomial.C W₀.leadingCoeff * G₀ ^ 2) := by
          linear_combination -hrel_eq
        have hR_dvd_W₀G₀ :
            (R β₁) ∣ MvPolynomial.C W₀.leadingCoeff * G₀ ^ 2 :=
          ⟨G₁ * MvPolynomial.C f.leadingCoeff * (R β₁) ^ 2 -
            MvPolynomial.C c * MvPolynomial.C u₀.leadingCoeff,
            (mul_left_cancel₀ (hR_info β₁).1 hR_factor).symm⟩
        have hrel_RG₀ : IsRelPrime (R β₁) G₀ := by
          intro d hdR hdG
          have hdW₁ : d ∣ W₁ := by
            have : W₁ = R β₁ + MvPolynomial.C β₁ * G₀ := by dsimp [R]; ring
            rw [this]
            exact dvd_add hdR (dvd_mul_of_dvd_right hdG _)
          exact hrel_G₀W₁ hdG hdW₁
        have hR_dvd_C : (R β₁) ∣ MvPolynomial.C W₀.leadingCoeff := by
          rw [mul_comm] at hR_dvd_W₀G₀
          exact hrel_RG₀.pow_right.dvd_of_dvd_mul_left hR_dvd_W₀G₀
        have hW₀_lc_ne : W₀.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hW₀_ne
        have hR_unit : IsUnit (R β₁) :=
          isUnit_of_dvd_unit hR_dvd_C
            ⟨Units.map MvPolynomial.C.toMonoidHom (Units.mk0 _ hW₀_lc_ne), rfl⟩
        obtain ⟨r_c, _, hr_eq⟩ := exists_eq_C_of_isUnit_mvPoly hR_unit
        have htd0 : (R β₁).totalDegree = 0 := by rw [hr_eq, MvPolynomial.totalDegree_C]
        have := (hR_info β₁).2
        omega

private theorem homogPoly_X0_coeff {R : Type*} [CommRing R]
    (n : ℕ) (f : Polynomial R) (k : ℕ) :
    (homogPoly n f (X (0 : Fin 2) : MvPolynomial (Fin 2) R)).coeff k =
      if k ≤ n then MvPolynomial.C (f.coeff k) * (X 0) ^ (n - k) else 0 := by
  unfold homogPoly
  rw [Polynomial.finsetSum_coeff]
  have hterm : ∀ j ∈ Finset.range (n + 1),
      (Polynomial.C (MvPolynomial.C (f.coeff j) * (X (0 : Fin 2)) ^ (n - j)) *
        Polynomial.X ^ j).coeff k =
      if j = k then MvPolynomial.C (f.coeff k) * (X 0) ^ (n - k) else 0 := by
    intro j _
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hjk : j = k
    · subst hjk; simp
    · have hkj : k ≠ j := Ne.symm hjk
      simp [hjk, hkj]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range (n + 1)) k]
  by_cases hkn : k ≤ n
  · have hlt : k < n + 1 := Nat.lt_succ_of_le hkn
    simp [hkn, hlt]
  · have hnlt : ¬ (k < n + 1) := by omega
    simp [hkn, hnlt]

private theorem pderiv_one_homogPoly_X0_coeff {R : Type*} [CommRing R]
    (n : ℕ) (f : Polynomial R) (k : ℕ) :
    MvPolynomial.pderiv (1 : Fin 2)
      ((homogPoly n f (X (0 : Fin 2) : MvPolynomial (Fin 2) R)).coeff k) = 0 := by
  rw [homogPoly_X0_coeff]
  split_ifs with hkn
  · rw [Derivation.leibniz, MvPolynomial.pderiv_C, smul_zero, add_zero,
      pderiv_pow_mvPoly (X (0 : Fin 2)) 1 (n - k)]
    have hp10 : MvPolynomial.pderiv (1 : Fin 2) (X (0 : Fin 2) : MvPolynomial (Fin 2) R) = 0 := by
      simp [MvPolynomial.pderiv_X]
    rw [hp10, mul_zero, smul_zero]
  · exact map_zero _

private theorem pderiv_zero_homogPoly_X0_euler {R : Type*} [CommRing R]
    (n N : ℕ) (hn : 1 ≤ n) (hN : n ≤ N) (f : Polynomial R)
    (F₁ F₂ Z : MvPolynomial (Fin 2) R) :
    F₁ * (∑ k ∈ Finset.range (N + 1),
        MvPolynomial.aeval ![F₁, F₂]
          (MvPolynomial.pderiv (0 : Fin 2)
            ((homogPoly n f (X (0 : Fin 2) : MvPolynomial (Fin 2) R)).coeff k)) * Z ^ k) +
      Z * bivHomog (n - 1) f.derivative F₁ Z =
    ((n : ℕ) : MvPolynomial (Fin 2) R) * bivHomog n f F₁ Z := by
  have hsum_trim :
      ∑ k ∈ Finset.range (N + 1),
        MvPolynomial.aeval ![F₁, F₂]
          (MvPolynomial.pderiv (0 : Fin 2)
            ((homogPoly n f (X (0 : Fin 2) : MvPolynomial (Fin 2) R)).coeff k)) * Z ^ k =
      ∑ k ∈ Finset.range (n + 1),
        ((n - k : ℕ) : MvPolynomial (Fin 2) R) *
          (MvPolynomial.C (f.coeff k) * F₁ ^ (n - k - 1) * Z ^ k) := by
    have hsplit : N + 1 = (n + 1) + (N - n) := by omega
    rw [hsplit, Finset.sum_range_add]
    have htail : ∑ j ∈ Finset.range (N - n),
        MvPolynomial.aeval ![F₁, F₂]
          (MvPolynomial.pderiv (0 : Fin 2)
            ((homogPoly n f (X (0 : Fin 2) : MvPolynomial (Fin 2) R)).coeff (n + 1 + j))) *
          Z ^ (n + 1 + j) = 0 := by
      refine Finset.sum_eq_zero (fun j _ => ?_)
      have hgt_j : ¬ (n + 1 + j ≤ n) := by omega
      rw [homogPoly_X0_coeff]
      simp [hgt_j]
    rw [htail, add_zero]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [homogPoly_X0_coeff]
    simp only [hk_le, ↓reduceIte]
    have hp00 : MvPolynomial.pderiv (0 : Fin 2) (X (0 : Fin 2) : MvPolynomial (Fin 2) R) = 1 := by
      simp [MvPolynomial.pderiv_X]
    rw [Derivation.leibniz, MvPolynomial.pderiv_C, smul_zero, add_zero,
      pderiv_pow_mvPoly (X (0 : Fin 2)) 0 (n - k), hp00, mul_one,
      Algebra.smul_def, Algebra.algebraMap_self, RingHom.id_apply]
    simp only [map_mul, map_pow, map_natCast, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
      MvPolynomial.aeval_X, Matrix.cons_val_zero]
    ring
  rw [hsum_trim, Finset.mul_sum]
  have hZ_biv :
      Z * bivHomog (n - 1) f.derivative F₁ Z =
        ∑ k ∈ Finset.range (n + 1),
          ((k : ℕ) : MvPolynomial (Fin 2) R) *
            (MvPolynomial.C (f.coeff k) * F₁ ^ (n - k) * Z ^ k) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    unfold bivHomog
    have hsub : n - 1 + 1 = n := by omega
    rw [hsub, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hj_lt : j < n := Finset.mem_range.mp hj
    rw [Polynomial.coeff_derivative]
    have hexp : n - 1 - j = n - (j + 1) := by omega
    have hcast_j1 : MvPolynomial.C ((j : R) + 1) =
        ((j + 1 : ℕ) : MvPolynomial (Fin 2) R) := by
      rw [map_add, map_natCast, map_one]; push_cast; rfl
    have hC_j1 : MvPolynomial.C (f.coeff (j + 1) * ((j : R) + 1)) =
        MvPolynomial.C (f.coeff (j + 1)) *
          ((j + 1 : ℕ) : MvPolynomial (Fin 2) R) := by
      rw [map_mul, hcast_j1]
    rw [hexp, pow_succ Z j, hC_j1]
    ring
  rw [hZ_biv, ← Finset.sum_add_distrib]
  unfold bivHomog
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  by_cases hkn : k = n
  · subst hkn
    simp
  · have hpos : n - k = (n - k - 1) + 1 := by omega
    have hadd_nk : ((n - k : ℕ) : MvPolynomial (Fin 2) R) + (k : MvPolynomial (Fin 2) R) =
        (n : MvPolynomial (Fin 2) R) := by
      rw [← Nat.cast_add, Nat.sub_add_cancel hk_le]
    calc F₁ * (((n - k : ℕ) : MvPolynomial (Fin 2) R) *
          (MvPolynomial.C (f.coeff k) * F₁ ^ (n - k - 1) * Z ^ k)) +
          ((k : ℕ) : MvPolynomial (Fin 2) R) *
            (MvPolynomial.C (f.coeff k) * F₁ ^ (n - k) * Z ^ k)
        = (((n - k : ℕ) : MvPolynomial (Fin 2) R) *
            (F₁ ^ (n - k - 1) * F₁) +
            ((k : ℕ) : MvPolynomial (Fin 2) R) * F₁ ^ (n - k)) *
            (MvPolynomial.C (f.coeff k) * Z ^ k) := by ring
      _ = (((n - k : ℕ) : MvPolynomial (Fin 2) R) + (k : MvPolynomial (Fin 2) R)) *
            (MvPolynomial.C (f.coeff k) * F₁ ^ (n - k) * Z ^ k) := by
          conv_lhs => arg 1; arg 1; arg 2; rw [← pow_succ, ← hpos]
          ring
      _ = ((n : ℕ) : MvPolynomial (Fin 2) R) *
            (MvPolynomial.C (f.coeff k) * F₁ ^ (n - k) * Z ^ k) := by rw [hadd_nk]

private theorem sweepEliminant_stdProj_map_eval {R : Type*} [CommRing R]
    (p q u₀ v₀ : Polynomial R) (F₁ F₂ Z : MvPolynomial (Fin 2) R) :
    let d := (v₀ * p - u₀ * q).natDegree
    (((sweepEliminant p q u₀ v₀ (X 0) 1 (X 1)).map
      (MvPolynomial.aeval (R := R) ![F₁, F₂]).toRingHom).eval Z) =
      bivHomog d (v₀ * p - u₀ * q) F₁ Z - bivHomog (d - 1) v₀ F₁ Z +
        F₂ * bivHomog (d - 1) u₀ F₁ Z := by
  intro d
  unfold sweepEliminant
  rw [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_C,
    Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_C,
    homogPoly_X0_map_eval, homogPoly_X0_map_eval, homogPoly_X0_map_eval]
  change bivHomog d (v₀ * p - u₀ * q) F₁ Z -
      (MvPolynomial.aeval ![F₁, F₂] 1) * bivHomog (d - 1) v₀ F₁ Z +
      (MvPolynomial.aeval ![F₁, F₂] (X 1)) * bivHomog (d - 1) u₀ F₁ Z = _
  simp

private theorem derivative_sweepEliminant_stdProj_map_eval {R : Type*} [CommRing R]
    (p q u₀ v₀ : Polynomial R) (hd : 2 ≤ (v₀ * p - u₀ * q).natDegree)
    (F₁ F₂ Z : MvPolynomial (Fin 2) R) :
    let d := (v₀ * p - u₀ * q).natDegree
    (((sweepEliminant p q u₀ v₀ (X 0) 1 (X 1)).derivative.map
      (MvPolynomial.aeval (R := R) ![F₁, F₂]).toRingHom).eval Z) =
      bivHomog (d - 1) (v₀ * p - u₀ * q).derivative F₁ Z -
        bivHomog (d - 2) v₀.derivative F₁ Z +
        F₂ * bivHomog (d - 2) u₀.derivative F₁ Z := by
  intro d
  unfold sweepEliminant
  rw [Polynomial.derivative_add, Polynomial.derivative_sub,
    Polynomial.derivative_C_mul, Polynomial.derivative_C_mul,
    Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_C,
    Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_C,
    derivative_homogPoly_X0_map_eval d (by omega),
    derivative_homogPoly_X0_map_eval (d - 1) (by omega),
    derivative_homogPoly_X0_map_eval (d - 1) (by omega)]
  have hd11 : d - 1 - 1 = d - 2 := by omega
  rw [hd11]
  change bivHomog (d - 1) (v₀ * p - u₀ * q).derivative F₁ Z -
      (MvPolynomial.aeval ![F₁, F₂] 1) * bivHomog (d - 2) v₀.derivative F₁ Z +
      (MvPolynomial.aeval ![F₁, F₂] (X 1)) * bivHomog (d - 2) u₀.derivative F₁ Z = _
  simp

private theorem no_int_mul_eq_neg_one {m k : ℤ} (hm : 2 ≤ m) (h : m * k = -1) : False := by
  by_cases hk : k ≤ -1 <;> nlinarith

private theorem numJac_stdProj_T_aux {R : Type*} [CommRing R]
    {p q u₀ v₀ : Polynomial R} (hpar : p.derivative * v₀ = q.derivative * u₀) :
    numJac (R := R)
      (Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) R) p +
        X (0 : Fin 2) * Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) R) u₀)
      1
      (Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) R) q +
        X (0 : Fin 2) * Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) R) v₀) =
      - (X (0 : Fin 2) *
          Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) R)
            (u₀ * v₀.derivative - v₀ * u₀.derivative)) := by
  unfold numJac jacobianBracket
  have hp0_X1 : ∀ h : Polynomial R,
      pderiv (0 : Fin 2) (Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) R) h) = 0 := by
    intro h; rw [pderiv_aeval_poly]; simp [MvPolynomial.pderiv_X]
  have hp1_X1 : ∀ h : Polynomial R,
      pderiv (1 : Fin 2) (Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) R) h) =
        Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) R) h.derivative := by
    intro h; rw [pderiv_aeval_poly]; simp [MvPolynomial.pderiv_X]
  have hp00 : pderiv (0 : Fin 2) (X (0 : Fin 2) : MvPolynomial (Fin 2) R) = 1 := by
    simp [MvPolynomial.pderiv_X]
  have hp10 : pderiv (1 : Fin 2) (X (0 : Fin 2) : MvPolynomial (Fin 2) R) = 0 := by
    simp [MvPolynomial.pderiv_X]
  simp only [map_sub, map_add, map_mul, Derivation.leibniz, Derivation.map_one_eq_zero,
    hp0_X1, hp1_X1, hp00, hp10, smul_eq_mul]
  have hpar_mv := congrArg (Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) R)) hpar
  simp only [map_mul] at hpar_mv
  linear_combination hpar_mv

private theorem numJac_stdProj_T {K : Type*} [Field K]
    {p q u₀ v₀ : Polynomial K} (hpar : p.derivative * v₀ = q.derivative * u₀) :
    numJac (sweepT₁ p u₀) 1 (sweepT₂ q v₀) =
      - (X 0 * Polynomial.aeval (X (1 : Fin 2)) (u₀ * v₀.derivative - v₀ * u₀.derivative)) :=
  numJac_stdProj_T_aux hpar

private theorem numJac_stdProj_GW_aux {R : Type*} [CommRing R]
    (p u₀ W₀ : Polynomial R) (c : R) :
    let t₁ : MvPolynomial (Fin 2) R :=
      Polynomial.aeval (X (1 : Fin 2)) p + X (0 : Fin 2) * Polynomial.aeval (X (1 : Fin 2)) u₀
    numJac (X (0 : Fin 2) * Polynomial.aeval (X (1 : Fin 2)) W₀)
      (- MvPolynomial.C c * t₁)
      (- MvPolynomial.C c * X (1 : Fin 2) * t₁) =
    - MvPolynomial.C (c ^ 2) * t₁ *
      Polynomial.aeval (X (1 : Fin 2)) (W₀ * p) := by
  intro t₁
  dsimp only [t₁]
  unfold numJac jacobianBracket
  have hp0_X1 : ∀ h : Polynomial R,
      pderiv (0 : Fin 2) (Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) R) h) = 0 := by
    intro h; rw [pderiv_aeval_poly]; simp [MvPolynomial.pderiv_X]
  have hp1_X1 : ∀ h : Polynomial R,
      pderiv (1 : Fin 2) (Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) R) h) =
        Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) R) h.derivative := by
    intro h; rw [pderiv_aeval_poly]; simp [MvPolynomial.pderiv_X]
  have hp00 : pderiv (0 : Fin 2) (X (0 : Fin 2) : MvPolynomial (Fin 2) R) = 1 := by
    simp [MvPolynomial.pderiv_X]
  have hp10 : pderiv (1 : Fin 2) (X (0 : Fin 2) : MvPolynomial (Fin 2) R) = 0 := by
    simp [MvPolynomial.pderiv_X]
  have hp01 : pderiv (0 : Fin 2) (X (1 : Fin 2) : MvPolynomial (Fin 2) R) = 0 := by
    simp [MvPolynomial.pderiv_X]
  have hp11 : pderiv (1 : Fin 2) (X (1 : Fin 2) : MvPolynomial (Fin 2) R) = 1 := by
    simp [MvPolynomial.pderiv_X]
  simp only [map_neg, map_add, map_mul, sq, Derivation.leibniz, MvPolynomial.pderiv_C,
    hp0_X1, hp1_X1, hp00, hp10, hp01, hp11, smul_eq_mul]
  ring

private theorem numJac_stdProj_GW {K : Type*} [Field K]
    (p u₀ W₀ : Polynomial K) (c : K) :
    numJac (X 0 * Polynomial.aeval (X (1 : Fin 2)) W₀)
      (- MvPolynomial.C c * sweepT₁ p u₀)
      (- MvPolynomial.C c * X 1 * sweepT₁ p u₀) =
    - MvPolynomial.C (c ^ 2) * sweepT₁ p u₀ *
      Polynomial.aeval (X (1 : Fin 2)) (W₀ * p) :=
  numJac_stdProj_GW_aux p u₀ W₀ c

private theorem not_standardProjectivePost_d_eq_three_algClosed
    {L : Type*} [Field L] [CharZero L] [IsAlgClosed L]
    {p q u₀ v₀ au bv : Polynomial L}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v₀ = q.derivative * u₀)
    (hu₀ : u₀ ≠ 0) (hbez : au * u₀ + bv * v₀ = 1)
    (hd3 : (v₀ * p - u₀ * q).natDegree = 3)
    (φ : FractionRing (MvPolynomial (Fin 2) L) ≃ₐ[L] FractionRing (MvPolynomial (Fin 2) L))
    {F₁ F₂ G₀ G₁ W₁ : MvPolynomial (Fin 2) L}
    (hK : IsPlanarKellerPair F₁ F₂)
    (hG₀_ne : G₀ ≠ 0) (hG₀_nu : ¬ IsUnit G₀) (hrel_G₀W₁ : IsRelPrime G₀ W₁)
    {c : L} (hc_ne : c ≠ 0)
    (hφX1_eq :
      φ (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 1)) =
        algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) W₁ /
          algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) G₀)
    (hT₁_ne : sweepT₁ p u₀ ≠ 0)
    (hφ_symm_F₁ :
      φ.symm (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) F₁) =
        algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) 1 /
          algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (sweepT₁ p u₀))
    (hφ_symm_F₂ :
      φ.symm (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) F₂) =
        algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (sweepT₂ q v₀) /
          algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (sweepT₁ p u₀))
    (hgW_ne :
      (X 0 : MvPolynomial (Fin 2) L) *
        Polynomial.aeval (X (1 : Fin 2)) (u₀ * v₀.derivative - v₀ * u₀.derivative) ≠ 0)
    (hG₀_pull_pow :
      φ.symm (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) G₀) =
        algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
          (- MvPolynomial.C c * sweepT₁ p u₀) /
        algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
          (X 0 * Polynomial.aeval (X (1 : Fin 2)) (u₀ * v₀.derivative - v₀ * u₀.derivative)))
    (hWp_deg4 : ((u₀ * v₀.derivative - v₀ * u₀.derivative) * p).natDegree ≤ 4)
    (hF₂_elim3 :
      MvPolynomial.C c * bivHomog 2 u₀ G₀ W₁ =
        G₁ * bivHomog 4 ((u₀ * v₀.derivative - v₀ * u₀.derivative) * p) G₀ W₁ -
          bivHomog 3 (u₀ * v₀.derivative - v₀ * u₀.derivative) G₀ W₁) :
    False := by
  let am := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 2) L)
    (FractionRing (MvPolynomial (Fin 2) L))
  let W₀ := u₀ * v₀.derivative - v₀ * u₀.derivative
  have hW₀_ne : W₀ ≠ 0 := velocity_wronskian_ne_zero hwr hpar hu₀
  have hp'_ne : p.derivative ≠ 0 := fun h0 => hwr (by rw [h0]; simp)
  have hp_ne : p ≠ 0 := fun h0 => hp'_ne (by rw [h0, Polynomial.derivative_zero])
  have hG₀F_ne : am G₀ ≠ 0 := fun h0 => hG₀_ne (hinj (h0.trans (map_zero am).symm))
  have hgWF_ne : am (X 0 * Polynomial.aeval (X (1 : Fin 2)) W₀) ≠ 0 :=
    fun h0 => hgW_ne (hinj (h0.trans (map_zero am).symm))
  have hW₁_pull :
      φ.symm (am W₁) =
        am (- MvPolynomial.C c * X 1 * sweepT₁ p u₀) /
          am (X 0 * Polynomial.aeval (X (1 : Fin 2)) W₀) := by
    have h1 : φ.symm (am W₁) = am (X 1) * φ.symm (am G₀) := by
      have h2 := congrArg φ.symm hφX1_eq
      rw [AlgEquiv.symm_apply_apply, map_div₀] at h2
      have hG₀_ne_pull : φ.symm (am G₀) ≠ 0 :=
        fun h0 => hG₀F_ne (φ.symm.injective (h0.trans (map_zero _).symm))
      rw [h2, div_mul_cancel₀ _ hG₀_ne_pull]
    rw [h1, hG₀_pull_pow, mul_div_assoc', ← map_mul]
    have hmul_eq :
        (X (1 : Fin 2) : MvPolynomial (Fin 2) L) * (- MvPolynomial.C c * sweepT₁ p u₀) =
          - MvPolynomial.C c * X 1 * sweepT₁ p u₀ := by ring
    rw [hmul_eq]
  obtain ⟨Ax, Dx, hDx_ne, _, hφ0⟩ := exists_relPrime_div_rep (φ.symm (am (X 0)))
  obtain ⟨Ay, Dy, hDy_ne, _, hφ1⟩ := exists_relPrime_div_rep (φ.symm (am (X 1)))
  let D := Dx * Dy
  have hD_ne : D ≠ 0 := mul_ne_zero hDx_ne hDy_ne
  have hDxF_ne : am Dx ≠ 0 := fun h0 => hDx_ne (hinj (h0.trans (map_zero am).symm))
  have hDyF_ne : am Dy ≠ 0 := fun h0 => hDy_ne (hinj (h0.trans (map_zero am).symm))
  let Bx := Ax * Dy
  let By := Ay * Dx
  have hφ0_D : φ.symm (am (X 0)) = am Bx / am D := by
    rw [hφ0]; dsimp [Bx, D]; rw [map_mul, map_mul, mul_div_mul_right _ _ hDyF_ne]
  have hφ1_D : φ.symm (am (X 1)) = am By / am D := by
    rw [hφ1]; dsimp [By, D]
    rw [map_mul, map_mul, mul_comm (am Dx) (am Dy), mul_div_mul_right _ _ hDxF_ne]
  have haeval_symm : ∀ H : MvPolynomial (Fin 2) L,
      MvPolynomial.aeval ![am Bx / am D, am By / am D] H = φ.symm (am H) := by
    intro H
    induction H using MvPolynomial.induction_on with
    | C a =>
      have h1 : MvPolynomial.aeval ![am Bx / am D, am By / am D] (MvPolynomial.C a) =
          algebraMap L _ a := MvPolynomial.aeval_C _ a
      have h2 : am (MvPolynomial.C a) = algebraMap L _ a := by
        rw [IsScalarTower.algebraMap_apply L (MvPolynomial (Fin 2) L), MvPolynomial.algebraMap_eq]
      rw [h1, h2, AlgEquiv.commutes]
    | add H₁ H₂ h1 h2 => rw [map_add, map_add, map_add, h1, h2]
    | mul_X H₁ j ih =>
      fin_cases j
      · simp only [Fin.zero_eta, map_mul, MvPolynomial.aeval_X, Matrix.cons_val_zero, ih, hφ0_D]
      · simp only [Fin.mk_one, map_mul, MvPolynomial.aeval_X, Matrix.cons_val_one,
          Matrix.cons_val_zero, ih, hφ1_D]
  rcases hK with ⟨κ, hκ⟩
  have hκ_ne : (↑κ : L) ≠ 0 := κ.ne_zero
  have hJ_F := cleared_numJac_aeval_div_eq_div hD_ne hT₁_ne
    ((haeval_symm F₁).trans hφ_symm_F₁) ((haeval_symm F₂).trans hφ_symm_F₂)
  have hJ_GW := cleared_numJac_aeval_div_eq_div hD_ne hgW_ne
    ((haeval_symm G₀).trans hG₀_pull_pow) ((haeval_symm W₁).trans hW₁_pull)
  dsimp only at hJ_F hJ_GW
  rw [hκ, MvPolynomial.aeval_C] at hJ_F
  have hκ_am : algebraMap L (FractionRing (MvPolynomial (Fin 2) L)) (↑κ : L) =
      am (MvPolynomial.C (↑κ : L)) := rfl
  rw [hκ_am] at hJ_F
  rw [haeval_symm (jacobianBracket G₀ W₁)] at hJ_GW
  have hnumJac_T :
      numJac (sweepT₁ p u₀) 1 (sweepT₂ q v₀) =
        - (X 0 * Polynomial.aeval (X (1 : Fin 2)) W₀) :=
    numJac_stdProj_T hpar
  have hnumJac_GW :
      numJac (X 0 * Polynomial.aeval (X (1 : Fin 2)) W₀)
        (- MvPolynomial.C c * sweepT₁ p u₀)
        (- MvPolynomial.C c * X 1 * sweepT₁ p u₀) =
      - MvPolynomial.C (c ^ 2) * sweepT₁ p u₀ *
        Polynomial.aeval (X (1 : Fin 2)) (W₀ * p) :=
    numJac_stdProj_GW p u₀ W₀ c
  rw [hnumJac_T] at hJ_F
  rw [hnumJac_GW] at hJ_GW
  let μ_c : L := (↑κ : L) / c ^ 2
  have hμ_ne : μ_c ≠ 0 := div_ne_zero hκ_ne (pow_ne_zero 2 hc_ne)
  have hJB_eq :
      jacobianBracket G₀ W₁ = MvPolynomial.C μ_c * bivHomog 4 (W₀ * p) G₀ W₁ := by
    apply hinj
    apply φ.symm.injective
    have hD3F_ne : (am D) ^ 3 ≠ 0 :=
      pow_ne_zero 3 (fun h0 => hD_ne (hinj (h0.trans (map_zero am).symm)))
    have hcombF :
        φ.symm (am (jacobianBracket G₀ W₁)) *
          (am (X 0 * Polynomial.aeval (X (1 : Fin 2)) W₀)) ^ 4 =
        am (MvPolynomial.C ((↑κ : L) * c ^ 2)) * (am (sweepT₁ p u₀)) ^ 4 *
          am (Polynomial.aeval (X (1 : Fin 2)) (W₀ * p)) := by
      apply mul_left_cancel₀ hD3F_ne
      have h1 :
          (am D) ^ 3 * (- am (X 0 * Polynomial.aeval (X (1 : Fin 2)) W₀)) =
            am (MvPolynomial.C (↑κ : L)) *
              ((am (sweepT₁ p u₀)) ^ 3 * am (numJac D Bx By)) := by
        have h10 : am (D ^ 3 * -(X 0 * Polynomial.aeval (X (1 : Fin 2)) W₀)) =
            am (MvPolynomial.C (↑κ : L)) * am (sweepT₁ p u₀ ^ 3 * numJac D Bx By) := hJ_F
        rw [map_mul am (D ^ 3), map_pow am D, map_neg,
          map_mul am (sweepT₁ p u₀ ^ 3), map_pow am (sweepT₁ p u₀)] at h10
        exact h10
      have h2 :
          (am D) ^ 3 *
            ((- am (MvPolynomial.C (c ^ 2))) * am (sweepT₁ p u₀) *
              am (Polynomial.aeval (X (1 : Fin 2)) (W₀ * p))) =
          φ.symm (am (jacobianBracket G₀ W₁)) *
            ((am (X 0 * Polynomial.aeval (X (1 : Fin 2)) W₀)) ^ 3 * am (numJac D Bx By)) := by
        have h20 :
            am (D ^ 3 * (-MvPolynomial.C (c ^ 2) * sweepT₁ p u₀ *
              Polynomial.aeval (X (1 : Fin 2)) (W₀ * p))) =
            φ.symm (am (jacobianBracket G₀ W₁)) *
              am ((X 0 * Polynomial.aeval (X (1 : Fin 2)) W₀) ^ 3 * numJac D Bx By) := hJ_GW
        rw [map_mul am (D ^ 3), map_pow am D,
          map_mul am (-MvPolynomial.C (c ^ 2) * sweepT₁ p u₀),
          map_mul am (-MvPolynomial.C (c ^ 2)), map_neg,
          map_mul am ((X 0 * Polynomial.aeval (X (1 : Fin 2)) W₀) ^ 3),
          map_pow am (X 0 * Polynomial.aeval (X (1 : Fin 2)) W₀)] at h20
        exact h20
      have hC_split :
          am (MvPolynomial.C ((↑κ : L) * c ^ 2)) =
            am (MvPolynomial.C (↑κ : L)) * am (MvPolynomial.C (c ^ 2)) := by
        rw [← map_mul, ← map_mul]
      rw [hC_split]
      linear_combination
        - φ.symm (am (jacobianBracket G₀ W₁)) *
            (am (X 0 * Polynomial.aeval (X (1 : Fin 2)) W₀)) ^ 3 * h1 +
          am (MvPolynomial.C (↑κ : L)) * (am (sweepT₁ p u₀)) ^ 3 * h2
    have hbiv4 := bivHomog_eval_frac 4 (W₀ * p) hWp_deg4 hG₀_ne W₁
    dsimp only at hbiv4
    rw [← hφX1_eq] at hbiv4
    have hφ_biv4 :
        φ.symm (am (bivHomog 4 (W₀ * p) G₀ W₁)) =
          (φ.symm (am G₀)) ^ 4 * am (Polynomial.aeval (X (1 : Fin 2)) (W₀ * p)) := by
      have hX1_alg : ∀ h : Polynomial L,
          φ.symm (Polynomial.aeval (φ (am (X 1))) h) =
            am (Polynomial.aeval (X (1 : Fin 2)) h) := by
        intro h
        induction h using Polynomial.induction_on' with
        | add h₁ h₂ ih1 ih2 => rw [map_add, map_add, map_add, map_add, ih1, ih2]
        | monomial m a =>
          simp only [Polynomial.aeval_monomial, map_mul, map_pow, AlgEquiv.symm_apply_apply]
          have hCa : φ.symm (algebraMap L _ a) = am (algebraMap L _ a) := by
            rw [AlgEquiv.commutes,
              IsScalarTower.algebraMap_apply L (MvPolynomial (Fin 2) L)]
          rw [hCa]
      rw [hbiv4, map_mul, map_pow, hX1_alg (W₀ * p)]
    have hCμ : φ.symm (am (MvPolynomial.C μ_c)) = am (MvPolynomial.C μ_c) := by
      have h1 : am (MvPolynomial.C μ_c) = algebraMap L _ μ_c := by
        rw [IsScalarTower.algebraMap_apply L (MvPolynomial (Fin 2) L), MvPolynomial.algebraMap_eq]
      rw [h1, AlgEquiv.commutes]
    conv_rhs => rw [map_mul, map_mul, hCμ, hφ_biv4, hG₀_pull_pow, div_pow]
    apply mul_right_cancel₀ (pow_ne_zero 4 hgWF_ne)
    rw [hcombF]
    have hdiv4 :
        (am (- MvPolynomial.C c * sweepT₁ p u₀)) ^ 4 /
          (am (X 0 * Polynomial.aeval (X (1 : Fin 2)) W₀)) ^ 4 *
          (am (X 0 * Polynomial.aeval (X (1 : Fin 2)) W₀)) ^ 4 =
        (am (MvPolynomial.C c)) ^ 4 * (am (sweepT₁ p u₀)) ^ 4 := by
      rw [div_mul_cancel₀ _ (pow_ne_zero 4 hgWF_ne), map_mul, map_neg, mul_pow]
      have : (- am (MvPolynomial.C c)) ^ 4 = (am (MvPolynomial.C c)) ^ 4 := by ring
      rw [this]
    have hC_eq :
        (MvPolynomial.C ((↑κ : L) * c ^ 2) : MvPolynomial (Fin 2) L) =
          MvPolynomial.C μ_c * (MvPolynomial.C c) ^ 4 := by
      rw [← map_pow, ← map_mul]
      apply congrArg (MvPolynomial.C : L →+* MvPolynomial (Fin 2) L)
      dsimp [μ_c]
      have hc2_ne : c ^ 2 ≠ 0 := pow_ne_zero 2 hc_ne
      field_simp [hc2_ne]
    calc am (MvPolynomial.C ((↑κ : L) * c ^ 2)) * (am (sweepT₁ p u₀)) ^ 4 *
          am (Polynomial.aeval (X (1 : Fin 2)) (W₀ * p))
        = am (MvPolynomial.C μ_c * (MvPolynomial.C c) ^ 4) * (am (sweepT₁ p u₀)) ^ 4 *
            am (Polynomial.aeval (X (1 : Fin 2)) (W₀ * p)) := by
          rw [hC_eq]
      _ = am (MvPolynomial.C μ_c) *
            ((am (- MvPolynomial.C c * sweepT₁ p u₀)) ^ 4 /
              (am (X 0 * Polynomial.aeval (X (1 : Fin 2)) W₀)) ^ 4 *
            am (Polynomial.aeval (X (1 : Fin 2)) (W₀ * p))) *
            (am (X 0 * Polynomial.aeval (X (1 : Fin 2)) W₀)) ^ 4 := by
          rw [map_mul, map_pow]
          calc am (MvPolynomial.C μ_c) * (am (MvPolynomial.C c)) ^ 4 *
                (am (sweepT₁ p u₀)) ^ 4 * am (Polynomial.aeval (X (1 : Fin 2)) (W₀ * p))
              = am (MvPolynomial.C μ_c) *
                  (((am (- MvPolynomial.C c * sweepT₁ p u₀)) ^ 4 /
                    (am (X 0 * Polynomial.aeval (X (1 : Fin 2)) W₀)) ^ 4 *
                    (am (X 0 * Polynomial.aeval (X (1 : Fin 2)) W₀)) ^ 4) *
                  am (Polynomial.aeval (X (1 : Fin 2)) (W₀ * p))) := by
                rw [hdiv4]; ring
            _ = _ := by ring
  have hRHS_ne : bivHomog 4 (W₀ * p) G₀ W₁ ≠ 0 := by
    intro h0
    have hbiv4 := congrArg am h0
    rw [map_zero, bivHomog_eval_frac 4 (W₀ * p) hWp_deg4 hG₀_ne W₁, ← hφX1_eq] at hbiv4
    have haev0 : Polynomial.aeval (φ (am (X 1))) (W₀ * p) = 0 :=
      (mul_eq_zero.mp hbiv4).resolve_left (pow_ne_zero 4 hG₀F_ne)
    have hsymm0 := congrArg φ.symm haev0
    rw [map_zero] at hsymm0
    have hX1_alg :
        φ.symm (Polynomial.aeval (φ (am (X 1))) (W₀ * p)) =
          am (Polynomial.aeval (X (1 : Fin 2)) (W₀ * p)) := by
      induction (W₀ * p) using Polynomial.induction_on' with
      | add h₁ h₂ ih1 ih2 => rw [map_add, map_add, map_add, map_add, ih1, ih2]
      | monomial m a =>
        simp only [Polynomial.aeval_monomial, map_mul, map_pow, AlgEquiv.symm_apply_apply]
        have hCa : φ.symm (algebraMap L _ a) = am (algebraMap L _ a) := by
          rw [AlgEquiv.commutes,
            IsScalarTower.algebraMap_apply L (MvPolynomial (Fin 2) L)]
        rw [hCa]
    rw [hX1_alg] at hsymm0
    exact mul_ne_zero hW₀_ne hp_ne
      (aeval_X_one_injective ((hinj (hsymm0.trans (map_zero am).symm)).trans (map_zero _).symm))
  exact no_cubic_projective_jacobian_eq hwr hpar hu₀ hbez hd3 hG₀_ne hG₀_nu hrel_G₀W₁
    hμ_ne hF₂_elim3 hJB_eq hRHS_ne

/-- **Unconditional Exclusion of Arbitrary Pre-Cremona `φ ∈ Cr₂(L)` × Standard Projective
Inversion `Ψ_std(U, V) = (1/U, V/U)` Over Algebraically Closed Fields**:
Even when `φ ∈ Cr₂(L)` has an infinite center (`ν_φ < 0`, Case B2), genuinely non-bi-fibered
oblique denominator factors cancelling `T₁ = p(w) + γ u₀(w)`, and **odd** rational Jacobian
`γ`-order, `F = Ψ_std ∘ T ∘ Φ` is **never** a planar Keller pair across all curve degrees. -/
theorem not_isPlanarKellerPair_of_arbitrary_preCremona_standardProjectivePost_algClosed
    {L : Type*} [Field L] [CharZero L] [IsAlgClosed L]
    {p q u₀ v₀ au bv : Polynomial L}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v₀ = q.derivative * u₀)
    (hu₀ : u₀ ≠ 0) (hbez : au * u₀ + bv * v₀ = 1)
    (φ : FractionRing (MvPolynomial (Fin 2) L) ≃ₐ[L] FractionRing (MvPolynomial (Fin 2) L))
    {F₁ F₂ : MvPolynomial (Fin 2) L}
    (hF₁ : algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) F₁ =
      φ (sweepFieldEmbedding hwr hpar hu₀
        (laurentMonomialCremona L (-1) 0 (-1) 1 (Or.inr (by norm_num))
          (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 0)))))
    (hF₂ : algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) F₂ =
      φ (sweepFieldEmbedding hwr hpar hu₀
        (laurentMonomialCremona L (-1) 0 (-1) 1 (Or.inr (by norm_num))
          (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 1))))) :
    ¬ IsPlanarKellerPair F₁ F₂ := by
  intro hK
  let am := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 2) L)
    (FractionRing (MvPolynomial (Fin 2) L))
  let Ψ_std := laurentMonomialCremona L (-1) 0 (-1) 1 (Or.inr (by norm_num))
  let g := v₀ * p - u₀ * q
  let d := g.natDegree
  let W₀ := u₀ * v₀.derivative - v₀ * u₀.derivative
  have hW₀_ne : W₀ ≠ 0 := velocity_wronskian_ne_zero hwr hpar hu₀
  have hp'_ne : p.derivative ≠ 0 := fun h0 => hwr (by rw [h0]; simp)
  have hp_ne : p ≠ 0 := fun h0 => hp'_ne (by rw [h0, Polynomial.derivative_zero])
  obtain ⟨hfin_ge3, hfin_le_d⟩ :=
    arbitrary_twoSided_cremona_exact_finrank_bounds hwr hpar hu₀ φ Ψ_std hF₁ hF₂ hK
  have hd_ge3 : 3 ≤ d := le_trans hfin_ge3 hfin_le_d
  obtain ⟨hg_ne, hgt⟩ := natDegree_sub_mul_gt_max_of_wronskian hwr hpar hu₀
  have hdu₀ : u₀.natDegree ≤ d - 1 := by
    have : u₀.natDegree < d := lt_of_le_of_lt (le_max_left _ _) hgt; omega
  have hdv₀ : v₀.natDegree ≤ d - 1 := by
    have : v₀.natDegree < d := lt_of_le_of_lt (le_max_right _ _) hgt; omega
  have hX0_ne : (X (0 : Fin 2) : MvPolynomial (Fin 2) L) ≠ 0 := MvPolynomial.X_ne_zero 0
  have hX0F_ne : am (X 0) ≠ 0 := fun h0 => hX0_ne (hinj (h0.trans (map_zero am).symm))
  have hΨ_inv0 : Ψ_std.symm (am (X 0)) = am 1 / am (X 0) := by
    dsimp [Ψ_std, am]
    rw [laurentMonomialCremona_symm_X_zero]
    norm_num
  have hΨ_inv1 : Ψ_std.symm (am (X 1)) = am (X 1) / am (X 0) := by
    dsimp [Ψ_std, am]
    rw [laurentMonomialCremona_symm_X_one]
    norm_num
    rw [inv_mul_eq_div]
  let evF : MvPolynomial (Fin 2) L →+* MvPolynomial (Fin 2) L :=
    (MvPolynomial.aeval (R := L) ![F₁, F₂]).toRingHom
  let P := sweepEliminant p q u₀ v₀ (X 0) 1 (X 1)
  obtain ⟨Z, hz_eq, hPF_Z, hd_pull, hPZ_ne, hPZ_not_mem, _, hdvd_j⟩ :=
    universal_sweepEliminant_integrality_and_derivation_dvd
      hwr hpar hu₀ φ Ψ_std hX0_ne hΨ_inv0 hΨ_inv1 hF₁ hF₂ hK
  have hMF_eq : MvPolynomial.aeval (R := L) ![F₁, F₂] (X (0 : Fin 2)) = F₁ := by simp
  rw [hMF_eq] at hz_eq hd_pull
  let PZ := (P.derivative.map evF).eval Z
  obtain ⟨_, hlc_ne, hP_top⟩ := sweepEliminant_coeff_top hwr hpar hu₀ (X 0) 1 (X 1)
  have hP_deg : P.natDegree = d := by
    apply le_antisymm
    · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
        (fun k hk => sweepEliminant_coeff_high p q u₀ v₀ (X 0) 1 (X 1) hk)
    · exact Polynomial.le_natDegree_of_ne_zero (hP_top ▸ MvPolynomial.C_ne_zero.mpr hlc_ne)
  -- Explicit bivHomog form of (P.map evF).eval Z = 0 and PZ:
  have hPF_biv :
      (P.map evF).eval Z =
        bivHomog d g F₁ Z - bivHomog (d - 1) v₀ F₁ Z + F₂ * bivHomog (d - 1) u₀ F₁ Z :=
    sweepEliminant_stdProj_map_eval p q u₀ v₀ F₁ F₂ Z
  have hPZ_biv :
      PZ =
        bivHomog (d - 1) g.derivative F₁ Z - bivHomog (d - 2) v₀.derivative F₁ Z +
          F₂ * bivHomog (d - 2) u₀.derivative F₁ Z :=
    derivative_sweepEliminant_stdProj_map_eval p q u₀ v₀ (by omega) F₁ F₂ Z
  -- Step 4a: j = 1 gives PZ ∣ bivHomog (d - 1) u₀ F₁ Z directly:
  have hsum_j1 :
      ∑ k ∈ Finset.range (P.natDegree + 1),
        MvPolynomial.aeval ![F₁, F₂] (pderiv (1 : Fin 2) (P.coeff k)) * Z ^ k =
      bivHomog (d - 1) u₀ F₁ Z := by
    rw [hP_deg]
    have hcoeff_P : ∀ k : ℕ,
        pderiv (1 : Fin 2) (P.coeff k) =
          (homogPoly (d - 1) u₀ (X (0 : Fin 2) : MvPolynomial (Fin 2) L)).coeff k := by
      intro k
      dsimp [P, sweepEliminant]
      simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul, one_mul,
        map_add, map_sub]
      rw [pderiv_one_homogPoly_X0_coeff, pderiv_one_homogPoly_X0_coeff, sub_zero, zero_add,
        Derivation.leibniz, pderiv_one_homogPoly_X0_coeff, smul_zero, zero_add]
      have hp11 : MvPolynomial.pderiv (1 : Fin 2) (X (1 : Fin 2) : MvPolynomial (Fin 2) L) = 1 := by
        simp [MvPolynomial.pderiv_X]
      rw [hp11, smul_eq_mul, mul_one]
    conv_lhs =>
      arg 2; ext k; rw [hcoeff_P k]
    have hnle_d : ¬ (d ≤ d - 1) := by omega
    rw [Finset.sum_range_succ, homogPoly_X0_coeff (d - 1) u₀ d]
    simp only [hnle_d, ↓reduceIte, map_zero, zero_mul, add_zero]
    unfold bivHomog
    have hd1 : d - 1 + 1 = d := by omega
    rw [hd1]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hk_le : k ≤ d - 1 := by
      have := Finset.mem_range.mp hk; omega
    rw [homogPoly_X0_coeff]
    simp [hk_le, map_mul, map_pow, MvPolynomial.algebraMap_eq]
  have hPZ_dvd_U : PZ ∣ bivHomog (d - 1) u₀ F₁ Z := by
    have h1 := hdvd_j 1
    rwa [hsum_j1] at h1
  -- Step 4b: j = 0 + Euler identity gives PZ ∣ bivHomog (d - 1) v₀ F₁ Z:
  have heuler_P :
      F₁ * (∑ k ∈ Finset.range (P.natDegree + 1),
          MvPolynomial.aeval ![F₁, F₂] (pderiv (0 : Fin 2) (P.coeff k)) * Z ^ k) +
        Z * PZ =
      bivHomog (d - 1) v₀ F₁ Z - F₂ * bivHomog (d - 1) u₀ F₁ Z := by
    rw [hP_deg]
    have hp01 : MvPolynomial.pderiv (0 : Fin 2) (X (1 : Fin 2) : MvPolynomial (Fin 2) L) = 0 := by
      simp [MvPolynomial.pderiv_X]
    have hcoeff_P0 : ∀ k : ℕ,
        MvPolynomial.aeval ![F₁, F₂] (pderiv (0 : Fin 2) (P.coeff k)) * Z ^ k =
          MvPolynomial.aeval ![F₁, F₂]
              (pderiv (0 : Fin 2) ((homogPoly d g (X 0)).coeff k)) * Z ^ k -
            MvPolynomial.aeval ![F₁, F₂]
              (pderiv (0 : Fin 2) ((homogPoly (d - 1) v₀ (X 0)).coeff k)) * Z ^ k +
            F₂ * (MvPolynomial.aeval ![F₁, F₂]
              (pderiv (0 : Fin 2) ((homogPoly (d - 1) u₀ (X 0)).coeff k)) * Z ^ k) := by
      intro k
      dsimp [P, sweepEliminant]
      simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul, one_mul,
        map_add, map_sub]
      rw [Derivation.leibniz, hp01, smul_zero, add_zero, Algebra.smul_def,
        Algebra.algebraMap_self, RingHom.id_apply, map_mul]
      simp only [MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero]
      ring
    conv_lhs =>
      arg 1; arg 2; arg 2; ext k; rw [hcoeff_P0 k]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have he_g := pderiv_zero_homogPoly_X0_euler d d (by omega) (le_refl d) g F₁ F₂ Z
    have he_v := pderiv_zero_homogPoly_X0_euler (d - 1) d (by omega) (by omega) v₀ F₁ F₂ Z
    have he_u := pderiv_zero_homogPoly_X0_euler (d - 1) d (by omega) (by omega) u₀ F₁ F₂ Z
    have hd11 : d - 1 - 1 = d - 2 := by omega
    rw [hd11] at he_v he_u
    have hcast_d1 : ((d - 1 : ℕ) : MvPolynomial (Fin 2) L) =
        ((d : ℕ) : MvPolynomial (Fin 2) L) - 1 := by
      have hd_eq : d = (d - 1) + 1 := by omega
      nth_rw 2 [hd_eq]
      push_cast; ring
    rw [hcast_d1] at he_v he_u
    have hPF0 : bivHomog d g F₁ Z - bivHomog (d - 1) v₀ F₁ Z +
        F₂ * bivHomog (d - 1) u₀ F₁ Z = 0 := by
      rw [← hPF_biv]; exact hPF_Z
    linear_combination he_g - he_v + F₂ * he_u + Z * hPZ_biv +
      ((d : ℕ) : MvPolynomial (Fin 2) L) * hPF0
  have hPZ_dvd_V : PZ ∣ bivHomog (d - 1) v₀ F₁ Z := by
    have h1 : PZ ∣ F₁ * (∑ k ∈ Finset.range (P.natDegree + 1),
        MvPolynomial.aeval ![F₁, F₂] (pderiv (0 : Fin 2) (P.coeff k)) * Z ^ k) + Z * PZ :=
      dvd_add (dvd_mul_of_dvd_right (hdvd_j 0) F₁) (dvd_mul_left PZ Z)
    rw [heuler_P] at h1
    have h2 : bivHomog (d - 1) v₀ F₁ Z =
        (bivHomog (d - 1) v₀ F₁ Z - F₂ * bivHomog (d - 1) u₀ F₁ Z) +
          F₂ * bivHomog (d - 1) u₀ F₁ Z := by ring
    rw [h2]
    exact dvd_add h1 (dvd_mul_of_dvd_right hPZ_dvd_U F₂)
  -- Step 4c: Primitive Bézout gives PZ ∣ F₁ ^ (N_ab + (d - 1)):
  have hX0_irr : Irreducible (X (0 : Fin 2) : MvPolynomial (Fin 2) L) := by
    simpa using irreducible_linear_mvPoly (L := L) (α := 1) (β := 0) (δ := 0) (Or.inl one_ne_zero)
  obtain ⟨hF₁_sqf, hF₁_nu⟩ := squarefree_aeval_of_irreducible hK hX0_irr
  rw [hMF_eq] at hF₁_sqf hF₁_nu
  have hF₁_ne : F₁ ≠ 0 := hF₁_sqf.ne_zero
  have hF₁F_ne : am F₁ ≠ 0 := fun h0 => hF₁_ne (hinj (h0.trans (map_zero am).symm))
  let N_ab := max au.natDegree bv.natDegree
  have hbez_homog :
      bivHomog N_ab au F₁ Z * bivHomog (d - 1) u₀ F₁ Z +
        bivHomog N_ab bv F₁ Z * bivHomog (d - 1) v₀ F₁ Z =
      F₁ ^ (N_ab + (d - 1)) := by
    apply hinj
    simp only [map_add, map_mul, map_pow]
    rw [bivHomog_eval_frac N_ab au (le_max_left _ _) hF₁_ne Z,
      bivHomog_eval_frac N_ab bv (le_max_right _ _) hF₁_ne Z,
      bivHomog_eval_frac (d - 1) u₀ hdu₀ hF₁_ne Z,
      bivHomog_eval_frac (d - 1) v₀ hdv₀ hF₁_ne Z]
    have hev1 : Polynomial.aeval (am Z / am F₁) au * Polynomial.aeval (am Z / am F₁) u₀ +
        Polynomial.aeval (am Z / am F₁) bv * Polynomial.aeval (am Z / am F₁) v₀ = 1 := by
      rw [← map_mul, ← map_mul, ← map_add, hbez, map_one]
    calc ((am F₁) ^ N_ab * Polynomial.aeval (am Z / am F₁) au) *
          ((am F₁) ^ (d - 1) * Polynomial.aeval (am Z / am F₁) u₀) +
          ((am F₁) ^ N_ab * Polynomial.aeval (am Z / am F₁) bv) *
          ((am F₁) ^ (d - 1) * Polynomial.aeval (am Z / am F₁) v₀)
        = (am F₁) ^ N_ab * (am F₁) ^ (d - 1) *
            (Polynomial.aeval (am Z / am F₁) au * Polynomial.aeval (am Z / am F₁) u₀ +
              Polynomial.aeval (am Z / am F₁) bv * Polynomial.aeval (am Z / am F₁) v₀) := by ring
      _ = (am F₁) ^ (N_ab + (d - 1)) := by rw [hev1, mul_one, ← pow_add]
  have hPZ_dvd_F₁pow : PZ ∣ F₁ ^ (N_ab + (d - 1)) := by
    rw [← hbez_homog]
    exact dvd_add (dvd_mul_of_dvd_right hPZ_dvd_U _) (dvd_mul_of_dvd_right hPZ_dvd_V _)
  -- Step 5: Lowest-terms decomposition φ(X 1) = W₁ / G₀, F₁ = G₀ * G₁, Z = G₁ * W₁:
  obtain ⟨W₁, G₀, hG₀_ne, hrel_W₁G₀, hφX1_eq⟩ := exists_relPrime_div_rep (φ (am (X 1)))
  have hrel_G₀W₁ : IsRelPrime G₀ W₁ := hrel_W₁G₀.symm
  have hG₀F_ne : am G₀ ≠ 0 := fun h0 => hG₀_ne (hinj (h0.trans (map_zero am).symm))
  have hZG₀_eq : Z * G₀ = W₁ * F₁ := by
    apply hinj
    rw [map_mul, map_mul, ← hz_eq, hφX1_eq]
    calc am F₁ * (am W₁ / am G₀) * am G₀
        = am F₁ * (am W₁ / am G₀ * am G₀) := by ring
      _ = am W₁ * am F₁ := by rw [div_mul_cancel₀ _ hG₀F_ne]; ring
  have hG₀_dvd_F₁ : G₀ ∣ F₁ :=
    hrel_G₀W₁.dvd_of_dvd_mul_left ⟨Z, by rw [← hZG₀_eq]; ring⟩
  rcases hG₀_dvd_F₁ with ⟨G₁, hF₁_fac⟩
  have hG₁_ne : G₁ ≠ 0 := right_ne_zero_of_mul (hF₁_fac ▸ hF₁_ne)
  have hG₁F_ne : am G₁ ≠ 0 := fun h0 => hG₁_ne (hinj (h0.trans (map_zero am).symm))
  have hZ_fac : Z = G₁ * W₁ := by
    apply mul_right_cancel₀ hG₀_ne
    calc Z * G₀ = W₁ * (G₀ * G₁) := by rw [hZG₀_eq, hF₁_fac]
      _ = (G₁ * W₁) * G₀ := by ring
  have hrel_G₀G₁ : IsRelPrime G₀ G₁ := by
    intro d_f hd0 hd1
    have hsq : d_f * d_f ∣ F₁ := by
      rw [hF₁_fac]; exact mul_dvd_mul hd0 hd1
    exact hF₁_sqf d_f hsq
  -- Step 6: Scale out G₁^(d - 1) from curve equation and G₁^(d - 2) from PZ, then eliminate F₂:
  have hcurve_prim :
      G₁ * bivHomog d g G₀ W₁ - bivHomog (d - 1) v₀ G₀ W₁ +
        F₂ * bivHomog (d - 1) u₀ G₀ W₁ = 0 := by
    have h0 := hPF_Z
    rw [hPF_biv, hF₁_fac, hZ_fac, bivHomog_mul_scale, bivHomog_mul_scale,
      bivHomog_mul_scale] at h0
    have hd_pow : G₁ ^ d = G₁ ^ (d - 1) * G₁ := by
      have : d = (d - 1) + 1 := by omega
      nth_rw 1 [this]; rw [pow_succ]
    rw [hd_pow] at h0
    have hfactor : G₁ ^ (d - 1) *
        (G₁ * bivHomog d g G₀ W₁ - bivHomog (d - 1) v₀ G₀ W₁ +
          F₂ * bivHomog (d - 1) u₀ G₀ W₁) = G₁ ^ (d - 1) * 0 := by
      linear_combination h0
    exact mul_left_cancel₀ (pow_ne_zero (d - 1) hG₁_ne) hfactor
  let Q₁ :=
    G₁ * bivHomog (d - 1) g.derivative G₀ W₁ - bivHomog (d - 2) v₀.derivative G₀ W₁ +
      F₂ * bivHomog (d - 2) u₀.derivative G₀ W₁
  have hPZ_fac : PZ = G₁ ^ (d - 2) * Q₁ := by
    rw [hPZ_biv, hF₁_fac, hZ_fac, bivHomog_mul_scale, bivHomog_mul_scale, bivHomog_mul_scale]
    dsimp [Q₁]
    have hd1_pow : G₁ ^ (d - 1) = G₁ ^ (d - 2) * G₁ := by
      have : d - 1 = (d - 2) + 1 := by omega
      nth_rw 1 [this]; rw [pow_succ]
    rw [hd1_pow]
    ring
  have hPZ_ne' : PZ ≠ 0 := hPZ_ne
  have hQ₁_ne : Q₁ ≠ 0 := right_ne_zero_of_mul (hPZ_fac ▸ hPZ_ne')
  have hg_deriv : g.derivative = v₀.derivative * p - u₀.derivative * q := by
    dsimp [g]
    rw [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_mul]
    linear_combination hpar
  have hWp_eq : W₀ * p = u₀ * g.derivative - u₀.derivative * g := by
    dsimp [W₀, g]; rw [hg_deriv]; ring
  have hgd_deg : g.derivative.natDegree ≤ d - 1 := by
    have := Polynomial.natDegree_derivative_le g; omega
  have hu₀'_deg : u₀.derivative.natDegree ≤ d - 2 := by
    by_cases hu'0 : u₀.derivative = 0
    · simp [hu'0]
    · have := (natDegree_and_leadingCoeff_derivative_of_ne_zero hu'0).1
      have := Polynomial.natDegree_derivative_le u₀
      omega
  have hv₀'_deg : v₀.derivative.natDegree ≤ d - 2 := by
    by_cases hv'0 : v₀.derivative = 0
    · simp [hv'0]
    · have := (natDegree_and_leadingCoeff_derivative_of_ne_zero hv'0).1
      have := Polynomial.natDegree_derivative_le v₀
      omega
  have hW₀_deg : W₀.natDegree ≤ 2 * d - 3 := by
    dsimp [W₀]
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
    · refine le_trans Polynomial.natDegree_mul_le ?_; omega
    · refine le_trans Polynomial.natDegree_mul_le ?_; omega
  have hWp_deg : (W₀ * p).natDegree ≤ 2 * d - 2 := by
    rw [hWp_eq]
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
    · refine le_trans Polynomial.natDegree_mul_le ?_; omega
    · by_cases hu'0 : u₀.derivative = 0
      · simp [hu'0]
      · refine le_trans Polynomial.natDegree_mul_le ?_; omega
  have hF₂_elim :
      bivHomog (d - 1) u₀ G₀ W₁ * Q₁ =
        G₁ * bivHomog (2 * d - 2) (W₀ * p) G₀ W₁ - bivHomog (2 * d - 3) W₀ G₀ W₁ := by
    have hid1 :
        bivHomog (d - 1) u₀ G₀ W₁ * bivHomog (d - 1) g.derivative G₀ W₁ -
          bivHomog (d - 2) u₀.derivative G₀ W₁ * bivHomog d g G₀ W₁ =
        bivHomog (2 * d - 2) (W₀ * p) G₀ W₁ := by
      apply hinj
      simp only [map_sub, map_mul]
      rw [bivHomog_eval_frac (d - 1) u₀ hdu₀ hG₀_ne W₁,
        bivHomog_eval_frac (d - 1) g.derivative hgd_deg hG₀_ne W₁,
        bivHomog_eval_frac (d - 2) u₀.derivative hu₀'_deg hG₀_ne W₁,
        bivHomog_eval_frac d g (le_refl d) hG₀_ne W₁,
        bivHomog_eval_frac (2 * d - 2) (W₀ * p) hWp_deg hG₀_ne W₁, hWp_eq]
      simp only [map_sub, map_mul]
      have hp1 : (am G₀) ^ (d - 1) * (am G₀) ^ (d - 1) = (am G₀) ^ (2 * d - 2) := by
        rw [← pow_add]; congr 1; omega
      have hp2 : (am G₀) ^ (d - 2) * (am G₀) ^ d = (am G₀) ^ (2 * d - 2) := by
        rw [← pow_add]; congr 1; omega
      calc ((am G₀) ^ (d - 1) * Polynomial.aeval (am W₁ / am G₀) u₀) *
            ((am G₀) ^ (d - 1) * Polynomial.aeval (am W₁ / am G₀) g.derivative) -
            ((am G₀) ^ (d - 2) * Polynomial.aeval (am W₁ / am G₀) u₀.derivative) *
            ((am G₀) ^ d * Polynomial.aeval (am W₁ / am G₀) g)
          = ((am G₀) ^ (d - 1) * (am G₀) ^ (d - 1)) *
              (Polynomial.aeval (am W₁ / am G₀) u₀ *
                Polynomial.aeval (am W₁ / am G₀) g.derivative) -
            ((am G₀) ^ (d - 2) * (am G₀) ^ d) *
              (Polynomial.aeval (am W₁ / am G₀) u₀.derivative *
                Polynomial.aeval (am W₁ / am G₀) g) := by ring
        _ = _ := by rw [hp1, hp2]; ring
    have hid2 :
        bivHomog (d - 1) u₀ G₀ W₁ * bivHomog (d - 2) v₀.derivative G₀ W₁ -
          bivHomog (d - 2) u₀.derivative G₀ W₁ * bivHomog (d - 1) v₀ G₀ W₁ =
        bivHomog (2 * d - 3) W₀ G₀ W₁ := by
      apply hinj
      simp only [map_sub, map_mul]
      rw [bivHomog_eval_frac (d - 1) u₀ hdu₀ hG₀_ne W₁,
        bivHomog_eval_frac (d - 2) v₀.derivative hv₀'_deg hG₀_ne W₁,
        bivHomog_eval_frac (d - 2) u₀.derivative hu₀'_deg hG₀_ne W₁,
        bivHomog_eval_frac (d - 1) v₀ hdv₀ hG₀_ne W₁,
        bivHomog_eval_frac (2 * d - 3) W₀ hW₀_deg hG₀_ne W₁]
      dsimp [W₀]
      simp only [map_sub, map_mul]
      have hp1 : (am G₀) ^ (d - 1) * (am G₀) ^ (d - 2) = (am G₀) ^ (2 * d - 3) := by
        rw [← pow_add]; congr 1; omega
      have hp2 : (am G₀) ^ (d - 2) * (am G₀) ^ (d - 1) = (am G₀) ^ (2 * d - 3) := by
        rw [← pow_add]; congr 1; omega
      calc ((am G₀) ^ (d - 1) * Polynomial.aeval (am W₁ / am G₀) u₀) *
            ((am G₀) ^ (d - 2) * Polynomial.aeval (am W₁ / am G₀) v₀.derivative) -
            ((am G₀) ^ (d - 2) * Polynomial.aeval (am W₁ / am G₀) u₀.derivative) *
            ((am G₀) ^ (d - 1) * Polynomial.aeval (am W₁ / am G₀) v₀)
          = ((am G₀) ^ (d - 1) * (am G₀) ^ (d - 2)) *
              (Polynomial.aeval (am W₁ / am G₀) u₀ *
                Polynomial.aeval (am W₁ / am G₀) v₀.derivative) -
            ((am G₀) ^ (d - 2) * (am G₀) ^ (d - 1)) *
              (Polynomial.aeval (am W₁ / am G₀) u₀.derivative *
                Polynomial.aeval (am W₁ / am G₀) v₀) := by ring
        _ = _ := by rw [hp1, hp2]; ring
    dsimp [Q₁]
    linear_combination G₁ * hid1 - hid2 +
      bivHomog (d - 2) u₀.derivative G₀ W₁ * hcurve_prim
  -- Step 7: Prove IsUnit Q₁:
  have hbiv_mod_G₀ : ∀ (n : ℕ) (h : Polynomial L),
      G₀ ∣ (bivHomog n h G₀ W₁ - MvPolynomial.C (h.coeff n) * W₁ ^ n) := by
    intro n h
    unfold bivHomog
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, add_sub_cancel_right]
    refine Finset.dvd_sum (fun k hk => ?_)
    have hk_lt : k < n := Finset.mem_range.mp hk
    have hexp : n - k = (n - k - 1) + 1 := by omega
    rw [hexp, pow_succ]
    exact ⟨MvPolynomial.C (h.coeff k) * G₀ ^ (n - k - 1) * W₁ ^ k, by ring⟩
  have hQ₁_unit : IsUnit Q₁ := by
    by_contra hQ₁_nu
    obtain ⟨ϖ, hϖ_irr, hϖ_Q₁⟩ := WfDvdMonoid.exists_irreducible_factor hQ₁_nu hQ₁_ne
    have hϖ_prime : Prime ϖ := hϖ_irr.prime
    have hϖ_PZ : ϖ ∣ PZ := by
      rw [hPZ_fac]; exact dvd_mul_of_dvd_right hϖ_Q₁ _
    have hϖ_F₁ : ϖ ∣ F₁ :=
      hϖ_prime.dvd_of_dvd_pow (dvd_trans hϖ_PZ hPZ_dvd_F₁pow)
    rw [hF₁_fac] at hϖ_F₁
    rcases hϖ_prime.dvd_or_dvd hϖ_F₁ with hϖ_G₀ | hϖ_G₁
    · have hndvd_G₁ : ¬ (ϖ ∣ G₁) := fun hd => hϖ_irr.not_isUnit (hrel_G₀G₁ hϖ_G₀ hd)
      have hndvd_W₁ : ¬ (ϖ ∣ W₁) := fun hd => hϖ_irr.not_isUnit (hrel_G₀W₁ hϖ_G₀ hd)
      have hcheck_top : ∀ (h : Polynomial L),
          PZ ∣ bivHomog (d - 1) h F₁ Z → h.coeff (d - 1) ≠ 0 → False := by
        intro h hPZ_h hcoeff_ne
        have hϖ_bh : ϖ ∣ G₁ ^ (d - 1) * bivHomog (d - 1) h G₀ W₁ := by
          rw [← bivHomog_mul_scale, ← hF₁_fac, ← hZ_fac]
          exact dvd_trans hϖ_PZ hPZ_h
        have hϖ_bh0 : ϖ ∣ bivHomog (d - 1) h G₀ W₁ :=
          (hϖ_prime.dvd_or_dvd hϖ_bh).resolve_left (fun hd => hndvd_G₁ (hϖ_prime.dvd_of_dvd_pow hd))
        have hϖ_diff : ϖ ∣ (bivHomog (d - 1) h G₀ W₁ - MvPolynomial.C (h.coeff (d - 1)) * W₁ ^ (d - 1)) :=
          dvd_trans hϖ_G₀ (hbiv_mod_G₀ (d - 1) h)
        have hϖ_top : ϖ ∣ MvPolynomial.C (h.coeff (d - 1)) * W₁ ^ (d - 1) := by
          have : MvPolynomial.C (h.coeff (d - 1)) * W₁ ^ (d - 1) =
              bivHomog (d - 1) h G₀ W₁ -
                (bivHomog (d - 1) h G₀ W₁ - MvPolynomial.C (h.coeff (d - 1)) * W₁ ^ (d - 1)) := by
            ring
          rw [this]; exact dvd_sub hϖ_bh0 hϖ_diff
        rcases hϖ_prime.dvd_or_dvd hϖ_top with hC | hWpow
        · exact hϖ_irr.not_isUnit
            (isUnit_of_dvd_unit hC ⟨Units.map MvPolynomial.C.toMonoidHom (Units.mk0 _ hcoeff_ne), rfl⟩)
        · exact hndvd_W₁ (hϖ_prime.dvd_of_dvd_pow hWpow)
      by_cases hu_top : u₀.coeff (d - 1) ≠ 0
      · exact hcheck_top u₀ hPZ_dvd_U hu_top
      · push Not at hu_top
        by_cases hv_top : v₀.coeff (d - 1) ≠ 0
        · exact hcheck_top v₀ hPZ_dvd_V hv_top
        · push Not at hv_top
          have hG₀_u : G₀ ∣ bivHomog (d - 1) u₀ G₀ W₁ := by
            simpa [hu_top] using hbiv_mod_G₀ (d - 1) u₀
          have hG₀_v : G₀ ∣ bivHomog (d - 1) v₀ G₀ W₁ := by
            simpa [hv_top] using hbiv_mod_G₀ (d - 1) v₀
          have hG₀_Gg : G₀ ∣ G₁ * bivHomog d g G₀ W₁ := by
            have : G₁ * bivHomog d g G₀ W₁ =
                bivHomog (d - 1) v₀ G₀ W₁ - F₂ * bivHomog (d - 1) u₀ G₀ W₁ := by
              linear_combination hcurve_prim
            rw [this]
            exact dvd_sub hG₀_v (dvd_mul_of_dvd_right hG₀_u F₂)
          have hϖ_bg : ϖ ∣ bivHomog d g G₀ W₁ :=
            (hϖ_prime.dvd_or_dvd (dvd_trans hϖ_G₀ hG₀_Gg)).resolve_left hndvd_G₁
          have hϖ_diff := dvd_trans hϖ_G₀ (hbiv_mod_G₀ d g)
          have hϖ_top : ϖ ∣ MvPolynomial.C (g.coeff d) * W₁ ^ d := by
            have : MvPolynomial.C (g.coeff d) * W₁ ^ d =
                bivHomog d g G₀ W₁ - (bivHomog d g G₀ W₁ - MvPolynomial.C (g.coeff d) * W₁ ^ d) := by
              ring
            rw [this]; exact dvd_sub hϖ_bg hϖ_diff
          rcases hϖ_prime.dvd_or_dvd hϖ_top with hC | hWpow
          · exact hϖ_irr.not_isUnit
              (isUnit_of_dvd_unit hC ⟨Units.map MvPolynomial.C.toMonoidHom (Units.mk0 _ hlc_ne), rfl⟩)
          · exact hndvd_W₁ (hϖ_prime.dvd_of_dvd_pow hWpow)
    · have hndvd_G₀ : ¬ (ϖ ∣ G₀) := fun hd => hϖ_irr.not_isUnit (hrel_G₀G₁ hd hϖ_G₁)
      have hϖ_bW₀ : ϖ ∣ bivHomog (2 * d - 3) W₀ G₀ W₁ := by
        have : bivHomog (2 * d - 3) W₀ G₀ W₁ =
            G₁ * bivHomog (2 * d - 2) (W₀ * p) G₀ W₁ - bivHomog (d - 1) u₀ G₀ W₁ * Q₁ := by
          linear_combination hF₂_elim
        rw [this]
        exact dvd_sub (dvd_mul_of_dvd_left hϖ_G₁ _) (dvd_mul_of_dvd_right hϖ_Q₁ _)
      obtain ⟨SW, hSW_len, hW₀_prod⟩ := exists_list_linear_factorization_algClosed W₀ hW₀_ne
      have hSW_le : SW.length ≤ 2 * d - 3 := by omega
      have hbW₀_prod := bivHomog_linear_list_prod (2 * d - 3) W₀.leadingCoeff SW hSW_le hG₀_ne W₁
      rw [← hW₀_prod] at hbW₀_prod
      rw [hbW₀_prod] at hϖ_bW₀
      have hW₀_lc_ne : W₀.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hW₀_ne
      have hϖ_list : ϖ ∣ (SW.map (fun β => W₁ - MvPolynomial.C β * G₀)).prod := by
        rcases hϖ_prime.dvd_or_dvd hϖ_bW₀ with hCG | hL
        · exfalso
          rcases hϖ_prime.dvd_or_dvd hCG with hC | hGpow
          · exact hϖ_irr.not_isUnit
              (isUnit_of_dvd_unit hC
                ⟨Units.map MvPolynomial.C.toMonoidHom (Units.mk0 _ hW₀_lc_ne), rfl⟩)
          · exact hndvd_G₀ (hϖ_prime.dvd_of_dvd_pow hGpow)
        · exact hL
      have hex_β : ∃ β : L, ϖ ∣ W₁ - MvPolynomial.C β * G₀ := by
        clear hϖ_bW₀ hbW₀_prod hSW_le hW₀_prod hSW_len
        induction SW with
        | nil =>
          rw [List.map_nil, List.prod_nil] at hϖ_list
          exact False.elim (hϖ_irr.not_isUnit (isUnit_of_dvd_one hϖ_list))
        | cons β SW' ih =>
          rw [List.map_cons, List.prod_cons] at hϖ_list
          rcases hϖ_prime.dvd_or_dvd hϖ_list with h1 | h2
          · exact ⟨β, h1⟩
          · exact ih h2
      rcases hex_β with ⟨β, hϖ_Rβ⟩
      have hϖ_u_mod : ϖ ∣ (bivHomog (d - 1) u₀ G₀ W₁ - MvPolynomial.C (u₀.eval β) * G₀ ^ (d - 1)) :=
        dvd_trans hϖ_Rβ (bivHomog_mod_linear (d - 1) u₀ hdu₀ G₀ W₁ β)
      have hϖ_v_mod : ϖ ∣ (bivHomog (d - 1) v₀ G₀ W₁ - MvPolynomial.C (v₀.eval β) * G₀ ^ (d - 1)) :=
        dvd_trans hϖ_Rβ (bivHomog_mod_linear (d - 1) v₀ hdv₀ G₀ W₁ β)
      have hϖ_F₂_G₀ :
          ϖ ∣ (MvPolynomial.C (u₀.eval β) * F₂ - MvPolynomial.C (v₀.eval β)) * G₀ ^ (d - 1) := by
        have hcomb :
            (MvPolynomial.C (u₀.eval β) * F₂ - MvPolynomial.C (v₀.eval β)) * G₀ ^ (d - 1) =
              (G₁ * bivHomog d g G₀ W₁ - bivHomog (d - 1) v₀ G₀ W₁ +
                F₂ * bivHomog (d - 1) u₀ G₀ W₁) +
              (- (G₁ * bivHomog d g G₀ W₁) +
                (bivHomog (d - 1) v₀ G₀ W₁ - MvPolynomial.C (v₀.eval β) * G₀ ^ (d - 1)) -
                F₂ * (bivHomog (d - 1) u₀ G₀ W₁ - MvPolynomial.C (u₀.eval β) * G₀ ^ (d - 1))) := by
          ring
        rw [hcomb, hcurve_prim, zero_add]
        exact dvd_sub
          (dvd_add (dvd_neg.mpr (dvd_mul_of_dvd_left hϖ_G₁ _)) hϖ_v_mod)
          (dvd_mul_of_dvd_right hϖ_u_mod F₂)
      have hϖ_linF₂ : ϖ ∣ MvPolynomial.C (u₀.eval β) * F₂ - MvPolynomial.C (v₀.eval β) :=
        (hϖ_prime.dvd_or_dvd hϖ_F₂_G₀).resolve_right
          (fun hd => hndvd_G₀ (hϖ_prime.dvd_of_dvd_pow hd))
      have huβ_ne : u₀.eval β ≠ 0 := by
        intro hu0
        rw [hu0, map_zero, zero_mul, zero_sub, dvd_neg] at hϖ_linF₂
        have hv0 : v₀.eval β = 0 := by
          by_contra hv_ne
          exact hϖ_irr.not_isUnit
            (isUnit_of_dvd_unit hϖ_linF₂
              ⟨Units.map MvPolynomial.C.toMonoidHom (Units.mk0 _ hv_ne), rfl⟩)
        have h1 := congrArg (Polynomial.eval β) hbez
        simp [Polynomial.eval_add, Polynomial.eval_mul, hu0, hv0] at h1
      have hϖ_F₂_sub : ϖ ∣ F₂ - MvPolynomial.C (v₀.eval β / u₀.eval β) := by
        rcases hϖ_linF₂ with ⟨Q_lin, hQ_lin⟩
        refine ⟨MvPolynomial.C (u₀.eval β)⁻¹ * Q_lin, ?_⟩
        calc F₂ - MvPolynomial.C (v₀.eval β / u₀.eval β)
            = MvPolynomial.C ((u₀.eval β)⁻¹ * u₀.eval β) * F₂ -
                MvPolynomial.C ((u₀.eval β)⁻¹ * v₀.eval β) := by
              rw [inv_mul_cancel₀ huβ_ne, map_one, one_mul, div_eq_inv_mul]
          _ = MvPolynomial.C (u₀.eval β)⁻¹ *
                (MvPolynomial.C (u₀.eval β) * F₂ - MvPolynomial.C (v₀.eval β)) := by
              simp only [map_mul]; ring
          _ = ϖ * (MvPolynomial.C (u₀.eval β)⁻¹ * Q_lin) := by rw [hQ_lin]; ring
      have hϖ_F₁_sub : ϖ ∣ F₁ - MvPolynomial.C 0 := by
        rw [map_zero, sub_zero, hF₁_fac]
        exact dvd_mul_of_dvd_right hϖ_G₁ G₀
      have hϖ_jb := dvd_jacobianBracket_of_dvd_sub_C hϖ_F₁_sub hϖ_F₂_sub
      rcases hK with ⟨κ, hκ⟩
      rw [hκ] at hϖ_jb
      exact hϖ_irr.not_isUnit
        (isUnit_of_dvd_unit hϖ_jb ⟨Units.map MvPolynomial.C.toMonoidHom κ, rfl⟩)
  -- Step 8: Q₁ = C c (c ≠ 0), ¬ IsUnit G₀, and pullback of G₀^(d - 2):
  obtain ⟨c, hc_ne, hQ₁_eq⟩ := exists_eq_C_of_isUnit_mvPoly hQ₁_unit
  have hPZ_eq : PZ = MvPolynomial.C c * G₁ ^ (d - 2) := by
    rw [hPZ_fac, hQ₁_eq]; ring
  have hG₀_nu : ¬ IsUnit G₀ := by
    intro hG₀_u
    obtain ⟨c₀, hc₀_ne, hG₀_c⟩ := exists_eq_C_of_isUnit_mvPoly hG₀_u
    have hG₁_in : G₁ = MvPolynomial.C c₀⁻¹ * F₁ := by
      rw [hF₁_fac, hG₀_c, ← mul_assoc, ← MvPolynomial.C_mul, inv_mul_cancel₀ hc₀_ne,
        map_one, one_mul]
    have hPZ_in : PZ = MvPolynomial.aeval ![F₁, F₂]
        (MvPolynomial.C c * (MvPolynomial.C c₀⁻¹ * X (0 : Fin 2)) ^ (d - 2)) := by
      rw [hPZ_eq, hG₁_in]
      simp [map_mul, map_pow, MvPolynomial.algebraMap_eq]
    apply hPZ_not_mem
    change am PZ ∈ kellerSubfield F₁ F₂
    rw [hPZ_in]
    exact (mem_kellerSubfield_iff hK _).mpr
      ⟨MvPolynomial.C c * (MvPolynomial.C c₀⁻¹ * X (0 : Fin 2)) ^ (d - 2), 1, one_ne_zero,
        by dsimp [am]; simp⟩
  have hT₁_ne : sweepT₁ p u₀ ≠ 0 := by
    intro h0
    have hev := congrArg evalGammaZero h0
    have h1 : evalGammaZero (sweepT₁ p u₀) = p := by
      dsimp [sweepT₁]
      rw [map_add, map_mul]
      have hX0_ev : evalGammaZero (X (0 : Fin 2) : MvPolynomial (Fin 2) L) = 0 := by
        simp [evalGammaZero]
      have hX1_id : ∀ h : Polynomial L,
          evalGammaZero (Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) L) h) = h := by
        intro h
        let p1 : Polynomial L →ₐ[L] Polynomial L :=
          evalGammaZero.comp (Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) L))
        let p2 : Polynomial L →ₐ[L] Polynomial L := AlgHom.id L (Polynomial L)
        have hp : p1 = p2 := by apply Polynomial.algHom_ext; simp [p1, p2, evalGammaZero]
        exact congrArg (fun ψ => ψ h) hp
      rw [hX0_ev, hX1_id, hX1_id, zero_mul, add_zero]
    rw [h1, map_zero] at hev
    exact hp_ne hev
  have hT₁F_ne : am (sweepT₁ p u₀) ≠ 0 :=
    fun h0 => hT₁_ne (hinj (h0.trans (map_zero am).symm))
  have hφ_symm_F₁ : φ.symm (am F₁) = am 1 / am (sweepT₁ p u₀) := by
    have h1 : Ψ_std (am (X 0)) = (am (X 0))⁻¹ := by
      dsimp [Ψ_std, am]; rw [laurentMonomialCremona_X_zero]; norm_num
    have h2 := congrArg φ.symm hF₁
    change φ.symm (am F₁) = _ at h2
    rw [AlgEquiv.symm_apply_apply, h1, map_inv₀, sweepFieldEmbedding_algebraMap] at h2
    simp only [MvPolynomial.aeval_X, Matrix.cons_val_zero] at h2
    rw [h2, map_one, one_div]
  have hφ_symm_F₂ : φ.symm (am F₂) = am (sweepT₂ q v₀) / am (sweepT₁ p u₀) := by
    have h1 : Ψ_std (am (X 1)) = am (X 1) / am (X 0) := by
      dsimp [Ψ_std, am]; rw [laurentMonomialCremona_X_one]; norm_num
      rw [inv_mul_eq_div]
    have h2 := congrArg φ.symm hF₂
    change φ.symm (am F₂) = _ at h2
    rw [AlgEquiv.symm_apply_apply, h1, map_div₀,
      sweepFieldEmbedding_algebraMap, sweepFieldEmbedding_algebraMap] at h2
    simpa using h2
  have hgW_ne : (X 0 * Polynomial.aeval (X (1 : Fin 2)) W₀ : MvPolynomial (Fin 2) L) ≠ 0 :=
    mul_ne_zero hX0_ne (fun h0 => hW₀_ne (aeval_X_one_injective (h0.trans (map_zero _).symm)))
  have hgWF_ne : am (X 0 * Polynomial.aeval (X (1 : Fin 2)) W₀) ≠ 0 :=
    fun h0 => hgW_ne (hinj (h0.trans (map_zero am).symm))
  have hG₀_pull_pow :
      (φ.symm (am G₀)) ^ (d - 2) =
        am (- MvPolynomial.C c * sweepT₁ p u₀) /
          am (X 0 * Polynomial.aeval (X (1 : Fin 2)) W₀) := by
    have hPZ_pull : φ.symm (am PZ) =
        am (MvPolynomial.C c) * (φ.symm (am G₁)) ^ (d - 2) := by
      dsimp [PZ] at hPZ_eq
      rw [show am ((P.derivative.map evF).eval Z) = am (MvPolynomial.C c * G₁ ^ (d - 2)) from
          congrArg am hPZ_eq, map_mul, map_pow, map_mul, map_pow]
      have hCc : φ.symm (am (MvPolynomial.C c)) = am (MvPolynomial.C c) := by
        have h1 : am (MvPolynomial.C c) = algebraMap L _ c := by
          rw [IsScalarTower.algebraMap_apply L (MvPolynomial (Fin 2) L), MvPolynomial.algebraMap_eq]
        rw [h1, AlgEquiv.commutes]
      rw [hCc]
    have hF₁_pull_fac : φ.symm (am F₁) = φ.symm (am G₀) * φ.symm (am G₁) := by
      rw [hF₁_fac, map_mul, map_mul]
    have hG₁_ne_pull : φ.symm (am G₁) ≠ 0 :=
      fun h0 => hG₁F_ne (φ.symm.injective (h0.trans (map_zero _).symm))
    have hG₀_ne_pull : φ.symm (am G₀) ≠ 0 :=
      fun h0 => hG₀F_ne (φ.symm.injective (h0.trans (map_zero _).symm))
    have hpow_d1 : (φ.symm (am F₁)) ^ (d - 1) =
        φ.symm (am F₁) * (φ.symm (am G₀)) ^ (d - 2) * (φ.symm (am G₁)) ^ (d - 2) := by
      have : d - 1 = 1 + (d - 2) := by omega
      rw [this, pow_add, pow_one, hF₁_pull_fac, mul_pow]
      ring
    have heq1 := hd_pull
    change φ.symm (am PZ) =
      - (φ.symm (am F₁)) ^ (d - 1) * am (X 0 * Polynomial.aeval (X (1 : Fin 2)) W₀) at heq1
    rw [hPZ_pull, hpow_d1] at heq1
    have hcancel :
        am (MvPolynomial.C c) =
          - φ.symm (am F₁) * (φ.symm (am G₀)) ^ (d - 2) *
            am (X 0 * Polynomial.aeval (X (1 : Fin 2)) W₀) := by
      apply mul_right_cancel₀ (pow_ne_zero (d - 2) hG₁_ne_pull)
      linear_combination heq1
    rw [hφ_symm_F₁, map_one] at hcancel
    rw [eq_div_iff hgWF_ne]
    conv_rhs => rw [map_mul, map_neg]
    have hmul : - am (MvPolynomial.C c) * am (sweepT₁ p u₀) =
        (am (sweepT₁ p u₀) * (1 / am (sweepT₁ p u₀))) *
          ((φ.symm (am G₀)) ^ (d - 2) *
            am (X 0 * Polynomial.aeval (X (1 : Fin 2)) W₀)) := by
      linear_combination - am (sweepT₁ p u₀) * hcancel
    rw [mul_one_div_cancel hT₁F_ne, one_mul] at hmul
    exact hmul.symm
  -- Step 9: Split into d ≥ 4 (gammaValuation parity/divisibility) vs d = 3 (Jacobian degree bound):
  by_cases hd4 : 4 ≤ d
  · have hnum_ev : evalGammaZero (- MvPolynomial.C c * sweepT₁ p u₀) ≠ 0 := by
      have h1 : evalGammaZero (- MvPolynomial.C c * sweepT₁ p u₀) = - Polynomial.C c * p := by
        dsimp [sweepT₁]
        simp only [map_neg, map_mul, map_add]
        have hX0_ev : evalGammaZero (X (0 : Fin 2) : MvPolynomial (Fin 2) L) = 0 := by
          simp [evalGammaZero]
        have hC_ev : evalGammaZero (MvPolynomial.C c : MvPolynomial (Fin 2) L) =
            Polynomial.C c := by
          rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, Polynomial.algebraMap_eq]
        have hX1_id : ∀ h : Polynomial L,
            evalGammaZero (Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) L) h) = h := by
          intro h
          let p1 : Polynomial L →ₐ[L] Polynomial L :=
            evalGammaZero.comp (Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) L))
          let p2 : Polynomial L →ₐ[L] Polynomial L := AlgHom.id L (Polynomial L)
          have hp : p1 = p2 := by apply Polynomial.algHom_ext; simp [p1, p2, evalGammaZero]
          exact congrArg (fun ψ => ψ h) hp
        rw [hC_ev, hX0_ev, hX1_id, hX1_id, zero_mul, add_zero]
      rw [h1]
      exact mul_ne_zero (neg_ne_zero.mpr (Polynomial.C_ne_zero.mpr hc_ne)) hp_ne
    obtain ⟨hnum_ne, hnum_ord⟩ := evalGammaZero_ne_zero_iff_gammaOrdPoly_eq_zero.mp hnum_ev
    have hW₀_ev : evalGammaZero
        (Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) L) W₀) ≠ 0 := by
      have h1 : evalGammaZero
          (Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) L) W₀) = W₀ := by
        let p1 : Polynomial L →ₐ[L] Polynomial L :=
          evalGammaZero.comp (Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) L))
        let p2 : Polynomial L →ₐ[L] Polynomial L := AlgHom.id L (Polynomial L)
        have hp : p1 = p2 := by apply Polynomial.algHom_ext; simp [p1, p2, evalGammaZero]
        exact congrArg (fun ψ => ψ W₀) hp
      rw [h1]; exact hW₀_ne
    obtain ⟨hW₀_mv_ne, hW₀_ord⟩ := evalGammaZero_ne_zero_iff_gammaOrdPoly_eq_zero.mp hW₀_ev
    have hden_ord :
        gammaOrdPoly ((X (0 : Fin 2) : MvPolynomial (Fin 2) L) *
          Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) L) W₀) = 1 := by
      rw [gammaOrdPoly_mul hX0_ne hW₀_mv_ne, gammaOrdPoly_X_zero, hW₀_ord]
    have hval_rhs :
        gammaValuation
          (am (- MvPolynomial.C c * sweepT₁ p u₀) /
            am (X 0 * Polynomial.aeval (X (1 : Fin 2)) W₀)) = -1 := by
      rw [gammaValuation_eq_sub hnum_ne hgW_ne rfl, hnum_ord, hden_ord]
      norm_num
    have hG₀_ne_pull : φ.symm (am G₀) ≠ 0 :=
      fun h0 => hG₀F_ne (φ.symm.injective (h0.trans (map_zero _).symm))
    have hval_pow : ∀ m : ℕ,
        gammaValuation ((φ.symm (am G₀)) ^ m) =
          (m : ℤ) * gammaValuation (φ.symm (am G₀)) := by
      intro m
      induction m with
      | zero =>
        rw [pow_zero, Nat.cast_zero, zero_mul, ← map_one am,
          gammaValuation_algebraMap (one_ne_zero : (1 : MvPolynomial (Fin 2) L) ≠ 0)]
        have h1 : evalGammaZero (1 : MvPolynomial (Fin 2) L) ≠ 0 := by simp [evalGammaZero]
        rw [(evalGammaZero_ne_zero_iff_gammaOrdPoly_eq_zero.mp h1).2]
        rfl
      | succ m ih =>
        rw [pow_succ, gammaValuation_mul (pow_ne_zero m hG₀_ne_pull) hG₀_ne_pull, ih]
        push_cast; ring
    have hval_eq := congrArg gammaValuation hG₀_pull_pow
    rw [hval_pow (d - 2), hval_rhs] at hval_eq
    have hd2_ge2 : (2 : ℤ) ≤ ((d - 2 : ℕ) : ℤ) := by omega
    exact no_int_mul_eq_neg_one hd2_ge2 hval_eq
  · have hd3 : d = 3 := by omega
    have hd2_eq1 : d - 2 = 1 := by omega
    rw [hd2_eq1, pow_one] at hG₀_pull_pow
    have hWp_deg4 : (W₀ * p).natDegree ≤ 4 := by
      have h3 : 2 * d - 2 = 4 := by omega
      exact h3 ▸ hWp_deg
    have hF₂_elim3 :
        MvPolynomial.C c * bivHomog 2 u₀ G₀ W₁ =
          G₁ * bivHomog 4 (W₀ * p) G₀ W₁ - bivHomog 3 W₀ G₀ W₁ := by
      have h1 := hF₂_elim
      have h3a : d - 1 = 2 := by omega
      have h3b : 2 * d - 2 = 4 := by omega
      have h3c : 2 * d - 3 = 3 := by omega
      rw [hQ₁_eq, h3a, h3b, h3c, mul_comm _ (MvPolynomial.C c)] at h1
      exact h1
    exact not_standardProjectivePost_d_eq_three_algClosed hwr hpar hu₀ hbez hd3 φ hK
      hG₀_ne hG₀_nu hrel_G₀W₁ hc_ne hφX1_eq hT₁_ne hφ_symm_F₁ hφ_symm_F₂
      hgW_ne hG₀_pull_pow hWp_deg4 hF₂_elim3

private theorem pderiv_map_mvPoly_local {K L : Type*} [CommRing K] [CommRing L] (iKL : K →+* L)
    (i : Fin 2) (P : MvPolynomial (Fin 2) K) :
    MvPolynomial.pderiv i (MvPolynomial.map iKL P) =
      MvPolynomial.map iKL (MvPolynomial.pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.map_C, pderiv_C, pderiv_C, map_zero]
  | add P₁ P₂ ih₁ ih₂ =>
    rw [map_add, map_add, ih₁, ih₂, map_add, map_add]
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

private theorem map_aeval_X_poly_local {K L : Type*} [CommRing K] [CommRing L] (iKL : K →+* L)
    (j : Fin 2) (f : Polynomial K) :
    MvPolynomial.map iKL (Polynomial.aeval (X j : MvPolynomial (Fin 2) K) f) =
      Polynomial.aeval (X j : MvPolynomial (Fin 2) L) (f.map iKL) := by
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ =>
    rw [map_add, map_add, ih₁, ih₂, Polynomial.map_add, map_add]
  | monomial n c =>
    rw [Polynomial.aeval_monomial, Polynomial.map_monomial, Polynomial.aeval_monomial]
    simp [MvPolynomial.algebraMap_eq]

/-- **General-Field Unconditional Exclusion of Arbitrary Pre-Cremona `φ ∈ Cr₂(K)` × Standard
Projective Inversion `Ψ_std(U, V) = (1/U, V/U)` (Zero `IsRelPrime u v` Hypothesis)**:
over **any** characteristic-zero field `K`, for **every** non-collinear polynomial curve `(p, q)`
of **any** degree, **every** nonzero tangent-parallel velocity `(u, v)` (without coprimality), and
**every** arbitrary-depth birational transformation `φ ∈ Cr₂(K)` (including infinite center, odd
rational Jacobian order, and genuinely non-bi-fibered oblique denominator cancellation),
`F = Ψ_std ∘ T ∘ Φ` is **never** a planar Keller pair. -/
theorem not_isPlanarKellerPair_of_arbitrary_preCremona_standardProjectivePost
    {K : Type*} [Field K] [CharZero K]
    {p q u v : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0)
    (φ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    {F₁ F₂ : MvPolynomial (Fin 2) K}
    (hF₁ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₁ =
      φ (sweepFieldEmbedding hwr hpar hu
        (laurentMonomialCremona K (-1) 0 (-1) 1 (Or.inr (by norm_num))
          (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)))))
    (hF₂ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₂ =
      φ (sweepFieldEmbedding hwr hpar hu
        (laurentMonomialCremona K (-1) 0 (-1) 1 (Or.inr (by norm_num))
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
    intro h0
    apply hwr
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
            map_add, map_mul, MvPolynomial.map_X, map_aeval_X_poly_local]; rfl
        · simp only [MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero, sweepT₂,
            map_add, map_mul, MvPolynomial.map_X, map_aeval_X_poly_local]; rfl
    exact fun z => congrArg (fun ψ => ψ z) heq
  let Ψ_std_K := laurentMonomialCremona K (-1) 0 (-1) 1 (Or.inr (by norm_num))
  let Ψ_std_L := laurentMonomialCremona L (-1) 0 (-1) 1 (Or.inr (by norm_num))
  have hΨ0_bc : baseChangeFracHom iKL (Ψ_std_K (amK (X 0))) = Ψ_std_L (amL (X 0)) := by
    dsimp [Ψ_std_K, Ψ_std_L, amK, amL]
    rw [laurentMonomialCremona_X_zero, laurentMonomialCremona_X_zero]
    norm_num
    rw [baseChangeFracHom_algebraMap, MvPolynomial.map_X]
  have hΨ1_bc : baseChangeFracHom iKL (Ψ_std_K (amK (X 1))) = Ψ_std_L (amL (X 1)) := by
    dsimp [Ψ_std_K, Ψ_std_L, amK, amL]
    rw [laurentMonomialCremona_X_one, laurentMonomialCremona_X_one]
    norm_num
    rw [baseChangeFracHom_algebraMap, baseChangeFracHom_algebraMap,
      MvPolynomial.map_X, MvPolynomial.map_X]
  obtain ⟨dL, u₀, v₀, au, bv, hdL, hu₀, huL_eq, hvL_eq, hpar₀, hbez⟩ :=
    exists_primitive_velocity hparL huL
  let φL' := (velocityScalingCremona dL hdL).trans φL
  have hFL₁ : amL (MvPolynomial.map iKL F₁) =
      φL' (sweepFieldEmbedding hwrL hpar₀ hu₀ (Ψ_std_L (amL (X 0)))) := by
    change amL (MvPolynomial.map iKL F₁) =
      φL (velocityScalingCremona dL hdL (sweepFieldEmbedding hwrL hpar₀ hu₀ (Ψ_std_L (amL (X 0)))))
    rw [← sweepFieldEmbedding_eq_velocityScalingCremona_comp hwrL hparL huL hdL hu₀
        huL_eq hvL_eq hpar₀,
      ← hΨ0_bc, hsweep_comm,
      show φL (baseChangeFracHom iKL _) = baseChangeFracHom iKL (φ _) from
        baseChangeCremona_fracHom iKL φ _,
      ← hF₁, baseChangeFracHom_algebraMap]
  have hFL₂ : amL (MvPolynomial.map iKL F₂) =
      φL' (sweepFieldEmbedding hwrL hpar₀ hu₀ (Ψ_std_L (amL (X 1)))) := by
    change amL (MvPolynomial.map iKL F₂) =
      φL (velocityScalingCremona dL hdL (sweepFieldEmbedding hwrL hpar₀ hu₀ (Ψ_std_L (amL (X 1)))))
    rw [← sweepFieldEmbedding_eq_velocityScalingCremona_comp hwrL hparL huL hdL hu₀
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
      rw [pderiv_map_mvPoly_local, pderiv_map_mvPoly_local,
        pderiv_map_mvPoly_local, pderiv_map_mvPoly_local,
        map_sub, map_mul, map_mul]
    rw [hmap_jb, huK, MvPolynomial.map_C]
    rfl
  exact not_isPlanarKellerPair_of_arbitrary_preCremona_standardProjectivePost_algClosed
    hwrL hpar₀ hu₀ hbez φL' hFL₁ hFL₂ hKL

/-- Projective linear post-Cremona transformations `Ψ ∈ PGL₃(K) ⊂ Cr₂(K)`, acting on affine
coordinates `(U, V)` via `[U : V : 1] ↦ [a₁₁ U + a₁₂ V + a₁₀ : a₂₁ U + a₂₂ V + a₂₀ : c₁ U + c₂ V + c₀]`
with nonvanishing `3 × 3` determinant. -/
def IsPGL3Cremona {K : Type*} [Field K]
    (Ψ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K)) :
    Prop :=
  ∃ a₁₁ a₁₂ a₁₀ a₂₁ a₂₂ a₂₀ c₁ c₂ c₀ : K,
    a₁₁ * (a₂₂ * c₀ - a₂₀ * c₂) - a₁₂ * (a₂₁ * c₀ - a₂₀ * c₁) +
      a₁₀ * (a₂₁ * c₂ - a₂₂ * c₁) ≠ 0 ∧
    Ψ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)) =
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
        (MvPolynomial.C a₁₁ * X 0 + MvPolynomial.C a₁₂ * X 1 + MvPolynomial.C a₁₀) /
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
        (MvPolynomial.C c₁ * X 0 + MvPolynomial.C c₂ * X 1 + MvPolynomial.C c₀) ∧
    Ψ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1)) =
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
        (MvPolynomial.C a₂₁ * X 0 + MvPolynomial.C a₂₂ * X 1 + MvPolynomial.C a₂₀) /
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
        (MvPolynomial.C c₁ * X 0 + MvPolynomial.C c₂ * X 1 + MvPolynomial.C c₀)

/-- The standard projective inversion `Ψ_std(U, V) = (1/U, V/U)` belongs to `PGL₃(K)`. -/
theorem isPGL3Cremona_standardProjective {K : Type*} [Field K] :
    IsPGL3Cremona (laurentMonomialCremona K (-1) 0 (-1) 1 (Or.inr (by norm_num))) := by
  let am := algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
  refine ⟨0, 0, 1, 0, 1, 0, 1, 0, 0, ?_, ?_, ?_⟩
  · simp
  · change laurentMonomialCremona K (-1) 0 (-1) 1 (Or.inr (by norm_num)) (am (X 0)) = _
    dsimp [am]
    rw [laurentMonomialCremona_X_zero]
    simp [one_div]
  · change laurentMonomialCremona K (-1) 0 (-1) 1 (Or.inr (by norm_num)) (am (X 1)) = _
    dsimp [am]
    rw [laurentMonomialCremona_X_one]
    simp [div_eq_inv_mul]

private theorem jacobianBracket_affine_comb {R : Type*} [CommRing R]
    (F₁ F₂ : MvPolynomial (Fin 2) R) (b₁₁ b₁₂ b₂₁ b₂₂ t₁ t₂ : R) :
    jacobianBracket
      (MvPolynomial.C b₁₁ * (F₁ - MvPolynomial.C t₁) +
        MvPolynomial.C b₁₂ * (F₂ - MvPolynomial.C t₂))
      (MvPolynomial.C b₂₁ * (F₁ - MvPolynomial.C t₁) +
        MvPolynomial.C b₂₂ * (F₂ - MvPolynomial.C t₂)) =
    MvPolynomial.C (b₁₁ * b₂₂ - b₁₂ * b₂₁) * jacobianBracket F₁ F₂ := by
  unfold jacobianBracket
  simp only [map_add, map_sub, map_mul, Derivation.leibniz, MvPolynomial.pderiv_C, smul_eq_mul]
  ring

private theorem isPlanarKellerPair_affine_comb {K : Type*} [Field K]
    {F₁ F₂ : MvPolynomial (Fin 2) K} (hK : IsPlanarKellerPair F₁ F₂)
    {b₁₁ b₁₂ b₂₁ b₂₂ : K} (t₁ t₂ : K) (hdet : b₁₁ * b₂₂ - b₁₂ * b₂₁ ≠ 0) :
    IsPlanarKellerPair
      (MvPolynomial.C b₁₁ * (F₁ - MvPolynomial.C t₁) +
        MvPolynomial.C b₁₂ * (F₂ - MvPolynomial.C t₂))
      (MvPolynomial.C b₂₁ * (F₁ - MvPolynomial.C t₁) +
        MvPolynomial.C b₂₂ * (F₂ - MvPolynomial.C t₂)) := by
  rcases hK with ⟨κ, hκ⟩
  refine ⟨Units.mk0 (b₁₁ * b₂₂ - b₁₂ * b₂₁) hdet * κ, ?_⟩
  rw [jacobianBracket_affine_comb, hκ, ← map_mul]
  rfl

/-- **Unconditional Exclusion of Arbitrary Pre-Cremona `φ ∈ Cr₂(K)` × Arbitrary Projective
Post-Cremona `Ψ ∈ PGL₃(K)` Across All Curves of All Degrees**:
over **any** characteristic-zero field `K`, for **every** non-collinear polynomial curve `(p, q)`
of **any** degree, **every** nonzero tangent-parallel velocity `(u, v)` (without coprimality),
**every** arbitrary-depth birational transformation `φ ∈ Cr₂(K)` (with zero center, parity, or
fiberedness restrictions), and **every** projective transformation `Ψ ∈ PGL₃(K)`,
`F = Ψ ∘ T ∘ Φ` is **never** a planar Keller pair. -/
theorem not_isPlanarKellerPair_of_arbitrary_preCremona_postPGL3
    {K : Type*} [Field K] [CharZero K]
    {p q u v : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0)
    (φ Ψ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    (hPGL : IsPGL3Cremona Ψ)
    {F₁ F₂ : MvPolynomial (Fin 2) K}
    (hF₁ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₁ =
      φ (sweepFieldEmbedding hwr hpar hu
        (Ψ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)))))
    (hF₂ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₂ =
      φ (sweepFieldEmbedding hwr hpar hu
        (Ψ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1))))) :
    ¬ IsPlanarKellerPair F₁ F₂ := by
  intro hK
  let am := algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 2) K)
    (FractionRing (MvPolynomial (Fin 2) K))
  rcases hPGL with ⟨a₁₁, a₁₂, a₁₀, a₂₁, a₂₂, a₂₀, c₁, c₂, c₀, hΔ_ne, hΨ0, hΨ1⟩
  have hC_φ : ∀ s : K, φ (am (MvPolynomial.C s)) = am (MvPolynomial.C s) := by
    intro s
    have hs : am (MvPolynomial.C s) = algebraMap K (FractionRing (MvPolynomial (Fin 2) K)) s := by
      rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 2) K), MvPolynomial.algebraMap_eq]
    rw [hs, AlgEquiv.commutes]
  have hsweep_lin : ∀ α β γ₀ : K,
      sweepFieldEmbedding hwr hpar hu
        (am (MvPolynomial.C α * X 0 + MvPolynomial.C β * X 1 + MvPolynomial.C γ₀)) =
      am (MvPolynomial.C α * sweepT₁ p u + MvPolynomial.C β * sweepT₂ q v + MvPolynomial.C γ₀) := by
    intro α β γ₀
    dsimp [am]
    rw [sweepFieldEmbedding_algebraMap]
    congr 1
    simp [MvPolynomial.algebraMap_eq]
  by_cases hc12 : c₁ = 0 ∧ c₂ = 0
  · rcases hc12 with ⟨hc₁, hc₂⟩
    subst hc₁; subst hc₂
    have hΔ_aff : c₀ * (a₁₁ * a₂₂ - a₁₂ * a₂₁) ≠ 0 := by
      intro h0; apply hΔ_ne; linear_combination h0
    have hc₀ : c₀ ≠ 0 := left_ne_zero_of_mul hΔ_aff
    have hdet_a : a₁₁ * a₂₂ - a₁₂ * a₂₁ ≠ 0 := right_ne_zero_of_mul hΔ_aff
    have hden_eq : am (MvPolynomial.C (0 : K) * X 0 + MvPolynomial.C (0 : K) * X 1 +
        MvPolynomial.C c₀) = am (MvPolynomial.C c₀) := by simp
    have hC0F_ne : am (MvPolynomial.C c₀) ≠ 0 :=
      fun h0 => MvPolynomial.C_ne_zero.mpr hc₀ (hinj (h0.trans (map_zero am).symm))
    let Γ := φ (am (X 0))
    let W := φ (am (X 1))
    have hphi_X1 : ∀ f : Polynomial K,
        φ (am (Polynomial.aeval (X (1 : Fin 2)) f)) = Polynomial.aeval W f := by
      intro f
      let p1 : Polynomial K →ₐ[K] FractionRing (MvPolynomial (Fin 2) K) :=
        φ.toAlgHom.comp ((IsScalarTower.toAlgHom K (MvPolynomial (Fin 2) K)
          (FractionRing (MvPolynomial (Fin 2) K))).comp (Polynomial.aeval (X (1 : Fin 2))))
      have hp : p1 = Polynomial.aeval W := by
        apply Polynomial.algHom_ext; simp [p1, W, am]
      exact congrArg (fun ψ => ψ f) hp
    have hU_eq : φ (am (sweepT₁ p u)) = Polynomial.aeval W p + Γ * Polynomial.aeval W u := by
      dsimp [sweepT₁]; rw [map_add, map_mul, map_add, map_mul, hphi_X1, hphi_X1]
    have hV_eq : φ (am (sweepT₂ q v)) = Polynomial.aeval W q + Γ * Polynomial.aeval W v := by
      dsimp [sweepT₂]; rw [map_add, map_mul, map_add, map_mul, hphi_X1, hphi_X1]
    let U_F := φ (am (sweepT₁ p u))
    let V_F := φ (am (sweepT₂ q v))
    have hF₁_lin : am F₁ =
        (am (MvPolynomial.C a₁₁) * U_F + am (MvPolynomial.C a₁₂) * V_F +
          am (MvPolynomial.C a₁₀)) / am (MvPolynomial.C c₀) := by
      rw [hF₁, hΨ0, map_div₀, map_div₀, hsweep_lin, hsweep_lin 0 0 c₀]
      have h0c : am (MvPolynomial.C (0 : K) * sweepT₁ p u + MvPolynomial.C (0 : K) * sweepT₂ q v +
          MvPolynomial.C c₀) = am (MvPolynomial.C c₀) := by simp
      rw [h0c, hC_φ c₀]
      simp only [map_add, map_mul, hC_φ, U_F, V_F]
    have hF₂_lin : am F₂ =
        (am (MvPolynomial.C a₂₁) * U_F + am (MvPolynomial.C a₂₂) * V_F +
          am (MvPolynomial.C a₂₀)) / am (MvPolynomial.C c₀) := by
      rw [hF₂, hΨ1, map_div₀, map_div₀, hsweep_lin, hsweep_lin 0 0 c₀]
      have h0c : am (MvPolynomial.C (0 : K) * sweepT₁ p u + MvPolynomial.C (0 : K) * sweepT₂ q v +
          MvPolynomial.C c₀) = am (MvPolynomial.C c₀) := by simp
      rw [h0c, hC_φ c₀]
      simp only [map_add, map_mul, hC_φ, U_F, V_F]
    let δ := a₁₁ * a₂₂ - a₁₂ * a₂₁
    let b₁₁ := c₀ * a₂₂ / δ
    let b₁₂ := - (c₀ * a₁₂) / δ
    let b₂₁ := - (c₀ * a₂₁) / δ
    let b₂₂ := c₀ * a₁₁ / δ
    let t₁ := a₁₀ / c₀
    let t₂ := a₂₀ / c₀
    have hdet_b : b₁₁ * b₂₂ - b₁₂ * b₂₁ ≠ 0 := by
      have hb_eq : b₁₁ * b₂₂ - b₁₂ * b₂₁ = c₀ ^ 2 / δ := by
        dsimp [b₁₁, b₁₂, b₂₁, b₂₂, δ]; field_simp [hdet_a]
      rw [hb_eq]
      exact div_ne_zero (pow_ne_zero 2 hc₀) hdet_a
    let G₁ := MvPolynomial.C b₁₁ * (F₁ - MvPolynomial.C t₁) +
      MvPolynomial.C b₁₂ * (F₂ - MvPolynomial.C t₂)
    let G₂ := MvPolynomial.C b₂₁ * (F₁ - MvPolynomial.C t₁) +
      MvPolynomial.C b₂₂ * (F₂ - MvPolynomial.C t₂)
    have hKG : IsPlanarKellerPair G₁ G₂ :=
      isPlanarKellerPair_affine_comb hK t₁ t₂ hdet_b
    have hC_alg : ∀ x : K, am (MvPolynomial.C x) = algebraMap K _ x := fun x => by
      rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 2) K), MvPolynomial.algebraMap_eq]
    have hG₁_eq : am G₁ = Polynomial.aeval W p + Γ * Polynomial.aeval W u := by
      rw [← hU_eq]; change am G₁ = U_F
      dsimp [G₁]
      simp only [map_add, map_sub, map_mul, hF₁_lin, hF₂_lin, hC_alg]
      have hc₀_alg : algebraMap K (FractionRing (MvPolynomial (Fin 2) K)) c₀ ≠ 0 :=
        (fun h0 => hc₀ ((algebraMap K _).injective (h0.trans (map_zero _).symm)))
      have hδ_alg : algebraMap K (FractionRing (MvPolynomial (Fin 2) K)) δ ≠ 0 :=
        (fun h0 => hdet_a ((algebraMap K _).injective (h0.trans (map_zero _).symm)))
      dsimp [b₁₁, b₁₂, t₁, t₂]
      simp only [map_div₀, map_neg, map_mul]
      have hδ_def : algebraMap K (FractionRing (MvPolynomial (Fin 2) K)) δ =
          algebraMap K _ a₁₁ * algebraMap K _ a₂₂ - algebraMap K _ a₁₂ * algebraMap K _ a₂₁ := by
        dsimp [δ]; simp [map_sub, map_mul]
      field_simp [hc₀_alg, hδ_alg]
      rw [hδ_def]; ring
    have hG₂_eq : am G₂ = Polynomial.aeval W q + Γ * Polynomial.aeval W v := by
      rw [← hV_eq]; change am G₂ = V_F
      dsimp [G₂]
      simp only [map_add, map_sub, map_mul, hF₁_lin, hF₂_lin, hC_alg]
      have hc₀_alg : algebraMap K (FractionRing (MvPolynomial (Fin 2) K)) c₀ ≠ 0 :=
        (fun h0 => hc₀ ((algebraMap K _).injective (h0.trans (map_zero _).symm)))
      have hδ_alg : algebraMap K (FractionRing (MvPolynomial (Fin 2) K)) δ ≠ 0 :=
        (fun h0 => hdet_a ((algebraMap K _).injective (h0.trans (map_zero _).symm)))
      dsimp [b₂₁, b₂₂, t₁, t₂]
      simp only [map_div₀, map_neg, map_mul]
      have hδ_def : algebraMap K (FractionRing (MvPolynomial (Fin 2) K)) δ =
          algebraMap K _ a₁₁ * algebraMap K _ a₂₂ - algebraMap K _ a₁₂ * algebraMap K _ a₂₁ := by
        dsimp [δ]; simp [map_sub, map_mul]
      field_simp [hc₀_alg, hδ_alg]
      rw [hδ_def]; ring
    exact not_isPlanarKellerPair_of_rational_sweep hwr hpar hu Γ W hG₁_eq hG₂_eq hKG
  · have hex_d : ∃ d₁ d₂ : K, c₁ * d₂ - c₂ * d₁ ≠ 0 := by
      by_cases hc₁ : c₁ ≠ 0
      · exact ⟨0, 1, by simp [hc₁]⟩
      · push Not at hc₁
        have hc₂ : c₂ ≠ 0 := fun hc₂ => hc12 ⟨hc₁, hc₂⟩
        exact ⟨1, 0, by simp [hc₁, hc₂]⟩
    rcases hex_d with ⟨d₁, d₂, hdet₂⟩
    let det₂ := c₁ * d₂ - c₂ * d₁
    let p_t := Polynomial.C c₁ * p + Polynomial.C c₂ * q + Polynomial.C c₀
    let q_t := Polynomial.C d₁ * p + Polynomial.C d₂ * q
    let u_t := Polynomial.C c₁ * u + Polynomial.C c₂ * v
    let v_t := Polynomial.C d₁ * u + Polynomial.C d₂ * v
    have hwr_t : p_t.derivative * q_t.derivative.derivative ≠
        q_t.derivative * p_t.derivative.derivative := by
      intro h0
      have hdiff :
          p_t.derivative * q_t.derivative.derivative -
            q_t.derivative * p_t.derivative.derivative =
          Polynomial.C det₂ *
            (p.derivative * q.derivative.derivative -
              q.derivative * p.derivative.derivative) := by
        dsimp [p_t, q_t, det₂]
        simp only [Polynomial.derivative_add, Polynomial.derivative_C_mul,
          Polynomial.derivative_C, add_zero, Polynomial.C_sub, Polynomial.C_mul]
        ring
      have hzero : p_t.derivative * q_t.derivative.derivative -
          q_t.derivative * p_t.derivative.derivative = 0 := sub_eq_zero.mpr h0
      rw [hdiff] at hzero
      have hwr_sub : p.derivative * q.derivative.derivative -
          q.derivative * p.derivative.derivative ≠ 0 := sub_ne_zero.mpr hwr
      exact mul_ne_zero (Polynomial.C_ne_zero.mpr hdet₂) hwr_sub hzero
    have hpar_t : p_t.derivative * v_t = q_t.derivative * u_t := by
      dsimp [p_t, q_t, u_t, v_t]
      simp only [Polynomial.derivative_add, Polynomial.derivative_C_mul,
        Polynomial.derivative_C, add_zero]
      linear_combination (Polynomial.C c₁ * Polynomial.C d₂ - Polynomial.C c₂ * Polynomial.C d₁) * hpar
    have hu_t : u_t ≠ 0 := by
      intro hu0
      have hpt_u : p_t.derivative * u = 0 := by
        calc p_t.derivative * u
            = (Polynomial.C c₁ * p.derivative + Polynomial.C c₂ * q.derivative) * u := by
              dsimp [p_t]
              simp only [Polynomial.derivative_add, Polynomial.derivative_C_mul,
                Polynomial.derivative_C, add_zero]
          _ = Polynomial.C c₁ * (p.derivative * u) + Polynomial.C c₂ * (q.derivative * u) := by ring
          _ = Polynomial.C c₁ * (p.derivative * u) + Polynomial.C c₂ * (p.derivative * v) := by
              rw [← hpar]
          _ = p.derivative * u_t := by dsimp [u_t]; ring
          _ = 0 := by rw [hu0, mul_zero]
      have hpt0 : p_t.derivative = 0 := (mul_eq_zero.mp hpt_u).resolve_right hu
      exact hwr_t (by rw [hpt0, Polynomial.derivative_zero]; simp)
    have hT₁_t_eq :
        sweepT₁ p_t u_t =
          MvPolynomial.C c₁ * sweepT₁ p u + MvPolynomial.C c₂ * sweepT₂ q v + MvPolynomial.C c₀ := by
      dsimp [sweepT₁, sweepT₂, p_t, u_t]
      simp only [map_add, map_mul, Polynomial.aeval_C, MvPolynomial.algebraMap_eq]
      ring
    have hT₂_t_eq :
        sweepT₂ q_t v_t =
          MvPolynomial.C d₁ * sweepT₁ p u + MvPolynomial.C d₂ * sweepT₂ q v := by
      dsimp [sweepT₁, sweepT₂, q_t, v_t]
      simp only [map_add, map_mul, Polynomial.aeval_C, MvPolynomial.algebraMap_eq]
      ring
    have hp_t_ne : p_t ≠ 0 := by
      intro h0
      apply hwr_t
      rw [h0, Polynomial.derivative_zero]
      simp
    have hT₁_t_ne : sweepT₁ p_t u_t ≠ 0 := by
      intro h0
      have hev := congrArg evalGammaZero h0
      have h1 : evalGammaZero (sweepT₁ p_t u_t) = p_t := by
        dsimp [sweepT₁]
        rw [map_add, map_mul]
        have hX0_ev : evalGammaZero (X (0 : Fin 2) : MvPolynomial (Fin 2) K) = 0 := by
          simp [evalGammaZero]
        have hX1_id : ∀ h : Polynomial K,
            evalGammaZero (Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) K) h) = h := by
          intro h
          let p1 : Polynomial K →ₐ[K] Polynomial K :=
            evalGammaZero.comp (Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) K))
          have hp : p1 = AlgHom.id K (Polynomial K) := by
            apply Polynomial.algHom_ext; simp [p1, evalGammaZero]
          exact congrArg (fun ψ => ψ h) hp
        rw [hX1_id, hX1_id, hX0_ev, zero_mul, add_zero]
      rw [h1, map_zero] at hev
      exact hp_t_ne hev
    have hT₁_tF_ne : am (sweepT₁ p_t u_t) ≠ 0 :=
      fun h0 => hT₁_t_ne (hinj (h0.trans (map_zero am).symm))
    let m₁₀ := (a₁₁ * d₂ - a₁₂ * d₁) / det₂
    let m₁₁ := (c₁ * a₁₂ - c₂ * a₁₁) / det₂
    let m₁₂ := a₁₀ - c₀ * m₁₀
    let m₂₀ := (a₂₁ * d₂ - a₂₂ * d₁) / det₂
    let m₂₁ := (c₁ * a₂₂ - c₂ * a₂₁) / det₂
    let m₂₂ := a₂₀ - c₀ * m₂₀
    let δ_m := m₁₂ * m₂₁ - m₁₁ * m₂₂
    have hδ_m_ne : δ_m ≠ 0 := by
      have hrel_det : δ_m * det₂ =
          -(a₁₁ * (a₂₂ * c₀ - a₂₀ * c₂) - a₁₂ * (a₂₁ * c₀ - a₂₀ * c₁) +
            a₁₀ * (a₂₁ * c₂ - a₂₂ * c₁)) := by
        dsimp [δ_m, m₁₂, m₂₁, m₁₁, m₂₂, m₁₀, m₂₀]
        have hd : det₂ ≠ 0 := hdet₂
        have hd_def : det₂ = c₁ * d₂ - c₂ * d₁ := rfl
        field_simp [hd]
        rw [hd_def]; ring
      intro h0
      rw [h0, zero_mul] at hrel_det
      exact neg_ne_zero.mpr hΔ_ne hrel_det.symm
    have hlin1 :
        MvPolynomial.C a₁₁ * sweepT₁ p u + MvPolynomial.C a₁₂ * sweepT₂ q v + MvPolynomial.C a₁₀ =
          MvPolynomial.C m₁₀ * sweepT₁ p_t u_t + MvPolynomial.C m₁₁ * sweepT₂ q_t v_t +
            MvPolynomial.C m₁₂ := by
      rw [hT₁_t_eq, hT₂_t_eq]
      have hm1a : m₁₀ * c₁ + m₁₁ * d₁ = a₁₁ := by
        dsimp [m₁₀, m₁₁]; have hd : det₂ ≠ 0 := hdet₂
        field_simp [hd]; dsimp [det₂]; ring
      have hm1b : m₁₀ * c₂ + m₁₁ * d₂ = a₁₂ := by
        dsimp [m₁₀, m₁₁]; have hd : det₂ ≠ 0 := hdet₂
        field_simp [hd]; dsimp [det₂]; ring
      have hm1c : m₁₀ * c₀ + m₁₂ = a₁₀ := by dsimp [m₁₂]; ring
      calc MvPolynomial.C a₁₁ * sweepT₁ p u + MvPolynomial.C a₁₂ * sweepT₂ q v + MvPolynomial.C a₁₀
          = MvPolynomial.C (m₁₀ * c₁ + m₁₁ * d₁) * sweepT₁ p u +
              MvPolynomial.C (m₁₀ * c₂ + m₁₁ * d₂) * sweepT₂ q v +
              MvPolynomial.C (m₁₀ * c₀ + m₁₂) := by rw [hm1a, hm1b, hm1c]
        _ = _ := by simp only [map_add, map_mul]; ring
    have hlin2 :
        MvPolynomial.C a₂₁ * sweepT₁ p u + MvPolynomial.C a₂₂ * sweepT₂ q v + MvPolynomial.C a₂₀ =
          MvPolynomial.C m₂₀ * sweepT₁ p_t u_t + MvPolynomial.C m₂₁ * sweepT₂ q_t v_t +
            MvPolynomial.C m₂₂ := by
      rw [hT₁_t_eq, hT₂_t_eq]
      have hm2a : m₂₀ * c₁ + m₂₁ * d₁ = a₂₁ := by
        dsimp [m₂₀, m₂₁]; have hd : det₂ ≠ 0 := hdet₂
        field_simp [hd]; dsimp [det₂]; ring
      have hm2b : m₂₀ * c₂ + m₂₁ * d₂ = a₂₂ := by
        dsimp [m₂₀, m₂₁]; have hd : det₂ ≠ 0 := hdet₂
        field_simp [hd]; dsimp [det₂]; ring
      have hm2c : m₂₀ * c₀ + m₂₂ = a₂₀ := by dsimp [m₂₂]; ring
      calc MvPolynomial.C a₂₁ * sweepT₁ p u + MvPolynomial.C a₂₂ * sweepT₂ q v + MvPolynomial.C a₂₀
          = MvPolynomial.C (m₂₀ * c₁ + m₂₁ * d₁) * sweepT₁ p u +
              MvPolynomial.C (m₂₀ * c₂ + m₂₁ * d₂) * sweepT₂ q v +
              MvPolynomial.C (m₂₀ * c₀ + m₂₂) := by rw [hm2a, hm2b, hm2c]
        _ = _ := by simp only [map_add, map_mul]; ring
    let Ψ_std := laurentMonomialCremona K (-1) 0 (-1) 1 (Or.inr (by norm_num))
    let Z₀ := φ (sweepFieldEmbedding hwr_t hpar_t hu_t (Ψ_std (am (X 0))))
    let Z₁ := φ (sweepFieldEmbedding hwr_t hpar_t hu_t (Ψ_std (am (X 1))))
    have hZ₀_eq : Z₀ = φ ((am (sweepT₁ p_t u_t))⁻¹) := by
      dsimp [Z₀, Ψ_std]
      have h1 : laurentMonomialCremona K (-1) 0 (-1) 1 (Or.inr (by norm_num)) (am (X 0)) =
          (am (X 0))⁻¹ := by
        dsimp [am]; rw [laurentMonomialCremona_X_zero]; norm_num
      rw [h1, map_inv₀]
      congr 2
      dsimp [am]; rw [sweepFieldEmbedding_algebraMap]; simp
    have hZ₁_eq : Z₁ = φ (am (sweepT₂ q_t v_t) / am (sweepT₁ p_t u_t)) := by
      dsimp [Z₁, Ψ_std]
      have h1 : laurentMonomialCremona K (-1) 0 (-1) 1 (Or.inr (by norm_num)) (am (X 1)) =
          am (X 1) / am (X 0) := by
        dsimp [am]; rw [laurentMonomialCremona_X_one]; norm_num; rw [div_eq_inv_mul]
      rw [h1, map_div₀]
      congr 1
      dsimp [am]
      rw [sweepFieldEmbedding_algebraMap, sweepFieldEmbedding_algebraMap]
      simp
    have hF₁_Z :
        am F₁ = am (MvPolynomial.C m₁₀) + am (MvPolynomial.C m₁₁) * Z₁ +
          am (MvPolynomial.C m₁₂) * Z₀ := by
      rw [hF₁, hΨ0, map_div₀, hsweep_lin, hsweep_lin, hlin1, ← hT₁_t_eq, hZ₀_eq, hZ₁_eq]
      have hdiv1 :
          am (MvPolynomial.C m₁₀ * sweepT₁ p_t u_t + MvPolynomial.C m₁₁ * sweepT₂ q_t v_t +
            MvPolynomial.C m₁₂) / am (sweepT₁ p_t u_t) =
          am (MvPolynomial.C m₁₀) + am (MvPolynomial.C m₁₁) *
            (am (sweepT₂ q_t v_t) / am (sweepT₁ p_t u_t)) +
            am (MvPolynomial.C m₁₂) * (am (sweepT₁ p_t u_t))⁻¹ := by
        simp only [map_add, map_mul]
        field_simp [hT₁_tF_ne]
      rw [hdiv1]
      simp only [map_add, map_mul, hC_φ]
    have hF₂_Z :
        am F₂ = am (MvPolynomial.C m₂₀) + am (MvPolynomial.C m₂₁) * Z₁ +
          am (MvPolynomial.C m₂₂) * Z₀ := by
      rw [hF₂, hΨ1, map_div₀, hsweep_lin, hsweep_lin, hlin2, ← hT₁_t_eq, hZ₀_eq, hZ₁_eq]
      have hdiv2 :
          am (MvPolynomial.C m₂₀ * sweepT₁ p_t u_t + MvPolynomial.C m₂₁ * sweepT₂ q_t v_t +
            MvPolynomial.C m₂₂) / am (sweepT₁ p_t u_t) =
          am (MvPolynomial.C m₂₀) + am (MvPolynomial.C m₂₁) *
            (am (sweepT₂ q_t v_t) / am (sweepT₁ p_t u_t)) +
            am (MvPolynomial.C m₂₂) * (am (sweepT₁ p_t u_t))⁻¹ := by
        simp only [map_add, map_mul]
        field_simp [hT₁_tF_ne]
      rw [hdiv2]
      simp only [map_add, map_mul, hC_φ]
    let b₁₁ := m₂₁ / δ_m
    let b₁₂ := - m₁₁ / δ_m
    let b₂₁ := - m₂₂ / δ_m
    let b₂₂ := m₁₂ / δ_m
    have hdet_b : b₁₁ * b₂₂ - b₁₂ * b₂₁ ≠ 0 := by
      have hb_eq : b₁₁ * b₂₂ - b₁₂ * b₂₁ = 1 / δ_m := by
        dsimp [b₁₁, b₁₂, b₂₁, b₂₂]
        have hd : δ_m ≠ 0 := hδ_m_ne
        have hd_def : δ_m = m₁₂ * m₂₁ - m₁₁ * m₂₂ := rfl
        field_simp [hd]
        rw [hd_def]; ring
      rw [hb_eq]
      exact one_div_ne_zero hδ_m_ne
    let G₁ := MvPolynomial.C b₁₁ * (F₁ - MvPolynomial.C m₁₀) +
      MvPolynomial.C b₁₂ * (F₂ - MvPolynomial.C m₂₀)
    let G₂ := MvPolynomial.C b₂₁ * (F₁ - MvPolynomial.C m₁₀) +
      MvPolynomial.C b₂₂ * (F₂ - MvPolynomial.C m₂₀)
    have hKG : IsPlanarKellerPair G₁ G₂ :=
      isPlanarKellerPair_affine_comb hK m₁₀ m₂₀ hdet_b
    have hC_alg : ∀ x : K, am (MvPolynomial.C x) = algebraMap K _ x := fun x => by
      rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 2) K), MvPolynomial.algebraMap_eq]
    have hG₁_Z₀ : am G₁ = Z₀ := by
      dsimp [G₁]
      simp only [map_add, map_sub, map_mul, hF₁_Z, hF₂_Z, hC_alg]
      have hδ_alg : algebraMap K (FractionRing (MvPolynomial (Fin 2) K)) δ_m ≠ 0 :=
        (fun h0 => hδ_m_ne ((algebraMap K _).injective (h0.trans (map_zero _).symm)))
      dsimp [b₁₁, b₁₂]
      simp only [map_div₀, map_neg]
      have hδ_def : algebraMap K (FractionRing (MvPolynomial (Fin 2) K)) δ_m =
          algebraMap K _ m₁₂ * algebraMap K _ m₂₁ - algebraMap K _ m₁₁ * algebraMap K _ m₂₂ := by
        dsimp [δ_m]; simp [map_sub, map_mul]
      field_simp [hδ_alg]
      rw [hδ_def]; ring
    have hG₂_Z₁ : am G₂ = Z₁ := by
      dsimp [G₂]
      simp only [map_add, map_sub, map_mul, hF₁_Z, hF₂_Z, hC_alg]
      have hδ_alg : algebraMap K (FractionRing (MvPolynomial (Fin 2) K)) δ_m ≠ 0 :=
        (fun h0 => hδ_m_ne ((algebraMap K _).injective (h0.trans (map_zero _).symm)))
      dsimp [b₂₁, b₂₂]
      simp only [map_div₀, map_neg]
      have hδ_def : algebraMap K (FractionRing (MvPolynomial (Fin 2) K)) δ_m =
          algebraMap K _ m₁₂ * algebraMap K _ m₂₁ - algebraMap K _ m₁₁ * algebraMap K _ m₂₂ := by
        dsimp [δ_m]; simp [map_sub, map_mul]
      field_simp [hδ_alg]
      rw [hδ_def]; ring
    exact not_isPlanarKellerPair_of_arbitrary_preCremona_standardProjectivePost
      hwr_t hpar_t hu_t φ hG₁_Z₀ hG₂_Z₁ hKG

/-- **Unconditional Exclusion of Arbitrary Pre-Cremona `φ ∈ Cr₂(K)` × Arbitrary Projective
Post-Cremona Followed by Any Polynomial Automorphism (`α_post ∘ Ψ ∈ Aut(𝔸²_K) ∘ PGL₃(K)`)**:
eliminates **100% of `φ ∈ Cr₂(K)`** (including infinite center, odd rational Jacobian order, and
genuinely non-bi-fibered oblique denominator cancellation) against **every** post-Cremona map
`α_post ∘ Ψ` (`Ψ ∈ PGL₃(K)`, `α_post ∈ Aut(𝔸²_K)`) across all non-collinear curves of all degrees. -/
theorem not_isPlanarKellerPair_of_arbitrary_preCremona_postPGL3WithAut
    {K : Type*} [Field K] [CharZero K]
    {p q u v : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0)
    (φ Ψ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    (hPGL : IsPGL3Cremona Ψ)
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
    | add P₁ P₂ ih₁ ih₂ =>
      simp only [map_add, ih₁, ih₂]
    | mul_X P₁ j ih =>
      fin_cases j
      · simp only [Fin.zero_eta, map_mul, MvPolynomial.aeval_X, Matrix.cons_val_zero, ih]
        congr 1
        have hX0_aut : cremonaOfPolyAut α_post (am (X 0)) = am (α_post (X 0)) :=
          cremonaOfPolyAut_algebraMap α_post (X 0)
        rw [← hX0_aut]; exact hF₁
      · simp only [Fin.mk_one, map_mul, MvPolynomial.aeval_X, Matrix.cons_val_one,
          Matrix.cons_val_zero, ih]
        congr 1
        have hX1_aut : cremonaOfPolyAut α_post (am (X 1)) = am (α_post (X 1)) :=
          cremonaOfPolyAut_algebraMap α_post (X 1)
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
  exact not_isPlanarKellerPair_of_arbitrary_preCremona_postPGL3 hwr hpar hu φ Ψ hPGL hG₁ hG₂ hKG

/-- **Speyer's Canonical Planar Tangent Sweep Exclusion Against Arbitrary `φ ∈ Cr₂(K)` and
`α_post ∘ Ψ ∈ Aut(𝔸²_K) ∘ PGL₃(K)`**:
direct specialization of `not_isPlanarKellerPair_of_arbitrary_preCremona_postPGL3WithAut` to the
canonical tangent velocity `(u, v) = (p', q')`. -/
theorem speyer_canonical_arbitrary_preCremona_postPGL3WithAut_exclusion
    {K : Type*} [Field K] [CharZero K]
    {p q : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (φ Ψ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    (hPGL : IsPGL3Cremona Ψ)
    (α_post : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K)
    {F₁ F₂ : MvPolynomial (Fin 2) K}
    (hF₁ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₁ =
      φ (sweepFieldEmbedding hwr (mul_comm p.derivative q.derivative)
        (fun h0 => hwr (by simp [h0]))
        (((cremonaOfPolyAut α_post).trans Ψ)
          (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)))))
    (hF₂ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₂ =
      φ (sweepFieldEmbedding hwr (mul_comm p.derivative q.derivative)
        (fun h0 => hwr (by simp [h0]))
        (((cremonaOfPolyAut α_post).trans Ψ)
          (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1))))) :
    ¬ IsPlanarKellerPair F₁ F₂ :=
  not_isPlanarKellerPair_of_arbitrary_preCremona_postPGL3WithAut
    hwr (mul_comm p.derivative q.derivative) (fun h0 => hwr (by simp [h0]))
    φ Ψ hPGL α_post hF₁ hF₂

end ProjectivePostCremonaExclusion

/-! ### 5. Explicit Non-Vacuity & Strict Separation Witness for the 5-Condition Frontier -/

section OddJacobianObliqueWitness

/-- **Explicit Odd-Jacobian-Order Non-Bi-Fibered Oblique Infinite-Center Case B2 Witness**:
`φ ∈ Cr₂(K)` whose inverse sends `(x, y) ↦ (1 / (γ (w + γ + 1)), γ (w + γ + 1)²)`:
- **Case B2 infinite center**: `ν_φ(x) = -1 < 0`;
- **Genuinely non-bi-fibered oblique denominator**: common denominator `D = γ · (w + γ + 1)` cannot
  be factored into `f₁(γ) · f₂(w)` for any `f₁, f₂ ∈ K[t]`;
- **Odd rational Jacobian `γ`-order**: `(gammaOrdPoly (numJac D Ax Ay) : ℤ) - 3 * gammaOrdPoly D = -1`,
  strictly separating this map from `not_isPlanarKellerPair_of_even_jacobianValuation_arbitrary_twoSided_cremona`
  and `not_isPlanarKellerPair_of_biFibered_arbitrary_twoSided_cremona`;
- **Exact oblique pole cancellation on a cubic tangent sweep**: `w + γ + 1 = sweepT₁ (w + 1) 1`
  cancels the post-Cremona denominator of `Ψ_std(U, V) = (1/U, V/U)` on the cubic curve
  `(p(w), q(w)) = (w + 1, (w + 1)³)` (`deg(v p - u q) = 3`), confirming non-vacuity and strict
  separation of `not_isPlanarKellerPair_of_arbitrary_preCremona_postPGL3`. -/
noncomputable def oddJacobianObliqueB2Cremona (K : Type*) [Field K] :
    FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K) :=
  (cremonaOfPolyAut (transverseRulingAffineShearAut K)).trans
    (laurentMonomialCremona K (-1) (-1) 1 2 (Or.inr (by norm_num))).symm

theorem oddJacobianObliqueB2Cremona_witness {K : Type*} [Field K] [CharZero K] :
    let am := algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
    let φ := oddJacobianObliqueB2Cremona K
    let L : MvPolynomial (Fin 2) K := X 1 + X 0 + 1
    let D : MvPolynomial (Fin 2) K := X 0 * L
    let Ax : MvPolynomial (Fin 2) K := 1
    let Ay : MvPolynomial (Fin 2) K := (X 0) ^ 2 * L ^ 3
    let p : Polynomial K := Polynomial.X + 1
    let q : Polynomial K := (Polynomial.X + 1) ^ 3
    D ≠ 0 ∧
      φ.symm (am (X 0)) = am Ax / am D ∧
      φ.symm (am (X 1)) = am Ay / am D ∧
      transportedValuation φ (am (X 0)) = -1 ∧
      Odd ((gammaOrdPoly (numJac D Ax Ay) : ℤ) - 3 * (gammaOrdPoly D : ℤ)) ∧
      (¬ ∃ f₁ f₂ : Polynomial K,
        D = Polynomial.aeval (X (0 : Fin 2)) f₁ * Polynomial.aeval (X (1 : Fin 2)) f₂) ∧
      sweepT₁ p 1 ∣ D ∧
      (3 * (Polynomial.X + 1 : Polynomial K) ^ 2 * p - 1 * q).natDegree = 3 := by
  intro am φ L D Ax Ay p q
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 2) K)
    (FractionRing (MvPolynomial (Fin 2) K))
  have hL_ev : evalGammaZero L ≠ 0 := by
    dsimp only [L]
    have h : evalGammaZero (X 1 + X 0 + 1 : MvPolynomial (Fin 2) K) = Polynomial.X + 1 := by
      simp [evalGammaZero]
    rw [h]
    intro h0
    have := congrArg (fun P => P.coeff 0) h0
    simp at this
  obtain ⟨hL_ne, hL_ord⟩ := evalGammaZero_ne_zero_iff_gammaOrdPoly_eq_zero.mp hL_ev
  have hX0_ne : (X (0 : Fin 2) : MvPolynomial (Fin 2) K) ≠ 0 := MvPolynomial.X_ne_zero 0
  have hD_ne : D ≠ 0 := mul_ne_zero hX0_ne hL_ne
  have hxF_ne : am (X 0) ≠ 0 := fun h0 => hX0_ne (hinj (h0.trans (map_zero am).symm))
  have hLF_ne : am L ≠ 0 := fun h0 => hL_ne (hinj (h0.trans (map_zero am).symm))
  let SH := transverseRulingAffineShearAut K
  let LM := laurentMonomialCremona K (-1) (-1) 1 2 (Or.inr (by norm_num))
  have hSH_symm : ∀ P : MvPolynomial (Fin 2) K,
      (cremonaOfPolyAut SH).symm (am P) = am (SH.symm P) := by
    intro P
    apply (cremonaOfPolyAut SH).injective
    rw [AlgEquiv.apply_symm_apply, cremonaOfPolyAut_algebraMap, AlgEquiv.apply_symm_apply]
  have hSH0 : (cremonaOfPolyAut SH).symm (am (X 0)) = am (X 0) := by
    rw [hSH_symm]; dsimp only [SH, transverseRulingAffineShearAut]; simp
  have hSH1 : (cremonaOfPolyAut SH).symm (am (X 1)) = am L := by
    rw [hSH_symm]; dsimp only [SH, transverseRulingAffineShearAut, L]; simp
  have hsymm0 : φ.symm (am (X 0)) = am Ax / am D := by
    change (cremonaOfPolyAut SH).symm (LM (am (X 0))) = _
    rw [laurentMonomialCremona_X_zero]
    rw [zpow_neg_one, zpow_neg_one, map_mul, map_inv₀, map_inv₀, hSH0, hSH1]
    dsimp only [Ax, D]
    rw [map_one, map_mul]
    have hDF : am (X 0) * am L ≠ 0 := mul_ne_zero hxF_ne hLF_ne
    rw [eq_div_iff hDF]
    calc (am (X 0))⁻¹ * (am L)⁻¹ * (am (X 0) * am L)
        = ((am (X 0))⁻¹ * am (X 0)) * ((am L)⁻¹ * am L) := by ring
      _ = 1 * 1 := by rw [inv_mul_cancel₀ hxF_ne, inv_mul_cancel₀ hLF_ne]
      _ = 1 := one_mul 1
  have hsymm1 : φ.symm (am (X 1)) = am Ay / am D := by
    change (cremonaOfPolyAut SH).symm (LM (am (X 1))) = _
    rw [laurentMonomialCremona_X_one]
    rw [zpow_one, show (2 : ℤ) = ((2 : ℕ) : ℤ) by norm_num, zpow_natCast,
      map_mul, map_pow, hSH0, hSH1]
    dsimp only [Ay, D]
    rw [map_mul, map_mul, map_pow, map_pow]
    have hDF : am (X 0) * am L ≠ 0 := mul_ne_zero hxF_ne hLF_ne
    rw [eq_div_iff hDF]
    ring
  have hord_D : gammaOrdPoly D = 1 := by
    dsimp only [D]
    rw [gammaOrdPoly_mul hX0_ne hL_ne, gammaOrdPoly_X_zero, hL_ord]
  have hAx_ne : Ax ≠ 0 := one_ne_zero
  have hord_Ax : gammaOrdPoly Ax = 0 := by
    dsimp only [Ax]; unfold gammaOrdPoly; rw [map_one, Polynomial.natTrailingDegree_one]
  have hv0 : transportedValuation φ (am (X 0)) = -1 := by
    unfold transportedValuation
    rw [gammaValuation_eq_sub hAx_ne hD_ne hsymm0, hord_Ax, hord_D]
    norm_num
  have hJ_eq : numJac D Ax Ay = - ((X 0) ^ 2 * L ^ 3) := by
    dsimp only [D, Ax, Ay, L]
    unfold numJac jacobianBracket
    have hp00 : pderiv (0 : Fin 2) (X 0 : MvPolynomial (Fin 2) K) = 1 := by simp [pderiv_X]
    have hp11 : pderiv (1 : Fin 2) (X 1 : MvPolynomial (Fin 2) K) = 1 := by simp [pderiv_X]
    have hp01 : pderiv (0 : Fin 2) (X 1 : MvPolynomial (Fin 2) K) = 0 := by simp [pderiv_X]
    have hp10 : pderiv (1 : Fin 2) (X 0 : MvPolynomial (Fin 2) K) = 0 := by simp [pderiv_X]
    simp only [pow_succ, pow_zero, map_add, map_mul, Derivation.leibniz,
      Derivation.map_one_eq_zero, hp00, hp11, hp01, hp10,
      Algebra.smul_def, Algebra.algebraMap_self, RingHom.id_apply]
    ring
  have hord_L3 : gammaOrdPoly (L ^ 3) = 0 := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, pow_two,
      gammaOrdPoly_mul (mul_ne_zero hL_ne hL_ne) hL_ne,
      gammaOrdPoly_mul hL_ne hL_ne, hL_ord]
  have hord_X2 : gammaOrdPoly ((X (0 : Fin 2) : MvPolynomial (Fin 2) K) ^ 2) = 2 := by
    rw [pow_two, gammaOrdPoly_mul hX0_ne hX0_ne, gammaOrdPoly_X_zero]
  have hord_J : gammaOrdPoly (numJac D Ax Ay) = 2 := by
    rw [hJ_eq]
    have hneg_eq : -((X (0 : Fin 2)) ^ 2 * L ^ 3) = (-1 : MvPolynomial (Fin 2) K) * ((X 0) ^ 2 * L ^ 3) := by
      ring
    have hm1_ev : evalGammaZero (-1 : MvPolynomial (Fin 2) K) ≠ 0 := by simp [evalGammaZero]
    obtain ⟨hm1_ne, hm1_ord⟩ := evalGammaZero_ne_zero_iff_gammaOrdPoly_eq_zero.mp hm1_ev
    rw [hneg_eq, gammaOrdPoly_mul hm1_ne (mul_ne_zero (pow_ne_zero 2 hX0_ne) (pow_ne_zero 3 hL_ne)),
      gammaOrdPoly_mul (pow_ne_zero 2 hX0_ne) (pow_ne_zero 3 hL_ne),
      hm1_ord, hord_X2, hord_L3]
  have hodd_J : Odd ((gammaOrdPoly (numJac D Ax Ay) : ℤ) - 3 * (gammaOrdPoly D : ℤ)) := by
    rw [hord_J, hord_D]
    exact ⟨-1, by norm_num⟩
  have hnot_bifib : ¬ ∃ f₁ f₂ : Polynomial K,
      D = Polynomial.aeval (X (0 : Fin 2)) f₁ * Polynomial.aeval (X (1 : Fin 2)) f₂ := by
    rintro ⟨f₁, f₂, hfac⟩
    have haev_pt : ∀ (a b : K) (g : Polynomial K) (j : Fin 2),
        MvPolynomial.aeval ![a, b] (Polynomial.aeval (X j : MvPolynomial (Fin 2) K) g) =
          g.eval (![a, b] j) := by
      intro a b g j
      let p1 : Polynomial K →ₐ[K] K :=
        (MvPolynomial.aeval ![a, b]).comp (Polynomial.aeval (X j : MvPolynomial (Fin 2) K))
      have hp : p1 = Polynomial.aeval (![a, b] j) := by
        apply Polynomial.algHom_ext; simp [p1]
      exact congrArg (fun ψ => ψ g) hp
    have hpt : ∀ a b : K, a * (b + a + 1) = f₁.eval a * f₂.eval b := by
      intro a b
      have hev := congrArg (MvPolynomial.aeval ![a, b]) hfac
      dsimp only [D, L] at hev
      simp only [map_mul, map_add, map_one, MvPolynomial.aeval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, haev_pt] at hev
      exact hev
    have h_m1_1 := hpt (-1) 1
    norm_num at h_m1_1
    have hf1_m1 : f₁.eval (-1) ≠ 0 := fun h0 => by rw [h0, zero_mul] at h_m1_1; norm_num at h_m1_1
    have hf2_1 : f₂.eval 1 ≠ 0 := fun h0 => by rw [h0, mul_zero] at h_m1_1; norm_num at h_m1_1
    have h_m1_0 := hpt (-1) 0
    norm_num at h_m1_0
    have hf2_0 : f₂.eval 0 = 0 := h_m1_0.resolve_left hf1_m1
    have h_m2_1 := hpt (-2) 1
    norm_num at h_m2_1
    have hf1_m2 : f₁.eval (-2) = 0 := h_m2_1.resolve_right hf2_1
    have h_m2_0 := hpt (-2) 0
    rw [hf1_m2, hf2_0, mul_zero] at h_m2_0
    norm_num at h_m2_0
  have hdvd_D : sweepT₁ p 1 ∣ D := by
    refine ⟨X 0, ?_⟩
    dsimp only [sweepT₁, p, D, L]
    simp only [map_add, map_one, Polynomial.aeval_X]
    ring
  have hdeg3 : (3 * (Polynomial.X + 1 : Polynomial K) ^ 2 * p - 1 * q).natDegree = 3 := by
    dsimp only [p, q]
    have hpoly :
        3 * (Polynomial.X + 1 : Polynomial K) ^ 2 * (Polynomial.X + 1) -
          1 * (Polynomial.X + 1) ^ 3 =
        Polynomial.C (2 : K) * Polynomial.X ^ 3 + Polynomial.C (6 : K) * Polynomial.X ^ 2 +
          Polynomial.C (6 : K) * Polynomial.X + Polynomial.C (2 : K) := by
      simp only [map_ofNat]
      ring
    rw [hpoly]
    compute_degree!
  exact ⟨hD_ne, hsymm0, hsymm1, hv0, hodd_J, hnot_bifib, hdvd_D, hdeg3⟩

end OddJacobianObliqueWitness

end TruthMines.PlanarJacobianCremona
