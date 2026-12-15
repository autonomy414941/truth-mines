import TruthMines.PlanarJacobianCremona.AllDepthIntrinsicInflectionExclusion

/-!
# Plücker Dual Inflection Defect Barrier and All-`s` Irrational-Inflection Exclusions across `Cr₂(K) × Cr₂(K)`

This module advances the arbitrary-depth two-sided Cremona exclusion theory
`F = Ψ ∘ T ∘ φ` (`φ, Ψ ∈ Cr₂(K)`) along two structural axes:

1. **Full `GL₂`-Symmetric Immersed Contact & Universal Plücker Dual Inflection Defect Barrier**
   (`immersed_wronskian_pow_dvd_tangentLine_aeval`, `pluckerDualPoly_ne_zero`,
    `pluckerDualPoly_natDegree_le`, `pow_succ_dvd_pluckerDualPoly_of_eval_zero`,
    `not_isPlanarKellerPair_of_arbitrary_twoSided_cremona_plucker_defect_algClosed`,
    `not_isPlanarKellerPair_of_arbitrary_twoSided_cremona_immersed_squarefree_wronskian`,
    `not_isPlanarKellerPair_of_arbitrary_twoSided_cremona_graphCurve_deg_ge_seven`):
   - Upgrades `immersed_wronskian_pow_dvd_tangent_taylor` via coordinate-swap symmetry from
     `p'(c) ≠ 0` to full immersedness `p'(c) ≠ 0 ∨ q'(c) ≠ 0` (covering vertical tangents and
     100% of smooth/immersed curves `IsRelPrime p' q'`).
   - Introduces the Plücker dual tangent-incidence polynomial
     `F_{[z₀ : z₁ : z₂]}(w) = z₀ (p q' - q p') - z₁ q' + z₂ p'` for any `[z₀ : z₁ : z₂] ∈ ℙ²(L)`,
     proves the exact differential identities
     `p' F' - p'' F = (z₀ p - z₁) W_{pq}` and `q' F' - q'' F = (z₀ q - z₂) W_{pq}`, deduces
     universal non-vanishing (`F ≠ 0`), Plücker's class bound `deg F ≤ deg W_{pq} + 2` for every
     non-collinear polynomial curve `(p(w), q(w))`, and proves the inflection multiplicity boost
     `(X - C c) ^ (r + 1) ∣ F` at every immersed root `(X - C c) ^ r ∣ W_{pq}` incident to
     `[z₀ : z₁ : z₂]`.
   - Establishes the **All-Depth Plücker Inflection Defect Exclusion**: whenever
     `∀ i₀, S.card * (deg W_{pq} + 2) + (r_{i₀} + 1) < ∑_{i < N} (r_i + 1)` (accounting for the at
     most one inflection fiber that `φ` can send to infinity), no `(φ, Ψ) ∈ Cr₂(K) × Cr₂(K)` whose
     primitive inverse has `numJac` supported on `S` can yield a planar Keller pair —
     unconditionally excluding **100% of immersed curves `(p(w), q(w))` with `Squarefree W_{pq}` and
     `deg W_{pq} ≥ 5`** (including **100% of degree-`≥ 7` graph curves `(w, q(w))` with
     `Squarefree q''`**, with zero rational inflection points and zero non-concurrency check)
     against every geometric-prime-power-`numJac` Cremona map of arbitrary stage depth, arbitrary
     pole multiplicity, and arbitrary `numJac` exponent.

2. **Base-Change `totalDegree` Prime-Support Bound & Geometric Irreducibility of Fiber-Graph Curves**
   (`totalDegree_mvPoly_map_of_injective`,
    `exists_primeSupport_finset_card_le_totalDegree`,
    `irreducible_X_zero_add_aeval_X_one`):
   - Proves that every nonzero `A ∈ L[u₁, u₂]` has at most `A.totalDegree` pairwise non-associated
     irreducible divisors, and that `u₁ + f(u₂)` is geometrically irreducible for any univariate
     polynomial `f ∈ L[X]` of arbitrary degree.
-/

set_option autoImplicit false

namespace TruthMines.PlanarJacobianCremona

open MvPolynomial Polynomial TruthMines.JacobianConjecture

noncomputable section

/-! ### Section 1: Symmetric Immersed Tangent Contact Law and Fixed-Center Incidence -/

/-- Coordinate-swap `L`-algebra automorphism `(X 0, X 1) ↦ (X 1, X 0)`. -/
def swapCoordPolyAut (L : Type*) [CommRing L] :
    MvPolynomial (Fin 2) L ≃ₐ[L] MvPolynomial (Fin 2) L :=
  MvPolynomial.renameEquiv L (Equiv.swap (0 : Fin 2) 1)

private lemma swapCoordPolyAut_X_zero {L : Type*} [CommRing L] :
    swapCoordPolyAut L (X 0) = X 1 := by
  simp [swapCoordPolyAut]

private lemma swapCoordPolyAut_X_one {L : Type*} [CommRing L] :
    swapCoordPolyAut L (X 1) = X 0 := by
  simp [swapCoordPolyAut]

private lemma swapCoordPolyAut_symm_eq {L : Type*} [CommRing L] :
    (swapCoordPolyAut L).symm = swapCoordPolyAut L := by
  apply AlgEquiv.ext
  intro P
  change (MvPolynomial.renameEquiv L (Equiv.swap (0 : Fin 2) 1).symm) P =
    (MvPolynomial.renameEquiv L (Equiv.swap (0 : Fin 2) 1)) P
  rw [Equiv.symm_swap]

/-- Precomposing `sweepFieldEmbedding` for `(q, p, v, u)` with `cremonaOfPolyAut swapCoordPolyAut`
recovers `sweepFieldEmbedding` for `(p, q, u, v)`. -/
theorem sweepFieldEmbedding_comp_swapCoord {L : Type*} [Field L] [CharZero L]
    {p q u v : Polynomial L}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0) (hv : v ≠ 0) :
    ∀ z : FractionRing (MvPolynomial (Fin 2) L),
      sweepFieldEmbedding hwr.symm hpar.symm hv (cremonaOfPolyAut (swapCoordPolyAut L) z) =
        sweepFieldEmbedding hwr hpar hu z := by
  set am := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
  have heq : (sweepFieldEmbedding hwr.symm hpar.symm hv).comp
      (cremonaOfPolyAut (swapCoordPolyAut L)).toAlgHom =
      sweepFieldEmbedding hwr hpar hu := by
    apply IsLocalization.algHom_ext (nonZeroDivisors (MvPolynomial (Fin 2) L))
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · change sweepFieldEmbedding hwr.symm hpar.symm hv
          (cremonaOfPolyAut (swapCoordPolyAut L) (am (X 0))) =
        sweepFieldEmbedding hwr hpar hu (am (X 0))
      rw [cremonaOfPolyAut_algebraMap, swapCoordPolyAut_X_zero,
        sweepFieldEmbedding_algebraMap, sweepFieldEmbedding_algebraMap]
      simp [MvPolynomial.aeval_X, sweepT₁, sweepT₂]
    · change sweepFieldEmbedding hwr.symm hpar.symm hv
          (cremonaOfPolyAut (swapCoordPolyAut L) (am (X 1))) =
        sweepFieldEmbedding hwr hpar hu (am (X 1))
      rw [cremonaOfPolyAut_algebraMap, swapCoordPolyAut_X_one,
        sweepFieldEmbedding_algebraMap, sweepFieldEmbedding_algebraMap]
      simp [MvPolynomial.aeval_X, sweepT₁, sweepT₂]
  intro z
  exact AlgHom.congr_fun heq z

/-- **Symmetric Immersed Wronskian Contact-Order Divisibility Law**:
for any non-collinear curve `(p(w), q(w))` over `[Field L] [CharZero L]` and any immersed point
`c ∈ L` (`p'(c) ≠ 0 ∨ q'(c) ≠ 0`, covering both non-vertical and vertical tangents) satisfying
`(X - C c) ^ r ∣ (p' q'' - q' p'')`, every planar Keller pair `F = Ψ ∘ T ∘ φ` and lowest-terms
`w = p_w / q_w` satisfies
`(p_w - C c * q_w) ^ (r + 1) ∣ L_c(M, R₁, R₂)(F₁, F₂)` for the canonical projective tangent form
`L_c = C (p(c) q'(c) - q(c) p'(c)) * M - C (q'(c)) * R₁ + C (p'(c)) * R₂`. -/
theorem immersed_wronskian_pow_dvd_tangentLine_aeval {L : Type*} [Field L] [CharZero L]
    {p q u v : Polynomial L}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0)
    (c : L) (r : ℕ)
    (himm : p.derivative.eval c ≠ 0 ∨ q.derivative.eval c ≠ 0)
    (hW : (Polynomial.X - Polynomial.C c) ^ r ∣
      (p.derivative * q.derivative.derivative - q.derivative * p.derivative.derivative))
    (φ Ψ : FractionRing (MvPolynomial (Fin 2) L) ≃ₐ[L] FractionRing (MvPolynomial (Fin 2) L))
    {R₁ R₂ M F₁ F₂ p_w q_w : MvPolynomial (Fin 2) L}
    (hM : M ≠ 0)
    (hΨ0 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
        (X 0)) = algebraMap _ _ R₁ / algebraMap _ _ M)
    (hΨ1 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
        (X 1)) = algebraMap _ _ R₂ / algebraMap _ _ M)
    (hF₁ : φ (sweepFieldEmbedding hwr hpar hu
        (Ψ (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 0)))) =
      algebraMap _ _ F₁)
    (hF₂ : φ (sweepFieldEmbedding hwr hpar hu
        (Ψ (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 1)))) =
      algebraMap _ _ F₂)
    (hK : IsPlanarKellerPair F₁ F₂)
    (hq_w : q_w ≠ 0) (hrel : IsRelPrime p_w q_w)
    (hw_eq : φ (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
        (X 1)) = algebraMap _ _ p_w / algebraMap _ _ q_w) :
    (p_w - MvPolynomial.C c * q_w) ^ (r + 1) ∣
      MvPolynomial.aeval ![F₁, F₂]
        (MvPolynomial.C (p.eval c * q.derivative.eval c - q.eval c * p.derivative.eval c) * M -
          MvPolynomial.C (q.derivative.eval c) * R₁ +
          MvPolynomial.C (p.derivative.eval c) * R₂) := by
  rcases himm with hp' | hq'
  · obtain ⟨P_t, Q_t, hP_fac, hP_nz, hQ_fac⟩ :=
      immersed_wronskian_pow_dvd_tangent_taylor p q c r hp' hW
    have hdvd := sub_C_mul_pow_contact_dvd_tangentLine_aeval hwr hpar hu c
      (p.derivative.eval c) (q.derivative.eval c) hp' (le_refl 1) (by omega : 1 < r + 2)
      hP_fac hP_nz hQ_fac φ Ψ hM hΨ0 hΨ1 hF₁ hF₂ hK hq_w hrel hw_eq
    have hsub : r + 2 - 1 = r + 1 := by omega
    rw [hsub] at hdvd
    have hform :
        MvPolynomial.C (p.derivative.eval c) * (R₂ - MvPolynomial.C (q.eval c) * M) -
          MvPolynomial.C (q.derivative.eval c) * (R₁ - MvPolynomial.C (p.eval c) * M) =
        MvPolynomial.C (p.eval c * q.derivative.eval c - q.eval c * p.derivative.eval c) * M -
          MvPolynomial.C (q.derivative.eval c) * R₁ +
          MvPolynomial.C (p.derivative.eval c) * R₂ := by
      simp only [map_sub, map_mul]; ring
    rw [← hform]; exact hdvd
  · have hv : v ≠ 0 := by
      intro hv0
      have h0 : q.derivative * u = 0 := by rw [← hpar, hv0, mul_zero]
      rcases mul_eq_zero.mp h0 with hq0 | hu0
      · exact hq' (by simp [hq0])
      · exact hu hu0
    have hW' : (Polynomial.X - Polynomial.C c) ^ r ∣
        (q.derivative * p.derivative.derivative - p.derivative * q.derivative.derivative) := by
      have hneg : q.derivative * p.derivative.derivative -
          p.derivative * q.derivative.derivative =
          -(p.derivative * q.derivative.derivative -
            q.derivative * p.derivative.derivative) := by ring
      rw [hneg]; exact dvd_neg.mpr hW
    obtain ⟨P_t, Q_t, hP_fac, hP_nz, hQ_fac⟩ :=
      immersed_wronskian_pow_dvd_tangent_taylor q p c r hq' hW'
    set σ := cremonaOfPolyAut (swapCoordPolyAut L)
    set Ψ' := Ψ.trans σ
    have hσ0 : σ.symm (algebraMap (MvPolynomial (Fin 2) L)
        (FractionRing (MvPolynomial (Fin 2) L)) (X 0)) =
        algebraMap (MvPolynomial (Fin 2) L)
          (FractionRing (MvPolynomial (Fin 2) L)) (X 1) := by
      have h1 : σ (algebraMap (MvPolynomial (Fin 2) L)
          (FractionRing (MvPolynomial (Fin 2) L)) (X 1)) =
          algebraMap (MvPolynomial (Fin 2) L)
            (FractionRing (MvPolynomial (Fin 2) L)) (X 0) := by
        dsimp only [σ]
        rw [cremonaOfPolyAut_algebraMap, swapCoordPolyAut_X_one]
      rw [← h1, σ.symm_apply_apply]
    have hσ1 : σ.symm (algebraMap (MvPolynomial (Fin 2) L)
        (FractionRing (MvPolynomial (Fin 2) L)) (X 1)) =
        algebraMap (MvPolynomial (Fin 2) L)
          (FractionRing (MvPolynomial (Fin 2) L)) (X 0) := by
      have h0 : σ (algebraMap (MvPolynomial (Fin 2) L)
          (FractionRing (MvPolynomial (Fin 2) L)) (X 0)) =
          algebraMap (MvPolynomial (Fin 2) L)
            (FractionRing (MvPolynomial (Fin 2) L)) (X 1) := by
        dsimp only [σ]
        rw [cremonaOfPolyAut_algebraMap, swapCoordPolyAut_X_zero]
      rw [← h0, σ.symm_apply_apply]
    have hΨ'0 : Ψ'.symm (algebraMap (MvPolynomial (Fin 2) L)
        (FractionRing (MvPolynomial (Fin 2) L)) (X 0)) =
        algebraMap _ _ R₂ / algebraMap _ _ M := by
      dsimp only [Ψ']
      rw [AlgEquiv.symm_trans_apply, hσ0, hΨ1]
    have hΨ'1 : Ψ'.symm (algebraMap (MvPolynomial (Fin 2) L)
        (FractionRing (MvPolynomial (Fin 2) L)) (X 1)) =
        algebraMap _ _ R₁ / algebraMap _ _ M := by
      dsimp only [Ψ']
      rw [AlgEquiv.symm_trans_apply, hσ1, hΨ0]
    have hF₁' : φ (sweepFieldEmbedding hwr.symm hpar.symm hv
        (Ψ' (algebraMap (MvPolynomial (Fin 2) L)
          (FractionRing (MvPolynomial (Fin 2) L)) (X 0)))) =
        algebraMap _ _ F₁ := by
      dsimp only [Ψ']
      rw [AlgEquiv.trans_apply, sweepFieldEmbedding_comp_swapCoord hwr hpar hu hv]
      exact hF₁
    have hF₂' : φ (sweepFieldEmbedding hwr.symm hpar.symm hv
        (Ψ' (algebraMap (MvPolynomial (Fin 2) L)
          (FractionRing (MvPolynomial (Fin 2) L)) (X 1)))) =
        algebraMap _ _ F₂ := by
      dsimp only [Ψ']
      rw [AlgEquiv.trans_apply, sweepFieldEmbedding_comp_swapCoord hwr hpar hu hv]
      exact hF₂
    have hdvd := sub_C_mul_pow_contact_dvd_tangentLine_aeval hwr.symm hpar.symm hv c
      (q.derivative.eval c) (p.derivative.eval c) hq' (le_refl 1) (by omega : 1 < r + 2)
      hP_fac hP_nz hQ_fac φ Ψ' hM hΨ'0 hΨ'1 hF₁' hF₂' hK hq_w hrel hw_eq
    have hsub : r + 2 - 1 = r + 1 := by omega
    rw [hsub] at hdvd
    have hneg_form :
        MvPolynomial.C (p.eval c * q.derivative.eval c - q.eval c * p.derivative.eval c) * M -
          MvPolynomial.C (q.derivative.eval c) * R₁ +
          MvPolynomial.C (p.derivative.eval c) * R₂ =
        -(MvPolynomial.C (q.derivative.eval c) * (R₁ - MvPolynomial.C (p.eval c) * M) -
          MvPolynomial.C (p.derivative.eval c) * (R₂ - MvPolynomial.C (q.eval c) * M)) := by
      simp only [map_sub, map_mul]; ring
    rw [hneg_form, map_neg]
    exact dvd_neg.mpr hdvd

/-- Fixed projective center-line incidence: if `P` does not divide all three of `(M, R₁, R₂)` and
contracts `[M : R₁ : R₂]` to `[z₀ : z₁ : z₂] ∈ ℙ²(L)`, then `P ∣ C a₀ * M + C a₁ * R₁ + C a₂ * R₂`
forces `a₀ * z₀ + a₁ * z₁ + a₂ * z₂ = 0`. -/
theorem cremona_center_incident_of_dvd_linear_comb {L : Type*} [Field L]
    {M R₁ R₂ P : MvPolynomial (Fin 2) L} {z₀ z₁ z₂ a₀ a₁ a₂ : L}
    (hprim : ¬ (P ∣ M ∧ P ∣ R₁ ∧ P ∣ R₂))
    (h01 : P ∣ MvPolynomial.C z₁ * M - MvPolynomial.C z₀ * R₁)
    (h02 : P ∣ MvPolynomial.C z₂ * M - MvPolynomial.C z₀ * R₂)
    (h12 : P ∣ MvPolynomial.C z₂ * R₁ - MvPolynomial.C z₁ * R₂)
    (hLa : P ∣ MvPolynomial.C a₀ * M + MvPolynomial.C a₁ * R₁ + MvPolynomial.C a₂ * R₂) :
    a₀ * z₀ + a₁ * z₁ + a₂ * z₂ = 0 := by
  by_contra hne
  set La := MvPolynomial.C a₀ * M + MvPolynomial.C a₁ * R₁ + MvPolynomial.C a₂ * R₂
  set s := a₀ * z₀ + a₁ * z₁ + a₂ * z₂
  have hcancel : ∀ {Y : MvPolynomial (Fin 2) L}, P ∣ MvPolynomial.C s * Y → P ∣ Y := by
    intro Y hsY
    have hY : Y = MvPolynomial.C s⁻¹ * (MvPolynomial.C s * Y) := by
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hne, map_one, one_mul]
    rw [hY]; exact dvd_mul_of_dvd_right hsY _
  have hsM : MvPolynomial.C s * M =
      MvPolynomial.C z₀ * La + MvPolynomial.C a₁ * (MvPolynomial.C z₁ * M - MvPolynomial.C z₀ * R₁) +
        MvPolynomial.C a₂ * (MvPolynomial.C z₂ * M - MvPolynomial.C z₀ * R₂) := by
    dsimp only [s, La]; simp only [map_add, map_mul]; ring
  have hsR₁ : MvPolynomial.C s * R₁ =
      MvPolynomial.C z₁ * La - MvPolynomial.C a₀ * (MvPolynomial.C z₁ * M - MvPolynomial.C z₀ * R₁) +
        MvPolynomial.C a₂ * (MvPolynomial.C z₂ * R₁ - MvPolynomial.C z₁ * R₂) := by
    dsimp only [s, La]; simp only [map_add, map_mul]; ring
  have hsR₂ : MvPolynomial.C s * R₂ =
      MvPolynomial.C z₂ * La - MvPolynomial.C a₀ * (MvPolynomial.C z₂ * M - MvPolynomial.C z₀ * R₂) -
        MvPolynomial.C a₁ * (MvPolynomial.C z₂ * R₁ - MvPolynomial.C z₁ * R₂) := by
    dsimp only [s, La]; simp only [map_add, map_mul]; ring
  have hdM : P ∣ M := hcancel (hsM ▸ dvd_add (dvd_add (dvd_mul_of_dvd_right hLa _)
    (dvd_mul_of_dvd_right h01 _)) (dvd_mul_of_dvd_right h02 _))
  have hdR₁ : P ∣ R₁ := hcancel (hsR₁ ▸ dvd_add (dvd_sub (dvd_mul_of_dvd_right hLa _)
    (dvd_mul_of_dvd_right h01 _)) (dvd_mul_of_dvd_right h12 _))
  have hdR₂ : P ∣ R₂ := hcancel (hsR₂ ▸ dvd_sub (dvd_sub (dvd_mul_of_dvd_right hLa _)
    (dvd_mul_of_dvd_right h02 _)) (dvd_mul_of_dvd_right h12 _))
  exact hprim ⟨hdM, hdR₁, hdR₂⟩

/-! ### Section 2: Universal Plücker Dual Incidence Polynomial and Class Bound -/

/-- Plücker dual tangent-incidence polynomial of `(p(w), q(w))` with respect to a projective point
`[z₀ : z₁ : z₂] ∈ ℙ²(L)`: vanishes at `c ∈ L` iff `[z₀ : z₁ : z₂]` lies on the projective tangent
line `L_c` at `w = c`. -/
def pluckerDualPoly {L : Type*} [CommRing L]
    (p q : Polynomial L) (z₀ z₁ z₂ : L) : Polynomial L :=
  Polynomial.C z₀ * (p * q.derivative - q * p.derivative) -
    Polynomial.C z₁ * q.derivative + Polynomial.C z₂ * p.derivative

theorem pluckerDualPoly_eval {L : Type*} [CommRing L]
    (p q : Polynomial L) (z₀ z₁ z₂ c : L) :
    (pluckerDualPoly p q z₀ z₁ z₂).eval c =
      (p.eval c * q.derivative.eval c - q.eval c * p.derivative.eval c) * z₀ -
        q.derivative.eval c * z₁ + p.derivative.eval c * z₂ := by
  simp only [pluckerDualPoly, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_C]
  ring

theorem pluckerDualPoly_derivative {L : Type*} [CommRing L]
    (p q : Polynomial L) (z₀ z₁ z₂ : L) :
    (pluckerDualPoly p q z₀ z₁ z₂).derivative =
      (Polynomial.C z₀ * p - Polynomial.C z₁) * q.derivative.derivative -
        (Polynomial.C z₀ * q - Polynomial.C z₂) * p.derivative.derivative := by
  simp only [pluckerDualPoly, Polynomial.derivative_add, Polynomial.derivative_sub,
    Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add]
  ring

/-- First Wronskian-derivative identity for `pluckerDualPoly`:
`p' F' - p'' F = (z₀ p - z₁) (p' q'' - q' p'')`. -/
theorem p_deriv_mul_pluckerDualPoly_deriv_sub {L : Type*} [CommRing L]
    (p q : Polynomial L) (z₀ z₁ z₂ : L) :
    p.derivative * (pluckerDualPoly p q z₀ z₁ z₂).derivative -
        p.derivative.derivative * pluckerDualPoly p q z₀ z₁ z₂ =
      (Polynomial.C z₀ * p - Polynomial.C z₁) *
        (p.derivative * q.derivative.derivative - q.derivative * p.derivative.derivative) := by
  rw [pluckerDualPoly_derivative, pluckerDualPoly]
  ring

/-- Second Wronskian-derivative identity for `pluckerDualPoly`:
`q' F' - q'' F = (z₀ q - z₂) (p' q'' - q' p'')`. -/
theorem q_deriv_mul_pluckerDualPoly_deriv_sub {L : Type*} [CommRing L]
    (p q : Polynomial L) (z₀ z₁ z₂ : L) :
    q.derivative * (pluckerDualPoly p q z₀ z₁ z₂).derivative -
        q.derivative.derivative * pluckerDualPoly p q z₀ z₁ z₂ =
      (Polynomial.C z₀ * q - Polynomial.C z₂) *
        (p.derivative * q.derivative.derivative - q.derivative * p.derivative.derivative) := by
  rw [pluckerDualPoly_derivative, pluckerDualPoly]
  ring

/-- **Universal Non-Vanishing of `pluckerDualPoly`**:
for every non-collinear curve `(p(w), q(w))` (`p' q'' ≠ q' p''`) over an integral domain / field `L`
and every projective point `[z₀ : z₁ : z₂] ∈ ℙ²(L)`, `pluckerDualPoly p q z₀ z₁ z₂ ≠ 0`. -/
theorem pluckerDualPoly_ne_zero {L : Type*} [Field L]
    {p q : Polynomial L}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    {z₀ z₁ z₂ : L} (hz : z₀ ≠ 0 ∨ z₁ ≠ 0 ∨ z₂ ≠ 0) :
    pluckerDualPoly p q z₀ z₁ z₂ ≠ 0 := by
  intro hF
  have hW_ne : p.derivative * q.derivative.derivative -
      q.derivative * p.derivative.derivative ≠ 0 := sub_ne_zero.mpr hwr
  have h1 := p_deriv_mul_pluckerDualPoly_deriv_sub p q z₀ z₁ z₂
  have h2 := q_deriv_mul_pluckerDualPoly_deriv_sub p q z₀ z₁ z₂
  simp only [hF, Polynomial.derivative_zero, mul_zero, sub_self] at h1 h2
  have hp_eq : Polynomial.C z₀ * p - Polynomial.C z₁ = 0 :=
    (mul_eq_zero.mp h1.symm).resolve_right hW_ne
  have hq_eq : Polynomial.C z₀ * q - Polynomial.C z₂ = 0 :=
    (mul_eq_zero.mp h2.symm).resolve_right hW_ne
  by_cases hz0 : z₀ = 0
  · subst hz0
    simp only [map_zero, zero_mul, zero_sub, neg_eq_zero, Polynomial.C_eq_zero] at hp_eq hq_eq
    rcases hz with h0 | h1' | h2'
    · exact h0 rfl
    · exact h1' hp_eq
    · exact h2' hq_eq
  · have hpC : p = Polynomial.C (z₀⁻¹ * z₁) := by
      have hmul : Polynomial.C z₀ * p = Polynomial.C z₁ := sub_eq_zero.mp hp_eq
      calc p = Polynomial.C z₀⁻¹ * (Polynomial.C z₀ * p) := by
            rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hz0, map_one, one_mul]
        _ = Polynomial.C (z₀⁻¹ * z₁) := by rw [hmul, ← map_mul]
    have hqC : q = Polynomial.C (z₀⁻¹ * z₂) := by
      have hmul : Polynomial.C z₀ * q = Polynomial.C z₂ := sub_eq_zero.mp hq_eq
      calc q = Polynomial.C z₀⁻¹ * (Polynomial.C z₀ * q) := by
            rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hz0, map_one, one_mul]
        _ = Polynomial.C (z₀⁻¹ * z₂) := by rw [hmul, ← map_mul]
    rw [hpC, hqC] at hwr
    simp at hwr

private lemma deriv_natDegree_and_leadingCoeff_charZero {L : Type*} [Field L] [CharZero L]
    {f : Polynomial L} (hf : 1 ≤ f.natDegree) :
    f.derivative.natDegree = f.natDegree - 1 ∧
      f.derivative.leadingCoeff = f.leadingCoeff * (f.natDegree : L) := by
  have hf_ne : f ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hf; omega
  have hle : f.derivative.natDegree ≤ f.natDegree - 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [Polynomial.coeff_derivative]
    have hgt : f.natDegree < n + 1 := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul]
  have hcoeff : f.derivative.coeff (f.natDegree - 1) = f.leadingCoeff * (f.natDegree : L) := by
    rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hf, Polynomial.coeff_natDegree]
    congr 1
    exact_mod_cast Nat.sub_add_cancel hf
  have hnz : f.derivative.coeff (f.natDegree - 1) ≠ 0 := by
    rw [hcoeff]
    exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hf_ne)
      (Nat.cast_ne_zero.mpr (by omega))
  have hge : f.natDegree - 1 ≤ f.derivative.natDegree :=
    Polynomial.le_natDegree_of_ne_zero hnz
  have hdeg : f.derivative.natDegree = f.natDegree - 1 := le_antisymm hle hge
  refine ⟨hdeg, ?_⟩
  rw [← Polynomial.coeff_natDegree, hdeg, hcoeff]

private lemma wronskian_and_plucker_natDegree_of_lt {L : Type*} [Field L] [CharZero L]
    {p q : Polynomial L} (hp : 1 ≤ p.natDegree) (hpq : p.natDegree < q.natDegree)
    (z₀ z₁ z₂ : L) :
    (p.derivative * q.derivative.derivative -
        q.derivative * p.derivative.derivative).natDegree =
      p.natDegree + q.natDegree - 3 ∧
    (pluckerDualPoly p q z₀ z₁ z₂).natDegree ≤ p.natDegree + q.natDegree - 1 := by
  set a := p.natDegree
  set b := q.natDegree
  have hb2 : 2 ≤ b := by omega
  have hp_ne : p ≠ 0 := by intro h0; simp [a, h0] at hp
  have hq_ne : q ≠ 0 := by intro h0; simp [b, h0] at hb2
  obtain ⟨hdp', hlp'⟩ := deriv_natDegree_and_leadingCoeff_charZero hp
  obtain ⟨hdq', hlq'⟩ := deriv_natDegree_and_leadingCoeff_charZero (by omega : 1 ≤ b)
  have hdq'1 : 1 ≤ q.derivative.natDegree := by rw [hdq']; omega
  obtain ⟨hdq'', hlq''⟩ := deriv_natDegree_and_leadingCoeff_charZero hdq'1
  have hp'_ne : p.derivative ≠ 0 := by
    rw [← Polynomial.leadingCoeff_ne_zero, hlp']
    exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp_ne) (Nat.cast_ne_zero.mpr (by omega))
  have hq'_ne : q.derivative ≠ 0 := by
    rw [← Polynomial.leadingCoeff_ne_zero, hlq']
    exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hq_ne) (Nat.cast_ne_zero.mpr (by omega))
  have hq''_ne : q.derivative.derivative ≠ 0 := by
    rw [← Polynomial.leadingCoeff_ne_zero, hlq'', hlq']
    exact mul_ne_zero
      (mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hq_ne) (Nat.cast_ne_zero.mpr (by omega)))
      (Nat.cast_ne_zero.mpr (by rw [hdq']; omega))
  have hdeg_pq'' : (p.derivative * q.derivative.derivative).natDegree = a + b - 3 := by
    rw [Polynomial.natDegree_mul hp'_ne hq''_ne, hdp', hdq'', hdq']
    omega
  have hW_deg : (p.derivative * q.derivative.derivative -
      q.derivative * p.derivative.derivative).natDegree = a + b - 3 := by
    by_cases ha1 : a = 1
    · have hp'0 : p.derivative.natDegree = 0 := by rw [hdp']; omega
      have hp''0 : p.derivative.derivative = 0 := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hp'0, Polynomial.derivative_C]
      rw [hp''0, mul_zero, sub_zero, hdeg_pq'']
    · have ha2 : 2 ≤ a := by omega
      have hdp'1 : 1 ≤ p.derivative.natDegree := by rw [hdp']; omega
      obtain ⟨hdp'', hlp''⟩ := deriv_natDegree_and_leadingCoeff_charZero hdp'1
      have hp''_ne : p.derivative.derivative ≠ 0 := by
        rw [← Polynomial.leadingCoeff_ne_zero, hlp'', hlp']
        exact mul_ne_zero
          (mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp_ne)
            (Nat.cast_ne_zero.mpr (by omega)))
          (Nat.cast_ne_zero.mpr (by rw [hdp']; omega))
      have hdeg_qp'' : (q.derivative * p.derivative.derivative).natDegree = a + b - 3 := by
        rw [Polynomial.natDegree_mul hq'_ne hp''_ne, hdq', hdp'', hdp']
        omega
      have hle : (p.derivative * q.derivative.derivative -
          q.derivative * p.derivative.derivative).natDegree ≤ a + b - 3 := by
        refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
        rw [hdeg_pq'', hdeg_qp'', max_self]
      have hcoeff_W : (p.derivative * q.derivative.derivative -
          q.derivative * p.derivative.derivative).coeff (a + b - 3) ≠ 0 := by
        rw [Polynomial.coeff_sub]
        have hc1 : (p.derivative * q.derivative.derivative).coeff (a + b - 3) =
            p.leadingCoeff * q.leadingCoeff * (a : L) * (b : L) * ((b - 1 : ℕ) : L) := by
          rw [← hdeg_pq'', Polynomial.coeff_natDegree, Polynomial.leadingCoeff_mul,
            hlp', hlq'', hlq', hdq']
          ring
        have hc2 : (q.derivative * p.derivative.derivative).coeff (a + b - 3) =
            p.leadingCoeff * q.leadingCoeff * (a : L) * (b : L) * ((a - 1 : ℕ) : L) := by
          rw [← hdeg_qp'', Polynomial.coeff_natDegree, Polynomial.leadingCoeff_mul,
            hlq', hlp'', hlp', hdp']
          ring
        rw [hc1, hc2]
        have hfac : p.leadingCoeff * q.leadingCoeff * (a : L) * (b : L) * ((b - 1 : ℕ) : L) -
            p.leadingCoeff * q.leadingCoeff * (a : L) * (b : L) * ((a - 1 : ℕ) : L) =
            p.leadingCoeff * q.leadingCoeff * (a : L) * (b : L) *
              (((b - 1 : ℕ) : L) - ((a - 1 : ℕ) : L)) := by ring
        rw [hfac]
        refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
          (Polynomial.leadingCoeff_ne_zero.mpr hp_ne)
          (Polynomial.leadingCoeff_ne_zero.mpr hq_ne))
          (Nat.cast_ne_zero.mpr (by omega)))
          (Nat.cast_ne_zero.mpr (by omega))) ?_
        exact sub_ne_zero.mpr (fun h => by have := Nat.cast_injective h; omega)
      exact le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hcoeff_W)
  refine ⟨hW_deg, ?_⟩
  dsimp only [pluckerDualPoly]
  have h1 : (Polynomial.C z₀ * (p * q.derivative - q * p.derivative)).natDegree ≤ a + b - 1 := by
    refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
    · refine le_trans Polynomial.natDegree_mul_le ?_; rw [hdq']; omega
    · refine le_trans Polynomial.natDegree_mul_le ?_; rw [hdp']; omega
  have h2 : (Polynomial.C z₁ * q.derivative).natDegree ≤ a + b - 1 := by
    refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_; rw [hdq']; omega
  have h3 : (Polynomial.C z₂ * p.derivative).natDegree ≤ a + b - 1 := by
    refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_; rw [hdp']; omega
  exact le_trans (Polynomial.natDegree_add_le _ _)
    (max_le (le_trans (Polynomial.natDegree_sub_le _ _) (max_le h1 h2)) h3)

/-- **Universal Plücker Class Bound**:
for **every** non-collinear polynomial curve `(p(w), q(w))` (`p' q'' ≠ q' p''`) over
`[Field L] [CharZero L]` and **every** `z₀, z₁, z₂ : L`,
`(pluckerDualPoly p q z₀ z₁ z₂).natDegree ≤ (p' q'' - q' p'').natDegree + 2`. -/
theorem pluckerDualPoly_natDegree_le {L : Type*} [Field L] [CharZero L]
    {p q : Polynomial L}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (z₀ z₁ z₂ : L) :
    (pluckerDualPoly p q z₀ z₁ z₂).natDegree ≤
      (p.derivative * q.derivative.derivative -
        q.derivative * p.derivative.derivative).natDegree + 2 := by
  have hp_pos : 1 ≤ p.natDegree := by
    by_contra h0
    have hd0 : p.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd0] at hwr
    simp at hwr
  have hq_pos : 1 ≤ q.natDegree := by
    by_contra h0
    have hd0 : q.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd0] at hwr
    simp at hwr
  rcases lt_trichotomy p.natDegree q.natDegree with hlt | heq | hgt
  · obtain ⟨hW, hF⟩ := wronskian_and_plucker_natDegree_of_lt hp_pos hlt z₀ z₁ z₂
    have hab : 3 ≤ p.natDegree + q.natDegree := by omega
    omega
  · set lam : L := p.leadingCoeff / q.leadingCoeff
    set p₁ : Polynomial L := p - Polynomial.C lam * q
    have hq_ne : q ≠ 0 := by intro h0; simp [h0] at hq_pos
    have hW_eq : p₁.derivative * q.derivative.derivative -
        q.derivative * p₁.derivative.derivative =
        p.derivative * q.derivative.derivative -
          q.derivative * p.derivative.derivative := by
      dsimp only [p₁]
      simp only [Polynomial.derivative_sub, Polynomial.derivative_mul,
        Polynomial.derivative_C, zero_mul, zero_add]
      ring
    have hwr₁ : p₁.derivative * q.derivative.derivative ≠
        q.derivative * p₁.derivative.derivative := by
      intro h0
      exact sub_ne_zero.mpr hwr (by rw [← hW_eq, sub_eq_zero.mpr h0])
    have hp₁_pos : 1 ≤ p₁.natDegree := by
      by_contra h0
      have hd0 : p₁.natDegree = 0 := by omega
      rw [Polynomial.eq_C_of_natDegree_eq_zero hd0] at hwr₁
      simp at hwr₁
    have hp₁_lt : p₁.natDegree < q.natDegree := by
      have hle : p₁.natDegree ≤ q.natDegree := by
        refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (le_of_eq heq) ?_)
        exact Polynomial.natDegree_C_mul_le _ _
      refine lt_of_le_of_ne hle ?_
      intro hdeg_eq
      have hlc0 : p₁.coeff q.natDegree = 0 := by
        dsimp only [p₁, lam]
        rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, ← heq, Polynomial.coeff_natDegree,
          heq, Polynomial.coeff_natDegree,
          div_mul_cancel₀ _ (Polynomial.leadingCoeff_ne_zero.mpr hq_ne), sub_self]
      rw [← hdeg_eq, Polynomial.coeff_natDegree] at hlc0
      have hp₁_zero : p₁ = 0 := Polynomial.leadingCoeff_eq_zero.mp hlc0
      simp [hp₁_zero] at hp₁_pos
    have hF_eq : pluckerDualPoly p q z₀ z₁ z₂ =
        pluckerDualPoly p₁ q z₀ (z₁ - lam * z₂) z₂ := by
      dsimp only [pluckerDualPoly, p₁]
      simp only [Polynomial.derivative_mul,
        Polynomial.derivative_C, zero_mul, zero_add, map_sub, map_mul]
      ring
    obtain ⟨hW₁, hF₁⟩ := wronskian_and_plucker_natDegree_of_lt hp₁_pos hp₁_lt
      z₀ (z₁ - lam * z₂) z₂
    rw [hF_eq, ← hW_eq]
    have hab : 3 ≤ p₁.natDegree + q.natDegree := by omega
    omega
  · obtain ⟨hW, hF⟩ := wronskian_and_plucker_natDegree_of_lt hq_pos hgt (-z₀) (-z₂) (-z₁)
    have hF_eq : pluckerDualPoly p q z₀ z₁ z₂ =
        pluckerDualPoly q p (-z₀) (-z₂) (-z₁) := by
      dsimp only [pluckerDualPoly]; simp only [map_neg]; ring
    have hW_neg : p.derivative * q.derivative.derivative -
        q.derivative * p.derivative.derivative =
        -(q.derivative * p.derivative.derivative -
          p.derivative * q.derivative.derivative) := by ring
    rw [hF_eq, hW_neg, Polynomial.natDegree_neg]
    have hab : 3 ≤ q.natDegree + p.natDegree := by omega
    omega

private lemma pow_succ_dvd_of_eval_zero_of_pow_dvd_derivative
    {L : Type*} [Field L] [CharZero L]
    {F : Polynomial L} {c : L} {m : ℕ}
    (hev : F.eval c = 0) (hd : (Polynomial.X - Polynomial.C c) ^ m ∣ F.derivative) :
    (Polynomial.X - Polynomial.C c) ^ (m + 1) ∣ F := by
  set F₀ : Polynomial L := F.comp (Polynomial.X + Polynomial.C c)
  have hF₀_d : F₀.derivative = F.derivative.comp (Polynomial.X + Polynomial.C c) := by
    dsimp only [F₀]
    rw [Polynomial.derivative_comp, Polynomial.derivative_add, Polynomial.derivative_X,
      Polynomial.derivative_C, add_zero, one_mul]
  rcases hd with ⟨Q, hQ⟩
  have hXm_d : Polynomial.X ^ m ∣ F₀.derivative := by
    rw [hF₀_d, hQ, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp,
      Polynomial.X_comp, Polynomial.C_comp, add_sub_cancel_right]
    exact ⟨Q.comp (Polynomial.X + Polynomial.C c), rfl⟩
  have hcoeff0 : ∀ j < m + 1, F₀.coeff j = 0 := by
    intro j hj
    rcases j with _ | k
    · rw [Polynomial.coeff_zero_eq_eval_zero]
      simp [F₀, Polynomial.eval_comp, hev]
    · have hk : k < m := by omega
      have hdk : F₀.derivative.coeff k = 0 := by
        rcases hXm_d with ⟨R, hR⟩
        rw [hR, Polynomial.coeff_X_pow_mul', ite_eq_right_iff]
        intro hle; omega
      rw [Polynomial.coeff_derivative] at hdk
      have hk1_ne : ((k : L) + 1) ≠ 0 := by
        exact_mod_cast (by omega : k + 1 ≠ 0)
      exact (mul_eq_zero.mp hdk).resolve_right hk1_ne
  have hXm1 : Polynomial.X ^ (m + 1) ∣ F₀ := by
    rw [Polynomial.X_pow_dvd_iff]; exact hcoeff0
  rcases hXm1 with ⟨S, hS⟩
  have hback : F = F₀.comp (Polynomial.X - Polynomial.C c) := by
    dsimp only [F₀]
    rw [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp,
      sub_add_cancel, Polynomial.comp_X]
  rw [hback, hS, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp]
  exact ⟨S.comp (Polynomial.X - Polynomial.C c), rfl⟩

/-- **Inflection Multiplicity Boost on `pluckerDualPoly`**:
at every immersed point `c ∈ L` (`p'(c) ≠ 0 ∨ q'(c) ≠ 0`) with `(X - C c) ^ r ∣ (p' q'' - q' p'')`,
if `[z₀ : z₁ : z₂]` lies on the tangent line `L_c` (`(pluckerDualPoly p q z₀ z₁ z₂).eval c = 0`),
then `(X - C c) ^ (r + 1) ∣ pluckerDualPoly p q z₀ z₁ z₂`. -/
theorem pow_succ_dvd_pluckerDualPoly_of_eval_zero {L : Type*} [Field L] [CharZero L]
    {p q : Polynomial L} {c z₀ z₁ z₂ : L}
    (himm : p.derivative.eval c ≠ 0 ∨ q.derivative.eval c ≠ 0)
    (hev : (pluckerDualPoly p q z₀ z₁ z₂).eval c = 0) :
    ∀ {r : ℕ},
      (Polynomial.X - Polynomial.C c) ^ r ∣
        (p.derivative * q.derivative.derivative - q.derivative * p.derivative.derivative) →
      (Polynomial.X - Polynomial.C c) ^ (r + 1) ∣ pluckerDualPoly p q z₀ z₁ z₂
  | 0, _ => by
      rw [pow_one]
      exact Polynomial.dvd_iff_isRoot.mpr hev
  | k + 1, hW => by
      have hWk : (Polynomial.X - Polynomial.C c) ^ k ∣
          (p.derivative * q.derivative.derivative - q.derivative * p.derivative.derivative) :=
        dvd_trans (pow_dvd_pow _ (Nat.le_succ k)) hW
      have hFk : (Polynomial.X - Polynomial.C c) ^ (k + 1) ∣ pluckerDualPoly p q z₀ z₁ z₂ :=
        pow_succ_dvd_pluckerDualPoly_of_eval_zero himm hev hWk
      have hXC_irr : Irreducible (Polynomial.X - Polynomial.C c) :=
        Polynomial.irreducible_X_sub_C c
      have hdF' : (Polynomial.X - Polynomial.C c) ^ (k + 1) ∣
          (pluckerDualPoly p q z₀ z₁ z₂).derivative := by
        rcases himm with hp' | hq'
        · have hnd : ¬ (Polynomial.X - Polynomial.C c) ∣ p.derivative := by
            rw [Polynomial.dvd_iff_isRoot]; exact hp'
          have hrel : IsRelPrime ((Polynomial.X - Polynomial.C c) ^ (k + 1)) p.derivative :=
            ((Irreducible.isRelPrime_iff_not_dvd hXC_irr).mpr hnd).pow_left
          have hid := p_deriv_mul_pluckerDualPoly_deriv_sub p q z₀ z₁ z₂
          have hd_prod : (Polynomial.X - Polynomial.C c) ^ (k + 1) ∣
              p.derivative * (pluckerDualPoly p q z₀ z₁ z₂).derivative := by
            have heq : p.derivative * (pluckerDualPoly p q z₀ z₁ z₂).derivative =
                (Polynomial.C z₀ * p - Polynomial.C z₁) *
                  (p.derivative * q.derivative.derivative -
                    q.derivative * p.derivative.derivative) +
                p.derivative.derivative * pluckerDualPoly p q z₀ z₁ z₂ := by
              rw [← hid]; ring
            rw [heq]
            exact dvd_add (dvd_mul_of_dvd_right hW _) (dvd_mul_of_dvd_right hFk _)
          exact hrel.dvd_of_dvd_mul_left hd_prod
        · have hnd : ¬ (Polynomial.X - Polynomial.C c) ∣ q.derivative := by
            rw [Polynomial.dvd_iff_isRoot]; exact hq'
          have hrel : IsRelPrime ((Polynomial.X - Polynomial.C c) ^ (k + 1)) q.derivative :=
            ((Irreducible.isRelPrime_iff_not_dvd hXC_irr).mpr hnd).pow_left
          have hid := q_deriv_mul_pluckerDualPoly_deriv_sub p q z₀ z₁ z₂
          have hd_prod : (Polynomial.X - Polynomial.C c) ^ (k + 1) ∣
              q.derivative * (pluckerDualPoly p q z₀ z₁ z₂).derivative := by
            have heq : q.derivative * (pluckerDualPoly p q z₀ z₁ z₂).derivative =
                (Polynomial.C z₀ * q - Polynomial.C z₂) *
                  (p.derivative * q.derivative.derivative -
                    q.derivative * p.derivative.derivative) +
                q.derivative.derivative * pluckerDualPoly p q z₀ z₁ z₂ := by
              rw [← hid]; ring
            rw [heq]
            exact dvd_add (dvd_mul_of_dvd_right hW _) (dvd_mul_of_dvd_right hFk _)
          exact hrel.dvd_of_dvd_mul_left hd_prod
      exact pow_succ_dvd_of_eval_zero_of_pow_dvd_derivative hev hdF'

/-! ### Section 3: Master All-Depth Plücker Inflection Defect Exclusion -/

private lemma eq_C_of_isUnit_mvPoly_plucker {L : Type*} [Field L]
    {d : MvPolynomial (Fin 2) L} (hd : IsUnit d) :
    ∃ u : L, u ≠ 0 ∧ d = MvPolynomial.C u := by
  have hdeg0 : d.totalDegree = 0 := by
    obtain ⟨e, he⟩ := isUnit_iff_exists_inv.mp hd
    have hd_ne : d ≠ 0 := hd.ne_zero
    have he_ne : e ≠ 0 := by intro h0; rw [h0, mul_zero] at he; exact zero_ne_one he
    have htd := MvPolynomial.totalDegree_mul_of_isDomain hd_ne he_ne
    rw [he, MvPolynomial.totalDegree_one] at htd
    omega
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hdeg0
  refine ⟨d.coeff 0, ?_, hdeg0⟩
  intro h0
  exact hd.ne_zero (by rw [hdeg0, h0, map_zero])

private lemma w_not_eq_algebraMap_plucker {L : Type*} [Field L]
    (φ : FractionRing (MvPolynomial (Fin 2) L) ≃ₐ[L] FractionRing (MvPolynomial (Fin 2) L))
    (c : L) :
    φ (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
      (MvPolynomial.X 1)) ≠
      algebraMap L (FractionRing (MvPolynomial (Fin 2) L)) c := by
  intro heq
  set am := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
  have hinj : Function.Injective am := IsFractionRing.injective _ _
  have hc : algebraMap L (FractionRing (MvPolynomial (Fin 2) L)) c = φ (am (MvPolynomial.C c)) := by
    rw [← AlgEquiv.commutes φ c]; rfl
  rw [hc] at heq
  have hX : (MvPolynomial.X 1 : MvPolynomial (Fin 2) L) = MvPolynomial.C c :=
    hinj (φ.injective heq)
  have h0 := congrArg (MvPolynomial.eval ![0, (0 : L)]) hX
  have h1 := congrArg (MvPolynomial.eval ![0, (1 : L)]) hX
  simp only [MvPolynomial.eval_X, MvPolynomial.eval_C, Matrix.cons_val_one] at h0 h1
  exact zero_ne_one (h0.trans h1.symm)

private lemma isRelPrime_X_sub_C_pow_of_ne {L : Type*} [Field L]
    {a b : L} (hab : a ≠ b) (m n : ℕ) :
    IsRelPrime ((Polynomial.X - Polynomial.C a) ^ m)
      ((Polynomial.X - Polynomial.C b) ^ n) := by
  have hirr : Irreducible (Polynomial.X - Polynomial.C a) :=
    Polynomial.irreducible_X_sub_C a
  have hnd : ¬ (Polynomial.X - Polynomial.C a) ∣ (Polynomial.X - Polynomial.C b) := by
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C]
    exact sub_ne_zero.mpr hab
  exact (((Irreducible.isRelPrime_iff_not_dvd hirr).mpr hnd).pow_left).pow_right

private lemma prod_X_sub_C_pow_dvd_and_natDegree {L : Type*} [Field L]
    {ι : Type*} [DecidableEq ι] (I : Finset ι) (c : ι → L) (e : ι → ℕ)
    (hc_inj : Function.Injective c) {F : Polynomial L}
    (hdvd : ∀ i ∈ I, (Polynomial.X - Polynomial.C (c i)) ^ (e i) ∣ F) :
    (∏ i ∈ I, (Polynomial.X - Polynomial.C (c i)) ^ (e i)) ∣ F ∧
      (∏ i ∈ I, (Polynomial.X - Polynomial.C (c i)) ^ (e i)).natDegree =
        ∑ i ∈ I, e i ∧
      (∏ i ∈ I, (Polynomial.X - Polynomial.C (c i)) ^ (e i)) ≠ 0 := by
  induction I using Finset.induction_on with
  | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty, one_dvd, Polynomial.natDegree_one,
        ne_eq, one_ne_zero, not_false_eq_true, and_self]
  | @insert a J ha ih =>
      obtain ⟨hdJ, hdegJ, hneJ⟩ :=
        ih (fun i hi => hdvd i (Finset.mem_insert_of_mem hi))
      have hda : (Polynomial.X - Polynomial.C (c a)) ^ (e a) ∣ F :=
        hdvd a (Finset.mem_insert_self a J)
      have hrel : IsRelPrime ((Polynomial.X - Polynomial.C (c a)) ^ (e a))
          (∏ i ∈ J, (Polynomial.X - Polynomial.C (c i)) ^ (e i)) := by
        clear hdvd hdJ hdegJ hneJ hda ih
        induction J using Finset.induction_on with
        | empty =>
            rw [Finset.prod_empty]; exact isRelPrime_one_right
        | @insert b J' hb ih' =>
            have hab : c a ≠ c b := fun h =>
              ha (hc_inj h ▸ Finset.mem_insert_self b J')
            have ha' : a ∉ J' := fun h => ha (Finset.mem_insert_of_mem h)
            rw [Finset.prod_insert hb]
            exact IsRelPrime.mul_right
              (isRelPrime_X_sub_C_pow_of_ne hab (e a) (e b)) (ih' ha')
      have hnea : (Polynomial.X - Polynomial.C (c a)) ^ (e a) ≠ 0 :=
        pow_ne_zero (e a) (Polynomial.X_sub_C_ne_zero (c a))
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      refine ⟨hrel.mul_dvd hda hdJ, ?_, mul_ne_zero hnea hneJ⟩
      rw [Polynomial.natDegree_mul hnea hneJ, Polynomial.natDegree_pow,
        Polynomial.natDegree_X_sub_C, mul_one, hdegJ]

/-- **Master All-Depth Plücker Inflection Defect Theorem (Algebraically Closed Base)**:
over any `[Field L] [CharZero L] [IsAlgClosed L]`, let `(p(w), q(w))` be any non-collinear curve
(`p' q'' ≠ q' p''`) and `c : Fin N → L` (`1 ≤ N`) injective immersed inflection points with
`(X - C (c i)) ^ (r i) ∣ (p' q'' - q' p'')` (`1 ≤ r i`, `p'(c i) ≠ 0 ∨ q'(c i) ≠ 0`).
If `(φ, Ψ) ∈ Cr₂(L) × Cr₂(L)` has primitive inverse `(R₁/M, R₂/M)` (`M ≠ 0`) whose Jacobian
numerator `numJac M R₁ R₂` is supported up to associates on a set `S` of irreducibles satisfying
`∀ i₀ : Fin N, S.card * ((p' q'' - q' p'').natDegree + 2) + (r i₀ + 1) < ∑ i : Fin N, (r i + 1)`,
then `¬ IsPlanarKellerPair F₁ F₂` unconditionally (with zero bound on pole orders of `M`, zero bound
on `numJac` exponents, and zero non-concurrency hypothesis on the inflection tangents). -/
theorem not_isPlanarKellerPair_of_arbitrary_twoSided_cremona_plucker_defect_algClosed
    {L : Type*} [Field L] [CharZero L] [IsAlgClosed L]
    {p q u v : Polynomial L}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0)
    {N : ℕ} (hN : 1 ≤ N) (c : Fin N → L) (r : Fin N → ℕ)
    (hc_inj : Function.Injective c)
    (hr_pos : ∀ i : Fin N, 1 ≤ r i)
    (himm : ∀ i : Fin N, p.derivative.eval (c i) ≠ 0 ∨ q.derivative.eval (c i) ≠ 0)
    (hW_dvd : ∀ i : Fin N,
      (Polynomial.X - Polynomial.C (c i)) ^ (r i) ∣
        (p.derivative * q.derivative.derivative - q.derivative * p.derivative.derivative))
    (φ Ψ : FractionRing (MvPolynomial (Fin 2) L) ≃ₐ[L] FractionRing (MvPolynomial (Fin 2) L))
    {R₁ R₂ M F₁ F₂ : MvPolynomial (Fin 2) L}
    (hM : M ≠ 0)
    (hprim : ∀ d : MvPolynomial (Fin 2) L, d ∣ M → d ∣ R₁ → d ∣ R₂ → IsUnit d)
    (hΨ0 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
        (X 0)) = algebraMap _ _ R₁ / algebraMap _ _ M)
    (hΨ1 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
        (X 1)) = algebraMap _ _ R₂ / algebraMap _ _ M)
    (S : Finset (MvPolynomial (Fin 2) L))
    (hS_irr : ∀ Q ∈ S, Irreducible Q)
    (hS_supp : ∀ P : MvPolynomial (Fin 2) L, Irreducible P → P ∣ numJac M R₁ R₂ →
      ∃ Q ∈ S, Associated Q P)
    (hdefect : ∀ i₀ : Fin N,
      S.card * ((p.derivative * q.derivative.derivative -
        q.derivative * p.derivative.derivative).natDegree + 2) + (r i₀ + 1) <
        ∑ i : Fin N, (r i + 1))
    (hF₁ : φ (sweepFieldEmbedding hwr hpar hu
        (Ψ (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 0)))) =
      algebraMap _ _ F₁)
    (hF₂ : φ (sweepFieldEmbedding hwr hpar hu
        (Ψ (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 1)))) =
      algebraMap _ _ F₂) :
    ¬ IsPlanarKellerPair F₁ F₂ := by
  intro hK
  classical
  set am := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
  obtain ⟨p_w, q_w, hq_w, hrel, hw_eq⟩ := exists_relPrime_div_rep (φ (am (X 1)))
  have hat_most_one_unit : ∀ i₁ i₂ : Fin N,
      IsUnit (p_w - MvPolynomial.C (c i₁) * q_w) →
      IsUnit (p_w - MvPolynomial.C (c i₂) * q_w) → i₁ = i₂ := by
    intro i₁ i₂ hu₁ hu₂
    by_contra hi₁₂
    have hc₁₂ : c i₁ ≠ c i₂ := fun h => hi₁₂ (hc_inj h)
    obtain ⟨u₁, _, hC₁⟩ := eq_C_of_isUnit_mvPoly_plucker hu₁
    obtain ⟨u₂, _, hC₂⟩ := eq_C_of_isUnit_mvPoly_plucker hu₂
    have hdiff_ne : c i₂ - c i₁ ≠ 0 := sub_ne_zero.mpr hc₁₂.symm
    have hq_eq : q_w = MvPolynomial.C ((u₁ - u₂) / (c i₂ - c i₁)) := by
      have h1 : MvPolynomial.C (c i₂ - c i₁) * q_w = MvPolynomial.C (u₁ - u₂) := by
        rw [map_sub, map_sub, ← hC₁, ← hC₂]; ring
      have h2 : q_w = MvPolynomial.C (c i₂ - c i₁)⁻¹ * (MvPolynomial.C (c i₂ - c i₁) * q_w) := by
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hdiff_ne, map_one, one_mul]
      rw [h2, h1, ← map_mul, div_eq_inv_mul]
    have hp_eq : p_w = MvPolynomial.C (u₁ + c i₁ * ((u₁ - u₂) / (c i₂ - c i₁))) := by
      have h1 : p_w = (p_w - MvPolynomial.C (c i₁) * q_w) + MvPolynomial.C (c i₁) * q_w := by ring
      rw [h1, hC₁, hq_eq]; simp only [map_add, map_mul]
    have hamC : ∀ x : L, am (MvPolynomial.C x) = algebraMap L _ x :=
      fun x => (IsScalarTower.algebraMap_apply L (MvPolynomial (Fin 2) L)
        (FractionRing (MvPolynomial (Fin 2) L)) x).symm
    have hw_const : φ (am (X 1)) =
        algebraMap L _ ((u₁ + c i₁ * ((u₁ - u₂) / (c i₂ - c i₁))) /
          ((u₁ - u₂) / (c i₂ - c i₁))) := by
      rw [hw_eq, hp_eq, hq_eq, hamC, hamC, ← map_div₀]
    exact w_not_eq_algebraMap_plucker φ _ hw_const
  have hex_exc : ∃ i₀ : Fin N, ∀ i : Fin N, i ≠ i₀ →
      ¬ IsUnit (p_w - MvPolynomial.C (c i) * q_w) := by
    by_cases h : ∃ i₁ : Fin N, IsUnit (p_w - MvPolynomial.C (c i₁) * q_w)
    · rcases h with ⟨i₁, hi₁⟩
      exact ⟨i₁, fun i hi hu_i => hi (hat_most_one_unit i i₁ hu_i hi₁)⟩
    · refine ⟨⟨0, by omega⟩, fun i _ hu_i => h ⟨i, hu_i⟩⟩
  rcases hex_exc with ⟨i₀, hi₀⟩
  let I_fin : Finset (Fin N) := Finset.univ.erase i₀
  let Lform : Fin N → MvPolynomial (Fin 2) L := fun i =>
    MvPolynomial.C (p.eval (c i) * q.derivative.eval (c i) -
        q.eval (c i) * p.derivative.eval (c i)) * M +
      MvPolynomial.C (-q.derivative.eval (c i)) * R₁ +
      MvPolynomial.C (p.derivative.eval (c i)) * R₂
  have hhit : ∀ i ∈ I_fin, ∃ Q ∈ S, Q ∣ numJac M R₁ R₂ ∧ Q ∣ Lform i := by
    intro i hi
    have hnu : ¬ IsUnit (p_w - MvPolynomial.C (c i) * q_w) :=
      hi₀ i (Finset.ne_of_mem_erase hi)
    have hΔ_pow := immersed_wronskian_pow_dvd_tangentLine_aeval hwr hpar hu (c i) (r i)
      (himm i) (hW_dvd i) φ Ψ hM hΨ0 hΨ1 hF₁ hF₂ hK hq_w hrel hw_eq
    have hLform_eq :
        MvPolynomial.C (p.eval (c i) * q.derivative.eval (c i) -
            q.eval (c i) * p.derivative.eval (c i)) * M -
          MvPolynomial.C (q.derivative.eval (c i)) * R₁ +
          MvPolynomial.C (p.derivative.eval (c i)) * R₂ = Lform i := by
      dsimp only [Lform]; simp only [map_neg]; ring
    rw [hLform_eq] at hΔ_pow
    have hexP : ∃ P : MvPolynomial (Fin 2) L, Irreducible P ∧ P ^ (r i + 1) ∣ Lform i := by
      by_contra hno
      exact hnu (isUnit_of_pow_dvd_aeval_of_no_pow_dvd (by omega) hK
        (fun P hP hPk => hno ⟨P, hP, hPk⟩) hΔ_pow)
    obtain ⟨P, hP_irr, hPk_L⟩ := hexP
    have hP_nprim : ¬ (P ∣ M ∧ P ∣ R₁ ∧ P ∣ R₂) :=
      fun ⟨h1, h2, h3⟩ => hP_irr.not_isUnit (hprim P h1 h2 h3)
    have ha_nz : (p.eval (c i) * q.derivative.eval (c i) -
        q.eval (c i) * p.derivative.eval (c i)) ≠ 0 ∨
        (-q.derivative.eval (c i)) ≠ 0 ∨ p.derivative.eval (c i) ≠ 0 := by
      rcases himm i with hp' | hq'
      · exact Or.inr (Or.inr hp')
      · exact Or.inr (Or.inl (neg_ne_zero.mpr hq'))
    have hri2 : 2 ≤ r i + 1 := by have := hr_pos i; omega
    have hPk_J : P ^ (r i + 1) ∣ numJac M R₁ R₂ :=
      (cremona_pow_dvd_numJac_and_contraction_of_pow_dvd_linear_comb Ψ hM hP_irr hP_nprim
        hΨ0 hΨ1 ha_nz hri2 hPk_L).1
    have hP_J : P ∣ numJac M R₁ R₂ :=
      dvd_trans (dvd_pow_self P (by omega)) hPk_J
    have hP_L : P ∣ Lform i :=
      dvd_trans (dvd_pow_self P (by omega)) hPk_L
    obtain ⟨Q, hQS, hassoc⟩ := hS_supp P hP_irr hP_J
    exact ⟨Q, hQS, dvd_trans hassoc.dvd hP_J, dvd_trans hassoc.dvd hP_L⟩
  let q_of : Fin N → MvPolynomial (Fin 2) L := fun i =>
    if hi : i ∈ I_fin then Classical.choose (hhit i hi) else 0
  have hq_eq : ∀ i (hi : i ∈ I_fin), q_of i = Classical.choose (hhit i hi) := by
    intro i hi; dsimp only [q_of]; split_ifs; rfl
  have hq_mem : ∀ i ∈ I_fin, q_of i ∈ S := fun i hi => by
    rw [hq_eq i hi]; exact (Classical.choose_spec (hhit i hi)).1
  have hq_J : ∀ i ∈ I_fin, q_of i ∣ numJac M R₁ R₂ := fun i hi => by
    rw [hq_eq i hi]; exact (Classical.choose_spec (hhit i hi)).2.1
  have hq_L : ∀ i ∈ I_fin, q_of i ∣ Lform i := fun i hi => by
    rw [hq_eq i hi]; exact (Classical.choose_spec (hhit i hi)).2.2
  set Wdeg := (p.derivative * q.derivative.derivative -
    q.derivative * p.derivative.derivative).natDegree
  have hfiber_le : ∀ Q ∈ S,
      (∑ i ∈ I_fin with q_of i = Q, (r i + 1)) ≤ Wdeg + 2 := by
    intro Q hQS
    set J_Q := I_fin.filter (fun i => q_of i = Q)
    by_cases hne : J_Q.Nonempty
    · obtain ⟨i₁, hi₁⟩ := hne
      have hi₁_fin : i₁ ∈ I_fin := (Finset.mem_filter.mp hi₁).1
      have hi₁_eq : q_of i₁ = Q := (Finset.mem_filter.mp hi₁).2
      have hQ_J : Q ∣ numJac M R₁ R₂ := hi₁_eq ▸ hq_J i₁ hi₁_fin
      have hQ_irr : Irreducible Q := hS_irr Q hQS
      have hQ_nprim : ¬ (Q ∣ M ∧ Q ∣ R₁ ∧ Q ∣ R₂) :=
        fun ⟨h1, h2, h3⟩ => hQ_irr.not_isUnit (hprim Q h1 h2 h3)
      obtain ⟨z₀, z₁, z₂, hz_ne, h01, h02, h12⟩ :=
        cremona_projective_contraction_of_irreducible_dvd_numJac Ψ hM hQ_irr hQ_J hQ_nprim hΨ0 hΨ1
      have hdvd_F : ∀ i ∈ J_Q,
          (Polynomial.X - Polynomial.C (c i)) ^ (r i + 1) ∣
            pluckerDualPoly p q z₀ z₁ z₂ := by
        intro i hiJ
        have hi_fin : i ∈ I_fin := (Finset.mem_filter.mp hiJ).1
        have hi_eq : q_of i = Q := (Finset.mem_filter.mp hiJ).2
        have hQ_Li : Q ∣ Lform i := hi_eq ▸ hq_L i hi_fin
        have hinc := cremona_center_incident_of_dvd_linear_comb hQ_nprim h01 h02 h12 hQ_Li
        have hev : (pluckerDualPoly p q z₀ z₁ z₂).eval (c i) = 0 := by
          rw [pluckerDualPoly_eval]
          linear_combination hinc
        exact pow_succ_dvd_pluckerDualPoly_of_eval_zero (himm i) hev (hW_dvd i)
      obtain ⟨hprod_dvd, hprod_deg, _⟩ :=
        prod_X_sub_C_pow_dvd_and_natDegree J_Q c (fun i => r i + 1) hc_inj hdvd_F
      have hF_ne : pluckerDualPoly p q z₀ z₁ z₂ ≠ 0 := pluckerDualPoly_ne_zero hwr hz_ne
      have hle1 : (∏ i ∈ J_Q, (Polynomial.X - Polynomial.C (c i)) ^ (r i + 1)).natDegree ≤
          (pluckerDualPoly p q z₀ z₁ z₂).natDegree :=
        Polynomial.natDegree_le_of_dvd hprod_dvd hF_ne
      rw [hprod_deg] at hle1
      exact le_trans hle1 (pluckerDualPoly_natDegree_le hwr z₀ z₁ z₂)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      exact Nat.zero_le _
  have hsum_part : ∑ i ∈ I_fin, (r i + 1) ≤ S.card * (Wdeg + 2) := by
    rw [← Finset.sum_fiberwise_of_maps_to hq_mem (fun i => r i + 1)]
    calc ∑ Q ∈ S, ∑ i ∈ I_fin with q_of i = Q, (r i + 1)
        ≤ ∑ _Q ∈ S, (Wdeg + 2) := Finset.sum_le_sum hfiber_le
      _ = S.card * (Wdeg + 2) := by rw [Finset.sum_const, smul_eq_mul]
  have hsum_tot : ∑ i ∈ I_fin, (r i + 1) + (r i₀ + 1) = ∑ i : Fin N, (r i + 1) :=
    Finset.sum_erase_add Finset.univ (fun i => r i + 1) (Finset.mem_univ i₀)
  have hbad := hdefect i₀
  omega

/-! ### Section 4: Base-Change `totalDegree` Prime-Support Bound & Intrinsic Base-Field Exclusions -/

/-- Injectivity of `f : R →+* S` preserves `MvPolynomial.totalDegree`. -/
theorem totalDegree_mvPoly_map_of_injective {R S σ : Type*} [CommSemiring R] [CommSemiring S]
    {f : R →+* S} (hf : Function.Injective f) (p : MvPolynomial σ R) :
    (MvPolynomial.map f p).totalDegree = p.totalDegree := by
  unfold MvPolynomial.totalDegree
  rw [MvPolynomial.support_map_of_injective p hf]

/-- **Universal `totalDegree` Prime-Support Bound**:
over any `[Field L]`, every nonzero `A ∈ L[u₁, u₂]` has a finite set `S` of at most
`A.totalDegree` irreducible divisors covering all irreducible divisors of `A` up to associates. -/
theorem exists_primeSupport_finset_card_le_totalDegree {L : Type*} [Field L]
    (A : MvPolynomial (Fin 2) L) (hA : A ≠ 0) :
    ∃ S : Finset (MvPolynomial (Fin 2) L),
      S.card ≤ A.totalDegree ∧
      (∀ Q ∈ S, Irreducible Q ∧ Q ∣ A) ∧
      (∀ P : MvPolynomial (Fin 2) L, Irreducible P → P ∣ A → ∃ Q ∈ S, Associated Q P) := by
  classical
  suffices ∀ n : ℕ, ∀ B : MvPolynomial (Fin 2) L, B ≠ 0 → B.totalDegree = n →
      ∃ S : Finset (MvPolynomial (Fin 2) L),
        S.card ≤ n ∧
        (∀ Q ∈ S, Irreducible Q ∧ Q ∣ B) ∧
        (∀ P : MvPolynomial (Fin 2) L, Irreducible P → P ∣ B → ∃ Q ∈ S, Associated Q P) from
    this A.totalDegree A hA rfl
  intro n
  refine Nat.strongRecOn n ?_
  intro n ih B hB hBn
  by_cases hu : IsUnit B
  · refine ⟨∅, Nat.zero_le n, by simp, ?_⟩
    intro P hP hPB
    exact False.elim (hP.not_isUnit (isUnit_of_dvd_unit hPB hu))
  · obtain ⟨Q₀, hQ₀_irr, hQ₀_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hu hB
    rcases hQ₀_dvd with ⟨B', hB_eq⟩
    have hB'_ne : B' ≠ 0 := fun h0 => hB (by rw [hB_eq, h0, mul_zero])
    have hQ₀_deg : 1 ≤ Q₀.totalDegree := by
      by_contra h0
      have hd0 : Q₀.totalDegree = 0 := by omega
      have hc : Q₀ = MvPolynomial.C (Q₀.coeff 0) :=
        MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hd0
      have hc_ne : Q₀.coeff 0 ≠ 0 := by
        intro hc0; apply hQ₀_irr.ne_zero; rw [hc, hc0, map_zero]
      exact hQ₀_irr.not_isUnit (hc ▸ (IsUnit.mk0 (Q₀.coeff 0) hc_ne).map MvPolynomial.C)
    have hmul_deg : n = Q₀.totalDegree + B'.totalDegree := by
      rw [← hBn, hB_eq, MvPolynomial.totalDegree_mul_of_isDomain hQ₀_irr.ne_zero hB'_ne]
    have hlt : B'.totalDegree < n := by omega
    obtain ⟨S', hS'_card, hS'_mem, hS'_supp⟩ := ih B'.totalDegree hlt B' hB'_ne rfl
    by_cases hex : ∃ Q ∈ S', Associated Q Q₀
    · refine ⟨S', by omega, ?_, ?_⟩
      · intro Q hQ
        obtain ⟨hQi, hQd⟩ := hS'_mem Q hQ
        exact ⟨hQi, dvd_trans hQd ⟨Q₀, by rw [hB_eq]; ring⟩⟩
      · intro P hP hPB
        rw [hB_eq] at hPB
        have hP_prime : Prime P := UniqueFactorizationMonoid.irreducible_iff_prime.mp hP
        rcases hP_prime.dvd_or_dvd hPB with hPQ₀ | hPB'
        · rcases hex with ⟨Q, hQS', hassoc⟩
          have hassocP : Associated Q₀ P :=
            associated_of_dvd_dvd (hP.dvd_symm hQ₀_irr hPQ₀) hPQ₀
          exact ⟨Q, hQS', hassoc.trans hassocP⟩
        · exact hS'_supp P hP hPB'
    · refine ⟨insert Q₀ S', ?_, ?_, ?_⟩
      · refine le_trans (Finset.card_insert_le Q₀ S') ?_; omega
      · intro Q hQ
        rcases Finset.mem_insert.mp hQ with rfl | hQS'
        · exact ⟨hQ₀_irr, ⟨B', hB_eq⟩⟩
        · obtain ⟨hQi, hQd⟩ := hS'_mem Q hQS'
          exact ⟨hQi, dvd_trans hQd ⟨Q₀, by rw [hB_eq]; ring⟩⟩
      · intro P hP hPB
        rw [hB_eq] at hPB
        have hP_prime : Prime P := UniqueFactorizationMonoid.irreducible_iff_prime.mp hP
        rcases hP_prime.dvd_or_dvd hPB with hPQ₀ | hPB'
        · have hassocP : Associated Q₀ P :=
            associated_of_dvd_dvd (hP.dvd_symm hQ₀_irr hPQ₀) hPQ₀
          exact ⟨Q₀, Finset.mem_insert_self Q₀ S', hassocP⟩
        · obtain ⟨Q, hQS', hassoc⟩ := hS'_supp P hP hPB'
          exact ⟨Q, Finset.mem_insert_of_mem hQS', hassoc⟩


/-- Every fiber-graph polynomial `u₁ + f(u₂)` (`f ∈ L[X]` of arbitrary degree) is irreducible in
`L[u₁, u₂]` over any field `L`. -/
theorem irreducible_X_zero_add_aeval_X_one {L : Type*} [Field L] (f : Polynomial L) :
    Irreducible ((X 0 : MvPolynomial (Fin 2) L) + Polynomial.aeval (X 1) f) := by
  let e : MvPolynomial (Fin 2) L ≃ₐ[L] Polynomial (MvPolynomial (Fin 1) L) :=
    MvPolynomial.finSuccEquiv L 1
  have he_X0 : e (X 0) = Polynomial.X := MvPolynomial.finSuccEquiv_X_zero
  have he_f : ∃ g₀ : MvPolynomial (Fin 1) L, e (Polynomial.aeval (X 1) f) = Polynomial.C g₀ := by
    refine ⟨Polynomial.aeval (X 0 : MvPolynomial (Fin 1) L) f, ?_⟩
    induction f using Polynomial.induction_on' with
    | add p q hp hq =>
        simp only [map_add, hp, hq]
    | monomial n a =>
        simp only [Polynomial.aeval_monomial, map_mul, map_pow]
        have h1 : e (algebraMap L (MvPolynomial (Fin 2) L) a) =
            Polynomial.C (algebraMap L (MvPolynomial (Fin 1) L) a) := by
          rw [AlgEquiv.commutes]
          exact IsScalarTower.algebraMap_apply L (MvPolynomial (Fin 1) L)
            (Polynomial (MvPolynomial (Fin 1) L)) a
        have h2 : e (X 1) = Polynomial.C (X 0) := by
          change MvPolynomial.finSuccEquiv L 1 (X (Fin.succ 0)) = Polynomial.C (X 0)
          exact MvPolynomial.finSuccEquiv_X_succ
        rw [h1, h2, ← map_pow, ← map_mul]
  rcases he_f with ⟨g₀, hg₀⟩
  have he_tot : e ((X 0 : MvPolynomial (Fin 2) L) + Polynomial.aeval (X 1) f) =
      Polynomial.X + Polynomial.C g₀ := by
    rw [map_add, he_X0, hg₀]
  have hirr_poly : Irreducible (Polynomial.X + Polynomial.C g₀) := by
    have hmonic : (Polynomial.X + Polynomial.C g₀).Monic := Polynomial.monic_X_add_C g₀
    have hdeg1 : (Polynomial.X + Polynomial.C g₀).natDegree = 1 :=
      Polynomial.natDegree_X_add_C g₀
    refine ⟨?_, ?_⟩
    · intro hu
      have hd0 : (Polynomial.X + Polynomial.C g₀).natDegree = 0 :=
        Polynomial.natDegree_eq_zero_of_isUnit hu
      omega
    · intro a b hab
      have ha_ne : a ≠ 0 := by
        intro h0; rw [h0, zero_mul] at hab; exact hmonic.ne_zero hab
      have hb_ne : b ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hab; exact hmonic.ne_zero hab
      have hsum : a.natDegree + b.natDegree = 1 := by
        rw [← Polynomial.natDegree_mul ha_ne hb_ne, ← hab, hdeg1]
      have hlc_mul : a.leadingCoeff * b.leadingCoeff = 1 := by
        rw [← Polynomial.leadingCoeff_mul, ← hab, hmonic.leadingCoeff]
      rcases (by omega : a.natDegree = 0 ∨ b.natDegree = 0) with ha0 | hb0
      · left
        have ha_lc : a.coeff 0 = a.leadingCoeff := by
          rw [← Polynomial.coeff_natDegree, ha0]
        have haC : a = Polynomial.C a.leadingCoeff := by
          rw [← ha_lc]; exact Polynomial.eq_C_of_natDegree_eq_zero ha0
        rw [haC]
        exact (IsUnit.of_mul_eq_one b.leadingCoeff hlc_mul).map Polynomial.C
      · right
        have hb_lc : b.coeff 0 = b.leadingCoeff := by
          rw [← Polynomial.coeff_natDegree, hb0]
        have hbC : b = Polynomial.C b.leadingCoeff := by
          rw [← hb_lc]; exact Polynomial.eq_C_of_natDegree_eq_zero hb0
        rw [hbC]
        exact (IsUnit.of_mul_eq_one a.leadingCoeff
          (mul_comm a.leadingCoeff b.leadingCoeff ▸ hlc_mul)).map Polynomial.C
  exact (MulEquiv.irreducible_iff e.toMulEquiv).mp (he_tot.symm ▸ hirr_poly)

/-- Over any characteristic-zero field `K`, every `Squarefree` polynomial `f : K[X]` is
`Separable` (`IsCoprime f f.derivative`). -/
theorem separable_of_squarefree_charZero {K : Type*} [Field K] [CharZero K]
    {f : Polynomial K} (hf : Squarefree f) :
    f.Separable := by
  classical
  have hd_u : IsUnit (EuclideanDomain.gcd f f.derivative) := by
    by_contra hd_nu
    have hd_ne : EuclideanDomain.gcd f f.derivative ≠ 0 := fun h0 =>
      hf.ne_zero ((EuclideanDomain.gcd_eq_zero_iff.mp h0).1)
    obtain ⟨π, hπ_irr, hπ_dvd_d⟩ := WfDvdMonoid.exists_irreducible_factor hd_nu hd_ne
    have hπ_f : π ∣ f := dvd_trans hπ_dvd_d (EuclideanDomain.gcd_dvd_left f f.derivative)
    have hπ_df : π ∣ f.derivative :=
      dvd_trans hπ_dvd_d (EuclideanDomain.gcd_dvd_right f f.derivative)
    obtain ⟨q, hfq⟩ := hπ_f
    have hπ_not_q : ¬ (π ∣ q) := by
      rintro ⟨r, hqr⟩
      exact hπ_irr.not_isUnit (hf π ⟨r, by rw [hfq, hqr]; ring⟩)
    have hdf_eq : f.derivative = π.derivative * q + π * q.derivative := by
      rw [hfq, Polynomial.derivative_mul]
    have hπ_dπq : π ∣ π.derivative * q := by
      have hsub : π ∣ f.derivative - π * q.derivative :=
        dvd_sub hπ_df (dvd_mul_right π q.derivative)
      have heq : f.derivative - π * q.derivative = π.derivative * q := by
        rw [hdf_eq]; ring
      rwa [heq] at hsub
    have hπ_dπ : π ∣ π.derivative :=
      (hπ_irr.prime.dvd_or_dvd hπ_dπq).resolve_right hπ_not_q
    have hdeg_pos : 0 < π.natDegree := by
      by_contra h0
      have hdeg0 : π.natDegree = 0 := by omega
      have hπC := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
      have hπ0 : π.coeff 0 ≠ 0 := by
        intro hc0
        apply hπ_irr.ne_zero
        rw [hπC, hc0, Polynomial.C_0]
      exact hπ_irr.not_isUnit (hπC ▸ isUnit_C.mpr (IsUnit.mk0 _ hπ0))
    have hdπ_ne : π.derivative ≠ 0 := by
      intro hd0
      have hcoeff : π.derivative.coeff (π.natDegree - 1) =
          π.coeff π.natDegree * (π.natDegree : K) := by
        have h1 : π.natDegree - 1 + 1 = π.natDegree := Nat.sub_add_cancel hdeg_pos
        rw [Polynomial.coeff_derivative]
        conv_rhs => rw [← h1]
        push_cast
        ring
      rw [hd0, Polynomial.coeff_zero] at hcoeff
      rcases mul_eq_zero.mp hcoeff.symm with hlc | hnat
      · exact hπ_irr.ne_zero (Polynomial.leadingCoeff_eq_zero.mp hlc)
      · exact (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hdeg_pos)) hnat
    exact absurd (Polynomial.natDegree_le_of_dvd hπ_dπ hdπ_ne)
      (not_le_of_gt (Polynomial.natDegree_derivative_lt (Nat.ne_of_gt hdeg_pos)))
  obtain ⟨u, hu⟩ := isUnit_iff_exists_inv'.mp hd_u
  refine ⟨u * EuclideanDomain.gcdA f f.derivative, u * EuclideanDomain.gcdB f f.derivative, ?_⟩
  calc u * EuclideanDomain.gcdA f f.derivative * f +
        u * EuclideanDomain.gcdB f f.derivative * f.derivative
      = u * (f * EuclideanDomain.gcdA f f.derivative +
          f.derivative * EuclideanDomain.gcdB f f.derivative) := by ring
    _ = u * EuclideanDomain.gcd f f.derivative := by rw [← EuclideanDomain.gcd_eq_gcd_ab]
    _ = 1 := hu

/-- **All-Depth Intrinsic Plücker Exclusion for Immersed Squarefree-Wronskian Curves**:
over **any** `[Field K] [CharZero K]`, for **any** immersed polynomial curve `(p(w), q(w))`
(`IsRelPrime p.derivative q.derivative`) whose Wronskian `W = p' q'' - q' p''` satisfies
`Squarefree W` and `5 ≤ W.natDegree`, and **any** `(φ, Ψ) ∈ Cr₂(K) × Cr₂(K)` whose primitive
inverse `(R₁/M, R₂/M)` (`M ≠ 0`) satisfies `numJac M R₁ R₂ ∣ C κ * G ^ E` (`κ ≠ 0`, arbitrary
`E : ℕ`, with `G` geometrically irreducible over `AlgebraicClosure K`),
`¬ IsPlanarKellerPair F₁ F₂` unconditionally (zero rational inflection points required, zero
non-concurrency assumption, arbitrary pole orders of `M`, arbitrary `numJac` exponent `E`). -/
theorem not_isPlanarKellerPair_of_arbitrary_twoSided_cremona_immersed_squarefree_wronskian
    {K : Type*} [Field K] [CharZero K]
    {p q u v : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0)
    (himm : IsRelPrime p.derivative q.derivative)
    (hsfW : Squarefree (p.derivative * q.derivative.derivative -
      q.derivative * p.derivative.derivative))
    (hdegW : 5 ≤ (p.derivative * q.derivative.derivative -
      q.derivative * p.derivative.derivative).natDegree)
    (φ Ψ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    {R₁ R₂ M G F₁ F₂ : MvPolynomial (Fin 2) K} {κ : K} {E : ℕ}
    (hM : M ≠ 0) (hκ : κ ≠ 0)
    (hprim : ∀ d : MvPolynomial (Fin 2) K, d ∣ M → d ∣ R₁ → d ∣ R₂ → IsUnit d)
    (hG_geom : Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) G))
    (hJ_dvd : numJac M R₁ R₂ ∣ MvPolynomial.C κ * G ^ E)
    (hΨ0 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
        (X 0)) =
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) R₁ /
        algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) M)
    (hΨ1 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
        (X 1)) =
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) R₂ /
        algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) M)
    (hF₁ : φ (sweepFieldEmbedding hwr hpar hu
        (Ψ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)))) =
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₁)
    (hF₂ : φ (sweepFieldEmbedding hwr hpar hu
        (Ψ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1)))) =
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₂) :
    ¬ IsPlanarKellerPair F₁ F₂ := by
  intro hK
  classical
  let L := AlgebraicClosure K
  let iKL := algebraMap K L
  let amK := algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
  let amL := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
  obtain ⟨hwrL, u₀, v₀, _, _, hpar₀, hu₀, _, φL', hFL₁, hFL₂, hKL⟩ :=
    twoSided_cremona_algClosed_transfer hwr hpar hu φ Ψ hF₁.symm hF₂.symm hK
  let pL := p.map iKL
  let qL := q.map iKL
  let ΨL := baseChangeCremona iKL Ψ
  let ML := MvPolynomial.map iKL M
  let R₁L := MvPolynomial.map iKL R₁
  let R₂L := MvPolynomial.map iKL R₂
  let G_L : MvPolynomial (Fin 2) L := MvPolynomial.map iKL G
  have hML : ML ≠ 0 :=
    fun h0 => hM (MvPolynomial.map_injective iKL iKL.injective (h0.trans (map_zero _).symm))
  have hprimL := isPrimTriple_mvPoly_map iKL hM hprim
  have hΨL_inv : ∀ (j : Fin 2) (R : MvPolynomial (Fin 2) K),
      Ψ.symm (amK (X j)) = amK R / amK M →
      ΨL.symm (amL (X j)) = amL (MvPolynomial.map iKL R) / amL ML := by
    intro j R hinv
    have h1 : amL (X j) = baseChangeFracHom iKL (amK (X j)) := by
      rw [baseChangeFracHom_algebraMap, MvPolynomial.map_X]
    rw [h1, baseChangeCremona_symm_fracHom, hinv, map_div₀,
      baseChangeFracHom_algebraMap, baseChangeFracHom_algebraMap]
  set W := p.derivative * q.derivative.derivative - q.derivative * p.derivative.derivative
  set WL := pL.derivative * qL.derivative.derivative - qL.derivative * pL.derivative.derivative
  have hWL_eq : WL = W.map iKL := by
    dsimp only [WL, W, pL, qL]
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.derivative_map]
  have hWL_deg : WL.natDegree = W.natDegree := by
    rw [hWL_eq]; exact Polynomial.natDegree_map_eq_of_injective iKL.injective W
  have hW_sep : W.Separable := separable_of_squarefree_charZero hsfW
  have hWL_sep : WL.Separable := hWL_eq ▸ hW_sep.map
  have hWL_nodup : WL.roots.Nodup := Polynomial.nodup_roots hWL_sep
  have hWL_card : WL.roots.toFinset.card = W.natDegree := by
    rw [Multiset.toFinset_card_of_nodup hWL_nodup,
      ← (IsAlgClosed.splits WL).natDegree_eq_card_roots, hWL_deg]
  set Rset := WL.roots.toFinset
  set N := Rset.card
  have hN_eq : N = W.natDegree := hWL_card
  have hN1 : 1 ≤ N := by omega
  let eFin : Fin N ≃ Rset := Rset.equivFin.symm
  let c : Fin N → L := fun i => (eFin i : L)
  have hc_inj : Function.Injective c := fun i j hij =>
    eFin.injective (Subtype.ext hij)
  have hc_root : ∀ i : Fin N, WL.eval (c i) = 0 := by
    intro i
    have hmem : c i ∈ WL.roots := Multiset.mem_toFinset.mp (eFin i).2
    exact (Polynomial.mem_roots (sub_ne_zero.mpr hwrL)).mp hmem
  have hbez : ∃ A B : Polynomial K, A * p.derivative + B * q.derivative = 1 := by
    have hd_u : IsUnit (EuclideanDomain.gcd p.derivative q.derivative) :=
      himm (EuclideanDomain.gcd_dvd_left p.derivative q.derivative)
        (EuclideanDomain.gcd_dvd_right p.derivative q.derivative)
    obtain ⟨u_g, hu_g⟩ := isUnit_iff_exists_inv'.mp hd_u
    refine ⟨u_g * EuclideanDomain.gcdA p.derivative q.derivative,
      u_g * EuclideanDomain.gcdB p.derivative q.derivative, ?_⟩
    have hab := EuclideanDomain.gcd_eq_gcd_ab p.derivative q.derivative
    linear_combination hu_g - u_g * hab
  obtain ⟨Ap, Bq, hAB_eq⟩ := hbez
  have himmL : ∀ i : Fin N, pL.derivative.eval (c i) ≠ 0 ∨ qL.derivative.eval (c i) ≠ 0 := by
    intro i
    by_contra hboth
    have hp0 : pL.derivative.eval (c i) = 0 := not_ne_iff.mp (fun h => hboth (Or.inl h))
    have hq0 : qL.derivative.eval (c i) = 0 := not_ne_iff.mp (fun h => hboth (Or.inr h))
    have hm := congrArg (fun f => Polynomial.eval (c i) (Polynomial.map iKL f)) hAB_eq
    have hp'_map : (p.derivative).map iKL = pL.derivative := (Polynomial.derivative_map p iKL).symm
    have hq'_map : (q.derivative).map iKL = qL.derivative := (Polynomial.derivative_map q iKL).symm
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one, hp'_map, hq'_map,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one] at hm
    change (Ap.map iKL).eval (c i) * pL.derivative.eval (c i) +
      (Bq.map iKL).eval (c i) * qL.derivative.eval (c i) = 1 at hm
    rw [hp0, hq0, mul_zero, mul_zero, add_zero] at hm
    exact zero_ne_one hm
  have hW_dvd : ∀ i : Fin N, (Polynomial.X - Polynomial.C (c i)) ^ 1 ∣ WL := by
    intro i; rw [pow_one]; exact Polynomial.dvd_iff_isRoot.mpr (hc_root i)
  let S : Finset (MvPolynomial (Fin 2) L) := {G_L}
  have hS_irr : ∀ Q ∈ S, Irreducible Q := by
    intro Q hQ; rw [Finset.mem_singleton.mp hQ]; exact hG_geom
  have hS_supp : ∀ P : MvPolynomial (Fin 2) L, Irreducible P →
      P ∣ numJac ML R₁L R₂L → ∃ Q ∈ S, Associated Q P := by
    intro P hP hPJ
    have hJL_dvd : numJac ML R₁L R₂L ∣ MvPolynomial.C (iKL κ) * G_L ^ E := by
      rw [numJac_map_ringHom]
      have hm := map_dvd (MvPolynomial.map iKL) hJ_dvd
      simpa only [map_mul, map_pow, MvPolynomial.map_C] using hm
    have hP_prod : P ∣ MvPolynomial.C (iKL κ) * G_L ^ E := dvd_trans hPJ hJL_dvd
    have hP_prime : Prime P := UniqueFactorizationMonoid.irreducible_iff_prime.mp hP
    have hκL_ne : iKL κ ≠ 0 := fun h0 => hκ (iKL.injective (h0.trans (map_zero iKL).symm))
    have hC_unit : IsUnit (MvPolynomial.C (iKL κ) : MvPolynomial (Fin 2) L) :=
      (IsUnit.mk0 (iKL κ) hκL_ne).map MvPolynomial.C
    have hP_pow : P ∣ G_L ^ E :=
      (hP_prime.dvd_or_dvd hP_prod).resolve_left
        (fun hPC => hP.not_isUnit (isUnit_of_dvd_unit hPC hC_unit))
    have hP_GL : P ∣ G_L := hP_prime.dvd_of_dvd_pow hP_pow
    have hassoc : Associated G_L P :=
      associated_of_dvd_dvd (hP.dvd_symm hG_geom hP_GL) hP_GL
    exact ⟨G_L, Finset.mem_singleton_self G_L, hassoc⟩
  have hdefect : ∀ i₀ : Fin N,
      S.card * (WL.natDegree + 2) + ((fun _ => 1) i₀ + 1) <
        ∑ _i : Fin N, (1 + 1) := by
    intro _
    dsimp only
    rw [Finset.card_singleton, Finset.sum_const, Finset.card_fin, smul_eq_mul, hWL_deg, hN_eq]
    omega
  exact not_isPlanarKellerPair_of_arbitrary_twoSided_cremona_plucker_defect_algClosed
    hwrL hpar₀ hu₀ hN1 c (fun _ => 1) hc_inj (fun _ => le_refl 1) himmL hW_dvd
    φL' ΨL hML hprimL (hΨL_inv 0 R₁ hΨ0) (hΨL_inv 1 R₂ hΨ1)
    S hS_irr hS_supp hdefect hFL₁.symm hFL₂.symm hKL

/-- **Universal All-Depth Geometric-Prime-Power Exclusion for Degree-`≥ 7` Graph Curves**:
over **any** `[Field K] [CharZero K]`, for **every** graph curve `(w, q(w))` with
`7 ≤ q.natDegree` and `Squarefree q.derivative.derivative` (requiring zero `K`-rational inflection
points and zero non-concurrency hypothesis), and **every** `(φ, Ψ) ∈ Cr₂(K) × Cr₂(K)` whose
primitive inverse `(R₁/M, R₂/M)` (`M ≠ 0`) satisfies `numJac M R₁ R₂ ∣ C κ * G ^ E` (`κ ≠ 0`,
`Irreducible (G.map (algebraMap K (AlgebraicClosure K)))`, arbitrary `E : ℕ`, arbitrary pole order
of `M`), `¬ IsPlanarKellerPair F₁ F₂` unconditionally. -/
theorem not_isPlanarKellerPair_of_arbitrary_twoSided_cremona_graphCurve_deg_ge_seven
    {K : Type*} [Field K] [CharZero K]
    {q u v : Polynomial K}
    (hq_deg : 7 ≤ q.natDegree)
    (hsf_q'' : Squarefree q.derivative.derivative)
    (hpar : (Polynomial.X : Polynomial K).derivative * v = q.derivative * u) (hu : u ≠ 0)
    (φ Ψ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    {R₁ R₂ M G F₁ F₂ : MvPolynomial (Fin 2) K} {κ : K} {E : ℕ}
    (hM : M ≠ 0) (hκ : κ ≠ 0)
    (hprim : ∀ d : MvPolynomial (Fin 2) K, d ∣ M → d ∣ R₁ → d ∣ R₂ → IsUnit d)
    (hG_geom : Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) G))
    (hJ_dvd : numJac M R₁ R₂ ∣ MvPolynomial.C κ * G ^ E)
    (hΨ0 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
        (X 0)) =
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) R₁ /
        algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) M)
    (hΨ1 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
        (X 1)) =
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) R₂ /
        algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) M)
    (hF₁ : φ (sweepFieldEmbedding
        (by
          obtain ⟨hdq', _⟩ := deriv_natDegree_and_leadingCoeff_charZero (f := q) (by omega)
          obtain ⟨hdq'', hlq''⟩ :=
            deriv_natDegree_and_leadingCoeff_charZero (f := q.derivative) (by rw [hdq']; omega)
          have hq'_ne : q.derivative ≠ 0 := by intro h0; rw [h0] at hdq'; simp at hdq'; omega
          have hq''_ne : q.derivative.derivative ≠ 0 := by
            rw [← Polynomial.leadingCoeff_ne_zero, hlq'']
            exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hq'_ne)
              (Nat.cast_ne_zero.mpr (by rw [hdq']; omega))
          simpa [Polynomial.derivative_X, Polynomial.derivative_one] using hq''_ne)
        hpar hu
        (Ψ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)))) =
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₁)
    (hF₂ : φ (sweepFieldEmbedding
        (by
          obtain ⟨hdq', _⟩ := deriv_natDegree_and_leadingCoeff_charZero (f := q) (by omega)
          obtain ⟨hdq'', hlq''⟩ :=
            deriv_natDegree_and_leadingCoeff_charZero (f := q.derivative) (by rw [hdq']; omega)
          have hq'_ne : q.derivative ≠ 0 := by intro h0; rw [h0] at hdq'; simp at hdq'; omega
          have hq''_ne : q.derivative.derivative ≠ 0 := by
            rw [← Polynomial.leadingCoeff_ne_zero, hlq'']
            exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hq'_ne)
              (Nat.cast_ne_zero.mpr (by rw [hdq']; omega))
          simpa [Polynomial.derivative_X, Polynomial.derivative_one] using hq''_ne)
        hpar hu
        (Ψ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1)))) =
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₂) :
    ¬ IsPlanarKellerPair F₁ F₂ := by
  obtain ⟨hdq', _⟩ := deriv_natDegree_and_leadingCoeff_charZero (f := q) (by omega)
  obtain ⟨hdq'', hlq''⟩ :=
    deriv_natDegree_and_leadingCoeff_charZero (f := q.derivative) (by rw [hdq']; omega)
  have hq'_ne : q.derivative ≠ 0 := by intro h0; rw [h0] at hdq'; simp at hdq'; omega
  have hq''_ne : q.derivative.derivative ≠ 0 := by
    rw [← Polynomial.leadingCoeff_ne_zero, hlq'']
    exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hq'_ne)
      (Nat.cast_ne_zero.mpr (by rw [hdq']; omega))
  have hwr : (Polynomial.X : Polynomial K).derivative * q.derivative.derivative ≠
      q.derivative * (Polynomial.X : Polynomial K).derivative.derivative := by
    simpa [Polynomial.derivative_X, Polynomial.derivative_one] using hq''_ne
  have hW_eq : (Polynomial.X : Polynomial K).derivative * q.derivative.derivative -
      q.derivative * (Polynomial.X : Polynomial K).derivative.derivative =
      q.derivative.derivative := by
    simp [Polynomial.derivative_X, Polynomial.derivative_one]
  have himm : IsRelPrime (Polynomial.X : Polynomial K).derivative q.derivative := by
    rw [Polynomial.derivative_X]; exact isRelPrime_one_left
  have hsfW : Squarefree ((Polynomial.X : Polynomial K).derivative * q.derivative.derivative -
      q.derivative * (Polynomial.X : Polynomial K).derivative.derivative) := by
    rw [hW_eq]; exact hsf_q''
  refine not_isPlanarKellerPair_of_arbitrary_twoSided_cremona_immersed_squarefree_wronskian
    hwr hpar hu himm hsfW ?_ φ Ψ hM hκ hprim hG_geom hJ_dvd hΨ0 hΨ1 hF₁ hF₂
  rw [hW_eq, hdq'', hdq']
  omega

end

end TruthMines.PlanarJacobianCremona
