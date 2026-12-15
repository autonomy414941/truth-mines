import TruthMines.PlanarJacobianCremona.AllDepthZeroNumJacCuspExclusion

/-!
# General-Curve All-Depth Zero-`numJac` and Zero-`M` Two-Sided Cremona Exclusions

This module establishes universal all-depth divisibility laws for **arbitrary non-collinear
polynomial curves `(p(w), q(w))`** over any characteristic-zero field `L` (`[Field L] [CharZero L]`,
without `AlgebraicClosure`), eliminating both `numJac M R₁ R₂` and (for curves with two contact /
inflection points) the denominator `M` entirely.

## Main Results

1. **Universal Infinity Pole Law (`q_w_pow_deg_p_dvd_M_aeval`)**:
   For any non-collinear polynomial curve `(p(w), q(w))` with `1 ≤ p.natDegree < q.natDegree` and
   any arbitrary-depth `(φ, Ψ) ∈ Cr₂(L) × Cr₂(L)` with reduced inverse `(R₁/M, R₂/M)` (`M ≠ 0`),
   writing `w = p_w / q_w` in lowest terms in `L[x, y]`, any planar Keller pair `F = Ψ ∘ T ∘ φ`
   unconditionally satisfies `q_w ^ p.natDegree ∣ M(F₁, F₂)`.
2. **Universal Finite Contact-Order Law (`sub_C_mul_pow_contact_dvd_tangentLine_aeval`)**:
   For any point `c ∈ L` and tangent line `L_c(Y₁, Y₂) = α (Y₂ - q(c)) - β (Y₁ - p(c))` (`α ≠ 0`)
   where `p(w) - p(c)` vanishes to exact order `m_p ≥ 1` and `L_c(p(w), q(w))` vanishes to order
   `m_q > m_p` at `w = c`, any planar Keller pair `F = Ψ ∘ T ∘ φ` unconditionally satisfies
   `(p_w - C c * q_w) ^ (m_q - m_p) ∣ L_c(R₁, R₂, M)(F₁, F₂)`.
3. **Infinity + One-Point All-Depth Zero-`numJac` Exclusion
   (`not_isPlanarKellerPair_of_arbitrary_twoSided_cremona_generalCurve_infinity_and_point`)**:
   Excludes all `(φ, Ψ) ∈ Cr₂(L) × Cr₂(L)` with no irreducible `P ^ p.natDegree ∣ M` and no
   irreducible `P ^ (m_q - m_p) ∣ L_c(R₁, R₂, M)`. Yields the sharp cusp corollary
   `not_isPlanarKellerPair_of_arbitrary_twoSided_cremona_cusp_sharp` (`¬ P ^ a ∣ M`, `¬ P ^ (b - a) ∣ R₂`,
   dropping both `Nat.Coprime a b` and the `min a (b - a + 1)` bottleneck).
4. **Two-Point All-Depth Zero-`M`, Zero-`numJac` Exclusion
   (`not_isPlanarKellerPair_of_arbitrary_twoSided_cremona_generalCurve_twoPoints`)**:
   For any curve `(p(w), q(w))` with two distinct points `c₁ ≠ c₂` of contact excesses `k₁, k₂ ≥ 1`
   (e.g., two inflection points with `k₁, k₂ ≥ 2`), excludes every `(φ, Ψ) ∈ Cr₂(L) × Cr₂(L)`
   satisfying `¬ P ^ k₁ ∣ L_{c₁}` and `¬ P ^ k₂ ∣ L_{c₂}` — with **zero hypotheses on `M`**
   (arbitrarily high pole multiplicity allowed) and **zero hypotheses on `numJac M R₁ R₂`**.
5. **Concrete Arbitrary-Pole-Order Separation Witness (`quinticTwoInflectionCurve` &
   `arbitraryPoleOrderShearCremona k`)**:
   For the generic degree-`5` curve `(w, 3 w^5 - 10 w^3)` (strictly beyond Orevkov `d = 3` and
   Domrina `d = 4`) and the multi-stage Cremona family `Ψ_k⁻¹(u₁, u₂) = (u₁ + u₂², (u₂ + 1)/(u₁ + u₂²)^k)`
   with `M = (u₁ + u₂²)^k`, `M ∣ R₁`, and `(u₁ + u₂²)^(2k) ∣ numJac`, proves unconditional
   exclusion against 100% of `φ ∈ Cr₂(L)` for every `k ≥ 1`.
-/

noncomputable section

namespace TruthMines.PlanarJacobianCremona

open MvPolynomial Polynomial TruthMines.JacobianConjecture

/-! ### Section 1: Homogenization `homEval` and Keller Unramifiedness Reduction -/

/-- Degree-`D` homogenization of a univariate polynomial `A ∈ L[t]` evaluated at `(p, q)`. -/
def homEval {L : Type*} [CommRing L] (A : Polynomial L) (D : ℕ)
    (p q : MvPolynomial (Fin 2) L) : MvPolynomial (Fin 2) L :=
  ∑ i ∈ Finset.range (D + 1), MvPolynomial.C (A.coeff i) * p ^ i * q ^ (D - i)

lemma algebraMap_homEval_div {L : Type*} [Field L]
    (A : Polynomial L) (D : ℕ) (hD : A.natDegree ≤ D)
    {p q : MvPolynomial (Fin 2) L} (hq : q ≠ 0) :
    let am := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
    am (homEval A D p q) / am (q ^ D) = Polynomial.aeval (am p / am q) A := by
  intro am
  have hinj : Function.Injective am := IsFractionRing.injective _ _
  have hq_ne : am q ≠ 0 := fun h0 => hq (hinj (h0.trans (map_zero am).symm))
  have hamC : ∀ c : L, am (MvPolynomial.C c) = algebraMap L _ c :=
    fun c => (IsScalarTower.algebraMap_apply L (MvPolynomial (Fin 2) L)
      (FractionRing (MvPolynomial (Fin 2) L)) c).symm
  rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hD)]
  dsimp only [homEval]
  rw [map_sum, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have hiD : i ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [← div_eq_mul_inv]
  simp only [map_mul, map_pow, hamC, Algebra.smul_def]
  have hsplit : am q ^ D = am q ^ i * am q ^ (D - i) := by
    rw [← pow_add, Nat.add_sub_of_le hiD]
  rw [hsplit, div_pow, mul_div_mul_right _ _ (pow_ne_zero (D - i) hq_ne)]
  ring

lemma homEval_add_right {L : Type*} [CommRing L]
    (A : Polynomial L) {D₁ D₂ : ℕ} (hdeg : A.natDegree ≤ D₁) (hD : D₁ ≤ D₂)
    (p q : MvPolynomial (Fin 2) L) :
    homEval A D₂ p q = q ^ (D₂ - D₁) * homEval A D₁ p q := by
  dsimp only [homEval]
  rw [Finset.mul_sum]
  symm
  rw [← Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hD 1))]
  · apply Finset.sum_congr rfl
    intro i hi
    have hi1 : i ≤ D₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hexp : D₂ - i = (D₂ - D₁) + (D₁ - i) := by omega
    rw [hexp, pow_add]; ring
  · intro i hi hni
    have hgt : D₁ < i := by
      rw [Finset.mem_range] at hi hni; omega
    have hc : A.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hgt)
    simp [hc]

lemma pow_dvd_homEval_of_X_pow_dvd {L : Type*} [CommRing L]
    (B : Polynomial L) (k D : ℕ) (p q : MvPolynomial (Fin 2) L) :
    p ^ k ∣ homEval (Polynomial.X ^ k * B) D p q := by
  dsimp only [homEval]
  apply Finset.dvd_sum
  intro i _
  by_cases hik : i < k
  · have hc : (Polynomial.X ^ k * B).coeff i = 0 := by
      rw [Polynomial.coeff_X_pow_mul']
      simp [hik]
    simp [hc]
  · have hki : k ≤ i := Nat.le_of_not_lt hik
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow p hki) _) _

lemma isRelPrime_homEval_q {L : Type*} [Field L]
    (A : Polynomial L) (D : ℕ) (hA : A.coeff D ≠ 0)
    {p q : MvPolynomial (Fin 2) L} (hrel : IsRelPrime p q) :
    IsRelPrime (homEval A D p q) q := by
  have hsplit : homEval A D p q =
      MvPolynomial.C (A.coeff D) * p ^ D +
        ∑ i ∈ Finset.range D, MvPolynomial.C (A.coeff i) * p ^ i * q ^ (D - i) := by
    dsimp only [homEval]
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, add_comm]
  have hq_rest : q ∣ ∑ i ∈ Finset.range D, MvPolynomial.C (A.coeff i) * p ^ i * q ^ (D - i) := by
    apply Finset.dvd_sum
    intro i hi
    have hiD : i < D := Finset.mem_range.mp hi
    exact dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) _
  intro d hdH hdq
  have hd_lead : d ∣ MvPolynomial.C (A.coeff D) * p ^ D := by
    have h1 : MvPolynomial.C (A.coeff D) * p ^ D =
        homEval A D p q - ∑ i ∈ Finset.range D, MvPolynomial.C (A.coeff i) * p ^ i * q ^ (D - i) := by
      rw [hsplit]; ring
    rw [h1]
    exact dvd_sub hdH (dvd_trans hdq hq_rest)
  have hd_p : d ∣ p ^ D := by
    have hinv : p ^ D = MvPolynomial.C (A.coeff D)⁻¹ * (MvPolynomial.C (A.coeff D) * p ^ D) := by
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hA, map_one, one_mul]
    rw [hinv]
    exact dvd_mul_of_dvd_right hd_lead _
  exact (hrel.pow_left (m := D)) hd_p hdq

lemma isRelPrime_homEval_p {L : Type*} [Field L]
    (A : Polynomial L) (D : ℕ) (hA : A.coeff 0 ≠ 0)
    {p q : MvPolynomial (Fin 2) L} (hrel : IsRelPrime p q) :
    IsRelPrime (homEval A D p q) p := by
  have hsplit : homEval A D p q =
      MvPolynomial.C (A.coeff 0) * q ^ D +
        ∑ i ∈ Finset.range D, MvPolynomial.C (A.coeff (i + 1)) * p ^ (i + 1) * q ^ (D - (i + 1)) := by
    dsimp only [homEval]
    rw [Finset.sum_range_succ']
    simp only [pow_zero, mul_one, Nat.sub_zero, add_comm]
  have hp_rest : p ∣ ∑ i ∈ Finset.range D,
      MvPolynomial.C (A.coeff (i + 1)) * p ^ (i + 1) * q ^ (D - (i + 1)) := by
    apply Finset.dvd_sum
    intro i _
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self p (Nat.succ_ne_zero i)) _) _
  intro d hdH hdp
  have hd_lead : d ∣ MvPolynomial.C (A.coeff 0) * q ^ D := by
    have h1 : MvPolynomial.C (A.coeff 0) * q ^ D =
        homEval A D p q -
          ∑ i ∈ Finset.range D, MvPolynomial.C (A.coeff (i + 1)) * p ^ (i + 1) * q ^ (D - (i + 1)) := by
      rw [hsplit]; ring
    rw [h1]
    exact dvd_sub hdH (dvd_trans hdp hp_rest)
  have hd_q : d ∣ q ^ D := by
    have hinv : q ^ D = MvPolynomial.C (A.coeff 0)⁻¹ * (MvPolynomial.C (A.coeff 0) * q ^ D) := by
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hA, map_one, one_mul]
    rw [hinv]
    exact dvd_mul_of_dvd_right hd_lead _
  exact (hrel.symm.pow_left (m := D)) hd_q hdp

/-- If `π` is irreducible and divides `Q(F₁, F₂)` for a nonzero `Q`, then `π ∣ P(F₁, F₂)` for
some irreducible factor `P ∣ Q`. -/
private lemma exists_irreducible_dvd_of_irreducible_dvd_aeval {L : Type*} [Field L]
    {F₁ F₂ Q π : MvPolynomial (Fin 2) L} (hQ : Q ≠ 0) (hπ : Irreducible π)
    (hdvd : π ∣ MvPolynomial.aeval ![F₁, F₂] Q) :
    ∃ P : MvPolynomial (Fin 2) L, Irreducible P ∧ P ∣ Q ∧ π ∣ MvPolynomial.aeval ![F₁, F₂] P := by
  induction hd : Q.totalDegree using Nat.strong_induction_on generalizing Q with
  | h d ih =>
    by_cases hQu : IsUnit Q
    · exfalso
      exact hπ.not_isUnit (isUnit_of_dvd_unit hdvd (hQu.map (MvPolynomial.aeval ![F₁, F₂]).toRingHom))
    · obtain ⟨P, hP_irr, hP_Q⟩ := WfDvdMonoid.exists_irreducible_factor hQu hQ
      obtain ⟨Q', rfl⟩ := hP_Q
      have hQ'_ne : Q' ≠ 0 := right_ne_zero_of_mul hQ
      rw [map_mul] at hdvd
      have hπ_prime : Prime π := UniqueFactorizationMonoid.irreducible_iff_prime.mp hπ
      rcases hπ_prime.dvd_or_dvd hdvd with hπP | hπQ'
      · exact ⟨P, hP_irr, dvd_mul_right P Q', hπP⟩
      · have hdegP : 0 < P.totalDegree := by
          by_contra h0
          have hdeg0 : P.totalDegree = 0 := by omega
          rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hdeg0
          have hc : P.coeff 0 ≠ 0 := fun hc0 => hP_irr.ne_zero (by rw [hdeg0, hc0, map_zero])
          exact hP_irr.not_isUnit (by rw [hdeg0]; exact (Ne.isUnit hc).map MvPolynomial.C)
        have hlt : Q'.totalDegree < d := by
          have htd := MvPolynomial.totalDegree_mul_of_isDomain hP_irr.ne_zero hQ'_ne
          omega
        obtain ⟨P₀, hP₀_irr, hP₀_Q', hπP₀⟩ := ih Q'.totalDegree hlt hQ'_ne hπQ' rfl
        exact ⟨P₀, hP₀_irr, dvd_mul_of_dvd_right hP₀_Q' P, hπP₀⟩

/-- Keller unramifiedness reduction: if `d ^ k ∣ Q(F₁, F₂)` (`k ≥ 1`) for a planar Keller pair
`(F₁, F₂)` and no irreducible `P ∈ L[u₁, u₂]` satisfies `P ^ k ∣ Q`, then `d` is a unit. -/
lemma isUnit_of_pow_dvd_aeval_of_no_pow_dvd {L : Type*} [Field L] [CharZero L]
    {F₁ F₂ Q d : MvPolynomial (Fin 2) L} {k : ℕ} (hk : 1 ≤ k)
    (hK : IsPlanarKellerPair F₁ F₂)
    (hno : ∀ P : MvPolynomial (Fin 2) L, Irreducible P → ¬ (P ^ k ∣ Q))
    (hdvd : d ^ k ∣ MvPolynomial.aeval ![F₁, F₂] Q) :
    IsUnit d := by
  have hQ_ne : Q ≠ 0 := by
    intro h0
    have hX : Irreducible (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) L) := by
      have hX_ne : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) L) ≠ 0 :=
        MvPolynomial.X_ne_zero 0
      have hX_deg : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) L).totalDegree = 1 :=
        MvPolynomial.totalDegree_X 0
      refine ⟨?_, fun A B hAB => ?_⟩
      · intro hU
        obtain ⟨e, he⟩ := isUnit_iff_exists_inv.mp hU
        have he_ne : e ≠ 0 := by intro h; rw [h, mul_zero] at he; exact zero_ne_one he
        have htd := MvPolynomial.totalDegree_mul_of_isDomain hX_ne he_ne
        rw [he, MvPolynomial.totalDegree_one, hX_deg] at htd; omega
      · have hA_ne : A ≠ 0 := left_ne_zero_of_mul (hAB ▸ hX_ne)
        have hB_ne : B ≠ 0 := right_ne_zero_of_mul (hAB ▸ hX_ne)
        have htd := MvPolynomial.totalDegree_mul_of_isDomain hA_ne hB_ne
        rw [← hAB, hX_deg] at htd
        rcases (by omega : A.totalDegree = 0 ∨ B.totalDegree = 0) with hA0 | hB0
        · left
          rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hA0
          have hc : A.coeff 0 ≠ 0 := fun hc0 => hA_ne (by rw [hA0, hc0, map_zero])
          rw [hA0]; exact (Ne.isUnit hc).map MvPolynomial.C
        · right
          rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hB0
          have hc : B.coeff 0 ≠ 0 := fun hc0 => hB_ne (by rw [hB0, hc0, map_zero])
          rw [hB0]; exact (Ne.isUnit hc).map MvPolynomial.C
    exact hno (MvPolynomial.X 0) hX (by rw [h0]; exact dvd_zero _)
  have hQF_ne : MvPolynomial.aeval ![F₁, F₂] Q ≠ 0 := fun h0 =>
    hQ_ne (aeval_injective_of_isPlanarKellerPair hK (h0.trans (map_zero _).symm))
  by_contra hnu
  have hd_ne : d ≠ 0 := by
    intro h0; subst h0
    rw [zero_pow (by omega), zero_dvd_iff] at hdvd
    exact hQF_ne hdvd
  obtain ⟨π, hπ_irr, hπ_d⟩ := WfDvdMonoid.exists_irreducible_factor hnu hd_ne
  have hπk_QF : π ^ k ∣ MvPolynomial.aeval ![F₁, F₂] Q := dvd_trans (pow_dvd_pow_of_dvd hπ_d k) hdvd
  have hπ_QF : π ∣ MvPolynomial.aeval ![F₁, F₂] Q := dvd_trans (dvd_pow_self π (by omega)) hπk_QF
  obtain ⟨P, hP_irr, _, hπP⟩ := exists_irreducible_dvd_of_irreducible_dvd_aeval hQ_ne hπ_irr hπ_QF
  have hPk_Q : P ^ k ∣ Q :=
    (pow_dvd_aeval_iff_pow_dvd_of_irreducible_of_isPlanarKellerPair hK hP_irr hπ_irr hπP Q k).mp hπk_QF
  exact hno P hP_irr hPk_Q

/-- Squarefree specialization of `isUnit_of_pow_dvd_aeval_of_no_pow_dvd` for `k ≥ 2`. -/
lemma isUnit_of_pow_dvd_aeval_of_squarefree {L : Type*} [Field L] [CharZero L]
    {F₁ F₂ Q d : MvPolynomial (Fin 2) L} {k : ℕ} (hk : 2 ≤ k)
    (hK : IsPlanarKellerPair F₁ F₂) (hsf : Squarefree Q)
    (hdvd : d ^ k ∣ MvPolynomial.aeval ![F₁, F₂] Q) :
    IsUnit d := by
  refine isUnit_of_pow_dvd_aeval_of_no_pow_dvd (by omega) hK ?_ hdvd
  intro P hP hPk
  have hP2 : P * P ∣ Q := dvd_trans (by rw [← sq]; exact pow_dvd_pow P hk) hPk
  exact hP.not_isUnit (hsf P hP2)

/-- Any unit in `MvPolynomial (Fin 2) L` is a nonzero constant `MvPolynomial.C u`. -/
private lemma eq_C_of_isUnit_mvPoly {L : Type*} [Field L]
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

/-- `w = φ (am (X 1))` is never a constant in `L`. -/
private lemma w_not_eq_algebraMap {L : Type*} [Field L]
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

/-- Eliminating `γ` from a general tangent sweep `(p(w) + γ u(w), q(w) + γ v(w))` with
`p' v = q' u`. -/
lemma tangentSweep_eliminant {L : Type*} [Field L]
    {p q u v : Polynomial L} (hpar : p.derivative * v = q.derivative * u)
    {F : Type*} [CommRing F] [Algebra L F] (γ w : F) :
    let T₁ := Polynomial.aeval w p + γ * Polynomial.aeval w u
    let T₂ := Polynomial.aeval w q + γ * Polynomial.aeval w v
    Polynomial.aeval w (q.derivative * p - p.derivative * q) =
      Polynomial.aeval w q.derivative * T₁ - Polynomial.aeval w p.derivative * T₂ := by
  intro T₁ T₂
  have hparw : Polynomial.aeval w p.derivative * Polynomial.aeval w v =
      Polynomial.aeval w q.derivative * Polynomial.aeval w u := by
    have h := congrArg (Polynomial.aeval w) hpar
    simpa only [map_mul] using h
  dsimp only [T₁, T₂]
  simp only [map_sub, map_mul]
  linear_combination γ * hparw

/-! ### Section 2: Universal Infinity Pole Law and Finite Contact-Order Law -/

private lemma aeval_w_of_sweep {L : Type*} [Field L]
    (φ : FractionRing (MvPolynomial (Fin 2) L) ≃ₐ[L] FractionRing (MvPolynomial (Fin 2) L))
    (A : Polynomial L) :
    let am := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
    φ (am (Polynomial.aeval (MvPolynomial.X (1 : Fin 2)) A)) =
      Polynomial.aeval (φ (am (MvPolynomial.X 1))) A := by
  intro am
  let f : MvPolynomial (Fin 2) L →ₐ[L] FractionRing (MvPolynomial (Fin 2) L) :=
    φ.toAlgHom.comp (IsScalarTower.toAlgHom L (MvPolynomial (Fin 2) L)
      (FractionRing (MvPolynomial (Fin 2) L)))
  exact (Polynomial.aeval_algHom_apply f (MvPolynomial.X 1) A).symm

private lemma cremona_pullback_eq_div {L : Type*} [Field L] [CharZero L]
    {p q u v : Polynomial L}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0)
    (φ Ψ : FractionRing (MvPolynomial (Fin 2) L) ≃ₐ[L] FractionRing (MvPolynomial (Fin 2) L))
    {R₁ R₂ M F₁ F₂ : MvPolynomial (Fin 2) L}
    (hΨ0 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (MvPolynomial.X 0)) =
      algebraMap _ _ R₁ / algebraMap _ _ M)
    (hΨ1 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (MvPolynomial.X 1)) =
      algebraMap _ _ R₂ / algebraMap _ _ M)
    (hF₁ : φ (sweepFieldEmbedding hwr hpar hu (Ψ (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (MvPolynomial.X 0)))) =
      algebraMap _ _ F₁)
    (hF₂ : φ (sweepFieldEmbedding hwr hpar hu (Ψ (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (MvPolynomial.X 1)))) =
      algebraMap _ _ F₂) :
    let am := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
    let w := φ (am (MvPolynomial.X 1))
    let γ := φ (am (MvPolynomial.X 0))
    Polynomial.aeval w p + γ * Polynomial.aeval w u =
      am (MvPolynomial.aeval ![F₁, F₂] R₁) / am (MvPolynomial.aeval ![F₁, F₂] M) ∧
    Polynomial.aeval w q + γ * Polynomial.aeval w v =
      am (MvPolynomial.aeval ![F₁, F₂] R₂) / am (MvPolynomial.aeval ![F₁, F₂] M) := by
  intro am w γ
  set emb := sweepFieldEmbedding hwr hpar hu
  have haeval : ∀ Q : MvPolynomial (Fin 2) L,
      φ (emb (Ψ (am Q))) = am (MvPolynomial.aeval ![F₁, F₂] Q) := by
    intro Q
    have hcomp : ((φ.toAlgHom.comp emb).comp Ψ.toAlgHom).comp
        (IsScalarTower.toAlgHom L (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))) =
        (IsScalarTower.toAlgHom L (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))).comp
          (MvPolynomial.aeval ![F₁, F₂]) := by
      apply MvPolynomial.algHom_ext
      intro i; fin_cases i
      · simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', MvPolynomial.aeval_X]
        exact hF₁
      · simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', MvPolynomial.aeval_X]
        exact hF₂
    exact AlgHom.congr_fun hcomp Q
  have hT₁_eq : φ (emb (am (MvPolynomial.X 0))) = Polynomial.aeval w p + γ * Polynomial.aeval w u := by
    rw [sweepFieldEmbedding_algebraMap]
    simp only [MvPolynomial.aeval_X, Matrix.cons_val_zero, sweepT₁, map_add, map_mul]
    rw [aeval_w_of_sweep, aeval_w_of_sweep]
  have hT₂_eq : φ (emb (am (MvPolynomial.X 1))) = Polynomial.aeval w q + γ * Polynomial.aeval w v := by
    rw [sweepFieldEmbedding_algebraMap]
    simp only [MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero, sweepT₂, map_add, map_mul]
    rw [aeval_w_of_sweep, aeval_w_of_sweep]
  constructor
  · have h1 := congrArg (fun z => φ (emb (Ψ z))) hΨ0
    simp only [AlgEquiv.apply_symm_apply, map_div₀] at h1
    change φ (emb (am (MvPolynomial.X 0))) = φ (emb (Ψ (am R₁))) / φ (emb (Ψ (am M))) at h1
    rw [haeval R₁, haeval M] at h1
    exact hT₁_eq.symm.trans h1
  · have h2 := congrArg (fun z => φ (emb (Ψ z))) hΨ1
    simp only [AlgEquiv.apply_symm_apply, map_div₀] at h2
    change φ (emb (am (MvPolynomial.X 1))) = φ (emb (Ψ (am R₂))) / φ (emb (Ψ (am M))) at h2
    rw [haeval R₂, haeval M] at h2
    exact hT₂_eq.symm.trans h2

/-- **Universal Infinity Pole Law**: for any non-collinear polynomial curve `(p(w), q(w))` with
`1 ≤ p.natDegree < q.natDegree`, any arbitrary-depth `(φ, Ψ) ∈ Cr₂(L) × Cr₂(L)` with inverse
`(R₁/M, R₂/M)` (`M ≠ 0`), and any lowest-terms representation `w = p_w / q_w` in `L[x, y]`,
a planar Keller pair `F = Ψ ∘ T ∘ φ` unconditionally satisfies `q_w ^ p.natDegree ∣ M(F₁, F₂)`. -/
theorem q_w_pow_deg_p_dvd_M_aeval {L : Type*} [Field L] [CharZero L]
    {p q u v : Polynomial L}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0)
    (hp_pos : 1 ≤ p.natDegree) (hpq : p.natDegree < q.natDegree)
    (φ Ψ : FractionRing (MvPolynomial (Fin 2) L) ≃ₐ[L] FractionRing (MvPolynomial (Fin 2) L))
    {R₁ R₂ M F₁ F₂ p_w q_w : MvPolynomial (Fin 2) L}
    (hM : M ≠ 0)
    (hΨ0 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (MvPolynomial.X 0)) =
      algebraMap _ _ R₁ / algebraMap _ _ M)
    (hΨ1 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (MvPolynomial.X 1)) =
      algebraMap _ _ R₂ / algebraMap _ _ M)
    (hF₁ : φ (sweepFieldEmbedding hwr hpar hu (Ψ (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (MvPolynomial.X 0)))) =
      algebraMap _ _ F₁)
    (hF₂ : φ (sweepFieldEmbedding hwr hpar hu (Ψ (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (MvPolynomial.X 1)))) =
      algebraMap _ _ F₂)
    (hK : IsPlanarKellerPair F₁ F₂)
    (hq_w : q_w ≠ 0) (hrel : IsRelPrime p_w q_w)
    (hw_eq : φ (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (MvPolynomial.X 1)) =
      algebraMap _ _ p_w / algebraMap _ _ q_w) :
    q_w ^ p.natDegree ∣ MvPolynomial.aeval ![F₁, F₂] M := by
  set am := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
  have hinj : Function.Injective am := IsFractionRing.injective _ _
  have hMF_ne : MvPolynomial.aeval ![F₁, F₂] M ≠ 0 := fun h0 =>
    hM (aeval_injective_of_isPlanarKellerPair hK (h0.trans (map_zero _).symm))
  have hMF_am_ne : am (MvPolynomial.aeval ![F₁, F₂] M) ≠ 0 :=
    fun h0 => hMF_ne (hinj (h0.trans (map_zero am).symm))
  have hq_am_ne : am q_w ≠ 0 := fun h0 => hq_w (hinj (h0.trans (map_zero am).symm))
  obtain ⟨hT₁_rat, hT₂_rat⟩ := cremona_pullback_eq_div hwr hpar hu φ Ψ hΨ0 hΨ1 hF₁ hF₂
  set H : Polynomial L := q.derivative * p - p.derivative * q
  set D : ℕ := p.natDegree + q.natDegree - 1
  have hp_ne : p ≠ 0 := by intro h0; simp [h0] at hp_pos
  have hq_ne : q ≠ 0 := by intro h0; simp [h0] at hpq
  have hq'_deg : q.derivative.natDegree = q.natDegree - 1 := by
    have hq'_le : q.derivative.natDegree ≤ q.natDegree - 1 := Polynomial.natDegree_derivative_le q
    have hq'_ge : q.natDegree - 1 ≤ q.derivative.natDegree := by
      apply Polynomial.le_natDegree_of_ne_zero
      rw [Polynomial.coeff_derivative, ← Nat.cast_add_one, Nat.sub_add_cancel (by omega)]
      exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hq_ne)
        (Nat.cast_ne_zero.mpr (by omega))
    omega
  have hp'_deg : p.derivative.natDegree = p.natDegree - 1 := by
    have hp'_le : p.derivative.natDegree ≤ p.natDegree - 1 := Polynomial.natDegree_derivative_le p
    have hp'_ge : p.natDegree - 1 ≤ p.derivative.natDegree := by
      apply Polynomial.le_natDegree_of_ne_zero
      rw [Polynomial.coeff_derivative, ← Nat.cast_add_one, Nat.sub_add_cancel (by omega)]
      exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp_ne)
        (Nat.cast_ne_zero.mpr (by omega))
    omega
  have hq'_ne : q.derivative ≠ 0 := by
    intro h0
    have hc : q.derivative.coeff (q.natDegree - 1) = 0 := by rw [h0, Polynomial.coeff_zero]
    rw [Polynomial.coeff_derivative, ← Nat.cast_add_one, Nat.sub_add_cancel (by omega)] at hc
    exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hq_ne)
      (Nat.cast_ne_zero.mpr (by omega)) hc
  have hp'_ne : p.derivative ≠ 0 := by
    intro h0
    have hc : p.derivative.coeff (p.natDegree - 1) = 0 := by rw [h0, Polynomial.coeff_zero]
    rw [Polynomial.coeff_derivative, ← Nat.cast_add_one, Nat.sub_add_cancel (by omega)] at hc
    exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp_ne)
      (Nat.cast_ne_zero.mpr (by omega)) hc
  have hH_le : H.natDegree ≤ D := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
    · refine le_trans (Polynomial.natDegree_mul_le) ?_; rw [hq'_deg]; omega
    · refine le_trans (Polynomial.natDegree_mul_le) ?_; rw [hp'_deg]; omega
  have hH_coeff : H.coeff D ≠ 0 := by
    have h1 : (q.derivative * p).coeff D =
        (q.natDegree : L) * q.leadingCoeff * p.leadingCoeff := by
      have hD_eq : D = (q.derivative * p).natDegree := by
        rw [Polynomial.natDegree_mul hq'_ne hp_ne, hq'_deg]; omega
      rw [hD_eq, ← Polynomial.leadingCoeff, Polynomial.leadingCoeff_mul,
        Polynomial.leadingCoeff, hq'_deg, Polynomial.coeff_derivative,
        ← Nat.cast_add_one, Nat.sub_add_cancel (by omega)]
      change (q.leadingCoeff * (q.natDegree : L)) * p.leadingCoeff = _
      ring
    have h2 : (p.derivative * q).coeff D =
        (p.natDegree : L) * p.leadingCoeff * q.leadingCoeff := by
      have hD_eq : D = (p.derivative * q).natDegree := by
        rw [Polynomial.natDegree_mul hp'_ne hq_ne, hp'_deg]; omega
      rw [hD_eq, ← Polynomial.leadingCoeff, Polynomial.leadingCoeff_mul,
        Polynomial.leadingCoeff, hp'_deg, Polynomial.coeff_derivative,
        ← Nat.cast_add_one, Nat.sub_add_cancel (by omega)]
      change (p.leadingCoeff * (p.natDegree : L)) * q.leadingCoeff = _
      ring
    dsimp only [H]
    rw [Polynomial.coeff_sub, h1, h2]
    have hfac : (q.natDegree : L) * q.leadingCoeff * p.leadingCoeff -
        (p.natDegree : L) * p.leadingCoeff * q.leadingCoeff =
        ((q.natDegree : L) - (p.natDegree : L)) * p.leadingCoeff * q.leadingCoeff := by ring
    rw [hfac]
    have hdiff : (q.natDegree : L) - (p.natDegree : L) ≠ 0 := by
      intro h0
      have heq : (q.natDegree : L) = (p.natDegree : L) := sub_eq_zero.mp h0
      have hnat : q.natDegree = p.natDegree := Nat.cast_injective heq
      omega
    exact mul_ne_zero (mul_ne_zero hdiff (Polynomial.leadingCoeff_ne_zero.mpr hp_ne))
      (Polynomial.leadingCoeff_ne_zero.mpr hq_ne)
  have helim := tangentSweep_eliminant hpar (φ (am (MvPolynomial.X 0))) (φ (am (MvPolynomial.X 1)))
  rw [hT₁_rat, hT₂_rat, hw_eq] at helim
  have hH_eval := algebraMap_homEval_div H D hH_le hq_w (p := p_w)
  have hq'_eval := algebraMap_homEval_div q.derivative D (by rw [hq'_deg]; omega) hq_w (p := p_w)
  have hp'_eval := algebraMap_homEval_div p.derivative D (by rw [hp'_deg]; omega) hq_w (p := p_w)
  change am (homEval H D p_w q_w) / am (q_w ^ D) = _ at hH_eval
  change am (homEval q.derivative D p_w q_w) / am (q_w ^ D) = _ at hq'_eval
  change am (homEval p.derivative D p_w q_w) / am (q_w ^ D) = _ at hp'_eval
  rw [← hH_eval, ← hq'_eval, ← hp'_eval] at helim
  have hqD_ne : am (q_w ^ D) ≠ 0 := by rw [map_pow]; exact pow_ne_zero D hq_am_ne
  have hpoly_am : am (MvPolynomial.aeval ![F₁, F₂] M * homEval H D p_w q_w) =
      am (homEval q.derivative D p_w q_w * MvPolynomial.aeval ![F₁, F₂] R₁ -
        homEval p.derivative D p_w q_w * MvPolynomial.aeval ![F₁, F₂] R₂) := by
    simp only [map_sub, map_mul]
    change am (homEval H D p_w q_w) / am (q_w ^ D) =
      am (homEval q.derivative D p_w q_w) / am (q_w ^ D) *
        (am (MvPolynomial.aeval ![F₁, F₂] R₁) / am (MvPolynomial.aeval ![F₁, F₂] M)) -
      am (homEval p.derivative D p_w q_w) / am (q_w ^ D) *
        (am (MvPolynomial.aeval ![F₁, F₂] R₂) / am (MvPolynomial.aeval ![F₁, F₂] M)) at helim
    field_simp [hqD_ne, hMF_am_ne] at helim
    linear_combination helim
  have hpoly : MvPolynomial.aeval ![F₁, F₂] M * homEval H D p_w q_w =
      homEval q.derivative D p_w q_w * MvPolynomial.aeval ![F₁, F₂] R₁ -
        homEval p.derivative D p_w q_w * MvPolynomial.aeval ![F₁, F₂] R₂ := hinj hpoly_am
  have hq_dvd_q' : q_w ^ p.natDegree ∣ homEval q.derivative D p_w q_w := by
    have hshift := homEval_add_right q.derivative (D₁ := q.natDegree - 1) (D₂ := D)
      (by omega) (by omega) p_w q_w
    have hexp : D - (q.natDegree - 1) = p.natDegree := by omega
    rw [hexp] at hshift
    rw [hshift]; exact dvd_mul_right _ _
  have hq_dvd_p' : q_w ^ p.natDegree ∣ homEval p.derivative D p_w q_w := by
    have hshift := homEval_add_right p.derivative (D₁ := p.natDegree - 1) (D₂ := D)
      (by omega) (by omega) p_w q_w
    have hexp : p.natDegree ≤ D - (p.natDegree - 1) := by omega
    rw [hshift]
    exact dvd_trans (pow_dvd_pow q_w hexp) (dvd_mul_right _ _)
  have hq_dvd_prod : q_w ^ p.natDegree ∣ MvPolynomial.aeval ![F₁, F₂] M * homEval H D p_w q_w := by
    rw [hpoly]
    exact dvd_sub (dvd_mul_of_dvd_left hq_dvd_q' _) (dvd_mul_of_dvd_left hq_dvd_p' _)
  have hrel_H : IsRelPrime (q_w ^ p.natDegree) (homEval H D p_w q_w) :=
    (isRelPrime_homEval_q H D hH_coeff hrel).symm.pow_left (m := p.natDegree)
  exact hrel_H.dvd_of_dvd_mul_right hq_dvd_prod

/-- **Universal Finite Contact-Order Law**: for any non-collinear polynomial curve `(p(w), q(w))`
over `[Field L] [CharZero L]`, any point `c ∈ L` and tangent line
`L_c(Y₁, Y₂) = α (Y₂ - q(c)) - β (Y₁ - p(c))` (`α ≠ 0`), if `(p - C (p.eval c)).comp (X + C c)`
has exact vanishing order `m_p ≥ 1` (`= X ^ m_p * P_tilde` with `P_tilde.coeff 0 ≠ 0`) and
`(C α * (q - C (q.eval c)) - C β * (p - C (p.eval c))).comp (X + C c)` vanishes to order
`m_q > m_p` (`= X ^ m_q * Q_tilde`), then for every arbitrary-depth `(φ, Ψ) ∈ Cr₂(L) × Cr₂(L)`
with inverse `(R₁/M, R₂/M)` (`M ≠ 0`) and every lowest-terms `w = p_w / q_w`, any planar Keller
pair `F = Ψ ∘ T ∘ φ` unconditionally satisfies
`(p_w - C c * q_w) ^ (m_q - m_p) ∣ (C α * (R₂ - C (q.eval c) * M) - C β * (R₁ - C (p.eval c) * M))(F₁, F₂)`. -/
theorem sub_C_mul_pow_contact_dvd_tangentLine_aeval {L : Type*} [Field L] [CharZero L]
    {p q u v : Polynomial L}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0)
    (c α β : L) (_hα : α ≠ 0) {m_p m_q : ℕ} (hmp : 1 ≤ m_p) (hmpq : m_p < m_q)
    {P_tilde Q_tilde : Polynomial L}
    (hP_fac : (p - Polynomial.C (p.eval c)).comp (Polynomial.X + Polynomial.C c) =
      Polynomial.X ^ m_p * P_tilde)
    (hP_nz : P_tilde.coeff 0 ≠ 0)
    (hQ_fac : (Polynomial.C α * (q - Polynomial.C (q.eval c)) -
      Polynomial.C β * (p - Polynomial.C (p.eval c))).comp (Polynomial.X + Polynomial.C c) =
      Polynomial.X ^ m_q * Q_tilde)
    (φ Ψ : FractionRing (MvPolynomial (Fin 2) L) ≃ₐ[L] FractionRing (MvPolynomial (Fin 2) L))
    {R₁ R₂ M F₁ F₂ p_w q_w : MvPolynomial (Fin 2) L}
    (hM : M ≠ 0)
    (hΨ0 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (MvPolynomial.X 0)) =
      algebraMap _ _ R₁ / algebraMap _ _ M)
    (hΨ1 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (MvPolynomial.X 1)) =
      algebraMap _ _ R₂ / algebraMap _ _ M)
    (hF₁ : φ (sweepFieldEmbedding hwr hpar hu (Ψ (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (MvPolynomial.X 0)))) =
      algebraMap _ _ F₁)
    (hF₂ : φ (sweepFieldEmbedding hwr hpar hu (Ψ (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (MvPolynomial.X 1)))) =
      algebraMap _ _ F₂)
    (hK : IsPlanarKellerPair F₁ F₂)
    (hq_w : q_w ≠ 0) (hrel : IsRelPrime p_w q_w)
    (hw_eq : φ (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (MvPolynomial.X 1)) =
      algebraMap _ _ p_w / algebraMap _ _ q_w) :
    (p_w - MvPolynomial.C c * q_w) ^ (m_q - m_p) ∣
      MvPolynomial.aeval ![F₁, F₂]
        (MvPolynomial.C α * (R₂ - MvPolynomial.C (q.eval c) * M) -
          MvPolynomial.C β * (R₁ - MvPolynomial.C (p.eval c) * M)) := by
  set am := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
  have hinj : Function.Injective am := IsFractionRing.injective _ _
  have hamC : ∀ r : L, am (MvPolynomial.C r) = algebraMap L _ r :=
    fun r => (IsScalarTower.algebraMap_apply L (MvPolynomial (Fin 2) L)
      (FractionRing (MvPolynomial (Fin 2) L)) r).symm
  have hMF_ne : MvPolynomial.aeval ![F₁, F₂] M ≠ 0 := fun h0 =>
    hM (aeval_injective_of_isPlanarKellerPair hK (h0.trans (map_zero _).symm))
  have hMF_am_ne : am (MvPolynomial.aeval ![F₁, F₂] M) ≠ 0 :=
    fun h0 => hMF_ne (hinj (h0.trans (map_zero am).symm))
  have hq_am_ne : am q_w ≠ 0 := fun h0 => hq_w (hinj (h0.trans (map_zero am).symm))
  obtain ⟨hT₁_rat, hT₂_rat⟩ := cremona_pullback_eq_div hwr hpar hu φ Ψ hΨ0 hΨ1 hF₁ hF₂
  set w := φ (am (MvPolynomial.X 1))
  set t := w - algebraMap L _ c
  have ht_ne : t ≠ 0 := fun h0 => w_not_eq_algebraMap φ c (sub_eq_zero.mp h0)
  set Δ : MvPolynomial (Fin 2) L := p_w - MvPolynomial.C c * q_w
  have ht_eq : t = am Δ / am q_w := by
    dsimp only [t, Δ]
    rw [hw_eq, map_sub, map_mul, hamC]
    field_simp [hq_am_ne]
  have hrel_Δ : IsRelPrime Δ q_w := by
    intro d hdΔ hdq
    have hdp : d ∣ p_w := by
      have heq : p_w = Δ + MvPolynomial.C c * q_w := by dsimp [Δ]; ring
      rw [heq]; exact dvd_add hdΔ (dvd_mul_of_dvd_right hdq _)
    exact hrel hdp hdq
  -- Affine-shifted polynomials `P_c` and `Q_c` in `t = w - c`.
  set P_c : Polynomial L := (p - Polynomial.C (p.eval c)).comp (Polynomial.X + Polynomial.C c)
  set Q_c : Polynomial L := (Polynomial.C α * (q - Polynomial.C (q.eval c)) -
    Polynomial.C β * (p - Polynomial.C (p.eval c))).comp (Polynomial.X + Polynomial.C c)
  -- Express derivatives of `P_c` and `Q_c` via `X ^ (m_p - 1)` and `X ^ (m_q - 1)`.
  set A₁ : Polynomial L := Polynomial.C (m_p : L) * P_tilde + Polynomial.X * P_tilde.derivative
  set A₂ : Polynomial L := Polynomial.C (m_q : L) * Q_tilde + Polynomial.X * Q_tilde.derivative
  set A₃ : Polynomial L := A₂ * P_tilde - A₁ * Q_tilde
  have hP'_fac : P_c.derivative = Polynomial.X ^ (m_p - 1) * A₁ := by
    rw [hP_fac, Polynomial.derivative_mul, Polynomial.derivative_X_pow]
    dsimp only [A₁]
    have hX : (Polynomial.X : Polynomial L) ^ m_p = Polynomial.X ^ (m_p - 1) * Polynomial.X := by
      rw [← pow_succ, Nat.sub_add_cancel hmp]
    rw [hX]; ring
  have hQ'_fac : Q_c.derivative = Polynomial.X ^ (m_q - 1) * A₂ := by
    rw [hQ_fac, Polynomial.derivative_mul, Polynomial.derivative_X_pow]
    dsimp only [A₂]
    have hX : (Polynomial.X : Polynomial L) ^ m_q = Polynomial.X ^ (m_q - 1) * Polynomial.X := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [hX]; ring
  have hH_fac : Q_c.derivative * P_c - P_c.derivative * Q_c =
      Polynomial.X ^ (m_p - 1) * (Polynomial.X ^ m_q * A₃) := by
    rw [hQ'_fac, hP'_fac, hP_fac, hQ_fac]
    dsimp only [A₃]
    have h1 : (Polynomial.X : Polynomial L) ^ (m_q - 1) * Polynomial.X ^ m_p =
        Polynomial.X ^ (m_p - 1) * Polynomial.X ^ m_q := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    calc
      Polynomial.X ^ (m_q - 1) * A₂ * (Polynomial.X ^ m_p * P_tilde) -
          Polynomial.X ^ (m_p - 1) * A₁ * (Polynomial.X ^ m_q * Q_tilde)
        = (Polynomial.X ^ (m_q - 1) * Polynomial.X ^ m_p) * (A₂ * P_tilde) -
            (Polynomial.X ^ (m_p - 1) * Polynomial.X ^ m_q) * (A₁ * Q_tilde) := by ring
      _ = Polynomial.X ^ (m_p - 1) * (Polynomial.X ^ m_q * (A₂ * P_tilde - A₁ * Q_tilde)) := by
            rw [h1]; ring
  have hA₁_nz : A₁.coeff 0 ≠ 0 := by
    dsimp only [A₁]
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul_zero, add_zero]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hP_nz
  -- Evaluate the affine-invariant eliminant at `t = w - c`.
  have hcomp_eval : ∀ g : Polynomial L,
      Polynomial.aeval t (g.comp (Polynomial.X + Polynomial.C c)) = Polynomial.aeval w g := by
    intro g
    rw [Polynomial.aeval_comp, map_add, Polynomial.aeval_X, Polynomial.aeval_C]
    dsimp only [t]; rw [sub_add_cancel]
  have hderiv_comp : ∀ g : Polynomial L,
      (g.comp (Polynomial.X + Polynomial.C c)).derivative =
        g.derivative.comp (Polynomial.X + Polynomial.C c) := by
    intro g
    rw [Polynomial.derivative_comp, Polynomial.derivative_add, Polynomial.derivative_X,
      Polynomial.derivative_C, add_zero, one_mul]
  have hPc_eval : Polynomial.aeval t P_c = Polynomial.aeval w p - algebraMap L _ (p.eval c) := by
    dsimp only [P_c]; rw [hcomp_eval, map_sub, Polynomial.aeval_C]
  have hQc_eval : Polynomial.aeval t Q_c =
      algebraMap L _ α * (Polynomial.aeval w q - algebraMap L _ (q.eval c)) -
        algebraMap L _ β * (Polynomial.aeval w p - algebraMap L _ (p.eval c)) := by
    dsimp only [Q_c]; rw [hcomp_eval]; simp only [map_sub, map_mul, Polynomial.aeval_C]
  have hPc'_eval : Polynomial.aeval t P_c.derivative = Polynomial.aeval w p.derivative := by
    dsimp only [P_c]
    rw [hderiv_comp, Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero, hcomp_eval]
  have hQc'_eval : Polynomial.aeval t Q_c.derivative =
      algebraMap L _ α * Polynomial.aeval w q.derivative -
        algebraMap L _ β * Polynomial.aeval w p.derivative := by
    dsimp only [Q_c]
    rw [hderiv_comp, Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_C,
      zero_mul, zero_add, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
      Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero,
      Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero, hcomp_eval]
    simp only [map_sub, map_mul, Polynomial.aeval_C]
  set R₁_c : MvPolynomial (Fin 2) L := R₁ - MvPolynomial.C (p.eval c) * M
  set R₂_c : MvPolynomial (Fin 2) L :=
    MvPolynomial.C α * (R₂ - MvPolynomial.C (q.eval c) * M) - MvPolynomial.C β * R₁_c
  set T₁_c := am (MvPolynomial.aeval ![F₁, F₂] R₁_c) / am (MvPolynomial.aeval ![F₁, F₂] M)
  set T₂_c := am (MvPolynomial.aeval ![F₁, F₂] R₂_c) / am (MvPolynomial.aeval ![F₁, F₂] M)
  have hamA : ∀ r : L, am (algebraMap L (MvPolynomial (Fin 2) L) r) = algebraMap L _ r :=
    fun r => (IsScalarTower.algebraMap_apply L (MvPolynomial (Fin 2) L)
      (FractionRing (MvPolynomial (Fin 2) L)) r).symm
  have hT₁c_eq : T₁_c = (Polynomial.aeval w p + φ (am (MvPolynomial.X 0)) * Polynomial.aeval w u) -
      algebraMap L _ (p.eval c) := by
    rw [hT₁_rat]
    dsimp only [T₁_c, R₁_c]
    simp only [map_sub, map_mul, MvPolynomial.aeval_C, hamA]
    change (am (MvPolynomial.aeval ![F₁, F₂] R₁) -
      algebraMap L _ (p.eval c) * am (MvPolynomial.aeval ![F₁, F₂] M)) /
      am (MvPolynomial.aeval ![F₁, F₂] M) =
      am (MvPolynomial.aeval ![F₁, F₂] R₁) / am (MvPolynomial.aeval ![F₁, F₂] M) -
      algebraMap L _ (p.eval c)
    field_simp [hMF_am_ne]
  have hT₂c_eq : T₂_c =
      algebraMap L _ α * ((Polynomial.aeval w q + φ (am (MvPolynomial.X 0)) * Polynomial.aeval w v) -
        algebraMap L _ (q.eval c)) -
      algebraMap L _ β * ((Polynomial.aeval w p + φ (am (MvPolynomial.X 0)) * Polynomial.aeval w u) -
        algebraMap L _ (p.eval c)) := by
    rw [hT₁_rat, hT₂_rat]
    dsimp only [T₂_c, R₂_c, R₁_c]
    simp only [map_sub, map_mul, MvPolynomial.aeval_C, hamA]
    change (algebraMap L _ α * (am (MvPolynomial.aeval ![F₁, F₂] R₂) -
      algebraMap L _ (q.eval c) * am (MvPolynomial.aeval ![F₁, F₂] M)) -
      algebraMap L _ β * (am (MvPolynomial.aeval ![F₁, F₂] R₁) -
      algebraMap L _ (p.eval c) * am (MvPolynomial.aeval ![F₁, F₂] M))) /
      am (MvPolynomial.aeval ![F₁, F₂] M) =
      algebraMap L _ α * (am (MvPolynomial.aeval ![F₁, F₂] R₂) / am (MvPolynomial.aeval ![F₁, F₂] M) -
        algebraMap L _ (q.eval c)) -
      algebraMap L _ β * (am (MvPolynomial.aeval ![F₁, F₂] R₁) / am (MvPolynomial.aeval ![F₁, F₂] M) -
        algebraMap L _ (p.eval c))
    field_simp [hMF_am_ne]
  have helim := tangentSweep_eliminant hpar (φ (am (MvPolynomial.X 0))) w
  have helim_c : Polynomial.aeval t P_c.derivative * T₂_c =
      Polynomial.aeval t Q_c.derivative * T₁_c -
        Polynomial.aeval t (Q_c.derivative * P_c - P_c.derivative * Q_c) := by
    rw [map_sub, map_mul, map_mul, hPc_eval, hQc_eval, hPc'_eval, hQc'_eval, hT₁c_eq, hT₂c_eq]
    have helim' : Polynomial.aeval w q.derivative * Polynomial.aeval w p -
        Polynomial.aeval w p.derivative * Polynomial.aeval w q =
        Polynomial.aeval w q.derivative * (Polynomial.aeval w p + φ (am (MvPolynomial.X 0)) * Polynomial.aeval w u) -
        Polynomial.aeval w p.derivative * (Polynomial.aeval w q + φ (am (MvPolynomial.X 0)) * Polynomial.aeval w v) := by
      simpa only [map_sub, map_mul] using helim
    linear_combination algebraMap L _ α * helim'
  -- Cancel `t ^ (m_p - 1) ≠ 0`.
  have hcancel : Polynomial.aeval t A₁ * T₂_c =
      Polynomial.aeval t (Polynomial.X ^ (m_q - m_p) * A₂) * T₁_c -
        Polynomial.aeval t (Polynomial.X ^ m_q * A₃) := by
    rw [hH_fac, hP'_fac, hQ'_fac] at helim_c
    have hsplit_q : Polynomial.X ^ (m_q - 1) * A₂ =
        Polynomial.X ^ (m_p - 1) * (Polynomial.X ^ (m_q - m_p) * A₂) := by
      rw [← mul_assoc, ← pow_add]; congr 2; omega
    rw [hsplit_q] at helim_c
    simp only [map_mul, map_pow, Polynomial.aeval_X] at helim_c
    have hpow_ne : t ^ (m_p - 1) ≠ 0 := pow_ne_zero (m_p - 1) ht_ne
    apply mul_left_cancel₀ hpow_ne
    simp only [map_mul, map_pow, Polynomial.aeval_X]
    linear_combination helim_c
  -- Homogenize at `t = am Δ / am q_w`.
  set D : ℕ := max A₁.natDegree (max (Polynomial.X ^ (m_q - m_p) * A₂).natDegree
    (Polynomial.X ^ m_q * A₃).natDegree)
  have hA₁_eval := algebraMap_homEval_div A₁ D (le_max_left _ _) hq_w (p := Δ)
  have hA₂_eval := algebraMap_homEval_div (Polynomial.X ^ (m_q - m_p) * A₂) D
    (le_trans (le_max_left _ _) (le_max_right _ _)) hq_w (p := Δ)
  have hA₃_eval := algebraMap_homEval_div (Polynomial.X ^ m_q * A₃) D
    (le_trans (le_max_right _ _) (le_max_right _ _)) hq_w (p := Δ)
  change am (homEval A₁ D Δ q_w) / am (q_w ^ D) = _ at hA₁_eval
  change am (homEval (Polynomial.X ^ (m_q - m_p) * A₂) D Δ q_w) / am (q_w ^ D) = _ at hA₂_eval
  change am (homEval (Polynomial.X ^ m_q * A₃) D Δ q_w) / am (q_w ^ D) = _ at hA₃_eval
  rw [ht_eq, ← hA₁_eval, ← hA₂_eval, ← hA₃_eval] at hcancel
  have hqD_ne : am (q_w ^ D) ≠ 0 := by rw [map_pow]; exact pow_ne_zero D hq_am_ne
  have hpoly_am : am (homEval A₁ D Δ q_w * MvPolynomial.aeval ![F₁, F₂] R₂_c) =
      am (homEval (Polynomial.X ^ (m_q - m_p) * A₂) D Δ q_w * MvPolynomial.aeval ![F₁, F₂] R₁_c -
        homEval (Polynomial.X ^ m_q * A₃) D Δ q_w * MvPolynomial.aeval ![F₁, F₂] M) := by
    simp only [map_sub, map_mul]
    dsimp only [T₁_c, T₂_c] at hcancel
    have hmul := congrArg (fun z => z * (am (q_w ^ D) * am (MvPolynomial.aeval ![F₁, F₂] M))) hcancel
    field_simp [hqD_ne, hMF_am_ne] at hmul
    linear_combination hmul
  have hpoly : homEval A₁ D Δ q_w * MvPolynomial.aeval ![F₁, F₂] R₂_c =
      homEval (Polynomial.X ^ (m_q - m_p) * A₂) D Δ q_w * MvPolynomial.aeval ![F₁, F₂] R₁_c -
        homEval (Polynomial.X ^ m_q * A₃) D Δ q_w * MvPolynomial.aeval ![F₁, F₂] M := hinj hpoly_am
  have hΔ_dvd_2 : Δ ^ (m_q - m_p) ∣ homEval (Polynomial.X ^ (m_q - m_p) * A₂) D Δ q_w :=
    pow_dvd_homEval_of_X_pow_dvd A₂ (m_q - m_p) D Δ q_w
  have hΔ_dvd_3 : Δ ^ (m_q - m_p) ∣ homEval (Polynomial.X ^ m_q * A₃) D Δ q_w :=
    dvd_trans (pow_dvd_pow Δ (by omega)) (pow_dvd_homEval_of_X_pow_dvd A₃ m_q D Δ q_w)
  have hΔ_dvd_prod : Δ ^ (m_q - m_p) ∣ homEval A₁ D Δ q_w * MvPolynomial.aeval ![F₁, F₂] R₂_c := by
    rw [hpoly]
    exact dvd_sub (dvd_mul_of_dvd_left hΔ_dvd_2 _) (dvd_mul_of_dvd_left hΔ_dvd_3 _)
  have hrel_A₁ : IsRelPrime (Δ ^ (m_q - m_p)) (homEval A₁ D Δ q_w) :=
    (isRelPrime_homEval_p A₁ D hA₁_nz hrel_Δ).symm.pow_left (m := m_q - m_p)
  exact hrel_A₁.dvd_of_dvd_mul_left hΔ_dvd_prod

/-! ### Section 3: Headline Zero-`numJac` and Zero-`M` All-Depth Exclusion Theorems -/

/-- **Headline Theorem A (General Curve Infinity + One-Point All-Depth Zero-`numJac` Exclusion)**:
For any non-collinear polynomial curve `(p(w), q(w))` with `1 ≤ p.natDegree < q.natDegree` and any
point `c ∈ L` with contact excess `m_q - m_p ≥ 1`, no arbitrary-depth `(φ, Ψ) ∈ Cr₂(L) × Cr₂(L)`
with inverse `(R₁/M, R₂/M)` (`M ≠ 0`) can yield a planar Keller pair `F = Ψ ∘ T ∘ φ` whenever
no irreducible `P ∈ L[u₁, u₂]` divides `M` to order `≥ p.natDegree` and no irreducible `P` divides
`L_c(R₁, R₂, M)` to order `≥ m_q - m_p` — with **zero hypotheses on `numJac M R₁ R₂`**. -/
theorem not_isPlanarKellerPair_of_arbitrary_twoSided_cremona_generalCurve_infinity_and_point
    {L : Type*} [Field L] [CharZero L]
    {p q u v : Polynomial L}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0)
    (hp_pos : 1 ≤ p.natDegree) (hpq : p.natDegree < q.natDegree)
    (c α β : L) (hα : α ≠ 0) {m_p m_q : ℕ} (hmp : 1 ≤ m_p) (hmpq : m_p < m_q)
    {P_tilde Q_tilde : Polynomial L}
    (hP_fac : (p - Polynomial.C (p.eval c)).comp (Polynomial.X + Polynomial.C c) =
      Polynomial.X ^ m_p * P_tilde)
    (hP_nz : P_tilde.coeff 0 ≠ 0)
    (hQ_fac : (Polynomial.C α * (q - Polynomial.C (q.eval c)) -
      Polynomial.C β * (p - Polynomial.C (p.eval c))).comp (Polynomial.X + Polynomial.C c) =
      Polynomial.X ^ m_q * Q_tilde)
    (φ Ψ : FractionRing (MvPolynomial (Fin 2) L) ≃ₐ[L] FractionRing (MvPolynomial (Fin 2) L))
    {R₁ R₂ M F₁ F₂ : MvPolynomial (Fin 2) L}
    (hM : M ≠ 0)
    (hΨ0 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (MvPolynomial.X 0)) =
      algebraMap _ _ R₁ / algebraMap _ _ M)
    (hΨ1 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (MvPolynomial.X 1)) =
      algebraMap _ _ R₂ / algebraMap _ _ M)
    (hnoM : ∀ P : MvPolynomial (Fin 2) L, Irreducible P → ¬ (P ^ p.natDegree ∣ M))
    (hnoL : ∀ P : MvPolynomial (Fin 2) L, Irreducible P →
      ¬ (P ^ (m_q - m_p) ∣
        (MvPolynomial.C α * (R₂ - MvPolynomial.C (q.eval c) * M) -
          MvPolynomial.C β * (R₁ - MvPolynomial.C (p.eval c) * M))))
    (hF₁ : φ (sweepFieldEmbedding hwr hpar hu (Ψ (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (MvPolynomial.X 0)))) =
      algebraMap _ _ F₁)
    (hF₂ : φ (sweepFieldEmbedding hwr hpar hu (Ψ (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (MvPolynomial.X 1)))) =
      algebraMap _ _ F₂) :
    ¬ IsPlanarKellerPair F₁ F₂ := by
  intro hK
  set am := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
  obtain ⟨p_w, q_w, hq_w, hrel, hw_eq⟩ := exists_relPrime_div_rep (φ (am (MvPolynomial.X 1)))
  have hq_dvd := q_w_pow_deg_p_dvd_M_aeval hwr hpar hu hp_pos hpq φ Ψ hM hΨ0 hΨ1 hF₁ hF₂ hK
    hq_w hrel hw_eq
  have hΔ_dvd := sub_C_mul_pow_contact_dvd_tangentLine_aeval hwr hpar hu c α β hα hmp hmpq
    hP_fac hP_nz hQ_fac φ Ψ hM hΨ0 hΨ1 hF₁ hF₂ hK hq_w hrel hw_eq
  have hq_unit : IsUnit q_w := isUnit_of_pow_dvd_aeval_of_no_pow_dvd hp_pos hK hnoM hq_dvd
  have hΔ_unit : IsUnit (p_w - MvPolynomial.C c * q_w) :=
    isUnit_of_pow_dvd_aeval_of_no_pow_dvd (by omega) hK hnoL hΔ_dvd
  obtain ⟨u₁, _, hu₁⟩ := eq_C_of_isUnit_mvPoly hΔ_unit
  obtain ⟨u₂, hu₂_ne, hu₂⟩ := eq_C_of_isUnit_mvPoly hq_unit
  have hp_eq : p_w = MvPolynomial.C (u₁ + c * u₂) := by
    have h1 : p_w = (p_w - MvPolynomial.C c * q_w) + MvPolynomial.C c * q_w := by ring
    rw [h1, hu₁, hu₂]; simp only [map_add, map_mul]
  have hamC : ∀ r : L, am (MvPolynomial.C r) = algebraMap L _ r :=
    fun r => (IsScalarTower.algebraMap_apply L (MvPolynomial (Fin 2) L)
      (FractionRing (MvPolynomial (Fin 2) L)) r).symm
  have hw_const : φ (am (MvPolynomial.X 1)) = algebraMap L _ ((u₁ + c * u₂) / u₂) := by
    rw [hw_eq, hp_eq, hu₂, hamC, hamC, map_div₀]
  exact w_not_eq_algebraMap φ ((u₁ + c * u₂) / u₂) hw_const

/-- **Sharp Cusp Corollary**: for every cusp curve `(w^a, w^b)` (`1 ≤ a < b`, **no `Nat.Coprime`
required!**) and every arbitrary-depth `(φ, Ψ) ∈ Cr₂(L) × Cr₂(L)` with inverse `(R₁/M, R₂/M)`
(`M ≠ 0`), if no irreducible `P` divides `M` to order `≥ a` and no irreducible `P` divides `R₂`
to order `≥ b - a`, then `F = Ψ ∘ T_{a,b} ∘ φ` cannot be a planar Keller pair — strictly
strengthening `AllDepthZeroNumJacCuspExclusion.lean` from `min a (b - a + 1)` to `a`. -/
theorem not_isPlanarKellerPair_of_arbitrary_twoSided_cremona_cusp_sharp
    {L : Type*} [Field L] [CharZero L]
    {a b : ℕ} (ha : 1 ≤ a) (hab : a < b)
    (φ Ψ : FractionRing (MvPolynomial (Fin 2) L) ≃ₐ[L] FractionRing (MvPolynomial (Fin 2) L))
    {R₁ R₂ M F₁ F₂ : MvPolynomial (Fin 2) L}
    (hM : M ≠ 0)
    (hΨ0 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (MvPolynomial.X 0)) =
      algebraMap _ _ R₁ / algebraMap _ _ M)
    (hΨ1 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (MvPolynomial.X 1)) =
      algebraMap _ _ R₂ / algebraMap _ _ M)
    (hnoM : ∀ P : MvPolynomial (Fin 2) L, Irreducible P → ¬ (P ^ a ∣ M))
    (hnoR₂ : ∀ P : MvPolynomial (Fin 2) L, Irreducible P → ¬ (P ^ (b - a) ∣ R₂))
    (hF₁ : φ (sweepFieldEmbedding
      (p := Polynomial.X ^ a) (q := Polynomial.X ^ b)
      (u := Polynomial.C (a : L)) (v := Polynomial.C (b : L) * Polynomial.X ^ (b - a))
      (cusp_curve_wronskian_ne ha hab)
      (cusp_curve_parallel ha hab)
      (Polynomial.C_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega)))
      (Ψ (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (MvPolynomial.X 0)))) = algebraMap _ _ F₁)
    (hF₂ : φ (sweepFieldEmbedding
      (p := Polynomial.X ^ a) (q := Polynomial.X ^ b)
      (u := Polynomial.C (a : L)) (v := Polynomial.C (b : L) * Polynomial.X ^ (b - a))
      (cusp_curve_wronskian_ne ha hab)
      (cusp_curve_parallel ha hab)
      (Polynomial.C_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega)))
      (Ψ (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (MvPolynomial.X 1)))) = algebraMap _ _ F₂) :
    ¬ IsPlanarKellerPair F₁ F₂ := by
  have hp_deg : (Polynomial.X ^ a : Polynomial L).natDegree = a := Polynomial.natDegree_X_pow a
  have hq_deg : (Polynomial.X ^ b : Polynomial L).natDegree = b := Polynomial.natDegree_X_pow b
  have hp0 : (Polynomial.X ^ a : Polynomial L).eval 0 = 0 := by simp [zero_pow (by omega : a ≠ 0)]
  have hq0 : (Polynomial.X ^ b : Polynomial L).eval 0 = 0 := by simp [zero_pow (by omega : b ≠ 0)]
  refine not_isPlanarKellerPair_of_arbitrary_twoSided_cremona_generalCurve_infinity_and_point
    (p := Polynomial.X ^ a) (q := Polynomial.X ^ b)
    (u := Polynomial.C (a : L)) (v := Polynomial.C (b : L) * Polynomial.X ^ (b - a))
    (cusp_curve_wronskian_ne ha hab) (cusp_curve_parallel ha hab)
    (Polynomial.C_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega)))
    (by omega) (by omega) 0 1 0 one_ne_zero ha hab
    (P_tilde := 1) (Q_tilde := 1)
    (by simp [hp0]) (by simp) (by simp [hp0, hq0])
    φ Ψ hM hΨ0 hΨ1
    (by rwa [hp_deg])
    (by simpa [hp0, hq0] using hnoR₂)
    hF₁ hF₂

/-- **Headline Theorem B (General Curve Two-Point All-Depth ZERO-`M`, ZERO-`numJac` Exclusion)**:
For any non-collinear polynomial curve `(p(w), q(w))` over `[Field L] [CharZero L]` with two
distinct points `c₁ ≠ c₂` of contact excesses `m_{q,1} - m_{p,1} ≥ 1` and `m_{q,2} - m_{p,2} ≥ 1`,
no arbitrary-depth `(φ, Ψ) ∈ Cr₂(L) × Cr₂(L)` with inverse `(R₁/M, R₂/M)` (`M ≠ 0`) can yield a
planar Keller pair `F = Ψ ∘ T ∘ φ` whenever no irreducible `P ∈ L[u₁, u₂]` divides `L_{c₁}` to
order `≥ m_{q,1} - m_{p,1}` and no irreducible `P` divides `L_{c₂}` to order `≥ m_{q,2} - m_{p,2}`
— with **ZERO hypotheses on `M` (arbitrary pole order allowed!) and ZERO hypotheses on
`numJac M R₁ R₂`**. -/
theorem not_isPlanarKellerPair_of_arbitrary_twoSided_cremona_generalCurve_twoPoints
    {L : Type*} [Field L] [CharZero L]
    {p q u v : Polynomial L}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0)
    (c₁ c₂ α₁ β₁ α₂ β₂ : L) (hc₁₂ : c₁ ≠ c₂) (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0)
    {m_p₁ m_q₁ m_p₂ m_q₂ : ℕ}
    (hmp₁ : 1 ≤ m_p₁) (hmpq₁ : m_p₁ < m_q₁) (hmp₂ : 1 ≤ m_p₂) (hmpq₂ : m_p₂ < m_q₂)
    {P₁ Q₁ P₂ Q₂ : Polynomial L}
    (hP₁_fac : (p - Polynomial.C (p.eval c₁)).comp (Polynomial.X + Polynomial.C c₁) =
      Polynomial.X ^ m_p₁ * P₁)
    (hP₁_nz : P₁.coeff 0 ≠ 0)
    (hQ₁_fac : (Polynomial.C α₁ * (q - Polynomial.C (q.eval c₁)) -
      Polynomial.C β₁ * (p - Polynomial.C (p.eval c₁))).comp (Polynomial.X + Polynomial.C c₁) =
      Polynomial.X ^ m_q₁ * Q₁)
    (hP₂_fac : (p - Polynomial.C (p.eval c₂)).comp (Polynomial.X + Polynomial.C c₂) =
      Polynomial.X ^ m_p₂ * P₂)
    (hP₂_nz : P₂.coeff 0 ≠ 0)
    (hQ₂_fac : (Polynomial.C α₂ * (q - Polynomial.C (q.eval c₂)) -
      Polynomial.C β₂ * (p - Polynomial.C (p.eval c₂))).comp (Polynomial.X + Polynomial.C c₂) =
      Polynomial.X ^ m_q₂ * Q₂)
    (φ Ψ : FractionRing (MvPolynomial (Fin 2) L) ≃ₐ[L] FractionRing (MvPolynomial (Fin 2) L))
    {R₁ R₂ M F₁ F₂ : MvPolynomial (Fin 2) L}
    (hM : M ≠ 0)
    (hΨ0 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (MvPolynomial.X 0)) =
      algebraMap _ _ R₁ / algebraMap _ _ M)
    (hΨ1 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (MvPolynomial.X 1)) =
      algebraMap _ _ R₂ / algebraMap _ _ M)
    (hnoL₁ : ∀ P : MvPolynomial (Fin 2) L, Irreducible P →
      ¬ (P ^ (m_q₁ - m_p₁) ∣
        (MvPolynomial.C α₁ * (R₂ - MvPolynomial.C (q.eval c₁) * M) -
          MvPolynomial.C β₁ * (R₁ - MvPolynomial.C (p.eval c₁) * M))))
    (hnoL₂ : ∀ P : MvPolynomial (Fin 2) L, Irreducible P →
      ¬ (P ^ (m_q₂ - m_p₂) ∣
        (MvPolynomial.C α₂ * (R₂ - MvPolynomial.C (q.eval c₂) * M) -
          MvPolynomial.C β₂ * (R₁ - MvPolynomial.C (p.eval c₂) * M))))
    (hF₁ : φ (sweepFieldEmbedding hwr hpar hu (Ψ (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (MvPolynomial.X 0)))) =
      algebraMap _ _ F₁)
    (hF₂ : φ (sweepFieldEmbedding hwr hpar hu (Ψ (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (MvPolynomial.X 1)))) =
      algebraMap _ _ F₂) :
    ¬ IsPlanarKellerPair F₁ F₂ := by
  intro hK
  set am := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
  obtain ⟨p_w, q_w, hq_w, hrel, hw_eq⟩ := exists_relPrime_div_rep (φ (am (MvPolynomial.X 1)))
  have hΔ₁_dvd := sub_C_mul_pow_contact_dvd_tangentLine_aeval hwr hpar hu c₁ α₁ β₁ hα₁ hmp₁ hmpq₁
    hP₁_fac hP₁_nz hQ₁_fac φ Ψ hM hΨ0 hΨ1 hF₁ hF₂ hK hq_w hrel hw_eq
  have hΔ₂_dvd := sub_C_mul_pow_contact_dvd_tangentLine_aeval hwr hpar hu c₂ α₂ β₂ hα₂ hmp₂ hmpq₂
    hP₂_fac hP₂_nz hQ₂_fac φ Ψ hM hΨ0 hΨ1 hF₁ hF₂ hK hq_w hrel hw_eq
  have hΔ₁_unit : IsUnit (p_w - MvPolynomial.C c₁ * q_w) :=
    isUnit_of_pow_dvd_aeval_of_no_pow_dvd (by omega) hK hnoL₁ hΔ₁_dvd
  have hΔ₂_unit : IsUnit (p_w - MvPolynomial.C c₂ * q_w) :=
    isUnit_of_pow_dvd_aeval_of_no_pow_dvd (by omega) hK hnoL₂ hΔ₂_dvd
  obtain ⟨u₁, _, hu₁⟩ := eq_C_of_isUnit_mvPoly hΔ₁_unit
  obtain ⟨u₂, _, hu₂⟩ := eq_C_of_isUnit_mvPoly hΔ₂_unit
  have hdiff_ne : c₂ - c₁ ≠ 0 := sub_ne_zero.mpr hc₁₂.symm
  have hq_eq : q_w = MvPolynomial.C ((u₁ - u₂) / (c₂ - c₁)) := by
    have h1 : MvPolynomial.C (c₂ - c₁) * q_w = MvPolynomial.C (u₁ - u₂) := by
      rw [map_sub, map_sub, ← hu₁, ← hu₂]; ring
    have h2 : q_w = MvPolynomial.C (c₂ - c₁)⁻¹ * (MvPolynomial.C (c₂ - c₁) * q_w) := by
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hdiff_ne, map_one, one_mul]
    rw [h2, h1, ← map_mul, div_eq_inv_mul]
  have hp_eq : p_w = MvPolynomial.C (u₁ + c₁ * ((u₁ - u₂) / (c₂ - c₁))) := by
    have h1 : p_w = (p_w - MvPolynomial.C c₁ * q_w) + MvPolynomial.C c₁ * q_w := by ring
    rw [h1, hu₁, hq_eq]; simp only [map_add, map_mul]
  have hamC : ∀ r : L, am (MvPolynomial.C r) = algebraMap L _ r :=
    fun r => (IsScalarTower.algebraMap_apply L (MvPolynomial (Fin 2) L)
      (FractionRing (MvPolynomial (Fin 2) L)) r).symm
  have hw_const : φ (am (MvPolynomial.X 1)) =
      algebraMap L _ ((u₁ + c₁ * ((u₁ - u₂) / (c₂ - c₁))) / ((u₁ - u₂) / (c₂ - c₁))) := by
    rw [hw_eq, hp_eq, hq_eq, hamC, hamC, ← map_div₀]
  exact w_not_eq_algebraMap φ _ hw_const

/-- Squarefree two-inflection specialization of
`not_isPlanarKellerPair_of_arbitrary_twoSided_cremona_generalCurve_twoPoints` (`k₁, k₂ ≥ 2`). -/
theorem not_isPlanarKellerPair_of_arbitrary_twoSided_cremona_generalCurve_twoPoints_squarefree
    {L : Type*} [Field L] [CharZero L]
    {p q u v : Polynomial L}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0)
    (c₁ c₂ α₁ β₁ α₂ β₂ : L) (hc₁₂ : c₁ ≠ c₂) (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0)
    {m_p₁ m_q₁ m_p₂ m_q₂ : ℕ}
    (hmp₁ : 1 ≤ m_p₁) (hmpq₁ : m_p₁ + 2 ≤ m_q₁) (hmp₂ : 1 ≤ m_p₂) (hmpq₂ : m_p₂ + 2 ≤ m_q₂)
    {P₁ Q₁ P₂ Q₂ : Polynomial L}
    (hP₁_fac : (p - Polynomial.C (p.eval c₁)).comp (Polynomial.X + Polynomial.C c₁) =
      Polynomial.X ^ m_p₁ * P₁)
    (hP₁_nz : P₁.coeff 0 ≠ 0)
    (hQ₁_fac : (Polynomial.C α₁ * (q - Polynomial.C (q.eval c₁)) -
      Polynomial.C β₁ * (p - Polynomial.C (p.eval c₁))).comp (Polynomial.X + Polynomial.C c₁) =
      Polynomial.X ^ m_q₁ * Q₁)
    (hP₂_fac : (p - Polynomial.C (p.eval c₂)).comp (Polynomial.X + Polynomial.C c₂) =
      Polynomial.X ^ m_p₂ * P₂)
    (hP₂_nz : P₂.coeff 0 ≠ 0)
    (hQ₂_fac : (Polynomial.C α₂ * (q - Polynomial.C (q.eval c₂)) -
      Polynomial.C β₂ * (p - Polynomial.C (p.eval c₂))).comp (Polynomial.X + Polynomial.C c₂) =
      Polynomial.X ^ m_q₂ * Q₂)
    (φ Ψ : FractionRing (MvPolynomial (Fin 2) L) ≃ₐ[L] FractionRing (MvPolynomial (Fin 2) L))
    {R₁ R₂ M F₁ F₂ : MvPolynomial (Fin 2) L}
    (hM : M ≠ 0)
    (hΨ0 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (MvPolynomial.X 0)) =
      algebraMap _ _ R₁ / algebraMap _ _ M)
    (hΨ1 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (MvPolynomial.X 1)) =
      algebraMap _ _ R₂ / algebraMap _ _ M)
    (hsfL₁ : Squarefree
      (MvPolynomial.C α₁ * (R₂ - MvPolynomial.C (q.eval c₁) * M) -
        MvPolynomial.C β₁ * (R₁ - MvPolynomial.C (p.eval c₁) * M)))
    (hsfL₂ : Squarefree
      (MvPolynomial.C α₂ * (R₂ - MvPolynomial.C (q.eval c₂) * M) -
        MvPolynomial.C β₂ * (R₁ - MvPolynomial.C (p.eval c₂) * M)))
    (hF₁ : φ (sweepFieldEmbedding hwr hpar hu (Ψ (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (MvPolynomial.X 0)))) =
      algebraMap _ _ F₁)
    (hF₂ : φ (sweepFieldEmbedding hwr hpar hu (Ψ (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (MvPolynomial.X 1)))) =
      algebraMap _ _ F₂) :
    ¬ IsPlanarKellerPair F₁ F₂ := by
  refine not_isPlanarKellerPair_of_arbitrary_twoSided_cremona_generalCurve_twoPoints
    hwr hpar hu c₁ c₂ α₁ β₁ α₂ β₂ hc₁₂ hα₁ hα₂ hmp₁ (by omega) hmp₂ (by omega)
    hP₁_fac hP₁_nz hQ₁_fac hP₂_fac hP₂_nz hQ₂_fac φ Ψ hM hΨ0 hΨ1 ?_ ?_ hF₁ hF₂
  · intro P hP hPk
    exact hP.not_isUnit (hsfL₁ P (dvd_trans (by rw [← sq]; exact pow_dvd_pow P (by omega)) hPk))
  · intro P hP hPk
    exact hP.not_isUnit (hsfL₂ P (dvd_trans (by rw [← sq]; exact pow_dvd_pow P (by omega)) hPk))

/-! ### Section 4: Concrete Arbitrary-Pole-Order Separation Witness (`quinticTwoInflectionCurve` & `arbitraryPoleOrderShearCremona k`) -/

/-- Any polynomial of the form `X 1 + P(X 0)` is irreducible in `MvPolynomial (Fin 2) L`. -/
private lemma irreducible_X1_add_univar {L : Type*} [Field L] (g : Polynomial L) :
    Irreducible ((MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) L) +
      Polynomial.aeval (MvPolynomial.X 0) g) := by
  set P : MvPolynomial (Fin 2) L :=
    MvPolynomial.X (1 : Fin 2) + Polynomial.aeval (MvPolynomial.X 0) g
  -- Swap `X 0` and `X 1` so `X 1` becomes the outer polynomial variable under `finSuccEquiv L 1`.
  let swap : MvPolynomial (Fin 2) L ≃ₐ[L] MvPolynomial (Fin 2) L :=
    AlgEquiv.ofAlgHom
      (MvPolynomial.aeval ![MvPolynomial.X 1, MvPolynomial.X 0])
      (MvPolynomial.aeval ![MvPolynomial.X 1, MvPolynomial.X 0])
      (by apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp)
      (by apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp)
  set e := (swap.trans (MvPolynomial.finSuccEquiv L 1))
  have he_X0 : e (MvPolynomial.X 0) = Polynomial.C (MvPolynomial.X (0 : Fin 1)) := by
    dsimp only [e, swap]
    rw [AlgEquiv.trans_apply, AlgEquiv.ofAlgHom_apply, MvPolynomial.aeval_X]
    change MvPolynomial.finSuccEquiv L 1 (MvPolynomial.X (Fin.succ 0)) = _
    rw [MvPolynomial.finSuccEquiv_X_succ]
  have he_X1 : e (MvPolynomial.X 1) = Polynomial.X := by
    dsimp only [e, swap]
    rw [AlgEquiv.trans_apply, AlgEquiv.ofAlgHom_apply, MvPolynomial.aeval_X]
    change MvPolynomial.finSuccEquiv L 1 (MvPolynomial.X 0) = _
    rw [MvPolynomial.finSuccEquiv_X_zero]
  have he_g : e (Polynomial.aeval (MvPolynomial.X 0) g) =
      Polynomial.C (Polynomial.aeval (MvPolynomial.X (0 : Fin 1)) g) := by
    change e.toAlgHom (Polynomial.aeval (MvPolynomial.X 0) g) = _
    rw [← Polynomial.aeval_algHom_apply e.toAlgHom (MvPolynomial.X 0) g]
    change Polynomial.aeval (e (MvPolynomial.X 0)) g = _
    rw [he_X0]
    exact Polynomial.aeval_algHom_apply
      (Polynomial.CAlgHom (R := L) (A := MvPolynomial (Fin 1) L)) (MvPolynomial.X 0) g
  have heP : e P = Polynomial.X + Polynomial.C (Polynomial.aeval (MvPolynomial.X (0 : Fin 1)) g) := by
    dsimp only [P]; rw [map_add, he_X1, he_g]
  have hmonic : (e P).Monic := by
    rw [heP]; exact Polynomial.monic_X_add_C _
  have hdeg1 : (e P).natDegree = 1 := by
    rw [heP]; exact Polynomial.natDegree_X_add_C _
  have hnot_u : ¬ IsUnit P := by
    intro hU
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit (hU.map e.toRingHom)
    change (e P).natDegree = 0 at h0
    rw [hdeg1] at h0; exact one_ne_zero h0
  refine ⟨hnot_u, fun A B hAB => ?_⟩
  have hAB_e : e P = e A * e B := by rw [hAB, map_mul]
  have heP_ne : e P ≠ 0 := hmonic.ne_zero
  have heA_ne : e A ≠ 0 := left_ne_zero_of_mul (hAB_e ▸ heP_ne)
  have heB_ne : e B ≠ 0 := right_ne_zero_of_mul (hAB_e ▸ heP_ne)
  have hdeg_sum : (e A).natDegree + (e B).natDegree = 1 := by
    rw [← Polynomial.natDegree_mul heA_ne heB_ne, ← hAB_e, hdeg1]
  have hlead : (e A).leadingCoeff * (e B).leadingCoeff = 1 := by
    rw [← Polynomial.leadingCoeff_mul, ← hAB_e, hmonic.leadingCoeff]
  have hunit_of_deg0 : ∀ Q : MvPolynomial (Fin 2) L, (e Q).natDegree = 0 →
      IsUnit (e Q).leadingCoeff → IsUnit Q := by
    intro Q hdegQ hlc
    have hQeq : e Q = Polynomial.C (e Q).leadingCoeff := by
      rw [Polynomial.leadingCoeff, hdegQ]
      exact Polynomial.eq_C_of_natDegree_eq_zero hdegQ
    have heQ_u : IsUnit (e Q) := by rw [hQeq]; exact hlc.map Polynomial.C
    simpa using heQ_u.map e.symm.toRingHom
  rcases (by omega : (e A).natDegree = 0 ∨ (e B).natDegree = 0) with hA0 | hB0
  · exact Or.inl (hunit_of_deg0 A hA0 (isUnit_iff_exists_inv.mpr ⟨_, hlead⟩))
  · exact Or.inr (hunit_of_deg0 B hB0 (isUnit_iff_exists_inv.mpr ⟨_, by rw [mul_comm]; exact hlead⟩))

private def shiftY1Aut (K : Type*) [Field K] : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1 + 1])
    (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1 - 1])
    (by apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp)
    (by apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp)

private def shearXAut (K : Type*) [Field K] : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval ![MvPolynomial.X 0 + MvPolynomial.X 1 ^ 2, MvPolynomial.X 1])
    (MvPolynomial.aeval ![MvPolynomial.X 0 - MvPolynomial.X 1 ^ 2, MvPolynomial.X 1])
    (by apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp)
    (by apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp)

/-- Multi-stage Cremona family `arbitraryPoleOrderShearCremona K k` with inverse
`Ψ_k⁻¹(u₁, u₂) = ((u₁ + u₂²)^(k+1) / (u₁ + u₂²)^k, (u₂ + 1) / (u₁ + u₂²)^k)`, having
arbitrary pole order `M = (u₁ + u₂²)^k`, `M ∣ R₁`, and `(u₁ + u₂²)^(2k) ∣ numJac M R₁ R₂`. -/
def arbitraryPoleOrderShearCremona (K : Type*) [Field K] (k : ℕ) :
    FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K) :=
  ((laurentMonomialCremona K 1 0 (-(k : ℤ)) 1 (Or.inl (by ring))).trans
    ((cremonaOfPolyAut (shiftY1Aut K)).trans (cremonaOfPolyAut (shearXAut K)))).symm

/-- Separation witness for `arbitraryPoleOrderShearCremona K k`:
proves `M = (X 0 + X 1 ^ 2) ^ k ≠ 0`, `M ∣ R₁`, `¬ Squarefree M` for `k ≥ 2`,
`Squarefree R₂`, `Squarefree (R₂ + 15 R₁ - 8 M)`, and the exact `Ψ_k⁻¹` rational expressions. -/
theorem arbitraryPoleOrderShearCremona_witness {K : Type*} [Field K] (k : ℕ) :
    let am := algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
    let Ψ := arbitraryPoleOrderShearCremona K k
    let S : MvPolynomial (Fin 2) K := MvPolynomial.X 0 + MvPolynomial.X 1 ^ 2
    let M : MvPolynomial (Fin 2) K := S ^ k
    let R₁ : MvPolynomial (Fin 2) K := S ^ (k + 1)
    let R₂ : MvPolynomial (Fin 2) K := MvPolynomial.X 1 + 1
    M ≠ 0 ∧
    (M ∣ R₁) ∧
    (2 ≤ k → ¬ Squarefree M) ∧
    Squarefree R₂ ∧
    Squarefree (R₂ + MvPolynomial.C (15 : K) * R₁ - MvPolynomial.C (8 : K) * M) ∧
    Ψ.symm (am (MvPolynomial.X 0)) = am R₁ / am M ∧
    Ψ.symm (am (MvPolynomial.X 1)) = am R₂ / am M := by
  intro am Ψ S M R₁ R₂
  have hS_ne : S ≠ 0 := by
    intro h0
    have h1 := congrArg (MvPolynomial.eval ![(1 : K), 0]) h0
    simp [S] at h1
  have hM_ne : M ≠ 0 := pow_ne_zero k hS_ne
  have hS_nu : ¬ IsUnit S := by
    intro hU
    obtain ⟨u, _, hu⟩ := eq_C_of_isUnit_mvPoly hU
    have h0 := congrArg (MvPolynomial.eval ![(0 : K), 0]) hu
    have h1 := congrArg (MvPolynomial.eval ![(1 : K), 0]) hu
    simp [S] at h0 h1
    exact zero_ne_one (h0.trans h1.symm)
  have hnsf : 2 ≤ k → ¬ Squarefree M := by
    intro hk hsf
    have hS2 : S * S ∣ M := by rw [← sq]; exact pow_dvd_pow S hk
    exact hS_nu (hsf S hS2)
  have hR₂_sf : Squarefree R₂ := by
    have hirr := irreducible_X1_add_univar (L := K) (Polynomial.C 1)
    simpa [R₂] using hirr.squarefree
  have hL₂_sf : Squarefree (R₂ + MvPolynomial.C (15 : K) * R₁ - MvPolynomial.C (8 : K) * M) := by
    set g : Polynomial K := Polynomial.C 1 + Polynomial.C 15 * Polynomial.X ^ (k + 1) -
      Polynomial.C 8 * Polynomial.X ^ k
    have hirr : Irreducible (shearXAut K (MvPolynomial.X 1 + Polynomial.aeval (MvPolynomial.X 0) g)) :=
      (irreducible_X1_add_univar (L := K) g).map (shearXAut K).toMulEquiv
    have hmap : shearXAut K (MvPolynomial.X 1 + Polynomial.aeval (MvPolynomial.X 0) g) =
        R₂ + MvPolynomial.C (15 : K) * R₁ - MvPolynomial.C (8 : K) * M := by
      dsimp only [g, R₂, R₁, M, S]
      simp only [map_add, map_sub, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
        shearXAut, AlgEquiv.ofAlgHom_apply, MvPolynomial.aeval_X, AlgHom.commutes,
        Matrix.cons_val_zero, Matrix.cons_val_one, map_one]
      change MvPolynomial.X (1 : Fin 2) +
        (1 + MvPolynomial.C (15 : K) * (MvPolynomial.X 0 + MvPolynomial.X 1 ^ 2) ^ (k + 1) -
          MvPolynomial.C (8 : K) * (MvPolynomial.X 0 + MvPolynomial.X 1 ^ 2) ^ k) = _
      ring
    rw [← hmap]
    exact hirr.squarefree
  have hinj : Function.Injective am := IsFractionRing.injective _ _
  have hS_am_ne : am S ≠ 0 := fun h0 => hS_ne (hinj (h0.trans (map_zero am).symm))
  have hΨ0 : Ψ.symm (am (MvPolynomial.X 0)) = am R₁ / am M := by
    dsimp only [Ψ, arbitraryPoleOrderShearCremona, R₁, M, S]
    rw [AlgEquiv.symm_symm, AlgEquiv.trans_apply, AlgEquiv.trans_apply]
    have h0 := laurentMonomialCremona_X_zero K 1 0 (-(k : ℤ)) 1 (Or.inl (by ring))
    dsimp only at h0
    rw [h0, zpow_one, zpow_zero, mul_one, cremonaOfPolyAut_algebraMap, cremonaOfPolyAut_algebraMap]
    simp only [shiftY1Aut, shearXAut, AlgEquiv.ofAlgHom_apply, MvPolynomial.aeval_X,
      Matrix.cons_val_zero]
    change am S = am (S ^ (k + 1)) / am (S ^ k)
    rw [pow_succ, map_mul, map_pow]
    field_simp [hS_am_ne]
  have hΨ1 : Ψ.symm (am (MvPolynomial.X 1)) = am R₂ / am M := by
    dsimp only [Ψ, arbitraryPoleOrderShearCremona, R₂, M, S]
    rw [AlgEquiv.symm_symm, AlgEquiv.trans_apply, AlgEquiv.trans_apply]
    have h1 := laurentMonomialCremona_X_one K 1 0 (-(k : ℤ)) 1 (Or.inl (by ring))
    dsimp only at h1
    rw [h1, zpow_neg, zpow_natCast, zpow_one, map_mul, map_inv₀, map_pow,
      cremonaOfPolyAut_algebraMap, cremonaOfPolyAut_algebraMap,
      map_mul, map_inv₀, map_pow, cremonaOfPolyAut_algebraMap, cremonaOfPolyAut_algebraMap]
    simp only [shiftY1Aut, shearXAut, AlgEquiv.ofAlgHom_apply, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_one, map_pow]
    change ((am (MvPolynomial.X 0) + am (MvPolynomial.X 1) ^ 2) ^ k)⁻¹ * (am (MvPolynomial.X 1) + 1) = _
    rw [inv_mul_eq_div]
  exact ⟨hM_ne, ⟨S, by dsimp [R₁, M]; rw [pow_succ]⟩, hnsf, hR₂_sf, hL₂_sf, hΨ0, hΨ1⟩

/-- Generic degree-`5` two-inflection curve `q(w) = 3 w^5 - 10 w^3` (strictly beyond Orevkov
`d = 3` and Domrina `d = 4`). -/
def quinticQ (K : Type*) [CommRing K] : Polynomial K :=
  Polynomial.C 3 * Polynomial.X ^ 5 - Polynomial.C 10 * Polynomial.X ^ 3

/-- Derivative `q'(w) = 15 w^4 - 30 w^2` of `quinticQ K`. -/
def quinticV (K : Type*) [CommRing K] : Polynomial K :=
  Polynomial.C 15 * Polynomial.X ^ 4 - Polynomial.C 30 * Polynomial.X ^ 2

private lemma quinticQ_deriv {K : Type*} [CommRing K] :
    (quinticQ K).derivative = quinticV K := by
  unfold quinticQ quinticV
  simp only [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_C,
    zero_mul, zero_add, Polynomial.derivative_X_pow]
  have h15 : (Polynomial.C (3 : K) : Polynomial K) * Polynomial.C 5 = Polynomial.C 15 := by
    rw [← map_mul]; norm_num
  have h30 : (Polynomial.C (10 : K) : Polynomial K) * Polynomial.C 3 = Polynomial.C 30 := by
    rw [← map_mul]; norm_num
  calc
    Polynomial.C (3 : K) * (5 * Polynomial.X ^ 4) - Polynomial.C 10 * (3 * Polynomial.X ^ 2)
      = (Polynomial.C 3 * Polynomial.C 5) * Polynomial.X ^ 4 -
          (Polynomial.C 10 * Polynomial.C 3) * Polynomial.X ^ 2 := by
        simp only [map_ofNat]; ring
    _ = Polynomial.C 15 * Polynomial.X ^ 4 - Polynomial.C 30 * Polynomial.X ^ 2 := by
        rw [h15, h30]

theorem quintic_curve_parallel {K : Type*} [CommRing K] :
    (Polynomial.X : Polynomial K).derivative * quinticV K = (quinticQ K).derivative * 1 := by
  rw [Polynomial.derivative_X, one_mul, mul_one, quinticQ_deriv]

theorem quintic_curve_wronskian_ne {K : Type*} [Field K] [CharZero K] :
    (Polynomial.X : Polynomial K).derivative * (quinticQ K).derivative.derivative ≠
      (quinticQ K).derivative * (Polynomial.X : Polynomial K).derivative.derivative := by
  rw [Polynomial.derivative_X, Polynomial.derivative_one, one_mul, mul_zero, quinticQ_deriv]
  unfold quinticV
  intro h0
  have hc := congrArg (fun f => Polynomial.coeff f 3) h0
  simp only [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_C,
    zero_mul, zero_add, Polynomial.derivative_X_pow, Polynomial.coeff_sub,
    Polynomial.coeff_C_mul, Polynomial.coeff_mul_X_pow', Polynomial.coeff_zero] at hc
  simp at hc

/-- Unconditional all-pre-Cremona exclusion of `arbitraryPoleOrderShearCremona K k` (for EVERY
pole order `k ≥ 1`) on the generic degree-`5` two-inflection curve `(w, 3 w^5 - 10 w^3)`
(strictly beyond Orevkov `d = 3` and Domrina `d = 4`). -/
theorem not_isPlanarKellerPair_of_arbitrary_preCremona_arbitraryPoleOrderShearPost_quintic
    {K : Type*} [Field K] [CharZero K] (k : ℕ)
    (φ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    {F₁ F₂ : MvPolynomial (Fin 2) K}
    (hF₁ : φ (sweepFieldEmbedding (p := Polynomial.X) (q := quinticQ K)
      (u := (1 : Polynomial K)) (v := quinticV K)
      (quintic_curve_wronskian_ne (K := K)) (quintic_curve_parallel (K := K)) one_ne_zero
      (arbitraryPoleOrderShearCremona K k
        (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (MvPolynomial.X 0)))) =
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₁)
    (hF₂ : φ (sweepFieldEmbedding (p := Polynomial.X) (q := quinticQ K)
      (u := (1 : Polynomial K)) (v := quinticV K)
      (quintic_curve_wronskian_ne (K := K)) (quintic_curve_parallel (K := K)) one_ne_zero
      (arbitraryPoleOrderShearCremona K k
        (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (MvPolynomial.X 1)))) =
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₂) :
    ¬ IsPlanarKellerPair F₁ F₂ := by
  obtain ⟨hM_ne, _, _, hR₂_sf, hL₂_sf, hΨ0, hΨ1⟩ := arbitraryPoleOrderShearCremona_witness (K := K) k
  have hp0 : (Polynomial.X : Polynomial K).eval 0 = 0 := by simp
  have hq0 : (quinticQ K).eval 0 = 0 := by simp [quinticQ]
  have hp1 : (Polynomial.X : Polynomial K).eval 1 = 1 := by simp
  have hq1 : (quinticQ K).eval 1 = -7 := by simp [quinticQ]; norm_num
  refine not_isPlanarKellerPair_of_arbitrary_twoSided_cremona_generalCurve_twoPoints_squarefree
    (p := Polynomial.X) (q := quinticQ K) (u := (1 : Polynomial K)) (v := quinticV K)
    (quintic_curve_wronskian_ne (K := K)) (quintic_curve_parallel (K := K)) one_ne_zero
    0 1 1 0 1 (-15) zero_ne_one one_ne_zero one_ne_zero
    (m_p₁ := 1) (m_q₁ := 3) (m_p₂ := 1) (m_q₂ := 3)
    (by omega) (by omega) (by omega) (by omega)
    (P₁ := 1) (Q₁ := Polynomial.C 3 * Polynomial.X ^ 2 - Polynomial.C 10)
    (P₂ := 1) (Q₂ := Polynomial.C 3 * Polynomial.X ^ 2 + Polynomial.C 15 * Polynomial.X + Polynomial.C 20)
    (by simp [hp0])
    (by simp)
    (by
      rw [hp0, hq0]
      unfold quinticQ
      simp only [map_zero, sub_zero, map_one, one_mul, zero_mul, add_zero, Polynomial.comp_X]
      ring)
    (by simp [hp1])
    (by simp)
    (by
      rw [hp1, hq1]
      unfold quinticQ
      simp only [map_one, one_mul, map_neg, map_ofNat, Polynomial.sub_comp, Polynomial.mul_comp,
        Polynomial.pow_comp, Polynomial.X_comp, Polynomial.one_comp, Polynomial.ofNat_comp,
        Polynomial.neg_comp]
      ring)
    φ (arbitraryPoleOrderShearCremona K k) hM_ne hΨ0 hΨ1
    (by simpa [hp0, hq0] using hR₂_sf)
    (by
      convert hL₂_sf using 1
      rw [hp1, hq1]
      simp only [map_one, one_mul, map_neg, map_ofNat]
      ring)
    hF₁ hF₂

end TruthMines.PlanarJacobianCremona
