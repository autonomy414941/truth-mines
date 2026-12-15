import TruthMines.PlanarJacobianCremona.LaurentMonomialPostQuotientLaw
import TruthMines.PlanarJacobianCremona.AffineBlowupPostExclusion

/-!
# Unconditional Exclusion of Negative-Row and Mixed-Pole `GL₂(ℤ)` Post-Cremona Transformations

Building on the universal Laurent-monomial Cramer-quotient equations `(I*)`, `(II*)`, and `(III*)`
from `LaurentMonomialPostQuotientLaw.lean`, this module proves the **100% unconditional exclusion**
(across all non-collinear polynomial curves `(p, q)` of any degree, all nonzero tangent-parallel
velocities `(u, v)`, and all arbitrary-depth pre-Cremona maps `Φ ∈ Cr₂(K)`) of every
`GL₂(ℤ)` post-Cremona transformation `Ψ` whose inverse `Ψ⁻¹(u₁, u₂) = (u₁^{α₁} u₂^{β₁}, u₁^{α₂} u₂^{β₂})`
has a negative / mixed-pole row Dominating the common denominator (`R₂ = 1` or `R₁ = 1`, i.e.,
`(α₂ ≤ 0 ∧ β₂ ≤ 0 ∧ α₂ ≤ α₁ ∧ β₂ ≤ β₁) ∨ (α₁ ≤ 0 ∧ β₁ ≤ 0 ∧ α₁ ≤ α₂ ∧ β₁ ≤ β₂)`), together
with its full two-sided double coset `Aut(𝔸²_K) ∘ Ψ ∘ Aff₂(K)`:

1. **Monomial Inverse-Jacobian Support (`mul_X0_X1_numJac_monomial_one` &
   `irreducible_dvd_MF_of_dvd_numJac_monomial_one`)**:
   Using the logarithmic cross-derivative identities `monomial_pderiv_cross_zero` and
   `monomial_pderiv_cross_one`, establishes `(X₀ X₁) · numJac(M, R₁, 1) = C(p₁ r₁₂ - p₂ r₁₁) · M · R₁`
   and deduces that for every unimodular `(p₁, p₂, r₁₁, r₁₂)` (`|p₁ r₁₂ - p₂ r₁₁| = 1`), every
   irreducible factor of `J_F` divides `M_F = F₁^{p₁} F₂^{p₂}`.
2. **All-Velocity Unconditional Exclusion for `R₂ = 1` and `R₁ = 1`**:
   - When `1 ≤ deg u₀ < deg v₀`, `(II*)` yields `B_{W₀} ∣ B_{u₀}`, producing two distinct units
     `W₁ - C β_i G₀`.
   - When `deg u₀ = max(deg u₀, deg v₀) ≥ 1`, every prime of `Q_γ` divides `M_F` and is coprime to
     `G₀`, contradicting `B_{v₀} Q_γ = G₂ B_q - G₀^{k₀}`; thus `IsUnit Q_γ`, contradicting the
     rational pullback `φ⁻¹(Q_γ · G₀^k) = - γ / (q(w) + γ v₀(w))`.
   - When `deg u₀ = 0`, outside the two `PGL₃` boundary tuples `(1, 0, 0, 1)` and `(0, 1, 1, 0)`,
     combining `(I*)`, `(II*)`, `(star₁)`, and the `G₀^{m_uv}`-cancelled `B_{p₀}` relation forces
     exact associate equality `R₁_F = C c_r · Q_γ`, whose `φ⁻¹`-pullback at `γ = 0` forces `p = 0`.
   - Coordinate transposition `(U, V) ↦ (V, U)` reduces `R₁ = 1` symmetrically to `R₂ = 1`.
3. **Full Double-Coset & Explicit Mixed-Pole Non-Vacuity Theorems**:
   Upgrades to `Aut(𝔸²_K) ∘ Ψ ∘ Aff₂(K)` over any characteristic-zero field `K` and certifies the
   degree-5 mixed-pole involution `Ψ⁻¹(u₁, u₂) = (u₁² u₂, u₁⁻³ u₂⁻²)`.
-/

set_option autoImplicit false

namespace TruthMines.PlanarJacobianCremona

open MvPolynomial TruthMines.JacobianConjecture

noncomputable section

theorem pow_dvd_of_squarefree_irreducible_pow_dvd
    {L : Type*} [Field L]
    {F Q : MvPolynomial (Fin 2) L} (hF_ne : F ≠ 0) (hsq : Squarefree F) (r : ℕ)
    (hall : ∀ σ : MvPolynomial (Fin 2) L, Irreducible σ → σ ∣ F → σ ^ r ∣ Q) :
    F ^ r ∣ Q := by
  induction F using WfDvdMonoid.induction_on_irreducible with
  | zero => exact False.elim (hF_ne rfl)
  | unit u hu => exact (hu.pow r).dvd
  | mul a p ha_ne hp ih =>
    have hsq_a : Squarefree a := fun x hx =>
      hsq x (dvd_mul_of_dvd_right hx p)
    have hrel_pa : IsRelPrime p a := fun δ hδp hδa =>
      hsq δ (mul_dvd_mul hδp hδa)
    have hp_dvd : p ^ r ∣ Q := hall p hp (dvd_mul_right p a)
    have ha_dvd : a ^ r ∣ Q :=
      ih ha_ne hsq_a (fun σ hσ hσa => hall σ hσ (dvd_mul_of_dvd_right hσa p))
    have hrel_pow : IsRelPrime (p ^ r) (a ^ r) := hrel_pa.pow_left.pow_right
    rw [mul_pow]
    exact hrel_pow.mul_dvd hp_dvd ha_dvd

/-- Universal monomial Jacobian identity for `R₂ = 1`:
`(X 0 * X 1) * numJac (X 0 ^ p₁ * X 1 ^ p₂) (X 0 ^ r₁₁ * X 1 ^ r₁₂) 1 =
C (p₁ r₁₂ - p₂ r₁₁) * M * R₁`. -/
theorem mul_X0_X1_numJac_monomial_one
    {L : Type*} [Field L] (p₁ p₂ r₁₁ r₁₂ : ℕ) :
    let M : MvPolynomial (Fin 2) L := (X 0) ^ p₁ * (X 1) ^ p₂
    let R₁ : MvPolynomial (Fin 2) L := (X 0) ^ r₁₁ * (X 1) ^ r₁₂
    ((X 0 : MvPolynomial (Fin 2) L) * X 1) * numJac M R₁ 1 =
      MvPolynomial.C ((((p₁ : ℤ) * (r₁₂ : ℤ) - (p₂ : ℤ) * (r₁₁ : ℤ) : ℤ) : L)) * M * R₁ := by
  intro M R₁
  have hM_ne : M ≠ 0 :=
    mul_ne_zero (pow_ne_zero p₁ (MvPolynomial.X_ne_zero 0))
      (pow_ne_zero p₂ (MvPolynomial.X_ne_zero 1))
  apply mul_left_cancel₀ hM_ne
  have hdet := numJac_eq_det M R₁ 1
  have hc0_R₁ := monomial_pderiv_cross_zero (L := L) p₁ p₂ r₁₁ r₁₂ (rfl : (r₁₁ : ℤ) - p₁ = _)
  have hc1_R₁ := monomial_pderiv_cross_one (L := L) p₁ p₂ r₁₁ r₁₂ (rfl : (r₁₂ : ℤ) - p₂ = _)
  have hc0_1 := monomial_pderiv_cross_zero (L := L) p₁ p₂ 0 0 (rfl : ((0 : ℕ) : ℤ) - p₁ = _)
  have hc1_1 := monomial_pderiv_cross_one (L := L) p₁ p₂ 0 0 (rfl : ((0 : ℕ) : ℤ) - p₂ = _)
  dsimp only at hc0_R₁ hc1_R₁ hc0_1 hc1_1
  have h1_00 : ((X 0 : MvPolynomial (Fin 2) L) ^ 0 * (X 1) ^ 0) = 1 := by simp
  rw [h1_00] at hc0_1 hc1_1
  change M * (((X 0 : MvPolynomial (Fin 2) L) * X 1) * numJac M R₁ 1) = _
  have hmul :
      M * (((X 0 : MvPolynomial (Fin 2) L) * X 1) * numJac M R₁ 1) =
        ((X 0) * X 1) * (M * numJac M R₁ 1) := by ring
  rw [hmul, hdet]
  have hpair :
      ((X 0 : MvPolynomial (Fin 2) L) * X 1) *
        ((M * MvPolynomial.pderiv 0 R₁ - R₁ * MvPolynomial.pderiv 0 M) *
            (M * MvPolynomial.pderiv 1 1 - 1 * MvPolynomial.pderiv 1 M) -
          (M * MvPolynomial.pderiv 1 R₁ - R₁ * MvPolynomial.pderiv 1 M) *
            (M * MvPolynomial.pderiv 0 1 - 1 * MvPolynomial.pderiv 0 M)) =
      (X 0 * (M * MvPolynomial.pderiv 0 R₁ - R₁ * MvPolynomial.pderiv 0 M)) *
          (X 1 * (M * MvPolynomial.pderiv 1 1 - 1 * MvPolynomial.pderiv 1 M)) -
        (X 1 * (M * MvPolynomial.pderiv 1 R₁ - R₁ * MvPolynomial.pderiv 1 M)) *
          (X 0 * (M * MvPolynomial.pderiv 0 1 - 1 * MvPolynomial.pderiv 0 M)) := by ring
  rw [hpair]
  dsimp only [M, R₁]
  rw [hc0_R₁, hc1_1, hc1_R₁, hc0_1]
  have hcast :
      (MvPolynomial.C ((((p₁ : ℤ) * (r₁₂ : ℤ) - (p₂ : ℤ) * (r₁₁ : ℤ) : ℤ) : L)) :
          MvPolynomial (Fin 2) L) =
        MvPolynomial.C ((((r₁₁ : ℤ) - (p₁ : ℤ) : ℤ) : L)) *
            MvPolynomial.C (((((0 : ℕ) : ℤ) - (p₂ : ℤ) : ℤ) : L)) -
          MvPolynomial.C ((((r₁₂ : ℤ) - (p₂ : ℤ) : ℤ) : L)) *
            MvPolynomial.C (((((0 : ℕ) : ℤ) - (p₁ : ℤ) : ℤ) : L)) := by
    rw [← MvPolynomial.C_mul, ← MvPolynomial.C_mul, ← MvPolynomial.C_sub]
    congr 1
    push_cast
    ring
  rw [hcast]
  ring

theorem irreducible_dvd_MF_of_dvd_numJac_monomial_one
    {L : Type*} [Field L]
    {p₁ p₂ r₁₁ r₁₂ : ℕ}
    (hunimod : (p₁ : ℤ) * (r₁₂ : ℤ) - (p₂ : ℤ) * (r₁₁ : ℤ) = 1 ∨
      (p₁ : ℤ) * (r₁₂ : ℤ) - (p₂ : ℤ) * (r₁₁ : ℤ) = -1)
    {F₁ F₂ σ : MvPolynomial (Fin 2) L} (hσ : Irreducible σ)
    (hσ_J : σ ∣ MvPolynomial.aeval ![F₁, F₂]
      (numJac ((X 0 : MvPolynomial (Fin 2) L) ^ p₁ * (X 1) ^ p₂)
        ((X 0) ^ r₁₁ * (X 1) ^ r₁₂) 1)) :
    σ ∣ F₁ ^ p₁ * F₂ ^ p₂ := by
  let ε : ℤ := (p₁ : ℤ) * (r₁₂ : ℤ) - (p₂ : ℤ) * (r₁₁ : ℤ)
  have hε_ne : (ε : L) ≠ 0 := by
    rcases hunimod with h1 | hm1
    · change (((p₁ : ℤ) * (r₁₂ : ℤ) - (p₂ : ℤ) * (r₁₁ : ℤ) : ℤ) : L) ≠ 0
      rw [h1, Int.cast_one]; exact one_ne_zero
    · change (((p₁ : ℤ) * (r₁₂ : ℤ) - (p₂ : ℤ) * (r₁₁ : ℤ) : ℤ) : L) ≠ 0
      rw [hm1, Int.cast_neg, Int.cast_one]; exact neg_ne_zero.mpr one_ne_zero
  have hCε_unit : IsUnit (MvPolynomial.C (ε : L) : MvPolynomial (Fin 2) L) :=
    (Units.map MvPolynomial.C.toMonoidHom (Units.mk0 (ε : L) hε_ne)).isUnit
  have hX01_ne : (X 0 : MvPolynomial (Fin 2) L) * X 1 ≠ 0 :=
    mul_ne_zero (MvPolynomial.X_ne_zero 0) (MvPolynomial.X_ne_zero 1)
  have hid := mul_X0_X1_numJac_monomial_one (L := L) p₁ p₂ r₁₁ r₁₂
  dsimp only at hid
  rcases Nat.eq_zero_or_pos p₁ with rfl | hp₁_pos
  · have hprod1 : p₂ * r₁₁ = 1 := by
      have hz : - ((p₂ * r₁₁ : ℕ) : ℤ) = 1 ∨ - ((p₂ * r₁₁ : ℕ) : ℤ) = -1 := by
        simpa [Nat.cast_mul] using hunimod
      omega
    have hp₂1 : p₂ = 1 ∧ r₁₁ = 1 :=
      ⟨Nat.eq_one_of_mul_eq_one_right hprod1, Nat.eq_one_of_mul_eq_one_left hprod1⟩
    rcases hp₂1 with ⟨rfl, rfl⟩
    have hnum :
        numJac ((X 0 : MvPolynomial (Fin 2) L) ^ 0 * (X 1) ^ 1)
          ((X 0) ^ 1 * (X 1) ^ r₁₂) 1 =
        MvPolynomial.C (ε : L) * (X 1) ^ r₁₂ := by
      apply mul_left_cancel₀ hX01_ne
      dsimp [ε]
      calc ((X 0 : MvPolynomial (Fin 2) L) * X 1) *
              numJac ((X 0) ^ 0 * (X 1) ^ 1) ((X 0) ^ 1 * (X 1) ^ r₁₂) 1
          = MvPolynomial.C ((((0 : ℕ) : ℤ) * (r₁₂ : ℤ) - ((1 : ℕ) : ℤ) * ((1 : ℕ) : ℤ) : ℤ) : L) *
              ((X 0) ^ 0 * (X 1) ^ 1) * ((X 0) ^ 1 * (X 1) ^ r₁₂) := hid
        _ = ((X 0) * X 1) *
              (MvPolynomial.C ((((0 : ℕ) : ℤ) * (r₁₂ : ℤ) - ((1 : ℕ) : ℤ) * ((1 : ℕ) : ℤ) : ℤ) : L) *
                (X 1) ^ r₁₂) := by ring
    rw [hnum, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
      MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero] at hσ_J
    have hσ_F₂pow : σ ∣ F₂ ^ r₁₂ :=
      (hσ.prime.dvd_or_dvd hσ_J).resolve_left
        (fun hd => hσ.not_isUnit (isUnit_of_dvd_unit hd hCε_unit))
    simpa only [pow_zero, pow_one, one_mul] using hσ.prime.dvd_of_dvd_pow hσ_F₂pow
  · rcases Nat.eq_zero_or_pos p₂ with rfl | hp₂_pos
    · have hprod1 : p₁ * r₁₂ = 1 := by
        have hz : ((p₁ * r₁₂ : ℕ) : ℤ) = 1 ∨ ((p₁ * r₁₂ : ℕ) : ℤ) = -1 := by
          simpa [Nat.cast_mul] using hunimod
        omega
      have hp₁1 : p₁ = 1 ∧ r₁₂ = 1 :=
        ⟨Nat.eq_one_of_mul_eq_one_right hprod1, Nat.eq_one_of_mul_eq_one_left hprod1⟩
      rcases hp₁1 with ⟨rfl, rfl⟩
      have hnum :
          numJac ((X 0 : MvPolynomial (Fin 2) L) ^ 1 * (X 1) ^ 0)
            ((X 0) ^ r₁₁ * (X 1) ^ 1) 1 =
          MvPolynomial.C (ε : L) * (X 0) ^ r₁₁ := by
        apply mul_left_cancel₀ hX01_ne
        dsimp [ε]
        calc ((X 0 : MvPolynomial (Fin 2) L) * X 1) *
                numJac ((X 0) ^ 1 * (X 1) ^ 0) ((X 0) ^ r₁₁ * (X 1) ^ 1) 1
            = MvPolynomial.C ((((1 : ℕ) : ℤ) * ((1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) * (r₁₁ : ℤ) : ℤ) : L) *
                ((X 0) ^ 1 * (X 1) ^ 0) * ((X 0) ^ r₁₁ * (X 1) ^ 1) := hid
          _ = ((X 0) * X 1) *
                (MvPolynomial.C ((((1 : ℕ) : ℤ) * ((1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) * (r₁₁ : ℤ) : ℤ) : L) *
                  (X 0) ^ r₁₁) := by ring
      rw [hnum, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
        MvPolynomial.aeval_X, Matrix.cons_val_zero] at hσ_J
      have hσ_F₁pow : σ ∣ F₁ ^ r₁₁ :=
        (hσ.prime.dvd_or_dvd hσ_J).resolve_left
          (fun hd => hσ.not_isUnit (isUnit_of_dvd_unit hd hCε_unit))
      simpa only [pow_zero, pow_one, mul_one] using hσ.prime.dvd_of_dvd_pow hσ_F₁pow
    · have haev := congrArg (MvPolynomial.aeval ![F₁, F₂]) hid
      simp only [map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
        MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one] at haev
      have hσ_rhs : σ ∣ MvPolynomial.C (ε : L) * (F₁ ^ p₁ * F₂ ^ p₂) * (F₁ ^ r₁₁ * F₂ ^ r₁₂) := by
        rw [← haev]; exact dvd_mul_of_dvd_right hσ_J (F₁ * F₂)
      rcases hσ.prime.dvd_or_dvd hσ_rhs with hσ_CM | hσ_R₁
      · exact (hσ.prime.dvd_or_dvd hσ_CM).resolve_left
          (fun hd => hσ.not_isUnit (isUnit_of_dvd_unit hd hCε_unit))
      · rcases hσ.prime.dvd_or_dvd hσ_R₁ with hσ_F₁r | hσ_F₂r
        · have hσ_F₁ := hσ.prime.dvd_of_dvd_pow hσ_F₁r
          have hp₁_split : p₁ = 1 + (p₁ - 1) := by omega
          rw [hp₁_split, pow_add, pow_one]
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hσ_F₁ _) _
        · have hσ_F₂ := hσ.prime.dvd_of_dvd_pow hσ_F₂r
          have hp₂_split : p₂ = 1 + (p₂ - 1) := by omega
          rw [hp₂_split, pow_add, pow_one]
          exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hσ_F₂ _) _

theorem aeval_const_X_aeval_X1_negRow {L : Type*} [Field L] (c : Polynomial L)
    (f : Polynomial L) :
    MvPolynomial.aeval ![c, (Polynomial.X : Polynomial L)]
      (Polynomial.aeval (X 1 : MvPolynomial (Fin 2) L) f) = f := by
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
  | monomial n a =>
    simp [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq, Polynomial.C_mul_X_pow_eq_monomial]

theorem isUnit_linear_factor_of_wronskian_root_dvd_bivHomog_negRow
    {L : Type*} [Field L]
    {u₀ W₀ : Polynomial L} {m_uv : ℕ} (hu_le : u₀.natDegree ≤ m_uv)
    {G₀ W₁ : MvPolynomial (Fin 2) L} (hrel_GW : IsRelPrime G₀ W₁)
    (hdvd_BW_Bu : bivHomog W₀.natDegree W₀ G₀ W₁ ∣ bivHomog m_uv u₀ G₀ W₁)
    (β : L) (hW_β : Polynomial.eval β W₀ = 0) (hu_β : Polynomial.eval β u₀ ≠ 0) :
    IsUnit (W₁ - MvPolynomial.C β * G₀) := by
  have hmod_W := bivHomog_mod_linear_factor W₀.natDegree W₀ le_rfl G₀ W₁ β
  rw [hW_β, map_zero, zero_mul, sub_zero] at hmod_W
  have hdvd_Bu : (W₁ - MvPolynomial.C β * G₀) ∣ bivHomog m_uv u₀ G₀ W₁ :=
    dvd_trans hmod_W hdvd_BW_Bu
  have hmod_u := bivHomog_mod_linear_factor m_uv u₀ hu_le G₀ W₁ β
  have hdvd_CuG : (W₁ - MvPolynomial.C β * G₀) ∣
      MvPolynomial.C (Polynomial.eval β u₀) * G₀ ^ m_uv := by
    have hsub : MvPolynomial.C (Polynomial.eval β u₀) * G₀ ^ m_uv =
        bivHomog m_uv u₀ G₀ W₁ -
          (bivHomog m_uv u₀ G₀ W₁ - MvPolynomial.C (Polynomial.eval β u₀) * G₀ ^ m_uv) := by
      ring
    rw [hsub]
    exact dvd_sub hdvd_Bu hmod_u
  have hdvd_Gm : (W₁ - MvPolynomial.C β * G₀) ∣ G₀ ^ m_uv := by
    rcases hdvd_CuG with ⟨S, hS⟩
    refine ⟨MvPolynomial.C (Polynomial.eval β u₀)⁻¹ * S, ?_⟩
    have hc : (MvPolynomial.C (Polynomial.eval β u₀)⁻¹ : MvPolynomial (Fin 2) L) *
        MvPolynomial.C (Polynomial.eval β u₀) = 1 := by
      rw [← MvPolynomial.C_mul, inv_mul_cancel₀ hu_β, map_one]
    calc G₀ ^ m_uv
        = MvPolynomial.C (Polynomial.eval β u₀)⁻¹ *
            (MvPolynomial.C (Polynomial.eval β u₀) * G₀ ^ m_uv) := by
          rw [← mul_assoc, hc, one_mul]
      _ = (W₁ - MvPolynomial.C β * G₀) * (MvPolynomial.C (Polynomial.eval β u₀)⁻¹ * S) := by
          rw [hS]; ring
  have hrel_lin : IsRelPrime G₀ (W₁ - MvPolynomial.C β * G₀) := by
    intro δ hδG hδL
    have hadd : W₁ = (W₁ - MvPolynomial.C β * G₀) + MvPolynomial.C β * G₀ := by ring
    exact hrel_GW hδG (by rw [hadd]; exact dvd_add hδL (dvd_mul_of_dvd_right hδG _))
  exact hrel_lin.pow_left hdvd_Gm dvd_rfl

theorem not_two_distinct_linear_W1_units_negRow
    {L : Type*} [Field L]
    (φ : FractionRing (MvPolynomial (Fin 2) L) ≃ₐ[L] FractionRing (MvPolynomial (Fin 2) L))
    {G₀ W₁ : MvPolynomial (Fin 2) L} (hG₀ : G₀ ≠ 0)
    (hφ_w : φ (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 1)) =
      algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) W₁ /
        algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) G₀)
    {β₁ β₂ : L} (hβ_ne : β₂ ≠ β₁)
    (hu₁ : IsUnit (W₁ - MvPolynomial.C β₁ * G₀))
    (hu₂ : IsUnit (W₁ - MvPolynomial.C β₂ * G₀)) :
    False := by
  let am := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
  have hinj : Function.Injective am := IsFractionRing.injective _ _
  obtain ⟨c₁, _, hc₁⟩ := exists_eq_C_of_isUnit_mvPoly hu₁
  obtain ⟨c₂, _, hc₂⟩ := exists_eq_C_of_isUnit_mvPoly hu₂
  have hdiff : (MvPolynomial.C (β₂ - β₁) : MvPolynomial (Fin 2) L) * G₀ =
      MvPolynomial.C (c₁ - c₂) := by
    rw [map_sub, map_sub]; linear_combination hc₁ - hc₂
  have hβ_sub : β₂ - β₁ ≠ 0 := sub_ne_zero.mpr hβ_ne
  let g₀ : L := (β₂ - β₁)⁻¹ * (c₁ - c₂)
  have hG₀_C : G₀ = MvPolynomial.C g₀ := by
    dsimp [g₀]
    have hc : (MvPolynomial.C (β₂ - β₁)⁻¹ : MvPolynomial (Fin 2) L) *
        MvPolynomial.C (β₂ - β₁) = 1 := by
      rw [← MvPolynomial.C_mul, inv_mul_cancel₀ hβ_sub, map_one]
    calc G₀ = MvPolynomial.C (β₂ - β₁)⁻¹ * (MvPolynomial.C (β₂ - β₁) * G₀) := by
          rw [← mul_assoc, hc, one_mul]
      _ = MvPolynomial.C ((β₂ - β₁)⁻¹ * (c₁ - c₂)) := by rw [hdiff, ← MvPolynomial.C_mul]
  have hg₀_ne : g₀ ≠ 0 := fun h0 => hG₀ (by rw [hG₀_C, h0, map_zero])
  have hW₁_C : W₁ = MvPolynomial.C (β₁ * g₀ + c₁) := by
    have h1 : W₁ = MvPolynomial.C β₁ * G₀ + MvPolynomial.C c₁ := by linear_combination hc₁
    rw [h1, hG₀_C, ← MvPolynomial.C_mul, ← MvPolynomial.C_add]
  have hC_alg : ∀ c : L, am (MvPolynomial.C c) = algebraMap L _ c := fun c => by
    rw [IsScalarTower.algebraMap_apply L (MvPolynomial (Fin 2) L), MvPolynomial.algebraMap_eq]
  have hg_am : am (MvPolynomial.C g₀) ≠ 0 :=
    fun h0 => hg₀_ne (MvPolynomial.C_eq_zero.mp (hinj (h0.trans (map_zero am).symm)))
  have hinv_am : am (MvPolynomial.C g₀⁻¹) = (am (MvPolynomial.C g₀))⁻¹ := by
    apply mul_left_cancel₀ hg_am
    rw [← map_mul, ← MvPolynomial.C_mul, mul_inv_cancel₀ hg₀_ne, map_one, map_one,
      mul_inv_cancel₀ hg_am]
  have hφ_const : φ (am (X 1)) = am (MvPolynomial.C ((β₁ * g₀ + c₁) * g₀⁻¹)) := by
    have hφ_w' : φ (am (X 1)) = am W₁ / am G₀ := hφ_w
    have hprod_C : am (MvPolynomial.C ((β₁ * g₀ + c₁) * g₀⁻¹)) =
        am (MvPolynomial.C (β₁ * g₀ + c₁)) * am (MvPolynomial.C g₀⁻¹) := by
      rw [MvPolynomial.C_mul, map_mul]
    rw [hφ_w', hW₁_C, hG₀_C, hprod_C, hinv_am, div_eq_mul_inv]
  have hX1_C : (X 1 : MvPolynomial (Fin 2) L) = MvPolynomial.C ((β₁ * g₀ + c₁) * g₀⁻¹) := by
    apply hinj
    have h1 := congrArg φ.symm hφ_const
    rw [φ.symm_apply_apply, hC_alg, AlgEquiv.commutes, ← hC_alg] at h1
    exact h1
  have hev0 := congrArg (MvPolynomial.aeval ![(0 : L), 0]) hX1_C
  have hev1 := congrArg (MvPolynomial.aeval ![(0 : L), 1]) hX1_C
  simp only [MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero,
    MvPolynomial.aeval_C] at hev0 hev1
  exact zero_ne_one (hev0.trans hev1.symm)

theorem sweepT₂_ne_zero_of_wronskian {L : Type*} [Field L]
    {p q v₀ : Polynomial L}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative) :
    sweepT₂ q v₀ ≠ 0 := by
  intro h0
  let ev₀ : MvPolynomial (Fin 2) L →ₐ[L] Polynomial L :=
    MvPolynomial.aeval ![(0 : Polynomial L), Polynomial.X]
  have hq0 : q = 0 := by
    have hev := congrArg ev₀ h0
    dsimp [ev₀, sweepT₂] at hev
    simpa [aeval_const_X_aeval_X1_negRow] using hev
  apply hwr
  rw [hq0, Polynomial.derivative_zero, Polynomial.derivative_zero, mul_zero, zero_mul]

theorem symm_MF_and_R1F_of_R2_one
    {L : Type*} [Field L] [CharZero L]
    {p q u₀ v₀ : Polynomial L}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v₀ = q.derivative * u₀) (hu₀ : u₀ ≠ 0)
    (φ Ψ : FractionRing (MvPolynomial (Fin 2) L) ≃ₐ[L] FractionRing (MvPolynomial (Fin 2) L))
    (p₁ p₂ r₁₁ r₁₂ : ℕ)
    {F₁ F₂ : MvPolynomial (Fin 2) L}
    (hΨ_inv0 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
        (X 0)) =
      algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
          ((X 0 : MvPolynomial (Fin 2) L) ^ r₁₁ * (X 1) ^ r₁₂) /
        algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
          ((X 0 : MvPolynomial (Fin 2) L) ^ p₁ * (X 1) ^ p₂))
    (hΨ_inv1 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
        (X 1)) =
      algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) 1 /
        algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
          ((X 0 : MvPolynomial (Fin 2) L) ^ p₁ * (X 1) ^ p₂))
    (hF₁ : algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) F₁ =
      φ (sweepFieldEmbedding hwr hpar hu₀
        (Ψ (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 0)))))
    (hF₂ : algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) F₂ =
      φ (sweepFieldEmbedding hwr hpar hu₀
        (Ψ (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 1))))) :
    let am := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
    φ.symm (am (F₁ ^ p₁ * F₂ ^ p₂)) = (am (sweepT₂ q v₀))⁻¹ ∧
      φ.symm (am (F₁ ^ r₁₁ * F₂ ^ r₁₂)) = am (sweepT₁ p u₀) * (am (sweepT₂ q v₀))⁻¹ := by
  intro am
  have hinj : Function.Injective am := IsFractionRing.injective _ _
  have hM_ne : ((X 0 : MvPolynomial (Fin 2) L) ^ p₁ * (X 1) ^ p₂) ≠ 0 :=
    mul_ne_zero (pow_ne_zero p₁ (MvPolynomial.X_ne_zero 0))
      (pow_ne_zero p₂ (MvPolynomial.X_ne_zero 1))
  have hMF_am_ne : am ((X 0 : MvPolynomial (Fin 2) L) ^ p₁ * (X 1) ^ p₂) ≠ 0 :=
    fun h0 => hM_ne (hinj (h0.trans (map_zero am).symm))
  have hΨM_ne : Ψ (am ((X 0 : MvPolynomial (Fin 2) L) ^ p₁ * (X 1) ^ p₂)) ≠ 0 :=
    fun h0 => hMF_am_ne (Ψ.injective (h0.trans (map_zero Ψ).symm))
  have hX1_am_ne : am (X 1) ≠ 0 :=
    fun h0 => MvPolynomial.X_ne_zero (1 : Fin 2) (hinj (h0.trans (map_zero am).symm))
  have hF₁_sym : φ.symm (am F₁) = sweepFieldEmbedding hwr hpar hu₀ (Ψ (am (X 0))) := by
    have h1 := congrArg φ.symm hF₁; rwa [φ.symm_apply_apply] at h1
  have hF₂_sym : φ.symm (am F₂) = sweepFieldEmbedding hwr hpar hu₀ (Ψ (am (X 1))) := by
    have h1 := congrArg φ.symm hF₂; rwa [φ.symm_apply_apply] at h1
  have hΨ_M : Ψ (am ((X 0 : MvPolynomial (Fin 2) L) ^ p₁ * (X 1) ^ p₂)) = (am (X 1))⁻¹ := by
    have h1 := congrArg Ψ hΨ_inv1
    rw [Ψ.apply_symm_apply, map_div₀, map_one, map_one] at h1
    have hmul : am (X 1) * Ψ (am ((X 0 : MvPolynomial (Fin 2) L) ^ p₁ * (X 1) ^ p₂)) = 1 := by
      rw [h1, one_div_mul_cancel hΨM_ne]
    exact mul_left_cancel₀ hX1_am_ne (hmul.trans (mul_inv_cancel₀ hX1_am_ne).symm)
  have hΨ_R₁ : Ψ (am ((X 0 : MvPolynomial (Fin 2) L) ^ r₁₁ * (X 1) ^ r₁₂)) =
      am (X 0) * (am (X 1))⁻¹ := by
    have h1 := congrArg Ψ hΨ_inv0
    rw [Ψ.apply_symm_apply, map_div₀] at h1
    calc Ψ (am ((X 0 : MvPolynomial (Fin 2) L) ^ r₁₁ * (X 1) ^ r₁₂))
        = (Ψ (am ((X 0 : MvPolynomial (Fin 2) L) ^ r₁₁ * (X 1) ^ r₁₂)) /
            Ψ (am ((X 0 : MvPolynomial (Fin 2) L) ^ p₁ * (X 1) ^ p₂))) *
          Ψ (am ((X 0 : MvPolynomial (Fin 2) L) ^ p₁ * (X 1) ^ p₂)) := by
            rw [div_mul_cancel₀ _ hΨM_ne]
      _ = am (X 0) * (am (X 1))⁻¹ := by rw [← h1, hΨ_M]
  have hsweep_X0 : sweepFieldEmbedding hwr hpar hu₀ (am (X 0)) = am (sweepT₁ p u₀) := by
    dsimp [am]; rw [sweepFieldEmbedding_algebraMap]; simp
  have hsweep_X1 : sweepFieldEmbedding hwr hpar hu₀ (am (X 1)) = am (sweepT₂ q v₀) := by
    dsimp [am]; rw [sweepFieldEmbedding_algebraMap]; simp
  refine ⟨?_, ?_⟩
  · calc φ.symm (am (F₁ ^ p₁ * F₂ ^ p₂))
        = φ.symm (am F₁) ^ p₁ * φ.symm (am F₂) ^ p₂ := by
            simp only [map_mul, map_pow]
      _ = sweepFieldEmbedding hwr hpar hu₀
            (Ψ (am ((X 0 : MvPolynomial (Fin 2) L) ^ p₁ * (X 1) ^ p₂))) := by
            rw [hF₁_sym, hF₂_sym]
            simp only [map_mul, map_pow]
      _ = (am (sweepT₂ q v₀))⁻¹ := by
            rw [hΨ_M, map_inv₀, hsweep_X1]
  · calc φ.symm (am (F₁ ^ r₁₁ * F₂ ^ r₁₂))
        = φ.symm (am F₁) ^ r₁₁ * φ.symm (am F₂) ^ r₁₂ := by
            simp only [map_mul, map_pow]
      _ = sweepFieldEmbedding hwr hpar hu₀
            (Ψ (am ((X 0 : MvPolynomial (Fin 2) L) ^ r₁₁ * (X 1) ^ r₁₂))) := by
            rw [hF₁_sym, hF₂_sym]
            simp only [map_mul, map_pow]
      _ = am (sweepT₁ p u₀) * (am (sweepT₂ q v₀))⁻¹ := by
            rw [hΨ_R₁, map_mul, map_inv₀, hsweep_X0, hsweep_X1]

theorem not_isUnit_Qgamma_of_k_zero_inv_sweepT2
    {L : Type*} [Field L]
    {p q v₀ : Polynomial L}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (φ : FractionRing (MvPolynomial (Fin 2) L) ≃ₐ[L] FractionRing (MvPolynomial (Fin 2) L))
    {Q_γ : MvPolynomial (Fin 2) L}
    (hpull :
      let am := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
      φ.symm (am Q_γ) = - am (X 0) * (am (sweepT₂ q v₀))⁻¹) :
    ¬ IsUnit Q_γ := by
  intro hu_Qγ
  let am := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
  have hinj : Function.Injective am := IsFractionRing.injective _ _
  have hT₂_ne : sweepT₂ q v₀ ≠ 0 := sweepT₂_ne_zero_of_wronskian hwr
  have hT₂_am_ne : am (sweepT₂ q v₀) ≠ 0 := fun h0 =>
    hT₂_ne (hinj (h0.trans (map_zero am).symm))
  obtain ⟨c_q, hcq_ne, hQγ_C⟩ := exists_eq_C_of_isUnit_mvPoly hu_Qγ
  have hC_sym : φ.symm (am (MvPolynomial.C c_q)) = am (MvPolynomial.C c_q) := by
    have hCa : am (MvPolynomial.C c_q) = algebraMap L _ c_q := by
      rw [IsScalarTower.algebraMap_apply L (MvPolynomial (Fin 2) L), MvPolynomial.algebraMap_eq]
    rw [hCa, AlgEquiv.commutes]
  have hpull' : φ.symm (am Q_γ) = - am (X 0) * (am (sweepT₂ q v₀))⁻¹ := hpull
  rw [hQγ_C, hC_sym] at hpull'
  have hcleared : MvPolynomial.C c_q * sweepT₂ q v₀ = - X 0 := by
    apply hinj
    rw [map_mul, map_neg, hpull', mul_assoc, inv_mul_cancel₀ hT₂_am_ne, mul_one]
  let ev₀ : MvPolynomial (Fin 2) L →ₐ[L] Polynomial L :=
    MvPolynomial.aeval ![(0 : Polynomial L), Polynomial.X]
  have hev₀_eq := congrArg ev₀ hcleared
  have hev₀_C : ev₀ (MvPolynomial.C c_q) = Polynomial.C c_q := by
    dsimp [ev₀]; rw [MvPolynomial.aeval_C, Polynomial.algebraMap_eq]
  have hev₀_T₂ : ev₀ (sweepT₂ q v₀) = q := by
    dsimp [ev₀, sweepT₂]; simp [aeval_const_X_aeval_X1_negRow]
  have hev₀_X0 : ev₀ (X 0) = 0 := by dsimp [ev₀]; simp
  rw [map_mul, hev₀_C, hev₀_T₂, map_neg, hev₀_X0, neg_zero] at hev₀_eq
  have hq0 : q = 0 :=
    (mul_eq_zero.mp hev₀_eq).resolve_left (Polynomial.C_ne_zero.mpr hcq_ne)
  apply hwr
  rw [hq0, Polynomial.derivative_zero, Polynomial.derivative_zero, mul_zero, zero_mul]

theorem not_isUnit_Qgamma_and_linear_W1_of_inv_sweepT2
    {L : Type*} [Field L]
    {p q v₀ : Polynomial L}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (k : ℕ)
    (φ : FractionRing (MvPolynomial (Fin 2) L) ≃ₐ[L] FractionRing (MvPolynomial (Fin 2) L))
    {Q_γ G₀ W₁ : MvPolynomial (Fin 2) L} (hG₀ : G₀ ≠ 0)
    (hφ_w : φ (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 1)) =
      algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) W₁ /
        algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) G₀)
    (hpull :
      let am := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
      φ.symm (am (Q_γ * G₀ ^ k)) = - am (X 0) * (am (sweepT₂ q v₀))⁻¹)
    (hu_Qγ : IsUnit Q_γ) (β : L) (hu_lin : IsUnit (W₁ - MvPolynomial.C β * G₀)) :
    False := by
  let am := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
  have hinj : Function.Injective am := IsFractionRing.injective _ _
  have hC_sym : ∀ c : L, φ.symm (am (MvPolynomial.C c)) = am (MvPolynomial.C c) := fun c => by
    have hCa : am (MvPolynomial.C c) = algebraMap L _ c := by
      rw [IsScalarTower.algebraMap_apply L (MvPolynomial (Fin 2) L), MvPolynomial.algebraMap_eq]
    rw [hCa, AlgEquiv.commutes]
  obtain ⟨c_q, hcq_ne, hQγ_C⟩ := exists_eq_C_of_isUnit_mvPoly hu_Qγ
  obtain ⟨c₁, hc₁_ne, hlin_C⟩ := exists_eq_C_of_isUnit_mvPoly hu_lin
  have hW₁_eq : W₁ = MvPolynomial.C β * G₀ + MvPolynomial.C c₁ := by linear_combination hlin_C
  have hG₀_am : am G₀ ≠ 0 := fun h0 => hG₀ (hinj (h0.trans (map_zero am).symm))
  have hG₀_sym_ne : φ.symm (am G₀) ≠ 0 :=
    fun h0 => hG₀_am (φ.symm.injective (h0.trans (map_zero φ.symm).symm))
  have hG₀_rel : φ.symm (am G₀) * am (X 1 - MvPolynomial.C β) = am (MvPolynomial.C c₁) := by
    have hw_sym : am (X 1) = φ.symm (am W₁) / φ.symm (am G₀) := by
      have h1 := congrArg φ.symm hφ_w
      rwa [φ.symm_apply_apply, map_div₀] at h1
    have hmul : am (X 1) * φ.symm (am G₀) = φ.symm (am W₁) := by
      rw [hw_sym, div_mul_cancel₀ _ hG₀_sym_ne]
    rw [hW₁_eq, map_add, map_mul, map_add, map_mul, hC_sym β, hC_sym c₁] at hmul
    rw [map_sub]
    linear_combination hmul
  have hT₂_am_ne : am (sweepT₂ q v₀) ≠ 0 := fun h0 =>
    sweepT₂_ne_zero_of_wronskian hwr (hinj (h0.trans (map_zero am).symm))
  have hpull' : φ.symm (am (Q_γ * G₀ ^ k)) = - am (X 0) * (am (sweepT₂ q v₀))⁻¹ := hpull
  rw [map_mul, map_mul, map_pow, map_pow, hQγ_C, hC_sym c_q] at hpull'
  have hcleared_am :
      am (MvPolynomial.C (c_q * c₁ ^ k) * sweepT₂ q v₀) =
        am (- X 0 * (X 1 - MvPolynomial.C β) ^ k) := by
    rw [MvPolynomial.C_mul, MvPolynomial.C_pow, map_mul, map_mul, map_pow,
      map_mul, map_neg, map_pow]
    calc am (MvPolynomial.C c_q) * am (MvPolynomial.C c₁) ^ k * am (sweepT₂ q v₀)
        = am (MvPolynomial.C c_q) * (φ.symm (am G₀) * am (X 1 - MvPolynomial.C β)) ^ k *
            am (sweepT₂ q v₀) := by rw [hG₀_rel]
      _ = (am (MvPolynomial.C c_q) * φ.symm (am G₀) ^ k) * am (sweepT₂ q v₀) *
            am (X 1 - MvPolynomial.C β) ^ k := by rw [mul_pow]; ring
      _ = (- am (X 0) * (am (sweepT₂ q v₀))⁻¹) * am (sweepT₂ q v₀) *
            am (X 1 - MvPolynomial.C β) ^ k := by rw [hpull']
      _ = - am (X 0) * am (X 1 - MvPolynomial.C β) ^ k := by
          rw [mul_assoc (- am (X 0)), inv_mul_cancel₀ hT₂_am_ne, mul_one]
  let ev₀ : MvPolynomial (Fin 2) L →ₐ[L] Polynomial L :=
    MvPolynomial.aeval ![(0 : Polynomial L), Polynomial.X]
  have hev₀_eq := congrArg ev₀ (hinj hcleared_am)
  have hev₀_C : ev₀ (MvPolynomial.C (c_q * c₁ ^ k)) = Polynomial.C (c_q * c₁ ^ k) := by
    dsimp [ev₀]; rw [MvPolynomial.aeval_C, Polynomial.algebraMap_eq]
  have hev₀_T₂ : ev₀ (sweepT₂ q v₀) = q := by
    dsimp [ev₀, sweepT₂]; simp [aeval_const_X_aeval_X1_negRow]
  have hev₀_X0 : ev₀ (X 0) = 0 := by dsimp [ev₀]; simp
  have hev₀_rhs : ev₀ (- X 0 * (X 1 - MvPolynomial.C β) ^ k) = 0 := by
    rw [map_mul, map_neg, hev₀_X0, neg_zero, zero_mul]
  rw [hev₀_rhs, map_mul, hev₀_C, hev₀_T₂] at hev₀_eq
  have hq0 : q = 0 :=
    (mul_eq_zero.mp hev₀_eq).resolve_left
      (Polynomial.C_ne_zero.mpr (mul_ne_zero hcq_ne (pow_ne_zero k hc₁_ne)))
  apply hwr
  rw [hq0, Polynomial.derivative_zero, Polynomial.derivative_zero, mul_zero, zero_mul]

theorem isPGL3Cremona_of_R2_one_1001 {L : Type*} [Field L]
    (Ψ : FractionRing (MvPolynomial (Fin 2) L) ≃ₐ[L] FractionRing (MvPolynomial (Fin 2) L))
    (hΨ_inv0 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
        (X 0)) =
      algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
          ((X 0 : MvPolynomial (Fin 2) L) ^ 0 * (X 1) ^ 1) /
        algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
          ((X 0 : MvPolynomial (Fin 2) L) ^ 1 * (X 1) ^ 0))
    (hΨ_inv1 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
        (X 1)) =
      algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) 1 /
        algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
          ((X 0 : MvPolynomial (Fin 2) L) ^ 1 * (X 1) ^ 0)) :
    IsPGL3Cremona Ψ := by
  let am := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
  have hinj : Function.Injective am := IsFractionRing.injective _ _
  have hX0_ne : am (X 0) ≠ 0 :=
    fun h0 => MvPolynomial.X_ne_zero (0 : Fin 2) (hinj (h0.trans (map_zero am).symm))
  have hX1_ne : am (X 1) ≠ 0 :=
    fun h0 => MvPolynomial.X_ne_zero (1 : Fin 2) (hinj (h0.trans (map_zero am).symm))
  have hΨ0_ne : Ψ (am (X 0)) ≠ 0 :=
    fun h0 => hX0_ne (Ψ.injective (h0.trans (map_zero Ψ).symm))
  have h1 : am (X 1) = 1 / Ψ (am (X 0)) := by
    have h := congrArg Ψ hΨ_inv1
    simpa [am, map_div₀] using h
  have hΨ_X0 : Ψ (am (X 0)) = am 1 / am (X 1) := by
    have hmul : am (X 1) * Ψ (am (X 0)) = 1 := by
      rw [h1, one_div_mul_cancel hΨ0_ne]
    rw [map_one, one_div]
    exact mul_left_cancel₀ hX1_ne (hmul.trans (mul_inv_cancel₀ hX1_ne).symm)
  have h0 : am (X 0) = Ψ (am (X 1)) / Ψ (am (X 0)) := by
    have h := congrArg Ψ hΨ_inv0
    simpa [am, map_div₀] using h
  have hΨ_X1 : Ψ (am (X 1)) = am (X 0) / am (X 1) := by
    calc Ψ (am (X 1)) = (Ψ (am (X 1)) / Ψ (am (X 0))) * Ψ (am (X 0)) := by
          rw [div_mul_cancel₀ _ hΨ0_ne]
      _ = am (X 0) * (am 1 / am (X 1)) := by rw [← h0, hΨ_X0]
      _ = am (X 0) / am (X 1) := by rw [map_one, mul_one_div]
  refine ⟨0, 0, 1, 1, 0, 0, 0, 1, 0, by norm_num, ?_, ?_⟩
  · simpa [am] using hΨ_X0
  · simpa [am] using hΨ_X1

theorem isPGL3Cremona_of_R2_one_0110 {L : Type*} [Field L]
    (Ψ : FractionRing (MvPolynomial (Fin 2) L) ≃ₐ[L] FractionRing (MvPolynomial (Fin 2) L))
    (hΨ_inv0 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
        (X 0)) =
      algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
          ((X 0 : MvPolynomial (Fin 2) L) ^ 1 * (X 1) ^ 0) /
        algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
          ((X 0 : MvPolynomial (Fin 2) L) ^ 0 * (X 1) ^ 1))
    (hΨ_inv1 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
        (X 1)) =
      algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) 1 /
        algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
          ((X 0 : MvPolynomial (Fin 2) L) ^ 0 * (X 1) ^ 1)) :
    IsPGL3Cremona Ψ := by
  let am := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
  have hinj : Function.Injective am := IsFractionRing.injective _ _
  have hX1_ne : am (X 1) ≠ 0 :=
    fun h0 => MvPolynomial.X_ne_zero (1 : Fin 2) (hinj (h0.trans (map_zero am).symm))
  have hΨ1_ne : Ψ (am (X 1)) ≠ 0 :=
    fun h0 => hX1_ne (Ψ.injective (h0.trans (map_zero Ψ).symm))
  have h1 : am (X 1) = 1 / Ψ (am (X 1)) := by
    have h := congrArg Ψ hΨ_inv1
    simpa [am, map_div₀] using h
  have hΨ_X1 : Ψ (am (X 1)) = am 1 / am (X 1) := by
    have hmul : am (X 1) * Ψ (am (X 1)) = 1 := by
      nth_rw 1 [h1]
      exact one_div_mul_cancel hΨ1_ne
    rw [map_one, one_div]
    exact mul_left_cancel₀ hX1_ne (hmul.trans (mul_inv_cancel₀ hX1_ne).symm)
  have h0 : am (X 0) = Ψ (am (X 0)) / Ψ (am (X 1)) := by
    have h := congrArg Ψ hΨ_inv0
    simpa [am, map_div₀] using h
  have hΨ_X0 : Ψ (am (X 0)) = am (X 0) / am (X 1) := by
    calc Ψ (am (X 0)) = (Ψ (am (X 0)) / Ψ (am (X 1))) * Ψ (am (X 1)) := by
          rw [div_mul_cancel₀ _ hΨ1_ne]
      _ = am (X 0) * (am 1 / am (X 1)) := by rw [← h0, hΨ_X1]
      _ = am (X 0) / am (X 1) := by rw [map_one, mul_one_div]
  refine ⟨1, 0, 0, 0, 0, 1, 0, 1, 0, by norm_num, ?_, ?_⟩
  · simpa [am] using hΨ_X0
  · simpa [am] using hΨ_X1

theorem prime_pow_dvd_Qgamma_of_R2_one_deg_u0_zero
    {L : Type*} [Field L]
    {p_a p_b r_a r_b d m_uv : ℕ}
    (hp_a : 1 ≤ p_a) (hp_b : 1 ≤ p_b) (hr_a : 1 ≤ r_a)
    (hd : 3 ≤ d) (hm_pos : 1 ≤ m_uv) (hm_lt : m_uv < d)
    (hunimod : (p_a : ℤ) * (r_b : ℤ) - (p_b : ℤ) * (r_a : ℤ) = 1 ∨
      (p_a : ℤ) * (r_b : ℤ) - (p_b : ℤ) * (r_a : ℤ) = -1)
    {c_u : L} (hc_u : c_u ≠ 0)
    {F_a F_b G₀ G₂ Q_γ B_g B_v B_p₀ : MvPolynomial (Fin 2) L}
    (hsq_a : Squarefree F_a) (hsq_b : Squarefree F_b) (hnu_b : ¬ IsUnit F_b)
    (hFb_ne : F_b ≠ 0) (hG₀_ne : G₀ ≠ 0) (hG₂_ne : G₂ ≠ 0) (hQγ_ne : Q_γ ≠ 0)
    (hrel_ab : IsRelPrime F_a F_b)
    (hrel_G_Bg : IsRelPrime G₀ B_g)
    (hrel_G_Bv : IsRelPrime G₀ B_v)
    (hrel_G_Bp₀ : IsRelPrime G₀ B_p₀)
    (hM_eq : F_a ^ p_a * F_b ^ p_b = G₀ ^ (d - m_uv) * G₂)
    (hstar1 : G₂ * B_g = (F_a ^ r_a * F_b ^ r_b) * B_v - MvPolynomial.C c_u * G₀ ^ m_uv)
    (hBu_Qγ : MvPolynomial.C c_u * Q_γ + (F_a ^ r_a * F_b ^ r_b) = G₂ * B_p₀)
    (hQγ_dvd_G : Q_γ ∣ G₀ ^ m_uv)
    {σ : MvPolynomial (Fin 2) L} (hσ : Irreducible σ) (hσ_Fa : σ ∣ F_a) :
    σ ^ r_a ∣ Q_γ := by
  have hCu_unit : IsUnit (MvPolynomial.C c_u : MvPolynomial (Fin 2) L) :=
    (Units.map MvPolynomial.C.toMonoidHom (Units.mk0 c_u hc_u)).isUnit
  obtain ⟨a₁, G₀', hG₀_eq, hnσG₀'⟩ := exists_pow_mul_not_dvd_mvPoly hσ hG₀_ne
  obtain ⟨b₁, G₂', hG₂_eq, hnσG₂'⟩ := exists_pow_mul_not_dvd_mvPoly hσ hG₂_ne
  obtain ⟨q_g, Q_γ', hQγ_eq, hnσQγ'⟩ := exists_pow_mul_not_dvd_mvPoly hσ hQγ_ne
  rcases hσ_Fa with ⟨S_a, hFa_eq⟩
  have hnσSa : ¬ (σ ∣ S_a) := fun ⟨K₀, hK₀⟩ =>
    hσ.not_isUnit (hsq_a σ ⟨K₀, by rw [hFa_eq, hK₀]; ring⟩)
  have hnσFb : ¬ (σ ∣ F_b) := fun hd => hσ.not_isUnit (hrel_ab ⟨S_a, hFa_eq⟩ hd)
  have hab₁_eq : (d - m_uv) * a₁ + b₁ = p_a := by
    have h1 : σ ^ p_a * (S_a ^ p_a * F_b ^ p_b) =
        σ ^ ((d - m_uv) * a₁ + b₁) * (G₀' ^ (d - m_uv) * G₂') := by
      calc σ ^ p_a * (S_a ^ p_a * F_b ^ p_b) = F_a ^ p_a * F_b ^ p_b := by
            rw [hFa_eq, mul_pow]; ring
        _ = G₀ ^ (d - m_uv) * G₂ := hM_eq
        _ = (σ ^ a₁ * G₀') ^ (d - m_uv) * (σ ^ b₁ * G₂') := by rw [hG₀_eq, hG₂_eq]
        _ = σ ^ ((d - m_uv) * a₁ + b₁) * (G₀' ^ (d - m_uv) * G₂') := by
              rw [mul_pow, ← pow_mul, pow_add, mul_comm a₁ (d - m_uv)]; ring
    have hnL : ¬ (σ ∣ S_a ^ p_a * F_b ^ p_b) := fun hd =>
      (hσ.prime.dvd_or_dvd hd).elim
        (fun h => hnσSa (hσ.prime.dvd_of_dvd_pow h))
        (fun h => hnσFb (hσ.prime.dvd_of_dvd_pow h))
    have hnR : ¬ (σ ∣ G₀' ^ (d - m_uv) * G₂') := fun hd =>
      (hσ.prime.dvd_or_dvd hd).elim
        (fun h => hnσG₀' (hσ.prime.dvd_of_dvd_pow h)) hnσG₂'
    exact (pow_mul_not_dvd_unique_mvPoly hσ hnL hnR h1).symm
  have ha₁_pos : 1 ≤ a₁ := by
    by_contra ha0
    have ha₁0 : a₁ = 0 := by omega
    rw [ha₁0, pow_zero, one_mul] at hG₀_eq
    have hb₁_pos : 1 ≤ b₁ := by
      have hb_eq : b₁ = p_a := by simpa [ha₁0] using hab₁_eq
      omega
    have hσ_G₂ : σ ∣ G₂ := by
      rw [hG₂_eq, show b₁ = 1 + (b₁ - 1) by omega, pow_add, pow_one, mul_assoc]
      exact dvd_mul_right σ _
    have hσ_Ra : σ ∣ F_a ^ r_a * F_b ^ r_b := by
      rw [hFa_eq, show r_a = 1 + (r_a - 1) by omega, pow_add, pow_one]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ⟨S_a, rfl⟩ _) _
    have hσ_CuQ : σ ∣ MvPolynomial.C c_u * Q_γ := by
      have hsub : MvPolynomial.C c_u * Q_γ = G₂ * B_p₀ - (F_a ^ r_a * F_b ^ r_b) := by
        linear_combination hBu_Qγ
      rw [hsub]
      exact dvd_sub (dvd_mul_of_dvd_left hσ_G₂ _) hσ_Ra
    have hσ_Qγ : σ ∣ Q_γ :=
      (hσ.prime.dvd_or_dvd hσ_CuQ).resolve_left
        (fun hd => hσ.not_isUnit (isUnit_of_dvd_unit hd hCu_unit))
    exact hnσG₀' (hG₀_eq ▸ hσ.prime.dvd_of_dvd_pow (dvd_trans hσ_Qγ hQγ_dvd_G))
  have hσ_G₀ : σ ∣ G₀ := by
    rw [hG₀_eq, show a₁ = 1 + (a₁ - 1) by omega, pow_add, pow_one, mul_assoc]
    exact dvd_mul_right σ _
  have hnσBg : ¬ (σ ∣ B_g) := fun hd => hσ.not_isUnit (hrel_G_Bg hσ_G₀ hd)
  have hnσBv : ¬ (σ ∣ B_v) := fun hd => hσ.not_isUnit (hrel_G_Bv hσ_G₀ hd)
  have hnσBp₀ : ¬ (σ ∣ B_p₀) := fun hd => hσ.not_isUnit (hrel_G_Bp₀ hσ_G₀ hd)
  by_cases hq_ge : r_a ≤ q_g
  · rw [hQγ_eq, show q_g = r_a + (q_g - r_a) by omega, pow_add, mul_assoc]
    exact dvd_mul_right (σ ^ r_a) _
  exfalso
  have hq_lt : q_g < r_a := by omega
  -- Step 1: `pow_mul_not_dvd_add_min_two_mvPoly` on `C c_u Q_γ + (- G₂ B_{p₀}) = - R₁_F` forces `q_g = b₁ < r_a`
  have hq_eq_b₁ : q_g = b₁ := by
    have hA : MvPolynomial.C c_u * Q_γ = σ ^ q_g * (MvPolynomial.C c_u * Q_γ') := by
      rw [hQγ_eq]; ring
    have hnA : ¬ (σ ∣ MvPolynomial.C c_u * Q_γ') := fun hd =>
      (hσ.prime.dvd_or_dvd hd).elim
        (fun h => hσ.not_isUnit (isUnit_of_dvd_unit h hCu_unit)) hnσQγ'
    have hB : - (G₂ * B_p₀) = σ ^ b₁ * (- (G₂' * B_p₀)) := by rw [hG₂_eq]; ring
    have hnB : ¬ (σ ∣ - (G₂' * B_p₀)) := fun hd =>
      (hσ.prime.dvd_or_dvd (dvd_neg.mp hd)).elim hnσG₂' hnσBp₀
    have hC : - (F_a ^ r_a * F_b ^ r_b) = σ ^ r_a * (- (S_a ^ r_a * F_b ^ r_b)) := by
      rw [hFa_eq, mul_pow]; ring
    have hnC : ¬ (σ ∣ - (S_a ^ r_a * F_b ^ r_b)) := fun hd =>
      (hσ.prime.dvd_or_dvd (dvd_neg.mp hd)).elim
        (fun h => hnσSa (hσ.prime.dvd_of_dvd_pow h))
        (fun h => hnσFb (hσ.prime.dvd_of_dvd_pow h))
    have hsum : MvPolynomial.C c_u * Q_γ + (- (G₂ * B_p₀)) = - (F_a ^ r_a * F_b ^ r_b) := by
      linear_combination hBu_Qγ
    have hmin := pow_mul_not_dvd_add_min_two_mvPoly hσ hA hnA hB hnB hC hnC hsum
    omega
  -- Step 2: `pow_mul_not_dvd_add_min_two_mvPoly` on `G₂ B_g + C c_u G₀^{m_uv} = R₁_F B_v` forces `b₁ = m_uv * a₁`
  have hb₁_eq_ma₁ : b₁ = m_uv * a₁ := by
    have hA : G₂ * B_g = σ ^ b₁ * (G₂' * B_g) := by rw [hG₂_eq]; ring
    have hnA : ¬ (σ ∣ G₂' * B_g) := fun hd => (hσ.prime.dvd_or_dvd hd).elim hnσG₂' hnσBg
    have hB : MvPolynomial.C c_u * G₀ ^ m_uv =
        σ ^ (m_uv * a₁) * (MvPolynomial.C c_u * G₀' ^ m_uv) := by
      rw [hG₀_eq, mul_pow, ← pow_mul, mul_comm a₁ m_uv]; ring
    have hnB : ¬ (σ ∣ MvPolynomial.C c_u * G₀' ^ m_uv) := fun hd =>
      (hσ.prime.dvd_or_dvd hd).elim
        (fun h => hσ.not_isUnit (isUnit_of_dvd_unit h hCu_unit))
        (fun h => hnσG₀' (hσ.prime.dvd_of_dvd_pow h))
    have hC : (F_a ^ r_a * F_b ^ r_b) * B_v =
        σ ^ r_a * (S_a ^ r_a * F_b ^ r_b * B_v) := by
      rw [hFa_eq, mul_pow]; ring
    have hnC : ¬ (σ ∣ S_a ^ r_a * F_b ^ r_b * B_v) := fun hd =>
      (hσ.prime.dvd_or_dvd hd).elim
        (fun h1 => (hσ.prime.dvd_or_dvd h1).elim
          (fun h => hnσSa (hσ.prime.dvd_of_dvd_pow h))
          (fun h => hnσFb (hσ.prime.dvd_of_dvd_pow h))) hnσBv
    have hsum : G₂ * B_g + MvPolynomial.C c_u * G₀ ^ m_uv = (F_a ^ r_a * F_b ^ r_b) * B_v := by
      linear_combination hstar1
    have hmin := pow_mul_not_dvd_add_min_two_mvPoly hσ hA hnA hB hnB hC hnC hsum
    omega
  have hp_a_eq : p_a = d * a₁ := by
    have hsplit : (d - m_uv) * a₁ + m_uv * a₁ = d * a₁ := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hm_lt)]
    omega
  have hr_a_gt : m_uv * a₁ < r_a := by omega
  have hr_a_ge2 : 2 ≤ r_a := by
    have hma_ge1 : 1 ≤ m_uv * a₁ := Nat.mul_le_mul hm_pos ha₁_pos
    omega
  have hr_b_pos : 1 ≤ r_b := by
    rcases Nat.eq_zero_or_pos r_b with rfl | hpos
    · exfalso
      have hge2 : 2 ≤ p_b * r_a := by
        calc 2 = 1 * 2 := rfl
          _ ≤ p_b * r_a := Nat.mul_le_mul hp_b hr_a_ge2
      have hz : - ((p_b * r_a : ℕ) : ℤ) = 1 ∨ - ((p_b * r_a : ℕ) : ℤ) = -1 := by
        simpa [Nat.cast_mul] using hunimod
      omega
    · exact hpos
  -- Step 3: Pick an irreducible factor `τ ∣ F_b` and analyze `(star1)` at `τ`
  obtain ⟨τ, hτ, hτ_Fb⟩ := WfDvdMonoid.exists_irreducible_factor hnu_b hFb_ne
  obtain ⟨a₂, G₀₂, hG₀₂_eq, hnτG₀₂⟩ := exists_pow_mul_not_dvd_mvPoly hτ hG₀_ne
  obtain ⟨b₂, G₂₂, hG₂₂_eq, hnτG₂₂⟩ := exists_pow_mul_not_dvd_mvPoly hτ hG₂_ne
  rcases hτ_Fb with ⟨S_b, hFb_eq⟩
  have hnτSb : ¬ (τ ∣ S_b) := fun ⟨K₀, hK₀⟩ =>
    hτ.not_isUnit (hsq_b τ ⟨K₀, by rw [hFb_eq, hK₀]; ring⟩)
  have hnτFa : ¬ (τ ∣ F_a) := fun hd => hτ.not_isUnit (hrel_ab hd ⟨S_b, hFb_eq⟩)
  have hab₂_eq : (d - m_uv) * a₂ + b₂ = p_b := by
    have h1 : τ ^ p_b * (F_a ^ p_a * S_b ^ p_b) =
        τ ^ ((d - m_uv) * a₂ + b₂) * (G₀₂ ^ (d - m_uv) * G₂₂) := by
      calc τ ^ p_b * (F_a ^ p_a * S_b ^ p_b) = F_a ^ p_a * F_b ^ p_b := by
            rw [hFb_eq, mul_pow]; ring
        _ = G₀ ^ (d - m_uv) * G₂ := hM_eq
        _ = (τ ^ a₂ * G₀₂) ^ (d - m_uv) * (τ ^ b₂ * G₂₂) := by rw [hG₀₂_eq, hG₂₂_eq]
        _ = τ ^ ((d - m_uv) * a₂ + b₂) * (G₀₂ ^ (d - m_uv) * G₂₂) := by
              rw [mul_pow, ← pow_mul, pow_add, mul_comm a₂ (d - m_uv)]; ring
    have hnL : ¬ (τ ∣ F_a ^ p_a * S_b ^ p_b) := fun hd =>
      (hτ.prime.dvd_or_dvd hd).elim
        (fun h => hnτFa (hτ.prime.dvd_of_dvd_pow h))
        (fun h => hnτSb (hτ.prime.dvd_of_dvd_pow h))
    have hnR : ¬ (τ ∣ G₀₂ ^ (d - m_uv) * G₂₂) := fun hd =>
      (hτ.prime.dvd_or_dvd hd).elim
        (fun h => hnτG₀₂ (hτ.prime.dvd_of_dvd_pow h)) hnτG₂₂
    exact (pow_mul_not_dvd_unique_mvPoly hτ hnL hnR h1).symm
  have ha₂_pos : 1 ≤ a₂ := by
    by_contra ha0
    have ha₂0 : a₂ = 0 := by omega
    rw [ha₂0, pow_zero, one_mul] at hG₀₂_eq
    have hb₂_pos : 1 ≤ b₂ := by
      have hb_eq : b₂ = p_b := by simpa [ha₂0] using hab₂_eq
      omega
    have hτ_G₂ : τ ∣ G₂ := by
      rw [hG₂₂_eq, show b₂ = 1 + (b₂ - 1) by omega, pow_add, pow_one, mul_assoc]
      exact dvd_mul_right τ _
    have hτ_Rb : τ ∣ F_a ^ r_a * F_b ^ r_b := by
      rw [hFb_eq, show r_b = 1 + (r_b - 1) by omega, pow_add, pow_one]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left ⟨S_b, rfl⟩ _) _
    have hτ_CuQ : τ ∣ MvPolynomial.C c_u * Q_γ := by
      have hsub : MvPolynomial.C c_u * Q_γ = G₂ * B_p₀ - (F_a ^ r_a * F_b ^ r_b) := by
        linear_combination hBu_Qγ
      rw [hsub]
      exact dvd_sub (dvd_mul_of_dvd_left hτ_G₂ _) hτ_Rb
    have hτ_Qγ : τ ∣ Q_γ :=
      (hτ.prime.dvd_or_dvd hτ_CuQ).resolve_left
        (fun hd => hτ.not_isUnit (isUnit_of_dvd_unit hd hCu_unit))
    exact hnτG₀₂ (hG₀₂_eq ▸ hτ.prime.dvd_of_dvd_pow (dvd_trans hτ_Qγ hQγ_dvd_G))
  have hτ_G₀ : τ ∣ G₀ := by
    rw [hG₀₂_eq, show a₂ = 1 + (a₂ - 1) by omega, pow_add, pow_one, mul_assoc]
    exact dvd_mul_right τ _
  have hnτBg : ¬ (τ ∣ B_g) := fun hd => hτ.not_isUnit (hrel_G_Bg hτ_G₀ hd)
  have hnτBv : ¬ (τ ∣ B_v) := fun hd => hτ.not_isUnit (hrel_G_Bv hτ_G₀ hd)
  have hA₂ : G₂ * B_g = τ ^ b₂ * (G₂₂ * B_g) := by rw [hG₂₂_eq]; ring
  have hnA₂ : ¬ (τ ∣ G₂₂ * B_g) := fun hd => (hτ.prime.dvd_or_dvd hd).elim hnτG₂₂ hnτBg
  have hB₂ : MvPolynomial.C c_u * G₀ ^ m_uv =
      τ ^ (m_uv * a₂) * (MvPolynomial.C c_u * G₀₂ ^ m_uv) := by
    rw [hG₀₂_eq, mul_pow, ← pow_mul, mul_comm a₂ m_uv]; ring
  have hnB₂ : ¬ (τ ∣ MvPolynomial.C c_u * G₀₂ ^ m_uv) := fun hd =>
    (hτ.prime.dvd_or_dvd hd).elim
      (fun h => hτ.not_isUnit (isUnit_of_dvd_unit h hCu_unit))
      (fun h => hnτG₀₂ (hτ.prime.dvd_of_dvd_pow h))
  have hC₂ : (F_a ^ r_a * F_b ^ r_b) * B_v =
      τ ^ r_b * (F_a ^ r_a * S_b ^ r_b * B_v) := by
    rw [hFb_eq, mul_pow]; ring
  have hnC₂ : ¬ (τ ∣ F_a ^ r_a * S_b ^ r_b * B_v) := fun hd =>
    (hτ.prime.dvd_or_dvd hd).elim
      (fun h1 => (hτ.prime.dvd_or_dvd h1).elim
        (fun h => hnτFa (hτ.prime.dvd_of_dvd_pow h))
        (fun h => hnτSb (hτ.prime.dvd_of_dvd_pow h))) hnτBv
  have hsum₂ : G₂ * B_g + MvPolynomial.C c_u * G₀ ^ m_uv = (F_a ^ r_a * F_b ^ r_b) * B_v := by
    linear_combination hstar1
  have hmin₂ := pow_mul_not_dvd_add_min_two_mvPoly hτ hA₂ hnA₂ hB₂ hnB₂ hC₂ hnC₂ hsum₂
  rcases hmin₂ with ⟨hb₂_eq, _⟩ | ⟨hb₂_eq, hlt₂⟩ | ⟨hma₂_eq, hlt₂⟩
  · have hp_b_eq : p_b = d * a₂ := by
      have hsplit : (d - m_uv) * a₂ + m_uv * a₂ = d * a₂ := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hm_lt)]
      omega
    have hdiv_d : (p_a : ℤ) * (r_b : ℤ) - (p_b : ℤ) * (r_a : ℤ) =
        (d : ℤ) * ((a₁ : ℤ) * (r_b : ℤ) - (a₂ : ℤ) * (r_a : ℤ)) := by
      rw [hp_a_eq, hp_b_eq]; push_cast; ring
    let k_z : ℤ := (a₁ : ℤ) * (r_b : ℤ) - (a₂ : ℤ) * (r_a : ℤ)
    change (p_a : ℤ) * (r_b : ℤ) - (p_b : ℤ) * (r_a : ℤ) = (d : ℤ) * k_z at hdiv_d
    have hd_z : (3 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd
    have hnot_1 : (d : ℤ) * k_z ≠ 1 ∧ (d : ℤ) * k_z ≠ -1 := by
      rcases lt_trichotomy k_z 0 with hk_neg | hk0 | hk_pos
      · have hle : (d : ℤ) * k_z ≤ -3 := by
          have h1 : (1 : ℤ) ≤ -k_z := by omega
          have h2 : (3 : ℤ) ≤ (d : ℤ) * (-k_z) := by
            calc (3 : ℤ) = 3 * 1 := by ring
              _ ≤ (d : ℤ) * (-k_z) := Int.mul_le_mul hd_z h1 (by omega) (by omega)
          have h3 : (d : ℤ) * (-k_z) = - ((d : ℤ) * k_z) := by ring
          omega
        omega
      · rw [hk0, mul_zero]; decide
      · have hge : (3 : ℤ) ≤ (d : ℤ) * k_z := by
          have h1 : (1 : ℤ) ≤ k_z := by omega
          calc (3 : ℤ) = 3 * 1 := by ring
            _ ≤ (d : ℤ) * k_z := Int.mul_le_mul hd_z h1 (by omega) (by omega)
        omega
    rcases hunimod with hu1 | hum1
    · exact hnot_1.1 (hdiv_d.symm.trans hu1)
    · exact hnot_1.2 (hdiv_d.symm.trans hum1)
  · have hpb_z : (p_b : ℤ) = ((d : ℤ) - (m_uv : ℤ)) * (a₂ : ℤ) + (r_b : ℤ) := by
      have h1 : ((d - m_uv : ℕ) : ℤ) = (d : ℤ) - (m_uv : ℤ) := Nat.cast_sub (le_of_lt hm_lt)
      have h2 : (p_b : ℤ) = (((d - m_uv) * a₂ + r_b : ℕ) : ℤ) := by congr 1; omega
      rw [h2, Nat.cast_add, Nat.cast_mul, h1]
    have hpa_z : (p_a : ℤ) = (d : ℤ) * (a₁ : ℤ) := by rw [hp_a_eq]; push_cast; ring
    have hid : (p_b : ℤ) * (r_a : ℤ) - (p_a : ℤ) * (r_b : ℤ) =
        (p_b : ℤ) * ((r_a : ℤ) - (m_uv : ℤ) * (a₁ : ℤ)) +
          ((d : ℤ) - (m_uv : ℤ)) * (a₁ : ℤ) * ((m_uv : ℤ) * (a₂ : ℤ) - (r_b : ℤ)) := by
      rw [hpa_z, hpb_z]; ring
    have h1_ge : (1 : ℤ) ≤ (p_b : ℤ) := by exact_mod_cast hp_b
    have h2_ge : (1 : ℤ) ≤ (r_a : ℤ) - (m_uv : ℤ) * (a₁ : ℤ) := by
      have hz : ((m_uv * a₁ + 1 : ℕ) : ℤ) ≤ (r_a : ℤ) := by exact_mod_cast hr_a_gt
      push_cast at hz; omega
    have hdm_ge : (1 : ℤ) ≤ (d : ℤ) - (m_uv : ℤ) := by
      have hz : ((m_uv + 1 : ℕ) : ℤ) ≤ (d : ℤ) := by exact_mod_cast hm_lt
      push_cast at hz; omega
    have ha1z : (1 : ℤ) ≤ (a₁ : ℤ) := by exact_mod_cast ha₁_pos
    have h3_ge : (1 : ℤ) ≤ ((d : ℤ) - (m_uv : ℤ)) * (a₁ : ℤ) :=
      calc (1 : ℤ) = 1 * 1 := rfl
        _ ≤ ((d : ℤ) - (m_uv : ℤ)) * (a₁ : ℤ) :=
            Int.mul_le_mul hdm_ge ha1z (by omega) (by omega)
    have h4_ge : (1 : ℤ) ≤ (m_uv : ℤ) * (a₂ : ℤ) - (r_b : ℤ) := by
      have : r_b + 1 ≤ m_uv * a₂ := by omega
      have hz : ((r_b + 1 : ℕ) : ℤ) ≤ ((m_uv * a₂ : ℕ) : ℤ) := by exact_mod_cast this
      push_cast at hz; omega
    have ht1 : (1 : ℤ) ≤ (p_b : ℤ) * ((r_a : ℤ) - (m_uv : ℤ) * (a₁ : ℤ)) :=
      calc (1 : ℤ) = 1 * 1 := rfl
        _ ≤ _ := Int.mul_le_mul h1_ge h2_ge (by omega) (by omega)
    have ht2 : (1 : ℤ) ≤
        ((d : ℤ) - (m_uv : ℤ)) * (a₁ : ℤ) * ((m_uv : ℤ) * (a₂ : ℤ) - (r_b : ℤ)) :=
      calc (1 : ℤ) = 1 * 1 := rfl
        _ ≤ _ := Int.mul_le_mul h3_ge h4_ge (by omega) (by omega)
    have hdiff_ge2 : (2 : ℤ) ≤ (p_b : ℤ) * (r_a : ℤ) - (p_a : ℤ) * (r_b : ℤ) := by omega
    have hneg : (p_a : ℤ) * (r_b : ℤ) - (p_b : ℤ) * (r_a : ℤ) =
        - ((p_b : ℤ) * (r_a : ℤ) - (p_a : ℤ) * (r_b : ℤ)) := by ring
    rcases hunimod with hu1 | hum1 <;> omega
  · have hpb_z : (p_b : ℤ) = ((d : ℤ) - (m_uv : ℤ)) * (a₂ : ℤ) + (b₂ : ℤ) := by
      have h1 : ((d - m_uv : ℕ) : ℤ) = (d : ℤ) - (m_uv : ℤ) := Nat.cast_sub (le_of_lt hm_lt)
      have h2 : (p_b : ℤ) = (((d - m_uv) * a₂ + b₂ : ℕ) : ℤ) := by congr 1; omega
      rw [h2, Nat.cast_add, Nat.cast_mul, h1]
    have hpa_z : (p_a : ℤ) = (d : ℤ) * (a₁ : ℤ) := by rw [hp_a_eq]; push_cast; ring
    have hrb_z : (r_b : ℤ) = (m_uv : ℤ) * (a₂ : ℤ) := by rw [← hma₂_eq]; push_cast; ring
    have hid : (p_b : ℤ) * (r_a : ℤ) - (p_a : ℤ) * (r_b : ℤ) =
        (d : ℤ) * (a₂ : ℤ) * ((r_a : ℤ) - (m_uv : ℤ) * (a₁ : ℤ)) +
          ((b₂ : ℤ) - (m_uv : ℤ) * (a₂ : ℤ)) * (r_a : ℤ) := by
      rw [hpa_z, hpb_z, hrb_z]; ring
    have hdz : (3 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd
    have ha2z : (1 : ℤ) ≤ (a₂ : ℤ) := by exact_mod_cast ha₂_pos
    have hda2 : (3 : ℤ) ≤ (d : ℤ) * (a₂ : ℤ) :=
      calc (3 : ℤ) = 3 * 1 := rfl
        _ ≤ _ := Int.mul_le_mul hdz ha2z (by omega) (by omega)
    have hra_sub : (1 : ℤ) ≤ (r_a : ℤ) - (m_uv : ℤ) * (a₁ : ℤ) := by
      have hz : ((m_uv * a₁ + 1 : ℕ) : ℤ) ≤ (r_a : ℤ) := by exact_mod_cast hr_a_gt
      push_cast at hz; omega
    have hb2_sub : (1 : ℤ) ≤ (b₂ : ℤ) - (m_uv : ℤ) * (a₂ : ℤ) := by
      have : m_uv * a₂ + 1 ≤ b₂ := by omega
      have hz : ((m_uv * a₂ + 1 : ℕ) : ℤ) ≤ (b₂ : ℤ) := by exact_mod_cast this
      push_cast at hz; omega
    have hraz : (2 : ℤ) ≤ (r_a : ℤ) := by exact_mod_cast hr_a_ge2
    have ht1 : (3 : ℤ) ≤ (d : ℤ) * (a₂ : ℤ) * ((r_a : ℤ) - (m_uv : ℤ) * (a₁ : ℤ)) :=
      calc (3 : ℤ) = 3 * 1 := rfl
        _ ≤ _ := Int.mul_le_mul hda2 hra_sub (by omega) (by omega)
    have ht2 : (2 : ℤ) ≤ ((b₂ : ℤ) - (m_uv : ℤ) * (a₂ : ℤ)) * (r_a : ℤ) :=
      calc (2 : ℤ) = 1 * 2 := rfl
        _ ≤ _ := Int.mul_le_mul hb2_sub hraz (by omega) (by omega)
    have hneg : (p_a : ℤ) * (r_b : ℤ) - (p_b : ℤ) * (r_a : ℤ) =
        - ((p_b : ℤ) * (r_a : ℤ) - (p_a : ℤ) * (r_b : ℤ)) := by ring
    rcases hunimod with hu1 | hum1 <;> omega

theorem pderiv_map_mvPoly_negRow {K L : Type*} [CommRing K] [CommRing L] (iKL : K →+* L)
    (i : Fin 2) (P : MvPolynomial (Fin 2) K) :
    MvPolynomial.pderiv i (MvPolynomial.map iKL P) = MvPolynomial.map iKL (MvPolynomial.pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.map_C, pderiv_C, pderiv_C, map_zero]
  | add P₁ P₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂, map_add, map_add]
  | mul_X P₁ j ih =>
    rw [map_mul, MvPolynomial.map_X, Derivation.leibniz, Derivation.leibniz, map_add,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, map_mul, map_mul, MvPolynomial.map_X, ih]
    by_cases hij : j = i
    · subst hij; simp [pderiv_X]
    · simp [pderiv_X, hij]

theorem map_aeval_X_poly_negRow {K L : Type*} [CommRing K] [CommRing L] (iKL : K →+* L)
    (j : Fin 2) (f : Polynomial K) :
    MvPolynomial.map iKL (Polynomial.aeval (X j : MvPolynomial (Fin 2) K) f) =
      Polynomial.aeval (X j : MvPolynomial (Fin 2) L) (f.map iKL) := by
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂, Polynomial.map_add, map_add]
  | monomial n c =>
    rw [Polynomial.aeval_monomial, Polynomial.map_monomial, Polynomial.aeval_monomial]
    simp [MvPolynomial.algebraMap_eq]

theorem zpow_sub_natCast_mul_eq_div
    {L : Type*} [Field L] {x y : FractionRing (MvPolynomial (Fin 2) L)}
    (hx : x ≠ 0) (hy : y ≠ 0) {p₁ p₂ r₁ r₂ : ℕ} {α β : ℤ}
    (hα : α = (r₁ : ℤ) - (p₁ : ℤ)) (hβ : β = (r₂ : ℤ) - (p₂ : ℤ)) :
    x ^ α * y ^ β = (x ^ r₁ * y ^ r₂) / (x ^ p₁ * y ^ p₂) := by
  rw [hα, hβ, zpow_sub₀ hx, zpow_sub₀ hy, zpow_natCast, zpow_natCast, zpow_natCast, zpow_natCast]
  exact div_mul_div_comm (x ^ r₁) (x ^ p₁) (y ^ r₂) (y ^ p₂)

theorem not_boundary_unit_exp_of_R2_one_deg_u0_zero
    {L : Type*} [Field L] {d m_uv r : ℕ} (hm_pos : 1 ≤ m_uv) (hm_lt : m_uv < d) (hr : 1 ≤ r)
    {c_u : L} (hc_u_ne : c_u ≠ 0)
    {F_u F_other G₀ G₂ Q_γ B_g B_v B_p₀ : MvPolynomial (Fin 2) L}
    (hsq_u : Squarefree F_u) (hnu_u : ¬ IsUnit F_u) (hFu_ne : F_u ≠ 0)
    (hG₀ : G₀ ≠ 0) (hG₂_ne : G₂ ≠ 0) (hrel_G_Bg : IsRelPrime G₀ B_g)
    (hM : F_u = G₀ ^ (d - m_uv) * G₂)
    (hstar : G₂ * B_g = (F_u ^ r * F_other) * B_v - MvPolynomial.C c_u * G₀ ^ m_uv)
    (hBu : MvPolynomial.C c_u * Q_γ + (F_u ^ r * F_other) = G₂ * B_p₀)
    (hQγ_G : Q_γ ∣ G₀ ^ m_uv) : False := by
  have hCu_unit : IsUnit (MvPolynomial.C c_u : MvPolynomial (Fin 2) L) :=
    (Units.map MvPolynomial.C.toMonoidHom (Units.mk0 c_u hc_u_ne)).isUnit
  obtain ⟨τ, hτ, S, hFu_eq⟩ := WfDvdMonoid.exists_irreducible_factor hnu_u hFu_ne
  obtain ⟨a, G₀', hG₀_eq, hnτG₀'⟩ := exists_pow_mul_not_dvd_mvPoly hτ hG₀
  obtain ⟨b, G₂', hG₂_eq, hnτG₂'⟩ := exists_pow_mul_not_dvd_mvPoly hτ hG₂_ne
  have hnτS : ¬ (τ ∣ S) := fun ⟨K₀, hK₀⟩ => hτ.not_isUnit (hsq_u τ ⟨K₀, by rw [hFu_eq, hK₀]; ring⟩)
  have hab : (d - m_uv) * a + b = 1 := by
    have h1 : τ ^ 1 * S = τ ^ ((d - m_uv) * a + b) * (G₀' ^ (d - m_uv) * G₂') := by
      calc τ ^ 1 * S = F_u := by rw [pow_one, hFu_eq]
        _ = (τ ^ a * G₀') ^ (d - m_uv) * (τ ^ b * G₂') := by rw [hM, hG₀_eq, hG₂_eq]
        _ = _ := by rw [mul_pow, ← pow_mul, pow_add, mul_comm a (d - m_uv)]; ring
    exact (pow_mul_not_dvd_unique_mvPoly hτ hnτS
      (fun hd => (hτ.prime.dvd_or_dvd hd).elim (fun h => hnτG₀' (hτ.prime.dvd_of_dvd_pow h)) hnτG₂') h1).symm
  have hτ_R : τ ∣ F_u ^ r * F_other := by
    rw [hFu_eq, show r = 1 + (r - 1) by omega, pow_add, pow_one]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ⟨S, rfl⟩ _) _
  rcases Nat.eq_zero_or_pos a with rfl | ha_pos
  · have hb1 : b = 1 := by omega
    rw [pow_zero, one_mul] at hG₀_eq; rw [hb1, pow_one] at hG₂_eq
    have hτ_CuQ : τ ∣ MvPolynomial.C c_u * Q_γ := by
      have hsub : MvPolynomial.C c_u * Q_γ = G₂ * B_p₀ - (F_u ^ r * F_other) := by linear_combination hBu
      rw [hsub, hG₂_eq]; exact dvd_sub (dvd_mul_of_dvd_left ⟨G₂', rfl⟩ _) hτ_R
    have hτ_Qγ := (hτ.prime.dvd_or_dvd hτ_CuQ).resolve_left (fun hd => hτ.not_isUnit (isUnit_of_dvd_unit hd hCu_unit))
    exact hnτG₀' (hG₀_eq ▸ hτ.prime.dvd_of_dvd_pow (dvd_trans hτ_Qγ hQγ_G))
  · have hda_ge : a ≤ (d - m_uv) * a := by simpa using Nat.mul_le_mul_right a (by omega : 1 ≤ d - m_uv)
    have hab1 : a = 1 ∧ b = 0 := by omega
    rcases hab1 with ⟨rfl, rfl⟩
    rw [pow_one] at hG₀_eq; rw [pow_zero, one_mul] at hG₂_eq
    have hτ_G₀ : τ ∣ G₀ := ⟨G₀', hG₀_eq⟩
    have hτ_Gm : τ ∣ G₀ ^ m_uv := by
      rw [show m_uv = 1 + (m_uv - 1) by omega, pow_add, pow_one]; exact dvd_mul_of_dvd_left hτ_G₀ _
    have hτ_GBg : τ ∣ G₂ * B_g := by
      rw [hstar]; exact dvd_sub (dvd_mul_of_dvd_left hτ_R _) (dvd_mul_of_dvd_right hτ_Gm _)
    exact hnτG₂' (hG₂_eq ▸ (hτ.prime.dvd_or_dvd hτ_GBg).resolve_right (fun hd => hτ.not_isUnit (hrel_G_Bg hτ_G₀ hd)))

end

end TruthMines.PlanarJacobianCremona
