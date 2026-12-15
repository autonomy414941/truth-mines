import TruthMines.PlanarJacobianCremona.AllDepthPluckerInflectionBarrier

/-!
# All-`s`, All-Multiplicity Two-Sided Cremona Exclusions for Irrational-Inflection Binomial Curves

Building on `AllDepthTangentPencilMultiplicity.lean` and `AllDepthPluckerInflectionBarrier.lean`,
this module establishes **arbitrary-prime-count (`s ≥ 1`), arbitrary-multiplicity, arbitrary-pole-order**
exclusions across `Cr₂(K) × Cr₂(K)` over **any** characteristic-zero field `[Field K] [CharZero K]`
for the binomial curve family `(w, w^d + a w²)` (`a ∈ Kˣ`, `2 s + 4 ≤ d`, realizing all degrees
`d ≥ 6` strictly beyond Orevkov `d = 3` and Domrina `d = 4`, even when `(w, w^d + a w²)` has
**zero** `K`-rational or real inflection points):

1. **Separability & Exact Quadratic-Vandermonde Non-Concurrency of All `d - 2` Geometric Inflection
   Tangents (`binomialInflectionQ_second_deriv_separable`,
   `not_isPlanarKellerPair_of_arbitrary_twoSided_cremona_binomialCurve_allS`)**:
   - Proves via the explicit Bézout identity
     `C β⁻¹ * (C α X^(d-2) + C β) + C (-β⁻¹ α γ⁻¹) X * (C γ X^(d-3)) = 1`
     that `q''(w) = d(d - 1) w^(d - 2) + 2 a` has `d - 2` distinct simple roots
     `c_1, ..., c_{d-2} ∈ AlgebraicClosure K`.
   - Reduces every inflection tangent line modulo `c^(d - 2) = -2 a / (d(d - 1))` to the quadratic
     Vandermonde row `(a(d - 2)/d · c², -2 a(d - 2)/(d - 1) · c, 1)`, proving
     `tangentLineDet3 = A B (c_i - c_j)(c_j - c_r)(c_i - c_r) ≠ 0` for all `i < j < r`.
   - Combines `exists_primeSupport_finset_card_le_totalDegree` with
     `not_isPlanarKellerPair_of_arbitrary_twoSided_cremona_nonconcurrent_inflectionTangents` over
     `AlgebraicClosure K` to exclude **100%** of `(φ, Ψ) ∈ Cr₂(K) × Cr₂(K)` whose primitive inverse
     satisfies `numJac M R₁ R₂ ∣ C κ * A ^ E` (`κ ≠ 0`, `A ≠ 0`, `A.totalDegree ≤ s`,
     **arbitrary `s : ℕ` with `2 s + 4 ≤ d`**, **arbitrary exponent `E : ℕ`**, and **arbitrary pole
     multiplicity of `M`**).

2. **Explicit 3-Stage Arbitrary-Exponent Two-Factor Separation Witness
   (`twoFactorArbitraryExponentCremona`, `twoFactorArbitraryExponentCremona_witness`,
   `not_isPlanarKellerPair_of_arbitrary_preCremona_twoFactorArbitraryExponentPost_octic`)**:
   - Constructs for **every** `k ≥ 1` an explicit 3-stage `monomial ∘ translation ∘ monomial` map
     `twoFactorArbitraryExponentCremona K k ∈ Cr₂(K)` with primitive inverse
     `M = (u₁ + 1)^(k + 1) u₂`, `R₁ = (u₁ + 1)^k u₂`, `R₂ = u₂ + 1`, and
     `numJac M R₁ R₂ = u₂ (u₁ + 1)^(2 k)` — simultaneously exhibiting pole multiplicity `k + 1`
     (`¬ Squarefree M`), **two** non-associated irreducible factors `u₂` and `u₁ + 1` in `numJac`
     (`s = 2`, defeating all prime-power `s = 1` exclusions), and **unbounded** Jacobian exponent
     `2 k` (`(u₁ + 1)^(2 k) ∣ numJac`, defeating bounded-multiplicity `¬ P^(r+1) ∣ numJac`
     exclusions for every fixed `r < 2 k`).
   - Unconditionally excludes `(φ, twoFactorArbitraryExponentCremona K k)` across **all `k ≥ 1`
     simultaneously** and **100% of `φ ∈ Cr₂(K)`** on the zero-real-inflection octic `(w, w⁸ + w²)`.
-/

set_option autoImplicit false

namespace TruthMines.PlanarJacobianCremona

open MvPolynomial Polynomial TruthMines.JacobianConjecture

noncomputable section

/-! ### Section 1: Binomial Curve Family `(w, w^d + a w²)` and All-`s` Irrational-Inflection Exclusion -/

/-- Degree-`d` binomial curve height `q_{d,a}(w) = w^d + a w²`. -/
def binomialInflectionQ {K : Type*} [CommRing K] (d : ℕ) (a : K) : Polynomial K :=
  Polynomial.X ^ d + Polynomial.C a * Polynomial.X ^ 2

/-- Canonical tangent velocity `v_{d,a}(w) = q'_{d,a}(w) = d w^(d-1) + 2 a w` paired with `u = 1`. -/
def binomialInflectionV {K : Type*} [CommRing K] (d : ℕ) (a : K) : Polynomial K :=
  (binomialInflectionQ d a).derivative

theorem binomialInflection_parallel {K : Type*} [CommRing K] (d : ℕ) (a : K) :
    (Polynomial.X : Polynomial K).derivative * binomialInflectionV d a =
      (binomialInflectionQ d a).derivative * (1 : Polynomial K) := by
  simp [binomialInflectionV, Polynomial.derivative_X]

theorem binomialInflectionQ_deriv {K : Type*} [CommRing K] (d : ℕ) (a : K) :
    (binomialInflectionQ d a).derivative =
      Polynomial.C (d : K) * Polynomial.X ^ (d - 1) +
        Polynomial.C (2 * a) * Polynomial.X := by
  dsimp only [binomialInflectionQ]
  rw [Polynomial.derivative_add, Polynomial.derivative_X_pow,
    Polynomial.derivative_C_mul, Polynomial.derivative_X_pow]
  norm_num
  rw [← mul_assoc, ← Polynomial.C_mul, mul_comm a 2, Polynomial.C_mul]

theorem binomialInflectionQ_deriv_deriv {K : Type*} [CommRing K] {d : ℕ} (hd : 2 ≤ d) (a : K) :
    (binomialInflectionQ d a).derivative.derivative =
      Polynomial.C ((d : K) * ((d - 1 : ℕ) : K)) * Polynomial.X ^ (d - 2) +
        Polynomial.C (2 * a) := by
  rw [binomialInflectionQ_deriv]
  rw [Polynomial.derivative_add, Polynomial.derivative_C_mul, Polynomial.derivative_X_pow,
    Polynomial.derivative_C_mul, Polynomial.derivative_X, mul_one]
  have hsub : d - 1 - 1 = d - 2 := by omega
  rw [hsub, ← mul_assoc, ← Polynomial.C_mul]

theorem binomialInflection_wronskian_ne {K : Type*} [Field K] [CharZero K]
    {d : ℕ} (hd : 3 ≤ d) (a : K) :
    (Polynomial.X : Polynomial K).derivative *
        (binomialInflectionQ d a).derivative.derivative ≠
      (binomialInflectionQ d a).derivative *
        (Polynomial.X : Polynomial K).derivative.derivative := by
  rw [Polynomial.derivative_X, Polynomial.derivative_one, one_mul, mul_zero]
  intro h0
  have hc := congrArg (fun f : Polynomial K => f.coeff (d - 2)) h0
  rw [binomialInflectionQ_deriv_deriv (by omega : 2 ≤ d) a, Polynomial.coeff_add,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one,
    Polynomial.coeff_C_of_ne_zero (by omega : d - 2 ≠ 0), add_zero, Polynomial.coeff_zero] at hc
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
    (Nat.cast_ne_zero.mpr (by omega)) hc

/-- Explicit Bézout proof that `q''_{d,a}(w) = d(d-1) w^(d-2) + 2 a` is separable whenever
`3 ≤ d` and `a ≠ 0` in characteristic zero. -/
theorem binomialInflectionQ_second_deriv_separable {L : Type*} [Field L] [CharZero L]
    {d : ℕ} (hd : 3 ≤ d) {a : L} (ha : a ≠ 0) :
    (binomialInflectionQ d a).derivative.derivative.Separable := by
  set α : L := (d : L) * ((d - 1 : ℕ) : L)
  set β : L := 2 * a
  set γ : L := α * ((d - 2 : ℕ) : L)
  have hα : α ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
    (Nat.cast_ne_zero.mpr (by omega))
  have hβ : β ≠ 0 := mul_ne_zero two_ne_zero ha
  have hγ : γ ≠ 0 := mul_ne_zero hα (Nat.cast_ne_zero.mpr (by omega))
  set g := (binomialInflectionQ d a).derivative.derivative
  have hg : g = Polynomial.C α * Polynomial.X ^ (d - 2) + Polynomial.C β :=
    binomialInflectionQ_deriv_deriv (by omega) a
  have hg' : g.derivative = Polynomial.C γ * Polynomial.X ^ (d - 3) := by
    rw [hg, Polynomial.derivative_add, Polynomial.derivative_C_mul,
      Polynomial.derivative_X_pow, Polynomial.derivative_C, add_zero,
      ← mul_assoc, ← Polynomial.C_mul]
    rfl
  refine ⟨Polynomial.C β⁻¹, Polynomial.C (-β⁻¹ * α * γ⁻¹) * Polynomial.X, ?_⟩
  rw [hg', hg]
  have hpow : (Polynomial.X : Polynomial L) * Polynomial.X ^ (d - 3) =
      Polynomial.X ^ (d - 2) := by
    have heq : d - 2 = d - 3 + 1 := by omega
    rw [heq, pow_succ, mul_comm]
  calc Polynomial.C β⁻¹ * (Polynomial.C α * Polynomial.X ^ (d - 2) + Polynomial.C β) +
        Polynomial.C (-β⁻¹ * α * γ⁻¹) * Polynomial.X *
          (Polynomial.C γ * Polynomial.X ^ (d - 3))
      = (Polynomial.C β⁻¹ * Polynomial.C α +
          Polynomial.C (-β⁻¹ * α * γ⁻¹) * Polynomial.C γ) * Polynomial.X ^ (d - 2) +
          Polynomial.C β⁻¹ * Polynomial.C β := by
        rw [← hpow]; ring
    _ = 1 := by
        rw [← Polynomial.C_mul, ← Polynomial.C_mul, ← Polynomial.C_mul, ← Polynomial.C_add]
        have h1 : β⁻¹ * α + -β⁻¹ * α * γ⁻¹ * γ = 0 := by
          rw [mul_assoc (-β⁻¹ * α), inv_mul_cancel₀ hγ, mul_one]; ring
        rw [h1, inv_mul_cancel₀ hβ, map_zero, zero_mul, zero_add, map_one]

/-- **All-`s`, All-Multiplicity, All-Pole-Order Two-Sided Cremona Exclusion for Binomial Curves
`(w, w^d + a w²)` (`2 s + 4 ≤ d`)**:
over **any** `[Field K] [CharZero K]`, for **every** `s : ℕ`, **every** `d ≥ 2 s + 4`, **every**
`a ∈ K` (`a ≠ 0`), **every** parallel velocity `(u, v)` (`u ≠ 0`), and **every**
`(φ, Ψ) ∈ Cr₂(K) × Cr₂(K)` whose primitive inverse `(R₁/M, R₂/M)` (`M ≠ 0`) satisfies
`numJac M R₁ R₂ ∣ C κ * A ^ E` (`κ ≠ 0`, `A ≠ 0`, `A.totalDegree ≤ s`, arbitrary exponent `E : ℕ`,
arbitrary pole multiplicity of `M`), `¬ IsPlanarKellerPair F₁ F₂` unconditionally. -/
theorem not_isPlanarKellerPair_of_arbitrary_twoSided_cremona_binomialCurve_allS
    {K : Type*} [Field K] [CharZero K]
    {s d : ℕ} {a : K} {u v : Polynomial K}
    (hsd : 2 * s + 4 ≤ d) (ha : a ≠ 0)
    (hpar : (Polynomial.X : Polynomial K).derivative * v =
      (binomialInflectionQ d a).derivative * u)
    (hu : u ≠ 0)
    (φ Ψ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    {R₁ R₂ M A F₁ F₂ : MvPolynomial (Fin 2) K} {κ : K} {E : ℕ}
    (hM : M ≠ 0) (hκ : κ ≠ 0) (hA : A ≠ 0) (hA_deg : A.totalDegree ≤ s)
    (hprim : ∀ g : MvPolynomial (Fin 2) K, g ∣ M → g ∣ R₁ → g ∣ R₂ → IsUnit g)
    (hJ_dvd : numJac M R₁ R₂ ∣ MvPolynomial.C κ * A ^ E)
    (hΨ0 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
        (X 0)) =
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) R₁ /
        algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) M)
    (hΨ1 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
        (X 1)) =
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) R₂ /
        algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) M)
    (hF₁ : φ (sweepFieldEmbedding (binomialInflection_wronskian_ne (by omega) a) hpar hu
        (Ψ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)))) =
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₁)
    (hF₂ : φ (sweepFieldEmbedding (binomialInflection_wronskian_ne (by omega) a) hpar hu
        (Ψ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1)))) =
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₂) :
    ¬ IsPlanarKellerPair F₁ F₂ := by
  intro hK
  classical
  let L := AlgebraicClosure K
  let iKL := algebraMap K L
  let amK := algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
  let amL := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
  have hd3 : 3 ≤ d := by omega
  obtain ⟨hwrL, u₀, v₀, _, _, hpar₀, hu₀, _, φL', hFL₁, hFL₂, hKL⟩ :=
    twoSided_cremona_algClosed_transfer (binomialInflection_wronskian_ne hd3 a) hpar hu
      φ Ψ hF₁.symm hF₂.symm hK
  let aL : L := iKL a
  have haL : aL ≠ 0 := fun h0 => ha (iKL.injective (h0.trans (map_zero iKL).symm))
  let pL : Polynomial L := (Polynomial.X : Polynomial K).map iKL
  let qL : Polynomial L := (binomialInflectionQ d a).map iKL
  have hpL_eq : pL = Polynomial.X := Polynomial.map_X iKL
  have hqL_eq : qL = binomialInflectionQ d aL := by
    dsimp only [qL, binomialInflectionQ, aL]
    simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_mul,
      Polynomial.map_X, Polynomial.map_C]
  let ΨL := baseChangeCremona iKL Ψ
  let ML := MvPolynomial.map iKL M
  let R₁L := MvPolynomial.map iKL R₁
  let R₂L := MvPolynomial.map iKL R₂
  let AL := MvPolynomial.map iKL A
  have hML : ML ≠ 0 :=
    fun h0 => hM (MvPolynomial.map_injective iKL iKL.injective (h0.trans (map_zero _).symm))
  have hAL : AL ≠ 0 :=
    fun h0 => hA (MvPolynomial.map_injective iKL iKL.injective (h0.trans (map_zero _).symm))
  have hprimL := isPrimTriple_mvPoly_map iKL hM hprim
  have hΨL_inv : ∀ (j : Fin 2) (R : MvPolynomial (Fin 2) K),
      Ψ.symm (amK (X j)) = amK R / amK M →
      ΨL.symm (amL (X j)) = amL (MvPolynomial.map iKL R) / amL ML := by
    intro j R hinv
    have h1 : amL (X j) = baseChangeFracHom iKL (amK (X j)) := by
      rw [baseChangeFracHom_algebraMap, MvPolynomial.map_X]
    rw [h1, baseChangeCremona_symm_fracHom, hinv, map_div₀,
      baseChangeFracHom_algebraMap, baseChangeFracHom_algebraMap]
  -- Extract `S` of cardinality `≤ s` supporting `numJac ML R₁L R₂L`.
  obtain ⟨S, hS_card_A, hS_mem, hS_supp_A⟩ :=
    exists_primeSupport_finset_card_le_totalDegree AL hAL
  have hS_card : S.card ≤ s := by
    rw [totalDegree_mvPoly_map_of_injective iKL.injective A] at hS_card_A
    exact le_trans hS_card_A hA_deg
  have hS_prim : ∀ Q ∈ S, ¬ (Q ∣ ML ∧ Q ∣ R₁L ∧ Q ∣ R₂L) :=
    fun Q hQS ⟨h1, h2, h3⟩ => (hS_mem Q hQS).1.not_isUnit (hprimL Q h1 h2 h3)
  have hS_supp : ∀ P : MvPolynomial (Fin 2) L, Irreducible P →
      P ∣ numJac ML R₁L R₂L → ∃ Q ∈ S, Q ∣ P := by
    intro P hP hPJ
    have hJL_dvd : numJac ML R₁L R₂L ∣ MvPolynomial.C (iKL κ) * AL ^ E := by
      rw [numJac_map_ringHom]
      have hm := map_dvd (MvPolynomial.map iKL) hJ_dvd
      simpa only [map_mul, map_pow, MvPolynomial.map_C] using hm
    have hP_prod : P ∣ MvPolynomial.C (iKL κ) * AL ^ E := dvd_trans hPJ hJL_dvd
    have hP_prime : Prime P := UniqueFactorizationMonoid.irreducible_iff_prime.mp hP
    have hκL_ne : iKL κ ≠ 0 := fun h0 => hκ (iKL.injective (h0.trans (map_zero iKL).symm))
    have hC_unit : IsUnit (MvPolynomial.C (iKL κ) : MvPolynomial (Fin 2) L) :=
      (IsUnit.mk0 (iKL κ) hκL_ne).map MvPolynomial.C
    have hP_pow : P ∣ AL ^ E :=
      (hP_prime.dvd_or_dvd hP_prod).resolve_left
        (fun hPC => hP.not_isUnit (isUnit_of_dvd_unit hPC hC_unit))
    have hP_AL : P ∣ AL := hP_prime.dvd_of_dvd_pow hP_pow
    obtain ⟨Q, hQS, hassoc⟩ := hS_supp_A P hP hP_AL
    exact ⟨Q, hQS, hassoc.dvd⟩
  -- Enumerate the `N = d - 2` distinct geometric inflection points of `qL`.
  set gL := qL.derivative.derivative
  have hgL_sep : gL.Separable := by
    dsimp only [gL]; rw [hqL_eq]
    exact binomialInflectionQ_second_deriv_separable hd3 haL
  have hgL_deg : gL.natDegree = d - 2 := by
    dsimp only [gL]
    rw [hqL_eq, binomialInflectionQ_deriv_deriv (by omega : 2 ≤ d) aL]
    have hα_ne : (d : L) * ((d - 1 : ℕ) : L) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))
    have h1 : (Polynomial.C ((d : L) * ((d - 1 : ℕ) : L)) *
        Polynomial.X ^ (d - 2)).natDegree = d - 2 :=
      Polynomial.natDegree_C_mul_X_pow (d - 2) _ hα_ne
    have h2 : (Polynomial.C (2 * aL)).natDegree <
        (Polynomial.C ((d : L) * ((d - 1 : ℕ) : L)) *
          Polynomial.X ^ (d - 2)).natDegree := by
      rw [h1, Polynomial.natDegree_C]; omega
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt h2, h1]
  have hgL_ne : gL ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hgL_deg; omega
  have hgL_nodup : gL.roots.Nodup := Polynomial.nodup_roots hgL_sep
  set Rset := gL.roots.toFinset
  set N := Rset.card
  have hN_eq : N = d - 2 := by
    dsimp only [N, Rset]
    rw [Multiset.toFinset_card_of_nodup hgL_nodup,
      ← (IsAlgClosed.splits gL).natDegree_eq_card_roots, hgL_deg]
  have hN_card : 2 * S.card + 2 ≤ N := by omega
  let eFin : Fin N ≃ Rset := Rset.equivFin.symm
  let c : Fin N → L := fun i => (eFin i : L)
  have hc_inj : Function.Injective c := fun i j hij => eFin.injective (Subtype.ext hij)
  have hc_root : ∀ i : Fin N, gL.eval (c i) = 0 := by
    intro i
    exact (Polynomial.mem_roots hgL_ne).mp (Multiset.mem_toFinset.mp (eFin i).2)
  let αf : Fin N → L := fun i => pL.derivative.eval (c i)
  let βf : Fin N → L := fun i => qL.derivative.eval (c i)
  have hαf_eq : ∀ i : Fin N, αf i = 1 := by
    intro i; dsimp only [αf]; rw [hpL_eq, Polynomial.derivative_X, Polynomial.eval_one]
  have hαf_ne : ∀ i : Fin N, αf i ≠ 0 := by intro i; rw [hαf_eq i]; exact one_ne_zero
  -- Quadratic-Vandermonde evaluation of `tangentLineDet3` at `i < j < r`.
  have hdet : ∀ i j r : Fin N, i < j → j < r →
      tangentLineDet3 pL qL c αf βf i j r ≠ 0 := by
    intro i j r hij hjr
    have hd_ne : (d : L) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hd1_cast : ((d - 1 : ℕ) : L) = (d : L) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    have hd1_ne : (d : L) - 1 ≠ 0 := by
      rw [← hd1_cast]; exact Nat.cast_ne_zero.mpr (by omega)
    have hd2_ne : (d : L) - 2 ≠ 0 := by
      have h2 : ((d - 2 : ℕ) : L) = (d : L) - 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ d)]; norm_num
      rw [← h2]; exact Nat.cast_ne_zero.mpr (by omega)
    set Acoef : L := aL * ((d : L) - 2) / (d : L)
    set Bcoef : L := -2 * aL * ((d : L) - 2) / ((d : L) - 1)
    have hA_ne : Acoef ≠ 0 := div_ne_zero (mul_ne_zero haL hd2_ne) hd_ne
    have hB_ne : Bcoef ≠ 0 :=
      div_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) haL) hd2_ne) hd1_ne
    have hrow : ∀ k : Fin N,
        (-αf k * qL.eval (c k) + βf k * pL.eval (c k) = Acoef * (c k) ^ 2) ∧
        (-βf k = Bcoef * (c k)) := by
      intro k
      have hroot := hc_root k
      dsimp only [gL] at hroot
      simp only [hqL_eq, binomialInflectionQ_deriv_deriv (by omega : 2 ≤ d) aL, hd1_cast,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C] at hroot
      have hcd : (c k) ^ d = (c k) ^ (d - 2) * (c k) ^ 2 := by
        have he : d = (d - 2) + 2 := by omega
        conv_lhs => rw [he]
        rw [pow_add]
      have hcd1 : (c k) ^ (d - 1) = (c k) ^ (d - 2) * (c k) := by
        have he : d - 1 = (d - 2) + 1 := by omega
        conv_lhs => rw [he]
        rw [pow_add, pow_one]
      have hq_ev : qL.eval (c k) = (c k) ^ d + aL * (c k) ^ 2 := by
        rw [hqL_eq]; simp [binomialInflectionQ]
      have hq'_ev : βf k = (d : L) * (c k) ^ (d - 1) + 2 * aL * (c k) := by
        dsimp only [βf]
        rw [hqL_eq, binomialInflectionQ_deriv]
        simp
      have hp_ev : pL.eval (c k) = c k := by rw [hpL_eq, Polynomial.eval_X]
      refine ⟨?_, ?_⟩
      · rw [hαf_eq k, hp_ev, hq_ev, hq'_ev, hcd, hcd1]
        dsimp only [Acoef]
        rw [eq_comm, div_mul_eq_mul_div, div_eq_iff hd_ne]
        linear_combination -(c k) ^ 2 * hroot
      · rw [hq'_ev, hcd1]
        dsimp only [Bcoef]
        rw [eq_comm, div_mul_eq_mul_div, div_eq_iff hd1_ne]
        linear_combination (c k) * hroot
    unfold tangentLineDet3
    rw [(hrow i).1, (hrow j).1, (hrow r).1, (hrow i).2, (hrow j).2, (hrow r).2,
      hαf_eq i, hαf_eq j, hαf_eq r]
    have hvand : det3 (Acoef * c i ^ 2) (Acoef * c j ^ 2) (Acoef * c r ^ 2)
        (Bcoef * c i) (Bcoef * c j) (Bcoef * c r) 1 1 1 =
        Acoef * Bcoef * (c i - c j) * (c j - c r) * (c i - c r) := by
      unfold det3; ring
    rw [hvand]
    have hij_ne : c i - c j ≠ 0 := sub_ne_zero.mpr (fun h => (ne_of_lt hij) (hc_inj h))
    have hjr_ne : c j - c r ≠ 0 := sub_ne_zero.mpr (fun h => (ne_of_lt hjr) (hc_inj h))
    have hir_ne : c i - c r ≠ 0 :=
      sub_ne_zero.mpr (fun h => (ne_of_lt (lt_trans hij hjr)) (hc_inj h))
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hA_ne hB_ne)
      hij_ne) hjr_ne) hir_ne
  -- Extract Taylor factors `(P_t i, Q_t i)` of orders `(1, 3)` via `immersed_wronskian_pow_dvd_tangent_taylor`.
  have hex_taylor : ∀ i : Fin N, ∃ P_ti Q_ti : Polynomial L,
      (pL - Polynomial.C (pL.eval (c i))).comp (Polynomial.X + Polynomial.C (c i)) =
        Polynomial.X ^ 1 * P_ti ∧
      P_ti.coeff 0 ≠ 0 ∧
      (Polynomial.C (αf i) * (qL - Polynomial.C (qL.eval (c i))) -
        Polynomial.C (βf i) * (pL - Polynomial.C (pL.eval (c i)))).comp
          (Polynomial.X + Polynomial.C (c i)) =
        Polynomial.X ^ 3 * Q_ti := by
    intro i
    have hW_i : (Polynomial.X - Polynomial.C (c i)) ^ 1 ∣
        (pL.derivative * qL.derivative.derivative -
          qL.derivative * pL.derivative.derivative) := by
      rw [pow_one, hpL_eq, Polynomial.derivative_X, Polynomial.derivative_one,
        one_mul, mul_zero, sub_zero]
      exact Polynomial.dvd_iff_isRoot.mpr (hc_root i)
    exact immersed_wronskian_pow_dvd_tangent_taylor pL qL (c i) 1 (hαf_ne i) hW_i
  let P_t : Fin N → Polynomial L := fun i => Classical.choose (hex_taylor i)
  let Q_t : Fin N → Polynomial L := fun i =>
    Classical.choose (Classical.choose_spec (hex_taylor i))
  have hPt_spec : ∀ i : Fin N,
      (pL - Polynomial.C (pL.eval (c i))).comp (Polynomial.X + Polynomial.C (c i)) =
        Polynomial.X ^ 1 * P_t i ∧
      (P_t i).coeff 0 ≠ 0 ∧
      (Polynomial.C (αf i) * (qL - Polynomial.C (qL.eval (c i))) -
        Polynomial.C (βf i) * (pL - Polynomial.C (pL.eval (c i)))).comp
          (Polynomial.X + Polynomial.C (c i)) =
        Polynomial.X ^ 3 * Q_t i :=
    fun i => Classical.choose_spec (Classical.choose_spec (hex_taylor i))
  exact not_isPlanarKellerPair_of_arbitrary_twoSided_cremona_nonconcurrent_inflectionTangents
    hwrL hpar₀ hu₀ c αf βf hc_inj hαf_ne hdet
    (fun _ => 1) (fun _ => 3) (fun _ => le_refl 1) (fun _ => le_refl 3)
    P_t Q_t (fun i => (hPt_spec i).1) (fun i => (hPt_spec i).2.1) (fun i => (hPt_spec i).2.2)
    φL' ΨL hML (hΨL_inv 0 R₁ hΨ0) (hΨL_inv 1 R₂ hΨ1)
    S hN_card hS_prim hS_supp hFL₁.symm hFL₂.symm hKL

/-! ### Section 2: Explicit 3-Stage Arbitrary-Exponent Two-Factor Separation Witness -/

private def shiftBothPlusOneAut (K : Type*) [Field K] :
    MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval ![X 0 + 1, X 1 + 1])
    (MvPolynomial.aeval ![X 0 - 1, X 1 - 1])
    (by apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp)
    (by apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp)

/-- Explicit 3-stage `monomial ∘ translation ∘ monomial` plane Cremona family
`twoFactorArbitraryExponentCremona K k` (`k : ℕ`) with reduced inverse
`Ψ_k⁻¹(u₁, u₂) = ((u₁ + 1)^k u₂ / ((u₁ + 1)^(k + 1) u₂), (u₂ + 1) / ((u₁ + 1)^(k + 1) u₂))`,
exhibiting pole multiplicity `k + 1`, **two** non-associated irreducible factors `u₂` and `u₁ + 1`
in `numJac` (`s = 2`), and **unbounded** Jacobian exponent `2 k`
(`numJac M R₁ R₂ = u₂ (u₁ + 1)^(2 k)`). -/
def twoFactorArbitraryExponentCremona (K : Type*) [Field K] (k : ℕ) :
    FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K) :=
  ((laurentMonomialCremona K (-1) 0 (-((k + 1 : ℕ) : ℤ)) 1
      (Or.inr (by ring))).trans
    ((cremonaOfPolyAut (shiftBothPlusOneAut K)).trans
      (laurentMonomialCremona K 1 0 0 (-1) (Or.inr (by norm_num))))).symm

private lemma irreducible_X_one_mvPoly {K : Type*} [Field K] :
    Irreducible (X 1 : MvPolynomial (Fin 2) K) := by
  have heq : (X 1 : MvPolynomial (Fin 2) K) =
      swapCoordPolyAut K ((X 0 : MvPolynomial (Fin 2) K) +
        Polynomial.aeval (X 1) (0 : Polynomial K)) := by
    simp [swapCoordPolyAut]
  rw [heq]
  exact (MulEquiv.irreducible_iff (swapCoordPolyAut K).toMulEquiv).mpr
    (irreducible_X_zero_add_aeval_X_one (0 : Polynomial K))

private lemma irreducible_X_zero_add_one_mvPoly {K : Type*} [Field K] :
    Irreducible ((X 0 : MvPolynomial (Fin 2) K) + 1) := by
  have heq : (X 0 : MvPolynomial (Fin 2) K) + 1 =
      (X 0 : MvPolynomial (Fin 2) K) + Polynomial.aeval (X 1) (1 : Polynomial K) := by simp
  rw [heq]
  exact irreducible_X_zero_add_aeval_X_one (1 : Polynomial K)

/-- Separation witness for `twoFactorArbitraryExponentCremona K k` (`1 ≤ k`). -/
theorem twoFactorArbitraryExponentCremona_witness {K : Type*} [Field K]
    (k : ℕ) (hk : 1 ≤ k) :
    let am := algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
    let Ψ := twoFactorArbitraryExponentCremona K k
    let M : MvPolynomial (Fin 2) K := (X 0 + 1) ^ (k + 1) * X 1
    let R₁ : MvPolynomial (Fin 2) K := (X 0 + 1) ^ k * X 1
    let R₂ : MvPolynomial (Fin 2) K := X 1 + 1
    let A : MvPolynomial (Fin 2) K := X 1 * (X 0 + 1)
    M ≠ 0 ∧
    (∀ d : MvPolynomial (Fin 2) K, d ∣ M → d ∣ R₁ → d ∣ R₂ → IsUnit d) ∧
    ¬ Squarefree M ∧
    numJac M R₁ R₂ = X 1 * (X 0 + 1) ^ (2 * k) ∧
    ¬ Squarefree (numJac M R₁ R₂) ∧
    Irreducible (X 1 : MvPolynomial (Fin 2) K) ∧
    Irreducible (X 0 + 1 : MvPolynomial (Fin 2) K) ∧
    ¬ Associated (X 1 : MvPolynomial (Fin 2) K) (X 0 + 1) ∧
    (X 0 + 1 : MvPolynomial (Fin 2) K) ^ (2 * k) ∣ numJac M R₁ R₂ ∧
    A ≠ 0 ∧
    A.totalDegree = 2 ∧
    numJac M R₁ R₂ ∣ MvPolynomial.C (1 : K) * A ^ (2 * k) ∧
    Ψ.symm (am (X 0)) = am R₁ / am M ∧
    Ψ.symm (am (X 1)) = am R₂ / am M := by
  intro am Ψ M R₁ R₂ A
  have hX1_irr : Irreducible (X 1 : MvPolynomial (Fin 2) K) := irreducible_X_one_mvPoly
  have hX01_irr : Irreducible (X 0 + 1 : MvPolynomial (Fin 2) K) := irreducible_X_zero_add_one_mvPoly
  have hX1_ne : (X 1 : MvPolynomial (Fin 2) K) ≠ 0 := hX1_irr.ne_zero
  have hX01_ne : (X 0 + 1 : MvPolynomial (Fin 2) K) ≠ 0 := hX01_irr.ne_zero
  have hM_ne : M ≠ 0 := mul_ne_zero (pow_ne_zero (k + 1) hX01_ne) hX1_ne
  have hA_ne : A ≠ 0 := mul_ne_zero hX1_ne hX01_ne
  have hn_X1_R₂ : ¬ (X 1 : MvPolynomial (Fin 2) K) ∣ R₂ := by
    rintro ⟨Q, hQ⟩
    have h1 := congrArg (MvPolynomial.eval ![(0 : K), 0]) hQ
    simp [R₂] at h1
  have hn_X01_R₂ : ¬ (X 0 + 1 : MvPolynomial (Fin 2) K) ∣ R₂ := by
    rintro ⟨Q, hQ⟩
    have h1 := congrArg (MvPolynomial.eval ![(-1 : K), 0]) hQ
    simp [R₂] at h1
  have hn_X1_X01 : ¬ (X 1 : MvPolynomial (Fin 2) K) ∣ (X 0 + 1) := by
    rintro ⟨Q, hQ⟩
    have h1 := congrArg (MvPolynomial.eval ![(0 : K), 0]) hQ
    simp at h1
  have hnassoc : ¬ Associated (X 1 : MvPolynomial (Fin 2) K) (X 0 + 1) :=
    fun hassoc => hn_X1_X01 hassoc.dvd
  have hrel_MR₂ : IsRelPrime M R₂ := by
    dsimp only [M]
    exact IsRelPrime.mul_left
      (((Irreducible.isRelPrime_iff_not_dvd hX01_irr).mpr hn_X01_R₂).pow_left)
      ((Irreducible.isRelPrime_iff_not_dvd hX1_irr).mpr hn_X1_R₂)
  have hprim : ∀ d : MvPolynomial (Fin 2) K, d ∣ M → d ∣ R₁ → d ∣ R₂ → IsUnit d :=
    fun _ hdM _ hdR₂ => hrel_MR₂ hdM hdR₂
  have hnsfM : ¬ Squarefree M := by
    intro hsf
    have h2 : (X 0 + 1) * (X 0 + 1) ∣ M := by
      dsimp only [M]
      refine dvd_mul_of_dvd_left ?_ _
      rw [← sq]
      exact pow_dvd_pow (X 0 + 1) (by omega : 2 ≤ k + 1)
    exact hX01_irr.not_isUnit (hsf (X 0 + 1) h2)
  have hJ : numJac M R₁ R₂ = X 1 * (X 0 + 1) ^ (2 * k) := by
    dsimp only [M, R₁, R₂]
    set U : MvPolynomial (Fin 2) K := X 0 + 1
    set m : ℕ := k - 1
    have hkm : k = m + 1 := by omega
    have h2km : 2 * k = 2 * m + 2 := by omega
    rw [h2km, hkm]
    have hp0U : pderiv (0 : Fin 2) U = 1 := by dsimp [U]; simp [pderiv_X]
    have hp1U : pderiv (1 : Fin 2) U = 0 := by dsimp [U]; simp [pderiv_X]
    have hp01 : pderiv (0 : Fin 2) (X 1 : MvPolynomial (Fin 2) K) = 0 := by simp [pderiv_X]
    have hp11 : pderiv (1 : Fin 2) (X 1 : MvPolynomial (Fin 2) K) = 1 := by simp [pderiv_X]
    have hd0_m1 : pderiv (0 : Fin 2) (U ^ (m + 1)) =
        ((m + 1 : ℕ) : MvPolynomial (Fin 2) K) * U ^ m := by
      rw [Derivation.leibniz_pow, hp0U, smul_eq_mul, mul_one, Nat.add_sub_cancel, nsmul_eq_mul]
    have hd0_m2 : pderiv (0 : Fin 2) (U ^ (m + 1 + 1)) =
        ((m + 1 + 1 : ℕ) : MvPolynomial (Fin 2) K) * (U ^ m * U) := by
      rw [Derivation.leibniz_pow, hp0U, smul_eq_mul, mul_one, Nat.add_sub_cancel,
        pow_succ, nsmul_eq_mul]
    have hd1_m1 : pderiv (1 : Fin 2) (U ^ (m + 1)) = 0 := by
      rw [Derivation.leibniz_pow, hp1U, smul_zero, smul_zero]
    have hd1_m2 : pderiv (1 : Fin 2) (U ^ (m + 1 + 1)) = 0 := by
      rw [Derivation.leibniz_pow, hp1U, smul_zero, smul_zero]
    unfold numJac jacobianBracket
    simp only [Derivation.leibniz, map_add, pderiv_one, hd0_m1, hd0_m2, hd1_m1, hd1_m2,
      hp01, hp11, smul_eq_mul, Nat.cast_add, Nat.cast_one]
    have hpow1 : U ^ (m + 1) = U ^ m * U := pow_succ U m
    have hpow2 : U ^ (m + 1 + 1) = U ^ m * U * U := by rw [pow_succ, pow_succ]
    have hpow2m : U ^ (2 * m + 2) = (U ^ m) ^ 2 * U * U := by
      have he : 2 * m + 2 = m + m + 1 + 1 := by omega
      rw [he, pow_succ, pow_succ, pow_add, sq]
    rw [hpow2, hpow1, hpow2m]
    ring
  have hnsfJ : ¬ Squarefree (numJac M R₁ R₂) := by
    rw [hJ]
    intro hsf
    have h2 : ((X 0 : MvPolynomial (Fin 2) K) + 1) * (X 0 + 1) ∣
        X 1 * (X 0 + 1) ^ (2 * k) := by
      refine dvd_mul_of_dvd_right ?_ _
      rw [← sq]
      exact pow_dvd_pow ((X 0 : MvPolynomial (Fin 2) K) + 1) (by omega : 2 ≤ 2 * k)
    exact hX01_irr.not_isUnit (hsf ((X 0 : MvPolynomial (Fin 2) K) + 1) h2)
  have hpow_dvd_J : (X 0 + 1 : MvPolynomial (Fin 2) K) ^ (2 * k) ∣ numJac M R₁ R₂ := by
    rw [hJ]; exact dvd_mul_left _ _
  have htd_X01 : (X 0 + 1 : MvPolynomial (Fin 2) K).totalDegree = 1 := by
    have hle : (X 0 + 1 : MvPolynomial (Fin 2) K).totalDegree ≤ 1 := by
      refine le_trans (MvPolynomial.totalDegree_add _ _) ?_
      rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_one]
      omega
    have hne0 : (X 0 + 1 : MvPolynomial (Fin 2) K).totalDegree ≠ 0 := by
      intro h0
      have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
      have hev0 := congrArg (MvPolynomial.eval ![(0 : K), 0]) hC
      have hev1 := congrArg (MvPolynomial.eval ![(-1 : K), 0]) hC
      simp at hev0 hev1
    omega
  have hA_td : A.totalDegree = 2 := by
    dsimp only [A]
    rw [MvPolynomial.totalDegree_mul_of_isDomain hX1_ne hX01_ne,
      MvPolynomial.totalDegree_X, htd_X01]
  have hJ_dvd_A : numJac M R₁ R₂ ∣ MvPolynomial.C (1 : K) * A ^ (2 * k) := by
    rw [hJ, map_one, one_mul]
    dsimp only [A]
    rw [mul_pow]
    refine mul_dvd_mul_right ?_ _
    exact dvd_pow_self (X 1) (by omega : 2 * k ≠ 0)
  have hinj : Function.Injective am := IsFractionRing.injective _ _
  have hX1_am : am (X 1) ≠ 0 := fun h0 => hX1_ne (hinj (h0.trans (map_zero am).symm))
  have hX01_am : am (X 0) + 1 ≠ 0 := by
    have h1 : am (X 0) + 1 = am (X 0 + 1) := by rw [map_add, map_one]
    rw [h1]; exact fun h0 => hX01_ne (hinj (h0.trans (map_zero am).symm))
  have hΨ0 : Ψ.symm (am (X 0)) = am R₁ / am M := by
    dsimp only [Ψ, twoFactorArbitraryExponentCremona, R₁, M]
    rw [AlgEquiv.symm_symm, AlgEquiv.trans_apply, AlgEquiv.trans_apply]
    have h0 := laurentMonomialCremona_X_zero K (-1) 0 (-((k + 1 : ℕ) : ℤ)) 1 (Or.inr (by ring))
    dsimp only at h0
    have hs0 := laurentMonomialCremona_X_zero K 1 0 0 (-1) (Or.inr (by norm_num))
    dsimp only at hs0
    rw [h0, zpow_neg_one, zpow_zero, mul_one, map_inv₀, cremonaOfPolyAut_algebraMap]
    simp only [shiftBothPlusOneAut, AlgEquiv.ofAlgHom_apply, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, map_add, map_one, map_inv₀]
    rw [hs0, zpow_one, zpow_zero, mul_one, pow_succ (X 0 + 1) k]
    simp only [map_mul, map_pow, map_add, map_one]
    dsimp only [am] at hX01_am hX1_am ⊢
    field_simp [hX01_am, hX1_am]
  have hΨ1 : Ψ.symm (am (X 1)) = am R₂ / am M := by
    dsimp only [Ψ, twoFactorArbitraryExponentCremona, R₂, M]
    rw [AlgEquiv.symm_symm, AlgEquiv.trans_apply, AlgEquiv.trans_apply]
    have h1 := laurentMonomialCremona_X_one K (-1) 0 (-((k + 1 : ℕ) : ℤ)) 1 (Or.inr (by ring))
    dsimp only at h1
    have hs0 := laurentMonomialCremona_X_zero K 1 0 0 (-1) (Or.inr (by norm_num))
    dsimp only at hs0
    have hs1 := laurentMonomialCremona_X_one K 1 0 0 (-1) (Or.inr (by norm_num))
    dsimp only at hs1
    rw [h1, zpow_neg, zpow_natCast, zpow_one,
      map_mul, map_inv₀, map_pow, cremonaOfPolyAut_algebraMap, cremonaOfPolyAut_algebraMap]
    simp only [shiftBothPlusOneAut, AlgEquiv.ofAlgHom_apply, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, map_mul, map_inv₀, map_pow, map_add, map_one]
    rw [hs0, hs1]
    simp only [zpow_one, zpow_zero, zpow_neg_one, one_mul, mul_one]
    dsimp only [am] at hX01_am hX1_am ⊢
    field_simp [hX01_am, hX1_am]
    ring
  exact ⟨hM_ne, hprim, hnsfM, hJ, hnsfJ, hX1_irr, hX01_irr, hnassoc, hpow_dvd_J,
    hA_ne, hA_td, hJ_dvd_A, hΨ0, hΨ1⟩

/-- **Unconditional All-`k`, All-Pre-Cremona Exclusion of `twoFactorArbitraryExponentCremona K k`
on the Zero-Real-Inflection Octic `(w, w⁸ + w²)`**:
for **every** `[Field K] [CharZero K]`, **every** `k ≥ 1`, and **every** `φ ∈ Cr₂(K)`, composing
the octic tangent sweep `(w + γ, w⁸ + w² + γ(8 w⁷ + 2 w))` (whose `6` inflection points satisfy
`56 w⁶ + 2 = 0`, hence has zero real or rational inflection points over `ℚ` or `ℝ`) with
`(φ, twoFactorArbitraryExponentCremona K k)` never produces a planar Keller pair. -/
theorem not_isPlanarKellerPair_of_arbitrary_preCremona_twoFactorArbitraryExponentPost_octic
    {K : Type*} [Field K] [CharZero K]
    (k : ℕ) (hk : 1 ≤ k)
    (φ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    {F₁ F₂ : MvPolynomial (Fin 2) K}
    (hF₁ : φ (sweepFieldEmbedding
        (binomialInflection_wronskian_ne (d := 8) (by norm_num) (1 : K))
        (binomialInflection_parallel 8 (1 : K)) (one_ne_zero : (1 : Polynomial K) ≠ 0)
        (twoFactorArbitraryExponentCremona K k
          (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)))) =
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₁)
    (hF₂ : φ (sweepFieldEmbedding
        (binomialInflection_wronskian_ne (d := 8) (by norm_num) (1 : K))
        (binomialInflection_parallel 8 (1 : K)) (one_ne_zero : (1 : Polynomial K) ≠ 0)
        (twoFactorArbitraryExponentCremona K k
          (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1)))) =
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₂) :
    ¬ IsPlanarKellerPair F₁ F₂ := by
  obtain ⟨hM_ne, hprim, _, _, _, _, _, _, _, hA_ne, hA_td, hJ_dvd, hΨ0, hΨ1⟩ :=
    twoFactorArbitraryExponentCremona_witness (K := K) k hk
  exact not_isPlanarKellerPair_of_arbitrary_twoSided_cremona_binomialCurve_allS
    (s := 2) (d := 8) (a := (1 : K))
    (by norm_num) (one_ne_zero : (1 : K) ≠ 0)
    (binomialInflection_parallel 8 (1 : K)) (one_ne_zero : (1 : Polynomial K) ≠ 0)
    φ (twoFactorArbitraryExponentCremona K k)
    hM_ne (one_ne_zero : (1 : K) ≠ 0) hA_ne (le_of_eq hA_td) hprim hJ_dvd hΨ0 hΨ1 hF₁ hF₂

end

end TruthMines.PlanarJacobianCremona
