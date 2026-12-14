import TruthMines.PlanarJacobianCremona.AllMultiplicityFullAffineAndBidirectional

/-!
# Unconditional All-Curve, All-Velocity, All-Multiplicity Exclusion of `Aut(𝔸²_K) ∘ Ψ_m ∘ Aff₂(K)`

This module removes **all** remaining curve and velocity hypotheses (`u ∣ v`, `v ∣ u`, and
`HasLinearPrimitiveVelocity u v`) from the all-multiplicity projective-fiber de Jonquières
exclusions, proving that **every** multiplicity `m ≥ 1` of `Ψ_m(U, V) = (1/U, V / U^m)` and
**every** full double-coset conjugate in `Aut(𝔸²_K) ∘ Ψ_m ∘ Aff₂(K)` is unconditionally excluded
across **100% of pre-Cremona transformations `φ ∈ Cr₂(K)`**, **100% of non-collinear polynomial
curves `(p(w), q(w))` of any degree**, and **100% of nonzero tangent-parallel velocities
`(u(w), v(w))`** over any characteristic-zero field `K`:

1. **`exists_wronskian_coprime_quotient_algClosed`**: for coprime `(u₀, v₀)` (`1 ≤ deg u₀`) in
   characteristic zero, factors `W₀ = u₀ v₀' - v₀ u₀' = D_wu · H` via `D_wu = gcd(W₀, u₀)` so
   that `deg D_wu + 1 ≤ deg u₀` and every root `β` of `H` satisfies `u₀(β) ≠ 0`.
2. **`not_pow_dvd_wronskian_of_eval_ne_zero`**: whenever `u₀(β) ≠ 0` and `deg u₀ < deg v₀`,
   `(X - C β)^(deg v₀)` never divides `u₀ v₀' - v₀ u₀'`, forcing `H` to admit at least two
   distinct roots `β₁ ≠ β₂` whenever `1 ≤ deg u₀ < deg v₀`.
3. **`not_isPlanarKellerPair_of_arbitrary_preCremona_allMultiplicityProjectiveFiber_unconditional`**
   & **`not_isPlanarKellerPair_of_arbitrary_preCremona_allMultiplicityProjectiveFiberWithFullAff_unconditional`**
   & **`speyer_canonical_arbitrary_preCremona_allMultiplicityProjectiveFiberWithFullAff_exclusion`**:
   unconditional exclusion of `Aut(𝔸²_K) ∘ Ψ_m ∘ Aff₂(K)` across all `m ≥ 1`, all curves, all
   velocities, and all `φ ∈ Cr₂(K)`.
-/

namespace TruthMines.PlanarJacobianCremona

open MvPolynomial
open TruthMines.JacobianConjecture

noncomputable section

private theorem derivative_X_sub_C_pow {L : Type*} [Field L] (β : L) :
    ∀ k : ℕ, ((Polynomial.X - Polynomial.C β) ^ k).derivative =
      Polynomial.C (k : L) * (Polynomial.X - Polynomial.C β) ^ (k - 1)
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, Polynomial.derivative_mul, derivative_X_sub_C_pow β k,
      Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C,
      sub_zero, mul_one, Nat.add_sub_cancel]
    cases k with
    | zero => simp
    | succ k' =>
      have hk : (Polynomial.X - Polynomial.C β) ^ (k' + 1 - 1) * (Polynomial.X - Polynomial.C β) =
          (Polynomial.X - Polynomial.C β) ^ (k' + 1) := by
        rw [Nat.add_sub_cancel, ← pow_succ]
      calc (Polynomial.C ((k' + 1 : ℕ) : L) * (Polynomial.X - Polynomial.C β) ^ (k' + 1 - 1)) *
              (Polynomial.X - Polynomial.C β) + (Polynomial.X - Polynomial.C β) ^ (k' + 1)
          = Polynomial.C ((k' + 1 : ℕ) : L) *
              ((Polynomial.X - Polynomial.C β) ^ (k' + 1 - 1) * (Polynomial.X - Polynomial.C β)) +
            (Polynomial.X - Polynomial.C β) ^ (k' + 1) := by ring
        _ = Polynomial.C ((k' + 1 + 1 : ℕ) : L) * (Polynomial.X - Polynomial.C β) ^ (k' + 1) := by
            rw [hk]
            simp only [Nat.cast_add, Nat.cast_one, Polynomial.C_add, Polynomial.C_1]
            ring

/-- At any root `α` of `u₀` when `au * u₀ + bv * v₀ = 1` in characteristic zero, if
`u₀ = (X - C α)^k * u₁` (`u₁(α) ≠ 0`), then `k ≥ 1` and `(X - C α)^k` does **not** divide
`W₀ = u₀ v₀' - v₀ u₀'`. -/
private theorem not_root_pow_dvd_wronskian_of_bezout
    {L : Type*} [Field L] [CharZero L]
    {u₀ v₀ au bv : Polynomial L} (hu₀ : u₀ ≠ 0)
    (hbez : au * u₀ + bv * v₀ = 1) (α : L) (hα : Polynomial.eval α u₀ = 0) :
    ∃ (k : ℕ) (u₁ : Polynomial L),
      1 ≤ k ∧ Polynomial.eval α u₁ ≠ 0 ∧
      u₀ = (Polynomial.X - Polynomial.C α) ^ k * u₁ ∧
      ¬ ((Polynomial.X - Polynomial.C α) ^ k ∣ u₀ * v₀.derivative - v₀ * u₀.derivative) := by
  obtain ⟨k, u₁, hu₁_α, hu₀_eq⟩ := exists_pow_X_sub_C_mul_of_ne_zero α hu₀
  have hk_ge1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · exfalso; rw [hu₀_eq, pow_zero, one_mul] at hα; exact hu₁_α hα
    · exact hpos
  have hv₀_α : Polynomial.eval α v₀ ≠ 0 := by
    intro hv0
    have h1 := congrArg (Polynomial.eval α) hbez
    simp only [Polynomial.eval_add, Polynomial.eval_mul, hα, hv0, mul_zero, add_zero,
      Polynomial.eval_one] at h1
    exact zero_ne_one h1
  refine ⟨k, u₁, hk_ge1, hu₁_α, hu₀_eq, ?_⟩
  intro ⟨Q, hQ⟩
  let W₁ : Polynomial L :=
    (Polynomial.X - Polynomial.C α) * (u₁ * v₀.derivative - v₀ * u₁.derivative) -
      Polynomial.C (k : L) * v₀ * u₁
  have hW_fac : u₀ * v₀.derivative - v₀ * u₀.derivative =
      (Polynomial.X - Polynomial.C α) ^ (k - 1) * W₁ := by
    have hk_pow : (Polynomial.X - Polynomial.C α) ^ k =
        (Polynomial.X - Polynomial.C α) ^ (k - 1) * (Polynomial.X - Polynomial.C α) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    have hu₀_d : u₀.derivative =
        Polynomial.C (k : L) * (Polynomial.X - Polynomial.C α) ^ (k - 1) * u₁ +
          (Polynomial.X - Polynomial.C α) ^ k * u₁.derivative := by
      rw [hu₀_eq, Polynomial.derivative_mul, derivative_X_sub_C_pow]
    dsimp only [W₁]
    rw [hu₀_d]
    nth_rw 1 [hu₀_eq]
    rw [hk_pow]
    ring
  have hlin_ne : (Polynomial.X - Polynomial.C α : Polynomial L) ≠ 0 :=
    Polynomial.X_sub_C_ne_zero α
  have hpow_eq : W₁ = (Polynomial.X - Polynomial.C α) * Q := by
    apply mul_left_cancel₀ (pow_ne_zero (k - 1) hlin_ne)
    calc (Polynomial.X - Polynomial.C α) ^ (k - 1) * W₁
        = u₀ * v₀.derivative - v₀ * u₀.derivative := hW_fac.symm
      _ = (Polynomial.X - Polynomial.C α) ^ k * Q := hQ
      _ = (Polynomial.X - Polynomial.C α) ^ (k - 1) *
            ((Polynomial.X - Polynomial.C α) * Q) := by
          have hk_split : (Polynomial.X - Polynomial.C α) ^ k =
              (Polynomial.X - Polynomial.C α) ^ (k - 1) * (Polynomial.X - Polynomial.C α) := by
            conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
          rw [hk_split, mul_assoc]
  have hev := congrArg (Polynomial.eval α) hpow_eq
  simp only [W₁, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
    sub_self, zero_mul, zero_sub, neg_eq_zero] at hev
  have hkL : (k : L) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact mul_ne_zero (mul_ne_zero hkL hv₀_α) hu₁_α hev

/-- Factoring out `D_wu = gcd(W₀, u₀)` from `W₀ = u₀ v₀' - v₀ u₀'` (`1 ≤ deg u₀`, coprime
`(u₀, v₀)`) produces `W₀ = D_wu * H` with `deg D_wu + 1 ≤ deg u₀` and `u₀(β) ≠ 0` at every root
`β` of `H`. -/
theorem exists_wronskian_coprime_quotient_algClosed
    {L : Type*} [Field L] [CharZero L] [IsAlgClosed L]
    {u₀ v₀ au bv : Polynomial L}
    (hu₀_deg : 1 ≤ u₀.natDegree) (hbez : au * u₀ + bv * v₀ = 1)
    (hW₀ : u₀ * v₀.derivative - v₀ * u₀.derivative ≠ 0) :
    ∃ D_wu H : Polynomial L,
      D_wu ≠ 0 ∧ H ≠ 0 ∧
      u₀ * v₀.derivative - v₀ * u₀.derivative = D_wu * H ∧
      D_wu.natDegree + 1 ≤ u₀.natDegree ∧
      ∀ β : L, Polynomial.eval β H = 0 → Polynomial.eval β u₀ ≠ 0 := by
  classical
  have hu₀ : u₀ ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hu₀_deg; omega
  let W₀ := u₀ * v₀.derivative - v₀ * u₀.derivative
  let D_wu := EuclideanDomain.gcd W₀ u₀
  obtain ⟨H, hW_eq⟩ := EuclideanDomain.gcd_dvd_left W₀ u₀
  obtain ⟨U₁, hu_eq⟩ := EuclideanDomain.gcd_dvd_right W₀ u₀
  have hD_ne : D_wu ≠ 0 := fun h0 => hu₀ (by
    have h1 : u₀ = D_wu * U₁ := hu_eq
    rw [h0, zero_mul] at h1; exact h1)
  have hH_ne : H ≠ 0 := fun h0 => hW₀ (by
    have h1 : W₀ = D_wu * H := hW_eq
    rw [h0, mul_zero] at h1; exact h1)
  have hU₁_ne : U₁ ≠ 0 := fun h0 => hu₀ (by rw [hu_eq, h0, mul_zero])
  let aH := EuclideanDomain.gcdA W₀ u₀
  let bU := EuclideanDomain.gcdB W₀ u₀
  have hbez_HU : aH * H + bU * U₁ = 1 := by
    apply mul_left_cancel₀ hD_ne
    have hab : D_wu = W₀ * aH + u₀ * bU := EuclideanDomain.gcd_eq_gcd_ab W₀ u₀
    calc D_wu * (aH * H + bU * U₁)
        = (D_wu * H) * aH + (D_wu * U₁) * bU := by ring
      _ = W₀ * aH + u₀ * bU := by rw [← hW_eq, ← hu_eq]
      _ = D_wu * 1 := by rw [← hab, mul_one]
  -- Helper: if `(X - C α)^k ∣ D_wu * U₁` and `U₁(α) ≠ 0`, then `(X - C α)^k ∣ D_wu`
  have hdvd_D_of_eval_U₁_ne : ∀ (α : L) (k : ℕ),
      Polynomial.eval α U₁ ≠ 0 →
      (Polynomial.X - Polynomial.C α) ^ k ∣ D_wu * U₁ →
      (Polynomial.X - Polynomial.C α) ^ k ∣ D_wu := by
    intro α k hU₁_α ⟨Q, hQ⟩
    obtain ⟨m_d, D₁, hD₁_α, hD_eq⟩ := exists_pow_X_sub_C_mul_of_ne_zero α hD_ne
    by_cases hkm : k ≤ m_d
    · refine ⟨(Polynomial.X - Polynomial.C α) ^ (m_d - k) * D₁, ?_⟩
      rw [hD_eq, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hkm]
    · exfalso
      have hmk : m_d < k := by omega
      have hlin_ne : (Polynomial.X - Polynomial.C α : Polynomial L) ≠ 0 :=
        Polynomial.X_sub_C_ne_zero α
      have hcancel : D₁ * U₁ =
          (Polynomial.X - Polynomial.C α) * ((Polynomial.X - Polynomial.C α) ^ (k - m_d - 1) * Q) := by
        apply mul_left_cancel₀ (pow_ne_zero m_d hlin_ne)
        calc (Polynomial.X - Polynomial.C α) ^ m_d * (D₁ * U₁)
            = ((Polynomial.X - Polynomial.C α) ^ m_d * D₁) * U₁ := by ring
          _ = D_wu * U₁ := by rw [← hD_eq]
          _ = (Polynomial.X - Polynomial.C α) ^ k * Q := hQ
          _ = (Polynomial.X - Polynomial.C α) ^ m_d *
                ((Polynomial.X - Polynomial.C α) *
                  ((Polynomial.X - Polynomial.C α) ^ (k - m_d - 1) * Q)) := by
              rw [← mul_assoc, ← mul_assoc, ← pow_succ, ← pow_add]
              congr 2; omega
      have hev := congrArg (Polynomial.eval α) hcancel
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        sub_self, zero_mul] at hev
      exact mul_ne_zero hD₁_α hU₁_α hev
  have hdeg_U₁_ge1 : 1 ≤ U₁.natDegree := by
    obtain ⟨Su, hSu_len, hu_fac⟩ := exists_list_linear_factors_algClosed u₀ hu₀
    rcases Su with _ | ⟨α, Su'⟩
    · exfalso; simp only [List.length_nil] at hSu_len; omega
    · have hu_α : Polynomial.eval α u₀ = 0 := by
        rw [hu_fac]
        simp [List.map_cons, List.prod_cons]
      obtain ⟨k, _, _, _, hu₀_k, hnot_dvd⟩ :=
        not_root_pow_dvd_wronskian_of_bezout hu₀ hbez α hu_α
      by_contra hU₁_deg0
      have hU₁_0 : U₁.natDegree = 0 := by omega
      have hU₁_C : U₁ = Polynomial.C (U₁.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hU₁_0
      have hc_ne : U₁.coeff 0 ≠ 0 := fun h0 => hU₁_ne (by rw [hU₁_C, h0, map_zero])
      have hU₁_α : Polynomial.eval α U₁ ≠ 0 := by rw [hU₁_C, Polynomial.eval_C]; exact hc_ne
      have hdvd_DU : (Polynomial.X - Polynomial.C α) ^ k ∣ D_wu * U₁ := by
        rw [← hu_eq]; exact ⟨_, hu₀_k⟩
      have hdvd_D := hdvd_D_of_eval_U₁_ne α k hU₁_α hdvd_DU
      exact hnot_dvd (dvd_trans hdvd_D ⟨H, hW_eq⟩)
  have hdeg_D : D_wu.natDegree + 1 ≤ u₀.natDegree := by
    have hmul_deg : u₀.natDegree = D_wu.natDegree + U₁.natDegree := by
      rw [hu_eq, Polynomial.natDegree_mul hD_ne hU₁_ne]
    omega
  refine ⟨D_wu, H, hD_ne, hH_ne, hW_eq, hdeg_D, ?_⟩
  intro β hH_β hu₀_β
  have hU₁_β : Polynomial.eval β U₁ ≠ 0 := by
    intro hU0
    have h1 := congrArg (Polynomial.eval β) hbez_HU
    simp only [Polynomial.eval_add, Polynomial.eval_mul, hH_β, hU0, mul_zero, add_zero,
      Polynomial.eval_one] at h1
    exact zero_ne_one h1
  obtain ⟨k, _, _, _, hu₀_k, hnot_dvd⟩ :=
    not_root_pow_dvd_wronskian_of_bezout hu₀ hbez β hu₀_β
  have hdvd_DU : (Polynomial.X - Polynomial.C β) ^ k ∣ D_wu * U₁ := by
    rw [← hu_eq]; exact ⟨_, hu₀_k⟩
  have hdvd_D := hdvd_D_of_eval_U₁_ne β k hU₁_β hdvd_DU
  exact hnot_dvd (dvd_trans hdvd_D ⟨H, hW_eq⟩)

/-- Exact degree of the velocity Wronskian `u₀ v₀' - v₀ u₀'` when `u₀ ≠ 0` and
`deg u₀ < deg v₀` in characteristic zero. -/
theorem natDegree_wronskian_of_lt
    {L : Type*} [Field L] [CharZero L]
    {u₀ v₀ : Polynomial L} (hu₀ : u₀ ≠ 0) (hlt : u₀.natDegree < v₀.natDegree) :
    (u₀ * v₀.derivative - v₀ * u₀.derivative).natDegree = u₀.natDegree + v₀.natDegree - 1 := by
  have hv₀_deg1 : 1 ≤ v₀.natDegree := by omega
  have hv₀ : v₀ ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hv₀_deg1; omega
  have hv₀'_ne : v₀.derivative ≠ 0 := by
    intro h0
    have hc := congrArg (fun P : Polynomial L => P.coeff (v₀.natDegree - 1)) h0
    rw [Polynomial.coeff_derivative, Polynomial.coeff_zero,
      show v₀.natDegree - 1 + 1 = v₀.natDegree by omega] at hc
    have hlc : v₀.coeff v₀.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hv₀
    have hcast : ((v₀.natDegree - 1 : ℕ) + 1 : L) ≠ 0 := by
      exact_mod_cast (by omega : v₀.natDegree - 1 + 1 ≠ 0)
    exact mul_ne_zero hlc hcast hc
  obtain ⟨_, hv₀'_deg, hv₀'_lc⟩ := natDegree_and_leadingCoeff_derivative_of_ne_zero hv₀'_ne
  let n := u₀.natDegree + v₀.natDegree - 1
  have hdeg1 : (u₀ * v₀.derivative).natDegree = n := by
    rw [Polynomial.natDegree_mul hu₀ hv₀'_ne, hv₀'_deg]; dsimp [n]; omega
  have hle : (u₀ * v₀.derivative - v₀ * u₀.derivative).natDegree ≤ n := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (le_of_eq hdeg1) ?_)
    by_cases hu₀' : u₀.derivative = 0
    · rw [hu₀', mul_zero, Polynomial.natDegree_zero]; omega
    · obtain ⟨hu_ge1, hu₀'_deg, _⟩ := natDegree_and_leadingCoeff_derivative_of_ne_zero hu₀'
      rw [Polynomial.natDegree_mul hv₀ hu₀', hu₀'_deg]; dsimp [n]; omega
  have hcoeff_ne : (u₀ * v₀.derivative - v₀ * u₀.derivative).coeff n ≠ 0 := by
    rw [Polynomial.coeff_sub]
    have hc1 : (u₀ * v₀.derivative).coeff n =
        u₀.leadingCoeff * (v₀.leadingCoeff * (v₀.natDegree : L)) := by
      rw [← hdeg1, ← Polynomial.leadingCoeff, Polynomial.leadingCoeff_mul, hv₀'_lc]
    by_cases hu₀' : u₀.derivative = 0
    · have hu_deg0 : u₀.natDegree = 0 := by
        by_contra hne0
        have hge1 : 1 ≤ u₀.natDegree := by omega
        have hc := congrArg (fun P : Polynomial L => P.coeff (u₀.natDegree - 1)) hu₀'
        rw [Polynomial.coeff_derivative, Polynomial.coeff_zero,
          show u₀.natDegree - 1 + 1 = u₀.natDegree by omega] at hc
        have hlc : u₀.coeff u₀.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hu₀
        have hcast : ((u₀.natDegree - 1 : ℕ) + 1 : L) ≠ 0 := by
          exact_mod_cast (by omega : u₀.natDegree - 1 + 1 ≠ 0)
        exact mul_ne_zero hlc hcast hc
      rw [hc1, hu₀', mul_zero, Polynomial.coeff_zero, sub_zero]
      exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hu₀)
        (mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hv₀)
          (Nat.cast_ne_zero.mpr (by omega)))
    · obtain ⟨hu_ge1, hu₀'_deg, hu₀'_lc⟩ := natDegree_and_leadingCoeff_derivative_of_ne_zero hu₀'
      have hdeg2 : (v₀ * u₀.derivative).natDegree = n := by
        rw [Polynomial.natDegree_mul hv₀ hu₀', hu₀'_deg]; dsimp [n]; omega
      have hc2 : (v₀ * u₀.derivative).coeff n =
          v₀.leadingCoeff * (u₀.leadingCoeff * (u₀.natDegree : L)) := by
        rw [← hdeg2, ← Polynomial.leadingCoeff, Polynomial.leadingCoeff_mul, hu₀'_lc]
      rw [hc1, hc2]
      have hfac : u₀.leadingCoeff * (v₀.leadingCoeff * (v₀.natDegree : L)) -
          v₀.leadingCoeff * (u₀.leadingCoeff * (u₀.natDegree : L)) =
          u₀.leadingCoeff * v₀.leadingCoeff * ((v₀.natDegree : L) - (u₀.natDegree : L)) := by ring
      rw [hfac]
      have hdiff_ne : ((v₀.natDegree : L) - (u₀.natDegree : L)) ≠ 0 := by
        intro h0
        have heq : (v₀.natDegree : L) = (u₀.natDegree : L) := sub_eq_zero.mp h0
        exact Nat.ne_of_gt hlt (Nat.cast_injective heq)
      exact mul_ne_zero
        (mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hu₀)
          (Polynomial.leadingCoeff_ne_zero.mpr hv₀))
        hdiff_ne
  exact le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hcoeff_ne)

/-- Whenever `u₀(β) ≠ 0` and `deg u₀ < deg v₀` in characteristic zero, `(X - C β)^(deg v₀)`
cannot divide `u₀ v₀' - v₀ u₀'`. -/
theorem not_pow_dvd_wronskian_of_eval_ne_zero
    {L : Type*} [Field L] [CharZero L]
    {u₀ v₀ : Polynomial L} (β : L)
    (hu_β : Polynomial.eval β u₀ ≠ 0) (hlt : u₀.natDegree < v₀.natDegree) :
    ¬ ((Polynomial.X - Polynomial.C β) ^ v₀.natDegree ∣ u₀ * v₀.derivative - v₀ * u₀.derivative) := by
  intro hdvd
  let c₀ : L := Polynomial.eval β v₀ * (Polynomial.eval β u₀)⁻¹
  let v_t : Polynomial L := v₀ - Polynomial.C c₀ * u₀
  have hW_eq : u₀ * v_t.derivative - v_t * u₀.derivative =
      u₀ * v₀.derivative - v₀ * u₀.derivative := by
    dsimp [v_t]
    rw [Polynomial.derivative_sub, Polynomial.derivative_C_mul]
    ring
  have hdeg_Cu : (Polynomial.C c₀ * u₀).natDegree < v₀.natDegree :=
    lt_of_le_of_lt (Polynomial.natDegree_C_mul_le c₀ u₀) hlt
  have hdeg_vt : v_t.natDegree = v₀.natDegree :=
    Polynomial.natDegree_sub_eq_left_of_natDegree_lt hdeg_Cu
  have hvt_ne : v_t ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg_vt; omega
  have hvt_β : Polynomial.eval β v_t = 0 := by
    dsimp [v_t, c₀]
    rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      mul_assoc, inv_mul_cancel₀ hu_β, mul_one, sub_self]
  obtain ⟨k, v₁, hv₁_β, hvt_fac⟩ := exists_pow_X_sub_C_mul_of_ne_zero β hvt_ne
  have hk_ge1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · exfalso; rw [hvt_fac, pow_zero, one_mul] at hvt_β; exact hv₁_β hvt_β
    · exact hpos
  have hv₁_ne : v₁ ≠ 0 := fun h0 => hv₁_β (by rw [h0, Polynomial.eval_zero])
  have hlin_ne : (Polynomial.X - Polynomial.C β : Polynomial L) ≠ 0 :=
    Polynomial.X_sub_C_ne_zero β
  have hk_le : k ≤ v₀.natDegree := by
    have h1 : v_t.natDegree = ((Polynomial.X - Polynomial.C β) ^ k).natDegree + v₁.natDegree := by
      rw [hvt_fac, Polynomial.natDegree_mul (pow_ne_zero k hlin_ne) hv₁_ne]
    rw [hdeg_vt, Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one] at h1
    omega
  rw [← hW_eq] at hdvd
  rcases hdvd with ⟨Q, hQ⟩
  let R₁ : Polynomial L :=
    Polynomial.C (k : L) * u₀ * v₁ +
      (Polynomial.X - Polynomial.C β) * (u₀ * v₁.derivative - v₁ * u₀.derivative)
  have hW_fac : u₀ * v_t.derivative - v_t * u₀.derivative =
      (Polynomial.X - Polynomial.C β) ^ (k - 1) * R₁ := by
    have hk_pow : (Polynomial.X - Polynomial.C β) ^ k =
        (Polynomial.X - Polynomial.C β) ^ (k - 1) * (Polynomial.X - Polynomial.C β) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    have hvt_d : v_t.derivative =
        Polynomial.C (k : L) * (Polynomial.X - Polynomial.C β) ^ (k - 1) * v₁ +
          (Polynomial.X - Polynomial.C β) ^ k * v₁.derivative := by
      rw [hvt_fac, Polynomial.derivative_mul, derivative_X_sub_C_pow]
    dsimp only [R₁]
    rw [hvt_d, hvt_fac, hk_pow]
    ring
  have hcancel : R₁ =
      (Polynomial.X - Polynomial.C β) *
        ((Polynomial.X - Polynomial.C β) ^ (v₀.natDegree - k) * Q) := by
    apply mul_left_cancel₀ (pow_ne_zero (k - 1) hlin_ne)
    calc (Polynomial.X - Polynomial.C β) ^ (k - 1) * R₁
        = u₀ * v_t.derivative - v_t * u₀.derivative := hW_fac.symm
      _ = (Polynomial.X - Polynomial.C β) ^ v₀.natDegree * Q := hQ
      _ = (Polynomial.X - Polynomial.C β) ^ (k - 1) *
            ((Polynomial.X - Polynomial.C β) *
              ((Polynomial.X - Polynomial.C β) ^ (v₀.natDegree - k) * Q)) := by
          rw [← mul_assoc, ← mul_assoc, ← pow_succ, ← pow_add]
          congr 2; omega
  have hev := congrArg (Polynomial.eval β) hcancel
  simp only [R₁, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero] at hev
  exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hu_β) hv₁_β hev

private theorem isUnit_linear_factor_of_wronskian_root_dvd_bivHomog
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
          (bivHomog m_uv u₀ G₀ W₁ - MvPolynomial.C (Polynomial.eval β u₀) * G₀ ^ m_uv) := by ring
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
    have hδW : δ ∣ W₁ := by
      have hadd : W₁ = (W₁ - MvPolynomial.C β * G₀) + MvPolynomial.C β * G₀ := by ring
      rw [hadd]
      exact dvd_add hδL (dvd_mul_of_dvd_right hδG _)
    exact hrel_GW hδG hδW
  exact (hrel_lin.pow_left) hdvd_Gm dvd_rfl

private theorem aeval_const_X_aeval_X1_uncond {L : Type*} [Field L] (c : Polynomial L)
    (f : Polynomial L) :
    MvPolynomial.aeval ![c, (Polynomial.X : Polynomial L)]
      (Polynomial.aeval (X 1 : MvPolynomial (Fin 2) L) f) = f := by
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
  | monomial n a =>
    simp [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq, Polynomial.C_mul_X_pow_eq_monomial]

private theorem not_isUnit_Qgamma_and_linear_W1_of_projectiveFiber
    {L : Type*} [Field L] [CharZero L]
    {p q u₀ v₀ : Polynomial L}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v₀ = q.derivative * u₀) (hu₀ : u₀ ≠ 0)
    (m k : ℕ)
    (φ : FractionRing (MvPolynomial (Fin 2) L) ≃ₐ[L] FractionRing (MvPolynomial (Fin 2) L))
    {F₁ Q_γ G₀ W₁ : MvPolynomial (Fin 2) L} (hG₀ : G₀ ≠ 0)
    (hφ_w : φ (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 1)) =
      algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) W₁ /
        algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) G₀)
    (hF₁ : algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) F₁ =
      φ (sweepFieldEmbedding hwr hpar hu₀
        (laurentMonomialCremona L (-1) 0 (-(m : ℤ)) 1 (Or.inr (by ring))
          (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 0)))))
    (hpull :
      let am := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
      φ.symm (am (Q_γ * G₀ ^ k)) = - am (X 0) * φ.symm (am (F₁ ^ m)))
    (hu_Qγ : IsUnit Q_γ) (β : L) (hu_lin : IsUnit (W₁ - MvPolynomial.C β * G₀)) :
    False := by
  let am := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
  have hinj : Function.Injective am := IsFractionRing.injective _ _
  have hC_sym : ∀ c : L, φ.symm (am (MvPolynomial.C c)) = am (MvPolynomial.C c) := by
    intro c
    have hCa : am (MvPolynomial.C c) = algebraMap L _ c := by
      rw [IsScalarTower.algebraMap_apply L (MvPolynomial (Fin 2) L), MvPolynomial.algebraMap_eq]
    rw [hCa, AlgEquiv.commutes]
  obtain ⟨c_q, hcq_ne, hQγ_C⟩ := exists_eq_C_of_isUnit_mvPoly hu_Qγ
  obtain ⟨c₁, hc₁_ne, hlin_C⟩ := exists_eq_C_of_isUnit_mvPoly hu_lin
  have hW₁_eq : W₁ = MvPolynomial.C β * G₀ + MvPolynomial.C c₁ := by
    linear_combination hlin_C
  have hG₀_am : am G₀ ≠ 0 := fun h0 => hG₀ (hinj (h0.trans (map_zero am).symm))
  have hG₀_sym_ne : φ.symm (am G₀) ≠ 0 :=
    fun h0 => hG₀_am (φ.symm.injective (h0.trans (map_zero φ.symm).symm))
  have hG₀_rel : φ.symm (am G₀) * am (X 1 - MvPolynomial.C β) = am (MvPolynomial.C c₁) := by
    have hw_sym : am (X 1) = φ.symm (am W₁) / φ.symm (am G₀) := by
      have h1 := congrArg φ.symm hφ_w
      rw [φ.symm_apply_apply, map_div₀] at h1
      exact h1
    have hmul : am (X 1) * φ.symm (am G₀) = φ.symm (am W₁) := by
      rw [hw_sym, div_mul_cancel₀ _ hG₀_sym_ne]
    rw [hW₁_eq, map_add, map_mul, map_add, map_mul, hC_sym β, hC_sym c₁] at hmul
    rw [map_sub]
    linear_combination hmul
  let ev₀ : MvPolynomial (Fin 2) L →ₐ[L] Polynomial L :=
    MvPolynomial.aeval ![(0 : Polynomial L), Polynomial.X]
  let ev₁ : MvPolynomial (Fin 2) L →ₐ[L] Polynomial L :=
    MvPolynomial.aeval ![(1 : Polynomial L), Polynomial.X]
  have hev₀_T₁ : ev₀ (sweepT₁ p u₀) = p := by
    dsimp [ev₀, sweepT₁]; simp [aeval_const_X_aeval_X1_uncond]
  have hev₁_T₁ : ev₁ (sweepT₁ p u₀) = p + u₀ := by
    dsimp [ev₁, sweepT₁]; simp [aeval_const_X_aeval_X1_uncond]
  have hT₁_ne : sweepT₁ p u₀ ≠ 0 := by
    intro h0
    have hp0 : p = 0 := by rw [← hev₀_T₁, h0, map_zero]
    have hpu0 : p + u₀ = 0 := by rw [← hev₁_T₁, h0, map_zero]
    rw [hp0, zero_add] at hpu0
    exact hu₀ hpu0
  have hT₁_am_ne : am (sweepT₁ p u₀) ≠ 0 :=
    fun h0 => hT₁_ne (hinj (h0.trans (map_zero am).symm))
  have hF₁_sym : φ.symm (am F₁) = (am (sweepT₁ p u₀))⁻¹ := by
    have h1 := congrArg φ.symm hF₁
    rw [φ.symm_apply_apply] at h1
    dsimp [am] at h1 ⊢
    rw [h1, laurentMonomialCremona_X_zero, zpow_neg_one, zpow_zero, mul_one,
      map_inv₀, sweepFieldEmbedding_algebraMap]; simp
  have hFm_sym : φ.symm (am (F₁ ^ m)) = (am (sweepT₁ p u₀) ^ m)⁻¹ := by
    rw [map_pow, map_pow, hF₁_sym, inv_pow]
  have hT₁m_am_ne : am (sweepT₁ p u₀) ^ m ≠ 0 := pow_ne_zero m hT₁_am_ne
  have hpull' : φ.symm (am (Q_γ * G₀ ^ k)) = - am (X 0) * φ.symm (am (F₁ ^ m)) := hpull
  rw [map_mul, map_mul, map_pow, map_pow, hQγ_C, hC_sym c_q, hFm_sym] at hpull'
  have hcleared_am :
      am (MvPolynomial.C (c_q * c₁ ^ k) * (sweepT₁ p u₀) ^ m) =
        am (- X 0 * (X 1 - MvPolynomial.C β) ^ k) := by
    rw [MvPolynomial.C_mul, MvPolynomial.C_pow, map_mul, map_mul, map_pow, map_pow,
      map_mul, map_neg, map_pow]
    calc am (MvPolynomial.C c_q) * am (MvPolynomial.C c₁) ^ k * am (sweepT₁ p u₀) ^ m
        = am (MvPolynomial.C c_q) * (φ.symm (am G₀) * am (X 1 - MvPolynomial.C β)) ^ k *
            am (sweepT₁ p u₀) ^ m := by rw [hG₀_rel]
      _ = (am (MvPolynomial.C c_q) * φ.symm (am G₀) ^ k) * am (sweepT₁ p u₀) ^ m *
            am (X 1 - MvPolynomial.C β) ^ k := by rw [mul_pow]; ring
      _ = (- am (X 0) * (am (sweepT₁ p u₀) ^ m)⁻¹) * am (sweepT₁ p u₀) ^ m *
            am (X 1 - MvPolynomial.C β) ^ k := by rw [hpull']
      _ = - am (X 0) * am (X 1 - MvPolynomial.C β) ^ k := by
          rw [mul_assoc (- am (X 0)), inv_mul_cancel₀ hT₁m_am_ne, mul_one]
  have hcleared := hinj hcleared_am
  have hev₀_eq := congrArg ev₀ hcleared
  have hev₀_C : ev₀ (MvPolynomial.C (c_q * c₁ ^ k)) = Polynomial.C (c_q * c₁ ^ k) := by
    dsimp [ev₀]; rw [MvPolynomial.aeval_C, Polynomial.algebraMap_eq]
  have hev₀_X0 : ev₀ (X 0) = 0 := by dsimp [ev₀]; simp
  have hev₀_rhs : ev₀ (- X 0 * (X 1 - MvPolynomial.C β) ^ k) = 0 := by
    rw [map_mul, map_neg, hev₀_X0, neg_zero, zero_mul]
  rw [hev₀_rhs, map_mul, map_pow, hev₀_C, hev₀_T₁] at hev₀_eq
  have hc_prod_ne : c_q * c₁ ^ k ≠ 0 := mul_ne_zero hcq_ne (pow_ne_zero k hc₁_ne)
  have hpm0 : p ^ m = 0 :=
    (mul_eq_zero.mp hev₀_eq).resolve_left (Polynomial.C_ne_zero.mpr hc_prod_ne)
  have hp0 : p = 0 := eq_zero_of_pow_eq_zero hpm0
  apply hwr
  rw [hp0, Polynomial.derivative_zero, Polynomial.derivative_zero, zero_mul, mul_zero]

private theorem not_two_distinct_linear_W1_units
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
  have hdiff : MvPolynomial.C (β₂ - β₁) * G₀ = MvPolynomial.C (c₁ - c₂) := by
    rw [map_sub, map_sub]
    linear_combination hc₁ - hc₂
  have hβ_sub : β₂ - β₁ ≠ 0 := sub_ne_zero.mpr hβ_ne
  let g₀ : L := (β₂ - β₁)⁻¹ * (c₁ - c₂)
  have hG₀_C : G₀ = MvPolynomial.C g₀ := by
    dsimp [g₀]
    have hc : (MvPolynomial.C (β₂ - β₁)⁻¹ : MvPolynomial (Fin 2) L) *
        MvPolynomial.C (β₂ - β₁) = 1 := by
      rw [← MvPolynomial.C_mul, inv_mul_cancel₀ hβ_sub, map_one]
    calc G₀ = MvPolynomial.C (β₂ - β₁)⁻¹ * (MvPolynomial.C (β₂ - β₁) * G₀) := by
          rw [← mul_assoc, hc, one_mul]
      _ = MvPolynomial.C ((β₂ - β₁)⁻¹ * (c₁ - c₂)) := by
          rw [hdiff, ← MvPolynomial.C_mul]
  have hg₀_ne : g₀ ≠ 0 := fun h0 => hG₀ (by rw [hG₀_C, h0, map_zero])
  have hW₁_C : W₁ = MvPolynomial.C (β₁ * g₀ + c₁) := by
    have h1 : W₁ = MvPolynomial.C β₁ * G₀ + MvPolynomial.C c₁ := by linear_combination hc₁
    rw [h1, hG₀_C, ← MvPolynomial.C_mul, ← MvPolynomial.C_add]
  have hC_alg : ∀ c : L, am (MvPolynomial.C c) = algebraMap L _ c := by
    intro c
    rw [IsScalarTower.algebraMap_apply L (MvPolynomial (Fin 2) L), MvPolynomial.algebraMap_eq]
  have hφ_const : φ (am (X 1)) = am (MvPolynomial.C ((β₁ * g₀ + c₁) * g₀⁻¹)) := by
    have hφ_w' : φ (am (X 1)) = am W₁ / am G₀ := hφ_w
    rw [hφ_w', hW₁_C, hG₀_C]
    have hg_am : am (MvPolynomial.C g₀) ≠ 0 :=
      fun h0 => hg₀_ne (MvPolynomial.C_eq_zero.mp (hinj (h0.trans (map_zero am).symm)))
    have hinv_am : am (MvPolynomial.C g₀⁻¹) = (am (MvPolynomial.C g₀))⁻¹ := by
      apply mul_left_cancel₀ hg_am
      rw [← map_mul, ← MvPolynomial.C_mul, mul_inv_cancel₀ hg₀_ne, map_one, map_one,
        mul_inv_cancel₀ hg_am]
    have hprod_C : am (MvPolynomial.C ((β₁ * g₀ + c₁) * g₀⁻¹)) =
        am (MvPolynomial.C (β₁ * g₀ + c₁)) * am (MvPolynomial.C g₀⁻¹) := by
      rw [MvPolynomial.C_mul, map_mul]
    rw [hprod_C, hinv_am, div_eq_mul_inv]
  have hX1_am : am (X 1) = am (MvPolynomial.C ((β₁ * g₀ + c₁) * g₀⁻¹)) := by
    have h1 := congrArg φ.symm hφ_const
    rw [φ.symm_apply_apply, hC_alg, AlgEquiv.commutes, ← hC_alg] at h1
    exact h1
  have hX1_C : (X 1 : MvPolynomial (Fin 2) L) = MvPolynomial.C ((β₁ * g₀ + c₁) * g₀⁻¹) :=
    hinj hX1_am
  have hev0 := congrArg (MvPolynomial.aeval ![(0 : L), 0]) hX1_C
  have hev1 := congrArg (MvPolynomial.aeval ![(0 : L), 1]) hX1_C
  simp only [MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero,
    MvPolynomial.aeval_C] at hev0 hev1
  exact zero_ne_one (hev0.trans hev1.symm)

/-- **Unconditional All-Curve, All-Velocity, All-Multiplicity Exclusion of Projective-Fiber
Post-Cremona `Ψ_m(U, V) = (1/U, V / U^m)` (`m ≥ 2`) Over Algebraically Closed Fields `L`**:
Excludes **100% of `φ ∈ Cr₂(L)`** against `Ψ_m` for **all `m ≥ 2`** and **all** non-collinear
polynomial curves `(p, q)` and primitive coprime velocities `(u₀, v₀)`. -/
theorem not_isPlanarKellerPair_of_arbitrary_preCremona_allMultiplicityProjectiveFiber_unconditional_algClosed
    {L : Type*} [Field L] [CharZero L] [IsAlgClosed L]
    {p q u₀ v₀ au bv : Polynomial L}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v₀ = q.derivative * u₀) (hu₀ : u₀ ≠ 0)
    (hbez : au * u₀ + bv * v₀ = 1)
    (m : ℕ) (hm : 2 ≤ m)
    (φ : FractionRing (MvPolynomial (Fin 2) L) ≃ₐ[L] FractionRing (MvPolynomial (Fin 2) L))
    {F₁ F₂ : MvPolynomial (Fin 2) L}
    (hF₁ : algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) F₁ =
      φ (sweepFieldEmbedding hwr hpar hu₀
        (laurentMonomialCremona L (-1) 0 (-(m : ℤ)) 1 (Or.inr (by ring))
          (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 0)))))
    (hF₂ : algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) F₂ =
      φ (sweepFieldEmbedding hwr hpar hu₀
        (laurentMonomialCremona L (-1) 0 (-(m : ℤ)) 1 (Or.inr (by ring))
          (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 1))))) :
    ¬ IsPlanarKellerPair F₁ F₂ := by
  rcases Nat.eq_zero_or_pos u₀.natDegree with hu₀_0 | hu₀_pos
  · exact not_isPlanarKellerPair_of_arbitrary_preCremona_allMultiplicityProjectiveFiberPost_algClosed
      hwr hpar hu₀ hbez m hm hu₀_0 φ hF₁ hF₂
  obtain ⟨⟨hm_uv_ge1, _⟩, _, ⟨hW₀_ge, _⟩, _, _⟩ :=
    exact_velocity_wronskian_degree_laws hwr hpar hu₀ hbez
  let m_uv := max u₀.natDegree v₀.natDegree
  let W₀ := u₀ * v₀.derivative - v₀ * u₀.derivative
  have hW₀_ne : W₀ ≠ 0 := velocity_wronskian_ne_zero hwr hpar hu₀
  by_cases hu_lt_v : u₀.natDegree < v₀.natDegree
  · -- Case B: `1 ≤ deg u₀ < deg v₀`, so `H` has at least two distinct roots `β₁ ≠ β₂`
    intro hK
    let am := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
    have hinj := IsFractionRing.injective (MvPolynomial (Fin 2) L)
      (FractionRing (MvPolynomial (Fin 2) L))
    let Ψm := laurentMonomialCremona L (-1) 0 (-(m : ℤ)) 1 (Or.inr (by ring))
    let M : MvPolynomial (Fin 2) L := (X 0) ^ m
    let R₁ : MvPolynomial (Fin 2) L := (X 0) ^ (m - 1)
    let R₂ : MvPolynomial (Fin 2) L := X 1
    have hX0_ne : (X 0 : MvPolynomial (Fin 2) L) ≠ 0 := MvPolynomial.X_ne_zero 0
    have hM : M ≠ 0 := pow_ne_zero m hX0_ne
    have hX0F_ne : am (X 0) ≠ 0 := fun h0 => hX0_ne (hinj (h0.trans (map_zero am).symm))
    have hΨ_inv0 : Ψm.symm (am (X 0)) = am R₁ / am M := by
      change (laurentMonomialCremona L (-1) 0 (-(m : ℤ)) 1 (Or.inr (by ring))).symm (am (X 0)) = _
      dsimp [am, M, R₁]; rw [laurentMonomialCremona_symm_X_zero]
      have h1 : ((-1 : ℤ) * 1 - 0 * -(m : ℤ)) * 1 = -1 := by ring
      have h2 : -((-1 : ℤ) * 1 - 0 * -(m : ℤ)) * 0 = 0 := by ring
      rw [h1, h2, zpow_neg_one, zpow_zero, mul_one]
      have hm_split : m = (m - 1) + 1 := by omega
      nth_rw 2 [hm_split]; rw [pow_succ, map_mul, map_pow]; field_simp [hX0F_ne]
    have hΨ_inv1 : Ψm.symm (am (X 1)) = am R₂ / am M := by
      change (laurentMonomialCremona L (-1) 0 (-(m : ℤ)) 1 (Or.inr (by ring))).symm (am (X 1)) = _
      dsimp [am, M, R₂]; rw [laurentMonomialCremona_symm_X_one]
      have h1 : -((-1 : ℤ) * 1 - 0 * -(m : ℤ)) * -(m : ℤ) = -(m : ℤ) := by ring
      have h2 : ((-1 : ℤ) * 1 - 0 * -(m : ℤ)) * -1 = 1 := by ring
      rw [h1, h2, zpow_neg, zpow_natCast, zpow_one, map_pow]; field_simp [hX0F_ne]
    obtain ⟨W₁, G₀, hG₀, hrel_GW_symm, hφ_w⟩ := exists_relPrime_div_rep (φ (am (X 1)))
    have hrel_GW : IsRelPrime G₀ W₁ := hrel_GW_symm.symm
    obtain ⟨G₂, Q₂, Q_γ, ⟨hMF_G₂, hG₂_ne⟩, _, _, _, hdual_bal, ⟨_, ⟨hQ₂_W, _, _, _⟩, _⟩⟩ :=
      universal_reduced_sweepEliminant_cramer_bezout hwr hpar hu₀ hbez φ Ψm
        hM hΨ_inv0 hΨ_inv1 hF₁ hF₂ hK hG₀ hrel_GW hφ_w
    rcases hK with ⟨κ, hκ⟩
    have hK' : IsPlanarKellerPair F₁ F₂ := ⟨κ, hκ⟩
    let κ_inv : L := ↑κ⁻¹
    have hC_cancel : (MvPolynomial.C κ_inv : MvPolynomial (Fin 2) L) * jacobianBracket F₁ F₂ = 1 := by
      rw [hκ, ← MvPolynomial.C_mul]
      change (MvPolynomial.C ((↑κ⁻¹ : L) * (↑κ : L)) : MvPolynomial (Fin 2) L) = 1
      rw [Units.inv_mul, map_one]
    have hbal1 := hdual_bal κ_inv hC_cancel 1
    have hM_poly :
        Polynomial.aeval (X 0 : MvPolynomial (Fin 2) L) ((Polynomial.X : Polynomial L) ^ m) = M := by
      dsimp [M]; simp
    have hR₁_poly :
        Polynomial.aeval (X 0 : MvPolynomial (Fin 2) L)
          ((Polynomial.X : Polynomial L) ^ (m - 1)) = R₁ := by
      dsimp [R₁]; simp
    have hR₂_poly :
        Polynomial.aeval (X 0 : MvPolynomial (Fin 2) L) (1 : Polynomial L) * X 1 +
          Polynomial.aeval (X 0 : MvPolynomial (Fin 2) L) (0 : Polynomial L) = R₂ := by
      dsimp [R₂]; simp
    have hMF_poly :
        MvPolynomial.aeval ![F₁, F₂]
          (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) L)
            ((Polynomial.X : Polynomial L) ^ m)) =
        G₀ ^ ((v₀ * p - u₀ * q).natDegree - max u₀.natDegree v₀.natDegree) * G₂ := by
      rw [hM_poly]; exact hMF_G₂
    rw [← hM_poly, ← hR₁_poly, ← hR₂_poly] at hbal1
    obtain ⟨_, _, _, _, hBW_dvd_Bu⟩ :=
      fiberAffineDeJonquieres_reducedEliminant_quotient_law hwr hpar hu₀
        (pow_ne_zero m (Polynomial.X_ne_zero : (Polynomial.X : Polynomial L) ≠ 0))
        hK' hG₀ hG₂_ne hMF_poly hQ₂_W κ_inv hbal1
    simp only [map_one, one_mul] at hBW_dvd_Bu
    obtain ⟨D_wu, H, hD_ne, hH_ne, hW_DH, hdeg_D, hH_cop⟩ :=
      exists_wronskian_coprime_quotient_algClosed hu₀_pos hbez hW₀_ne
    have hW_deg := natDegree_wronskian_of_lt hu₀ hu_lt_v
    have hWH_deg : (u₀ * v₀.derivative - v₀ * u₀.derivative).natDegree =
        D_wu.natDegree + H.natDegree := by
      rw [hW_DH, Polynomial.natDegree_mul hD_ne hH_ne]
    have hv_le_H : v₀.natDegree ≤ H.natDegree := by omega
    obtain ⟨SH, hSH_len, hH_fac⟩ := exists_list_linear_factors_algClosed H hH_ne
    rcases SH with _ | ⟨β₁, SH'⟩
    · exfalso; simp only [List.length_nil] at hSH_len; omega
    have hH_β₁ : Polynomial.eval β₁ H = 0 := by
      rw [hH_fac]; simp [List.map_cons, List.prod_cons]
    have hnot_all_β₁ : ¬ (∀ β ∈ (β₁ :: SH'), β = β₁) := by
      intro hall
      have hprod_eq : ∀ L_s : List L, (∀ β ∈ L_s, β = β₁) →
          (L_s.map (fun β => Polynomial.X - Polynomial.C β)).prod =
            (Polynomial.X - Polynomial.C β₁) ^ L_s.length := by
        intro L_s hLs
        induction L_s with
        | nil => simp
        | cons b bs ih =>
          have hb : b = β₁ := hLs b (by simp)
          simp only [List.map_cons, List.prod_cons, List.length_cons, hb,
            ih (fun x hx => hLs x (List.mem_cons_of_mem b hx)), pow_succ, mul_comm]
      have hH_pow : H = Polynomial.C H.leadingCoeff *
          (Polynomial.X - Polynomial.C β₁) ^ H.natDegree := by
        calc H = Polynomial.C H.leadingCoeff *
                ((β₁ :: SH').map (fun β => Polynomial.X - Polynomial.C β)).prod := hH_fac
          _ = Polynomial.C H.leadingCoeff *
                (Polynomial.X - Polynomial.C β₁) ^ (β₁ :: SH').length := by
              rw [hprod_eq (β₁ :: SH') hall]
          _ = Polynomial.C H.leadingCoeff *
                (Polynomial.X - Polynomial.C β₁) ^ H.natDegree := by rw [hSH_len]
      have hdvd_W : (Polynomial.X - Polynomial.C β₁) ^ v₀.natDegree ∣
          u₀ * v₀.derivative - v₀ * u₀.derivative := by
        refine ⟨D_wu * Polynomial.C H.leadingCoeff *
          (Polynomial.X - Polynomial.C β₁) ^ (H.natDegree - v₀.natDegree), ?_⟩
        have hpow_split : (Polynomial.X - Polynomial.C β₁) ^ H.natDegree =
            (Polynomial.X - Polynomial.C β₁) ^ v₀.natDegree *
              (Polynomial.X - Polynomial.C β₁) ^ (H.natDegree - v₀.natDegree) := by
          rw [← pow_add, Nat.add_sub_of_le hv_le_H]
        calc u₀ * v₀.derivative - v₀ * u₀.derivative
            = D_wu * H := hW_DH
          _ = D_wu * (Polynomial.C H.leadingCoeff *
                (Polynomial.X - Polynomial.C β₁) ^ H.natDegree) := by
              nth_rw 1 [hH_pow]
          _ = (Polynomial.X - Polynomial.C β₁) ^ v₀.natDegree *
                (D_wu * Polynomial.C H.leadingCoeff *
                  (Polynomial.X - Polynomial.C β₁) ^ (H.natDegree - v₀.natDegree)) := by
              rw [hpow_split]; ring
      exact not_pow_dvd_wronskian_of_eval_ne_zero β₁ (hH_cop β₁ hH_β₁) hu_lt_v hdvd_W
    push Not at hnot_all_β₁
    rcases hnot_all_β₁ with ⟨β₂, hβ₂_mem, hβ₂_ne⟩
    have hH_β₂ : Polynomial.eval β₂ H = 0 := by
      have hmem_map : (Polynomial.X - Polynomial.C β₂ : Polynomial L) ∈
          (β₁ :: SH').map (fun β => Polynomial.X - Polynomial.C β) :=
        List.mem_map.mpr ⟨β₂, hβ₂_mem, rfl⟩
      rcases List.dvd_prod hmem_map with ⟨Q_s, hQs⟩
      rw [hH_fac, hQs]
      simp [Polynomial.eval_mul, Polynomial.eval_sub]
    have hW_β₁ : Polynomial.eval β₁ W₀ = 0 := by
      dsimp [W₀]; rw [hW_DH, Polynomial.eval_mul, hH_β₁, mul_zero]
    have hW_β₂ : Polynomial.eval β₂ W₀ = 0 := by
      dsimp [W₀]; rw [hW_DH, Polynomial.eval_mul, hH_β₂, mul_zero]
    have hu_lin1 := isUnit_linear_factor_of_wronskian_root_dvd_bivHomog
      (le_max_left u₀.natDegree v₀.natDegree) hrel_GW hBW_dvd_Bu β₁ hW_β₁ (hH_cop β₁ hH_β₁)
    have hu_lin2 := isUnit_linear_factor_of_wronskian_root_dvd_bivHomog
      (le_max_left u₀.natDegree v₀.natDegree) hrel_GW hBW_dvd_Bu β₂ hW_β₂ (hH_cop β₂ hH_β₂)
    exact not_two_distinct_linear_W1_units φ hG₀ hφ_w hβ₂_ne hu_lin1 hu_lin2
  · -- Case A: `u₀.natDegree = m_uv` (`v₀.natDegree ≤ u₀.natDegree`)
    have hu₀_max : u₀.natDegree = m_uv := by dsimp [m_uv]; omega
    by_cases hW₀_min : W₀.natDegree = m_uv - 1
    · exact not_isPlanarKellerPair_of_arbitrary_preCremona_allMultiplicityProjectiveFiber_u0_max_W0_min_algClosed
        hwr hpar hu₀ hbez m hm hu₀_max hW₀_min φ hF₁ hF₂
    -- Subcase A2: `u₀.natDegree = m_uv` and `m_uv ≤ W₀.natDegree`
    have hW₀_ge_m : m_uv ≤ W₀.natDegree := by dsimp [W₀, m_uv] at hW₀_ge hW₀_min ⊢; omega
    intro hK
    let am := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
    have hinj := IsFractionRing.injective (MvPolynomial (Fin 2) L)
      (FractionRing (MvPolynomial (Fin 2) L))
    let Ψm := laurentMonomialCremona L (-1) 0 (-(m : ℤ)) 1 (Or.inr (by ring))
    let M : MvPolynomial (Fin 2) L := (X 0) ^ m
    let R₁ : MvPolynomial (Fin 2) L := (X 0) ^ (m - 1)
    let R₂ : MvPolynomial (Fin 2) L := X 1
    have hX0_ne : (X 0 : MvPolynomial (Fin 2) L) ≠ 0 := MvPolynomial.X_ne_zero 0
    have hM : M ≠ 0 := pow_ne_zero m hX0_ne
    have hX0F_ne : am (X 0) ≠ 0 := fun h0 => hX0_ne (hinj (h0.trans (map_zero am).symm))
    have hΨ_inv0 : Ψm.symm (am (X 0)) = am R₁ / am M := by
      change (laurentMonomialCremona L (-1) 0 (-(m : ℤ)) 1 (Or.inr (by ring))).symm (am (X 0)) = _
      dsimp [am, M, R₁]; rw [laurentMonomialCremona_symm_X_zero]
      have h1 : ((-1 : ℤ) * 1 - 0 * -(m : ℤ)) * 1 = -1 := by ring
      have h2 : -((-1 : ℤ) * 1 - 0 * -(m : ℤ)) * 0 = 0 := by ring
      rw [h1, h2, zpow_neg_one, zpow_zero, mul_one]
      have hm_split : m = (m - 1) + 1 := by omega
      nth_rw 2 [hm_split]; rw [pow_succ, map_mul, map_pow]; field_simp [hX0F_ne]
    have hΨ_inv1 : Ψm.symm (am (X 1)) = am R₂ / am M := by
      change (laurentMonomialCremona L (-1) 0 (-(m : ℤ)) 1 (Or.inr (by ring))).symm (am (X 1)) = _
      dsimp [am, M, R₂]; rw [laurentMonomialCremona_symm_X_one]
      have h1 : -((-1 : ℤ) * 1 - 0 * -(m : ℤ)) * -(m : ℤ) = -(m : ℤ) := by ring
      have h2 : ((-1 : ℤ) * 1 - 0 * -(m : ℤ)) * -1 = 1 := by ring
      rw [h1, h2, zpow_neg, zpow_natCast, zpow_one, map_pow]; field_simp [hX0F_ne]
    have hirr_X0 : Irreducible (X 0 : MvPolynomial (Fin 2) L) := by
      have heq : (X 0 : MvPolynomial (Fin 2) L) =
          MvPolynomial.C 1 * X 0 + MvPolynomial.C 0 * X 1 + MvPolynomial.C 0 := by simp
      rw [heq]; exact irreducible_linear_mvPoly (Or.inl one_ne_zero)
    have hsqF₁ : Squarefree F₁ := by simpa using (squarefree_aeval_of_irreducible hK hirr_X0).1
    have hrel_F₁F₂ : IsRelPrime F₁ F₂ := isRelPrime_of_isPlanarKellerPair hK
    obtain ⟨W₁, G₀, hG₀, hrel_GW_symm, hφ_w⟩ := exists_relPrime_div_rep (φ (am (X 1)))
    have hrel_GW : IsRelPrime G₀ W₁ := hrel_GW_symm.symm
    obtain ⟨G₂, Q₂, Q_γ, ⟨hMF_G₂, hG₂_ne⟩, ⟨hstar1, hrel_uv⟩, _,
        hQ₂_pull, hdual_bal, ⟨hQ₂_dvd_GJ, ⟨hQ₂_W, hQγ_ne, _, _⟩, ⟨hBu_Qγ, _⟩⟩⟩ :=
      universal_reduced_sweepEliminant_cramer_bezout hwr hpar hu₀ hbez φ Ψm
        hM hΨ_inv0 hΨ_inv1 hF₁ hF₂ hK hG₀ hrel_GW hφ_w
    let d := (v₀ * p - u₀ * q).natDegree
    have hMF_eq : MvPolynomial.aeval ![F₁, F₂] M = F₁ ^ m := by dsimp [M]; simp
    have hR₁F_eq : MvPolynomial.aeval ![F₁, F₂] R₁ = F₁ ^ (m - 1) := by dsimp [R₁]; simp
    have hR₂F_eq : MvPolynomial.aeval ![F₁, F₂] R₂ = F₂ := by dsimp [R₂]; simp
    have hF₁m_G₂ : F₁ ^ m = G₀ ^ (d - m_uv) * G₂ := by rw [← hMF_eq]; exact hMF_G₂
    have hBu_ne : bivHomog m_uv u₀ G₀ W₁ ≠ 0 := by
      intro h0
      have hcoeff_u : u₀.coeff m_uv ≠ 0 := by
        rw [← hu₀_max]; exact Polynomial.leadingCoeff_ne_zero.mpr hu₀
      have hrel_G_Bu := isRelPrime_bivHomog_of_coeff_ne_zero hcoeff_u hrel_GW
      rw [h0] at hrel_G_Bu
      have huG : IsUnit G₀ := hrel_G_Bu dvd_rfl (dvd_zero G₀)
      obtain ⟨D_wu, H, hD_ne, hH_ne, hW_DH, hdeg_D, hH_cop⟩ :=
        exists_wronskian_coprime_quotient_algClosed hu₀_pos hbez hW₀_ne
      have hWH_deg : W₀.natDegree = D_wu.natDegree + H.natDegree := by
        dsimp [W₀]; rw [hW_DH, Polynomial.natDegree_mul hD_ne hH_ne]
      obtain ⟨SH, hSH_len, hH_fac⟩ := exists_list_linear_factors_algClosed H hH_ne
      rcases SH with _ | ⟨β₁, SH'⟩
      · simp only [List.length_nil] at hSH_len; omega
      have hH_β₁ : Polynomial.eval β₁ H = 0 := by
        rw [hH_fac]; simp [List.map_cons, List.prod_cons]
      have hmod_u := bivHomog_mod_linear_factor m_uv u₀ (le_of_eq hu₀_max) G₀ W₁ β₁
      rw [h0, zero_sub] at hmod_u
      have hu_β₁ := hH_cop β₁ hH_β₁
      have hrel_lin : IsRelPrime G₀ (W₁ - MvPolynomial.C β₁ * G₀) := by
        intro δ hδG hδL
        have hadd : W₁ = (W₁ - MvPolynomial.C β₁ * G₀) + MvPolynomial.C β₁ * G₀ := by ring
        exact hrel_GW hδG (by rw [hadd]; exact dvd_add hδL (dvd_mul_of_dvd_right hδG _))
      have hdvd_Gm : (W₁ - MvPolynomial.C β₁ * G₀) ∣ G₀ ^ m_uv := by
        rcases hmod_u with ⟨S, hS⟩
        refine ⟨- MvPolynomial.C (Polynomial.eval β₁ u₀)⁻¹ * S, ?_⟩
        have hc : (MvPolynomial.C (Polynomial.eval β₁ u₀)⁻¹ : MvPolynomial (Fin 2) L) *
            MvPolynomial.C (Polynomial.eval β₁ u₀) = 1 := by
          rw [← MvPolynomial.C_mul, inv_mul_cancel₀ hu_β₁, map_one]
        calc G₀ ^ m_uv
            = - MvPolynomial.C (Polynomial.eval β₁ u₀)⁻¹ *
                (- (MvPolynomial.C (Polynomial.eval β₁ u₀) * G₀ ^ m_uv)) := by
              rw [mul_neg, neg_mul, neg_neg, ← mul_assoc, hc, one_mul]
          _ = (W₁ - MvPolynomial.C β₁ * G₀) *
                (- MvPolynomial.C (Polynomial.eval β₁ u₀)⁻¹ * S) := by
              rw [hS]; ring
      have hu_lin := (hrel_lin.pow_left) hdvd_Gm dvd_rfl
      obtain ⟨g₀, hg₀_ne, hG_C⟩ := exists_eq_C_of_isUnit_mvPoly huG
      obtain ⟨c₁, _, hL_C⟩ := exists_eq_C_of_isUnit_mvPoly hu_lin
      have hW₁_C : W₁ = MvPolynomial.C (β₁ * g₀ + c₁) := by
        have h1 : W₁ = MvPolynomial.C β₁ * G₀ + MvPolynomial.C c₁ := by linear_combination hL_C
        rw [h1, hG_C, ← MvPolynomial.C_mul, ← MvPolynomial.C_add]
      have hg_am : am (MvPolynomial.C g₀) ≠ 0 :=
        fun h => hg₀_ne (MvPolynomial.C_eq_zero.mp (hinj (h.trans (map_zero am).symm)))
      have hinv_am : am (MvPolynomial.C g₀⁻¹) = (am (MvPolynomial.C g₀))⁻¹ := by
        apply mul_left_cancel₀ hg_am
        rw [← map_mul, ← MvPolynomial.C_mul, mul_inv_cancel₀ hg₀_ne, map_one, map_one,
          mul_inv_cancel₀ hg_am]
      have hφ_c : φ (am (X 1)) = am (MvPolynomial.C ((β₁ * g₀ + c₁) * g₀⁻¹)) := by
        have hφ_w' : φ (am (X 1)) = am W₁ / am G₀ := hφ_w
        have hprod_C : am (MvPolynomial.C ((β₁ * g₀ + c₁) * g₀⁻¹)) =
            am (MvPolynomial.C (β₁ * g₀ + c₁)) * am (MvPolynomial.C g₀⁻¹) := by
          rw [MvPolynomial.C_mul, map_mul]
        rw [hφ_w', hW₁_C, hG_C, hprod_C, hinv_am, div_eq_mul_inv]
      have hCa : ∀ c : L, am (MvPolynomial.C c) = algebraMap L _ c := fun c => by
        rw [IsScalarTower.algebraMap_apply L (MvPolynomial (Fin 2) L), MvPolynomial.algebraMap_eq]
      have hX1_c : (X 1 : MvPolynomial (Fin 2) L) = MvPolynomial.C ((β₁ * g₀ + c₁) * g₀⁻¹) := by
        apply hinj
        have h1 := congrArg φ.symm hφ_c
        rw [φ.symm_apply_apply, hCa, AlgEquiv.commutes, ← hCa] at h1
        exact h1
      have he0 := congrArg (MvPolynomial.aeval ![(0 : L), 0]) hX1_c
      have he1 := congrArg (MvPolynomial.aeval ![(0 : L), 1]) hX1_c
      simp only [MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero,
        MvPolynomial.aeval_C] at he0 he1
      exact zero_ne_one (he0.trans he1.symm)
    rcases hK with ⟨κ, hκ⟩
    have hK' : IsPlanarKellerPair F₁ F₂ := ⟨κ, hκ⟩
    let κ_inv : L := ↑κ⁻¹
    have hC_cancel : (MvPolynomial.C κ_inv : MvPolynomial (Fin 2) L) * jacobianBracket F₁ F₂ = 1 := by
      rw [hκ, ← MvPolynomial.C_mul]
      change (MvPolynomial.C ((↑κ⁻¹ : L) * (↑κ : L)) : MvPolynomial (Fin 2) L) = 1
      rw [Units.inv_mul, map_one]
    have hbal1 := hdual_bal κ_inv hC_cancel 1
    have hM_poly :
        Polynomial.aeval (X 0 : MvPolynomial (Fin 2) L) ((Polynomial.X : Polynomial L) ^ m) = M := by
      dsimp [M]; simp
    have hR₁_poly :
        Polynomial.aeval (X 0 : MvPolynomial (Fin 2) L)
          ((Polynomial.X : Polynomial L) ^ (m - 1)) = R₁ := by
      dsimp [R₁]; simp
    have hR₂_poly :
        Polynomial.aeval (X 0 : MvPolynomial (Fin 2) L) (1 : Polynomial L) * X 1 +
          Polynomial.aeval (X 0 : MvPolynomial (Fin 2) L) (0 : Polynomial L) = R₂ := by
      dsimp [R₂]; simp
    have hMF_poly :
        MvPolynomial.aeval ![F₁, F₂]
          (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) L)
            ((Polynomial.X : Polynomial L) ^ m)) =
        G₀ ^ ((v₀ * p - u₀ * q).natDegree - max u₀.natDegree v₀.natDegree) * G₂ := by
      rw [hM_poly]; exact hMF_G₂
    rw [← hM_poly, ← hR₁_poly, ← hR₂_poly] at hbal1
    obtain ⟨_, _, _, hQ₂_dvd_Bu, hBW_dvd_Bu⟩ :=
      fiberAffineDeJonquieres_reducedEliminant_quotient_law hwr hpar hu₀
        (pow_ne_zero m (Polynomial.X_ne_zero : (Polynomial.X : Polynomial L) ≠ 0))
        hK' hG₀ hG₂_ne hMF_poly hQ₂_W κ_inv hbal1
    simp only [map_one, one_mul] at hQ₂_dvd_Bu hBW_dvd_Bu
    have hQγ_dvd_Q₂ : Q_γ ∣ Q₂ := ⟨bivHomog W₀.natDegree W₀ G₀ W₁, by rw [hQ₂_W]; ring⟩
    have hQγ_dvd_Bu : Q_γ ∣ bivHomog m_uv u₀ G₀ W₁ := dvd_trans hQγ_dvd_Q₂ hQ₂_dvd_Bu
    have hQγ_dvd_GF : Q_γ ∣ G₀ * (- F₁ ^ (2 * m - 2)) := by
      have hJ : MvPolynomial.aeval ![F₁, F₂] (numJac M R₁ R₂) = - F₁ ^ (2 * m - 2) := by
        dsimp [M, R₁, R₂]
        rw [numJac_projectiveFiber_eq m hm, map_neg, map_pow, MvPolynomial.aeval_X,
          Matrix.cons_val_zero]
      have hdvd : Q₂ ∣ G₀ * MvPolynomial.aeval ![F₁, F₂] (numJac M R₁ R₂) := hQ₂_dvd_GJ
      rw [hJ] at hdvd
      exact dvd_trans hQγ_dvd_Q₂ hdvd
    have hstar1' : G₂ * bivHomog d (v₀ * p - u₀ * q) G₀ W₁ =
        F₁ ^ (m - 1) * bivHomog m_uv v₀ G₀ W₁ - F₂ * bivHomog m_uv u₀ G₀ W₁ := by
      have h := hstar1; rw [hR₁F_eq, hR₂F_eq] at h; exact h
    have hBu_Qγ' : bivHomog m_uv u₀ G₀ W₁ * Q_γ =
        G₂ * bivHomog (d - 1 + m_uv - W₀.natDegree) p G₀ W₁ -
          G₀ ^ (2 * m_uv - 1 - W₀.natDegree) * F₁ ^ (m - 1) := by
      have h := hBu_Qγ; rw [hR₁F_eq] at h; exact h
    have hu_Qγ : IsUnit Q_γ :=
      isUnit_Qgamma_of_natDegree_u0_eq_max hu₀ hm hu₀_max hsqF₁ hrel_F₁F₂ hrel_GW hrel_uv
        hBu_ne hQγ_ne hG₂_ne hF₁m_G₂ hstar1' hBu_Qγ' hQγ_dvd_Bu hQγ_dvd_GF
    obtain ⟨D_wu, H, hD_ne, hH_ne, hW_DH, hdeg_D, hH_cop⟩ :=
      exists_wronskian_coprime_quotient_algClosed hu₀_pos hbez hW₀_ne
    have hWH_deg : W₀.natDegree = D_wu.natDegree + H.natDegree := by
      dsimp [W₀]; rw [hW_DH, Polynomial.natDegree_mul hD_ne hH_ne]
    obtain ⟨SH, hSH_len, hH_fac⟩ := exists_list_linear_factors_algClosed H hH_ne
    rcases SH with _ | ⟨β₁, SH'⟩
    · simp only [List.length_nil] at hSH_len; omega
    have hH_β₁ : Polynomial.eval β₁ H = 0 := by
      rw [hH_fac]; simp [List.map_cons, List.prod_cons]
    have hW_β₁ : Polynomial.eval β₁ W₀ = 0 := by
      dsimp [W₀]; rw [hW_DH, Polynomial.eval_mul, hH_β₁, mul_zero]
    have hu_lin := isUnit_linear_factor_of_wronskian_root_dvd_bivHomog
      (le_of_eq hu₀_max) hrel_GW hBW_dvd_Bu β₁ hW_β₁ (hH_cop β₁ hH_β₁)
    have hpull := reducedEliminant_Qgamma_pullback_eq φ hW₀_ne hW₀_ge hG₀ hφ_w hQ₂_W hQ₂_pull
    dsimp only at hpull
    rw [hMF_eq] at hpull
    exact not_isUnit_Qgamma_and_linear_W1_of_projectiveFiber hwr hpar hu₀ m
      (W₀.natDegree - (m_uv - 1)) φ hG₀ hφ_w hF₁ hpull hu_Qγ β₁ hu_lin

end

end TruthMines.PlanarJacobianCremona
