/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
public import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Push

/-!
# Univariate Wronskian proportionality and Euler divisibility

Over a field of characteristic zero, an identically zero Wronskian gives
scalar proportionality (with a nonzero denominator polynomial). The
Euler-Wronskian divisibility theorem controls the prime multiplicities in
the product of two polynomials satisfying the displayed differential identities.
These are the existing univariate proof kernel shared by the planar Jacobian results.
The integral polynomial algebra, derivation and factorization are Mathlib's own.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Core.Algebra.Polynomial.Wronskian

open scoped Classical
open UniqueFactorizationMonoid

variable {K : Type*} [Field K] [CharZero K]

/-- In characteristic zero, `u' v = u v'` with `v ≠ 0` implies `u = C λ * v`. -/
theorem eq_C_mul_of_derivative_wronskian {u v : Polynomial K} (hv : v ≠ 0)
    (hw : u.derivative * v = u * v.derivative) :
    ∃ c : K, u = Polynomial.C c * v := by
  have eq_deg : ∀ {p q : Polynomial K}, p ≠ 0 → q ≠ 0 →
      p.derivative * q = p * q.derivative → p.natDegree = q.natDegree := by
    intro p q hp hq hpq
    have hcoeff := congrArg Polynomial.leadingCoeff hpq
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_derivative,
      Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_derivative] at hcoeff
    have hlp := Polynomial.leadingCoeff_ne_zero.mpr hp
    have hlq := Polynomial.leadingCoeff_ne_zero.mpr hq
    have hK : (p.natDegree : K) = (q.natDegree : K) := by
      apply mul_right_cancel₀ (mul_ne_zero hlp hlq)
      linear_combination hcoeff
    exact_mod_cast hK
  by_cases hu : u = 0
  · exact ⟨0, by simp [hu]⟩
  · have hdeg : u.natDegree = v.natDegree := eq_deg hu hv hw
    let c : K := u.coeff v.natDegree / v.coeff v.natDegree
    refine ⟨c, ?_⟩
    by_contra hne
    let r : Polynomial K := u - Polynomial.C c * v
    have hr_ne : r ≠ 0 := sub_ne_zero.mpr hne
    have hrw : r.derivative * v = r * v.derivative := by
      dsimp [r]
      rw [map_sub, Polynomial.derivative_C_mul, sub_mul, sub_mul, hw]
      ring
    have hrdeg : r.natDegree = v.natDegree := eq_deg hr_ne hv hrw
    have htop0 : r.coeff v.natDegree = 0 := by
      dsimp [r, c]
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_natDegree]
      have hlv : v.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hv
      rw [div_mul_cancel₀ _ hlv, sub_self]
    rw [← hrdeg] at htop0
    exact (Polynomial.leadingCoeff_ne_zero.mpr hr_ne) htop0

private theorem not_dvd_derivative_of_irreducible {p : Polynomial K} (hp : Irreducible p) :
    ¬ (p ∣ p.derivative) := by
  have hdeg := hp.natDegree_pos.ne'
  have hderiv_ne := Polynomial.derivative_ne_zero.mpr hdeg
  intro hdvd
  exact (not_le_of_gt (Polynomial.natDegree_derivative_lt hdeg))
    (Polynomial.natDegree_le_of_dvd hdvd hderiv_ne)

omit [CharZero K] in
private theorem extract_prime_power {p : Polynomial K} (hp : Irreducible p) {f : Polynomial K}
    (hf : f ≠ 0) :
    ∃ (k : ℕ) (f₀ : Polynomial K), f₀ ≠ 0 ∧ f = p ^ k * f₀ ∧ ¬ (p ∣ f₀) := by
  obtain ⟨k, f₀, hnot, h⟩ := WfDvdMonoid.max_power_factor hf hp
  exact ⟨k, f₀, fun hf₀ => hf (by rw [h, hf₀, mul_zero]), h, hnot⟩

omit [CharZero K] in
private theorem derivative_pow_mul (p f₀ : Polynomial K) (k : ℕ) :
    ∃ r : Polynomial K,
      (p ^ k * f₀).derivative =
        (if k = 0 then 0 else Polynomial.C (k : K) * p ^ (k - 1) * p.derivative * f₀) +
          p ^ k * r := by
  cases k with
  | zero =>
    refine ⟨f₀.derivative, ?_⟩
    simp
  | succ m =>
    refine ⟨f₀.derivative, ?_⟩
    rw [Polynomial.derivative_mul, Polynomial.derivative_pow]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]

/-- **Unified univariate Euler-Wronskian UFD divisibility theorem**: over any characteristic-zero
field `K`, if nonzero polynomials `a, b, c ∈ K[X]` and `w₁, w₂ ∈ K[X]` (`w₁` coprime to
every prime factor of `c`) satisfy
`d_C c b' = d_B c' b` and `w₁ (d_A a b' - d_B a' b) + μ a b = w₂ c`
with `d_B > 0`, `δ > 0`, and `d_C = d_A + d_B - δ`, then `c ∣ a * b` in `Polynomial K`. -/
theorem dvd_mul_of_euler_wronskian {a b c w₁ w₂ : Polynomial K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    {dA dB δ μ : ℤ} (hdB : 0 < dB) (hδ : 0 < δ)
    (hw₁ : ∀ π ∈ normalizedFactors c, ¬ (π ∣ w₁))
    (hcomm : Polynomial.C ((dA + dB - δ : ℤ) : K) * c * b.derivative =
      Polynomial.C (dB : K) * c.derivative * b)
    (heuler : w₁ * (Polynomial.C (dA : K) * a * b.derivative -
        Polynomial.C (dB : K) * a.derivative * b) +
      Polynomial.C (μ : K) * (a * b) = w₂ * c) :
    c ∣ a * b := by
  rw [dvd_iff_normalizedFactors_le_normalizedFactors hc (mul_ne_zero ha hb), Multiset.le_iff_count]
  intro π
  by_cases hπ_mem : π ∈ normalizedFactors c
  · have hπ_prime : Prime π := prime_of_normalized_factor π hπ_mem
    have hπ_irred : Irreducible π := irreducible_of_normalized_factor π hπ_mem
    have hπ_nd : ¬ (π ∣ π.derivative) := not_dvd_derivative_of_irreducible hπ_irred
    have hπ_nw1 : ¬ (π ∣ w₁) := hw₁ π hπ_mem
    obtain ⟨α, a₀, ha₀_ne, ha_eq, ha₀_nd⟩ := extract_prime_power hπ_irred ha
    obtain ⟨β, b₀, hb₀_ne, hb_eq, hb₀_nd⟩ := extract_prime_power hπ_irred hb
    obtain ⟨γ, c₀, hc₀_ne, hc_eq, hc₀_nd⟩ := extract_prime_power hπ_irred hc
    have hγ_pos : 1 ≤ γ := by
      by_contra h0
      have hγ0 : γ = 0 := by omega
      rw [hγ0, pow_zero, one_mul] at hc_eq
      exact hc₀_nd (hc_eq ▸ dvd_of_mem_normalizedFactors hπ_mem)
    obtain ⟨ra, hra⟩ := derivative_pow_mul π a₀ α
    obtain ⟨rb, hrb⟩ := derivative_pow_mul π b₀ β
    obtain ⟨rc, hrc⟩ := derivative_pow_mul π c₀ γ
    -- Step 1: Prove β ≥ 1 from `d_C c b' = d_B c' b`.
    have hβ_pos : 1 ≤ β := by
      by_contra hβ0_neg
      have hβ0 : β = 0 := by omega
      have hcomm' := hcomm
      rw [hc_eq, hb_eq, hrc] at hcomm'
      simp only [hβ0, pow_zero, one_mul, show ¬ (γ = 0) by omega, ↓reduceIte] at hcomm'
      have hdiv : π ^ (γ - 1) * (π * (Polynomial.C ((dA + dB - δ : ℤ) : K) * c₀ * b₀.derivative -
            Polynomial.C (dB : K) * rc * b₀)) =
          π ^ (γ - 1) * (Polynomial.C (dB : K) * Polynomial.C (γ : K) *
            π.derivative * c₀ * b₀) := by
        have hpow : π ^ γ = π ^ (γ - 1) * π := by
          conv_lhs => rw [show γ = (γ - 1) + 1 by omega, pow_succ]
        rw [hpow] at hcomm'
        linear_combination hcomm'
      have hcanc := mul_left_cancel₀ (pow_ne_zero (γ - 1) hπ_irred.ne_zero) hdiv
      have hdvd_rhs : π ∣ Polynomial.C ((dB * (γ : ℤ) : ℤ) : K) *
          (π.derivative * (c₀ * b₀)) := by
        refine ⟨Polynomial.C ((dA + dB - δ : ℤ) : K) * c₀ * b₀.derivative -
          Polynomial.C (dB : K) * rc * b₀, ?_⟩
        have hC : Polynomial.C ((dB * (γ : ℤ) : ℤ) : K) =
            Polynomial.C (dB : K) * Polynomial.C (γ : K) := by
          push_cast; simp [map_mul]
        rw [hC]; linear_combination -hcanc
      have hdBγ_ne : ((dB * (γ : ℤ) : ℤ) : K) ≠ 0 := by
        have : dB * (γ : ℤ) ≠ 0 := mul_ne_zero (by omega) (by omega)
        exact_mod_cast this
      rcases hπ_prime.dvd_or_dvd hdvd_rhs with hd1 | hd2
      · exact hπ_irred.not_isUnit (isUnit_of_dvd_unit hd1
          (Polynomial.isUnit_C.mpr (IsUnit.mk0 _ hdBγ_ne)))
      · rcases hπ_prime.dvd_or_dvd hd2 with hd3 | hd4
        · exact hπ_nd hd3
        · rcases hπ_prime.dvd_or_dvd hd4 with hd5 | hd6
          · exact hc₀_nd hd5
          · exact hb₀_nd hd6
    -- Step 2: Extract `d_B γ = (d_A + d_B - δ) β` from `d_C c b' = d_B c' b`.
    have hrel_γβ : dB * (γ : ℤ) = (dA + dB - δ) * (β : ℤ) := by
      have hcomm' := hcomm
      rw [hc_eq, hb_eq, hrb, hrc] at hcomm'
      simp only [show ¬ (β = 0) by omega, show ¬ (γ = 0) by omega, ↓reduceIte] at hcomm'
      have hpowβ : π ^ β = π ^ (β - 1) * π := by
        conv_lhs => rw [show β = (β - 1) + 1 by omega, pow_succ]
      have hpowγ : π ^ γ = π ^ (γ - 1) * π := by
        conv_lhs => rw [show γ = (γ - 1) + 1 by omega, pow_succ]
      have hdiv : π ^ ((β - 1) + (γ - 1)) * π *
          (Polynomial.C (((dA + dB - δ) * (β : ℤ) - dB * (γ : ℤ) : ℤ) : K) *
            (π.derivative * (b₀ * c₀)) +
           π * (Polynomial.C ((dA + dB - δ : ℤ) : K) * c₀ * rb -
             Polynomial.C (dB : K) * rc * b₀)) = 0 := by
        rw [pow_add]; rw [hpowβ, hpowγ] at hcomm'
        push_cast at hcomm' ⊢
        simp only [map_sub, map_add, map_mul, map_intCast, map_natCast] at hcomm' ⊢
        linear_combination hcomm'
      have hcanc := mul_left_cancel₀
        (mul_ne_zero (pow_ne_zero _ hπ_irred.ne_zero) hπ_irred.ne_zero)
        (hdiv.trans (mul_zero _).symm)
      have hdvd_term : π ∣ Polynomial.C (((dA + dB - δ) * (β : ℤ) - dB * (γ : ℤ) : ℤ) : K) *
          (π.derivative * (b₀ * c₀)) := by
        refine ⟨-(Polynomial.C ((dA + dB - δ : ℤ) : K) * c₀ * rb -
          Polynomial.C (dB : K) * rc * b₀), ?_⟩
        linear_combination hcanc
      by_contra hne_int
      have hne_K : (((dA + dB - δ) * (β : ℤ) - dB * (γ : ℤ) : ℤ) : K) ≠ 0 := by
        exact_mod_cast sub_ne_zero.mpr (Ne.symm hne_int)
      rcases hπ_prime.dvd_or_dvd hdvd_term with hd1 | hd2
      · exact hπ_irred.not_isUnit (isUnit_of_dvd_unit hd1
          (Polynomial.isUnit_C.mpr (IsUnit.mk0 _ hne_K)))
      · rcases hπ_prime.dvd_or_dvd hd2 with hd3 | hd4
        · exact hπ_nd hd3
        · rcases hπ_prime.dvd_or_dvd hd4 with hd5 | hd6
          · exact hb₀_nd hd5
          · exact hc₀_nd hd6
    -- Step 3: Prove `γ < α + β` using the Euler Wronskian equation.
    have hγ_lt : γ < α + β := by
      by_contra hge
      push Not at hge
      have hwronsk : ∃ R : Polynomial K,
          Polynomial.C (dA : K) * a * b.derivative -
            Polynomial.C (dB : K) * a.derivative * b =
          π ^ (α + β - 1) *
            (Polynomial.C ((dA * (β : ℤ) - dB * (α : ℤ) : ℤ) : K) *
              (π.derivative * (a₀ * b₀)) + π * R) := by
        rw [ha_eq, hb_eq, hra, hrb]
        simp only [show ¬ (β = 0) by omega, ↓reduceIte]
        have hpowβ : π ^ β = π ^ (β - 1) * π := by
          conv_lhs => rw [show β = (β - 1) + 1 by omega, pow_succ]
        by_cases hα0 : α = 0
        · subst hα0
          simp only [↓reduceIte, pow_zero, one_mul, zero_add, Int.natCast_zero, mul_zero,
            sub_zero]
          refine ⟨Polynomial.C (dA : K) * a₀ * rb - Polynomial.C (dB : K) * ra * b₀, ?_⟩
          rw [hpowβ]
          push_cast; simp only [map_mul, map_intCast, map_natCast]; ring
        · simp only [hα0, ↓reduceIte]
          have hpowα : π ^ α = π ^ (α - 1) * π := by
            conv_lhs => rw [show α = (α - 1) + 1 by omega, pow_succ]
          have hexp : π ^ (α + β - 1) = π ^ (α - 1) * π ^ (β - 1) * π := by
            rw [← pow_add, ← pow_succ]
            congr 1; omega
          refine ⟨Polynomial.C (dA : K) * a₀ * rb - Polynomial.C (dB : K) * ra * b₀, ?_⟩
          rw [hpowα, hpowβ, hexp]
          push_cast; simp only [map_sub, map_mul, map_intCast, map_natCast]; ring
      obtain ⟨R, hR⟩ := hwronsk
      have heu := heuler
      rw [hR] at heu
      have hab_pow : a * b = π ^ (α + β - 1) * (π * (a₀ * b₀)) := by
        rw [ha_eq, hb_eq]
        have hexp : π ^ α * π ^ β = π ^ (α + β - 1) * π := by
          rw [← pow_add, ← pow_succ]; congr 1; omega
        calc (π ^ α * a₀) * (π ^ β * b₀) = (π ^ α * π ^ β) * (a₀ * b₀) := by ring
          _ = π ^ (α + β - 1) * (π * (a₀ * b₀)) := by rw [hexp]; ring
      have hc_pow : w₂ * c = π ^ (α + β - 1) * (π * (w₂ * π ^ (γ - (α + β)) * c₀)) := by
        rw [hc_eq]
        have hexp : π ^ γ = π ^ (α + β - 1) * π * π ^ (γ - (α + β)) := by
          rw [← pow_succ, ← pow_add]; congr 1; omega
        rw [hexp]; ring
      rw [hab_pow, hc_pow] at heu
      have hdiv : π ^ (α + β - 1) *
          (w₁ * (Polynomial.C ((dA * (β : ℤ) - dB * (α : ℤ) : ℤ) : K) *
            (π.derivative * (a₀ * b₀))) +
           π * (w₁ * R + Polynomial.C (μ : K) * (a₀ * b₀) -
             w₂ * π ^ (γ - (α + β)) * c₀)) = 0 := by
        linear_combination heu
      have hcanc := mul_left_cancel₀ (pow_ne_zero _ hπ_irred.ne_zero)
        (hdiv.trans (mul_zero _).symm)
      have hdvd_lead : π ∣ w₁ * (Polynomial.C ((dA * (β : ℤ) - dB * (α : ℤ) : ℤ) : K) *
          (π.derivative * (a₀ * b₀))) := by
        refine ⟨-(w₁ * R + Polynomial.C (μ : K) * (a₀ * b₀) - w₂ * π ^ (γ - (α + β)) * c₀), ?_⟩
        linear_combination hcanc
      have hdAβ : dA * (β : ℤ) = dB * (α : ℤ) := by
        by_contra hne_int
        have hne_K : ((dA * (β : ℤ) - dB * (α : ℤ) : ℤ) : K) ≠ 0 := by
          exact_mod_cast sub_ne_zero.mpr hne_int
        rcases hπ_prime.dvd_or_dvd hdvd_lead with hd0 | hd1
        · exact hπ_nw1 hd0
        · rcases hπ_prime.dvd_or_dvd hd1 with hd2 | hd3
          · exact hπ_irred.not_isUnit (isUnit_of_dvd_unit hd2
              (Polynomial.isUnit_C.mpr (IsUnit.mk0 _ hne_K)))
          · rcases hπ_prime.dvd_or_dvd hd3 with hd4 | hd5
            · exact hπ_nd hd4
            · rcases hπ_prime.dvd_or_dvd hd5 with hd6 | hd7
              · exact ha₀_nd hd6
              · exact hb₀_nd hd7
      have hineq : dB * (γ : ℤ) < dB * ((α + β : ℕ) : ℤ) := by
        have h1 : (dA + dB - δ) * (β : ℤ) = dA * (β : ℤ) + dB * (β : ℤ) - δ * (β : ℤ) := by ring
        rw [hrel_γβ, h1, hdAβ]
        have hδβ : 0 < δ * (β : ℤ) := mul_pos hδ (by omega)
        push_cast; linarith
      have hγ_geZ : ((α + β : ℕ) : ℤ) ≤ (γ : ℤ) := by exact_mod_cast hge
      have := mul_le_mul_of_nonneg_left hγ_geZ (le_of_lt hdB)
      linarith
    -- Step 4: Translate `γ ≤ α + β` into `count π` inequality on `normalizedFactors`.
    have hnf_c : normalizedFactors c = γ • normalizedFactors π + normalizedFactors c₀ := by
      rw [hc_eq, normalizedFactors_mul (pow_ne_zero _ hπ_irred.ne_zero) hc₀_ne,
        normalizedFactors_pow]
    have hπ_not_c0 : π ∉ normalizedFactors c₀ :=
      fun hm => hc₀_nd (dvd_of_mem_normalizedFactors hm)
    have hcnt_c : Multiset.count π (normalizedFactors c) =
        γ * Multiset.count π (normalizedFactors π) := by
      rw [hnf_c, Multiset.count_add, Multiset.count_nsmul,
        Multiset.count_eq_zero.mpr hπ_not_c0, add_zero]
    have hab_eq : a * b = π ^ (α + β) * (a₀ * b₀) := by
      rw [ha_eq, hb_eq, pow_add]; ring
    have hnf_ab : normalizedFactors (a * b) =
        (α + β) • normalizedFactors π + normalizedFactors (a₀ * b₀) := by
      rw [hab_eq, normalizedFactors_mul (pow_ne_zero _ hπ_irred.ne_zero)
        (mul_ne_zero ha₀_ne hb₀_ne), normalizedFactors_pow]
    rw [hcnt_c, hnf_ab, Multiset.count_add, Multiset.count_nsmul]
    exact le_trans (Nat.mul_le_mul_right _ (le_of_lt hγ_lt)) (Nat.le_add_right _ _)
  · rw [Multiset.count_eq_zero.mpr hπ_mem]
    exact Nat.zero_le _

end TruthMines.Core.Algebra.Polynomial.Wronskian
